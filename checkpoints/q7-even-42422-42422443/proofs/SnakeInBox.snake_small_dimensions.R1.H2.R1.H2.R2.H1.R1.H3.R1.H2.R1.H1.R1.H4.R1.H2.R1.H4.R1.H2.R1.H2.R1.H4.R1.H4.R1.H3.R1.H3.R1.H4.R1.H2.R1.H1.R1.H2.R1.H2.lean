import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s27330 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 1026926279700283436) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 1022425976594284558) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280612) (lf 6789122477532624715798) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 15906250925) (lf 131954281709620) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967751) (lf 1022413883576811558) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693645) (lf 8191093047033168429088) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570207763) (lf 116561118535764) (lf 5570207763) (lf 5570207763)) (node (lf 12148170917) (lf 1135026965347778618) (lf 12148170917) (lf 12148170917)) (node (lf 121510330671253) (lf 7010438364923710062604) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564565) (lf 8117504242315940200504) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094669) (lf 17047715847) (lf 10403094669) (lf 10403094669)) (node (lf 139650796044462) (lf 138554572914766) (lf 139650796044462) (lf 139650796044462)) (node (lf 6241869901) (lf 7969741115451901263886) (lf 6241869901) (lf 6241869901)) (lf 3178773))) (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1135032461966475308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 1022438071625023508) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563297027211302) (lf 7969822184643240591382) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797105876965343236) (lf 119855827861534) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 139654889635892) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465229) (lf 1022439173015715888) (lf 5436465229) (lf 5436465229)) (node (lf 16175194343) (lf 7231979448788838760480) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408787) (lf 981896878013235276) (lf 14295408787) (lf 14295408787)) (node (lf 93696104703966975552176150) (lf 981897981350068302) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 8191237151226128269324) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 8117540277710028996676) (lf 17114783975) (lf 17114783975))) (node (node (lf 18144022454295) (lf 125351036895262) (lf 18144022454295) (lf 18144022454295)) (node (lf 13624713411) (lf 1135026967226826838) (lf 13624713411) (lf 13624713411)) (node (lf 6376087631) (lf 7969876223440722624526) (lf 6376087631) (lf 6376087631)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 1135019267960963118) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1022407285701640218) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659625) (lf 8560226081394077073430) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 113811198713999) (lf 954862082686615559) (lf 113811198713999) (lf 113811198713999)) (node (lf 11215841098488869093392) (lf 17047224374) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 972881979761164350) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 8191291205416773091360) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797335) (lf 1035944471588290644) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 138553096405082) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973401685) (lf 7010438366023221690382) (lf 5973401685) (lf 5973401685)) (lf 2056411)) (node (node (lf 34636696838159) (lf 138552290164766) (lf 34636696838159) (lf 34636696838159)) (node (lf 125908377182403) (lf 138554573111398) (lf 125908377182403) (lf 125908377182403)) (node (lf 139652943757518) (lf 7010483405318030360596) (lf 139652943757518) (lf 139652943757518)) (lf 3375405))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 1035926877187260468) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 1022425977802244128) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176133264657432618) (lf 7010591495007622332442) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 16107216950) (lf 5436219409) (lf 5436219409)) (node (lf 8855301943827363070096) (lf 954868686601748538) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 51133264076821) (lf 1022438075651555408) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007251) (lf 8117540261217354580006) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 138553767010404) (lf 12416458905) (lf 12416458905)) (node (lf 2072769) (lf 1135023668020805708) (lf 2072769) (lf 2072769)) (node (lf 104576584825608357357895706) (lf 8117261024846317568014) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211529)) (node (node (lf 2617548835) (lf 8412499018511429255212) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1022425976460066828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 729169) (lf 8560226080294565445652) (lf 729169) (lf 729169)) (lf 3473717)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 7822338316140471222316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1022439170734014478) (lf 5973352521) (lf 5973352521)) (node (lf 134705812644005) (lf 7969714098252183502870) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 1135019268363616308) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439695047) (lf 1022425978204897318) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517101) (lf 8117315077937450762272) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013707411) (lf 126456723185766) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 1135033562417643578) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 5903651734897633214476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549845) (lf 8560262128882793775160) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832328845) (lf 1026915279751708702) (lf 14832328845) (lf 14832328845)) (node (lf 106115691389105) (lf 8486466160781729382484) (lf 106115691389105) (lf 106115691389105)) (node (lf 139103053766869) (lf 7010591488410552565774) (lf 139103053766869) (lf 139103053766869)) (lf 3293461))) (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 139654889570348) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1022408384944848918) (lf 6107553867) (lf 6107553867)) (node (lf 128108608413863) (lf 7231979443291280621590) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758472331) (lf 810742494416699399) (lf 13758472331) (lf 13758472331)) (node (lf 96218744414351) (lf 963872580610506806) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595533) (lf 936849884207251512) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718439) (lf 8117423164328507850784) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230218758660702340) (lf 138552156397644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 963886881375436884) (lf 3825639449) (lf 3825639449)) (node (lf 122610110881943) (lf 5534689832924518449166) (lf 122610110881943) (lf 122610110881943)) (node (lf 958569) (lf 8191345269503022563398) (lf 958569) (lf 958569))) (node (node (lf 18144022421519) (lf 139650459451422) (lf 18144022421519) (lf 18144022421519)) (node (lf 1613893) (lf 138554572980310) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 8560226076996030562318) (lf 6375989279) (lf 6375989279)) (lf 3277089))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 1135023666007539758) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 1022424877887946778) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 8191345243114743496726) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 927837190414786694) (lf 102263507337270) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 106114751783085) (lf 138552290164790) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586579) (lf 1022425980218163268) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367919390896) (lf 8191345248612301635616) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825410069) (lf 138552693284948) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 138553767493732) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764553) (lf 7969669057857863204878) (lf 119311441764553) (lf 119311441764553)) (lf 1148555360443678942)) (node (node (lf 86441664369572614550798358) (lf 1026938369496236062) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7822338331541218279556) (lf 124807724097604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376071249) (lf 8191075026037589147668) (lf 6376071249) (lf 6376071249)) (lf 3440943))) (node (node (node (lf 1646727) (lf 3391851) (lf 1646727) (lf 1646727)) (node (lf 6862972516324592599178) (lf 7600896326860307644468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232238784583) (lf 1022439171941974048) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941707) (lf 7674701303260138422298) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 16912539702) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 1035933479894564922) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 999917871176597592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 8117423173124600873008) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 131956831477862) (lf 50031738740763) (lf 50031738740763)) (node (lf 1135012671697354924) (lf 8486484170782192386124) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 122610379350219) (lf 6493974567954688507918) (lf 122610379350219) (lf 122610379350219)) (lf 3326217)) (node (node (lf 12013838499) (lf 8486313016404165951532) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1022439170599796748) (lf 118211393151171) (lf 118211393151171)) (node (lf 12986931216839938277408) (lf 6493947550754970746902) (lf 12986931216839938277408) (lf 12986931216839938277408)) (lf 3473719)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 1135020367338389548) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 1022408384810631188) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229124) (lf 6789149499130388987926) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 1135023666410192948) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 1044959919260631078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 7969786161343779700768) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 16913006597) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 927853686309896268) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 7010483400919983849484) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443416757) (lf 7969930293024530235454) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832378005) (lf 981880382318559262) (lf 14832378005) (lf 14832378005)) (node (lf 12953526433) (lf 8486484175180238897236) (lf 12953526433) (lf 12953526433)) (node (lf 16980353243) (lf 8191183109130111352846) (lf 16980353243) (lf 16980353243)) (lf 3227927))) (node (node (node (lf 106501) (lf 3473749) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 1144013273075974190) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 1022424877619511318) (lf 13758980235) (lf 13758980235)) (node (lf 8781695141208057757862) (lf 8191210135125922136086) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046280383705464964) (lf 138550008913964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 139650459451446) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178579145) (lf 990893079735795768) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718383) (lf 7674728328156437577760) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517438318590189256710) (lf 138552290615374) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 138552693751892) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976533143) (lf 7010429358823966933006) (lf 122609976533143) (lf 122609976533143)) (node (lf 860217) (lf 8191345279398627213400) (lf 860217) (lf 860217))) (node (node (lf 52229017165839) (lf 119859653066782) (lf 52229017165839) (lf 52229017165839)) (node (lf 55531042086981) (lf 1135032465053483098) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232641437727) (lf 5903633724897170210836) (lf 52232641437727) (lf 52232641437727)) (lf 3227941))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 1144039661355434030) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 1044959918455324698) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992019110232232) (lf 7010483408616565243930) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214731791) (lf 113258623778870) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833297) (lf 1035953265466703926) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 1022439174357893188) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 8117423166527531106340) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 138552827502678) (lf 5973155865) (lf 5973155865)) (node (lf 16980123835) (lf 16913400000) (lf 16980123835) (lf 16980123835)) (node (lf 119311374647448) (lf 6125012664882062114830) (lf 119311374647448) (lf 119311374647448)) (lf 9408965512754617893054)) (node (node (lf 1318945) (lf 1035953265466703902) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167501956) (lf 1022401787203895308) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6376005665) (lf 7231952420594004721684) (lf 6376005665) (lf 6376005665)) (lf 3178801))) (node (node (node (lf 1646725) (lf 3285391) (lf 1646725) (lf 1646725)) (node (lf 11068532857727317475340) (lf 1144016572013559860) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364644900102929465414) (lf 1022418281489170468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958091) (lf 8560145018799807512602) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 927843786745823290) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 7822338323837052616762) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 5903597691702104670220) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 8117423177522647384120) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 139653412872294) (lf 12550627467) (lf 12550627467)) (node (lf 34638576082975) (lf 1080990368097157196) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610245001371) (lf 7674566188674247294990) (lf 122610245001371) (lf 122610245001371)) (lf 3260685)) (node (node (lf 8338730055520019054755) (lf 139649519894572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 1022401787338113038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811043) (lf 7305604289999667413014) (lf 811043) (lf 811043)) (lf 3277113)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 8412697176895033917484) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 1022424877485293588) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 8191102048734865047574) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 12885991454) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 1135032462503346228) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092566125265038) (lf 1022425978875985968) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906480301) (lf 7969822190140798730272) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182836929063844724740) (lf 17047224453) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 30239992635415) (lf 131955087114316) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 8117288045344570212364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974903) (lf 8191345265104976052286) (lf 974903) (lf 974903))) (node (node (lf 14832279693) (lf 105565196288030) (lf 14832279693) (lf 14832279693)) (node (lf 1597507) (lf 1135033564162474068) (lf 1597507) (lf 1597507)) (node (lf 16980353229) (lf 8117423154432903200782) (lf 16980353229) (lf 16980353229)) (lf 3162395))) (node (node (node (lf 1155205) (lf 3424599) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 1144016571610906670) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 1022435872735952918) (lf 14698504387) (lf 14698504387)) (node (lf 7047274569) (lf 8117450180428713984022) (lf 7047274569) (lf 7047274569))) (node (node (lf 81604190059559036492267526) (lf 954858787440328750) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 119859653066806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855378520966094717072) (lf 1022424880303865918) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507191877809) (lf 7969885240535582031904) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117657945956486) (lf 981901276059746388) (lf 117657945956486) (lf 117657945956486)) (node (lf 11585104751532957909034) (lf 131955758202966) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076770979996205891734) (lf 5903633721598635327502) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007707)) (node (node (lf 52228882915351) (lf 16913006622) (lf 52228882915351) (lf 52228882915351)) (node (lf 97926681115943859833552900) (lf 1144040764490956900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140202699579599) (lf 8117243013746342936596) (lf 140202699579599) (lf 140202699579599)) (lf 3211559))) (node (node (node (lf 335889) (lf 3457381) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 105565196304436) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 1022418281220735008) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 8117288053041151606810) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 119855693643830) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827497320616) (lf 16913399862) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698569875) (lf 1022438074980466758) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 7305766428382346068006) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877015) (lf 138553095921754) (lf 14563877015) (lf 14563877015)) (node (lf 12953493677) (lf 7896161338824648720460) (lf 12953493677) (lf 12953493677)) (node (lf 1794139) (lf 7231817309306648477710) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 12953329817) (lf 16913399838) (lf 12953329817) (lf 12953329817)) (node (lf 56630687899719) (lf 1022413881831981068) (lf 56630687899719) (lf 56630687899719)) (node (lf 6241853473) (lf 7969849205141493235732) (lf 6241853473) (lf 6241853473)) (lf 3309873))) (node (node (node (lf 1384601) (lf 3424627) (lf 1384601) (lf 1384601)) (node (lf 11611234445) (lf 963875885453852724) (lf 11611234445) (lf 11611234445)) (node (lf 114912858300615) (lf 1022435873675477028) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056395) (lf 7010501426313609642016) (lf 2056395) (lf 2056395))) (node (node (lf 1204243) (lf 1026922978548154426) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530148) (lf 1135023666812846138) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134704738771141) (lf 6051198665889813790732) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 8117450199120411656248) (lf 2007157) (lf 2007157))) (node (node (lf 10805797013) (lf 16913399943) (lf 10805797013) (lf 10805797013)) (node (lf 140200551866543) (lf 1135024767666667598) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224362949183415074970) (lf 7969732108252646506510) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 1144016571476688940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1022413881966198798) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 8191048005539336503318) (lf 1859747) (lf 1859747)) (lf 3440955))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 131954281644076) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 1022431474152505358) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076771388835266596) (lf 7010483406417541988374) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 11611185293) (lf 138551351476276) (lf 11611185293) (lf 11611185293)) (node (lf 114912858267791) (lf 1022418281623388198) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693613) (lf 6789149504627947126816) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 116561118552148) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 1080989267377553466) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 7231799293808627335180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852564533) (lf 8191291218610912624696) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269909) (lf 17047715975) (lf 1269909) (lf 1269909)) (node (lf 12953575609) (lf 139654889848910) (lf 12953575609) (lf 12953575609)) (node (lf 51133398294605) (lf 8117315068041846112270) (lf 51133398294605) (lf 51133398294605)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 1144039661221216300) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 1044959918052671508) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 8117396137233185439766) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 126452897726494) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 105565598990390) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465225) (lf 1044959919931719728) (lf 5436465225) (lf 5436465225)) (node (lf 17114734831) (lf 7305766425083811184672) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295441557) (lf 1026932874287022156) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730988573316399126) (lf 131955221332046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 8191291194421656813580) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 8560262135479863541828) (lf 17114783959) (lf 17114783959))) (node (node (lf 18144022454287) (lf 16911876126) (lf 18144022454287) (lf 18144022454287)) (node (lf 13624729795) (lf 8486529212276024311894) (lf 13624729795) (lf 13624729795)) (node (lf 6376087583) (lf 8117459183229922230286) (lf 6376087583) (lf 6376087583)) (lf 3522847))) (node (node (node (lf 122887) (lf 3391835) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 8412643134799017001006) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 1022413882771505178) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404841) (lf 8117540252421261557782) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 783705509597364358) (lf 138550545121285) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 954875276826345526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 1022435875420307518) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919587536) (lf 8560226086891635212320) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410071) (lf 138552692867077) (lf 3825410071) (lf 3825410071)) (node (lf 12819325099) (lf 139652608032858) (lf 12819325099) (lf 12819325099)) (node (lf 729175) (lf 7231799294908138962958) (lf 729175) (lf 729175)) (lf 2056379)) (node (node (lf 52228882882575) (lf 139651801792542) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 139654084739174) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376104025) (lf 7305631310497920057364) (lf 6376104025) (lf 6376104025)) (lf 3440941))) (node (node (node (lf 1187975) (lf 3506535) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 138550545137716) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 1022431475360464928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 7969822186842263846938) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 16911876101) (lf 9731956877) (lf 9731956877)) (node (lf 3691421747) (lf 963875885856505914) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1044959922079203408) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 8191327237512327004198) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 138553767026788) (lf 14563942553) (lf 14563942553)) (node (lf 1482925) (lf 1144030867275546700) (lf 1482925) (lf 1482925)) (node (lf 104576584816600607743361050) (lf 8191048001141289992206) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227913)) (node (node (lf 87650737709102135901454371) (lf 1135002775152082988) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821735768226848774) (lf 1022431474018287628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 5973352481) (lf 8560280123490093989908) (lf 5973352481) (lf 5973352481)) (lf 3359031)))) (node (node (node (node (lf 286731) (lf 3293509) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 8412634126500250615852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 1044959917650018318) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 8117288050842128351254) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 8486430114392524308532) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439694991) (lf 1022431475763118118) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177933) (lf 6789194540624220913696) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 126456723202150) (lf 14161191059) (lf 14161191059)) (node (lf 12148056213) (lf 138554572750906) (lf 12148056213) (lf 12148056213)) (node (lf 9003002017000365523092) (lf 7010456379322219577356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549813) (lf 7969876249829001691198) (lf 16980549813) (lf 16980549813))) (node (node (lf 1810587) (lf 138550008184862) (lf 1810587) (lf 1810587)) (node (lf 106115691389089) (lf 1135024768069320788) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853205) (lf 7674674275065304383502) (lf 14832853205) (lf 14832853205)) (lf 3326229))) (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 7600869301964008489006) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 1022413882503069718) (lf 13893214411) (lf 13893214411)) (node (lf 131407143297191) (lf 7674701301061115166742) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835723) (lf 94566925910060) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 981886979388424246) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858316945) (lf 1022431476971077688) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 8191210140623480274976) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 138552155930631) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 981901279884951636) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415303) (lf 5682263785514463297550) (lf 135804250415303) (lf 135804250415303)) (node (lf 958521) (lf 8117540284307098763344) (lf 958521) (lf 958521))) (node (node (lf 34636831121431) (lf 112163071557662) (lf 34636831121431) (lf 34636831121431)) (node (lf 55530236715075) (lf 139654084608086) (lf 55530236715075) (lf 55530236715075)) (node (lf 52232909938767) (lf 8117540248023215046670) (lf 52232909938767) (lf 52232909938767)) (lf 3457315))) (node (node (node (lf 1171591) (lf 3539291) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 1135024765519183918) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 1022425977399590938) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461608) (lf 6125039693076896153626) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 927837190347636870) (lf 12885991478) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030849709) (lf 138552692867126) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 1022431477776384068) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367650955440) (lf 8560036937906308562980) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972893717) (lf 139652204896340) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 139653279121508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441764505) (lf 8117243010447808053262) (lf 119311441764505) (lf 119311441764505)) (lf 1148555360443678910)) (node (node (lf 86441664369572614550798350) (lf 138552827101214) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8412634141899923931268) (lf 1022395190134030348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778329) (lf 8560009907512451268628) (lf 778329) (lf 778329)) (lf 3457327))) (node (node (node (lf 1187973) (lf 3457387) (lf 1187973) (lf 1187973)) (node (lf 1417261) (lf 8043618184630142189620) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1044959918857977888) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 7969849208440028119066) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 17046741046) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 131954281758778) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237843) (lf 1044959922616074328) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056419) (lf 8191210149419573297200) (lf 2056419) (lf 2056419))) (node (node (lf 10404368998033136959498) (lf 138553901228134) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 1135026966555738188) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 6789122473134578204686) (lf 122610379350171) (lf 122610379350171)) (lf 3178765)) (node (node (lf 11476983971) (lf 105564659433516) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 1044959917515800588) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859683) (lf 6789095455934860443670) (lf 1859683) (lf 1859683)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 8412670155297269645356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 1022413882368851988) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229092) (lf 7674593214670058078230) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1135024765921837108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 1022418282294476848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676909) (lf 8117360113933724549152) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 16913006725) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 954875284074168396) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 7231844329804901122060) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 8117540274411494113342) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1319053) (lf 138550142418974) (lf 1319053) (lf 1319053)) (node (lf 12953460897) (lf 1135026967092609108) (lf 12953460897) (lf 12953460897)) (node (lf 139103053717709) (lf 8560117990604973473806) (lf 139103053717709) (lf 139103053717709)) (lf 3277079))) (node (node (node (lf 172037) (lf 3490133) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 138550142484526) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1022425977131155478) (lf 13893198019) (lf 13893198019)) (node (lf 9076870067985174806694) (lf 8560145016600784257046) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 138550008930348) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 112163071557686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 1022438074040942648) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040714415) (lf 8117450185926272122912) (lf 16040714415) (lf 16040714415))) (node (node (lf 84023517546404981246148614) (lf 138552290631758) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532782744) (lf 139652205379668) (lf 105565532782744) (lf 105565532782744)) (node (lf 135804116066455) (lf 7674512145478718750734) (lf 135804116066455) (lf 135804116066455)) (node (lf 729145) (lf 8560280160873489334360) (lf 729145) (lf 729145))) (node (node (lf 52231030448159) (lf 125357211287582) (lf 52231030448159) (lf 52231030448159)) (node (lf 97926090784102505085681668) (lf 1135033564565127258) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 6789077440436839301140) (lf 122610245099727) (lf 122610245099727)) (lf 3260709))) (node (node (node (lf 598023) (lf 3375461) (lf 598023) (lf 598023)) (node (lf 1400875) (lf 138554572652590) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1022407286104293408) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992018976014504) (lf 7231844337501482516506) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3288473615) (lf 116557158711350) (lf 3288473615) (lf 3288473615)) (node (lf 132504104607913) (lf 138553766740022) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698602707) (lf 1044959921273897028) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 8117504231320823922724) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 1026940570734198874) (lf 10268893333) (lf 10268893333)) (node (lf 1532085) (lf 17047617728) (lf 1532085) (lf 1532085)) (node (lf 977398781112287384) (lf 6493947546356924235790) (lf 977398781112287384) (lf 977398781112287384)) (lf 3162371)) (node (node (lf 2214846489) (lf 138553766739998) (lf 2214846489) (lf 2214846489)) (node (lf 1630279) (lf 1022405085738827788) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 7969822183543728963604) (lf 778273) (lf 778273)) (lf 3211569))) (node (node (node (lf 1253521) (lf 3482023) (lf 1253521) (lf 1253521)) (node (lf 11879686315) (lf 918839889180065844) (lf 11879686315) (lf 11879686315)) (node (lf 100949364644900102929465358) (lf 1022421580024102948) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958059) (lf 7969876230037792391194) (lf 1958059) (lf 1958059))) (node (node (lf 14027071633) (lf 954865384510095418) (lf 14027071633) (lf 14027071633)) (node (lf 31339638579237) (lf 1135019268766269498) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510599237829) (lf 6493893502061884063756) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859763) (lf 8191210153817619808312) (lf 1859763) (lf 1859763))) (node (node (lf 14698111115) (lf 16913399813) (lf 14698111115) (lf 14698111115)) (node (lf 34638307647519) (lf 138554572898380) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956933029675210) (lf 7969714093854136991758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293453)) (node (node (lf 1351717) (lf 864793394579718188) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1022405085873045518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876195) (lf 7674539171474529533974) (lf 1876195) (lf 1876195)) (lf 3309881)))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 1135026964408254508) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 1022425976996937748) (lf 15638012101) (lf 15638012101)) (node (lf 57731273252903) (lf 8117360108436166410262) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7453250302387237781643) (lf 112159246352414) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 1144039661758087220) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 1022431476434206768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 8117396142730743578656) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981044251920580612) (lf 17047224455) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 138552156880972) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215052822) (lf 7674638245168773726220) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 8560280146579838173246) (lf 7986798679) (lf 7986798679))) (node (node (lf 1810581) (lf 138550545121310) (lf 1810581) (lf 1810581)) (node (lf 4765294659) (lf 1144040763417215060) (lf 4765294659) (lf 4765294659)) (node (lf 1135028616763703500) (lf 8191210130727875624974) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3408159))) (node (node (node (lf 1220741) (lf 3473751) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 138551351427118) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 1022438071759241238) (lf 14698504331) (lf 14698504331)) (node (lf 7047258185) (lf 8117459187627968741398) (lf 7047258185) (lf 7047258185))) (node (node (lf 81605370651179753903570950) (lf 138550143131694) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715618958) (lf 125357211287606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823360118928) (lf 1022425979815510078) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507057856721) (lf 8560181050895361425440) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117657878806662) (lf 1026937272199315540) (lf 117657878806662) (lf 117657878806662)) (node (lf 11585104751532957909018) (lf 138552827969622) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076798001593970114710) (lf 6124994650483552600078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007675)) (node (node (lf 34636696870927) (lf 17047224350) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111478853827) (lf 138554573095012) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610177982670) (lf 5903651739295679725588) (lf 122610177982670) (lf 122610177982670)) (lf 3227943))) (node (node (node (lf 598033) (lf 3359079) (lf 598033) (lf 598033)) (node (lf 11745468587) (lf 927840484519755828) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 1022421579755667488) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811083) (lf 8191075029336124031002) (lf 811083) (lf 811083))) (node (node (lf 5435957261) (lf 125353251864630) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 17047715894) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1744981) (lf 1022439174492110918) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 8117423167627042734118) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 138553095938138) (lf 10805780629) (lf 10805780629)) (node (lf 1581237) (lf 8412670172889455689804) (lf 1581237) (lf 1581237)) (node (lf 52233044189211) (lf 7305604285601620901902) (lf 52233044189211) (lf 52233044189211)) (lf 3547567)) (node (node (lf 12953329809) (lf 17047617566) (lf 12953329809) (lf 12953329809)) (node (lf 56630687948871) (lf 1022418279878557708) (lf 56630687948871) (lf 56630687948871)) (node (lf 761937) (lf 8117423157731438084116) (lf 761937) (lf 761937)) (lf 3375413))) (node (node (node (lf 1646745) (lf 3473779) (lf 1646745) (lf 1646745)) (node (lf 11879686309) (lf 981890283963367476) (lf 11879686309) (lf 11879686309)) (node (lf 122609573945547) (lf 990882084619517988) (lf 122609573945547) (lf 122609573945547)) (node (lf 1663147) (lf 7674584212968361459744) (lf 1663147) (lf 1663147))) (node (node (lf 1543675923) (lf 1035930177802911802) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530132) (lf 8412679170193105797178) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311307415701) (lf 7231790286609372577804) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 7969885253729721565240) (lf 958565) (lf 958565))) (node (node (lf 10805797005) (lf 17047617671) (lf 10805797005) (lf 10805797005)) (node (lf 105565935583406) (lf 1135026966689955918) (lf 105565935583406) (lf 105565935583406)) (node (lf 9224371956382669815962) (lf 6789149494732342476814) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244303)) (node (node (lf 88255274414891845003001860) (lf 954868685662224428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 1022418280012775438) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 8559982887014198624278) (lf 1876069) (lf 1876069)) (lf 3473723))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 138551351410732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 1022435872199081998) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132933) (lf 7231844335302459260950) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 139650863104052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 1022421580158320678) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315497005) (lf 7010510433512864399392) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 117660630179926) (lf 10134659219) (lf 10134659219)) (node (lf 12416622757) (lf 1135032462905999418) (lf 12416622757) (lf 12416622757)) (node (lf 8117540287063797563540) (lf 7674521151578461880332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852433461) (lf 8117540271112959230008) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832328853) (lf 810742494416699422) (lf 14832328853) (lf 14832328853)) (node (lf 12953575601) (lf 8043744303011894837332) (lf 12953575601) (lf 12953575601)) (node (lf 6241820749) (lf 7674638246268285353998) (lf 6241820749) (lf 6241820749)) (lf 3227925))) (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 1144040760732860460) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 1022401787874983958) (lf 5302231115) (lf 5302231115)) (node (lf 131407277777063) (lf 8191183113528157863958) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887797121270128132100) (lf 16912523294) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221903) (lf 927843783054671926) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448841) (lf 1022421581366280248) (lf 5436448841) (lf 5436448841)) (node (lf 16175194319) (lf 7674701306558673305632) (lf 16175194319) (lf 16175194319))) (node (node (lf 117110136316053) (lf 1035940073541779532) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 138552291098702) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 8117540246923703418892) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 8191345268403510935620) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636831121435) (lf 105565598990366) (lf 34636831121435) (lf 34636831121435)) (node (lf 14161600707) (lf 1135032464785047638) (lf 14161600707) (lf 14161600707)) (node (lf 6376054863) (lf 8117504219226196017166) (lf 6376054863) (lf 6376054863)) (lf 3211553))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 8486430111093989425198) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 1022421579353014298) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388489) (lf 8191327228716233981974) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927820697673220230) (lf 138550545784884) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1369121227842846736) (lf 1035940071326974006) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6107619411) (lf 1130524465500487742) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587504) (lf 8117540257918819696672) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893719) (lf 138552693268564) (lf 5972893719) (lf 5972893719)) (node (lf 12819325083) (lf 1035953271506518116) (lf 12819325083) (lf 12819325083)) (node (lf 729173) (lf 7305586271203111387150) (lf 729173) (lf 729173)) (lf 1139548161054703836)) (node (node (lf 52231030431767) (lf 138552692867102) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840344261) (lf 139654890045542) (lf 125907840344261) (lf 125907840344261)) (node (lf 778333) (lf 7674566191972782178324) (lf 778333) (lf 778333)) (lf 3457325))) (node (node (node (lf 1253511) (lf 3539303) (lf 1253511) (lf 1253511)) (node (lf 12550791339) (lf 139650056765492) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 1022435873407041568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941731) (lf 8191183115727181119514) (lf 1941731) (lf 1941731))) (node (node (lf 10805715087) (lf 16912523318) (lf 10805715087) (lf 10805715087)) (node (lf 3959857203) (lf 981890284366020666) (lf 3959857203) (lf 3959857203)) (node (lf 51132995510293) (lf 990910671921840216) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023651) (lf 8560262118987189125158) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 139653278638180) (lf 14564139161) (lf 14564139161)) (node (lf 2072757) (lf 1135024767532449868) (lf 2072757) (lf 2072757)) (node (lf 104576584825607806998102042) (lf 6051252710184853962766) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260681)) (node (node (lf 11208532131) (lf 1144009974406823980) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1022435872064864268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 729121) (lf 5903651740395191353366) (lf 729121) (lf 729121)) (lf 3408183)))) (node (node (node (node (lf 548875) (lf 3342661) (lf 548875) (lf 548875)) (node (lf 8412526040113757855876) (lf 1135019267826745388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 1022399588717477908) (lf 7047159881) (lf 7047159881)) (node (lf 130307497435301) (lf 8191075027137100775446) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 1135020367875260468) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439662223) (lf 1022435873809694758) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177901) (lf 7010555469509138186272) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 16107700357) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 139654084378682) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 7969687071156861091852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443547861) (lf 8117450202418946539582) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805747853) (lf 139649519812638) (lf 10805747853) (lf 10805747853)) (node (lf 106115691323553) (lf 1144031967324061780) (lf 106115691323553) (lf 106115691323553)) (node (lf 139103053766861) (lf 7969822180245194080270) (lf 139103053766861) (lf 139103053766861)) (lf 3162391))) (node (node (node (lf 1597603) (lf 3375445) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 7896017207143898185774) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 1022418280549646358) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394310) (lf 7969849206241004863510) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758505101) (lf 1026915279751708677) (lf 13758505101) (lf 13758505101)) (node (lf 105015105872015) (lf 1026922976333217846) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595529) (lf 972878681226281016) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911023) (lf 8560145022098342395936) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 138552156414028) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532881064) (lf 1026937276158738516) (lf 105565532881064) (lf 105565532881064)) (node (lf 119311441649815) (lf 5903624714399380570126) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 8191327260602071187536) (lf 7852466233) (lf 7852466233))) (node (node (lf 52229017165847) (lf 113262583201822) (lf 52229017165847) (lf 52229017165847)) (node (lf 55530505183301) (lf 139654889914454) (lf 55530505183301) (lf 55530505183301)) (node (lf 52232909938719) (lf 8191345238716696985614) (lf 52232909938719) (lf 52232909938719)) (lf 3178789))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 1135026964542472238) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301387) (lf 1022431474957811738) (lf 121510062301387) (lf 121510062301387)) (node (lf 8855486620552901755048) (lf 6493974574551758274586) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187857) (lf 112159112134710) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 138552827101238) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698586323) (lf 1022435875822960708) (lf 14698586323) (lf 14698586323)) (node (lf 1085497268139327664) (lf 8117360116132747804708) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825475609) (lf 1026938371845161046) (lf 3825475609) (lf 3825475609)) (node (lf 12953542837) (lf 131956831944806) (lf 12953542837) (lf 12953542837)) (node (lf 119311374647496) (lf 8191029986742780477454) (lf 119311374647496) (lf 119311374647496)) (lf 1148555360443547838)) (node (node (lf 86441664369572614550765582) (lf 138553095569438) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8412670170696942895236) (lf 1022398488668962828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376071201) (lf 7674638249566820237332) (lf 6376071201) (lf 6376071201)) (lf 3506479))) (node (node (node (lf 1253509) (lf 3506539) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 1080966177230372916) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 1022408385884373028) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958115) (lf 8117423161029972967450) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 17046757430) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 138551351525434) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1022439175968505948) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056403) (lf 8117504237917893689392) (lf 2056403) (lf 2056403))) (node (node (lf 12550627475) (lf 138553901244518) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 1080989268585513036) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 7010483402019495477262) (lf 122610245066955) (lf 122610245066955)) (lf 3195149)) (node (node (lf 12013854883) (lf 1026915279751790636) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 1022398488803180558) (lf 127008023109831) (lf 127008023109831)) (node (lf 827491) (lf 7010456384819777716246) (lf 827491) (lf 827491)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 8412679162496524402732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 1022418280415428628) (lf 15638012103) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 7969741119849947774998) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624270987) (lf 8925921310) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 1135026964945125428) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781587041621250719886) (lf 1022421580829409328) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 7010591498306157215776) (lf 16980484301) (lf 16980484301))) (node (node (lf 7748434236364146507923) (lf 16913006599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 963882483328925772) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 7674566187574735667212) (lf 52232641372183) (lf 52232641372183)) (node (lf 974951) (lf 8191327250706466537534) (lf 974951) (lf 974951))) (node (node (lf 1810593) (lf 139649654046750) (lf 1810593) (lf 1810593)) (node (lf 106115288670369) (lf 1135032464650829908) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 7674701296663068655630) (lf 14832804045) (lf 14832804045)) (lf 3293463))) (node (node (node (lf 303109) (lf 3359063) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 864793394713935918) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 1022431474689376278) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 7674728322658879438870) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 837765197128482862) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 113262583201846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080978823360118984) (lf 999900278990553144) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192074449) (lf 8560172043696106668064) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83573018345606) (lf 963886877416013908) (lf 83573018345606) (lf 83573018345606)) (node (lf 864792845361676440) (lf 981902379396579414) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9076798002144061571270) (lf 8117234003248553295886) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7047159865)) (node (node (lf 17044242358287) (lf 126456722931742) (lf 17044242358287) (lf 17044242358287)) (node (lf 97926681079912863791333380) (lf 138554573013082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612375) (lf 7010438369321756573716) (lf 140202699612375) (lf 140202699612375)) (lf 3309861))) (node (node (node (lf 598021) (lf 3391845) (lf 598021) (lf 598021)) (node (lf 3154485291) (lf 139654084280366) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 1022408385615937568) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 7674566195271317061658) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 116557292929078) (lf 5435957263) (lf 5435957263)) (node (lf 132504104607889) (lf 139653278367798) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134419) (lf 1022431477910601798) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 8117540260117842952228) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 1026940570868416602) (lf 10805780631) (lf 10805780631)) (node (lf 1532077) (lf 17047716032) (lf 1532077) (lf 1532077)) (node (lf 119311374549144) (lf 6789095451536813932558) (lf 119311374549144) (lf 119311374549144)) (lf 3195139)) (node (node (lf 2214846481) (lf 139653278367774) (lf 2214846481) (lf 2214846481)) (node (lf 47834058006599) (lf 1022407284762116108) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241853521) (lf 8117396136133673811988) (lf 6241853521) (lf 6241853521)) (lf 3244337))) (node (node (node (lf 1384593) (lf 3359091) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 927847088434823220) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 1022424878559035428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1859787) (lf 6493992592248802672672) (lf 1859787) (lf 1859787))) (node (node (lf 14027202705) (lf 963872583764852794) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579221) (lf 1135020368277913658) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007239381) (lf 7674485122781442850828) (lf 134705007239381) (lf 134705007239381)) (node (lf 1728691) (lf 8560145035292481929272) (lf 1728691) (lf 1728691))) (node (node (lf 14698373275) (lf 16913399941) (lf 14698373275) (lf 14698373275)) (node (lf 140200686117051) (lf 139654889832524) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956933029675162) (lf 8117288046444081840142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326221)) (node (node (lf 55528894341157) (lf 8412553061706957799468) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093574) (lf 1022407284896333838) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892579) (lf 7969687076654419230742) (lf 1892579) (lf 1892579)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 8486529189186280128556) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 1022431474555158548) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798918) (lf 7010591492808599076886) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 116557158711326) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 1144040761269731380) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 1022435874480783408) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 8191183119025716002848) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840614172431630340) (lf 954875280248963148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 139651668508748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 8117423153333391573004) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798647) (lf 7969885260326791331908) (lf 7986798647) (lf 7986798647))) (node (node (lf 1810573) (lf 139650056749086) (lf 1810573) (lf 1810573)) (node (lf 5570601027) (lf 138554572963924) (lf 5570601027) (lf 5570601027)) (node (lf 1826911) (lf 8560145012202737745934) (lf 1826911) (lf 1826911)) (lf 3440927))) (node (node (node (lf 1351813) (lf 3490135) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 139650863054894) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 1044959918186889238) (lf 1679437) (lf 1679437)) (node (lf 7047258153) (lf 7969930271034297679894) (lf 7047258153) (lf 7047258153))) (node (node (lf 81605370723237347941498886) (lf 138550143148078) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 16107700278) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080978823360086160) (lf 1022431477373730878) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057856689) (lf 7969930276531855818784) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 1026937272333533268) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 1026940574693621850) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777753) (lf 6493929531958414721038) (lf 1777753) (lf 1777753)) (lf 2072827)) (node (node (lf 52228882915343) (lf 138552155930654) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747289283) (lf 139654084722788) (lf 117111747289283) (lf 117111747289283)) (node (lf 139652943790294) (lf 6493974571253223391252) (lf 139652943790294) (lf 139652943790294)) (lf 3260711))) (node (node (node (lf 598041) (lf 3408231) (lf 598041) (lf 598041)) (node (lf 11611234467) (lf 954862082686631988) (lf 11611234467) (lf 11611234467)) (node (lf 8117504253868195217548) (lf 1130507970812559392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811051) (lf 7969732114849716273178) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 125353386082358) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 918839889582719034) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 46734814781461) (lf 1044959921408114758) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056437) (lf 7969876236634862157862) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 1035953267547095140) (lf 12416393365) (lf 12416393365)) (node (lf 16980123829) (lf 8486457149184428113996) (lf 16980123829) (lf 16980123829)) (node (lf 104576584825608357357961290) (lf 7674539167076483022862) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3383707)) (node (node (lf 105563922038928) (lf 17047715870) (lf 105563922038928) (lf 105563922038928)) (node (lf 98530627489893313900199942) (lf 1022421578413490188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6241787937) (lf 8191210134026410508308) (lf 6241787937) (lf 6241787937)) (lf 3391797))) (node (node (node (lf 1646761) (lf 3506547) (lf 1646761) (lf 1646761)) (node (lf 97318390243469) (lf 1026926280237154356) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 1022438072698765348) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023323630321834) (lf 7969732118148251156512) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812111379) (lf 138550948438074) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 1080981570796044346) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134704738771093) (lf 5682272791614206427148) (lf 134704738771093) (lf 134704738771093)) (node (lf 958549) (lf 8191246182614638837816) (lf 958549) (lf 958549))) (node (node (lf 1319067) (lf 17047715845) (lf 1319067) (lf 1319067)) (node (lf 139650863194298) (lf 1144034165944696910) (lf 139650863194298) (lf 139650863194298)) (node (lf 1810525) (lf 7305658328797149446158) (lf 1810525) (lf 1810525)) (lf 3260687)) (node (node (lf 88255274414894044227608580) (lf 963875884916981804) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416071) (lf 1130507969604599822) (lf 5436416071) (lf 5436416071)) (node (lf 57731139018789) (lf 6125039690877872898070) (lf 57731139018789) (lf 57731139018789)) (lf 3506491))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 139650863038508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1022438071222370318) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644037) (lf 7674566193072293806102) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 1022424878693253158) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 7969741125347505913888) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403094675) (lf 125357211574372) (lf 10403094675) (lf 10403094675)) (node (lf 12416622741) (lf 1144039662160740410) (lf 12416622741) (lf 12416622741)) (node (lf 9003002018649834406036) (lf 8117243009348296425484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549861) (lf 8191327247407931654200) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269901) (lf 105564659351582) (lf 1269901) (lf 1269901)) (node (lf 12953575585) (lf 8412679184486756958292) (lf 12953575585) (lf 12953575585)) (node (lf 121510733455565) (lf 8117360104038119899150) (lf 121510733455565) (lf 121510733455565)) (lf 3277077))) (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 138554572636204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 1022405086409916438) (lf 6107537483) (lf 6107537483)) (node (lf 135805324288199) (lf 8560117995003019984918) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887797121270329483268) (lf 16912539678) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015105904807) (lf 954865381221548086) (lf 105015105904807) (lf 105015105904807)) (node (lf 12396576851988690042896) (lf 1022424879901212728) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16175194287) (lf 7969849211738563002400) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295670933) (lf 138552155930629) (lf 14295670933) (lf 14295670933)) (node (lf 3825655861) (lf 139651802726478) (lf 3825655861) (lf 3825655861)) (node (lf 135804653084887) (lf 8191345237617185357836) (lf 135804653084887) (lf 135804653084887)) (node (lf 974905) (lf 8117504250012521594950) (lf 974905) (lf 974905))) (node (node (lf 52229017165851) (lf 138550947823646) (lf 52229017165851) (lf 52229017165851)) (node (lf 8338874188302428700867) (lf 1135033564296691798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376054815) (lf 8191291195521168441358) (lf 6376054815) (lf 6376054815)) (lf 3244321))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 1080977171944161326) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 1130507970409906202) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 8560262110191096102934) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7600842263877932630150) (lf 138550545121287) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1369121227708629008) (lf 138552155930678) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5839151123) (lf 1044959920871243838) (lf 5839151123) (lf 5839151123)) (node (lf 8892402629997261095088) (lf 8191327234213792120864) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797333) (lf 138552692867079) (lf 2214797333) (lf 2214797333)) (node (lf 12550758555) (lf 131956697727076) (lf 12550758555) (lf 12550758555)) (node (lf 729161) (lf 7674521152677973508110) (lf 729161) (lf 729161)) (lf 140204310257855)) (node (node (lf 52231030431759) (lf 981902372551442462) (lf 52231030431759) (lf 52231030431759)) (node (lf 125908377247941) (lf 17047716080) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376103969) (lf 8117288049742616723476) (lf 6376103969) (lf 6376103969)) (lf 3408175))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 11745452171) (lf 864793395116589108) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 1022438072430329888) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 7231979445490303877146) (lf 2056429) (lf 2056429))) (node (node (lf 11879456911) (lf 16911876103) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 1026926280639807546) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 1022438076188426328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 8117396151526836600880) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 139653278654564) (lf 1269787) (lf 1269787)) (node (lf 2072749) (lf 8412697194487219961932) (lf 2072749) (lf 2072749)) (node (lf 122610379350227) (lf 6125039686479826386958) (lf 122610379350227) (lf 122610379350227)) (lf 3293449)) (node (node (lf 11476967587) (lf 7527082324569524437036) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 1022438071088152588) (lf 127008023060679) (lf 127008023060679)) (node (lf 663585) (lf 6125012669280108625942) (lf 663585) (lf 663585)) (lf 3424567)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 8412643133699505373228) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1022405086275698708) (lf 13490512069) (lf 13490512069)) (node (lf 134705543946405) (lf 7674584207470803320854) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 8412670159695316156468) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 1022438072832983078) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484325) (lf 7674638256163890004000) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 16107700359) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 139654889685050) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 6493974566855176880140) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 8117459209618201296958) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319061) (lf 95661135872030) (lf 1319061) (lf 1319061)) (node (lf 12953526449) (lf 8412697198885266473044) (lf 12953526449) (lf 12953526449)) (node (lf 14832853197) (lf 8117396132835138928654) (lf 14832853197) (lf 14832853197)) (lf 3211543))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1135006073821233198) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 1130507970141470742) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394278) (lf 8117423158830949711894) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13758734477) (lf 1026915279751708679) (lf 13758734477) (lf 13758734477)) (node (lf 131403384938639) (lf 138550947823670) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595473) (lf 1022435875017654328) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718415) (lf 7305793446681575456800) (lf 17114718415) (lf 17114718415))) (node (node (lf 84022336846697872777953286) (lf 139651668041804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565532881048) (lf 131955623985236) (lf 105565532881048) (lf 105565532881048)) (node (lf 135804250415255) (lf 6789068429939049660430) (lf 135804250415255) (lf 135804250415255)) (node (lf 860249) (lf 8191345275000580702288) (lf 860249) (lf 860249))) (node (node (lf 34636831121423) (lf 116561118134302) (lf 34636831121423) (lf 34636831121423)) (node (lf 55531042054213) (lf 8486529214475047567450) (lf 55531042054213) (lf 55531042054213)) (node (lf 52232909873183) (lf 5682272796012252938260) (lf 52232909873183) (lf 52232909873183)) (lf 3195173))) (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 1135032462100693038) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 1022438072027676698) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 6789122479731647971354) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140973581) (lf 112159246352438) (lf 1140973581) (lf 1140973581)) (node (lf 132504104607917) (lf 138553095569462) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 1022438074846249028) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 8117396144929766834212) (lf 958563) (lf 958563))) (node (node (lf 5972959257) (lf 1035945571099918422) (lf 5972959257) (lf 5972959257)) (node (lf 1581243) (lf 138553901711462) (lf 1581243) (lf 1581243)) (node (lf 977398781112287384) (lf 5903651735997144842254) (lf 977398781112287384) (lf 977398781112287384)) (lf 1148555359906676926)) (node (node (lf 86441664369572064459407374) (lf 139652607197214) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172895966150788) (lf 1022399588180606988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778321) (lf 8117360107336654782484) (lf 778321) (lf 778321)) (lf 3522863))) (node (node (node (lf 1384581) (lf 3539307) (lf 1384581) (lf 1384581)) (node (lf 11068532859376786292772) (lf 1135009372758818868) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232104501263) (lf 1022413883442593828) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056431) (lf 8191210137324945391642) (lf 2056431) (lf 2056431))) (node (node (lf 14026940557) (lf 105565599604794) (lf 14026940557) (lf 14026940557)) (node (lf 837768498751226002) (lf 139650863153210) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530389) (lf 1044959922884509788) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 7969849224932702535736) (lf 2056371) (lf 2056371))) (node (node (lf 14698111123) (lf 139653412855910) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148511) (lf 1135032464113958988) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066907) (lf 7231844330904412749838) (lf 122610245066907) (lf 122610245066907)) (lf 3244301)) (node (node (lf 12013887651) (lf 138550008266796) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 1022399588314824718) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 843875) (lf 7231817313704694988822) (lf 843875) (lf 843875)) (lf 3227961)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1135024765384966188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 1022421578950361108) (lf 14027399365) (lf 14027399365)) (node (lf 9003074083391570215076) (lf 8117315072439892623382) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476885643) (lf 102263507337246) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 8486529193584326639668) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297806) (lf 1022424879364341808) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484269) (lf 7674674284960909033504) (lf 16980484269) (lf 16980484269))) (node (node (lf 1220629) (lf 16913006727) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 981896881838440524) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151174) (lf 7969714092754625363980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974935) (lf 8560262132181328658494) (lf 974935) (lf 974935))) (node (node (lf 1220749) (lf 98959670804510) (lf 1220749) (lf 1220749)) (node (lf 869299194036617376) (lf 1144039663905570900) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16980353237) (lf 7969849201842958352398) (lf 16980353237) (lf 16980353237)) (lf 3326231))) (node (node (node (lf 565253) (lf 3408215) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 1135009372356165678) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 972859989528608790) (lf 13893197963) (lf 13893197963)) (node (lf 7047274597) (lf 7969876227838769135638) (lf 7047274597) (lf 7047274597))) (node (node (lf 43433863667727) (lf 105564794298414) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 116561118134326) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 941365585509941392) (lf 1044959920468590648) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132507192074417) (lf 7674737335355692335136) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963853893275631750) (lf 963886877550231636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 1026938375670366294) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 5682272792713718054926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872483031964266987576)) (node (node (lf 34636696870935) (lf 16107700254) (lf 34636696870935) (lf 34636696870935)) (node (lf 97926681115941660810297348) (lf 139654889947226) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612367) (lf 7674521155976508391444) (lf 140202699612367) (lf 140202699612367)) (lf 3162407))) (node (node (node (lf 204817) (lf 3424613) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 139654889586734) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 1022413883174158368) (lf 121510062301325) (lf 121510062301325)) (node (lf 892971) (lf 7969714100451206758426) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 117656670355510) (lf 2214731789) (lf 2214731789)) (node (lf 7084346957107568115856) (lf 138553900974134) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698569923) (lf 1022435875957178438) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 8117396146029278461990) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 1035947770123173978) (lf 12416393367) (lf 12416393367)) (node (lf 2072763) (lf 1135020369485873228) (lf 2072763) (lf 2072763)) (node (lf 119311240331416) (lf 7010456380421731205134) (lf 119311240331416) (lf 119311240331416)) (lf 3227907)) (node (node (lf 1297054836638023696) (lf 138553900974110) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 56630151028807) (lf 1022408384273760268) (lf 56630151028807) (lf 56630151028807)) (node (lf 761945) (lf 7231979442191768993812) (lf 761945) (lf 761945)) (lf 3260721))) (node (node (node (lf 1646737) (lf 3391859) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 954868686199095348) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 1022431475628900388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859755) (lf 6789140497428692369440) (lf 1859755) (lf 1859755))) (node (node (lf 7674638256168252850316) (lf 981886982274367546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 7896161328929044070458) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 7969633027961332547596) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056518695862450) (lf 7969876246530466807864) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983751221386) (lf 16913399815) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200686117039) (lf 1135023668155023438) (lf 140200686117039) (lf 140200686117039)) (node (lf 9224371956933029609626) (lf 8191075022739054264334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 1135009372221947948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 1022408384407977998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859779) (lf 8117261029244364079126) (lf 1859779) (lf 1859779)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 1080989266438029356) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 1022435872601735188) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798886) (lf 7674674279463350894614) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887652990688889487364) (lf 116557292929054) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 138554572701748) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523156041) (lf 1022438073504071728) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449731119) (lf 8560118000500578123808) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981059645284720644) (lf 963882479503720524) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855638) (lf 954876383585796174) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110882003) (lf 8191210129628363997196) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 8191291225207982391364) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889287708812) (lf 12885344286) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13356277955) (lf 139654889898068) (lf 13356277955) (lf 13356277955)) (node (lf 6376087639) (lf 7674728318260832927758) (lf 6376087639) (lf 6376087639)) (lf 3473695))) (node (node (node (lf 1613957) (lf 3539287) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 7822338317239982850094) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 1022405086678351898) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404901) (lf 8117504223624242528278) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81605370723245044522893318) (lf 139649654775854) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 16913006646) (lf 1450033) (lf 1450033)) (node (lf 1080978823225868432) (lf 1130517868430622782) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057660081) (lf 8117504229121800667168) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 1035944471454072916) (lf 1677910037) (lf 1677910037)) (node (lf 11585104749883086422042) (lf 131956026638426) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 5973401685) (lf 6789077437138304417806) (lf 5973401685) (lf 5973401685)) (lf 2089211)) (node (node (lf 52231030431771) (lf 1035941170838618142) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840311491) (lf 139654890029156) (lf 125907840311491) (lf 125907840311491)) (node (lf 139652943790286) (lf 6789122476433113088020) (lf 139652943790286) (lf 139652943790286)) (lf 3309863))) (node (node (node (lf 598057) (lf 3424615) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 981883680853508148) (lf 12550774955) (lf 12550774955)) (node (lf 8707800064226900869260) (lf 1022424878290599968) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 614443) (lf 7969786158045244817434) (lf 614443) (lf 614443))) (node (node (lf 5436088337) (lf 126452763508790) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497287824) (lf 927847088837476410) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 51133264076869) (lf 1022435876628267088) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007267) (lf 7969885243834116915238) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 1035953267681312868) (lf 14563877013) (lf 14563877013)) (node (lf 1581229) (lf 1080980472492359756) (lf 1581229) (lf 1581229)) (node (lf 104576584825608357357961242) (lf 7969687072256372719630) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178761)) (node (node (lf 1335331) (lf 7600842279266732589100) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1022424876948422668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 761889) (lf 8117504222524730900500) (lf 761889) (lf 761889)) (lf 3424565))) (node (node (node (lf 7379454317793767374980) (lf 3252619) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686285) (lf 1035933479491911732) (lf 11879686285) (lf 11879686285)) (node (lf 122609573945543) (lf 1044959919126413348) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941613) (lf 8117306070738196004896) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 139650460065850) (lf 3422724115) (lf 3422724115)) (node (lf 12416622771) (lf 1135024766324490298) (lf 12416622771) (lf 12416622771)) (node (lf 134705007206597) (lf 5903633720499123699724) (lf 134705007206597) (lf 134705007206597)) (node (lf 958517) (lf 7969930289725995352120) (lf 958517) (lf 958517))) (node (node (lf 14832378011) (lf 17047715973) (lf 14832378011) (lf 14832378011)) (node (lf 1144019871287689390) (lf 1135032464248176718) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6241869909) (lf 7674593210272011567118) (lf 6241869909) (lf 6241869909)) (lf 3293455)) (node (node (lf 125905692565667) (lf 981890283426496556) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 1022424877082640398) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280644) (lf 6493974572352735019030) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p27330 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81a2bbc7410aed15d63a0857486971d0c1a5457b8e8215ea2b9c7410ae515e63a0857883e317e40f843a78bee0e9a063c04b018d032e02580ca8c6717d43194137809a04da09dc04d027504e602681388193012c06440c38096030a062c04b018902c601c80b0825300ec0944135809a04d2309c5f30c2518c62fa86308c5f17d4317462d8bea18b2102c03d0409083601e820c841300f4104420b807a082a1e5c03f07950f2601f83c8879f00fc1e743cd807e0f321e8c03f07a118562f986148c2f17cc30b47458e7a1d12813c04b204d3ea63a08fa8a02f00f480b4fb58e823ed2424c04f10913dbe01f8f6e90d321a433047538ea6004a819cffb052940c60618093205f025433e502d87e617dc1d286f6a0571bdc08a90298cee19d404d8f8ea04f03a423e9024874711e41d183f0a04b025406250238e721cec58050218d0607d4137501f8bf219dc1048284a03b10942508472a037132c2845019882610641d34e818d4a10ac24b4dc99d02372417b8e9c9b873714696846b1b85405e033801f041135be6b78e05036a394a72cce591c1606d46ba50158d4a12a436450138d4a12bc36450118bde1a7438e82110c3d403e31a82bf0d8940363f087c590e61f12805c6a50d893cee12c8f3a84e709cc33e50098d421b12413c873104d401e00b80150ae205da802c2ef0ded400e39d825906da0ce2800c2f910b3216443987e09fff19cc3644ffd9d4a17847534ffb8f961fea7fccd6b05ee34b2410c8210db13fde1158c909feb0a6c150834a9fd301847f480a69fe71a8c3a54ff18d4218ba7f7c6a7059a1b1242fc85f110e20927f6c87310b10dfe39f874305420dfa3b1c87f0ec6018214ec29d04411e36446878c9fd721844234cbf82c232fa43bc89110ee1b623c1c88f0f053fa63b687609fcf03ec0984fe59fca15fc2c08b609fcb2dac2c28b929fc7056409a4fe185ca0b9c53147e7910e1f9a7efc70310f3221c43c86d88fbb22443ee4777911a1dda7eec8610ff53e261b68ada8c3b1c6c28b8f890c391db6447876c997f03c403f4955997e179c62e495381e601fa416c95512a601fa274c82d09d1259e79e87e48f6321fc3d8496592ca259c03f4fdb81d201fa7ecc16500fd3f5e16683969fab0b54169807e9fa70b2c35382b89f7b0cf43cf85648a1b08cc0fb45058a0a1b842864f918e8215dc2ba86711f7920e639f86b11f211ffe39c82e702d23d142af879f8ffe200c42541cd8f3e11d42f085e70a36073441c88870f391e7e4128827110e21cc41c879f0a3617940e64fd18e7e1c84354874a9f671c7c7d94f858e823e127e7c73d0e12165c3a24fcd81e207727e5c887107120a642888289f9303d403f4fc790061ffa7e2c2c905693f0e16482b89f831fa4430c87310c13efe39d82e706de0ce27dec6e70ea13eee262859f0ab93ee639d81690b461582170c07d05c13e2e2f78f8a9f6f039c0624fb58cea1bc42bc4fb3825a0c8a7d8c3db0c393ebe1de802e9f5b12a424a4fab883601fa7d4c42f099a161c2bc4799911a1e627d3c7a90ecb1d9403047ef90fe1fba7d2c24b0ca121a6434889110451fce42687f29f47131428c4fa18d161b0a7cfc6a70d9121ae43586609f3b1a8c3a44437886a10da7cdc6a70569210644988409f331a8c3a74f97821a04ea2a8c53f0a3115362a6807b0aa10b7626784d1005d0b6616e807505b110de352867c886710dc219802e8c4317bc3104f958bea1aac1f687250c653e4e39187489f230de43a54867848a08fc30948498bea17e4110475d8eba219c33047c78cc20a4443488910f8d1d663ac884890872244421442d886210b40174f8f8bee17e4017481f90e6207a3e7c4c30b0615723adc75b0f9d1f263e4888710bd3e3612c8290865f0cbc3304f8b87b618827c4c86110e620ea7c3c25905ce0d027c2c7090b121d123e5c8730f953e0e08281288ecb21c43b24f81873e0fc2227c03f011e113c0584f7f807a08fc0f282089efb134c2ba4f7b81ae075a084c10b02121bda7bcc51f0a4e1bda7aec629082a3d72315c5f50c5619f27bbc1e5040d3dd6125864e9ee701441d1842b07dd3dc623d84b69edf17cc2fb83ca9ed73a8c2008eac84bf097c33e874102ed3ad67b58eb508063b0a757ceaf07fa0fec7584eaf9d6e100c7574f6d8d221a2c3264349854e0d240f582689ed7102c2038eb0891312247b483f507e611fc1cf845a9ed3103c208845a8913122479b425f8e86097c33e4f5d809e3d727b3c04f048601fa7b2c37b0d620df27b1ce810ad639fa7b0c5710cf93d7e217867c9ebb088c01683f29eb7104423f84bc9eb3014420a807e9eaf0e3c13f82e09eab1f4c3d7c88f0f5d3d460278f509ea708fc02781e504453d46111801900fd3d3e02782410449203e446880e9e9b0d040e787f78fee22443cd4f4b8d620ddc3a541cb86e202dc0e54f498db20ce4410c879110e1fe23fac8210cc21d6443644bb91261fd225ac4b500ee12ea224c4a1084a1122301c5ed0e061a0c30146118be618427a3c741085e15e27a2c16906813d0e3a084d30b6610d42b94f418e82134c2d984350af53cfe2f983c70c2d3cf644887f69e770b9419c460383ea180a197c89110d10cb6197807906593ce639c816906793cde1d183f69e6b169421283db08e1192e039807905c11926324807d0c95) (q (ReplayFast.packedGroup 6 0x117a88ec1550271446e07280c8a23306d46b6511786ae0d3c5a8511586f2099441c86e90695444e3b88786a22309941a5510f821a04da886c2e3063d442e2f08446a2131c4437b51078d561c941f6862ca20b1084329510383ea1c0c300510185c621e287fc65f068143f62f688788677212c7e3833aa1f71c5443c50f986e2096443e50f782d20cfa87ac1f505f143ce261855ea1e310a434f8476a1df1aa431950ed884e3ee2875c0b7084a0a543ad8660a1431aac85050e98e1e1842873c089005d42c635890b08aa304b42a850e582a604d2101c2030c25438e392862ea1c31c747e0c21120223f0418e4b0d86de2c3279dc69f1e75437e82a906d0a310a4e05b869f052530de61b908ca1bb06840d28e2ca1b71e1408c4fa79f4e075a86cc2e71f65435e03e80790aad43562f7871d20f5434e05b869f203943468468518a19f04b438f84c10aa13e8e0968fa2a19b04b438f8fa2a19710a405b869f08e54326173833aa18f056409c50c5885616ea861c6350c2543060b18557217f01dc0ee50bd8e22049c28350bb8a0e141485cc70d079542de2658506a16b058419950b380e612fa858c3770ea142be3c1875ea15b01cc2ab50ab84ae0b9419f50a9909a1fe2853c50b02c610642aa50a5885e163c2bc42e985d21bda851c093019542861f68490a13f1c843548748a13b1a6405784608e0b1c1443c509b804a0bba84cc16904b20cf284bc4cd0a0542560f48204a1270e7c1f750918b0e13348309045078e10842aa815f0a153ebe09382eb1f5e142a847c6810a7e1c04260858510630ec42738447103e20c2846c83d0db1422e37d84c50a8241e2844c6a90e4218cc31682450ca507b62fa85251ef218b431981ed210f091410f50858766420e4008060a1031a3c3838744a0ff1bec2ff507d910e12521e2c691078a184283dc7590db141663479058a0f30ec483150778122030a83ac1650aa941ce128864ca0e30944328506f85720aec1318222a0db3f2c422506b8122032a822c691208941a626583c70b2a140a833c7610fb20b12832c6371f771a047dd50638b063fd43e75061899a161c1e38502a0bf04cc82ec78d0ead416e3868610a0b31c1c30850578122031282ac581084e21b2829c58720a313342b9504f8d623e4a826c37720971ac43a7504985ca0d02823c6910e1a41161e386108d2b1a542c6874490f7128443d504381d20322820c827108d40fe3578f928b271a542c98744a07b14942aa503b8d2a16643a25039884e157281bc247041940d6127864ca063130c80fc4290ab93fd6273882f10893fa608681348ac3109c2b04fe78ec23ef63ec82c69f770ec42ff4fb184b20d027c3c24f0ca13d5e35787489e9b20947e585169e8b039c0644f3b84aa215a249c67109253cd61cf83f29127224c56c4cbf865e2172449c36115791f3e21387ce839b16a40e6489180623fa2447c73b1f79223639d8f4c910f012c81848858be6407a30ec5ef0c391ffe1b787fe90ff1c6c7d8448980a2122243ec73b1e8921ee34d8f3490eb1d0c7fa48738e763cea438c0451fcd0a76027829c90df093465f486d8e723eea286c0350a1921ae1b68f868f9f1ce43e7485b883a3dc242ac0ed1ead0cf639d833c8bff17b42ff4119806604620fcc03503f107ee01a81fa83ef00d40fb43b9806e0ee21dac03707690ece01b83b2876f00dc1db40a38062028a052c0310149027e018809e814300c405040a78062029a099c045026504c60228130825f0114097411d8066047205cc043017102f602180bc8177010c05d40bf808602fa10ac0470429085e02382168427011c109411f8066047a0fec03503f908660238218823700cc08d43df80920f7a1f0c04907c10f7602483dc87cb01241f243e380920f8a30fc5ef0c3d214644888548ed3224c3b448359126216a40ac89310691f8e44987e28f7b21c43de47b390e21eca3b8c8710ee11f5e43887d68efb21c43be481390e22052009c87f0025202643f88088f7721fc3dd479190fe1e423c2c87f0f09200e43f88128fd7200c3f547a390061e8a41ec851107920ce42888328f4321443d0485790e621aa0f1c87303c5213644388848fbf221c3ef482f910e20ba406c88710ad2006400880c905720044154819900220623ecc84d0fb11efe42687be8f6b21343da4755911e1d52403c88f100d1d4e44687528f6f22343db46d990fa1b623d5c87b0db11da643a86d88cc321bc330476790da19820f1c7ab03c501863b480608ec31d9c030475f8ec201823abc75f00c1004e3ab80128eab1d5400943398e760ce21a0c73b06810cee39d833a867f1cec19f45618e7215822b2c7390ac9157639c855c8abf1ce42af45638e72158a300c5ed0c010e8e02883a2a04b012c81250198bee40627f1c04d1fc53fce39f8ff29f6f012c7db4ff18bea3fc2740c4a91d01405634590149fa7096c7e94f998e7e3e627cec73f1f393e4e39f8f9290cf17cc4334f8380763e0a7c0c0511f013e5e0268f969efb1d047be4f77847e3dda1a4c09706913d761228f5c9e971cfc7a5421f809e087a110c04f0441088e0278222844f013c11343f380a20fca1fbc05107ed0fc602883f087df01441f743f580a20fd279bc0511e6d1d3639f874c8e971cfc3a5474f8e7e1d3a3a4c73f0e911d4639f8750844b013c1124207807a) (ReplayFast.packedGroup 6 0x1e402e805f18b6317431f854d0796136c27684f308561a2c37b84610cfa07bc046802f05da082473c811b03c21e043db8216930b17147554695862a078410b43d787ae07b42a6451f80aa014c3a981e104463a121f4c08322850f5e1df846702b2380c0af8dc101f6059474a807300b60fe462d8c5d09b60f5c7568f6b080e11fc241848108f23a847558d6d09f20e7c0e183e507960fa43bd80bb0102020c68880b104ef1a4c33e82770c250fa607d805d0f0a1e4408e8327025d0f966e0805d00b610f422a8d110106046c88980a087af0efc23381ed02be37040b28e9502b2380c039806500da01e41fc8c5b18ba0f5c25f86510ca610ac3558691078e1c3430b867d1d4245440f383fb1ada3a8c23f8eab22963d74285808105b90f5e6e08e9507f21a9435d86c1072e0f5c75183fb1d4213cc27c874516aa3f443a5864f0dd2182c1878e7905ee2a0a1ebce0308fe120c755874f1ada070c4dd43bf83da059474a81591c0601cc1fc81fd1d4a0efc750840707f63ab475183f50c523a1418a84bd0d820e5c7e88ac0877f07b40fe8ea500e60fe425b83d7005a0564701815f1b8203ec0b28e9500f201741df83e50ede1e1408c82f105ee082473c43e583da07f475284551a220f5c21e802700e6016c0508083018a35b21ebc3f903da424c7b581fd1d4a0564701815f1b8203ec0b28e9500ba016c02f8265087a115468883d7079a17ec3058e7905ee04643c387710f66028400581fa87af057c0f681fd1d4a1154688843d07f2424c7b581591c06370407d807300f2017402d805f09b60f1c08d86530f0e1b043eb87711d1a02840408083058a35b414380c684cb01cc25b41fd87f20ff42018ea321263a820f6c15f1b8205940ac807307f2152c0f681fd096e3a941fe84031d463a841cf83c883db143c0ac8e0302be370407d81651d2a01e402e805b087a3d5475081ed04ca3a9422a8d1107ae3dac29284831d5635b40e18083228e21c21ebc4a908ce143c02e805f07f20fa432886531d4618642fd860b1cf20bdc08c87810f0e203c3d983e5002207ea132c1ed08563d54750854b02be37040b28e9502b2380c032806d00f20fe462d8c5d07fa102c7518ead0a4214ac292839f07da3aac8a283cd1eda194437b860b0d4a3a0473c867d01260bdc0f7802f02260bb4728822303723a1418a899683db3d54750854b0a1e0564701815f1b8203ec0b28e9500ba017c1fc81ed1d4a0ff42058ea31d5a0e7c7c083cd0c5217ec3058e851cf20c540f082f7026607ec3da879483db3d54750854b02be37040b2815900e601e41fc844b08a6115425e8d1103da3dac290852b0a4a0e7c7c083cd22821a8431781eb07ae099410f82971d190f5e0f580790dc6184c10f806500da01e412d8267040a0bb4017426583d63aac74a8e0318b6317437b821f0c1e1c3c12d82a91cf235b417b826d038626120f6c4551a22114c225845118b6317436086b51d1a19f41cb81ed164e1c8c3a541ed83da1b6c39185270d2a3aaa0f6c43d1c060fe462d8c5d1fe644dc75585251d460f5c89f874503da0f3431f8b4e83db147c37b80fb07f200ac1df864f03de017402d805f03da0a1c13282c505de1f5417890daa27f016c02f83f90c0e4514327802d0c66087c14382a9058a35b43e98083227d44de2ce86950dc245141cf853a9eab057c6e081651d2a0564701807300f20fe420383fb08063ab47518ea50a56149475583e9097a1b047ce8397164e1a547aa86291d0a0c545604f5587e2193c01686090e1e39e411182f71d0a0c5452c46958b422d0c34a8b5487d30fb4254865083fb143c701846707f245341f48ea503fa39e489b8f5487d30fe41fe840307d23a8a8a6c3f91d5a3dac20383e987d20f2475041fd87f212fc74a82f70a1e380c23386c11d1a07f47aacea107f63a8c24185251ada3aac8a685c51d5107f61fc83d1079217ec01381fd04d609b40588d1083fb016c02f81fd1eaa0b1a8a8c3f90952120c7518f6b07f6194c3058ea0a29f020c05e514d80ba016c0e188710f261df489680bb1ca2020c0c48d1088af115c22c8ea508063a828a5c4671d560fe422b84511a223a841fd8ea3090635b4041914b00f205640b2815f1c063a546e08f5d07da19428a5cd6d087a3aac1fc91490b2a153a7aec05d00b6070c07d80bb0ef61e4409783151eba3a128a4c08300b614b470181c3228702ec89f8778a2830fe462d8c5d097a12dc345867d0d6a1a841f88f6a893f017402d83f908ce0ff424f84091d463a9c1cf83ef0a1e14b42928e031d5611b46b6914320d645047285147a27e1e3a8a1cc5d18b60ff475184091d4e0fe41cf83ef0a42102c7568f810c4e451437b86230c52014401f91431ca20244089802f04c63edc15a51458c0e13e41e6514387fa3a8c2048ea707f20e7c1f785251d5614b4701850f00ba016c8a0c103037204c489e878f1a2244fe3b680a0a27b022407180c4a277091c10451398492081a078c0f122513eae01f8faaa26f182c1e85135811202c2899c4c509822e4a898c7170a86167c28b512f81a60344747430782ba0c1c19a512d810e02ea895c0df01aa35a2894c16103b9449e66b8c8d0c3633aa1bfc0e705420dfc443512582ae0cca79ac40f1e6909d613a82d6a24707840fb427d84fa081a890c2a101ce0b5a88fc03f0072))) (q (q (ReplayFast.packedGroup 6 0x7b41fc8c5b18ba0e64750840707f63ab475181f9074604a418683030dee14842a743a3849600a4084830d0c1208221ccc0131cf2028c75381ed07f2316c62e830b025200ac1e6860b0c1e3dac08481f98a56153a02ac23f043d014e26d913f0bf60ee41cc83f1095e1942009c98f1d420fec751851f04da114c1d18dc1075a091474281e101463a9c0f6805b00aa014c02f850d09ee3aa422280a70ede1ec40fc83ab0242060c72880850026040c255450d931e3a841d18dc104da016c7d5898f1d42147c1368453074637041d682451d0a07840f6805500a6017c3b7876b0f6214340fc82f1075604a407c81070ea602147284fab813e029c04284451ca20614754498f8a3e09b422983a31b820eb41228e8503c2028c75381ed00b6017c27d898f005604a417881f70f621dbc04f8085030639424c7c05b00be0fe486d43ad8076028c75381ed07f23d6403f8ea3009e0fec7428ea103c213ec1d643a38746112a3d6c05d00b6017c0fb87b50f121dcc278c1190012027a1d6c05b00be0fe402580211ada0f3404185fb09e10e8e28f845304da07b426d83eb07460eb475183fb1d423eac026804b1c0635b407d8083077d0e8e02e805b0016003c1d143ad88a6147c0f6805104da0fac7d58ea100ba0eb43c387ac8c8345046b643ad80b6017c3b887b3014e0eb40fc43eb80ba017c12282511d0a3a540f082f7023e0fac0fb451f84da028c753805d00b6017c1fc8ead1ed6101c750839f0896136c27d8dc10a3e1dbc04f80a70012002c21e811b07961e1c2fd87b303f1147e0518ea7080e3a8427d8dc109b607b402e8785023603e407d84ab9c0614b409b445384da028c75381ed07f2114c7568f6b0816101c7528ea10aae03a46b68083073e028c75383f909f60efc3208dc101f617ec70183cb0a5a12ac8494453931e3a842018ea501d235b4041826d00b6114c03a898f1d42100c75280e91ada147c00783fb1d4609b402f83f903f217ec1d6913f0c3218a48a08e84a27f01d4327451f81060fec751826d00b6017c04f876f0ee61dac3d887d9227e07e40ef801103c23a14314851ea27f0fec751805b00aa014c02f83ab0ea6077c0f08e850c52088414382c2931f09b402d805f07f2263c004800b010635b40748ea507fa3a8c1cf8f5d21b70f341e485fb087a07e43d8876f014d3d760518ea700ba016c26d84fb09e63704754811b08861e1c3b880a6931f01d413680a31d4e07b402e805b0896136c27d8dc1013e1dbc3c287ad823e0bc417b83311d29190602d805f077e003c27845338f6a1dca278c1f908a71ec43b7809e8897028c75381ed07f2155a1dfc0a31d4e017402d84db09f637041d1c09f0313444c08d40a380ba016c02f83f9081a10241ff84051d5a3a947518ea1073e062470183a301d203bc07a8d6d1a223a3404180a307960efc2fd860b08ce11fc73c8eab04da14440e180bb0ef61e443d88131001e07e2051c4091d4a0e8c0778d1101d235b404180f51d1a01d40c48e03080a3a8401f83ff1d460e7c028840d1d5a017402d83f918b6317421e844b08a612ac1f783f10a1e1c9430c86230c5219f474284f12282028c0ef800f03c21dbc73c87910c16081c1048131079a098438881b5099600bc37b81131ca113c6135826d1cf2182c0f382068747062470184051d420ffc751839f00a21024752840d1d5a07b41fc8c5b18ba3eac122824b04a2093c7428e791d2a3a340f08315074610f422a844b08a6344413684f11ada120c1f886230cfa13fe04980c489e3016c02f828b010644fc10943a3848a3a1470182511d2a0c541278e8d073e0f2c3d6847f090612047558d6d0576070c145898e8313101475083ff1d460e7c2048ea5081a3ab41fc90db1d5211441e581891ada120c07487ac8313101475084091d4a436c7548451077e119c1d18083010e34440c48e50877f103475684051d420ffc751839f07f20f2c3058e790bf61024752805f07e21eb430c862901de03d47428d111d1a078414583be87470e8c3bd84051d420ffc751839f07f210247528f5d1d5607b402d80bb037a3fa472843a3881a3ab42028ea107fe3a8c1cf83f908123a9486d8ea908a20f2c3058e790bf600fc02881ed00be1e143d883a30c521904742807f03c203bc07a81f91a2209b474643a3a1b63aa42028ea107f20ffc751839f08123a9422883c90a0237042068ead0796181427f84f109b600fc028805d18b6317479a8f81074614cc240867d0dee043c0f7802f012e39448a1c0fd02350efe1368215077e07e28a0c05b00be0a2c0418215227f028c89bc76d0f71436e1ff8ea307f2102475284051d420e7c86d8f5d88fe14c41f741ed87f207b475384051d420ffc751839f08123a94039840d1d5a44dc7ae84510bae3aa289bc1ed1d4e102475283ff1d46101475083f91f0211fc2e58eaaa1b7170c7554f5d897e18fc1e54f55838621c4593c78f132f1e0c08d47ad87e218fc25c43d7842e0efe3db87ac83db07b41df854d03da0f5c75284031d420ff47518f3508163ab43148e8502b2380c0af8dc101f6059474a807900ba017c1fc84db0ca617ec3058e7905ee078408e81fb07d71ed43c443bf82ca3a540ac8e0303da0f5c75284031d420ff47518f3508163ab43148e85062a0efc355861907f20fac8a2862702be370407d806500da) (ReplayFast.packedGroup 6 0x10ac25490a090ff10bc2b946cd89964422365c6cd0cc61b2a42dc5ef10fd1ec6171871f0ed11eae391874c8eeb0fb488386410a7618cc7f182450052087a3a9c5b50ea11ad60ab81388a6b134c29a464187da1c9429a46278e1a3cfa311c63f0d421b0a307c6a31f251836125820c8c0b106c1e8452b85c61da2290c41b0795147e1ed861c8a1b095c19c44fd8c6a411a27ac42f08720f2a277c595078e4114282850b0842132c2aa44eb81e60772255c4cd0b1642f224fc3c70a15080e34982028933404410888650fd60c8a249c1b507d1119617b81f68223044408786f688bb1194334845c8903046419587f30f1107b61fd839b023607b41d942158c36085223cc0030141115e06b8031008a03ec229c9970ebd112e35d86b50cf903de20d868b01ed0fae343864e87cb20643cb43bf822e0bdc2718509061e2a3a1dcc49309310b0e3b087d905850eb61d988010ee90eae03c8554874701f403d8332868f03d425f430d80e61552180c12f001e084a16fc42f20a509e636d86e70a0d09de331867108c107f62ca850683db20043c541df82c61552051c4010ec5017603e82de80a708d401a804502861d9200ec14b01f6144c099401387f2016c02e81ed01463a9c0098e8d003a03d407380ed1d4a35b468883fd0806020c7518ea1073e014c1e484db09f613cc6e08ea903be110c050876f0f0a046c07c80fb026e380a029c0131d1a007407a8ea507fa3a8c0518ea703da0fe481e843d00263a3400e80f51d4a100c75080ed1a22039c6b68083093e0ff475180a31d4e3aac029914903f9014e755843d00263a3400e80f51d4a100c75080ed1a22039c6b68083093e102c75683fd1d46028c753842b092e188c8a48f34803b004c74680a31d4e07b41fc801d1d42101c1fd84031d5a3a8c752824f0d823d6401c8053097a3d6c240848308f2452c231866b1eda1a6431482bd05b5014e00e8ea1080e3ab40098e8d08063a9436083f9097d00760098e8d03da00fc00e8ea507fa102c7518ead049e3d6200ec03f00263a340518ea703da0fe400e824f0d8201fc026804b1c0635b422584db09f6370407d83e5097d007601f80131d1a07b41fc8ead1ed6014403f824d0e623a52009c0a31d4e07b41fc80531d460fec750801309e6155a009c0531d460ff475280131a220fec750845501de00740518ea707f2316c62e827710b612fc35a86bb0cfa023413c80b084ef2614754418190c21eaa029c053089503de30283ca80a7028c75380531d4a100c75084f30bb63aa202fc0e32269014e0098d1100a6115c75480a31d4e017c292898480bf07b40518ea707f21552029c0131a2203bc1fc84b70026344400e81ed007203bc7ac82451d0a136c15f80a31d4e119c23f848108f2120c15d8d6d0516014c6e084f709de3aa42b981811ada3aac72881bd0ab62642029c01d04a23a541258e7901de017402d82f707d6047c135878101621ddc04080bc803b028c753805d00b60fe462d8c5d1d5a3dac20584071d4a3a840778455073e0f2c1e4870d09b613ec6e084b708ce11fc240847909063aac13b8d6d0162022c72880fd037a44b408d87850ef5004e2258053002639e401e82bf03da0fe402f8029003a03e4186824b00fe03dc6b680e91d4a100c750860b1eba09ac10340f7803a0fe401e81ed049601fc07c802b09b6027405980f706023a8c1fd8ea10c160f941e5430189b637040518ea703da0fe4180430d80be03e401180290056136c0298dc1002639e401e80a31d4e07b402e805b07f2316c62e8ead1ed6102c2038ea51d42046c3c08777061a35b404181df07ca0efc79a9093079609ac355846708fe11e430680bd01763aac33e8287037a09a41a38e50861b008c00e80e90906031c03f90931f021ab410d852b0c5d017e26d8053002639e40518ea707f2017c7568f6b0816101c7528ea1061a01d411f83a31ada120c8498f810a563fc425e43a39d0a3ab42038ea11ed6014c6e081ed00ba016c1fc808303be0a2c8498467017a1dec09b87851c060e6607d811a861b3dac756840b1d4a01446e0803d01463a9c0f683f900fe03a46b683018aaa077e0518ea700ba143c292852d1d56380c07d8f5480bf004c73c803d01463a9c0f683f90496017c38684f909ea1c443278ea11d52405c10682091efe1864201844500fe09ac0ef8e851d4a03a4320405f802639e412580a31d4e07b41fc8c5b18ba017c75183fb1d4213b4305830d0dee07a41808208861b193c392855480bf004c73c824b007a0afc0518ea703da0fe47ac805f0c4e14ac328864f07ea1a1c809405f83da028c75383f918b6317402f8399061a1bda1ccc5210aa90c3600983011cf1017e0098e790496028c7538c5b18ba017c75084ed0c161bdc181c1e90411017e0098e79049607b401e8f5909b6014c6e084031d4a03a46b6805f040a09ac04180a31d4e07b402e805b07f2027c3b78785023603ec70181f98a5a155202fc083002639e40518ea700b6017c1fc8c5b18ba00b40ef81e503d23a1437b828b09d6148475483f3088a186405091370429014e0098e79007a028c75381ed00b60fe462d8c5d0306394404281f909f613dc27784fd1d423aa420383fb080611147568ea31d4a028412580510ede01fc40480530c4e0e8c37b81e9060608141aa82ee83f3004c73c80a31d4e)) (q (ReplayFast.packedGroup 6 0x1f2c3f44577a47a3e0c2ba857709b210ec017523d89ae10e42b9523b885e02bc34c8462a47318dc808523784b61a3433e51c7882a0fba286c2e50a19180638187fb0ff23fb43ef86010e620be2875c69f21d546fe2f791c68a6708ac299448182921202277c70d09dd154638f8550a05b01448164809881a2022848c087237d124e067849289331c7424c50798e1a4242831c4c320c51c063809078a46b1aa491a5221829248823a1c04d0e8546d60a491b4a38303548e043df880e0f7a312c2450c4946de0a291b6a1a7051c08d43e9819e0fa210ac2310429119611a84648be316a486941e38be2078a305c24b0c15489e2429042a3a7105491351c382a6474a8a7c41b2385448e1159122910b1994442485b8d36216a311c6870c4544be067914e84fb091c13e512b81aa44ba830c0e122553d76386906090e304fc438429d84820a72435c73b10d52156126885481c7103c7ae40c781c6031a8a3c419228d424e20790929f03103c7c04f77807a3dda91ac7211d1936460d481ad1b21485e1769216a19716bc86543c58c8a0f12919c42f0b1e15da918c7990c5948be3cf833e9fb309347ec522d848e0812915c8770fca0c72305c41b0c1548a602281450ec543a610290e9040d0abe13382af205d489e31483f0a44b03a424290568d671acc24a4809847a0ece0a88762800f00dc4048763000e0eca911c0e720ed488617b811ea43f422432451a58346469290ec099012e19f290dc70d2405486607a824f0d820b6a90bc2eb005d079607a84b680ab079402a5215890a03a425b52138d4a10ac4a9c68b0cf91d0e0aa895285d31c8c7f941718e860ba20b6c17102da3e3a908c68b08563a04907c29b241b039c4434447884a111a186c41107e10aee03b830c85670aec33982b2a41715dc2bc84d30b810f362fb85f30799482626985b50ae5481e350862ca40b0f6c31b861c964f03ec5934399827e0e62901c6870c25480604192008c4f1a443135201819e02828ffc1210aad47f62878554a3f7104c03f51c1810e47028fcc48501d203120fcc15903f119461f283e08c4b189411086a70ca1182e305864ea3ef10842ab51f582ca0cc28f9c41108fe0fba8f8c41b079947be20a83f2a3db05948f5c4210aa91a4e102869304111e661cf840f079105ae3cc816aa3d31ac47e88f5b0569479e06d84410141479604280a0a3c71c8c2dc903ea3c3094403f51df8b1647762668578a33303241bb85c08f2b1fcc3ca4b27827e2c9c8cc51db82c647328ecc1590aa9475e0b28332a3ab104c1f74f5984963d628e9c105026d47462668574a39f1abc3a751cd883a1552051c049014507a60f482ee8037005400d807e89e31db427851cb888a02828e4c41d01e612da1d0c3a10795471e43b885d0c41450e128864e811f051c8a1408d811a023c33e510f8a52443a8e2c41d02b214a42a751c38c160f2a79fc23f1e7d470623580baa37f06d414580b8a25b06d489644538066114a1efc39b0c360f7a168c68d05a1443e0ac910ea37b132c29d447d88fa121c33e51bb87f60e6c1ee83b32373201c408503f8d5e1d42152c5b9207d0a6e14d82a50cf946de28981308a6702942999122a36b03f417b8118a32f08bc8cb51b382b214a409b51b1821a3f8a85fc163217e077a8d7c22b03c207ea8d6c2510492184a8d5c48d20ad46a625e84b7234f1a2c23151a5810e02e261ec51318792146428885ca34702447c751a186de26ea8cfc0d118054676607814b18c9466e09f919981f604ba8cbc3110655465620e8556a32704547c75183a2fe334c2018ce29fef460c7fb8c7ea323053c0a38c1ea31f038c8c6c0890185462e06b9189810a027a89dc5f30bf244ea8c3c1431fcd461618a8a5ca30708dc1188c6ca30300dc01a8c74a2ff102c2038ccaa2f345e43af517d81ae037c5f1517b8ec61d7c3b784f18f0613c28bcc783023d0c261849086818f02240635177a2ee328c1168c90a2ef08ec1188c80a283104c8a051758d8241ca8b9c28b181545c603d807d066945be60b84e3197145b65ae863716b529ce53b8a7d076229ca8b5c3fd0ebd421e2f985f9210d45a625d87daa2cf120c1f851658bfa317a8b1c1410261458606e8fe6971301240228c32970f17cc2fa8b890c6e2e1a8afc6e50de217d42fb85390a6e11fc1f8515da2ba32be3978731195d457665b873319d5456e210864ea2b345642f185dd19cd456667085d919bd451689f9144a2af197c2b151558be617e41258208a2a7452462f515198be138c632514d890a44f28a5cc0f0bca307a168c2d10d913dbe2f985f7079a164c7b751498bce332a8a3c5f30bee13cc1e6488580d601d407780f51109451663185e118c945062fa85f70a4a0fca161c28b058544fe2f285e719bd44de2289135882e0f2a898c315184d404e01d90128fa731fc61182f7196d1d563aa87d2a213088c15a50db82ca01fc12682490509428607784b6a10f09241044457828e08c422b50538e0617f417c504598b2314c17b8c0ea07b0b2c3625013820e022c7c74fab8dbe1d127c1c17302de00ba101c70f04053db6331866b05711a4e34986109ed710543274f5d873e0f327adc24304453d560a98f829e7f079410245938e12164a751c4c522613a3631990870c59265e30b824b0c21264607680f508bd263e0729076930b) (ReplayFast.packedGroup 6 0x49ca95ec5a70aa10d061b78340a51f1a3c947458d8b1a4af2998c3b1088d4cbe31f8614a65b0dbc88f52db866e16441b0836513760df4542832d06de4b6a856c07721591fd621287f4888f1284223523986da447a917c257245d1f2610887c924711f36212886888eb1aa43179293041e0f4c14a847510521f32995cea70352365a3adc75b0529158e1b78562a0070b9c8015329a01e3f02993c68d0d4a10d426985b31e824afc0b3816f06823e3c129825ea4bb130c92e50fd8e4a43f2992c39f079543fe79e884321fd4c8e5c5812d13894c863c28398a63f0c9c541531d8a862e2a81ec68d0d4e40f2308c6a509291146350863f0c22114436351d18b1647421e1c68b09620f0c36384210a0943fe87f8564a35b46b4198531b8796142a88fc6fb05ce0c9c0fa850d223e1fe298cc4190a154c5e50d850d15294c564e6812d17414c4e1d4850a889f0aec2274a2f86b628ba988c25b0d4e0b2c15a530f86c62812986c6a7056d42be857811ca61742043a28689168d4c263448fce965b4b34596530786ca2a0287ec3ed0a7529f653d8a7d098643f2300c1f50d061802971c6a525c54c163448feea607096c15b53018cd219c436252ff80ea01cc1984631a12618c20c0c5ef03024042939c5ed076249ca218c0a90862118297ec0b721e14436193910ca5f71b9c3a452f9a19e04b495952f78d421c9431f862ca5eb209c24e8474a5e70b9c1a052a1841e4a82428d23910a241928abc7190a8216b47d1456385ce1ce40b492d50ac6455a92bc5b7086a495c952410f821e04ea978c68d0d894b2635092c8a4bb4b5492e528b82763e5c945511f8fbe0be2359c42f0b1e447c3598380a23f1a2c01f80392532447a359c68b0d4e1d0493b817302de1a2c21786a70e823e3c7af82ab04c615dc7c185c10952116c1cf86b2a5df02dc23a42778cc609da7e1c6b11f8509de13b8463082e12f283ed0150952488c24a4f6b8ce619ac80a84a905a60b543618f6b20f94bb603982da8f3318fc35086871d1a3fc402a8798a5d7155c29c52e98e463d2a973c6db1fe54b9610887f90fce0c72956c6890e0e4ab2320c4d30b6619047a051bf8d3646fa971c4a91f414b86088813aa48f491c41d52df8e320844808873106393f764358fdd20210ace159824520dd4b2634392c8a5bb107c25b52798b6a49e28abd15706814b6e1938ef0a4c3109493050658dfa4192320c72507da19048d8853a8f931f2414a52d9848a089296bc36f05ce1cec261816925aa1594410c65f0cb6208443e4cc185ce150426087190dfa0dbc2a88cc121194b561b782e702d23752969c2cd20294b461d88f209f3f0b347cf44e98ed213a2966c68325994b3e33d82b8a59b0b9428681f50c014b2e25d8852a41b483424a52c98c7e1b1294fc7410b1e339c94f8daa9e9333047a4527f885249fa963c74b0e9a1abc2dd52c5859a0aca0bfcf4302fe3d0243fc58f10fd4b0e3438610a5831a3414252bf82e610ec2bd475d8bde1d7295ec42f241148ee2c7923aa1330dc484c52bb8b6a183a95cc7230ded4ade9538f651f254ad63448744a5670c7c3f5883ea5630b9c86784c1255f4a0c41b47538e461d4a956c6a124611f1e2f7869d04221f1a955c63f220d48c631f92310c210f4630283d1082e1b0a941c73b1e7a4a0a26bcfb509ae15e2954c4b31ecd48de3539236a423484480a52a78e4616d43a6405d80ee0172952c5b71ead4a8e4268736a54318d47f8529fa1463d7a7c9c5b51f254a0e9418876a4d3163c93385b724d23a0293bc42f0b1e42947da84d789ae136493b867ca23f01c401f803900d646a488f52678d1612a4933529d8f3e43ca94dcd991c5e06a47545299895210ac22f5297882e0f42861c1f30e0e430a94ac16303b914ae38c852aa06315fc81852938d5218b2948c41907a11fd63fa8446a51f00fc01e8616a51b039444350318b4240c2380c4c30e014a2e26c90a4a51317bc34d842910ad43ee2f790faa50f19d437b5285a42e1bda941c65d0daa0ce2940c5fd076945be8b78cc2a4ff1a7c42b527d809e014431947bd84261ef43c9527b8b5e40c293cc7230a6949760b4925ca00b00ac0169004a4ef099c131802e878b1c3c1e252758d0617fa939c4e710661b62938c5ef0d36215a3aec69b0eb91c5637e87149a4b3cac2208d24a4df01ec03c86528ac71fe42b1926d8cb621e2935c2910f92187a38ac5ef0e2a492a712c6a90e4218ba6eac73b108a212c43c8fc70cba0d026e8ce251ba23752934c0ad0152030a933c42b08c1499601581769ebf1a2c7af51018e3244023ccc7990c2948ae3928ff09c3717bc9154d879d26361c0d48e1aa4c703b405852618d0a215a712cdd509c2139477b4dd39aea382c0e18ec89b2336447124dd19ba2137c6e94e259d3a38040e18d6a9b23364471281b11a7d497e0d08e1ca4bb130c2d784290ac9496e03a8073066549665dd8637178137662728dd8a4af1b9c2bd525593ae268c1088992a2230de4888522b842248aa929c7e3110149461268332a49b492492683c8a0fb19cc33b867b20f9493e7838e210a2a3bea6eacf051baa138c77c524da49201f420d82050c25492e39c84c310ed46fe38f85ef07b646fc36c831b107a1472924c617132e0812923c8610c41491616792438d1a1b22920c25905ce084418e8291247f)))) (q (q (ReplayFast.packedGroup 6 0x18b42be8591162e0d9453d832707a20d9c4ff82570d0a26c41b78fbf09ce1fec3fc84c1103e1f7c59a82fb054a13742238b2087a318b42c88b3f0d120d9453d8327065a160c35184ff162e151426d8b3d07a20ec477b854d05d20dac1b392a28c5b15142c184ff0dfa136c38c82e70e760cdc840862d256e153441786890d464ad41b283d10db60cb47ce859d10f216147908f05064e29ca43cc4ff13564abc58a482f968e2c6459c8585098249ca316d08109b62cf458b8b3f0762161434486a306ca0f441968a7b064e3be22c1c36109fe2d0c58e858525b5158e27f86fd09b61c64173873b0ab2130c92e882f0c5a160c7f285631106109c41988790e460a9430789d31e9627042ce8993094240c434f8847108a209c87d847113ae0f4c31f8c3690f315142ac84db09fe166c7f284c30dfa1c64173873b0a9a21e499d48838e321bf426184ff09b615647f285631379160e31684c309fe1bf438c8b750b0648c21f3c72507cd20ce37e93328c5b0d8441743e78d42441c36286c30c5a0b541f384b6905f4974261855909fe1bf426d871905ce1cec41788331fca166c2a28b1b1eca153459d887999ca41ec82a4833898613fc37e84db0e320b9c39d85450afe158c419927310f21c8c15289b3255a26b44da90d5206121e61b288330a8a0cb426184ff0dfa136c38c82e70e761534441859d20c61f3c422887921f632b41938a7314fe1c84956488389b615341b288330a8a130c37e871905ce1cec7ce86db256a065444187cf19d241ea441c32d0b3e174c53c83271d3120ce38c86fd098615fc2b184ff135520be37e871914ea26ea315c41d096d139e37e92830a1a220c3fc8737105e18d427383a920b113fe54290a90d4618ac19386fd09b61c64173854513fa2cdc7a4836f10664ac47c985b70b3a153427f92f90d162de4525835f04b2285c807850c90673d241b789fd106618ac193871905ce46fc5d09315098215462d38550a37f3d241b78b3713fa1514854868b150a1a8c419862b064e0bc437e87190e460a947a58b7b149a09641af9317201f1fec3fc87cb109a0a4c80787369e932cdc4fe8545150a42a435188330c560c9c37e84db0e320b9c39d89cd25620d7c7c985b70b3a262c2a689cb138213047a4836b1fa246fc4eb4f498982095c37e873b0a1a3d243fc8879070632b259bc9fd0a8a20cc315832705e2136c1968b4113723d94945854d167604b471049fda15220cc542862b066e0d842cc8367256a420436d86b31fe616741b592a1255e4a8c2c689fd223e2cda951cb3d223e27fa950c987223e26ca854c833150a136c85483610a8a2ed44ec842f0b1e48242a68ba92516169c9344551a5661542854cb510c5616648408367136e2d1c9968a02906749743458a850d46130c2ac862b064e1bf438c883306c215142bf85631c364a842dd84a91f3e49143618993131618d41b6850d21521cda950c7190dfa130c2bf85630a8a20cc1b0925d150a18ac19382e70e761c8c15282e913820dac81888450fce213487d831d0e6e4a844eb4e1b85ce1cec84f904d1f32275c4c9836b1c3520ce261862b064e1bf438c82e70e7615142bf85631372166484088331365497626186fd0e3249741b0857f0ac6276292ec4c30ab21bf438c857f24b930de3909292932b0dbc4ca4a858c560c9c37e82e7150a27741b78c370a8a2f1c345924ba0a614341af8a28a0a71c643fd87f910c21f9c426831f063a1cdc096820f0c6a2eb47f7922b14ae4b7c5e24c3796aa2a161b0862b0b3242041b389bb06de2d2c88f8a0694eb168c96b483389861bf42f6924b0db21da444188330fb61cdc82984e689ff1a2c351873f06ee41341668fef1f3e3f4466185b7056612cc27f8f5e932b0db44ca465d908a212c43c8fc70cba0cfa315d2a30c561bf426d871905ce1cec53a83611542266c2eb857f153e2a543518f930a9a1d3494584c1025a30dc95e4a75a54618ac54285c51506266453a92af0e992a1654292a38c560d6c95152b19f3a1b9c43f52698dfa1c64173873b13b249a45d452af86de1bf438c92b0a5470d9437e84db0e320b9c39d85c50bae15fc7b28b411372153459d928b24d3433c260812d186d29f631a92a28c571bf426d871905ce1cec53e850f09821504315854d24d20d844cd8563257a4cd454a52698c5629f426086fd0e320b9c4cc836f255e4af2315ca7d0a1e136c2a6862b06b649a299ac8370b1e339443b526986ca1504260850f0dfa136c38c82e70e762d441e286d9107a4af44dc462b86ca130428786fd0e322f1c31589dd0ac62eda92ec9b70ac62cfa53ed2690e9a1bf438c929f054a29d454693350b6a2a5492e899a94eb0a9437e871905ce1cec2cc908106c2163453a8a7b14fa4ce294fcaa106c22a12934c6fd09b61c641b28545266e15345d48b3b175a1a8c99d8ba10b1e272c1b78f1306ee292c9348b79016e4a7a99dc4c30ac6272a99cc84520614cde1b2835b1ec94cd615286fd0e32183c5c089d90b524b5c5da84d310fd48c62b189dc9ecb1bf438c833716a22d5430792b70b3a26e496b8b408e9b2a4c1b08a788d671d247b2874c8c57260c26d854d0e760cdc4ee86b30b4e3302228c6a324890f16351873f0bda17bc6728b49169e1a1c38787210c7e48c4949862f0c260f147b984510c560a5c02a53338a8a) (q (ReplayFast.packedGroup 6 0x369c97a883aa01f3f447f98bc0a0031a6c9024f7996020bec5674f5d9ee61a8c36f86db1ef218cc7ae81eb10512d3631b8b4c91cf223438588e712860d3459d4b21a0022af2473cf731f5e2234574870b0db6403c15282870d463fcc7c9901d06f62c8417d88e711c6268c56781d315912c868118af5134e2c048188429108e209c78a90cb164227da80ecef7164a2d0439c90310852211c78a930ea01f22343858fbb069a2d42800c2fb15d5250e4a18acc9f772b6417d8b0a9f5f22347b9870b0db63e845198a3b05f60d3451b4fa190723be67a58cc195da0bec55f494385f62bfa1ebc1e107ae448a2ffc73b12850ebe1d7863b0bfd32fe3518fa0928f13140b48564928716bc0b484291df21fec423900121f1223638587111ee61b6c44689431eae2dda4a1c70b0e222714446870b0e223ebc57c8f7315d21b8436d8943149242c435949438b521cec4a1894704b202dc34f87cd16c2074c43f8b9283a716a40e9488d8e161c447d78af90e763dcc57486e10db6167459889c5197e2e4c2db85b516ee2e747f98acb06d60ddc99182e71492096405b869f111a059c8528b610f9b17b434087cd203932fe2ac870b0e2216747d78af91286251c7b98ae90bda1be46608a4903a62ddc2dc8b8b2266150c65f8aca83a70dc40b484291f9e074c3fd88471f75400636b856483a7074c05b869f08520dc412c873b0f96209c78a8293052a432c11684a322c133063858711166233047b94fcf82d210a40e5879b10863cf47ddc5650dae3ec27d7c70b0e222e7436d8f731dee1c2c3888b309ef31a847464b35816e49ec2d78b349e2b17b478a4f738e160d6c5aa4da7885e1a2c6d34f6589521a2c38787110dbe1b747b286c901c648327b2c68b095210ac40e819d08b5079636181e50d89264603b8f7313213d7e58782fb15b52df62d48b7c9ebb1c443858b611eba2bcc17d8ac69ebb1c2c5ba8fd106ea2c6a7a4c6a509213cee13880d904dd3c563418f3a94fb168c53e4ef984b249fa6eacdd50ac93bde1ba8ff29c37193c3654da78b1e116a28ed2470a3933a6260853f197d330636d8f4a997f1cec173812d0e3e43425dec12d11192cf62db8b3c974b1a9c4144b7986ee3fca59ec4350af51dd63558774966f1af433e4b35908e209c8784b21893a491258ec68b0d1a282a58bc5290a992ba6387870b0e221b6c5ca8bbf15d22a147f98bba95d31c3c3858b48950b0dd45424a9381ca030a542cad305f62c1253fc4a1084a423a53ec7cf108e207c21383b10d02442c3804a7b88260fca53cc4350b6e15ca53ac3bd247529ce28181910a11285e57483611611184e20f91e085df1c3430941ef83de0bba4ffc6890d162bca14bc24103d60a5c10f4477904e11da180c7910f760c024fec083017126d620c803f0096039c7ec49b18bca3c524d6c14b01fa42ba08ec787023926ae21584a908b5220e16f85f320f23de47ae4879997e404243bc73920aa131483d485796aa188c1ab8aee90a313142d5901e8c47188c5aa484f86ca2d52419c0fb08a520be203928090531d047af482581a6424240ec68b25311e6634191028dc7108483843bf864a0efa316c6e31f5d188e17d8b530d123f3c59945638d06440c0fa90008aa31a2c36244ff8c7e411a273c63717790f9e412904c87a31f7c42682f921861cda1e2c2e725ca400a17dc3d105f6169c95742fb85f60f9c2a883c509fe158c40e882907a2139c193835b1335139e260871905ce139c35184ff0dfa136c38c82e70e7626f470d85850b6e20cc4e089d30d0e20944c9836d0d3e18b44eb87210c7e188c3cc9293005a10441f748258d463d2c1bb82cd1fde3e7c39082b308eb107c90a43d187ce15441e2856305f613fc40e83d1064e0d6c54943d18e32136c27f856305f60f9c2a883c50a8a207441489cb06de2d942c2854d0dfa20bc2ce85b716f212841e88ba70e423d2c52582590d3e17c405b882514fa11d21e8c5b716f2272c1b786a30e7617bc34d83d114960964108862d0cfe43aa1e8c5ef0b6e2de421284a113960dbc1bb835f1e26285c2b582570d0a0f44735482f89fe2d943518719213e41345d38a4b10a21a745d286870c5920a626d871909fe151440e854d0dfa0b9c39d8ba11fca166c2608ce510ee20dc95e89cc903b1a8c39182a51f263d2c5bd8b6b139a29342f888231e7a400a1e2c55107ce0bec27f86fd09b61c64173873b0a8a2c6c7b28b3b0b0a153426089b906de4af40968837107e21dc3f583c5263e0c7a2a8c3e705f6158c27f84db0e7615442a28bb516e620742a68ba9098227642d392bd198249a441d83771f2e209c52992570be22e0240ecb730e460a9426985b513b23d2c25a8b81257e294c25085a9016e17a60658da68aa30bec5a843e785f61c6417385e915420c9c1f38bad09822774273c36f025a15421f3c2fb0bd22a841938bc70a8a139c37e82e713ba0dbc1f38bbf0d0e492a1f3c2fb13ba0dbc2f48aa1064e2f1c2a284e70ac62edc4c1897f09fe1bf4173911f14521a3482983e7264e2e0a316c2e7265249021f3cb750b0a1bf43409331103a20347dd90650c6a0f9c5e245e986b6139a2c1c6870c7e0f9a1e8c5a906de0b9c39d869b0eba215c42787e907a1139e5aa82fb8ac60d8417d44dd90521ff21e8c31f034217a217dc5450b0613fc37e871905ce) (ReplayFast.packedGroup 6 0xd444f88a65259a2ac2083c289020e0d341c28ca50e620e024f2c5f50bf2090411148bf917e3162083c107144a2a841ad834c92df309c0da8bf2824b13dc2a74107944a04940838b5486fb19b43328c90820f0bc414485f30bf20d3c1af8b07041627e40fa832718e1024601d85f90bee0244083802e824b0df409284e70be60df41af8a2513c90df619b82f10cee049451282890cca0da44b78285032e0df48fd496f8cda19dc2fa8f5312dd27965df92a31451139e33286351fde139a092ca9b06be2a6c09289e50be629443368665069e0d6c51c8a31254618d43628a549537049451e4a2586c20d324b8c5f50bf20914111496f86fa0ad245fd13118a904961a6834f024a0a1c2fa85f9044e0a249208c83064e0d6c5384381994a331c39992930842330a092c5f5070217cc1088bb9024a22fc51292a306b62a7245fc5f506ce2f121c0c287066e17d42fc822707023212092c5f50bf20a1c113866d0cca18d427386c5024a0e1464241258dbe0a2431a84e70cca19b436282cf237e091c36182870de617cc2fa88bf04222ee44b78caf05f6447c20e897115363f54092830ea483285c1088a389ebf3d7c5cf4c918d8a2f1a427c71d0d3a0db492042899736213c95e8383071e4ab493f92d71922328c663828914a94b5e42792ad24fe139a95ec66d0cee0e3c1c182b4a5674ab493f4cd5a57a33525e1d2b318c1139e2f985f509ce2f0a965c40107fe33aa89bc5f30bee44da95ecce30c36322a959cc550c3631aa7adc407081a33325cdc5f50bf23d6a5cbcbdf17ca138c5e649718be617d45cd8b96909f213c19648bf91da25c410888bea2a3454460752b1a2ca31aa8bac5f30bea107c8ba5273a4e6315a957caef06da2b02956c5f50be61924128908f0c9e01ec19984210cda1994364839522894a8e3cc92cb0a194a862109292a53309448475293849e239a8dfc5f30bea46fc51152878cca19b436142478be617e4123528598ee2f542208c74a5072f7c2218ccaa50306548a2527f8cda19941c786c4a4e7179464e4c4397a6315c1368c52984b30945f881a9187d31066208c4304da2f42934c42111cd49761208848a49701dc03a88e6a48f05540ee523f993e31f41368be6a477324c638826d17b548c611a823918dd48162fa85f9240948361d48508a40b0b4c1668220a3f731cc65282f7182d115622a83caa3c333642ee8cd4869717d42fb852d07e505b60b6834a89f713ec87d51bf8c6e28925cdc637173545968b28c52a37306340bc9028a3471c6c43b51738b022eda8b0c71b0c3d02a633a86650151440e2fc85f72205448e1ac8206a217091442451039f063ed287dc419079943ae0c18121032e40a213dc5f30bf209ec123c247040d4036172870304ae07d4810900d05f1439663e85fd199d436633a86f10be619942fb86df082e10642308507079d434e00490d2a1ab17d42f98648a1a3119c06450c3821a468a857d17319213e867d083b4a1530b8c18e5091883a12f2847c41f11cd3cae84785e70bca3caa847cec50bc23afa54dca9b0c6e2a72845c66b0ce61b1283dc42708522c427edc41d1fb541c643d885f10b53ca67978dad08d63ca2829c72309a6414a7b2c4351ec93eb63528051009610ac7d650658d521c8493e50638d4a19a423d86c290a3131442e8863108620f442885d70a2d416655f836d14753d6601e8f58a0a70134028853a92070a6c44349019202240c03f501d820a43927fdc05123f53f5e7d9923f05292ef61738bbc9f8b1fdc0e442918d3a0a427d7c36f21b13e868dc83e09f17068c6cd4f73899a162c53c4f6ba23a0e5a7b2c6af09353d7620883f29e730ddc7eb470f8e361c3a77cc2750e8219d421d92849d471d04943857a9b4f1b9c2b78748889f113c0cf4ae98e3a0f12382c4c30e092b6612c82931ff63ce24c8c7090e8902a6054846291cf17d42f9864e8ecf17b434084250ecd0a461b6900304223fec148470b84b61c2a446c2510661207612582068e230f04285470f8d363e2a385c6b11f891b76045802e869b215c560427595b21564473850f111a1c447b98ae90e1e1c2c36f86dd0db6167c845834d16a22c6c3518f9d1fe61a2c2dd92e3202a10ac254921306fe093c14c849501c6264413a881c869b2234385834d1f763dcc36d8f4b069a2ba456c88e7111a167c845857f0ab21304287870f0e161b7c36e86a31f3a16ec6d389a3155e2b1c0b490152426157c14b8f6b108a18cc7e583d31d45369e473850f15b215647b986db1f3a16ec3518f4b069a2ba4446859f21161c2c17d8af308563d9256cc88d1ee61c2c36d8ad9176a2d0477b8f7895b32b647b9870b0db64a9459286db1ee64a9456c888d0e160d3457a82fb15912c266b981c11c112b6644688e70a8213047b98ae90e161b6c56c8b090b4a40045858b5106ea403a584cad911ce143c7b986db1f3a119c2dd8ae9111a1504260859d20023fcc1b587170e163e847d7869f16123bdc4dc8abf1b4e2d3a584cfaf0d3e1b6c3858f73111a3e84473850f1f3a119c2dd8ae90a8213042ce90011fe60dac38b8b09134e2abc6d3c0b7025a4af40e6883b07a6209c2f88f5c95b3119c44688e70a82130428787171ee62ba438586db066e1cec17d85a520022b647ce85bb13463be47d78ad7016e1a7c12c87cd158e3d741e990930a2e))) (q (q (ReplayFast.packedGroup 6 0x40407f87190dfa1d8c0fb81fb0ed21a0c42983ae87ab06cc0d78cd1244a2ffa008c3d518be00440c583d98bbe333a1eac17d0021084e0c38bde81cb01b409a40118426317c008876d189203945ef83d513e2325a1eac0d907aa4622109cc4901ca2f7c07e80110f061db40a3918b02320f54178878e81cb312407e863b01ca00443c1819318be051c08c82f1210e31d410983d9046608dc64b917519a5084e07285f50bee0fe402d929919a61eec2008c31042633243c983f10efa119c241912d17fd18ee023863a87b3312407e80110f06317c0a3811905e20f643c7cc97071e0cb21eccc5f028e312401980dd0ec61dec1ec8bff234a0a2c31dcb9b190d0f660198c5f028e037462480e5229a33440d38fa681cb03948a943d58be617e4135826d227231d21c4c6750cca09fc0ce845b00bd055e941818b199d03960c98bdf002200743b6817d032a3124667928323c9007631d8cca80232e6c3c78033190e011c0728c31027e2894109875f00220e2466540118022321c0728c31027e289401980470f1e084c3af80cd01f60f5400e8bdf01b2035c0ab43d5850e03343c78811083a104420f8ccd1992334c8db85130c3602d41f190d117fd004664380e5186204fc5128033008e1e3c109875f019a0e240088cca8713038406f815793f2325a008c15717be1e3c07282131862321c3dc8811003a1074208841f199a33246698513042a186c00883e0803b00e464380e5186204fc5128033008e1e3c109875f01f6045c37286f10de61bac2fa86df071233348af902d199200748db831b197228e464b80dd01a6317c5ff804b011205ec8c94389990e0394618813f144a00cc023878f04261d7c0b291fd02ca03ec09f887102660c6c65c8a391582325a109cc310bea17dc1fc82132532334c2008cc907e20fcc23f84830a1e33445ff81c310e1055e64380e5186204fc512804700661b9437986eb0bea1b7c1c4815700f605940b08ccd18be035c3af821307fe457c4c643898ef201dc066875f042603a40798bff18be06a44fe42138be617d454e4157990e0394618813f144a03ec023878f006619b433b8157192e084c5ff838919720ad418d919b036e41dc624438984262ffc06c875f07f21e3c37286f30dd617d436f83890262143c528902d19a233241fe83d907aa332c24289be87131fb466881b9035a3124168c17d18bd084e06c877913fa07040e18cb90fda33420abc0e518621de40ab8bff019e27f40e08a391971055e10981571971084e64380e5186204fc51280470f721e3c019831b0426466c0f081b7038a31d46248cd1007a0b4491289950ebd055e1268389054244841aa837a81cb29ec65c80e514ca325a072ca7b1972055c6438047006619b433b85f50bee0afc1168aa1056e2b5452a80770182039407483f118be332c664814722d529560ab8a7b19722b54643822d008e00cc2f985f514aa317c0a38ab094ab055c53d8a5519712b560668ac181ba295462f4aa19542033406c80d317be46345ff4aa1990e08b453d8cb9190e011c01985f30bea2a84558c75f07f21eec8a18cd29543051c62f838b06f60d4c1964a9da286460a532c38914c92a6e07082c494f719b41b586e514e31d2c0834a65849a4492512c22d0462325c669917514491fb63f68a5517fe06a462f47ed94aa317c06e81a10ebe31249128ccb23561fb252ac38b03b9294628785f50bee144428a8ccd14f6332251cc38914722ffc07382a120ee31240d0912918bd28e60d480f118bd28c602382310ebd28968a489f998be27c60b089d5872a4942168c5f90be60924103866d0bea0fe44ea8cd322ea41cc1688ccb1eb21fb24eacf5b22fe100407a8ffb199126a60aa899d871a07724cac0db199525be1c98fcc8c77037c06d863a8fdb0ff466447bb87f23d6c20087b78696332231cc639252610843998ccc8ec3063c60c463b98be064c5ef46398e62334a000c001062a08bc023832b0f7631d48c081e105ee084c60c87b70f7e1f4431c80d7032e2f7a31cc5f30bea1d841fc821919a618e431d8ad084334a4c1628c9680030c5411780470dca1bcc37585f50dbe1fb43f8878d0f6e25bc10c8001001e04cc097850f035a06a40d08cd117fe31249128ccb01be1d941fc89948f770c5411780470be617e419582f12276082c8aa8c9704d6334c06e82c10faa1eec4b78219000218e43b1499587b226368168cc892df08bc18a821290eb034406e8bf889cf00ec8dc437d8cda1994902837d22161b121bec6651fde3e7c144c245211d091e4b781a103462fba083c5f3020e0e0451289d506fa091c1b5828913e226744d4899510ea27e4273898c93f30d7c1be49f186fa0d7c083836b048e28941c0837306de28e443a8a710be627541be828913f2139e0fa84e713e12756583836f13a928961a7837d820e0dac1be8a3d144a0e0433b86f3123226ec1b7816d15dd289633686770096013c15e48758cda19dc2fa8f5322760ad21bec38106fa041a123c381020e0d6c123837d86e626ea123c35b147a0d6c512810706d619b433b85f506fa3d4c15a824705962f1a1beca2510ea25c44f2837c90eb0a2437986df061e0e04083836b0cda19dc15a82bd0096024443a91a115dd27c66388c7f062225c4636438195820d8456d4107820e2b040838adb0be6041c56a836706ba) (ReplayFast.packedGroup 6 0x115622a80f3050e442c3c285f70be647c426d804319020a3464284f1190608e41d98c8d09f6058c60881dd24420d6c8aa8c6c89e303cc240445581e6010c145828f21aa1b0464a8455192612061c5912888ab1e142fb85f323e2136c2fc822f0766327427d816318260774910835f103a31ba1d9c3ff07650f8e2f985f50bee318c20b913704260f341e58bd3087a00c404180cf01421dbc3b58777017a0a1c1f1910b18aa0a2c62b84098d8240d21f1c7851006136c0218c6b0802102463284fb181e0e6461383e318b2052411e876287c72e6c635840107a62f0c1f1850f0d69102620080430de21b7c29e88090a0e31641848c53046e48a480e8c26868b000424e85db068a319c8a3914487f317cc2fb841b23e216541e54345868a00021eccce70a2630ea1a2c0b3093a064c1a243d584463fda1e7c0b3068b065416142d18de217cc2fb86df079e0f2c20c8506858719d42f986650bee11841e783cb00d24364160c12109cd0a7e29485ba85071b2432441fb83f6339a10cc66d0be619942fa864925261b22109c5f30bee105c22a40e5809a043407241fb8e5e33ba0fbc4130695075e5b58af302d226f20abc6e50de2027e02680510a7100060008c5f013e0f62000c0010ec104062f985f524b103fe02590e6813f00040cd8c188123057c8e6401d820a3e3a008c6651f55003e0258090800b17d42fb8f5c800300040088ca7047208d464b827b18e900060008011194e05240028c3101f6027c5ef80ff0232007400740ff8022329c2f985f905e20bdc63a82830415027e0028c3101f601140008ccb0022329c0a480330be617e406d800f02320bc417b8c7504f645541058c97230609ac7f3400f81f601146658011194e052401985f50bee1e043c3878d0eca0fe48c183fd19920fcc2878133062a25c464340058002332c0088ca7029200cc02680ff02021e1c0eb800517fe010c3af876d001e31d417b91b50232312407c809f01cb17e42fb80390db9003e0008ccb03ae00cc07f8011194e05240028bff00861d7c3b681010f0e01342fc85f7007a003c178811901f203f40178c490116027e5ef81572401003e008827b192e010c6538149006617cc2fc8f7f0416321c13582c2800b000466581d702021e1c07f804d0022329c0a480330be617e40728c97000a31d401e90c3189203f408c82f11efe45541058c8719a609ac1418a3117be1db404f400582021e1c0728c970002332c0eb80ff009a0044653814900660bdc8da81191892001400790c30ebe00e43d78bdf04da07da072c04d0022329c0a4827b18ea0bdc8da8119189203e407290c283af004465380e10c72325a080c001003a040208bc241053e2122080c001199603fc0088ca7029200cc3b28049199204042098415199a1cd466941018066000466580ff0022329c0a4876500862ffc0248cc90bea17dc1f8834b091a33342e48cd081ff0fe420483fd0f6e3332000c011194e052408b80330de617d436f81fb0002312407e80ff05e20c3c08c827b0f021e1c64b87770fae04045ff804301a61d941fc8f53190e20941458c3104321eec669410181d2000462480fd0022329c0a480ff05e204643c487f3022e1bcc36f830f03f617d42408f53190e465c18a8cb91862040462f8387248d04060008c4901fa004465380ff05e207ec24081170de61b7c18785f51ea6321c18a8c31008e052408c87830f4a09ec64b8787006603740eb8765034e0fe42a38cd1199a0564294855481ff000462480fd0022329c0fd814901fe04643c387830fae1e940808c5f0426325c06e81d7034e068c6688bff244e0a1c1624213802218e465341018022329c31c810118ea000462480fd0022329c0a480ff02321e1c3b88c9703262f7c136809e8203000462480fd0022329c0a480ff02321e1c3b885f30bf209ec1058c9704d6027c1418bde813f021406c809e81ff00046248011194e07ec0a4811700661b9437886f30dd617cc2fa85f90bee1b7c17b8c75007a09ec1049155202e082c7bf8283192e01f4669826b190e2f7c06c804723121dbc3b180a30f7633248b3902a80030b4400080d7042500060088ca703f605242f985f901fe0bc417b8c75007a082480b820b1efe0a0c03a826b190e2f7c080809f0102020c7c78bff021a41dc6188287000104063b787730fb204020fdc5f30bea08a411e823919a6325c360841f0c9903fe0088ca7029203fc0eb83d5197207ec3b787d5058218e400881170de61b7c1878c75194e052464b834504260ebe019826d013e13c4454800b0f5a1d7a1a2c6770cca061c14242c18be617e413d8c97068a082c7bf826b110a321c1608287051641dc5ff4345802209ec6538149006617cc2fc8345065612043f88005001203ec3b2818718621eec5ef8cd3013e09ac40e4345868a00f433686770be617d42fc8f53190e0c54618804d021a430c09a82b700f2448c1bd41fb8022329c0a487850232047c2a280fb199a46c461840ff8022329c0a48033179217ac2f985f50f4a1e9c3d487830fae03fc63a827b192e08e408082f102320014398876319a60fe47ba41018022329c13d8c970472052401985f30bea17e42fb915504163dfc1048cd304d6321c03e80a30582332414583f109062ffa07fc7a70fde1e943d78783029200cc11a82f7244204641958005001e)) (q (ReplayFast.packedGroup 6 0x199433686c30cea1bc437985f90bee077c05e804b011200bc062817b022a0d2c294849081e3106410c9299228e13ec16884190812084c07990fb09b6058c33b86f30be619942fa86df0c92193c3058289095208a4187828501e219b433b824303b9021e00081fd010e17dc2f991f108360f2c37886df226e141c0ad80f30bea192432784a900ce0b0414681dc810f106c04341fd851e065433286df0e8a19b4361810119c6176c67740878cea1bc42f986650bee1b7c1e683cb03fa1654043428f8002105c7b780f3051e12f405e8485053b1b943368749020d0a3e20b83cd0de21b7c89b850702b600fc33686650d8a0a3c0258fd51f990a3e60285d7180d0a3637280c916f2041a121c0c9070e0ad2078cbed17962fec5fc8bf50292488417b80d922260eba071c06711cd02fe1c981dc817b04046054087831a1182041c0010106021c00080bd079a105c2fa84671f0217dc2f991f101e201ec03b866d0cca1b0c0ee8361020102f600080b3017e02f437886df01c608860ca8506842b1b94336838d0e95038e2f985f70832451c07183ca81e3338c2358cdc81c719d4332819308c102fe000818f0de244dc36f8507017e105c07981630be617dc1e5821301c603c40ee415586c6081a082c74b16a903c603380f308ce12f4336839311ce1542071c6f10dbe02cc01f86e50de61bac0be902a817f03cc0b191371fd2058c23386e50cda19d43788579053e07741c380bb8ea2041a043c5f508ce3e04630846b08de318c63485f30bee105c1e5843d04262f4c900876f0f0a0f3426d91370de21b7c0438c0f0a0e067c1cc910f184d021e1098bd3019e00c420b83cd007e17cc2fc84fb024e31941ff8087184e48a4114820918a6239c11b8c6a810f048409180b3009a3fa48144083800217cc2fa85f70106021c6308f81081e0f2c21e80bb226e084c23f8c6717a631a41f481c3184e0d2c2e18c64817717cc2fb840f0796038c2fa8f351f0202cc336867518c6125c8a0853118ca309c05d84590baa319a05dc43d09b619d43328bd308c24804280876f2642303a043c0010be617dc043841704260f341e5843d01762f8426d80f3017e30cc0aa8a7b03ba0e1c65d40bfa4021dbc3c284930732312c0bc8c1a8177105c1e68213226e02cc01f817d00a21b9437886f30dd61b7c81481210a0e0d2c81540878002064c1e74083816600041a283e30106021c05d80bd831a064416140bb8106021c33a83d30cda02cc24a86770bea02ec65e80bd13ca335464582bd051e291205eccbd016619b433b86650d8e326c15c828d148d02ee60e86750cda02cc24a86f30bea17e436f838701760a7466a80f1195609ec63b830f05ee2a2a05dc66d0cca1b1c1c38b22810f19b437885f30bee1b7c20b913701e60f341e584db087a021c900876f0f0a02ec05e850702c607741b08a7b020a02fc1c68ca30aa2040205fcc95182e329413d922118e502f6372866d017a0dac53840bd82b602ec20b83cd042603cc059803f017a02fc08281790242049c8148067066904161ca838b192902fe0ad8c93133a329205ec4fb2596021c2f985f7082e0f2c21e92010ed61ddc89782870eda1dbc0678031079a010c01f85f9017a1d0c424812704123fdc3af83b3028630e205ec0430166019c114875f0766050c61c810509cd02ee04385f30bee105c1e5843d24021dac3bb912f050e1dbc3c2876d019e00c41e684db008602cc2fa85f9051a0a2c05d90af0442090c11f8229196e31fc1d9922119d613ec61140bb81e6100411d875f027a02ec0a481dd070e0e4465240bb842600fc2fa85f9017a02ec0269029020a089c60840bb882e0f34109803f017613ec0909029009e32340a28c28817b04f47f48179017717d42fc8c11181a088412181431829021e109804317d6100405d8bd901a608ec04380bd02aa3fa205ec417079a136c1098bcf02f22f3409f8832810f034c20b83cd09b6084c01f8bd1010e2f3c0da912d0ef61e143c8837c810f2f44043823b01a610040798043016601343a18155205203e40828bcd08a605245ed8f6704922f5c5ea828b03c202f410a87bf0efd02ee1098beb082e0f3426d80b3007e05f45e8808708aa02fc02b80bb0ef61e143c8837d179e0134814886f020a2f6c0a48bcc817f084c079803f017e0a1c92e8bd70c360a3c5ee838d248e0e345e8845501661b9437886f30dd617d436f88a31f9a056c81540bf882e0f3426d8213016600fc5e88455010e02fc3bd87850f220df45e7804d205203e4082811b1799115607981bb036a2f744d48bce8107106c04180cf01a613c4109840917b1020e2f985f708360f2c21e80830ede1dec90084f1042610245ec8455017a021c1fc4455850e0a2c8858bd686fb0e640818bcd236e151a041c37d0106021c278821307f305f45e8437d81660fe422a85f30bee106c1e5843d008617d405e877f0ef21f643b680a109e203cc1098bd90bd60df40ee80790c9d0df6162837d045a2f5a2f5c7850bee17cc8f884db083617d432690730452092c5ed8bd5006a48841d98bcd0a8f13ec5f244f183262f8a1fcc41b08120fe40c982c288ab17cc2fb841b07960a1c885845519160a2c1478c9b197a093c1c683f90cea199423080eb213a0b5a22ac2872216106c109840908aa00c45eb828b17b110262f985f50811) (ReplayFast.packedGroup 6 0x2fd42fe803900b60334336867508ce126c097804d033210748e2815909b601fc1db8241100a2fdc40783de833300e405d85f9010617cc13e80d117ea048c097804d08ce300400080eb181617f402d80cd07521bc437986df180a06640ea8bf704822e6c03f8bfb02a60efc5f641d580020e6c2fe83df10221ebc40391af076e0bc426d84e31eaa2fb20ccc083095a215406880bb180a000404180eb181617e42f9827d17ea17f41d486f10de61b7c5fd83bf0bb22fb40cc8c06825f119c0688c010002020c0758c0b0bfa1b9437885f317de04bc20e8c050a72144c0ea89c8825f03445f78001010603ac60585fd0be617d40978c0522be144c5d1861b13ca2fda097c0d117de00042fe808300b203342f985f513ca2fdc1ef861b102e257c3df8fd90d2a2fea051c05700b6028a091c001010603ac06880bb181617e42f9827d17ea17f40668051000a1044076847f0246034405d841101da11fc604834b0b9a3012091cc0900721b9437885f317de14dc0d68fd917f627945fb8315134103c624180ec8177022404180bb1f6d03b62fa85f7061902ee0418089090a1b94066866d053e02ea075c41f0811028e051813081cb0e6c1ee40a78f7a04ba051c79310260f72041c0dd066a21d406f8c9b229a174c65040018002020c05180a7066a084c07540a7857a00040539147010643ec26d84fb05a210f407880ed17ce0a3c62786650cea118407281471ef6174c6769225221e301c0d48c3a81f308ec11e82370246324a076c0010426020c0539147057a179c67040e58f4a000405390fb09b603c40418783011e451c27d82d1087a03b41cc80f904260b0c0728c350bba30ea161c001014e451c0418c4d0bba313a07cc001014e451c0418be717a22f3c2e3910f17d103b63b6878321a60282075c0a30106037c06e8c9a814703b400080a7228e13ec168843d21f6136c04180f1057a2f9c06b80eb19b2028c07c8c4e81d70004053914701da2f9c33284fb05a219d4230843d083217d47c080eb22820d2c2338c0719da30ec0e183e88147020c00080a7228e03b415e8be701ae106433284fb05a219d4230840919de03c40a38033087a10041618c0724021dbc3b680a3146208f46478b9b19650b0e00080a7228e106433284fb05a219d4076846108120af46778be701e243ec26d8083007e012c08b90c3191e115c61d42bd8bbe020a147c0d701f3023c88991e481e30004053914709f6020c2ef8c2081db0004053914709f6020c109828f030e000410980a721f6136c8a3808301da0b0c2ee85d1180e313c676808f22821e048f0877701e103b60418147030e03b40008213014e43ec26d9147083213ec01f86f10de6012c04481171f1e03e408a8159069601fc12491e10452093c15e845307fa100467142bd8106051c00080a721f6136c025803f01123e3c07c811b0f121fcc4da85f90be609f410980df057a31dc17b8caa8587020c00080a70426451c2ef8ce0858310043b242bd81da0004109808300b2037c05e8cab0112045c1958c8b062232f414fc2a101850a3e61085dd183905ee2f985f922ee09f47fb412398de0c1484340a78002029c89b913f01050076026801c81e3068c8e040a781060004053821322b1029e07885f7000217cc20d83cb010619d433284610812029c64e85d9193d029e07880010be617dc37891f10dbe141c0908123026a000401f80f1083617cc2fb83cb0de21b7c8f88507024642f48aa86650cea118415e817b0106102419a843d0bea457c14f8f35051e31e413680a71f7a1dca15ec4090be617d41149231046608b43268c71255231b2147c28f04da176463e428f971222441ff828e82f70b0404140f180021bc436f817b082e0f342838123024204d4078428f8bb23362078c00102f6105c1e686f10dbe141c85e85f3007e0a3c05980f1202e43aa078c0830bea000420b915f1e6a0af414f8b8904260b04000821301e2020c06885f30bee105c1e5843d0bea17e4900876f0ec608a41ea428f800205ec20b83cd0de21b7c28381210246020c0008213082e17d48af8f35057a0b04147808301ae00c42fa8001082e457c79a8b890be617dc1e5843d042600fc2fc804b01d200bc03f808104520b0a19ac0dd01ae2f62161c29f0ebe1db405082c197ca17645f342bda596335c2068cdc853f053c0a08c38851f30142ec8c06849301240238c8884870f6466c417ba2b2020a078c03500622f5205ec0df233d02966758c3d19b9021e37886f3030e0452041c0830002021c5f9804b017a105c89b821301d2319c07880a502f6090c635803f0cee199486d828c848731ac2f985f9040e092414640a5817a03c46358417042644dc6298243014a310c4da828d8e623162052c4fb181e17cc2fb83cb087a0f3426d8bd3007e0a343c387710f66029c05280d90016315c23289b518b10a36607804b0732309c861819e848702f489b81fd82f6319a078d13718ce03c40bdc5d718c903c61098417081203c45e98c5701b217cc2fb83cb087a0f3426d84fb2532303c62c8149014e1dbc3c2811f05e2455482240f18be617e4135881d188502f66319145228e176c63340878002021c05e80f301e210640b191db03ba05ec25e82a5020d05ee336866507261b12075c4831f0102f607884191ede451c27d82d1007e19d4332846101d6))))) (q (q (q (ReplayFast.packedGroup 6 0x231205dc5b70189028e1a7885711d5021e475894b05f623fa041c707251d016e2079324801f16d416f400580b2003c0028193184d015e23f80ec800b003c0cb800f030e0014007805900020ea437886f30be617e408a805b01462fcc61f80d501a6091c6318c57083a09f407592b1033a0334007803913ca0164607800107521bc42f986df18ce142c272893d164e3f6445f4005801e021c0c3819300b2015c0008c65181e2fcc61f84e301f60354123811b18c61e0404180050f1a46dc6304087801e021c02d40a38326003a02dc0390bf217dc07f400f80b200041d486f10dbe003c06c805b0176020c00280bf1932315c6158c9d0a2629cc0ca8001075219d433284630146327a05fc0bb00b6020c002805900020ea42f985f501d602fc4f289f1184e31946358bc318c2144c5d1827b22c902fe05d805b017b03ac8ae40838dca1bc404185388177016c00780d9019e036c02c80cd00020ea437886f30dbe318c61a8c031936337c08b8c8b017632ac18a839303ba056c2848c1d04f60c3c2718c7705ee297205dc1610179016e00780d901b6016402d8c631936058c4ea80bb0826003c06d805b01b2326c65592930e62338a05dc00f01b6016c02c8c6302c6036464d8fcd072a4a8400780d901b6326c0678c03022e338c66a800f01b6036464d80cf1806045c6458c3500020ea433a866508be17cc2fa8cab062a2b4456285fd04f64a1202dc0cd00020ea433a841d0176016c8e491a902c616542ab405b800202fc00780d9019e2fe40788c99073630ac05d8163083a016c37286f108ce121429d8ca10a9e145426d83dd237620442228783193e0e6427b8c12817f02ec1c980cd252a02ee20e800f01b2033c02c80cd00020ea42f985f517e6315c02580f101d6045c5e180bb1fb200f4958895c81770a3463540a3888a137c5ac40838822457a007c05917a6063c0078be10bea17dc0418be90146001405d83f6814700041d4800f17c2020c5f49141172e2f340518bce817712345f180d51795028e28780fb00b22f4c02b83990f021e3409883f9019a06dc0da8bdd179603c42468be3019203841508bd88107003c5f08bcf0dca1bc42fa85f70b3a020c29b841307e23d5c083408380020ea437286f10de61bac2fa85f70dbe47bc8168beb08262e5c5f285090a222e1a007cbcf00021b9437883d30736003c5e680fb0106167428a853b017602fc5e581c308de028a05fc51500020e6c02c8bd300ae016c066898f20ae119c05183dd038a20645ee8797055a04cc5eb831509022f6a05dc5150b3a00041cd86e50de21bcc36f8bd11d4606e405185a1138d020e007805917a6020c5e580bb17c603845ec811717ae02fc5e68bcf00020ea437886f30dbe05840b1827b17b62e5c2848bd5061e0bdc8c240bf80b22f4c06680be81772fa402c8bd301062f2c025800f00ae0334372866d0dd619949128485018a032400a80bb087a048c0b1841d03ba12f45bc92770b7d048e5e78bcd01f600041d48b9703d902ee2428bcf07a600041d486e50de21b7c90a91c9083e2e5c5f285090a722fac2898b868107003c5e6800107362f3c02d80d501a62f8c5ec80eb17d6020c5f380bb0bfa09ec5ea40bd872a077205dc00109ca0edc400878b0731020e02c819517a5003e5e780830a1e14542898be917ca003c5e580d501222f8a007c50f00b22f4c0ad80cd0cea1bc4007812317c606440ee80e10af22f6410a85bc8107020c5f1805917a606442ed8be6810701645e9800107362f3c02b805b01062f2c0698bd901d62fac0bc8bd102061154098879310260f8430d89e517ad020e02c8bd300020e6c1e98bcf019a1b9437886f30dbe003c5e881030106028c23380bb17d214ec751819100020ea433a86f10cca1b7c2318be72392156c5f2850309be2e1205dc04b007600041d486e50cea1bc40c891a92206107429c85ba8107003c5e8804b02b600ec0db81b917ba2fa424281dd032203241bb91030b7d016602d80cd0002035c068808300b245f45e580eb022e2fac5eb80f117c20e6c30d80bb179e04bc5e88103034202f409183e107ca458a091c0f117c200041d486750a1e14542898be917ca121420e815f024a46a205ec05901ae02ec5e7805b22fa03445e58083022e2f5c0758beb01e22f8430d812f17a2068405e80010736012c06686f30bea1b7c5e681230a262f9420e8fd904f62f6c1878bd505ee0c54530412f800203c45f0839b001e48945e68be9035a1454091c65110e102ee06b8059010645f40758beb01a22f2c08b8bd701e22f8430d80bd0096430c05d40bd800217cc2fa803d12ba17f45ea40bb80b2035c04180d11796045c5eb917d01d62fac0788be10c3600042f985f504f62f542fe80bb070a2d1205dcbd10be617d45ee81a513a101660418001075201641c480bc80b3034405d8059180a020c075872f1815016606880bb02463004000808301d6302c2fc85f304fa2fd42fe8039019a17d420e805917de27945fb861b12be3f645fd831515a1016620e812f0002034405d812318020e6c04180eb181617e42f9827d17ea17f401c805b019a1b9402681591fb201fc5fd824117ee186c02c880b105e0edc21e84db097247147ce810680b3078402c87bf0f6a085c19391ae825f000406880bb024630041cd808301d6302c2fc85f304fa) (q (ReplayFast.packedGroup 6 0x8ee4f68a0108d627d417d8a13143e280482689e108d627d4173836d04b2427c50e82110d3a183c7cc8a150476262450c8fd7016e3dcc507432388720fe211dc69d04b222b4457836b13da262438e821105ce43e43fd87f90f9621843f382951f1a4044310831d064602d411d8401230d11ae1a88a2088cb1bdc28183a90001072609685a703921e743cd8fcb1086455c82a8a131416164c5104461942a286426289e10b4e09643ff89ec88bf01ec85943ad9eee3d4c180c63f258504a698c8506821747742bc810b025102e634486a30d85029e1e483cb0e1a141a005d1e708820eb2004c22d06021dec05c80090016029a199c6e90e820cca22cc4ff0b05115e1b0930688ab0d5c2cd4433811a02c2216c6870d91103e17190e080771e1c01d440d8e360f6c34d85ab085213147a68470802b0054875401d802a0072204c0151fb50ffe00a910287f3005477c43f7802a3fea1f4c01509ad0f9600a857687c7005490b43df802a3f621eec0151f050f6600a862c87af005481543d5802a3f521e7c01508650f3600a842c85bb005416e43c5802a3e3a017c015005d01fe00a807e845709b411543bf8882341a1dbc6f1262600021d9c73f25710ebe37886e70dda1b849704395802a10747e4438d86de2ef21c4c5a719d10df634e87c8857b10ac15e434b8e721c121a2c37115b10cee1b88fce866b15fc53e43338e1a220a115c22b07ad0c5e2d690cc861f0db4574403b827e00ea072c3fb01c90c362db8f64860b0ddc38542f98d0e2c72050c377014105c613a817085a309d438942c38b6a414a15ec6a520f909de3388276855b1c943ba429f8e06158a148c6ff0a55046637f91008143096c7e1403b81f60462001c441000e1dbc0508003001a00ea055c015078e134416e842d0156118a0b6c0150cee05b2146c1a31a95093e0328051009a01a436d86e10e124baa120c6630cd21252109c1af0382381a0f0cd191d7e110475941dd9a06110c71a41998bbe176c7604181a0aa410443d4131a5c6405412784a90d4a10ac2489211082a239a07fc275061d02fe32190088107409c06480c5097a12dc04986a712a501c62d089ce80df0054309406d834204c2035c2e3064e085a01fcd6b1d060a2c745403d8626466a01dc0370882100c84240158106244c1ad80148073198c3a54015802a020c4ba40198cf6117a00ac08312260d3c00c8213017e00ec036806b00de01c41718327002a259401c81dc802b1c64041819901fe005201dc083017e0b8c37f803b128a06644b04015802a00f401f893b11e622e434381e10c2a0db449f86351f8100ee38c80832046005401e803f09b60bec0ee88b511ee1a1c0f08615142e130c31a818080330064120403980da00ec01f80710b164aec01c40198106005445d8213010625fc38c83270106005400c86a311fa400c1b683c50ff6447c4b5882711621c84746909f248a0f4c2ce849d08fe2294498869f25dd090604188e484272314041c35706c2084c0418015003201bc038821f04821c84712865306f63fca120c35700de0d84109808300e2193c12086890d461b1415f8015116e242447788cb04fb0964148424186c2243210bc70321e9085638b887684270d8448c41ed84221c3a0f0c687007a00fc997412385c6048a0eec93b11b60bec47c41d5864e0b8c17c4087808a417a00ac087002a0754384897e83ab021c00a897f00da00ec01f807103aa132c2aa85970a09075601d803f0b2e142a0ccc03d007e1c34092c6870c2d028e0518462824717b47ef4017898a423486640158246005c00a88988247005445240398aaa141200bc06d007600fc03887091e961b9c39185550a1100560cc81231e9600ec01f81990a0a01b40358039002e005403881dd033e04940bb92b70aa9049609281998b2a165c2c5857d12262564494835f084e22c41ad834f118a23f41728169245e3ee2099c1bd036a3832097cd77037234e2092c839024700ec01f81178db61b9c28541159ca2446470140ed82d20cec2af40a3885612f2043c0a3010e028c0768115022e225c17d8894822f04543588017002a05dc7c9811700e201b43588017002a05dc7c98553022a01ac01c803f0a82048c2db90070ad604bc8d482fb08ba23342c28d251e41048e2d3854100da005c09a904d1c8a04b446541158d6201b400b801500e223cc469889d02ee0dbc7c98553022a24d2076c0a301da23cc44e806d00e2155c469806b00de0dbc08a89350e463d2c480411580da005c09a88d300d601bc0388543025a38b41bb890081db01b40388557022a049409782fb11a203b446f8721024503b62d284c10a8a03b2097c4c10a8a23c42d288ef06ee3f4447d80eda00203b2092c12511ea1c8c7a588ee824b0bec46b872302473d2c4654115854a045408bc8d705f623d208ad2570a8a045447b859f11de232438b806d002e0a9409b806b00de01c41bb8fd11ea223ec44b8fa3025a20dc7168e15062e1c5208ad2570a8a01b40358039007a01bc03882fb11b2232c1bb8fd11ea2225438581691156343472e826d1cbe0b3447041078afe1ffa07fc8e505f623f2076c0bf05f623e404188fc817f236c04188e48147028c038834f00da01bc0358900814701bc03680a3069e0ccc01d803f00e20d4c1ab80bf10724454391818b0aa6374205fc8e5064e) (ReplayFast.packedGroup 6 0x6d471547a7925a16044ad47a5941a160450d47438e862c6a3cdc2a11e891e5e03480650aa90b6e245890280bb0b6c02e47359ade1cd40d181a11a850b6e1af82da8eeb3b4c3ba8dde8a2b092c84a44fb8a2a13ec0d181a11a791d463a889bc89f735a40da8dfe851b381c6b881b51ca903b626280ec85030a0427d828d1cb11e560db8d948f27382c0e08d748efb1df473881a11c651e467528e07036e39523c7c4cd14f11e3621a842b0b351e2e1368e7a8f13299c53b82fb14b100260a180088117022c05840198cd60062329c1290ca51de63bc80c488b7199433a845a8eef199433a84628ab30f342ac87768f0b33045984009862a002230ac0450c291dfe17580fe850313ec6fb4273850209ca1d5c07d07551df60d281ab1bf5194e266923d05be4c6a09fc653027d104e20983f4879710641e547118e1a1c423bdc6b1056d1de6012809322111d0e2c08b4089db13b43a183ca8eef00bc16e83a68eeb0bdc780427f84fe067a3b6c2f91b92071c7fc8d648dbb285c57f8af5081a2c02021c049008e010c6be469388423e92018c033006e00c467d43038d260c0c36e40d581aa1db23b9c1ab0352365230ac0490c291dc60d08e66827f04fc6d881431b7d001e22280068edf0e649108e0e81ab037406a476d81aa038406c8d14806b00cc01a803119f11dae01392648ec34ac46218180876f1b7c1db431b86260c6c76b411586260c6c74140df81be04523a8c58113991d0e2fb90048e6b35640d48dee8c9b06c469b42139a8e084c71541c381ba193208ac1150386353c0e08de48e2b0c446fe447988f21932389c1a1035606b47374653828e194a30ec233047239da23cc0e10c39001e0038479001b00dc3b1876f088a472c006908488f31dbc23c470b87fa3aea382d21d005d1b762fc86f68d5336240d58d3e8c5b1b9c81f44938ba6124a2b9c5730c591a5601991788c7737d40d58e6a805300940148176827f05240a3813f1c0115ce2b981a3034234a22b9cdb1036a34b206fc1c30ae606bc0d58d3681af107425f40d581aa035c06f8d1a81ab343c06d8e8e819f18ec6b480cf1a1d034606880d50d29197e32f8d7081ab036c06a8cf08d2b34540678d7081a3035c06f80d119e9197e1098ea48ca705340a08db28ca3177c747464da25641846c246139b9e37342ee8dbc8bb3184c2ec8d288c77035c0688cf28147028c25f44339b8a36dc0d48d32811b10cc046806307c518e66d98dbf035234ba316cd2b1b7606a46d7462184ce40bc15b461d81a635c230bc1a91be518560218d4487df034c06c8cf0874b424c1f783a50a15184e0d481af1b6917f60d481af1c6517ae2fc86650de643a407f42c180920b022ecc1ab1a6117566e58de10bba378a2e1c68b135507e620981f88b57168c5be407180e2270a2c4c73f0e8216f22c1c5831dce08cc7674583846a08e4766432b85ee35e201ec13f062600f43ca832a8aef150c18b45739bda39440d48d568387070c0dd81a5036e34e20e1c115034606846a0400985160022099c12f026606840d38d4c825f070c099812e8387353c6f281c31cb5158e58c84a11645114e0a484528007100c00144c18afe13022adc58121d915661de802e88ef08442d883db08ed147e34d851e82c31ac43a5406f82c203cc0374553899a162453c4477816e1a7c7d98fd70fd2197c23b440980961022102c1e70409153e019917a851f10f41474547899a10d4295c58b0ae504ce0d1813280f301e497645159aa639340d48de88a0300a4011826889f704ac72c81a10352358227bceb1088a3452278c5891f0a19a48ee44e79cce39a42208d0a89af135c74c85e11d2d135e2f385e51dfd134690c80f3072d13062d18169253a43da25cc04f048a01fa256d09b02ed125e12b92f28927179c2f28f2c891b085c42c860288d717747dc44618ba6172c75342f99d2a39e417b8dc085573ff42f285e71e2108ee6fc81a91ac5073653582e31555072615590270cf9060651181c913c2060439181cc8303287c0e489e10302287439081cd9e9628020c0ca1513da08ec0c08a19131204b42db8a0f0e3e16741ed81cd0c6a216c431883d0a86146a0e6ca150476060450c85b7141e0f6c4f68989025a1c7c0e489e10b3a150c28d883b104e21ec17c8fef140106064f681c913c228042a18181141e262418b88371086415450592d3143d06060e489e11402150c7a58721143a131411d859d0d3606041ed8a0b081a187424e8635197e287a0e4c9ed13120dcc11d8493143a1c8435481c914324a942da8a0f142a1a7c05b871f025a07341e98633041e280423589f504b20b9c7eb41c9892628744c481c9054a283c34f80b7091a27b41b989f508c20964173887d041e40ca0e4c55913da0dcc1438a15140211ac0e489f4892727b44c4837304761c741088493142a04b424b8a0f0b6e2864500846b13ea0964173887d12ce3eba24bc69d016e0f6c0e64493931227b411d82a50b6a283c50c80b7090627d4246c46b1401120e108869d06e60964173903310f911864fa898913da0b9c1b682590476167439086a90c660f4c2308a15054a16d45078a19016e21f426e90f088c327b41b682870476143c38f812d0906283c2db8a19039311840b485df0391120e34f80b70399120638f821107b6214438743f9819603240128075043d))) (q (q (ReplayFast.packedGroup 6 0x7e48e6849492271a8c489448b89161a942428913a41e1b2235bc2fb15bd10de35b8b36885b1a8c21642358b1210da117c6870d1603dc89a86ca83d708f411782351d9502fe33581eb017d04ce39a840507f604cc75c49018a522402486c7411ec124264cc8327133d170618a8e88886f16f421b85c09207240c0db81ab1c9d240e70081a51bd5240640391d8901320244808d6b036a3802480c1a3034234fa47fd2e7256923f63a58bc68f671ecc74f48fb9d2a0c5474245fd9b3a17f4756433180f601f419847338e5e1ccc77a48f9848a1eb21f5c6cb07d61b2247bc3fb080a335a452c6c90d961a843274891a176106c2824145828a22944488e9891eb16ec17485be91e70eac8fa45098db61422478c4cb237a0fdc29b488d95060c9c55f47b99da23ba41368d1c817f02fc10f45398cd63ffa05fc0bf044d140e29c805b0a050c6e265850a86230c6c1888e2288db22dc823446982ba2232208c411096d00f66138c0f18b2316c822803c829f1ee4234846d1b4505160a781448e2b1c5470048ef949228cc17d8a3691d73eec5ce48e5899a141a138c1f50d0609c2470c2e70639237e2508b72842b1bec10a48db94ee0c9c55b48d9864e2b32091c71f0245235e1088ed891ab2ae417d8b2a91a7250c5c542b784c60ada284c6e70a110fd67b483f481571a6405548d18e1a4b0a466c691078e1c34924465d85ca1bfc39d865c91971cbc3988eee8e1f0b34387885b041e18d415a8fee88cb1b9423248c98d122642412c8250d91228e35382cb2485034e21791a68013034c00448998cd219c436146bf8ffe077a1bfc8a311323aaa0e2c1b91ca207146f242d986fe1a2434b82d885af0b3c978429984e61afc14c82d6918b1b7c378920d00011ede3db8b9c917f3a6c6e382f71cfd22ee2a2931c91732d345a344658dbe1bcc3788464916b22d42c2931c916b150c45a48a98a862bda3c8c8a90f2122d62a28b58902320446cc8e2f036a39b2408c8111ac206dc6a5463b987e06ec5f945cf8c76395c75381b71c11172e45a85cb1c5a06d46cb45cb836e06ec6a444938b9e124c2e545cf89263b1c2e78ebc916f191c322807e900b201475388051cae06ec6b948b59abe39ac0e08df4909321245aa48a39132228a458c9490b0a24b244ac895161122be46a812d126d22ae45581a51f1522ae73781af1ac5226644c88aa915b0b3491148ab8e2637e40d98dec8b9717842e58ec0837306e40df8e02915322a40d281a11c5522a673481ab1be522660d281a11c6118ee86e863a900b201473581a31b2d20160d281af1abd1efe6cd8e3103523aaa1d0c3a1113107363df81cc8f2720143c9929a82a337647854145828a054470048a5829a050471048a39cb606dc706489d8dce140a44cc05b1005225e4498b0d13b522560d581af1a9122460a18e08910b06a46c74411882e10441d342b7843a0ada441c2fb15ad1b1e29091350d8d21d62f28ce690e3150c2a28b2890c715142a18b8c90b3218c795485790ae2162437c4b3096201fa132c07b04c9216642c85cb0ba63b1212ec25d005d198e26686630ae9218e2ed85df0bae3af242bc5c510ad216679885e51d91215e2eb85df1d8d2156074862a90a3295c7c48b0e8fdf1a9425487ef2029212695a8b5290772af41938a8090673dfc97b8f52904b1a84412482f85ee09b44f348258ffe386a40cc001088a10fc5f142198cda199410c86c2902f00041d480af0eed204e5908b2e810703a40414811837607046fb470580521dac08687048f5f1ebc52044318d1610c41ec480b8d4e0acc36248099bd635540d48e4e900f108420e86c6900b20140d581a91b31201671781af1a95200e352849a9003107490a47ff8842107436547f38002101c1fd8cdc8c472c3c3118ada8fe32cbc5a383b116311fbe90784948fdb0b2c1bd47e98cd219c436447d996d20ec45d747c989863fd481847bf85ce0b9452f4483816e120a3dbc57f17690a6e812829a85c3058c7e642a38c9642b41708556803715242a5801a85330a64151867c8b57374c2d58e49035236b20dec1bd1ad919361b0859a87c34abc51e423b901e0f82099c1331ab606a46f84133834606846a2412f826604bc11d81ad0c991e2e7bb83631efd01b6081806c8e23134c7a340db9a2a1e2c747400381b6000a099c16702651c2e39c92888d1f16bc97e406d828201b20ccc5c503310cee2d7833a899f133c388416d8de605b21e8c68f07a11bd601989ac87b31bd41ec43e98e820fa233cc40b0e1519be7178e6d03723c622d5c1ad0362352a038c5ab00e1199e337867909350c4e333867908c50c4618983111c2d198e2de85c1086a477230ed2cf07d1127e386849e8887110c7978d2708823c9227bc61d1cea08d474541e189ee0782221c4431a4210fc69144438886111478f42b58cc619ac15a44f78f6e13da3dec9a5130e266495189b28f731ee479347bb81e642421f7c1c9110d033e1f780ce8f7311bc6d247b7888610fc68947b59a0a06a467a47b39b2606a4713476f835239021ccc43307321dbc70f47af8b02293223bc37308ed1eb60f5821e8f530e0c3a54617885e431223cc6df0de61bc41eb4247848e30921f7c0dd07dd070e0e18478851b0a343d481a30c2d1ea66ae81a11a8d1e563ca8df31aba070473447958f521e546a347a98376) (ReplayFast.packedGroup 6 0x24400492a1249649a496e824b00223d0c3a1835f032e0c0a006c16d0006002c1db815f09b6002400085f30bea17e42fb801d18d6318c950924b084249a425c8403087e03848a182290496315462c8c53008e04840178081032e2f4c621800d065214ca00ec08f0bba338a005c00902da000c2a690ad21ae49a463585dd19c618ac7a18942801305b40018001006e0ea463380590092136c1db815f001233bc203800b087a116c3bb841d012203bc809850f00fe313c114801d187601140a0905d00d900762878003000214a40fb801d19da336404491bb08de301a005c00302da01241db815f0012002c04880f9032e031a07cc41d000619b433286df068e0f540f282a51091031e001800102da01241db815f001233bc2038c6700b200dc2f985f9193e03e40638309196605340aa823f191e011c7f3826b0415055600183b70be617e41858208818f000c00083a921ca0602005c001000605b402483b702be0024677840709b617e42fb8ce1024200bc040894b228233641cd800b032e2f9a004c00318ce01640008037075217cc2fa92a10c92492c2109269193e450c25c8229049632cc647814d008e00247f39067027a48fc14388c10b86031a004c00300020fec2018cd919c2450407881f70b56301c0048c3a827b000c6478047193e000401b8fe720ce09ac91f805f118101260018c6700b205b4000854d215a435c2879269027a01fc1fb841d19b233844a5804907362c5c61d814102aa0124000800319de101c01b85f50bf2128422080e517ce203c3ab822302f505560018cef18ce01640aa8001080e000c01b83a921ca31f41da8237210504f6000800324d233bc20380370bea17e409e815f02ca05646108cb3187603ec11e8087062a088c6474105971e18dc5c8403d800600042f985f5007a15fc1ff810482db000c0fe415782ae038c028804f009a000c2fa8cef191e3364121893a814b014402680e30dd6000c2328157123e029402785f5124a00f42a09126828f1b0c2fa85f316da18dc5b841058fb218dc5b3408f8cda17cc33285f525420a0a01ec5f30bea45b2001c19500060194034803d011e165c2ab408f800600f41b0808e807b000c0328069007a15542ab859500c601a408284b7054a260a082c0690432038c028804f0bea2152047c15701c6014402685f30bea241448580a4807b000c02780e300ce05547fb804b009a062c123819d0336451402887f3008219b433282490d8a26e49598385011e00f207ac36116a5000e001829c817b12142dd4003800602f4372866d070a29c205ec19b049a0a1400186e50de21bcc37586df033a062c07a85990b2e02f4400814681eb062c0ce824d000609ec37980ff050a03d4372866d0cea1bc437586df020a0da40b6828f046616540fc428f80060a14075824d22b90416372866d020a0d5400187ed16a10936001838f0006066c0ce818b049a0d94196424d8dca19b41968363049a0412142c195000619b4332828506ce165c1b08945228a47dc36182a2850b000c372866d0cca0a1414783850d8623f2147c2850cda19943618b50850b4a848a2426d81ea10741ef41f9900218ac1eb852903f108ce37286eb162e435c8908478828f2c5c1eb40038336000a06bc251060d015e24291988007000c02b80010dca19b437886f30dd617cc33286df033a062c2cc859706c22c5c1eb87f11002201c10c4003832a015c147819d228219b42f986650d8a18ec0a3878b02aa45dc03a83ab21ae14a426d85951262035c0808002828f199433686c512ba1fcc00083a90cee17cc11982850ec204040a38c23194631fc66e87d317d60124136854e8c77199433686c50dca2d443d48bc6851f015c372866d0de21bcc37585f30cca17d436f84210c92239c48090d7033a062c2ca83d710021b22047c953000200dc1d480591f4e1d7c1478783182e31148b7808e851f18ec0d281af17e1015e462866d0be619942fa80570d8a4a040ce818b032a09242cc8361096a2d4c1528871117233aa124c8c5000204045e38ceb18462fac6288c6b12c2138c14740578cda17cc33285f50c921b2402b819d031606544ae85f50be619244a9866d0cca1b24847824b04520a244948001006e23dc124875f0dea1e0c8a592731fce48ec62085e5236a31e2126c24d0dca1bc437986eb0dbe449489083d68deb1bcc07f90450de9251603d82190c95000e0008ce300062faa0c0c6770be61994142923f0301230664f8c8f0516301a43ac959000121564a289688f4b107400083a90cea46a442a806300290c0e3d285df1885082e185820a82ab00041d486e50de21bac2f985f90dbe05541814147828e053460a46f5918a31946078c3f129e230437a41fd83fa177c43a49618dca1bc437986df0b3612d42db8ea292bb016462b80d917a5256626f84e5183d250e0088fe481c3016463180e118ad247e00085f3123e24dc1d8894c91ef23dc0004233928648c41198c7092a746448ce494f80020ea48a8494b99da33842e88c66928b33542f38bc2928748c4649493f80d2018c25f490b920e18dc485493b8c36253a49ac5b3238524063368665120124a6336866512521b12071c06901c524c64988c590286309a498c141029a30b2494d2990d911dfe02a877f043d202e7b6880a92331a8c1f54495899a429c47241f982b2)) (q (ReplayFast.packedGroup 6 0x12c962414f8d4641940258067059a0ddc83740c18b42407a039c14f1e5100de88384211f2a091439286ab24fa00dc87e815900fe01cc1dc80c1055901ce01b90fd02b2441c8fb87250d5649f42108f95048a01fc2578409220a199c3868104806f441c26591f70a4613543768f950e4a1aac93e807302ca057c0b1803709220ee433483cf043a040201bc4cb09aa1bb437091070c6a3e5412287250d5649f43208273130a4aac35d86c10e920aa440183cf006e1dfc185864d256a3f942d589dc86172d543a2845507c20d9c0c5812f0f790aa608882a9008d09ce37686e1220e3e54355926f08be10ac348849b01de0aa413943098c7e3892183c54511510c0e3a486db20750b6e13a83e301d50b661d591d685831a8c0a642b78986109c41842138cbe1dcc10942b182d2156c3cf8496855f39bc1c38e5a826b01dc03d807d02690a8e7388e33036a367201cc5970e124ad401c42a18f3e156a01cc03901e90a6e3be8eac80731c2495a872306ae00e42c99081053614942a4908906ca0d84384836b053b1d1434b908126162a045758a0311724a8a14dd0b7203a0a6a01cc7090e4600e43a2429b8996140a14cce611c3a06d46c441b3854206ca082c1050a5e431a14bc6db113906c635c81b0851f22647a44083890a020a144c23d058104762428417010503ee07d805305ee0472119c233249d0a164428e228507178c783427b8ba2173477f42738d563e5407788670f5909ae3bc906e84c31c7434e821124d504d609a88f084bf1c84319425da1fe20da126c31f0e5a14620fec12d03f9092635792571b4e29e2082c1051fc5091e7418d7b03523842121c105027508b6265870902ad072e12c837103961fdc82441418c7e3fc479f920281bb2c541b08b64812b428c04a80ca810f16bc214869f016e426412c837102d20d1419d87fb0ffa223c06e87cb104e1e8426482950d1e432c0e7822d07fa0504043423f84ae0b94260423b8c6e0a7a11bc689059a4c141bb904d1f3e11d440542359f5205bc53a826104b908ce28985111df902068368316808b0dfc040804484331a1c45b86c28417228c0a590271fa5081e46a8ae4824729b457e8123160507f638c910c812b025407741fb934e271417d89a283f304b455f41f7a0860ac40b641c98bde096443c4001800224320e3c00112250716000848a837f000422541bd800210da0ddc001046906e6000928c8367000416c41b180020a620d7c0011749069e00087ee832f0004382418d80020fba0c0c00104e505ee00082da811b00040464171800218820b6c0010391020e000808282af00041d94155800248720a6c0011051052e0009236828f0004157413d8002484a089c00102e10446000847c82130004366410580020442080c001110d03e6000810881e3000412f40ef800219f2075c0010ded038e193840e818b1adc55a4023827604e40118073018903861e0820680171b5c00540c7835e387205fc73311963c5a054ce531caa110468440a599fe381c2208e04814737bc2208cfc811f3d1400080e7053501161bf8045038a1c4c6f6408995920c9c546408183660712036c06d010206fc0d981c71a9d020603688ab1cb606ec6bb406d80da02040de8e508103069c0d88d5680db22ac755405d9e6e0fd202cce81074101262bf87c8801316540044047852e02fa022c1a7037101061738340800b01f4002403da5d24ada01bc6ad056d007620c84ec802f3db430e40158e3e005a008c6ff07a100362d2848080171c6c28e400985da0f62002c07700b9000e08984ac8003000c002800900d201940068009000a000c00083a90cea1bac332846502ae064c0c7817d08c621d47da80a50b0224e2004c003000a002c0b18009083a0036006855680130054001801d0022002200ec0050016058c001800107521994079841d0146155c0c683b68013000c1ff8009000a00041d4845b001a3f9200ad287000a0054005c0030022002400183ff0dd6119400280010752002c7f24009801200dc00e800502c619b433286c30d8a10741ea84ea806f000c00e8cef00060044080401d800a00560b1800323ee00360c783b680130014001800107520024005c1930eed0026004800303f50026002818f0006339c0008c2109c6052c0058be70002000c67384050dd61194008800916c1002e0c980048013110467080eb211e0a2464f82290496036409e400580020ea42f985f50bf20024033804f00a2038c0028bc318d6257c8b2820706ce25b2002c5df0012055c002850f0f2d001607180510fe60134002804f0082000c00080371876323c66c8cef028208c41cd861b04761d5a004c00300020ea42f986650bf205b4004800b08b6107440b80a9078a00541db800d21ae155c607926921d205942728c6b0bd645948228a8e802b057c8ff400d8bbe0022005c001001200740228bd3088a05b4001800b001a0edc01e80910a1e136c3d2801508ce03c48dd8c60808b007401e80030012002c00683b702da00042e38045088a2fa44008014808b00242e3801d007a002c006816d00060edc048850f09b600043d2801508ce121407891bb19b500f6004800b0c6a19b4332801d1032051a00ec0030012002c0068197076d003600185f30bea00f42c2858107fe0412005c0090016177c635400b82da000c00583b7001a) (ReplayFast.packedGroup 6 0x2bd2091c689036606343644081807a0204091908106c209241358ae715be29fc570424982460d941b0908106ce00f45738a6715ca2a8c26287390bda0a443ed806b13e5048e040803d0a1e16442dd8248810300f406282490b3a0d8404083652102143c14e930915ca1ce42629055108a048c449429d8a86143c2a6829d15ca150c19690550b0221147828fcb11b6455c484429d95562a9c3808aac849300f4826904b06d60924040cae5134a2a8c213808084931acc36d909f06ca4ad414e40818b5a1314287857d0b2e15741838080818b1644124403d86ba413c974803d018a00e457040c5868e2be201ec35d25d20a9401e80c506ca0d12062c4db087a0dfc856862b065a2b9455180c514ce40c438c84a1064e0b8c4228ca906950dfe196854515ca2a8c0628a6720621c6419382e3108a32b41a5435d95fe0d845714351a386431c09d8139075e141c282802b00f642e21a3c26b066b2c0419a89a7054a2bfc2a19055108a3f2c18b8aae866b0cd457f8345a5d22bb219ac34515e909ae21e8f73066a16d41358af515fe0d16576834186ee3f445858a170e1e217c43d426b86ca162c38492b506ce0d842da8f73099a1ac439f84f12102060c283850b02520e942aa83ab0576007490f8c370c961d1c13543358b1641443348f85209a2bb2194c0971f510c8e51b836114690c7e7848ee5062a391a027c04f1d323a5c2e48e9c831b03a40c6431982ce010211bcb1316c22d7c1ae8a8706322d745b1835115e22b0c1938237061e28fa18ccb5f06320c7c1af8b12863f28245b18721150e2b0c5898ff31dee0dac1c28af12592447c5ad431986ca2d82185cb9306c22caa16ec53900de422a16dc7e70f39086e35086430436438a01bc3ed006d0b0e339866b01d2040215bc2e706710ab642080c085530e147e8401f803e0b6a11ac01f0469086600f821884db007c136406f803e01ba141c01f08d909ee00f88b684e7007c4374197803e065a127c01f0861005e00f80168483007c2ac40ab803e02aa10ec01f072906c600f8322829f007c1f44115803e0f9204fc01f07c501fe00f83dc8013007c0044069803e0f52033c01f0799019600f82dc805f007c0174063803e01fa028c051022a23ea028c7151c05013e13d82831e0501366f381a91aa1012e2ca90bc8043359c0da8e4a803f008400f804b056e25ea025c21d00c601a402584bf0b2625e2025c53d00964c24156404b8e46027a00fc021043a018c034804b009a007c1859309009e12dc7b987a6809f0084025804d003e0c2c984895b043a0084025804d003e0c2c254930920ca0194028804f00d20b0c4b6893312a20f6c2aa82a91dbd007e832821d093a019400f858104e6164c4b6814f1266103403384ef024e093c48b414f8b2606c2026c04b004201342c0814e809b008415b830a80970084120830b2612260c185930900a2012c026906512da256c18682c30b1624cc4a888a707b638ec09688e8861708740318069097e12f42c9897b1ee6256a120c021043a09040a7843d127e0ade9848982848308740318069048210f421384b7127e0a949848951114e0c2c436424f86be2332120d065043a1274031804f009601a413985950b2625b40d884bd1266103412082a90e46245c6c18b79049d09ce10e893f261224b20d8cfad12f1019e832821d00c6019c034864f04820a9439184bd096e06c43518ff30aa20e1448b424181ba164c4a8414f925e164c4c140218042260c1b0891a804301940348557043a0084120869104e625244bc804f009612a41548545122e24cc6c0814f049f22f405b88a684830904034906500ce193c01080650aae087402784a90362258c4a482a912da151431b8ee4836316640d84021a0ca01940348557043a018c02880210096013403384b7127e0f24152830d063215f42cd868904e6193c1278937128224f444f85430c6e22bc723424f80d24194033864f00a2012c031821d096e0c3424e85450dfa0ca4127831f0d020adc450432986c2241a18fd06500a2013c12783b1066a3c7476e8f230c36255a127d065009a249431b824f1c8d0c6603280690aae013c18c9081116225242a28ee10553419448b814f05510c66010806907924194032855700ce193c18c8937128224e448e893d0b02150c194431980d24194033864f068201940318545063e20b44af86fd0afe0c6218fc31f124224942bf83298c6e3cca18fc58525a10c660328063009e01340338069105a248c4a6853f0e3621dc7708e4306322372156c54312a1093e06e889b025a233a0d8c21d00c601a425e86a3096e419439f806706c2420447f92b50606193c12785510c2e06c2154c2a91179087610e82418482243a154c31f12d909061b08978843b0d141548329055a08741b08051009624cc45e82410d4a3eb430892450d9224b4211843511660afc4ad868504aa1ce44c1906512da229c1b987c6855b23a415688ec868b0ca4154834506c2260c10e88bd00a2013c83282e912da254447483db11ad0d16194821d06c222f44748373114d0d062f685ef12bd0aa615483299236245c156d3090d1209cc15642a980ce01a4154836113050c7e10888e8861721147e5831711d10ab6033806920ca193c05c42a9870a419448c427386ca007c01090810e0e0d9c2cc924c813f132c04f421d809e)))) (q (q (ReplayFast.packedGroup 6 0xc4c944ed8006268a274c003139913960018b0089c7000c5d044e180062eca26fc003153d13660018b4e89ab000c4ee44c1800628ca25fc003159112f600189a68973000c4eb44ad80062bb224cc0031649124e00189d88923000c52b448f80062e9a245c0031759121e0018b3a8903000c587447d80062f1223cc003175111de0018bba88eb000c5c0446f8006294a236c003170511960018b7488c3000c5a8445f800628a222dc0031615115e0018b7a88ab000c5db444b80062ed221bc003168110c60018bc08857000c4bb436980060da2211c00314c51076001899a882b000c54a440f80062a0a206c0030b3510260018b56880b000c5b94403800629021ffc00313790ff60018b6a87f7000c56343f580062a221f8c00315e50fbe001892687cb000c4f143e18006286a1efc00314210f56001898a8793000c4fb43958006289a1b3c00317610d9600189d286c3000c527435780062dfa1a5c00316dd0d1e0018a98867f000c582430380062b2a17bc00317290bd60018b9c85e7000c59842d180062e62148c00315f106be0018b7682a3000c168414b8296054478684e11bad054627184df1bb5052e0a88f1281631d040d7814b01610a160b1834684d7000c135826f05f6298a137c00314dd09ae0018a90846308f41188246845b000c92a4215800627ba032c275024e019428542078a5220220fbc0031106285a0f4c0030b4e2eb20b8c5ed0429000e0b8836500060d841ab878882e3165c0b841c18f320f32088c11103ed03e607c81e901d505c6464800308ad048e2e780df0bc212143c840c788c226c475540c58b7e01c478c40b9816e36aa01cc5ef2345005e172825707ca1432001c0b92612000a008c0c71c0235ac0e08e94800702e40b880170dfe0d841b38a0300222cfc39c800316721c5c262835715d60b940b48257067e197413587f880070d84001835715d5000e1b08b3f0b460bc419b8169045a0d84196883b0072000c732401181720d840b8801705e2154c59185a9002216342da84b50ac60cb441d8f0280230d841b38a0306ae2bac0b88b390a861c5c12b82e505e20d84449883b06de447c7df8b4700221fe205cc361017203141ab8812818b005c1b08123018a0d5c10340c5802e4aec2a6826f002e4aec351868905e20d841b3859106ae031495a88ff21021b841b583d5050a27cc5718adf15ce07d453f8ed515ba177c7a3817d1cf90a161b382fb079a0bec1b092cd13d509be1b083670b220d5c4fd88ff21022b841b58b2c82470d842a2887125760c2a05cc171002e0d8405c854510e22cbc1ab860f0b720d9c5708b1f13f60b9412b84290bae0e9205cc1710e72005c37f836106ce09bc05c835713f62b84172825721ee1fe43fe875904d6156c594823705d216641b59081165902e61788361065a15fc00b86a302e2168c1b0873d0172166418188ff02460a1205cc57f09860d9c2d187390dfe0d84148888105e6157442280b913d608fc1ab8aa281731bfc193871902321cdc65a8cad0c6a153485680b90b7218aa179c3610cb641ec21382a515660f7c06e42918e72210481c855d1566196c148428589861a241b3873905e20d8484083d505e6430458b828102ce060c2af88bf07922114142872705ee0bd463d834a85e71bfc7828ce51daa1c9c17982f709d109be0b88361165e0d9c501823f222e2baa0b8c3610571005e1ab836706c226ec00b870906c2165c424401786c2281c57782e504ae1cf459984c1168616444248b5321021b843448b4b072a07d434192cd0f861fe4137836b07c20cfc15f86a702ce05c400b86c923f215d21ecc73907b10fb612891d687d31b2c20a8629048a474c1f5802d0c490f960db833e84d71c5c262926d04d50f8e1bb838f23d108860c7822087bf0b8c00a439b87f60e6c7d043dd883e03cc03143d985ce0dbc262882104d6131496a43d79206398492f8e94818f1aa40d480c681eb03d45e342ff84ea0bfc07543d58c1a40dc36243d181e606fc21a92dc879f0dbc0fe43cd95a60d8455d43c99b7206a469a41f983f22cea1e2c0d905890ae615c89b9261226da0abc4cb02ad0ae615c835713710ae64d789a505f6267a0b8c26702e2051c15c43b9952a0c9c56743b7a2e62dd21dac38505d101a62a5854900d107be1c28f98800305bc0ba81ef00010ece75087711c510ebe9958e2c874b3ee43cf90f6874318cc8e3862e872b20343ef87990e62085a1bfc605252e1b2a080c0c90d4a0402170c2e704b21a7410890111fba126443281b50eb50ac6212873b04b217c434f8868853b0d3c428423386c60a720a1c36f056103ee0a180fa81d304ac119405781d2015a0bdc2ed02f5039e24780e683ab1bfc0ea42d78d460b5a127c39305c1007627c801c802b1ce400a417b8b2a093a00bc741002d039e073817a811b1bbc046431193462abc1b88a3285870dcc1b7832282db0c441bf4111890e05b4161811086ff3b6c1888e2f062a3bc21a3c4210971038601680e0868b17646e04341899614dc29d854907e104d693c810d026a0fc2005c477025a16c41ed800a866b1364017430786e210a42d781690bfe1b4c36786d10daa375214ec0af26223dfc12dc2cb04b64b02135c5ad128d092612181b3a18e407413c418d84ca124a040c69f0f9900f60408aed066a00f482685b70682) (q (ReplayFast.packedGroup 6 0x11426a406f80de0e141c984d5008a488c1c0849106e6062c3df85c50b5501be2698385072601bc2bd8f4108763edc039c06d09a901c616680f480df0e4c0c591b110ad00de0cc807308d900ce06a838703b606540c9817d00664ba43d58171254e0a9439182e9223614a43a58277006e171c2ed8794806f204424940338726058c019815d0aad00ce0be819501aa0e4c019817f0e22482c8e487e901e900ce26a834f006612041b78380806703d40ed816301aa1524031822909b605f40c98195031e0e1c287839300de07440798071076e3bc40628e6d1bb63474774814909aa119c01b80fd0066036408d866f0f021e1c296880f0fae3c3c07282c705123c343dc860b1e3501c621e926700e20abc7798ddd1dd6347c07e814901b206248f240f381ea076c06a817d032606541c3839300de14a447a926709aa03cc1428381076e05b2079c6cb090a0a8c398829881ab03540ef817d0a9a10641c3818f032a045c07941c982620efa0d3c9db112604b45d5406f80de058c1c884ea82e30ba415287ba81e74b1c3a5867123bd01be1c8816300de25bc365846081ab077c1c9815c80df01bc06a86e31fa203d206ac2510c4a47b403782e903b60d32037c16307161184037822707164944365406f87160d3423086a301aa03cc037826d05dd04c60ee8445087e341206ac2a5217d033e06a9225019d003600684d480a33cec10b404d83b2076c0314039802a20e2006c493007214442768051097a0b9c02684e9001a16ec39f81fb039204c41b2817107fe1a2c30b85950912069a098c1c9026213bc006804d007216ec351873f0d0e0ae47f782cd06ee071415941c9826213bc3908b79057104c609882b880ab18fc1848055243504c601c851109da1c7c02884bd05ce013427484c5001a16ec2ce87390e7e150c09883650bda1bec0b886d907fe20f434586170a2e0f4c0d341318d0e04c415492c88263014425e84ed06da0964143800d009a00e42dd851109d212e4116869d02620afc427873104c104c680a900b07fe18d482a8feb22c100e6006804d0d461c8c2dc82b91fe62de419884ed06d613bc01c841d02620d9434392c90d8a12e431a80e282630ae42768039083a014425e87231fe60dac88f835f07a900e61ad82b8801b014425e804d09d21cfc15c860f213e3e64826851109720dac27684ef001a0b9c27c813107fe00e4394872b21c101360268051873e0ae2026c2b9039207ec16f85b520f20d9428885b709f21a8c345873f1f5205540b38587029a12f402684ed008e0144277871f10d60e143a385430df61fec3fc855110c2213431a81ed0e6e12e419383a1083a00b41de8064866b098c133833483930ffc0fd8f7309f2072422983648393109424986a3097a1cec233868705720134276805109de0db41c2869f25921b1425c863501c6072420e868506b20f52229c2b906b60d7c20e849308ce0f5426a839f009a12f4276923909dd01361bb86b100a10086229802103420132229cdfd1bce068c69d4407825a08521f9c58b0cc50ed674d85c11c150e7e00a8ef6866316ec1da85be85fb19e402d8eb485df1544315423d8b723a0210bc1f5101a1f7c3cc8603042e0bf411e840708a5041e26185a3020d0a86150887c849f16dc3168b3c84830f4c30d9207091d05063868140821718fc177409f85da0bac04f839f04810146249874b002a07ec3a7874b0e4616ec2c5874b0db61b9c3918051049e0882028c74b0db61cfc391824909da1d3c15c85bb00a21d2c39186db06b623cc19892ff10b2239425b842f021501467e88f39072e3d3c02885df02d9093e12786be86171874185422784a242d2112c5db0f2501f623c8893092611bc23a800b086100561a784610d46118c3908723002a1d1c1bc82b90c62089c96c82251e9e18bc01680250aa201f403a86cb07e6030c24d84b6802b118429784630a863e641a9840f0dfe0b8c15c872109b217bc297859d08c61ba400a84370b6e05d424c91110016144a318c5a70a8614bc26c85130006084470c90c71dc518be96c8f4f2601118e391834f090d0466658811880cf019c23142ef8d421a1c38692c305de015491586308017084434e800a877f38fc1df8e3882bb1ffc07a410b8306057408546298d460e1436446258842059403140198032024c8fc43358e820cd400f456d830e037a0fcc56d0361000e00181f88773000c1dc431180060c4214ec0030539188e001878c8c43000c446461d80063de20fdc00303f5022600180888c23000c311460d800623ba302c00311bd17fe00188ea8bf3000c46945f7800623622fac0030f0917ce00188ba8bd7000c3db45e3800622d22f0c00310a117760018f5e8bb3000c5cf45d180061d0a2e6c0030f5d0ede00183b68b93000c36e45c780061d420ebc00303ad170e00190588b63000c80745a5800633022cdc003150916660018a2e8b2f000c89945938006408a2c8c0031fc1163600188c28ac7000c463455f80062d222aec0031221156600189808aa7000c4b9454f80062efa2a0c00312f914fe00188e28a7b000c495453b8006281229cc003163514de00189148a67000c56b452f80062afa292c003155d148e0018ace8a3b000c566451980062932289c0031475144600189ca8a0f000c525450380062bd227cc003138113c60018a8c89df) (ReplayFast.packedGroup 6 0xa8e3148062816302c4031429da016018a14dc3d100c50a661f4806285272294031428f85ba018a146c2c100c50a261bf806282030404031428585ae018a10dc21b00c508ce119806284b7096c03142838612018a105c20b00c509f67cd806284f72344031422f845e018a055c0ab00c507160e2806284ef246403141bf837e018a06cc0d900c5011e0238062837b06f4031427387d6018a136c82500c50986141806284bf2264031425d89fe018a069c0d300c5094613d806280b30164031424b8fd2018a092c12500c508b63638062845309cc0314227a5e2018a112c80700c505ee0bd8062843b202c0314219a486018a10bc83300c5084e22c806283fb0c0403141fb875a018a0fbd30100c507d6228806283cb079403141efa07a018a0f6c55100c507a64ff806283bf0f0c03141dda556018a0e8c3e700c5073e9158062838f4b24031414d829a018a0ddc2e900c503de07b8062834f183c03141999fe6018a0cbd01500c5064e7f7806283133e64031417f9f3a018a0bbc63f00c505c6323806282db191403141638d76018a0b0c6a700c50576352806282b31a8c03141538d1a018a0a5c68b00c505263438062827b0b2c03141378966018a09ac4af00c504ae2548062823712c403141178d92018a086c6c500c503f6361806281eb1b2c03140f3873e018a076c70d20d1039e1b982e081ab035485f40e584722a6a06cc0050859007600e929081571cfc0e340a18b6a1c8c1a091b1026901f62c591dd099a09d409384ab06c6142c24a844e80f3189c0ff80ab093d018e03e9117014201e426580e70e1a189c82383c70b2a41a412584210636152c349812700c61c94056831301f101e606c844b222e116c249816901ca0bd42f5807921e5039e24980d90896445c22d84050ab601e603c80d9089603d44258fc7222e116c249816908c2224c1bb886b08dd028623b8493222e116c06c844b00fa154c21580f501ce11bc0e980a081cf01e41bb846080f3124c03e80f50e4601f48f18475222e116c06c844b0a1e154c0b08fd108de01e404340e589260364225807d0b5e028407a40d981ea0364249807d0b52028206cc0f500fa0a9403e84610e4616d4858846f0926134c23a80b710fe4afc25a86050bd10286152847480fb124c07a84790b4e028400a803900fa0dd423040c79c16175c704407d9fa21d2c357807c8143116c44982e709260dbc19b8479025a17fc2a180c701ea118422584cd0142059c59e8fa908ea12d4302858b06a238f471580d505760ddc064828c81430b9c096871f01b2146c1e980a108de09641c680b3016e0c3423a40a187a60dbc35880a1072a095c24b838d0ff202cc3f3830d1f5e11d410783db04be10c2050c36f025a028418280b3041e073c16d8fae81b3169c1b7812d106e20fc79e87a30fd63ec40208497039e3ebc2378253072a1184059820f05921dea063c36f0b4e13142bb816904b903162958176817f131486f40b58e460eaa04cc1f705a1023e6c58e1f03523a5a03cc46f0862120c23a4073860e144a038c6b51ed5014e00283968077103c29d81f50abd00de2a7845f03ea4a7a009c3f50b021052002c073069e00340028037071e0e141c982bf01ea01c416782cd05aa0b4c1ad849106e2096494f88730ff61f1400986870a9e408422f401381ea12441b88259057e4a7c43987fb0f960a4c23686a500f2004c81b922d040a00b40dd80ef027a16cc23d9063011e00a41db8219229e182406f8ea902b2054c80d8622802712441b880991d2a004c73c8d6d016a02fc06f8e030306014c1a282f9007502fe12c83710b3a04ac05f81671f8a0cf205fc3711ca205a494f82f9126a115204cc0f5011e16cc21a81bb0a0202648d991c3026e01ec05f91df10c6201205fc0f5030e062c2b7817324ce09a401680a72176052c2ec409981be062c2ef8792811f03d435285bd011e037c2b6818b0f26499c1db408f8a52065c2f2880480f31d042c48bfd18ba16fc0d481a3185e311c298818b057a0edc6624073801a001401b8385072601cc03787410b7e03d40388485059a12441b8895480e70d6c1af800d000a03d403882cd0d0e12441b8845f253e4b342a74071869e1202037c0e7011d001600683850e7e0e3c1c9806f000a0ba416a839f00e201cc86380790d821af408080df0426062c1124079872601e445683d70e620a6a03cc5fd0e620042039c0bf0d820aaa038c2c306210016449806f070a0afc002872308de0d3c22d827d0b61001603783851fa20e3c237837306be001403c8f870aaa02fa037c385059a0b249748161002a0d6c449845b06de11e41ca84df03fa259c28640698d86105c0f24037870a00dc0f7904d1fa2473c3d5807c806f01a41668037070a0e4c26a848b0922169c1a7835b09024a7c1b882e5018e3aac2a685df1e3203b42c5845480d300dc03483850726431c063834f112d01a601b83850726276c02289db034e01a40f48e0c80d3177c2e9818b1c9100de07a838507260b3401b829d018d00de01b82d305aa0b341c2839300d201bc0ac80c480df08741fb91f7051e3d14039403780de0e3c1c28393059e00dc0c588ad03060d3c1ad8029245a135494f85ab0bbe1db201bc06f05aa0b3483b810d05a60e4c1a7818b02ee215c04c852d02b2006c8ca8803006d01be038806e818b))) (q (q (ReplayFast.packedGroup 6 0x3dcc2c5811520a219ec0fb824b055207c43058265239a0a5a007c00f000e1c8c37486db099a05642c58127095604a428580b520ea03fc1b1807d01c201fc10081e7029a0f2a007c00f000e003439186db0e7e162c1248f7302b2004400e802d030609e415d88f320ae014c030402d801a477c02d80de803b133406a8a7302fa00d2008c58b099a3e440c18652801f001c1998149002a1cfc00781d104160da2007c0070666052400687230db61cfc2c582491ee6056404a800f06be0cb4310802d0021003e0a480150db605641b4800501b20434132841f096e46b42684007800e1cfc266870d01d6003c2c584cd03620bac09391dd099e01fa007c73f02fe1334003870d01d605240ac800123be016c33d801d1ee6162c087800d001e00bc00280d9021a099414d91cd008f0a042ef82810bae031c6b981b51cad00be006832d0c422024016c18f092900762c58f73000e16d47be923d00aa0282007c00f20f1001e0ac802f000e05fc034807b02ea007411a8369005e056400e8235051a094c0bf85b70b16001c034807b029605cc0ba8167001a16d4266873f000a06647a581df03da011c1b5800104d218d4075802d0df20e840a091430a0a0ea4018806f142e0cf43fd8fed01160c9c0e0408b93d249d454b406f80de022c046832714d1023607390c905ce277c51586011485022e1e6821514b64b34552406f80de0f3410a927510a620d425d885b067a2aa2037c06f064643243fd886110b60c9c516406f8016039c05b837d15f500c60188e990bae3a6a018c5df0bca3c1200ec01d06be00c2030c621002100c60ac802f02fe001c034807b02ce05d401883a90e7e15c4030801d02a605bc0b980f104a605640cc822706d618d4256833d0ff63fb42af85390d0241fa00ec73f02b200bc00380690b1605fc03d81750b6e16d40189093099a0da40cc8f4b07063e5c00e906b00de01dc03a80a7005a3a3410f864f011a06641b5800d011e0c9c3d982470e5e022c1208efa811f0f3410a92cd0a4902363a685430846022e006812d063e1cc4710406f82fe16dc018800700d201ec0ba802f0e7e00742c58571099a01bc42c403182fe0564003806900f615c40ba802f0e7e00c4030c00503020da2018c17f0b6e001c2c585050b6a133415d862b00d201ec82b83ab221e15c40ba800d0b3a00bc26d8031005a40641d382090aaa104c0b2861900c2056410c836880c300342db85b506be0a640c3808d001a167403080dd0116023c2ed8e931d1234647b188bf076a08aa047ce0701b6101a045c5e70bbe04dc7768ed30f6a1dd471f8315045501860f085e7026100c615d862b075605d48ea826d02a6022c106836903320e0c04680310bce177c21981311dda3b4c41787b4806304fc01886150386078475784f700c21d9441587870732129c2ed8dc31ec603ec705408d811e176c0d4407b8b1616d40ac8fa923be19a421d843900f608b4282822505760eac7b8829280f7067c13f9262806b3ea48ef8669087213d401a822c80d3001c2c5817f0b6a056406a85050b6e13340be8fa923be19a421c889100d101be2089134806b01ec4b740078306162c7b98035005e136c7d491df23a210e42da8007238619a400681590e7e016c021917101ae079202dc66900de0aba021c6211011001e8e18669001a0564002819902220a8c11681f709f61cd4140809123e611a420f92dd028a04cc40490a1019a08e400385d71a2e34340d18cf6806b13340ad8179167a3ea48ef896f0cd200d40cc81db05464b740fb403592de13ac125402f899a06c48ef8127005e133413a850b0ad605fa017c4cd0362477c26681b10e7e09d4075808d00b6010c175811305e2056404b80ef02a600bc29081bd037e2074013874903324a942b58f97024e0d6c255837b07da0a1c0be8187019e00d400684db057602ec30a809f09ee177c2c1409f827e027c219811f0f0e1f5c16286511b0d027e09f809f0d2a1d8c31c86130faa039204fc4a3094a2c42021c5b50a6a13cc904402f82e605647c98f970e9215ac04b812706b612ac2668113033205643a4837b0e7e09d407582ed05d600bc1dd800d1f264a94046805b186e06c4077815305e2136c24a82d905760eac09f80bb096e02c411180e100860344062809f0c721cc42ea409f813e1a52062c23103d61eca04fc09f018a179c17e40c59b521dbc761409f8802102c75b85df1e4d025e39f84cd04ea03ac04682ed05d605643358097005e0eec04f92a503c9027e39f84cd04ea03ac046805b013e0bb41758097005e0eec266873f04ea03ac17681b10226031425585b502830eac327409f8e7e133413a80eb05d605643199235054e3f42046c09f06520a3202ac4cd0e42056439f8283029205dc02a825d0e1a09ec07583c10282080c046801f03620cd40aa8147013505060bb872103de0502088c73f02220a8a157d027049507fe44a83ae8353179c74d41219ae63a1c1458e9080f30fc42c2829080cf1654057869900f2189c1e3812103fe019a022c0450019058e0b1811082631ed409881a91b3e11146d24131826238fa09bce13035235fa00dc13700350aae31a8637021a05241e641c18382085211ac2350299018e986806280d301a4031405580aa018a154c62f00c505060a080628217042c03142418482018a11ec23d00c5) (ReplayFast.packedGroup 6 0x10541dc823a8023143c2a18015001a169c00285fb001605640008011005a052c2ca8197022e01742dd811b02fe05048a186e70366391402583b901d1004631a850f002a003407980050002139429184e101ce0dbc838851908ae0ddc826821d090a004200ac0010e423f4484f8f4b06d616ec00a801186b6004200ac7210e7e11fc23d8c3721de23e40df401181e600040fa84e50a46105488f83e0801f016c001c4c50b3e150c38b800d00060014079800f002200540169055017e212c7e3835f042a005c1ad8422802b143c0ac8001032e07b42dd84bf0c6a427c28f8532801f00342cf85430e2e143c0ac80010a4a04b405f802d03d2065c08b85bb093a427c2e44003801a167c2a187170a1e002c2978003062e004405f8837102a12b401687dd11020d541a9853b081e188403586ff00aa1cda005c00b001e0d7c179400f80160d541af85a48017000400a80f30b260c2c006800b0a1e0a940dd92e906d6183400780210522140c1e485450afe1bf48188429016e1a7c12a8b350092211c3e588271e2a0a542f88211073500860b482e700ae21ac0d787fd08520cec00c875908d5003e29f84bf010e1492005c001002a03cc185800d000a17cc2fc800b032e00b482a88451f960c5c10a83030a4a08fc1ad826a8017000407985f90b2e17cc185800d0b4600140ac85bb209a427c30680990016004400782ab0a3d00562978001086e0bcc00685a30e7217d42bf84c30e3201bc1a9832d0c42103c17180150eb220f493d90cf0932013c24340158296151437e801502b21cfc44487370c6a1b640cc80fd19620d0c010406f898615fc2d18739000200b420687cf108a0d4c19686210232103a02bc05704ae041a027d1e306f216e40ac873f047a052c0958353020206e41968621215a013a036c25704b20f92034c06d015201a40db80a480db1e44036806f034a028a037c3b308823402036c1ab0342139a034cea11a221104752406186ba123c28e830f0a0d016e000843680af0bec10a405589fa157a029c25906e20a82023c5b30a8d011624587170a8612041c08011029211541f9816706b64a7c37f83cf064e1f943f58f3d111621ac39b8491008718d40c9403d89820ddc2974035884a109c22b402f8a4600bc25f4031895a12640398436805f149418384c0805b14e4232800107fa0fec01780dd005a0032017c46501e60fc41fd82e700020ff429e83ef054a4ba40068409080600640e9849d01b20d2a016c46501e600441f8402b82ba09ca011c0c30196478c15d402182961134077401f83c2110c0d681c8803b00348e18185032204ba00cd0cb09ba43e2008c5ad02d2131438b82e707b204b41b790ff0fca20dc126400f835e0bec25f4007801a05a401e81d68003001c0ac873f001e00442ce85b50b6e003400c81670ade15ac00e80051f2e0d7c0be835b030e2164912802102960a340f680d30002007c3c9874701d6181c0a8401f8bae03cc00281ff06ee0d2400f402181e609ac01085e300f207fc1bb83830bbe183401881cb01110086079879306ee0e0c3068031011217cc05c401f8c1a177c090401d800e17d40ba8019802200340118353004200642db85b5001e001c01c86210056007c88e85f3003900ae88d922709ad008e00385f50043008401181990dce4292011c0110b6a003c010873f000a05640a5811703da107c0418387004500960ec8250801717e4292800b0a05008e006928b0b1e011a010c00701e6001400c8011001a16dc2da800f02b21cfc01283770046052406c81c702220434132817107ba4b6409c804709f62024010835f0c1a15a40cd828b06b603bc2b9826b040a17cc1954025800a006400885b70332014c37381db032a15e40fb92dd0495008e0a88005001a056439f874706ee090c011919900ae0fe4065807700ea009c1d0827680470ddc002828901e618342f985f9004600bc01682370d020bda00cc011001a16d4007800700321ad4012802b0706037a016c0f30bf200b4017823705ee06bc2f682b0805f03cc016859b0bda1bec1d8838907f500b61f8833f07620a42015c00d071617cc2e5402580220064012835b25fd00962db80bb0192009404983e2803300ac217828d029600442db873f005a007c89e80ab023a0062016c9f1051d00ae00885b50d6a00342db800f000e1cfc196925b074644a425b88590ace0bfc3a385f30b9d008e71b8da1036a39ca00fc0110b6a007c015813b001a001c01785f4803f0044006800f0e7e008c06f8747005e00b40fc80470ace007c1bd8267033a026a017c353005b0cb40214023802216dc2da802302724a2c1324023802200342da800f000e008c3a3802c804700442da873f0046090a016c8711009008e13a80110b6a003c35a862109ad00460ac8f930022495c008802d246600340078023025e063409c4023802200b40ac92fb02b2008c3cd82af0af5008e0068753049e0114011806c805b00440ca85750dce05fa00ece211b1a06d47314011831605f442b800f800e05647c9854c800f001c00787470db61334008858b0aea060c4724011801a0044003800f0e8e0b7c39087230dd21b6c26680d5218e0aec16c801d02be162c3c7857520a2142c315905704be182c6c880ff0c41007626691eb239a097c2954011801e0ddc00280070e8e0b7c39087230dd2)) (q (ReplayFast.packedGroup 6 0x10c2f7834f002a00b4019801d001e1a14018802f0056004434d92610eba1fec40d80350cf6058400e800f005a1a1400b81490036111c2be8025029e0c64006402f803a003c12b802e806b00b4019801d001e1a142f78031000a006c01580110d36498419787fb10ba187c808820f003209f41a7836b056e0052015c02d008e002c00e800f0056006a019c425084e0044023800a80631cec017c34f002900ae1a7800d0286005200ec35f0039008e0ee810a802f005c1af8017003b0d540154017802e00741a9802a8043002c0a1800c803b0d6c00bc033002e00bc010801b0e32001c193870305c6003c34185ed00460074035848d053e1f843ed86350c7a18dc3e287e30976004c0e7820f06420c74001834f0052005401882870e76095c80681030ed209c479d81e3058a0e7404287548067008401980030036003c003806b0fb612ec3f187e10f8a0b8c193829f0c7a1c0c2f6834f002a00c439d825720060f3c80687b104e20f14263808502d61f42019c01b000e1c0c00785ed0e7213143d887db00d500c600380152156003a014c34f005100060008044805f000401b402b80021842014c0010bc1009e00085dc804b00041db402380021562010c0010a9d00760008540803700041c040198002124200bc0010915005600084808027000423e4011800211b2007c00108bd002e0008454800f000494f4003869a00060008003000e03cc00c800f06d6003400581110cfe054c0a58149005a0044036801305ce0a84271851906ce0a942f682b108ad004e000851d054a00ba008c00701e60064191800f001604440a5802d0292054c059800d0002164c001835d09ca0f2419f82a50b46095404085028017000400380f30032003c006801106b60e0c00a800b00360d7c001801d0ac6163400985990e9a13c420a801703a60d1a00ec007000203cc00c800f001a00441ad8383002a002c00d859106d60d7c03683390ff21f9c3ef8005000600742e683e50a0e00f400b806b06c1007600e8523097e14fc043401d8e320c9c470820f0bbe00fa00dc32304de140c2928327016e177c6b5400b800e03cc000801b09ca000400180070032138c1ad835f001e0dac00583b9082a0f842918519061e447c270821306cd006e00a8007001e0e0c1af835b002200341b5801901e6000400d81a7003a1644036833905420e943fc802d0caa10a43ef8017005e13c41ef806b06ad007613785030646149419380b71ad6363c2f2818b040e3632004c3270011006e003801506b600640798003000216ec84f874d0bee018200ac00706b6003400c80f3000a000c00082a5032e00b4271850706ba16440294011802a001a007c007003203cc0028003000206ec0c48fd10b76003c06c8149026a0a74012801a801f001c0028001037606242dd819703321b9c36d80031fa20064079800b001e00443b5822f003a006e1cb832500c1004600381bb000a00040c485bb032e0664007802d00e2003437386db0032002c010918f0022006c07a802701ee0074034402183760014038800d01be00560198014803b00cc539401b83760014038800d000206242dd801900462a4c091401981e6001400580010e7e3d2c1bb92e9209a1b6c3738721043a16ec00881c5001a01c406c80f5056a0914111802b22b600a420d8a730245001e00382a50035002638c82112151001e004802d0002001c1aa853b0d0a003421b8739006a12642e88019003a144c12a85f11046210c19786d30181007601c80068033001c24c869f0072144a003c009005a12642508001086e168401a801b0ba212b400c8007001a1584423884b0eb2207c7e38031088e11241d4809d003a1964010401d904e0564238847307a602cc00e82570a76096c09e930306c6085a00ec001086e1ce4005876724e2157c00e84d88063195c0104019895a002401684990942000421b85d10a261a7c12c8031075200ec342853b06c6103c1728019001900ee2508739088e1fd440d86d3055900c62568009005a000401d8031001900ee289800b0cfe1a14340853b0abe0d8c386905b03fa103c31a84d90a5e170c071401d8e1a07f200dc003090d002600480af06aa002c0338001086e12642af84ad06c6103c00d823304b600341b581f302d214bc0ea91692191006e256855d0a6e000421b851303a60032004c003000210dc29d8499090e1ce42d08429002e157c00485131e2a1fec00d8353095a400c297401b800210dc21487390a763c543f0840f00d614ba004c4990072005c2af86fb095a0034000843702d214ec12b80170abe1a0c00584290a6e136c00e87c100821fec3fc87fd0e161d6426c856504361b5c2648009081e00ec02840098016132c391873f0212012c0bd801b00110106000843702d2095c010c0410a5d00760b488410976159436b90f6802f002c26585950e1a411c313849f02ae049c28a401580160e1c0c7819504f20662008c0010179003e0028159021a045c20f800b0db61b9c39091430c9e050403a84b7001e1d1c1108396801f00140ac810d022e107c39081410016062408880590a12007414b4003802a004400181590002003c00280f3001a005c31a810d02920d9a00bc5430e2e1394291841507720f3c37f92530e6d00561ad800e8023000c2878001001e03cc00a8011050a0d6c0e684e107c2) (ReplayFast.packedGroup 3 0x3000e0d3c00680050002005a002c005000f0d3c0134005802e0524386800501da0f1c2ca854b132e098411480ad08b90016018802f003600740078017005a1a140198005003200a4011801300120d6c00340098bde1a7400487eb0cc10016002801700160ea400881c70025002e1a78015005a005c3868005003a003c0a4801b04f604944cb816d03f60134010827d00c6017c006801f0286002a00fc00d09961d042c5909702c60c6c082801f024e149c07c4021802e1c3400e81250292265c1a78015001e006c1338263040a01942c580208023006c38c80170292))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27330 : (runProg 6 (evenMask 217) (s27330,get4 s27330 0) p27330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h48 h60 h64 h78 h79 h91 h94 h112 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u48 Z3270 48) 60) 64)
  have u62 := (R u64 (R u60 (R u48 Z3276 48) 60) 64)
  have u56 := (R u64 (R u60 (R u48 Z3281 48) 60) 64)
  have u32 := (R u64 (R u60 (R u48 Z3283 48) 60) 64)
  have good : Claims4 f s27330 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,(R Z5121 u32 32),Z899,Z899⟩,⟨(R u4 Z1828 4),Z6074,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2582,Z7191,Z2582,Z2582⟩⟩,⟨⟨Z175,Z3858,Z175,Z175⟩,⟨(R u94 Z1117 94),(R (R Z5348 u32 32) u56 56),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨Z2009,Z6402,Z2009,Z2009⟩,⟨(R u53 Z2759 53),Z7408,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4430 u32 32),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u94 Z1319 94),(R Z5564 u62 62),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2180,Z6755,Z2180,Z2180⟩,⟨(R u57 Z2954 57),Z7719,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4731 u62 62) u63 63),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5748 u56 56) u62 62),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u48 Z2350 48),Z6966,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R Z5181 u62 62),Z966,Z966⟩,⟨(R u68 Z1864 68),Z6154,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2639,Z7243,Z2639,Z2639⟩⟩,⟨⟨(R Z250 u14 14),(R Z4092 u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1163,(R (R Z5417 u62 62) u63 63),Z1163,Z1163⟩,⟨(R u48 Z2032 48),Z6482,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2833 117),Z7453,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z473 78),Z4484,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1365,(R Z5600 u32 32),Z1365,Z1365⟩,⟨Z2217,Z6860,Z2217,Z2217⟩,⟨(R u121 Z3036 121),Z7808,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z706,(R (R Z4960 u79 79) u91 91),Z706,Z706⟩,⟨(R u65 Z1692 65),(R Z5794 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2403 48),Z7011,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u68 Z1002 68),(R Z5256 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z6238,Z1937,Z1937⟩,⟨Z2696,Z7281,Z2696,Z2696⟩⟩,⟨⟨Z317,Z4275,Z317,Z317⟩,⟨(R Z1203 u32 32),(R (R (R Z5442 u32 32) u63 63) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),Z6581,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2904,Z7476,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z551 4),Z4572,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R (R Z5630 u32 32) u62 62),Z1473,Z1473⟩,⟨(R u60 Z2245 60),Z6908,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z722,(R (R Z5010 u62 62) u79 79),Z722,Z722⟩,⟨Z1746,(R (R Z5864 u56 56) u62 62),Z1746,Z1746⟩,⟨(R (R Z2452 u79 79) u112 112),Z7073,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R Z5322 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1974,Z6322,Z1974,Z1974⟩,⟨(R u53 Z2736 53),Z7344,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4354 u56 56) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1234,(R Z5511 u32 32),Z1234,Z1234⟩,⟨Z2149,Z6658,Z2149,Z2149⟩,⟨(R u121 Z2933 121),Z7623,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4686 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R Z5670 u62 62),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨Z2319,Z6928,Z2319,Z2319⟩,Z3352⟩,⟨⟨(R u1 Z814 1),Z5067,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7161,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z914,Z5128,Z914,Z914⟩,⟨(R u4 Z1836 4),Z6090,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2601,Z7197,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z202 65),Z3863,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,(R Z5361 u62 62),Z1134,Z1134⟩,⟨Z2014,Z6422,Z2014,Z2014⟩,⟨(R u117 Z2781 117),Z7419,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4450 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R Z5579 u62 62),Z1328,Z1328⟩,⟨Z2186,Z6764,Z2186,Z2186⟩,⟨(R u121 Z2978 121),Z7725,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4915 u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1637,Z5756,Z1637,Z1637⟩,⟨Z2380,Z6983,Z2380,Z2380⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R (R Z5192 u62 62) u63 63),Z970,Z970⟩,⟨(R u53 Z1885 53),Z6182,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2649,Z7257,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z263 78),Z4127,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1167,(R Z5422 u91 91),Z1167,Z1167⟩,⟨Z2059,Z6509,Z2059,Z2059⟩,⟨(R u117 Z2843 117),Z7457,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z490,(R Z4506 u62 62),Z490,Z490⟩,⟨(R u60 Z1410 60),(R Z5608 u32 32),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2222,Z6884,Z2222,Z2222⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7827,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z710,(R (R Z4978 u63 63) u79 79),Z710,Z710⟩,⟨Z1712,(R (R Z5812 u56 56) u62 62),Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z7025,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5275 u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,Z6262,Z1948,Z1948⟩,⟨(R Z2713 u124 124),Z7287,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4314 u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1210,(R (R Z5462 u62 62) u91 91),Z1210,Z1210⟩,⟨(R u57 Z2102 57),Z6602,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2909 u128 128),Z7483,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4584 u62 62),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,(R (R Z5641 u32 32) u62 62),Z1487,Z1487⟩,⟨Z2270,Z6912,Z2270,Z2270⟩,(R Z3258 u128 128)⟩,⟨⟨Z728,(R Z5023 u79 79),Z728,Z728⟩,⟨Z1760,Z5923,Z1760,Z1760⟩,⟨(R u48 Z2459 48),Z7079,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1070,Z5329,Z1070,Z1070⟩,⟨Z1982,Z6338,Z1982,Z1982⟩,⟨(R u117 Z2740 117),Z7364,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4364 u62 62) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z5516 u32 32),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,Z6677,Z2159,Z2159⟩,⟨(R u121 Z2938 121),Z7656,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z615,(R Z4696 u56 56),Z615,Z615⟩,⟨(R u94 Z1548 94),Z5682,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2323,Z6934,Z2323,Z2323⟩,Z3359⟩,⟨⟨(R u65 Z845 65),Z5083,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z6018,Z1802,Z1802⟩,⟨(R u48 Z2476 48),Z7176,(R u48 Z2476 48),(R u48 Z2476 48)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R Z5146 u62 62),Z935,Z935⟩,⟨(R u68 Z1851 68),Z6118,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2607,Z7216,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,(R Z5380 u62 62),Z1151,Z1151⟩,⟨Z2024,Z6442,Z2024,Z2024⟩,⟨(R u117 Z2785 117),Z7429,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4461 u32 32) u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,(R Z5587 u32 32),Z1346,Z1346⟩,⟨Z2196,Z6784,Z2196,Z2196⟩,⟨(R u121 Z2982 121),Z7782,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4929 u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u94 Z1644 94),Z5763,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u78 Z2384 78),Z6989,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3712,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z5207 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z6202,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2662,Z7262,Z2662,Z2662⟩⟩,⟨⟨Z277,(R Z4182 u62 62),Z277,Z277⟩,⟨Z1175,(R (R Z5430 u63 63) u91 91),Z1175,Z1175⟩,⟨Z2068,Z6517,Z2068,Z2068⟩,⟨(R u117 Z2847 117),Z7462,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z515,(R Z4546 u62 62),Z515,Z515⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5615 u32 32) u62 62),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2233,Z6892,Z2233,Z2233⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7843,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z714,(R (R Z4983 u32 32) u79 79),Z714,Z714⟩,⟨Z1729,(R Z5826 u62 62),Z1729,Z1729⟩,⟨Z2419,Z7038,Z2419,Z2419⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5302 u63 63),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,Z6286,Z1961,Z1961⟩,⟨(R Z2717 u124 124),Z7298,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4326 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1224,(R Z5494 u91 91),Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z6618,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2920 57),Z7535,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4616 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u94 Z1530 94),(R (R (R Z5648 u32 32) u56 56) u62 62),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6919,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3263⟩,⟨⟨Z758,(R Z5042 u79 79),Z758,Z758⟩,⟨Z1764,Z5966,Z1764,Z1764⟩,⟨(R u48 Z2463 48),Z7120,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1101 u30 30),(R Z5339 u63 63),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1998,Z6358,Z1998,Z1998⟩,⟨(R u117 Z2744 117),Z7368,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4378,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,Z5522,Z1288,Z1288⟩,⟨Z2167,Z6716,Z2167,Z2167⟩,⟨(R u121 Z2942 121),Z7701,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4708 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1567,(R Z5698 u56 56),Z1567,Z1567⟩,⟨Z2336,Z6940,Z2336,Z2336⟩,Z3376⟩,⟨⟨Z859,(R (R Z5101 u63 63) u91 91),Z859,Z859⟩,⟨Z1814,Z6038,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7181,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z5166,Z942,Z942⟩,⟨(R u68 Z1859 68),Z6138,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2613,Z7224,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4070 u32 32) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,(R Z5406 u62 62),Z1157,Z1157⟩,⟨Z2028,Z6466,Z2028,Z2028⟩,⟨(R u117 Z2789 117),Z7439,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4466 u32 32) u63 63),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1355,(R (R Z5594 u32 32) u56 56),Z1355,Z1355⟩,⟨Z2212,Z6789,Z2212,Z2212⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7791,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4939 u32 32) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1659,(R Z5781 u62 62),Z1659,Z1659⟩,⟨(R u78 Z2394 78),Z7005,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z5234 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z6214,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u60 Z2674 60),Z7268,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨Z302,Z4214,Z302,Z302⟩,⟨Z1179,(R (R Z5435 u32 32) u91 91),Z1179,Z1179⟩,⟨Z2079,Z6570,Z2079,Z2079⟩,⟨Z2895,Z7469,Z2895,Z2895⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4560,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1469 u30 30),(R (R Z5621 u32 32) u56 56),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2239,Z6902,Z2239,Z2239⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z718,(R (R (R Z4989 u32 32) u62 62) u79 79),Z718,Z718⟩,⟨Z1737,(R Z5856 u63 63),Z1737,Z1737⟩,⟨Z2444,Z7049,Z2444,Z2444⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R (R Z5314 u32 32) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,Z6306,Z1968,Z1968⟩,⟨(R u53 Z2729 53),Z7303,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4338 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1230,(R (R (R Z5504 u56 56) u62 62) u91 91),Z1230,Z1230⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z7598,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4642 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u94 Z1537 94),Z5663,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2295,Z6924,Z2295,Z2295⟩,Z3337⟩,⟨⟨(R u78 Z796 78),(R (R (R Z5052 u56 56) u62 62) u79 79),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1773,Z5982,Z1773,Z1773⟩,⟨(R u48 Z2467 48),Z7140,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u94 Z1110 94),(R Z5343 u32 32),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2004,Z6382,Z2004,Z2004⟩,⟨(R u117 Z2749 117),Z7402,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,Z4398,Z387,Z387⟩,⟨(R Z1310 u30 30),(R Z5549 u62 62),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2176,Z6734,Z2176,Z2176⟩,⟨Z2946,Z7708,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4716 u56 56) u62 62),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1594,(R Z5723 u62 62),Z1594,Z1594⟩,⟨Z2346,Z6954,Z2346,Z2346⟩,Z3384⟩,⟨⟨Z887,(R Z5114 u63 63),Z887,Z887⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7185,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z908,(R (R Z5123 u32 32) u56 56),Z908,Z908⟩,⟨(R u4 Z1831 4),Z6078,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2585,Z7193,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z176 1),Z3859,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u94 Z1119 94),(R (R Z5350 u32 32) u62 62),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2010,Z6406,Z2010,Z2010⟩,⟨(R u53 Z2760 53),Z7412,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4432 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R Z5573 u56 56),Z1322,Z1322⟩,⟨Z2183,Z6756,Z2183,Z2183⟩,⟨(R u57 Z2955 57),Z7720,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z4732 u62 62) u63 63),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u94 Z1633 94),(R (R Z5752 u62 62) u63 63),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2353,Z6967,Z2353,Z2353⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R Z5182 u63 63),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨Z2645,Z7244,Z2645,Z2645⟩⟩,⟨⟨Z251,(R Z4104 u79 79),Z251,Z251⟩,⟨Z1164,(R (R Z5418 u32 32) u91 91),Z1164,Z1164⟩,⟨(R u48 Z2035 48),Z6486,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2834 117),Z7454,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z479 78),Z4492,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1367,(R (R Z5604 u32 32) u56 56),Z1367,Z1367⟩,⟨Z2219,Z6871,Z2219,Z2219⟩,⟨(R u121 Z3037 121),Z7810,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z707,(R (R (R Z4964 u62 62) u79 79) u91 91),Z707,Z707⟩,⟨(R u65 Z1698 65),Z5802,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2405 48),Z7018,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3467⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z5262,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,Z6246,Z1939,Z1939⟩,⟨Z2699,Z7283,Z2699,Z2699⟩⟩,⟨⟨(R Z328 u79 79),(R Z4305 u62 62),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1205 u56 56),(R Z5444 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2089 57),Z6582,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2906 u128 128),Z7477,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4581 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u94 Z1475 94),(R (R Z5631 u32 32) u63 63),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u60 (R u48 Z2248 48) 60),Z6909,(R u60 (R u48 Z2248 48) 60),(R u60 (R u48 Z2248 48) 60)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z723,(R (R Z5011 u63 63) u79 79),Z723,Z723⟩,⟨Z1749,(R (R Z5865 u56 56) u63 63),Z1749,Z1749⟩,⟨(R u48 Z2455 48),Z7075,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3791,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R (R Z5325 u62 62) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,Z6326,Z1975,Z1975⟩,⟨(R u117 Z2737 117),Z7348,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4361 u62 62) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R Z5512 u32 32),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6666,Z2151,Z2151⟩,⟨(R u121 Z2934 121),Z7624,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4688 u62 62),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u94 (R u78 Z1543 78) 94),(R Z5671 u63 63),(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨Z2320,Z6929,Z2320,Z2320⟩,Z3353⟩,⟨⟨Z833,(R Z5071 u62 62),Z833,Z833⟩,⟨Z1790,Z6006,Z1790,Z1790⟩,⟨(R u48 Z2472 48),Z7168,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3639,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,Z5132,Z915,Z915⟩,⟨(R u4 Z1837 4),Z6094,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,Z7198,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z206 65),Z3864,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,Z5368,Z1135,Z1135⟩,⟨Z2018,Z6426,Z2018,Z2018⟩,⟨(R u117 Z2782 117),Z7423,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4452 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1331 94),(R (R Z5582 u56 56) u62 62),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2187,Z6770,Z2187,Z2187⟩,⟨(R u121 Z2979 121),Z7771,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R (R Z4919 u62 62) u79 79),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1638,(R Z5759 u62 62),Z1638,Z1638⟩,⟨(R u78 Z2381 78),Z6986,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z5197,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z6186,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2658,Z7259,Z2658,Z2658⟩⟩,⟨⟨Z264,(R Z4130 u91 91),Z264,Z264⟩,⟨Z1169,(R Z5423 u91 91),Z1169,Z1169⟩,⟨Z2060,Z6510,Z2060,Z2060⟩,⟨(R u117 Z2844 117),Z7458,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R Z4507 u62 62),Z493,Z493⟩,⟨(R Z1415 u32 32),(R Z5609 u32 32),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2223,Z6885,Z2223,Z2223⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7833,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z711,(R (R Z4979 u32 32) u79 79),Z711,Z711⟩,⟨Z1715,(R (R Z5813 u56 56) u63 63),Z1715,Z1715⟩,⟨Z2412,Z7027,Z2412,Z2412⟩,Z3483⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5283 u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1951,Z6266,Z1951,Z1951⟩,⟨(R Z2714 u124 124),Z7294,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4318 u32 32) u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1212,(R (R Z5471 u62 62) u91 91),Z1212,Z1212⟩,⟨(R u121 Z2112 121),Z6606,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2910 u128 128),Z7499,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4586 u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,(R (R Z5642 u32 32) u63 63),Z1499,Z1499⟩,⟨Z2272,Z6913,Z2272,Z2272⟩,(R Z3259 u128 128)⟩,⟨⟨Z729,(R (R Z5027 u62 62) u79 79),Z729,Z729⟩,⟨Z1761,Z5954,Z1761,Z1761⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7080,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1076,Z5332,Z1076,Z1076⟩,⟨Z1984,Z6342,Z1984,Z1984⟩,⟨(R u117 Z2741 117),Z7365,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4366 u63 63) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R (R Z5517 u32 32) u56 56),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2163,Z6682,Z2163,Z2163⟩,⟨(R u121 Z2939 121),Z7657,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4702 u62 62),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1553,(R Z5685 u62 62),Z1553,Z1553⟩,⟨Z2325,Z6935,Z2325,Z2325⟩,Z3372⟩,⟨⟨(R u65 Z849 65),(R (R Z5089 u32 32) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z6022,Z1803,Z1803⟩,⟨Z2507,Z7177,Z2507,Z2507⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z5151,Z938,Z938⟩,⟨(R u68 Z1853 68),Z6122,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2608,Z7221,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z213 65),Z3881,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R Z5388 u62 62),Z1153,Z1153⟩,⟨Z2025,Z6450,Z2025,Z2025⟩,⟨(R u117 Z2786 117),Z7430,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4462 u32 32) u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,(R Z5588 u32 32),Z1347,Z1347⟩,⟨Z2198,Z6785,Z2198,Z2198⟩,⟨(R Z2998 u124 124),Z7787,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z4935 u62 62) u79 79),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u94 Z1646 94),(R Z5766 u62 62),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2391,Z6990,Z2391,Z2391⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3713,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5220 u62 62) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z6206,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2665,Z7263,Z2665,Z2665⟩⟩,⟨⟨Z281,(R Z4184 u62 62),Z281,Z281⟩,⟨Z1176,(R (R Z5431 u32 32) u91 91),Z1176,Z1176⟩,⟨Z2072,Z6518,Z2072,Z2072⟩,⟨(R u117 Z2848 117),Z7464,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z517,(R Z4548 u62 62),Z517,Z517⟩,⟨(R (R Z1445 u91 91) u124 124),(R (R Z5616 u32 32) u63 63),(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩,⟨Z2235,Z6895,Z2235,Z2235⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7844,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z715,(R (R Z4985 u32 32) u79 79),Z715,Z715⟩,⟨Z1734,(R Z5830 u62 62),Z1734,Z1734⟩,⟨Z2438,Z7042,Z2438,Z2438⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3775,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1023,(R (R Z5308 u56 56) u62 62),Z1023,Z1023⟩,⟨Z1962,Z6294,Z1962,Z1962⟩,⟨(R Z2718 u124 124),Z7299,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4330 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1226,(R (R Z5497 u62 62) u91 91),Z1226,Z1226⟩,⟨(R u121 Z2121 121),Z6622,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),Z7553,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4626,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u94 (R u78 Z1532 78) 94),(R (R (R Z5649 u32 32) u56 56) u63 63),(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨(R Z2292 u124 124),Z6920,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3317⟩,⟨⟨(R u48 Z765 48),(R (R Z5045 u62 62) u79 79),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7123,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3830,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u94 Z1104 94),(R Z5340 u32 32),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2001,Z6366,Z2001,Z2001⟩,⟨(R u117 Z2745 117),Z7372,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4382,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1290,(R Z5530 u62 62),Z1290,Z1290⟩,⟨Z2173,Z6719,Z2173,Z2173⟩,⟨(R u121 Z2943 121),Z7702,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4713 u56 56) u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1570,(R (R Z5703 u56 56) u62 62),Z1570,Z1570⟩,⟨Z2342,Z6941,Z2342,Z2342⟩,Z3378⟩,⟨⟨Z864,(R Z5102 u32 32),Z864,Z864⟩,⟨Z1815,Z6042,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7182,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,(R Z5170 u62 62),Z950,Z950⟩,⟨(R u68 Z1860 68),Z6142,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2623,Z7234,Z2623,Z2623⟩⟩,⟨⟨Z225,(R Z4076 u79 79),Z225,Z225⟩,⟨Z1158,(R Z5407 u63 63),Z1158,Z1158⟩,⟨Z2029,Z6470,Z2029,Z2029⟩,⟨(R u53 Z2818 53),Z7440,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4468 u32 32) u63 63),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,(R (R Z5596 u32 32) u62 62),Z1358,Z1358⟩,⟨Z2214,Z6823,Z2214,Z2214⟩,⟨(R u57 Z3013 57),Z7792,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z4950 u62 62) u79 79),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u1 Z1663 1),(R Z5782 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2395 u112 112),Z7006,(R Z2395 u112 112),(R Z2395 u112 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3721,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5245 u32 32) u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z6218,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u60 Z2680 60),Z7274,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨Z303,(R Z4246 u62 62),Z303,Z303⟩,⟨Z1180,(R (R Z5437 u32 32) u91 91),Z1180,Z1180⟩,⟨(R Z2080 u112 112),Z6574,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2897,Z7472,Z2897,Z2897⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4566,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1470 u30 30),(R (R Z5623 u32 32) u62 62),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2241,Z6904,Z2241,Z2241⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z719,(R (R (R Z4990 u32 32) u63 63) u79 79),Z719,Z719⟩,⟨Z1740,(R (R Z5858 u56 56) u62 62),Z1740,Z1740⟩,⟨(R (R Z2449 u79 79) u112 112),Z7053,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R Z5316 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1971,Z6314,Z1971,Z1971⟩,⟨(R u53 Z2731 53),Z7304,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4346 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,(R (R (R Z5508 u62 62) u63 63) u91 91),Z1231,Z1231⟩,⟨Z2136,Z6642,Z2136,Z2136⟩,⟨(R u121 Z2930 121),Z7601,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4644 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u94 (R u78 Z1538 78) 94),Z5666,(R u94 (R u78 Z1538 78) 94),(R u94 (R u78 Z1538 78) 94)⟩,⟨Z2299,Z6925,Z2299,Z2299⟩,Z3339⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5053 u56 56) u63 63) u79 79),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1782,Z5986,Z1782,Z1782⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7141,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3839,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u94 Z1113 94),(R Z5344 u32 32),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2005,Z6385,Z2005,Z2005⟩,⟨(R u117 Z2751 117),Z7405,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4402,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1311 u30 30),Z5553,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2177,Z6740,Z2177,Z2177⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7713,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4720 u56 56) u63 63),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5730 u62 62),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2347,Z6960,Z2347,Z2347⟩,Z3385⟩,⟨⟨Z888,(R Z5117 u32 32),Z888,Z888⟩,⟨(R u4 Z1822 4),Z6058,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2560,Z7186,Z2560,Z2560⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,(R (R Z5125 u32 32) u62 62),Z911,Z911⟩,⟨(R u4 Z1833 4),Z6082,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2598,Z7194,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z180 1),Z3860,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R (R Z5351 u32 32) u63 63),Z1125,Z1125⟩,⟨Z2012,Z6414,Z2012,Z2012⟩,⟨(R u53 Z2763 53),Z7414,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4436 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1325 94),(R Z5575 u62 62),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2184,Z6758,Z2184,Z2184⟩,⟨(R u57 Z2956 57),Z7723,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4905 u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u94 Z1634 94),Z5753,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u48 Z2359 48),Z6976,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R Z5186 u63 63),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),Z6170,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2646,Z7245,Z2646,Z2646⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4114 u62 62) u79 79),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1165,(R Z5420 u91 91),Z1165,Z1165⟩,⟨(R u48 Z2041 48),Z6498,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u117 Z2835 117),Z7455,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z482,Z4496,Z482,Z482⟩,⟨Z1394,(R (R Z5606 u32 32) u62 62),Z1394,Z1394⟩,⟨Z2220,Z6874,Z2220,Z2220⟩,⟨(R u121 Z3039 121),Z7812,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z708,(R (R Z4966 u32 32) u79 79),Z708,Z708⟩,⟨(R u65 Z1700 65),(R Z5805 u62 62),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2406 48),Z7023,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z5263,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z6258,Z1942,Z1942⟩,⟨Z2704,Z7284,Z2704,Z2704⟩⟩,⟨⟨(R Z329 u79 79),(R Z4306 u62 62),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5449 u91 91),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u57 Z2095 57),Z6588,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2907 u128 128),Z7479,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4582 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u94 Z1476 94),(R Z5638 u32 32),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u60 (R u48 Z2254 48) 60),Z6910,(R u60 (R u48 Z2254 48) 60),(R u60 (R u48 Z2254 48) 60)⟩,(R Z3205 u128 128)⟩,⟨⟨Z724,(R (R Z5019 u62 62) u79 79),Z724,Z724⟩,⟨Z1750,(R (R Z5868 u62 62) u63 63),Z1750,Z1750⟩,⟨(R u64 (R u48 Z2457 48) 64),Z7076,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3792,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R (R Z5326 u63 63) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z6330,Z1976,Z1976⟩,⟨(R u117 Z2738 117),Z7350,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4362 u62 62) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R Z5513 u32 32),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2154,Z6673,Z2154,Z2154⟩,⟨(R u121 Z2936 121),Z7625,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4690 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u94 (R u78 Z1545 78) 94),(R Z5678 u62 62),(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨Z2321,Z6932,Z2321,Z2321⟩,Z3355⟩,⟨⟨(R u65 Z840 65),(R Z5072 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z6010,Z1791,Z1791⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7173,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z916,(R Z5136 u62 62),Z916,Z916⟩,⟨(R u4 Z1838 4),Z6102,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2605,Z7199,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z207 65),Z3866,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,(R Z5371 u62 62),Z1137,Z1137⟩,⟨Z2021,Z6430,Z2021,Z2021⟩,⟨(R u117 Z2783 117),Z7425,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4454 u32 32) u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1334,(R (R Z5583 u56 56) u63 63),Z1334,Z1334⟩,⟨Z2188,Z6774,Z2188,Z2188⟩,⟨(R u121 Z2980 121),Z7772,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4920 u63 63) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1640,(R Z5760 u63 63),Z1640,Z1640⟩,⟨Z2382,Z6987,Z2382,Z2382⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z5199,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z6190,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2660,Z7260,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z269 78),Z4165,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1172,(R Z5425 u91 91),Z1172,Z1172⟩,⟨Z2062,Z6513,Z2062,Z2062⟩,⟨(R u117 Z2845 117),Z7459,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z512,(R Z4508 u62 62),Z512,Z512⟩,⟨(R (R Z1442 u91 91) u124 124),(R Z5611 u32 32),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,⟨Z2224,Z6886,Z2224,Z2224⟩,⟨(R u60 Z3068 60),Z7834,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z712,(R (R Z4980 u32 32) u79 79),Z712,Z712⟩,⟨Z1724,(R (R Z5816 u62 62) u63 63),Z1724,Z1724⟩,⟨Z2414,Z7031,Z2414,Z2414⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5290 u62 62),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1952,Z6270,Z1952,Z1952⟩,⟨Z2715,Z7295,Z2715,Z2715⟩⟩,⟨⟨Z334,(R Z4322 u91 91),Z334,Z334⟩,⟨Z1217,(R (R Z5479 u62 62) u91 91),Z1217,Z1217⟩,⟨(R u121 Z2115 121),Z6610,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2911 u128 128),Z7508,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4600,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u94 Z1527 94),(R (R Z5643 u32 32) u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6914,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,(R Z3260 u128 128)⟩,⟨⟨Z730,(R (R Z5034 u62 62) u79 79),Z730,Z730⟩,⟨Z1762,Z5958,Z1762,Z1762⟩,⟨(R u48 Z2461 48),Z7112,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3542⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3808,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,(R Z5336 u56 56),Z1088,Z1088⟩,⟨Z1986,Z6350,Z1986,Z1986⟩,⟨(R u117 Z2742 117),Z7366,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4368 u63 63) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R Z5519 u32 32) u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z6690,Z2164,Z2164⟩,⟨(R u121 Z2940 121),Z7674,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4704 u62 62),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1564,(R Z5694 u56 56),Z1564,Z1564⟩,⟨Z2332,Z6937,Z2332,Z2332⟩,Z3373⟩,⟨⟨(R u65 Z851 65),(R Z5096 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z6030,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7179,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5159,Z940,Z940⟩,⟨(R u68 Z1854 68),Z6126,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2609,Z7222,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4062 u79 79) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R Z5395 u62 62),Z1155,Z1155⟩,⟨Z2026,Z6458,Z2026,Z2026⟩,⟨(R u117 Z2787 117),Z7435,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z436,(R (R Z4463 u32 32) u62 62),Z436,Z436⟩,⟨Z1349,(R Z5589 u32 32),Z1349,Z1349⟩,⟨Z2207,Z6787,Z2207,Z2207⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7788,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z4936 u63 63) u79 79),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1649,(R Z5777 u62 62),Z1649,Z1649⟩,⟨(R u78 Z2392 78),Z7003,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3716,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z5222 u32 32),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z6210,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2666,Z7266,Z2666,Z2666⟩⟩,⟨⟨Z289,Z4198,Z289,Z289⟩,⟨Z1177,(R (R Z5432 u32 32) u91 91),Z1177,Z1177⟩,⟨(R Z2077 u112 112),Z6521,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2891,Z7466,Z2891,Z2891⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4554,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1446 u124 124),(R Z5617 u32 32),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2236,Z6897,Z2236,Z2236⟩,(R u60 Z3072 60)⟩,⟨⟨Z716,(R (R Z4986 u32 32) u79 79),Z716,Z716⟩,⟨Z1735,(R (R Z5833 u56 56) u62 62),Z1735,Z1735⟩,⟨Z2439,Z7044,Z2439,Z2439⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3776,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u53 Z1027 53),(R (R Z5309 u56 56) u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,Z6298,Z1963,Z1963⟩,⟨(R u53 Z2724 53),Z7301,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4332 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1228,(R (R Z5498 u63 63) u91 91),Z1228,Z1228⟩,⟨(R u121 Z2125 121),Z6630,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z7557,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4628,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R (R (R Z5652 u32 32) u62 62) u63 63),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6921,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3319⟩,⟨⟨(R u48 Z767 48),(R (R Z5046 u63 63) u79 79),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1770,Z5974,Z1770,Z1770⟩,⟨(R u48 Z2465 48),Z7124,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,(R Z5341 u32 32),Z1105,Z1105⟩,⟨Z2002,Z6370,Z2002,Z2002⟩,⟨(R u117 Z2747 117),Z7399,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4386,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1291,(R Z5540 u62 62),Z1291,Z1291⟩,⟨Z2174,Z6725,Z2174,Z2174⟩,⟨(R u121 Z2944 121),Z7703,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4714 u56 56) u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1583,(R (R Z5707 u62 62) u63 63),Z1583,Z1583⟩,⟨Z2344,Z6942,Z2344,Z2344⟩,Z3380⟩,⟨⟨Z882,Z5109,Z882,Z882⟩,⟨Z1816,Z6046,Z1816,Z1816⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7183,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z5178,Z956,Z956⟩,⟨(R u68 Z1862 68),Z6146,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2634,Z7239,Z2634,Z2634⟩⟩,⟨⟨Z228,(R Z4082 u79 79),Z228,Z228⟩,⟨Z1160,(R Z5411 u63 63),Z1160,Z1160⟩,⟨Z2030,Z6474,Z2030,Z2030⟩,⟨(R u53 Z2819 53),Z7441,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z464,Z4476,Z464,Z464⟩,⟨Z1363,(R (R Z5597 u32 32) u63 63),Z1363,Z1363⟩,⟨Z2215,Z6852,Z2215,Z2215⟩,⟨(R u57 Z3014 57),Z7798,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z4951 u63 63) u79 79),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u1 Z1668 1),(R (R Z5784 u56 56) u62 62),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2401,Z7007,Z2401,Z2401⟩,Z3463⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5246 u32 32) u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,⟨(R u60 Z2681 60),Z7278,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨Z304,(R Z4248 u62 62),Z304,Z304⟩,⟨Z1181,(R (R (R Z5439 u32 32) u56 56) u91 91),Z1181,Z1181⟩,⟨(R Z2081 u112 112),Z6578,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2898,Z7474,Z2898,Z2898⟩⟩,⟨⟨Z546,Z4568,Z546,Z546⟩,⟨(R Z1471 u30 30),(R Z5626 u32 32),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2242,Z6905,Z2242,Z2242⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z720,(R (R Z5000 u62 62) u79 79),Z720,Z720⟩,⟨Z1743,(R (R Z5859 u56 56) u63 63),Z1743,Z1743⟩,⟨(R (R Z2450 u79 79) u112 112),Z7070,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R Z5317 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1972,Z6316,Z1972,Z1972⟩,⟨(R u53 Z2732 53),Z7315,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4348 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1232,(R Z5509 u32 32),Z1232,Z1232⟩,⟨Z2145,Z6646,Z2145,Z2145⟩,⟨(R u121 Z2931 121),Z7607,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4674,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u94 Z1539 94),Z5667,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2316,Z6926,Z2316,Z2316⟩,Z3341⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R (R (R Z5056 u62 62) u63 63) u79 79),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1787,Z5994,Z1787,Z1787⟩,⟨(R u48 Z2469 48),Z7142,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3840,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1114,(R Z5346 u32 32),Z1114,Z1114⟩,⟨Z2007,Z6386,Z2007,Z2007⟩,⟨(R u117 Z2752 117),Z7406,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4414 u62 62),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1313 u30 30),(R Z5555 u56 56),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2178,Z6748,Z2178,Z2178⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7715,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z4729 u62 62) u63 63),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5731 u63 63),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2348,Z6964,Z2348,Z2348⟩,Z3386⟩,⟨⟨Z890,(R Z5118 u32 32),Z890,Z890⟩,⟨(R u4 Z1825 4),Z6068,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2576,Z7189,Z2576,Z2576⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,(R (R Z5126 u32 32) u63 63),Z913,Z913⟩,⟨(R u4 Z1834 4),Z6086,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2600,Z7196,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z186 1),Z3861,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,Z5353,Z1129,Z1129⟩,⟨Z2013,Z6418,Z2013,Z2013⟩,⟨(R u117 Z2780 117),Z7418,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4448 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1326 94),(R Z5576 u63 63),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2185,Z6760,Z2185,Z2185⟩,⟨(R u121 Z2977 121),Z7724,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z4908 u32 32) u79 79),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u94 Z1635 94),Z5755,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2379,Z6978,Z2379,Z2379⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R (R Z5188 u56 56) u62 62),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),Z6174,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2647,Z7246,Z2647,Z2647⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4116 u62 62) u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1166,(R Z5421 u91 91),Z1166,Z1166⟩,⟨(R Z2053 u56 56),Z6502,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2836 117),Z7456,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4505 u62 62),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u60 Z1398 60),(R (R Z5607 u32 32) u63 63),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2221,Z6878,Z2221,Z2221⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7819,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z709,(R (R Z4977 u62 62) u79 79),Z709,Z709⟩,⟨Z1706,(R Z5809 u62 62),Z1706,Z1706⟩,⟨(R u48 Z2408 48),Z7024,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5264 u56 56),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,Z6260,Z1945,Z1945⟩,⟨Z2705,Z7285,Z2705,Z2705⟩⟩,⟨⟨Z330,(R Z4307 u62 62),Z330,Z330⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5452 u62 62) u91 91),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u57 Z2099 57),Z6594,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2908,Z7480,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z557 4),(R Z4583 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u94 Z1481 94),(R (R Z5639 u32 32) u56 56),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u60 (R u48 Z2259 48) 60),Z6911,(R u60 (R u48 Z2259 48) 60),(R u60 (R u48 Z2259 48) 60)⟩,Z3256⟩,⟨⟨Z725,(R Z5021 u79 79),Z725,Z725⟩,⟨Z1755,(R (R (R Z5871 u56 56) u62 62) u63 63),Z1755,Z1755⟩,⟨(R u48 Z2458 48),Z7078,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z5327 u32 32),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z6334,Z1977,Z1977⟩,⟨(R u117 Z2739 117),Z7362,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4363 u62 62) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R Z5515 u32 32),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z6674,Z2157,Z2157⟩,⟨(R u121 Z2937 121),Z7639,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R Z4692 u63 63),Z599,Z599⟩,⟨(R u94 (R u78 Z1546 78) 94),Z5681,(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨Z2322,Z6933,Z2322,Z2322⟩,Z3357⟩,⟨⟨(R u65 Z843 65),Z5076,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z6014,Z1799,Z1799⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7175,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5142,Z917,Z917⟩,⟨(R u68 Z1848 68),Z6110,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2606,Z7209,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z208 65),Z3868,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,Z5376,Z1146,Z1146⟩,⟨Z2023,Z6434,Z2023,Z2023⟩,⟨(R u117 Z2784 117),Z7428,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4456 u32 32) u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R (R Z5586 u62 62) u63 63),Z1338,Z1338⟩,⟨Z2189,Z6781,Z2189,Z2189⟩,⟨(R u121 Z2981 121),Z7778,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z4922 u79 79) u91 91),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u94 Z1643 94),Z5762,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u78 Z2383 78),Z6988,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z5206 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z6200,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2661,Z7261,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z274 78),Z4167,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1174,(R (R Z5429 u62 62) u91 91),Z1174,Z1174⟩,⟨Z2066,Z6514,Z2066,Z2066⟩,⟨(R u117 Z2846 117),Z7461,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z514,(R Z4512 u63 63),Z514,Z514⟩,⟨(R (R Z1443 u91 91) u124 124),(R (R Z5613 u32 32) u56 56),(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,⟨Z2225,Z6890,Z2225,Z2225⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7837,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z713,(R (R Z4981 u32 32) u79 79),Z713,Z713⟩,⟨Z1726,Z5823,Z1726,Z1726⟩,⟨Z2416,Z7037,Z2416,Z2416⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3758,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5301 u62 62),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z6278,Z1957,Z1957⟩,⟨(R Z2716 u124 124),Z7296,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4324 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1223,(R (R Z5486 u62 62) u91 91),Z1223,Z1223⟩,⟨(R u121 Z2117 121),Z6614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2916 57),Z7518,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4604,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R (R Z5645 u32 32) u62 62),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨(R Z2290 u112 112),Z6917,(R Z2290 u112 112),(R Z2290 u112 112)⟩,(R Z3261 u128 128)⟩,⟨⟨Z731,(R (R Z5035 u63 63) u79 79),Z731,Z731⟩,⟨Z1763,Z5962,Z1763,Z1763⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7114,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3809,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1098 u30 30),(R Z5338 u62 62),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1995,Z6354,Z1995,Z1995⟩,⟨(R u117 Z2743 117),Z7367,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4370 u32 32),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),(R (R Z5520 u32 32) u63 63),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2166,Z6694,Z2166,Z2166⟩,⟨(R u121 Z2941 121),Z7700,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4706 u63 63),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1565,(R Z5696 u62 62),Z1565,Z1565⟩,⟨Z2334,Z6938,Z2334,Z2334⟩,Z3375⟩,⟨⟨(R u65 Z854 65),(R (R Z5100 u62 62) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,Z6034,Z1813,Z1813⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7180,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z5163 u62 62),Z941,Z941⟩,⟨(R u68 Z1857 68),Z6134,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2611,Z7223,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z218 65),(R Z4066 u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,Z5403,Z1156,Z1156⟩,⟨Z2027,Z6462,Z2027,Z2027⟩,⟨(R u117 Z2788 117),Z7438,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z440,(R (R Z4464 u32 32) u62 62),Z440,Z440⟩,⟨Z1352,(R Z5590 u32 32),Z1352,Z1352⟩,⟨Z2210,Z6788,Z2210,Z2210⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7789,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z4937 u79 79) u91 91),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z1657 u128 128),(R Z5778 u63 63),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u78 Z2393 78),Z7004,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3718,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z5233 u62 62),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z6213,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u60 Z2668 60),Z7267,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z301,(R Z4202 u32 32),Z301,Z301⟩,⟨Z1178,(R (R Z5433 u32 32) u91 91),Z1178,Z1178⟩,⟨(R Z2078 u112 112),Z6526,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2892,Z7468,Z2892,Z2892⟩⟩,⟨⟨(R Z543 u91 91),Z4556,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1447,(R Z5619 u32 32),Z1447,Z1447⟩,⟨Z2238,Z6901,Z2238,Z2238⟩,(R u60 Z3076 60)⟩,⟨⟨Z717,(R (R (R Z4987 u32 32) u56 56) u79 79),Z717,Z717⟩,⟨Z1736,(R (R Z5837 u62 62) u63 63),Z1736,Z1736⟩,⟨Z2441,Z7047,Z2441,Z2441⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R (R Z5312 u62 62) u63 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,Z6302,Z1965,Z1965⟩,⟨(R u53 Z2725 53),Z7302,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4334 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1229,(R (R Z5501 u62 62) u91 91),Z1229,Z1229⟩,⟨(R u121 Z2126 121),Z6634,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z7584,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4632,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R Z5661 u62 62),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6923,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3321⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5049 u62 62) u79 79),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1771,Z5978,Z1771,Z1771⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7137,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3835,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1108,(R Z5342 u32 32),Z1108,Z1108⟩,⟨Z2003,Z6378,Z2003,Z2003⟩,⟨(R u117 Z2748 117),Z7400,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z384,Z4390,Z384,Z384⟩,⟨Z1302,Z5542,Z1302,Z1302⟩,⟨Z2175,Z6726,Z2175,Z2175⟩,⟨(R u121 Z2945 121),Z7707,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4715 u56 56) u62 62),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1588,(R Z5715 u62 62),Z1588,Z1588⟩,⟨Z2345,Z6943,Z2345,Z2345⟩,Z3382⟩,⟨⟨Z885,(R Z5113 u62 62),Z885,Z885⟩,⟨Z1817,Z6050,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7184,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R Z5179 u56 56),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z6150,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2635,Z7242,Z2635,Z2635⟩⟩,⟨⟨(R Z249 u14 14),(R Z4084 u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,(R (R Z5413 u56 56) u62 62),Z1161,Z1161⟩,⟨Z2031,Z6478,Z2031,Z2031⟩,⟨(R u53 Z2822 53),Z7442,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4480,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1364,(R Z5598 u32 32),Z1364,Z1364⟩,⟨Z2216,Z6853,Z2216,Z2216⟩,⟨(R u57 Z3015 57),Z7805,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4953 u32 32) u79 79) u91 91),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1689 65),(R (R Z5788 u62 62) u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2402 48),Z7010,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3464⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3724,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z5248,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,Z6234,Z1935,Z1935⟩,⟨Z2693,Z7279,Z2693,Z2693⟩⟩,⟨⟨Z307,(R Z4252 u63 63),Z307,Z307⟩,⟨Z1182,(R (R (R Z5441 u32 32) u62 62) u91 91),Z1182,Z1182⟩,⟨(R Z2082 u112 112),Z6580,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2901,Z7475,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z548 4),Z4570,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1472 u30 30),(R (R Z5628 u32 32) u56 56),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2243 48),Z6906,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z721,(R Z5007 u79 79),Z721,Z721⟩,⟨Z1744,(R (R Z5862 u62 62) u63 63),Z1744,Z1744⟩,⟨(R (R Z2451 u79 79) u112 112),Z7071,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z5319 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1973,Z6318,Z1973,Z1973⟩,⟨(R u53 Z2735 53),Z7338,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4350 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1233,(R Z5510 u32 32),Z1233,Z1233⟩,⟨Z2147,Z6654,Z2147,Z2147⟩,⟨(R u121 Z2932 121),Z7613,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4676,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R Z5668 u56 56),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩,⟨Z2318,Z6927,Z2318,Z2318⟩,Z3351⟩,⟨⟨Z811,Z5062,Z811,Z811⟩,⟨Z1788,Z5998,Z1788,Z1788⟩,⟨(R u64 (R u48 Z2470 48) 64),Z7159,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3854,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u94 Z1116 94),(R Z5347 u32 32),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2008,Z6394,Z2008,Z2008⟩,⟨Z2753,Z7407,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z395 1),(R Z4418 u63 63),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u94 Z1315 94),(R Z5557 u62 62),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2179,Z6749,Z2179,Z2179⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7718,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4730 u62 62) u63 63),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1603 u79 79),(R Z5741 u62 62),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u48 Z2349 48),Z6965,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3388⟩,⟨⟨Z897,(R Z5119 u32 32),Z897,Z897⟩,⟨(R u4 Z1827 4),Z6070,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2581,Z7190,Z2581,Z2581⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27330 ok27330)
