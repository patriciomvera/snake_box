import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s39428 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8121131109) (lf 8191210134026410508308) (lf 286725)) (node (lf 52228882915351) (lf 3424627) (lf 52228882915351) (lf 52228882915351)) (node (lf 855785096216887446) (lf 9371783753541599313964) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061571222) (lf 1022413882503069718) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1646725) (lf 8389369917) (lf 8191102050933888303130) (lf 1646725)) (node (lf 125905692565667) (lf 981880385204600878) (lf 125905692565667) (lf 125905692565667)) (node (lf 1432179320012783646) (lf 8043744285419708792884) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 8523604055) (lf 1130525563401519142) (lf 8523604055) (lf 8523604055))) (node (node (lf 10805715085) (lf 3293463) (lf 8117414159328276348964) (lf 10805715085)) (node (lf 33538393350157) (lf 17046741118) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286981) (lf 138553095848026) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 1130525567025397852) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12416393365) (lf 3178821) (lf 8117540277710028996676) (lf 12416393365)) (node (lf 97318524526737) (lf 1144039658604183652) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893165199) (lf 9150621013826612281444) (lf 13893165199) (lf 13893165199)) (node (lf 8389500973) (lf 6493974567954688507918) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 1204359) (lf 2023543) (lf 8191048005539336503318) (lf 1204359)) (node (lf 88521357582479) (lf 3473791) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622809) (lf 1135001672419541036) (lf 16711622809) (lf 16711622809)) (node (lf 1117012018962432152) (lf 846761398985261082) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 11476770955) (lf 140203773386943) (lf 6493992592248802672672) (lf 11476770955)) (node (lf 10847144907794660253702) (lf 1135006071204577332) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13624713411) (lf 136351925076026) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 1022421581366280248) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403111059) (lf 3195173) (lf 8191210143922015158310) (lf 10403111059)) (node (lf 130304007577741) (lf 981897977524863054) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167996995) (lf 1026932871938080844) (lf 5167996995) (lf 5167996995)) (node (lf 66527500755045) (lf 6493974566855176880140) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12550627475) (lf 3440975) (lf 12550627475) (lf 12550627475)) (node (lf 1532083) (lf 9371756724247253647390) (lf 1532083) (lf 1532083)) (node (lf 113263389507728) (lf 1022421578413490188) (lf 113263389507728) (lf 113263389507728)) (node (lf 8523735119) (lf 8117396132835138928654) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1351813) (lf 2023639) (lf 8191147084731138834454) (lf 1351813)) (node (lf 7010483411371519295630) (lf 981871589245796382) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399583387) (lf 136351119769646) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 1022424878290599968) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 13758734477) (lf 3326211) (lf 8117396142730743578656) (lf 13758734477)) (node (lf 7046766629) (lf 13691297868) (lf 7046766629) (lf 7046766629)) (node (lf 125907840311491) (lf 113263388508236) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376103969) (lf 1022438074309378108) (lf 6376103969) (lf 6376103969))) (node (node (lf 1237015) (lf 3440943) (lf 7969840217733447778360) (lf 1237015)) (node (lf 34637770711055) (lf 136348368306260) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 9150566958536455831630) (lf 1679437) (lf 1679437)) (node (lf 16712016073) (lf 8191237151226128269324) (lf 16712016073) (lf 16712016073))) (node (node (lf 12684845197) (lf 3391835) (lf 12684845197) (lf 12684845197)) (node (lf 93091568025196665124454420) (lf 8412634118803669221406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632900) (lf 846754801915494414) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941681) (lf 8191327224318187470862) (lf 1941681) (lf 1941681)))) (node (node (node (lf 204805) (lf 1121531563521933496) (lf 8191327228716233981974) (lf 204805)) (node (lf 11208532131) (lf 927836090164428844) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 117659824472116) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605901) (lf 1022435873675477028) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 6420178585566483398790) (lf 3293453) (lf 8191327234213792120864) (lf 6420178585566483398790)) (node (lf 3154485291) (lf 14630469639) (lf 3154485291) (lf 3154485291)) (node (lf 118211393167559) (lf 139651802185806) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859747) (lf 1022439174357893188) (lf 1859747) (lf 1859747))) (node (node (lf 1253401) (lf 3227961) (lf 7969885255928744820796) (lf 1253401)) (node (lf 105015105872015) (lf 1144031961552699399) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758931085) (lf 1117018059967332436) (lf 13758931085) (lf 13758931085)) (node (lf 1941675) (lf 7231799294908138962958) (lf 1941675) (lf 1941675))) (node (node (lf 990895282853200012) (lf 3457383) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9002857884217955877012) (lf 9298140884738121613342) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 1022413882368851988) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007267) (lf 8117288049742616723476) (lf 2007267) (lf 2007267))))) (node (node (node (node (lf 548871) (lf 8389566549) (lf 8191327227616722354196) (lf 548871)) (node (lf 34636696838159) (lf 3449251) (lf 34636696838159) (lf 34636696838159)) (node (lf 1107989974287171734) (lf 117659287601196) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777753) (lf 1022425977131155478) (lf 1777753) (lf 1777753))) (node (node (lf 1384601) (lf 1139548161054703836) (lf 8117414153830718210074) (lf 1384601)) (node (lf 125906229469349) (lf 1144009971790233646) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015911243935) (lf 9371927873127721943092) (lf 105015911243935) (lf 105015911243935)) (node (lf 8523603999) (lf 1022420481317765168) (lf 8523603999) (lf 8523603999))) (node (node (lf 1319057) (lf 3277083) (lf 8117450188125295378468) (lf 1319057)) (node (lf 90673421238057828838834188) (lf 963882479369502796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512069) (lf 138553766936676) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 5903597691702104670220) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14564139161) (lf 3293509) (lf 8117540278809540624454) (lf 14564139161)) (node (lf 11879686313) (lf 1144040757645852679) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 138001326563388) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941709) (lf 7231844330904412749838) (lf 1941709) (lf 1941709)))) (node (node (node (lf 1335435) (lf 8523800679) (lf 6936696430122569564182) (lf 1335435)) (node (lf 122606352326799) (lf 1105925) (lf 122606352326799) (lf 122606352326799)) (node (lf 1531963) (lf 98967723868206) (lf 1531963) (lf 1531963)) (node (lf 52233044189211) (lf 1022425977399590938) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 13624270987) (lf 1148555359906676926) (lf 8117306070738196004896) (lf 13624270987)) (node (lf 11745419427) (lf 12482723847) (lf 11745419427) (lf 11745419427)) (node (lf 14161633475) (lf 9371864826031473524794) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612319) (lf 1130524465097834552) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14161240211) (lf 3326245) (lf 8191246172719034187814) (lf 14161240211)) (node (lf 130304812884109) (lf 1135020364721520718) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214667) (lf 1144026463994544204) (lf 5302214667) (lf 5302214667)) (node (lf 108807751456828358694338600) (lf 8191075021639542636556) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14698373275) (lf 3375445) (lf 14698373275) (lf 14698373275)) (node (lf 12550824083) (lf 112160789856286) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1022438071088152588) (lf 6107619411) (lf 6107619411)) (node (lf 2089199) (lf 7969840194643703595022) (lf 2089199) (lf 2089199)))) (node (node (node (lf 188423) (lf 8121032793) (lf 7305757412386998288406) (lf 188423)) (node (lf 8191210140627843072142) (lf 1134993976442454046) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227824150620029098) (lf 9298086850338686091310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 1130524463487221792) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 43433863553039) (lf 3383707) (lf 8117414157129253093408) (lf 43433863553039)) (node (lf 11342766245) (lf 13825064967) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878448541828) (lf 125358016593996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 761945) (lf 1044959920737026108) (lf 761945) (lf 761945))) (node (node (lf 10256777027746147745798) (lf 3178801) (lf 8191210153817619808312) (lf 10256777027746147745798)) (node (lf 97318524510375) (lf 139647037456468) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458639373) (lf 9298185947122674466894) (lf 51132458639373) (lf 51132458639373)) (node (lf 893003) (lf 5682263785514463297550) (lf 893003) (lf 893003))) (node (node (lf 12684894357) (lf 3539291) (lf 12684894357) (lf 12684894357)) (node (lf 103915996995749) (lf 8412643126002923978782) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726246480931749908) (lf 1022425976594284558) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958547) (lf 5903633724897170210836) (lf 958547) (lf 958547)))) (node (node (node (lf 335897) (lf 1121530463204868280) (lf 8560289131788860375062) (lf 335897)) (node (lf 12013854883) (lf 1116987274514333740) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021037) (lf 136351522422836) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718556749) (lf 1044959919126413348) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 7600842271574514024582) (lf 3260687) (lf 6936723459416915230756) (lf 7600842271574514024582)) (node (lf 11611234467) (lf 15301927012) (lf 11611234467) (lf 11611234467)) (node (lf 127007486173379) (lf 15435874388) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 1022438074980466758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5972893719) (lf 3359035) (lf 8560262131081817030716) (lf 5972893719)) (node (lf 8781505959783715651750) (lf 1035947770123173978) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 9150566962934502342742) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 8559964868217642598414) (lf 1958059) (lf 1958059))) (node (node (lf 18144022454295) (lf 3260777) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819308711) (lf 9298185920734395400222) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748119) (lf 1022421578950361108) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023651) (lf 7969732111551181389844) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 286739) (lf 7852433461) (lf 6125012669280108625942) (lf 286739)) (node (lf 86441664369572614550798358) (lf 3416479) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1405189058262892584) (lf 136350985551916) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8120901719) (lf 1022439171270885398) (lf 8120901719) (lf 8120901719))) (node (node (lf 1138699) (lf 9335178535360133824700) (lf 8191210137324945391642) (lf 1138699)) (node (lf 8412526037914533249156) (lf 12080021511) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 9372080995515052818484) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 1022435874480783408) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1812111379) (lf 3490079) (lf 8191345250811324891172) (lf 1812111379)) (node (lf 103915460059301) (lf 1117004866700378188) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646789) (lf 139653412798566) (lf 1646789) (lf 1646789)) (node (lf 128108608413863) (lf 8190993956846249820172) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 50031738740763) (lf 3260743) (lf 8560289168072744091736) (lf 50031738740763)) (node (lf 3959857203) (lf 1144050653854679160) (lf 3959857203) (lf 3959857203)) (node (lf 131405532684431) (lf 1022401787203895308) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676909) (lf 8560009904213916385294) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597603) (lf 16712130791) (lf 8117288050842128351254) (lf 1597603)) (node (lf 122606218076311) (lf 10604306462) (lf 122606218076311) (lf 122606218076311)) (node (lf 94905178124558541550665770) (lf 9371783754641110941742) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 1044959918455324698) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1155085) (lf 1040505) (lf 8191102054232423186464) (lf 1155085)) (node (lf 8486285992611741450374) (lf 963872583764852794) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 1144016568389894202) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699514015) (lf 882808887701962812) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10182836929063844724740) (lf 3260711) (lf 8560289140584953397286) (lf 10182836929063844724740)) (node (lf 8707709976289488486540) (lf 1144027563506122759) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698520779) (lf 9371981929517390020684) (lf 14698520779) (lf 14698520779)) (node (lf 136904835916005) (lf 8191093036038052151308) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 8043618172539877081226) (lf 3359063) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 31339638579221) (lf 119857371365406) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 1022398488803180558) (lf 14430134419) (lf 14430134419)) (node (lf 16040911055) (lf 8117423154432903200782) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1237127) (lf 136905775456473) (lf 7969849206241004863510) (lf 1237127)) (node (lf 2214846481) (lf 1144001175831429150) (lf 2214846481) (lf 2214846481)) (node (lf 9224227823600260169882) (lf 7527109350565335220276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 1022408385884373028) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 81605370723245044522893318) (lf 3260681) (lf 8191210140623480274976) (lf 81605370723245044522893318)) (node (lf 11879653541) (lf 688135) (lf 11879653541) (lf 11879653541)) (node (lf 56630687899719) (lf 139651667968076) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585318752055656480) (lf 1022438074443595838) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 10671562903) (lf 3309873) (lf 8191327247407931654200) (lf 10671562903)) (node (lf 97318524477583) (lf 1035945570965700694) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939107644646129676) (lf 1026938369496236116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811083) (lf 8191020979543525720078) (lf 811083) (lf 811083))) (node (node (lf 14832607393) (lf 3375461) (lf 14832607393) (lf 14832607393)) (node (lf 103916265447573) (lf 1026907583170641950) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721031) (lf 1022439170734014478) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 5903651739295679725588) (lf 974931) (lf 974931)))) (node (node (node (lf 1106053) (lf 1007707) (lf 6936696432321592819738) (lf 1106053)) (node (lf 29140078370853) (lf 810743599364210734) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 9371864822732938641460) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1130506871703568422) (lf 16980353229) (lf 16980353229))) (node (node (lf 3288473615) (lf 3227925) (lf 8191147092427720228900) (lf 3288473615)) (node (lf 12550791339) (lf 16643981317) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 119861129461846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 1044959921408114758) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3825475609) (lf 3506491) (lf 8191237178713918963774) (lf 3825475609)) (node (lf 8781505959233624260750) (lf 1144034161046044762) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339946054) (lf 9150611998930776129622) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056363) (lf 6789095451536813932558) (lf 2056363) (lf 2056363))) (node (node (lf 18144022421519) (lf 3391851) (lf 18144022421519) (lf 18144022421519)) (node (lf 16577405095) (lf 95669054717996) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415303) (lf 1022438071625023508) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 7969822183543728963604) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 1204357) (lf 16980549861) (lf 7010456384819777716246) (lf 1204357)) (node (lf 88521357615255) (lf 3539325) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622761) (lf 9298077842039919706156) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043033) (lf 1022407285701640218) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 5033385995) (lf 69826975227999) (lf 8191327230915257237530) (lf 5033385995)) (node (lf 56627600613411) (lf 98965106884660) (lf 56627600613411) (lf 56627600613411)) (node (lf 1597507) (lf 117660227125306) (lf 1597507) (lf 1597507)) (node (lf 52232641437727) (lf 1130525564072607792) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 10134659219) (lf 3277089) (lf 8560081975002093977638) (lf 10134659219)) (node (lf 97318390243469) (lf 1144026464598868044) (lf 97318390243469) (lf 97318390243469)) (node (lf 1908937) (lf 9298086866831360507980) (lf 1908937) (lf 1908937)) (node (lf 8781695141208057757862) (lf 8191020978444014092300) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10671579283) (lf 3375437) (lf 10671579283) (lf 10671579283)) (node (lf 1482931) (lf 9371720695450234617886) (lf 1482931) (lf 1482931)) (node (lf 1695945) (lf 1022413881831981068) (lf 1695945) (lf 1695945)) (node (lf 1957999) (lf 7969741115451901263886) (lf 1957999) (lf 1957999)))) (node (node (node (lf 303109) (lf 17114783959) (lf 8117306065240637866006) (lf 303109)) (node (lf 105014031999119) (lf 86870478979102) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124557991190806554) (lf 117659421818926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 1022418281220735008) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 9887797121270329483268) (lf 3195139) (lf 8117360113933724549152) (lf 9887797121270329483268)) (node (lf 3825541159) (lf 1135009369605242938) (lf 3825541159) (lf 3825541159)) (node (lf 97926090784102505085681668) (lf 9298185936127558189114) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144036915530023070) (lf 1130512370738184252) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 10268876947) (lf 3440941) (lf 8117450194722365145136) (lf 10268876947)) (node (lf 34637904994343) (lf 119855693643860) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 8043744299713359953998) (lf 13893197963) (lf 13893197963)) (node (lf 16712016101) (lf 8117396131735627300876) (lf 16712016101) (lf 16712016101))) (node (node (lf 14832378011) (lf 3490135) (lf 14832378011) (lf 14832378011)) (node (lf 33538930286613) (lf 138549069316126) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076869) (lf 1022407284896333838) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040714415) (lf 7969885230639977381902) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 139271) (lf 136905641238713) (lf 8191237156723686408214) (lf 139271)) (node (lf 88521290481808) (lf 810742499986800684) (lf 88521290481808) (lf 88521290481808)) (node (lf 68723570860077) (lf 9371783757939645825076) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869901) (lf 1022420480512458788) (lf 6241869901) (lf 6241869901))) (node (node (lf 96217938911371) (lf 3178765) (lf 7969885240535582031904) (lf 96217938911371)) (node (lf 15637815465) (lf 14362001415) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 125358150811726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811043) (lf 1022425980218163268) (lf 811043) (lf 811043))) (node (node (lf 118208171532435) (lf 3424565) (lf 8191210156016643063868) (lf 118208171532435)) (node (lf 131403519221903) (lf 1117010364392734806) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980237) (lf 1026940568519524436) (lf 13758980237) (lf 13758980237)) (node (lf 1958125) (lf 6493929531958414721038) (lf 1958125) (lf 1958125))) (node (node (lf 14832607373) (lf 3539301) (lf 14832607373) (lf 14832607373)) (node (lf 103915996881045) (lf 8412679154799943008286) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 1022401787740766228) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 6789122476433113088020) (lf 679987) (lf 679987)))) (node (node (node (lf 1646727) (lf 2056411) (lf 8117288053041151606810) (lf 1646727)) (node (lf 88255274414891845003001860) (lf 11678048302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576082975) (lf 1026919677798547508) (lf 34638576082975) (lf 34638576082975)) (node (lf 6376087631) (lf 1022435873809694758) (lf 6376087631) (lf 6376087631))) (node (node (lf 9731956877) (lf 3162391) (lf 8117396144929766834212) (lf 9731956877)) (node (lf 6862972516324592599178) (lf 16912523388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 139652339056726) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 1022439175700070488) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10805780631) (lf 3309885) (lf 8191345265104976052286) (lf 10805780631)) (node (lf 1369121227842879528) (lf 1117018060839911524) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 13893198023) (lf 9298185953719744233562) (lf 13893198023) (lf 13893198023)) (node (lf 8389501029) (lf 7969687072256372719630) (lf 8389501029) (lf 8389501029))) (node (node (lf 52229017165839) (lf 3285391) (lf 52229017165839) (lf 52229017165839)) (node (lf 12013854871) (lf 8043591158634331406380) (lf 12013854871) (lf 12013854871)) (node (lf 118211661586583) (lf 1022401787874983958) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 7969840197942238478356) (lf 1728691) (lf 1728691)))))) (node (node (node (node (node (lf 90119) (lf 8121131093) (lf 8117450179329202356244) (lf 90119)) (node (lf 34636696870927) (lf 3473779) (lf 34636696870927) (lf 34636696870927)) (node (lf 1107989974287270054) (lf 112161729380396) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076770979996205891734) (lf 846759199962005526) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1253521) (lf 114852565098911132447113276) (lf 7969822186842263846938) (lf 1253521)) (node (lf 125906229436579) (lf 1026916381478387758) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 9150548929844295155764) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 1044959919260631078) (lf 6376054815) (lf 6376054815))) (node (node (lf 11879456909) (lf 3326231) (lf 8191201135623248773156) (lf 11879456909)) (node (lf 59927477755949) (lf 17046683655) (lf 59927477755949) (lf 59927477755949)) (node (lf 7047028805) (lf 139652607492186) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 1044959922884509788) (lf 1892455) (lf 1892455))) (node (node (lf 14563877013) (lf 3195205) (lf 8560262135479863541828) (lf 14563877013)) (node (lf 11879702701) (lf 1144039658738401380) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 9298194966416557129828) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 6789122473134578204686) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1335431) (lf 8523817079) (lf 6125039690877872898070) (lf 1335431)) (node (lf 105014166282391) (lf 3506559) (lf 105014166282391) (lf 105014166282391)) (node (lf 136901614280873) (lf 9298140892434703007788) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117012018962432152) (lf 1022420479841370138) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 13624254603) (lf 1148555360443678942) (lf 6789140497428692369440) (lf 13624254603)) (node (lf 10847144907794593103878) (lf 1144013270325116980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584323) (lf 138550948364346) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 1022424879901212728) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 12013723795) (lf 3227941) (lf 7969876236634862157862) (lf 12013723795)) (node (lf 103915460010125) (lf 1026933973664432206) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107537483) (lf 1035940071327039564) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 6789122472035066576908) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14698111123) (lf 3457359) (lf 14698111123) (lf 14698111123)) (node (lf 1466531) (lf 102265185058846) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 1022424876948422668) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 8191183109130111352846) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1613957) (lf 2039929) (lf 8117396137233185439766) (lf 1613957)) (node (lf 8191075032088930599054) (lf 1026907585519583262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911276715) (lf 138550143057966) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 1022425977802244128) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 8191183119025716002848) (lf 7527046280383705464964)) (node (lf 3825606697) (lf 13691314252) (lf 3825606697) (lf 3825606697)) (node (lf 918844288368394372) (lf 13690896460) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 778329) (lf 999902478013808700) (lf 778329) (lf 778329))) (node (node (lf 47830836371475) (lf 3457327) (lf 8117414170323392626744) (lf 47830836371475)) (node (lf 91277957943850287122169894) (lf 136348502523988) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458688581) (lf 9371927887421373104206) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016041) (lf 8191246158425383026700) (lf 16712016041) (lf 16712016041))) (node (node (lf 14832328845) (lf 3440987) (lf 14832328845) (lf 14832328845)) (node (lf 93091568025198314593222676) (lf 9371864810638310735902) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 1022420479036063758) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1908913) (lf 8191345238716696985614) (lf 1908913) (lf 1908913)))) (node (node (node (lf 204817) (lf 1121531563521802424) (lf 8560262110191096102934) (lf 204817)) (node (lf 11476967587) (lf 94563637493767) (lf 11476967587) (lf 11476967587)) (node (lf 12685107381) (lf 119858847760436) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 990882084619517988) (lf 6241820749) (lf 6241820749))) (node (node (lf 7600770206283894702214) (lf 3162383) (lf 8191345248612301635616) (lf 7600770206283894702214)) (node (lf 3959791659) (lf 14630838362) (lf 3959791659) (lf 3959791659)) (node (lf 127007486189767) (lf 14362001492) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 1130525565414785092) (lf 1876069) (lf 1876069))) (node (node (lf 1677910037) (lf 3277113) (lf 8191246184813662093372) (lf 1677910037)) (node (lf 131403384938639) (lf 1144031962157006934) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611405) (lf 1135032458745249876) (lf 15906611405) (lf 15906611405)) (node (lf 1958115) (lf 7969669057857863204878) (lf 1958115) (lf 1958115))) (node (node (lf 990895282450497676) (lf 3506535) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12819308723) (lf 9371927861033094037534) (lf 12819308723) (lf 12819308723)) (node (lf 103367511432038389123694614) (lf 1022418280415428628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007251) (lf 8191075026037589147668) (lf 2007251) (lf 2007251))))) (node (node (node (node (lf 155659) (lf 8389566517) (lf 8560262109091584475156) (lf 155659)) (node (lf 52228882882575) (lf 3187075) (lf 52228882882575) (lf 52228882882575)) (node (lf 1107989973884518550) (lf 119858310889516) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5973401685) (lf 1022435872735952918) (lf 5973401685) (lf 5973401685))) (node (node (lf 1646745) (lf 1139548161054703804) (lf 8191201130125690634266) (lf 1646745)) (node (lf 125906229502117) (lf 1144009971319816199) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866543) (lf 8486529193584326639668) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909938767) (lf 1022421580829409328) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1450129) (lf 3293467) (lf 8191246171619522560036) (lf 1450129)) (node (lf 97318390292645) (lf 963882479503720524) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646791) (lf 139653278580836) (lf 1646791) (lf 1646791)) (node (lf 108203214782563297027211302) (lf 6493893502061884063756) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1269787) (lf 3342661) (lf 8191345269503022563398) (lf 1269787)) (node (lf 11879686289) (lf 1144040758250029158) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 1022395190134030348) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941677) (lf 7969714093854136991758) (lf 1941677) (lf 1941677)))) (node (node (node (lf 1597579) (lf 8523800663) (lf 7010483406417541988374) (lf 1597579)) (node (lf 122608365609119) (lf 810734803271188510) (lf 122608365609119) (lf 122608365609119)) (node (lf 34638710399003) (lf 9297969756748374245422) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909905995) (lf 1022438072027676698) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 11476885643) (lf 9408965512754617893054) (lf 8191093047033168429088) (lf 11476885643)) (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 9371873833230728282170) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699579599) (lf 1130525564609478712) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 7748434236364146507923) (lf 3162407) (lf 8117540261217354580006) (lf 7748434236364146507923)) (node (lf 6936768500368374268044) (lf 1135020364855738446) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107521035) (lf 9371909871923351961676) (lf 6107521035) (lf 6107521035)) (node (lf 13282196222757367775272) (lf 7231862344203410636812) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 102815008776339) (lf 3424597) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 113260301500446) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 1022439170599796748) (lf 6107586579) (lf 6107586579)) (node (lf 1958095) (lf 8117414147233648443406) (lf 1958095) (lf 1958095)))) (node (node (node (lf 319495) (lf 8121032761) (lf 7969840199041750106134) (lf 319495)) (node (lf 8191210140077751713934) (lf 1134993975837704199) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150620029082) (lf 9298122879135705120814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1022439171941974048) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 43433863667727) (lf 3178761) (lf 8191201133424225517600) (lf 43433863667727)) (node (lf 11879653543) (lf 13825531982) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878649892996) (lf 126457528238156) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6241853473) (lf 1130531062436134972) (lf 6241853473) (lf 6241853473))) (node (node (lf 10256777031044749778950) (lf 3211569) (lf 8117450199120411656248) (lf 10256777031044749778950)) (node (lf 105015240155307) (lf 981902375437156438) (lf 105015240155307) (lf 105015240155307)) (node (lf 12249124504285601153092) (lf 9298194954321929224270) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 892971) (lf 5903624714399380570126) (lf 892971) (lf 892971))) (node (node (lf 14832378005) (lf 3318163) (lf 14832378005) (lf 14832378005)) (node (lf 103915996995733) (lf 8486430102297896402974) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400518164) (lf 972855591482097678) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958515) (lf 7969669061156398088212) (lf 958515) (lf 958515)))) (node (node (node (lf 598041) (lf 2056315) (lf 6125039693076896153626) (lf 598041)) (node (lf 8338730055520019054755) (lf 1135001673158066220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091067) (lf 138550545711156) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766861) (lf 1022418281623388198) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1187857) (lf 3293455) (lf 7969741127546529169444) (lf 1187857)) (node (lf 12550774955) (lf 15435874309) (lf 12550774955) (lf 12550774955)) (node (lf 127008023044291) (lf 16643981396) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 1130524466037358662) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214797333) (lf 3391803) (lf 8191345264005464424508) (lf 2214797333)) (node (lf 8781442908838841073806) (lf 1117012563281772634) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 9298140915524447191126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 5903651735997144842254) (lf 1859787) (lf 1859787))) (node (node (lf 18144022454287) (lf 3309929) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819308695) (lf 9371972897029367824414) (lf 12819308695) (lf 12819308695)) (node (lf 122610110881991) (lf 1022424877485293588) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 8117306064141126238228) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 548899) (lf 16980582645) (lf 6493947550754970746902) (lf 548899)) (node (lf 86441664369572614550798350) (lf 3441021) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11511308765289616048152) (lf 138550008840236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8120901717) (lf 1130525562327777302) (lf 8120901717) (lf 8120901717))) (node (node (lf 1006739467) (lf 2089087) (lf 8117450182627737239578) (lf 1006739467)) (node (lf 8412526040113556504708) (lf 12080701492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 112162668904506) (lf 17114325151) (lf 17114325151)) (node (lf 52232909873183) (lf 1022438073504071728) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 5570207763) (lf 3178785) (lf 8560280132286187012132) (lf 5570207763)) (node (lf 95119232770189) (lf 1117004866834595916) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 138555109113976) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 5903624713299868942348) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 50031738707979) (lf 3293511) (lf 8560289170271767347292) (lf 50031738707979)) (node (lf 3557187619) (lf 1144052852743716988) (lf 3557187619) (lf 3557187619)) (node (lf 131406606491791) (lf 1022405085738827788) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484301) (lf 6936714440123032567822) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 7158066364012550996100) (lf 16712130775) (lf 8191075027137100775446) (lf 7158066364012550996100)) (node (lf 105014032031887) (lf 918821194462494750) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665754) (lf 112161863598126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 1022407286104293408) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 42334217707533) (lf 1024121) (lf 6789194540624220913696) (lf 42334217707533)) (node (lf 1384489) (lf 963872580610506759) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 8412697184591615311930) (lf 55530505183301) (lf 55530505183301)) (node (lf 1144036915530088654) (lf 1022424880169648188) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 10182981044251920580612) (lf 3309863) (lf 8560118009296671146032) (lf 10182981044251920580612)) (node (lf 8707709974640019669132) (lf 1144027564110495822) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 9372081008709192351820) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 8191102043237306908684) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805797013) (lf 3408215) (lf 10805797013) (lf 10805797013)) (node (lf 33538661834773) (lf 125354929586206) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698569923) (lf 1022399588314824718) (lf 14698569923) (lf 14698569923)) (node (lf 16040911023) (lf 8191210130727875624974) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1368199) (lf 136905775456441) (lf 8117423158830949711894) (lf 1368199)) (node (lf 1297054836638023696) (lf 783720902088310828) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1548349) (lf 837768492375031860) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 1022413883442593828) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 96217938927759) (lf 3293449) (lf 7969876233336327274528) (lf 96217938927759)) (node (lf 12416524453) (lf 1106004) (lf 12416524453) (lf 12416524453)) (node (lf 47834057990211) (lf 13825114190) (lf 47834057990211) (lf 47834057990211)) (node (lf 827491) (lf 1022439173955239998) (lf 827491) (lf 827491))) (node (node (lf 118208171548823) (lf 3326257) (lf 8191345261806441168952) (lf 118208171548823)) (node (lf 131403519221927) (lf 1035945571099918422) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285601103884) (lf 1035945568885194836) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 811051) (lf 5682272792713718054926) (lf 811051) (lf 811051))) (node (node (lf 12684796045) (lf 3424613) (lf 12684796045) (lf 12684796045)) (node (lf 101716973625493) (lf 1116979577060229150) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317923927) (lf 1130525561790906382) (lf 65427317923927) (lf 65427317923927)) (node (lf 974899) (lf 7969687075554907602964) (lf 974899) (lf 974899)))) (node (node (node (lf 1187975) (lf 1007675) (lf 7010483408616565243930) (lf 1187975)) (node (lf 55528894341157) (lf 837765197128482862) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 9371873829932193398836) (lf 16980091053) (lf 16980091053)) (node (lf 138553297944780) (lf 1022421580158320678) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 2214731789) (lf 3277077) (lf 6936804524210208047140) (lf 2214731789)) (node (lf 11745452171) (lf 16644087928) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 125358687682646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 990910671921840216) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5972959257) (lf 3522875) (lf 8191246185913173721150) (lf 5972959257)) (node (lf 1450033) (lf 1144034161180262490) (lf 1450033) (lf 1450033)) (node (lf 12322920488879339945998) (lf 9298185951520720978006) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1663147) (lf 6936669404126758780942) (lf 1663147) (lf 1663147))) (node (node (lf 34636831121431) (lf 3457387) (lf 34636831121431) (lf 34636831121431)) (node (lf 16577405079) (lf 98967589650476) (lf 16577405079) (lf 16577405079)) (node (lf 119311441649815) (lf 1022439171136667668) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 8117396136133673811988) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 1335429) (lf 16980549813) (lf 7231817313704694988822) (lf 1335429)) (node (lf 88521357615247) (lf 3383707) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622745) (lf 9371873825534146887724) (lf 12416622745) (lf 12416622745)) (node (lf 136354006221000) (lf 1022408385213284378) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 80396297311661228071944203) (lf 69826975227967) (lf 8560262112390119358490) (lf 80396297311661228071944203)) (node (lf 10846892702916925472774) (lf 963869285229969460) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4765294659) (lf 119859250413626) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418591) (lf 1044959919931719728) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 10403094675) (lf 3293473) (lf 8191183122324250886182) (lf 10403094675)) (node (lf 130304007577765) (lf 963883578881130574) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143177) (lf 9371873843126332932172) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 5903633720499123699724) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10671579275) (lf 3457357) (lf 10671579275) (lf 10671579275)) (node (lf 12550840499) (lf 95668115193886) (lf 12550840499) (lf 12550840499)) (node (lf 1695889) (lf 1022418279878557708) (lf 1695889) (lf 1695889)) (node (lf 8523735143) (lf 7969786151448175050766) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 565253) (lf 2089207) (lf 8191093041535610290198) (lf 565253)) (node (lf 122606218043535) (lf 963857190602063902) (lf 122606218043535) (lf 122606218043535)) (node (lf 105016045559987) (lf 119858445107246) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610379350227) (lf 846764697520144416) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 11610988683) (lf 3227907) (lf 8191147090228696973344) (lf 11610988683)) (node (lf 7046766631) (lf 1135009369739460666) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 9371972912422530613306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144036915261587614) (lf 972880880249536572) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 12147925139) (lf 3457325) (lf 8191246178216592326704) (lf 12147925139)) (node (lf 26941189316623) (lf 119855827861588) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504387) (lf 8412679181188222074958) (lf 14698504387) (lf 14698504387)) (node (lf 15638241481) (lf 7969840193544191967244) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403094669) (lf 3211609) (lf 10403094669) (lf 10403094669)) (node (lf 31339638464533) (lf 139648580960286) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076821) (lf 1022408384407977998) (lf 51133264076821) (lf 51133264076821)) (node (lf 1958121) (lf 8117459183229922230286) (lf 1958121) (lf 1958121)))) (node (node (node (lf 204807) (lf 136905641107641) (lf 7969885235038023893014) (lf 204807)) (node (lf 1335331) (lf 11543814188) (lf 1335331) (lf 1335331)) (node (lf 68723570810925) (lf 112162266251316) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369947) (lf 1022421580024102948) (lf 8389369947) (lf 8389369947))) (node (node (lf 113810124955787) (lf 3195149) (lf 8117459193125526880288) (lf 113810124955787)) (node (lf 15637881001) (lf 14362402902) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 126457662455886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 1022435875822960708) (lf 1876195) (lf 1876195))) (node (node (lf 14429642899) (lf 3473717) (lf 7969876248729490063420) (lf 14429642899)) (node (lf 105015105904807) (lf 1135024762768031830) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 1035947767908483156) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 6789077437138304417806) (lf 1941731) (lf 1941731))) (node (node (lf 846764701211852940) (lf 3359079) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9002857885867424759972) (lf 9150548917749667250206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 1022405086275698708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 6936696429023057936404) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1187973) (lf 2056379) (lf 8191075029336124031002) (lf 1187973)) (node (lf 88255274414894044227608580) (lf 918829990421299246) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 69823216705583) (lf 1116991671688134708) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604059) (lf 1022438072832983078) (lf 8523604059) (lf 8523604059))) (node (node (lf 10805715087) (lf 3211543) (lf 7010609514903689986084) (lf 10805715087)) (node (lf 1417261) (lf 16912449543) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 125358956118106) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 1044959922616074328) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12416393367) (lf 3309887) (lf 8560289153779092930622) (lf 12416393367)) (node (lf 1369121227842846736) (lf 1117018059967332359) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14966972619) (lf 9371972930014716657754) (lf 14966972619) (lf 14966972619)) (node (lf 7315693645) (lf 8117261024846317568014) (lf 7315693645) (lf 7315693645))) (node (node (lf 52231030448159) (lf 3482023) (lf 52231030448159) (lf 52231030448159)) (node (lf 12819161239) (lf 9371756731943835041836) (lf 12819161239) (lf 12819161239)) (node (lf 122609976533143) (lf 1022405086409916438) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 8117414150532183326740) (lf 9224480056518695862450) (lf 9224480056518695862450)))))) (node (node (node (node (node (lf 155655) (lf 8121131061) (lf 7969885233938512265236) (lf 155655)) (node (lf 52228882915343) (lf 3506547) (lf 52228882915343) (lf 52228882915343)) (node (lf 1107989974287270038) (lf 113261241024556) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061472918) (lf 1022420479572934678) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1384593) (lf 139104664395965) (lf 8191183115727181119514) (lf 1384593)) (node (lf 99517413531813) (lf 1035923578652311559) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 9371909858729212428340) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 1022418282294476848) (lf 8523604047) (lf 8523604047))) (node (node (lf 1187981) (lf 3162395) (lf 7231979450987862016036) (lf 1187981)) (node (lf 33538124849165) (lf 17046757502) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047159881) (lf 126459138850916) (lf 7047159881) (lf 7047159881)) (node (lf 65428391796839) (lf 1044959923018727518) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 12416458905) (lf 3227973) (lf 8191345268403510935620) (lf 12416458905)) (node (lf 11879702697) (lf 1135033558995271782) (lf 11879702697) (lf 11879702697)) (node (lf 14966972559) (lf 9371981942711529554020) (lf 14966972559) (lf 14966972559)) (node (lf 1941733) (lf 6936696425724523053070) (lf 1941733) (lf 1941733)))) (node (node (node (lf 1597575) (lf 8121147495) (lf 6493974572352735019030) (lf 1597575)) (node (lf 122606352326807) (lf 3539327) (lf 122606352326807) (lf 122606352326807)) (node (lf 136901614280857) (lf 9371927868729675431980) (lf 136901614280857) (lf 136901614280857)) (node (lf 136354006106264) (lf 1022421579353014298) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 10403045515) (lf 1148555360443678910) (lf 6936714450018637217824) (lf 10403045515)) (node (lf 11745435815) (lf 1144013270459334708) (lf 11745435815) (lf 11745435815)) (node (lf 13624729795) (lf 139650460008506) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 1022435875017654328) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 14161207443) (lf 3260709) (lf 8117450189224807006246) (lf 14161207443)) (node (lf 130304812884133) (lf 1035941172919189582) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996939) (lf 1117004865827668044) (lf 5167996939) (lf 5167996939)) (node (lf 66527500738633) (lf 7969714092754625363980) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12550627467) (lf 3490127) (lf 12550627467) (lf 12550627467)) (node (lf 1466515) (lf 8043618172535514284062) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 1022425976460066828) (lf 5839167571) (lf 5839167571)) (node (lf 7449731119) (lf 7010609502809062080526) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1105927) (lf 8121147449) (lf 8191183113528157863958) (lf 1105927)) (node (lf 8191210140627843104918) (lf 1116979577932939294) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276699) (lf 139649654702126) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1022435873407041568) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1171471) (lf 3514795) (lf 7010609512704666730528) (lf 1171471)) (node (lf 7046832169) (lf 13825064965) (lf 7046832169) (lf 7046832169)) (node (lf 8412634141899923931268) (lf 117661435084876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376071201) (lf 1022439173821022268) (lf 6376071201) (lf 6376071201))) (node (node (lf 10256524826167014998022) (lf 3506479) (lf 8191201146618365050936) (lf 10256524826167014998022)) (node (lf 91277957943850287122169870) (lf 138547525812308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 8486529207877977800782) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 8191327223218675843084) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14832607387) (lf 3473755) (lf 14832607387) (lf 14832607387)) (node (lf 101716973740197) (lf 7896134291938117009438) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 1022421578547707918) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 130857723297968) (lf 8560289127390813863950) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 335889) (lf 9187586568371679461560) (lf 8191345243114743496726) (lf 335889)) (node (lf 12013838499) (lf 963864887183458348) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021045) (lf 125356405981236) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369941) (lf 1022438072698765348) (lf 8389369941) (lf 8389369941))) (node (node (lf 7600842263877932630150) (lf 3211535) (lf 8560280130087163756576) (lf 7600842263877932630150)) (node (lf 3959808043) (lf 15301640197) (lf 3959808043) (lf 3959808043)) (node (lf 127008023060679) (lf 14630469716) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930430971941) (lf 1044959921273897028) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2214797335) (lf 3309881) (lf 8117540273311982485564) (lf 2214797335)) (node (lf 131404458745999) (lf 1026940570734198874) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738445) (lf 1135033558256894036) (lf 14832738445) (lf 14832738445)) (node (lf 2056431) (lf 8117243010447808053262) (lf 2056431) (lf 2056431))) (node (node (lf 990895282853150860) (lf 3178857) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12416606375) (lf 8486529181489698734110) (lf 12416606375) (lf 12416606375)) (node (lf 122610110882003) (lf 846758100450377748) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 6936714443421567451156) (lf 2007219) (lf 2007219))))) (node (node (node (node (lf 286731) (lf 7852564565) (lf 8191345242015231868948) (lf 286731)) (node (lf 52231030431767) (lf 3219847) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515577) (lf 125355869110316) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1022438071759241238) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1646761) (lf 1139548161054572732) (lf 7969849208440028119066) (lf 1646761)) (node (lf 6641602578041397330052) (lf 12080021509) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866527) (lf 9298185932829023305780) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451415) (lf 1022424879364341808) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1204243) (lf 3408159) (lf 8117540260117842952228) (lf 1204243)) (node (lf 103915728511147) (lf 981896878013235276) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270279) (lf 136354877866086) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 6936615359831718608908) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 50029859659795) (lf 3162439) (lf 8191345279398627213400) (lf 50029859659795)) (node (lf 797232803100295312) (lf 1135043454465704056) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609439694991) (lf 1022398488668962828) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484325) (lf 8117288046444081840142) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1335443) (lf 7986798679) (lf 7231844335302459260950) (lf 1335443)) (node (lf 87421577519247) (lf 10604290078) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576115739) (lf 102266258800686) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 1022439171539320858) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 13624369291) (lf 8523849849) (lf 6494001599448057430048) (lf 13624369291)) (node (lf 15503515811) (lf 918836587491065914) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 1026922976333430842) (lf 1613893) (lf 1613893)) (node (lf 122609976598687) (lf 1044959920468590648) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1220629) (lf 3211559) (lf 8191327237512327004198) (lf 1220629)) (node (lf 8707709976289488486564) (lf 1144027563506122757) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214411) (lf 9298140910026889052236) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757233557544) (lf 7969732107153134878732) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 102815008776331) (lf 3473749) (lf 102815008776331) (lf 102815008776331)) (node (lf 33538930286643) (lf 10603888670) (lf 33538930286643) (lf 33538930286643)) (node (lf 14698602707) (lf 1130525561656688652) (lf 14698602707) (lf 14698602707)) (node (lf 1958063) (lf 8191201123528620867598) (lf 1958063) (lf 1958063)))) (node (node (node (lf 581639) (lf 8120901689) (lf 8117414151631694954518) (lf 581639)) (node (lf 1318945) (lf 1134993976576671774) (lf 1318945) (lf 1318945)) (node (lf 9224227824150619963546) (lf 9298194936729743179822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 1130525562998865952) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 81604190059559036492267526) (lf 3211529) (lf 7969849211738563002400) (lf 81604190059559036492267526)) (node (lf 12416524455) (lf 688133) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 136353133035596) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 1022424880303865918) (lf 761889) (lf 761889))) (node (node (lf 10256777031044682629126) (lf 3244337) (lf 8191246182614638837816) (lf 10256777031044682629126)) (node (lf 97318524510351) (lf 1026938371710943318) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249052438445024641036) (lf 9372081009808703979598) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 909411) (lf 7969660050658608447502) (lf 909411) (lf 909411))) (node (node (lf 12684894349) (lf 3375457) (lf 12684894349) (lf 12684894349)) (node (lf 99517816152213) (lf 9371873817837565493278) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1022435872199081998) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 8117243013746342936596) (lf 1007735) (lf 1007735)))) (node (node (node (lf 598057) (lf 1024123) (lf 6493974574551758274586) (lf 598057)) (node (lf 1351717) (lf 1144008872278605868) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 139650057355316) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 846767996055027750) (lf 14832853197) (lf 14832853197))) (node (node (lf 1140973581) (lf 3178773) (lf 8191102056431446442020) (lf 1140973581)) (node (lf 11611234443) (lf 15436128358) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 16912449620) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076771388835266596) (lf 1022439174492110918) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3825410069) (lf 3440955) (lf 7305793463174249873470) (lf 3825410069)) (node (lf 8781505959783715651726) (lf 1117012563415990362) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695823) (lf 9371927891819419615318) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 6125012664882062114830) (lf 1859755) (lf 1859755))) (node (node (lf 34636831121435) (lf 3342697) (lf 34636831121435) (lf 34636831121435)) (node (lf 16577454265) (lf 9372080983420424912926) (lf 16577454265) (lf 16577454265)) (node (lf 135804653084887) (lf 1022425976996937748) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 7969741118750436147220) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712114405) (lf 6789095455934860443670) (lf 77978150488493595035746308)) (node (lf 86441664369572614550765582) (lf 3473789) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1405189058262794264) (lf 139649520484396) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103972048106303450790821912) (lf 1044959918186889238) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 1812045835) (lf 8523735103) (lf 8191246166121964421146) (lf 1812045835)) (node (lf 8412526040113757855876) (lf 927840488210939956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551768223) (lf 113262180548666) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364451359) (lf 1130524464560963632) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1812127763) (lf 3211553) (lf 6789194543922755797030) (lf 1812127763)) (node (lf 103915460059277) (lf 1135019265344110668) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012101) (lf 139654620758136) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 6051198665889813790732) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10404224882845061103626) (lf 3342663) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 3959840803) (lf 1144052852877934716) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092016033906830) (lf 1022407284762116108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484269) (lf 7969732108252646506510) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 106501) (lf 2040055) (lf 8560009908611962896406) (lf 106501)) (node (lf 122606218076303) (lf 927828393583034398) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124558541550600218) (lf 113261375242286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 1022408385615937568) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 9887652990688889487364) (lf 211114689265784) (lf 6936768493214165762080) (lf 9887652990688889487364)) (node (lf 2751782949) (lf 981886982274367546) (lf 2751782949) (lf 2751782949)) (node (lf 55531042054213) (lf 9371927876426256826426) (lf 55531042054213) (lf 55531042054213)) (node (lf 1004422578034032798) (lf 891816086956720188) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 83418980840614172431630340) (lf 3326247) (lf 7969840213335401267248) (lf 83418980840614172431630340)) (node (lf 8707709976289488437388) (lf 117656670355540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 963883575726997582) (lf 13893198019) (lf 13893198019)) (node (lf 15638257865) (lf 8117360102938608271372) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805797005) (lf 3424599) (lf 10805797005) (lf 10805797005)) (node (lf 29140480991253) (lf 126454441230366) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 1022401787338113038) (lf 14698569875) (lf 14698569875)) (node (lf 17114718415) (lf 8117450176030667472910) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1630343) (lf 136905775325369) (lf 8191210135125922136086) (lf 1630343)) (node (lf 10805829785) (lf 810742499852582956) (lf 10805829785) (lf 10805829785)) (node (lf 33539064504365) (lf 8043618184630142189620) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 1022418281489170468) (lf 1810525) (lf 1810525))) (node (node (lf 113810124972175) (lf 3326217) (lf 8117450185926272122912) (lf 113810124972175)) (node (lf 15637749925) (lf 14362001413) (lf 15637749925) (lf 15637749925)) (node (lf 56630687948871) (lf 117661569302606) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 1130525565012131902) (lf 843875) (lf 843875))) (node (node (lf 14429659287) (lf 3375413) (lf 8560280143281303289912) (lf 14429659287)) (node (lf 105015240155279) (lf 1117010363385823237) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980293) (lf 1135024762163740756) (lf 13758980293) (lf 13758980293)) (node (lf 614443) (lf 5903633721598635327502) (lf 614443) (lf 614443))) (node (node (lf 14832279693) (lf 3457381) (lf 14832279693) (lf 14832279693)) (node (lf 134702591025317) (lf 1134993975838146590) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775720983) (lf 1044959917650018318) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 6051252713483388846100) (lf 811091) (lf 811091)))) (node (node (node (lf 1253511) (lf 2072827) (lf 7231844337501482516506) (lf 1253511)) (node (lf 88253503491431971867082756) (lf 11678031918) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429913260) (lf 963869282075836468) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1826911) (lf 1022424878693253158) (lf 1826911) (lf 1826911))) (node (node (lf 3288473613) (lf 3293461) (lf 7231952429390097743908) (lf 3288473613)) (node (lf 12550758563) (lf 16644104312) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 136353804124246) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307497435301) (lf 1022438076188426328) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5973155865) (lf 3195197) (lf 8117540274411494113342) (lf 5973155865)) (node (lf 26941189365801) (lf 1035953267547095140) (lf 26941189365801) (lf 26941189365801)) (node (lf 12322920488879339913230) (lf 9372081014206750490710) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224444023323630321834) (lf 7010456380421731205134) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 52229017165847) (lf 3506539) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819259559) (lf 7527082324569524437036) (lf 12819259559) (lf 12819259559)) (node (lf 122609976631495) (lf 1130525562193559572) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 8560117993903508357140) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1597573) (lf 16443547829) (lf 7969687076654419230742) (lf 1597573)) (node (lf 105014166282395) (lf 3408255) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622837) (lf 963864884029325356) (lf 16711622837) (lf 16711622837)) (node (lf 119311374549144) (lf 1022413882771505178) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 9597722763) (lf 115457101795695841518534718) (lf 8191345245313766752282) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 1035926879268028468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5570650179) (lf 125356808634426) (lf 5570650179) (lf 5570650179)) (node (lf 69825364353055) (lf 846777891659677752) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 12013707411) (lf 3359011) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 103915728511117) (lf 963883579015348302) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 963882476215369804) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 8191029985643268849676) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12550660251) (lf 3490125) (lf 12550660251) (lf 12550660251)) (node (lf 12148170915) (lf 98966650126366) (lf 12148170915) (lf 12148170915)) (node (lf 1679561) (lf 846753702403866636) (lf 1679561) (lf 1679561)) (node (lf 7449927759) (lf 8191147080333092323342) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1155205) (lf 16577781975) (lf 7969741119849947774998) (lf 1155205)) (node (lf 122608365592727) (lf 963857190736281630) (lf 122608365592727) (lf 122608365592727)) (node (lf 105016045559979) (lf 125356003328046) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350219) (lf 1022420480244023328) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 13758472331) (lf 3260675) (lf 6936804522011184791584) (lf 13758472331)) (node (lf 3288670245) (lf 1144016568860000314) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115941660810297348) (lf 9298276008120105762874) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9371950412022486253726) (lf 1022435875286089788) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 12147957909) (lf 3522861) (lf 8191327243009885143088) (lf 12147957909)) (node (lf 34637904994319) (lf 125353386082388) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 9150548944137946316878) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899593) (lf 8191201122429109239820) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12684845205) (lf 3277145) (lf 12684845205) (lf 12684845205)) (node (lf 33538661720085) (lf 7600977379558972555294) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 1022413881966198798) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958065) (lf 8191246159524894654478) (lf 1958065) (lf 1958065)))) (node (node (node (lf 335879) (lf 136904835801273) (lf 8191246163922941165590) (lf 335879)) (node (lf 2617548835) (lf 11543085063) (lf 2617548835) (lf 2617548835)) (node (lf 1423171021246464044) (lf 113261777895476) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 51133398294605) (lf 1022424878559035428) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 113811198697611) (lf 3244301) (lf 8191246169420499304480) (lf 113811198697611)) (node (lf 8560118009301034123428) (lf 14630469637) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821735768226848774) (lf 136353267253326) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892579) (lf 1022438074846249028) (lf 1892579) (lf 1892579))) (node (node (lf 14429708439) (lf 3178809) (lf 8117450201319434911804) (lf 14429708439)) (node (lf 96218744414351) (lf 1135024762902249558) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738501) (lf 1117012562409111636) (lf 14832738501) (lf 14832738501)) (node (lf 2056429) (lf 6936651389728249266190) (lf 2056429) (lf 2056429))) (node (node (lf 990879889287708812) (lf 3408231) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9002857885867424759956) (lf 9371909846634584522782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1022407285298987028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 7231844334202947633172) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1253509) (lf 2072701) (lf 7969732114849716273178) (lf 1253509)) (node (lf 99517145063587) (lf 963865986695086126) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705567) (lf 1135006070466052148) (lf 69823216705567) (lf 69823216705567)) (node (lf 6376087583) (lf 999890383385903142) (lf 6376087583) (lf 6376087583))) (node (node (lf 11879456911) (lf 3227927) (lf 7231970443788607258660) (lf 11879456911)) (node (lf 33538393350181) (lf 16912539772) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286983) (lf 126458467762266) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 999920070199853148) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14563877015) (lf 3350935) (lf 7969885260326791331908) (lf 14563877015)) (node (lf 1369121227708629008) (lf 1117018060974129252) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 13893197967) (lf 9298194960918998990938) (lf 13893197967) (lf 13893197967)) (node (lf 7315693613) (lf 8191048001141289992206) (lf 7315693613) (lf 7315693613))) (node (node (lf 17044242358287) (lf 3359091) (lf 17044242358287) (lf 17044242358287)) (node (lf 16577454231) (lf 102266124582956) (lf 16577454231) (lf 16577454231)) (node (lf 9076798002144061571270) (lf 1022407285433204758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 8191201126827155750932) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 286727) (lf 8389566565) (lf 8191246162823429537812) (lf 286727)) (node (lf 52231030431771) (lf 3252619) (lf 52231030431771) (lf 52231030431771)) (node (lf 1107986675349635222) (lf 11543412780) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798001593970114710) (lf 1022424877619511318) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1646737) (lf 139104127525053) (lf 7010609509406131847194) (lf 1646737)) (node (lf 125905692598437) (lf 1116988374025961518) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 9298140896832749518900) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 846773493613166640) (lf 6375989279) (lf 6375989279))) (node (node (lf 11879587985) (lf 3244315) (lf 8191210142822503530532) (lf 11879587985)) (node (lf 90673421238059478307651620) (lf 112159246417996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532535098123534404) (lf 136354743648356) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 57731273252903) (lf 5534662810227242549260) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14563942553) (lf 3260741) (lf 8560280149878373056580) (lf 14563942553)) (node (lf 11879702673) (lf 1144040758115811430) (lf 11879702673) (lf 11879702673)) (node (lf 16040714383) (lf 9372081021903331885156) (lf 16040714383) (lf 16040714383)) (node (lf 2072813) (lf 7010483402019495477262) (lf 2072813) (lf 2072813)))) (node (node (node (lf 1204363) (lf 8121147479) (lf 6789122477532624715798) (lf 1204363)) (node (lf 105014166282383) (lf 3244417) (lf 105014166282383) (lf 105014166282383)) (node (lf 1116994424494424216) (lf 9372080991117006307372) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1794139) (lf 1022424877887946778) (lf 1794139) (lf 1794139))) (node (node (lf 11476787339) (lf 1148555360443547838) (lf 7969732118148251156512) (lf 11476787339)) (node (lf 15503532199) (lf 12483338298) (lf 15503532199) (lf 15503532199)) (node (lf 14161600707) (lf 8043699252721969889338) (lf 14161600707) (lf 14161600707)) (node (lf 122610245034143) (lf 1022438074040942648) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 12013756563) (lf 3309861) (lf 8191237165519779430438) (lf 12013756563)) (node (lf 130303739076749) (lf 1117005966212005966) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107553867) (lf 1135019264605585484) (lf 6107553867) (lf 6107553867)) (node (lf 13282128667113555558440) (lf 8117288045344570212364) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14698111115) (lf 3539279) (lf 14698111115) (lf 14698111115)) (node (lf 12550824099) (lf 9371783745845017919518) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1022435872064864268) (lf 6107603027) (lf 6107603027)) (node (lf 1958119) (lf 7305757407988951777294) (lf 1958119) (lf 1958119)))) (node (node (node (lf 122887) (lf 66528440295481) (lf 7010609507207108591638) (lf 122887)) (node (lf 8191210140627843104910) (lf 1116979578067157022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911211163) (lf 9371864819434403758126) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1022438072430329888) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 25840603766799) (lf 3547567) (lf 7969840204539308245024) (lf 25840603766799)) (node (lf 7046897705) (lf 13825515598) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 119860458373196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 778273) (lf 1044938474623098940) (lf 778273) (lf 778273))) (node (node (lf 84023517438318590189256710) (lf 3522863) (lf 8560136028093227171896) (lf 84023517438318590189256710)) (node (lf 91277957943849737030778894) (lf 139646903238740) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132458688525) (lf 9150611994532729618510) (lf 51132458688525) (lf 51132458688525)) (node (lf 893027) (lf 5534689832924518449166) (lf 893027) (lf 893027))) (node (node (lf 10805747853) (lf 3490139) (lf 10805747853) (lf 10805747853)) (node (lf 101716973740181) (lf 8043708244528061857822) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 1022424877082640398) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958563) (lf 5682272796012252938260) (lf 958563) (lf 958563)))) (node (node (node (lf 598033) (lf 1121531562716496056) (lf 8560280124589605617686) (lf 598033)) (node (lf 11476983971) (lf 1026915279751708679) (lf 11476983971) (lf 11476983971)) (node (lf 12685107373) (lf 126455917625396) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1022439172210409508) (lf 8389369933) (lf 8389369933))) (node (node (lf 7600842271574581174406) (lf 3244303) (lf 8560289137286418513952) (lf 7600842271574581174406)) (node (lf 11745468587) (lf 15301910628) (lf 11745468587) (lf 11745468587)) (node (lf 118211393151171) (lf 15301640276) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731139018789) (lf 1022435875957178438) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3825410071) (lf 3326265) (lf 8191327249606954909756) (lf 3825410071)) (node (lf 7010555477762724118670) (lf 1026940570868416602) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906480269) (lf 1135043453861691476) (lf 15906480269) (lf 15906480269)) (node (lf 1958091) (lf 8191029986742780477454) (lf 1958091) (lf 1958091))) (node (node (lf 1302559) (lf 3211625) (lf 1302559) (lf 1302559)) (node (lf 12416606359) (lf 9150611968144450551838) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748167) (lf 1022420479438716948) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 7231862348601457147924) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 548875) (lf 7852564533) (lf 5903651740395191353366) (lf 548875)) (node (lf 52231030431759) (lf 3375485) (lf 52231030431759) (lf 52231030431759)) (node (lf 1405154423310975000) (lf 126455380754476) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 5973401673) (lf 1130524462816133142) (lf 5973401673) (lf 5973401673))) (node (node (lf 7379454317793767374980) (lf 1139548160517701820) (lf 8117423161029972967450) (lf 7379454317793767374980)) (node (lf 8412490009117514285188) (lf 12080685108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 9371972909123995729972) (lf 12819226783) (lf 12819226783)) (node (lf 52232909938719) (lf 1022425978875985968) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1543675923) (lf 3473695) (lf 8191327236412815376420) (lf 1543675923)) (node (lf 97318390292621) (lf 1035940073541779532) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012103) (lf 138553901154406) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 7969633027961332547596) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 50029859659787) (lf 3211591) (lf 8560280160873489334360) (lf 50029859659787)) (node (lf 1466419) (lf 1135043454599921784) (lf 1466419) (lf 1466419)) (node (lf 122609439662223) (lf 1022399588180606988) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676941) (lf 8191075022739054264334) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1597587) (lf 17114800375) (lf 7969714098252183502870) (lf 1597587)) (node (lf 105014032031895) (lf 10603446279) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576050203) (lf 9297996778346138517550) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1130525562596212762) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 7453250302387237781643) (lf 1040509) (lf 7969741125347505913888) (lf 7453250302387237781643)) (node (lf 15503581351) (lf 102263507550266) (lf 15503581351) (lf 15503581351)) (node (lf 55531042021443) (lf 1135009369000935482) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699579551) (lf 855787289937690684) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 46732801155093) (lf 3227943) (lf 8191345251910836518950) (lf 46732801155093)) (node (lf 8707655931444491223180) (lf 1144027563976278094) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980291) (lf 9371927886321861476428) (lf 13758980291) (lf 13758980291)) (node (lf 15638257893) (lf 8117306059743079727116) (lf 15638257893) (lf 15638257893))) (node (node (lf 120409073901723) (lf 3490133) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638579237) (lf 117658348077086) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134467) (lf 1044959917515800588) (lf 14430134467) (lf 14430134467)) (node (lf 17114718439) (lf 7969849201842958352398) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1171591) (lf 66527500640313) (lf 8191201127926667378710) (lf 1171591)) (node (lf 2214846489) (lf 1144001175697211422) (lf 2214846489) (lf 2214846489)) (node (lf 9224218816401005428890) (lf 102266661453876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 1044959918857977888) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 81605370651179753903570950) (lf 3227913) (lf 8117423164328507850784) (lf 81605370651179753903570950)) (node (lf 15637749927) (lf 1089620) (lf 15637749927) (lf 15637749927)) (node (lf 47834058006599) (lf 138552156323916) (lf 47834058006599) (lf 47834058006599)) (node (lf 729121) (lf 972881979761164350) (lf 729121) (lf 729121))) (node (node (lf 10268893331) (lf 3260721) (lf 8117540271112959230008) (lf 10268893331)) (node (lf 105015240155303) (lf 1026938371845161046) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285601153036) (lf 981902372551442516) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 909355) (lf 8117234003248553295886) (lf 909355) (lf 909355))) (node (node (lf 14832377997) (lf 3514795) (lf 14832377997) (lf 14832377997)) (node (lf 103916265447589) (lf 963857187447930910) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721043) (lf 1022438071222370318) (lf 52232775721043) (lf 52232775721043)) (node (lf 974947) (lf 8191029990041315360788) (lf 974947) (lf 974947)))) (node (node (node (lf 79791760605869320014184452) (lf 1040507) (lf 6789122479731647971354) (lf 79791760605869320014184452)) (node (lf 29140078338083) (lf 1144008872412823596) (lf 29140078338083) (lf 29140078338083)) (node (lf 139100905971885) (lf 9298077846437966217268) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353243) (lf 1022420480646676518) (lf 16980353243) (lf 16980353243))) (node (node (lf 2214731791) (lf 3195157) (lf 6936768495413189017636) (lf 2214731791)) (node (lf 11745452195) (lf 15436144742) (lf 11745452195) (lf 11745452195)) (node (lf 7896134315035445444742) (lf 17046683732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132901) (lf 1130525565549002822) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5972893717) (lf 3473723) (lf 8117450202418946539582) (lf 5972893717)) (node (lf 8781505959783715618958) (lf 1135026961925505114) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104501263) (lf 8486529212276024311894) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056395) (lf 6493947546356924235790) (lf 2056395) (lf 2056395))) (node (node (lf 52229017165851) (lf 3359083) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416508055) (lf 6641611587432091074604) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881943) (lf 1022435872601735188) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 8191102047635353419796) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 1138821) (lf 16712114357) (lf 6936669408524805292054) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 3506557) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11511308765289616048152) (lf 8043699245025388494892) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 1022405086678351898) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 1812062219) (lf 8523604031) (lf 8117540254620284813338) (lf 1812062219)) (node (lf 1368103) (lf 98961684070407) (lf 1368103) (lf 1368103)) (node (lf 1144019321196232862) (lf 12482936890) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364418639) (lf 1022439173015715888) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 5570256915) (lf 3244321) (lf 8191147093527231856678) (lf 5570256915)) (node (lf 103915728511141) (lf 1144026464464650316) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777865) (lf 139654889193596) (lf 1777865) (lf 1777865)) (node (lf 9076870068535266394278) (lf 8117234002149041668108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10404368998033136959498) (lf 3408201) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 3959840787) (lf 94568603549726) (lf 3959840787) (lf 3959840787)) (node (lf 1695949) (lf 1022408384273760268) (lf 1695949) (lf 1695949)) (node (lf 15906480301) (lf 7305658328797149446158) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 172037) (lf 17114783975) (lf 7969732112650693017622) (lf 172037)) (node (lf 122608365592731) (lf 927828393717252126) (lf 122608365592731) (lf 122608365592731)) (node (lf 94905178115550791936065562) (lf 11677630510) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 1022413883174158368) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 9887797105876965343236) (lf 3162371) (lf 7969786161343779700768) (lf 9887797105876965343236)) (node (lf 3288670247) (lf 1026922978548154426) (lf 3288670247) (lf 3288670247)) (node (lf 55531042086981) (lf 8486529196882861523002) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144036915530088606) (lf 1022425979681292348) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10182981059645284720644) (lf 3375405) (lf 8191201142220318539824) (lf 10182981059645284720644)) (node (lf 1433647) (lf 117656804573268) (lf 1433647) (lf 1433647)) (node (lf 14698537163) (lf 1135020364117213262) (lf 14698537163) (lf 14698537163)) (node (lf 15638257833) (lf 8191147079233580695564) (lf 15638257833) (lf 15638257833))) (node (node (lf 12684894363) (lf 3473751) (lf 12684894363) (lf 12684894363)) (node (lf 33538930286629) (lf 136350046027806) (lf 33538930286629) (lf 33538930286629)) (node (lf 981902380672499858) (lf 1022405085873045518) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114718383) (lf 8191237152325639897102) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 57349) (lf 136905641238745) (lf 8117450180428713984022) (lf 57349)) (node (lf 10805829777) (lf 810742494416699399) (lf 10805829777) (lf 10805829777)) (node (lf 68723570860085) (lf 8412553066105004310580) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869909) (lf 846766896543399972) (lf 6241869909) (lf 6241869909))) (node (node (lf 113811198713999) (lf 3522827) (lf 8191237162221244547104) (lf 113811198713999)) (node (lf 12416589993) (lf 14362386518) (lf 12416589993) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 119860592590926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 1044959920871243838) (lf 811075) (lf 811075))) (node (node (lf 10671546515) (lf 3391797) (lf 8560289150480558047288) (lf 10671546515)) (node (lf 131404458762415) (lf 1117010364258517078) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738507) (lf 1144031961552699476) (lf 14832738507) (lf 14832738507)) (node (lf 109412288176133264657432618) (lf 6124994650483552600078) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14832607381) (lf 3506533) (lf 14832607381) (lf 14832607381)) (node (lf 134702591025301) (lf 8043744273325080887326) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1022399588717477908) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059)))) (node (node (node (lf 1384583) (lf 2089211) (lf 7969714100451206758426) (lf 1384583)) (node (lf 88255274378863047984037892) (lf 11677319175) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 981883680853753908) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 1022425978204897318) (lf 6376087639) (lf 6376087639))) (node (node (lf 3288604689) (lf 3326229) (lf 7969822192339821985828) (lf 3288604689)) (node (lf 12550758539) (lf 16912449541) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 138552827412566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705543946405) (lf 1130524467245318232) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10268893333) (lf 3244349) (lf 8191327250706466537534) (lf 10268893333)) (node (lf 11215841098488869093392) (lf 1035953267681312868) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644899552838074382) (lf 8486529214475047567450) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 7231817309306648477710) (lf 1941613) (lf 1941613))) (node (node (lf 34636831121423) (lf 3539307) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819259543) (lf 810742496564248620) (lf 12819259543) (lf 12819259543)) (node (lf 122609976631447) (lf 1044959918052671508) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 7231970434992514236436) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1138823) (lf 1135043461982748852) (lf 8117261029244364079126) (lf 1138823)) (node (lf 122606352326811) (lf 3441023) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622825) (lf 981879282807242796) (lf 16711622825) (lf 16711622825)) (node (lf 136354006220952) (lf 1022418280818081818) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 10403029131) (lf 140204310257855) (lf 6125057710773940551712) (lf 10403029131)) (node (lf 10847144904496058220550) (lf 1116991672560844852) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13356277955) (lf 126456320278586) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 1022420481854636088) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 14161191059) (lf 3178789) (lf 8191201136722760400934) (lf 14161191059)) (node (lf 130304812916909) (lf 981897977390645326) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302231115) (lf 981896874993287244) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 6051252709085342334988) (lf 1908841) (lf 1908841))) (node (node (lf 14698143899) (lf 3408207) (lf 14698143899) (lf 14698143899)) (node (lf 12148170899) (lf 8412526032412612132894) (lf 12148170899) (lf 12148170899)) (node (lf 1679505) (lf 1022420478901846028) (lf 1679505) (lf 1679505)) (node (lf 7449927727) (lf 7969822180245194080270) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1220741) (lf 2023655) (lf 8191102048734865047574) (lf 1220741)) (node (lf 122608365592719) (lf 981871589111578654) (lf 122608365592719) (lf 122608365592719)) (node (lf 105016045559963) (lf 126455514972206) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 855771896774901792) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 11611021453) (lf 3293443) (lf 7969822190140798730272) (lf 11611021453)) (node (lf 3825541157) (lf 13690830853) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115943860034904068) (lf 9372080998813587701818) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 778333) (lf 990895278759051324) (lf 778333) (lf 778333))) (node (node (lf 810731505810817156) (lf 3408175) (lf 7231970454783723536440) (lf 810731505810817156)) (node (lf 61027123601455) (lf 126452897726548) (lf 61027123601455) (lf 61027123601455)) (node (lf 8043708269824413548682) (lf 9371909873022863589454) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899561) (lf 7231979437793722482700) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14832328853) (lf 3359067) (lf 14832328853) (lf 14832328853)) (node (lf 93091568025198314593337380) (lf 8043699237328807100446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 1022418280012775438) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941737) (lf 8117540248023215046670) (lf 1941737) (lf 1941737)))) (node (node (node (lf 598023) (lf 1121531563521933528) (lf 8117540252421261557782) (lf 598023)) (node (lf 87650737709102135901454371) (lf 11543830572) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1423205656064065580) (lf 12080283700) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 68725718605909) (lf 1022425978070679588) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 113811198828687) (lf 3260685) (lf 8117540257918819696672) (lf 113811198828687)) (node (lf 1400875) (lf 14630821978) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 138552290541646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859779) (lf 1130524465903140932) (lf 1859779) (lf 1859779))) (node (node (lf 7895918115861830975622) (lf 3211577) (lf 8191237177614407335996) (lf 7895918115861830975622)) (node (lf 105015105904783) (lf 1144031962022789206) (lf 105015105904783) (lf 105015105904783)) (node (lf 15906480325) (lf 1135026961187029076) (lf 15906480325) (lf 15906480325)) (node (lf 1941707) (lf 7010438366023221690382) (lf 1941707) (lf 1941707))) (node (node (lf 990895282853200020) (lf 3424615) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9002839869819446395028) (lf 8412697169198452523038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 1022408384810631188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056437) (lf 7969714097152671875092) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1384581) (lf 8389500989) (lf 8191093043734633545754) (lf 1384581)) (node (lf 99517413499043) (lf 963865983540641799) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216607263) (lf 1144013269855010868) (lf 69823216607263) (lf 69823216607263)) (node (lf 6376054863) (lf 1022439172344627238) (lf 6376054863) (lf 6376054863))) (node (node (lf 1187983) (lf 3277079) (lf 7969840206738331500580) (lf 1187983)) (node (lf 26941055082509) (lf 17046683653) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 136354072559706) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 1022439175968505948) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10805780629) (lf 3547567) (lf 8117459212916736180292) (lf 10805780629)) (node (lf 97318524526761) (lf 1135032459483644004) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966972615) (lf 9372081016405773746266) (lf 14966972615) (lf 14966972615)) (node (lf 8389501005) (lf 6125039686479826386958) (lf 8389501005) (lf 8389501005))) (node (node (lf 34636696870935) (lf 3391859) (lf 34636696870935) (lf 34636696870935)) (node (lf 16577257623) (lf 837764094328520748) (lf 16577257623) (lf 16577257623)) (node (lf 8191327264458147414166) (lf 1022408384944848918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599349) (lf 8560136008302017871892) (lf 8389599349) (lf 8389599349)))))))
set_option maxRecDepth 524288 in
private def p39428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc7388ecb915e2c02738c8070ef2042c3ef87e710c24b7c36987650fde1f9c8fe871705ae023c02a887b15562bbc315838314be116496a8e708c5721dc58288290f3621e4571887b155621ac53c847b05ca10745498457072210c44b7896d12e627ec504897f13e6280451287570fb618ac44e4eb9a5d21fbc3f3876510f61f7c96492e125b21ce43e286f910c21bec16b810b0086023c8fe80550e2e2bf45558aef1ce2116422b8a5f05162a4a738cecb1ce21c1c75c52eb8e861f12974c7e70fbe4b9e3a0851710bd4b96084808ea5c702fc19852e1a5be1ce496c52df8fce1f7c42f818910c14b7602488fb028d2d9e32d8d5896cb2d9c5b2808e9a771a343488d3aa5b726a42e252c9a5924b66684887725af22bc68552d5883a11d2969c38b011d4b4602783709247281c49152cf97022e0c04752c98fde1d9443d87df0e724b243e286fb062e11d2966c0ff011d4b2e0c4808e938f20ac34685a90c66271c4e78971144610d43a7889ca5931fbc3f388170e7221841e786faa58f0b8c22c8434a58b0e0c3d6836ca58710d42ba8638a58316b425384eea57f102c201812102f6057a95ec2bd04e94aee95286510eea16d42d982ed24cf0ba401951b3833a119c8d949b5836e0714867490f87520e9c92b45e190ee1edc933457592e625fc4e442158aea26844d18a0913f626d448785e10d9e08528e8c877106e1ebc45249bfa3a226fa95cc10704b127be50489b49187230c4f752b7939e269295ac18905ae4ace085808ea56325fc4b949e193f62782957c4ed0e294ab68e98a0ea55716a433b8630a55321cc0c8867d0c694a9e07e80e2a54b1dac3fa8650a547135438452a18f0e222a92dc2d7084d27c628a808e93df27044f889eea34321ec8ce844f23420e9c1d4925aa53f244c482ca0b12094a7648c88d191a201ba8cec87b0ee60bd417b919ca537245c4b0ca0712c14a664f88a11133d25964e58964a52f1c443a2529582a2023a949c9f30ead4a463d488a2a51f1e2c946c53724e14a2e3d68368a4b321ec3fc83a707524964329528987424912943c2f10ee94a1692b87748c3f067430f52818f2e4a02941c2eb08ce4a060608330a4ff286c4df527d89da0eca93dc46b10f61e4c338888e91531ea445452798f56480a93bc60b0bb9187e43d83a1090a112a30dc61b0116187a93ac87b091a22aa939c87b035e493a302c84102ba102a2ffc6050fd617fa938c7ab0ee949be29c853500651c2e36a870aa4db1b743d884ed107a1c72935c52d249949a641c88a2a4cf122c452526589222292931c2cf05921bea930c6dd0dc20ac24f7c6310faa1d5a464c8c913de1d5a462c8c5138d497e0608332a4bb28444e0525b8a7a496629d8032a4af14cc2978032a4ab230c4e05253a486287a928c6df0dc200ca927c5ad0d46194a4cdc9fb133549363cb9202a497169c32e8630a4931b6c40c878d0df5491e36d879124054916420815d0809251e3fc8606918f231c4a352439412277a920c2e5068546ae8d58756a47f27844fd89b6a45b22749168342a47b1d5c4e289fb13e548ee2d285daa47316b442086a3246f0574303454f8c62153c91ac9bf14362662919c5130c4948c62d68606a45f26fc50d8a0e928727ec4a1522d928627ec510522b823204fa914c41500de258c468c9f911a1489e1d287fb024a1012386c49f09e10d4e029870d06a60ac2912c04105920984148522391de48865068914a43f16b4326521d81e6094a08ec11f023a1fea0cac003000a065290dc39b08914866420815ea3330e6420243b3907e46621d6c3ad07620ecc8a043ad9ff20eb47f845ed8bca17b43fd5217807e060404747138dba1c4c3ba521584c20a3c146881d07b9484e130828ea4230b543a2520f80aa129429684eea41b014c17382e90561482e901877510f206c2904c589094a13ba903c26705f14816285857f09e9480e43d82eb0ee948060c4851b23f9427e15b82bd213d47fe01e83270ace030a8fec053059a023a8fdc2c3081d47e63248774a3ef0b9c3cb91f58a621dd28f9ca0d129547c602a850f011d47be0d981b707c147b60e381cd07c124865068920931b061412c496b94162632486c96b142224328f5c86d23d218d421989bf0f9623245078882a3d321b44b489711192231450789c70c6618d43e487491105084e23c80cb0425479e17583330386113a8f2c8750f1a206444551e38a32023a8f0d1e11106283c464896913fa10c43a987daa3c31d1c3a587db0862477e5008a0912d94776041861ca3b726743ab88c513e947662d2860b0bb5475e3dc8594a3ab20cc30b85fca35f16b443c91af0ca614ec27851d3943625a28e8ca1b1399230e4618a1ca39f057412551cd8a3e153a8cdd19b0ca5472e06f836ca36b1b4c407877d2369472643a879508e6204c44551c78db61be28e2c8790a6219428e1c51310bd47060c88438a37f21e42d6869f0a6e192a8dec8790b5a1a7c29b8652a37728748dcca1112d546de1c88430a36b09cc37651b385d611328d8c19105ca18cc3ec8438a35f14dc2d68652a35b1d5c50e91ab942227c28d4c8710b4e197c31851a7893e142440a84c6a34b21c40c88434a347231451151a18ca21fe4227519f8cc617028cec651233716cc2da8032a3331b743d982af0e39465e41d88aaa32b19fc28f84d50ae1) (ReplayFast.packedGroup 6 0x218296ac6dd21d12bb6417925280e301c457c862b15da3b2a87dc3730f892bb63d6882f24c9178641785e092d3256c49dc9fb127501c687d92d500e22be40218ee30c56202c3f4886d15ce29d4553877908ae4c144418a0f143625a4877847708f62bb2982c76b007a010c32a9304a61b149c8d452d58c5601c43f48f3f1f262c02038c07121f546de3d587c4a1f74bec54750ef85ca46da874c73310623bda038c0711f2722bc57c40718c5601c441a8b0100fa01ec9489253045609624f9c30d0ee901c60218ee300e22b9a1a1d1f3052e0dcc1a14071906a2be41d5807b007e00f4038801b008201fc31589f3071a47cc15892d508ea4c344498a5b08b609cc87790e914ea2a9c23d833b03b643ec7c98233092d4c3601f803d0032005c58081e503b64a44929863f261708dc0d852d59e7e3b2a8f9c7330f4e1f1279fc48724a52bb69298b0093e72be43bc86d3106a202c436803d008618ac5769253160229d43d191f3154e115c172839108f610c44b4896f143627ec50789f311061d5c32a851d0ad62b042a385431e7d268e4fd89a2a3e70e84175846708912bb68f9873315da47cc38f847715f21de4369880b10da00f402192d4a61300fc01e8019002e07940ed93078c7e06c28f9c83515f201f4040862b260e2bb43d387151dee0fa4433861d23e63b2a96ad2d5154e29d422b82e5072210c43cf896912de286c4fd89d1141e27cc37488830eae19542a1851d0ad62b02983c47715f21de4369880b10da00f402192d5154e29d422b82e5072210c43cf896912de286c4fd8a0f13e6220c3ab86550a3a4c162b586671581179e2f387faa60707442b552d5807a010496a49d5877e27544fd895aa60300f4020838305ce0cba97fc30725fb274c5048938a5f7205c97d51dfa3be1f6a97dc03f00820e6420e83dea5f309cc72c4d399a7201ba97bc34d06aa114297ac06f1a7202e2977c1e704b14ba63d682f109060dc296ac2eb08ce0cca964c07b00fe0e32929c7a9114947ce94891d10bd60fa44334ef78f4e1c5a775c6af25213b8e36d8ee293bf277c50489a09dc7205439c86f89dbf27ec4ea462b8c562be443b8eca9d7322bc5dd48cf940e233c0374eab83ee3aa65cd847b17453a564e98a09142539c60bd808e9b5b0d3c15848f9941623e24ffc18525a921ae50889ff0fb518ae75c886b1ce24ba46d6862a92af23bc5fe845717e523be22c845b189d18ae3f387df12ae218c3e188070ef21ccc3a186d30c551d9650688ee8c5721dc3b887651d2a013c029925306d618aa74ac421011d36b69748eb91ce221ac4ab88790212167c3398dad1dee1b3c72448db91b647cc1be4e0f97f6115c6004dd380de02d469cd2f31199255e3e187330e861b8c43c884310ba255c0758105021203fc2cd859f1a72132c3398e0f1ba636b43638e489c1f17bc70785eb1b5a3baa707cdad009a3b7c7078e951d5200ec27d81671d330b0c9144dd39e0236b632d92f69a7303ac039887910ee1acc27a8d391b5a3aac74c8eef1c9a374c01a8093058601340b892c91c2607c4977833706763b8c74052ef86f603344a889cb11d53b8e02682b1006248a426284fb1dc54b26964833d06763b541fd8e80a5930b0c07592ec92af21743e187330e86255a929c8af1715255e43c89570ce61b8c265884324a6023c0b08619030e05f497792f71dbe383c74a8ea91c924bd402480f725914bde43c88770cce22bc69752f58fce1fcc20352ef8fe61f9c32d8edf1c1e3a547548e49009203dc20392c985864b2419b92eca59300ec1588031245213cc27d8eeaa4a71fcc3f392c892af1fcc3f385972592255a6fac10f028d255e43c88771086023c0b08619030e05f40c186b309ea255c69cc8771a72357e33b86790cf634fa69cc87910ee34b66968d6d0cfe350a696c6810d0a34e24abceab1d3239347098df51dde0b0c07b8049006e1b34780855d12ae3b8a435ce710e661d0c75c92e910f221dc3f987e70fbe21ac43192c924a6023c30c8d2d0b2e357a929c59f1a59357e35984f524a6343a696c6e310f2132c9774d279a5a195c32c8d269a5b34b43318d5ea5df19cc43c92eea5db0dec20a922192c225325aed22111b5255e27d922890d71d949768e710e864ba43b8886b08ee255c210808f01fe0db443b887b19462a8668b847b1885255e23b87f30fce230e0288053081521ae73887330e863ae4974886b08422a82435c9571ce21ccc75c887910ee21ac43d859b0b3e345c6808ca31826343c66f8ccf0f3620a4171877d0cf6149c32c88c31139255e73892ed0e661d0c75c92e910f221dc435877110f610844ab4aa190ba1b4c43c887710d61fc43f3887b011e47c40288b6f172a2aec5c286030f3620a45ae868d0b52107444e8aa1143e0e44978c80f1403282450087da92af103457e8d171a02328c687808f0f3620a40828331065e114c13683cf0cf631ac44e8391101e28741df8a1112ad4bbe9788d0091c7282c471525390f221dc68b8d0119be33dc34892ee8e1320a43cd86030c0219d4266889d24a61c2291fc82d0bb648fc38452f3941a236a978cced199e12dc32e8edea5df135477752ed8f8639c2970c23d080d4b7e0ae8406a5b3061c96ac107011d4b260288053080d39c675c92e90fce1d943ef87c510c24b7c16b810b1ce22be457e808e9ce3)) (q (ReplayFast.packedGroup 6 0x19c4444535b8b5219849acc5230c614d5e4e289a30ae54d4e1688294a65b204c43053298b4e4c3e2938630a60b170497bc9ab13854bd6466895106f94b1e2d6864aa58712dc37452bf8ef2220a95ec2e508714aee41792ab8f6a228a951c9a113de176a949c0fd01cd499617089caa4bf2314318524b82e248a24e9c52313a548fe4079304842b1a1c10a470990de1c22916c03525e9485643c92baa40b21cc96151e790de48b22a7c8710a9d478643d91e6a36311e48d851c190da47828d7c04f26a5466e36d932ca32b1b5491f50ef91864afa4e3c873138d3cfe43c919a9dd7010490a46f98db61be26fac82d254536b602a9204943701548d74a0d90e64702505c79d232928264199328940f1fac9874a0590ee3cfa501c87724c927fe43d92f693fb21cc87749fb809237d24fcc8771dd527de0298dac93eb0b5c4ff49ed90e64b1a4f5c871255527a601c92bc93b71e5c92f49d390e2492a21ac87308691ba636986e8826300dc0984277807209da13cc03904f109d601c8274897700ec25d44b9807612e225ec03b097902d601a80b4816f00d405b40b9806a02e20a4c0490291051e0248146829b01240a6414b8092052a0a2c049028904d601b8134819b011c06640cf808e033a068c04701a10a76025829c853f012c14f429b80960a6a151c04b054504de01b8136897f00ec25f427b807209ea150c04b054104ce01b813289b3013426c44db809a136a26bc04d09ad137e02684de89bb013426e48d59436235212fca1b04bd273e50d89da9363286c4d848bd93f222f24c3c9f9130d24c64fc8930924b27e449248df93f2237a4c8c9f913d1253e4fc894e91d327e4474498593f2264245dca07117525fe5038984925f281c49748fd940e23f2478ca0711e1026e4bf809a927b25fc49e49b9939e26e24d7c9cf135d26764e7899c9223273c48849cb93f64a4a4acca0912b126ae50489aa931728244e9497d92fa262a4cbc97d13d926564be89949307272c4f5497b939625ea4bcc9cb12f125464e589509267272c49949279396249a45cca0d117125d65068982925728344ba48b7941622da48eca0b12551f6e50287da91af280c3ed48d593fa1f6a3abc9f70ead234e4fa87568a0f265c283425f923a097a04dc8d7013501be46a806e919b234c03748cb919a01ba460c8cb00dd00564608014917b22f400a48bf917e005245dc8bb002922e645c8014942312dc3bd880d0aa202c4199826d0dd925ce4b9897f1383289444e474f8d2a11f40c884330fb221bc21a87550fa61d3c44e8a1d1422270431c443190e610c221cc873087110ce4398432886f21cc21b488390da220a44ec86f113918d643886348c7321c431c463190e218c2319c8710c6518de43886368dd71b4c37546ed8da61bb299ec05526794cfe02a933ea673013c99c4aed90ee2bb2929c87724a54a9e02792a69def1b7477b52838f2e4a0a315c8750c554b0602a92c0a36721ec8d952c585ce4b12454c87711514a8643a92a0a52321dc948526990ee49a290cc05124310d4e1658352a4c71b6c931522b807e48aa386c0550e19493e43c924ea43f21e490f521b90f6486a904c0552411484e1649212a3ff04148ff42b180a60ac2279c05509e513de02a84f689e3015427844ef80aa13ba27ac05509e9229e43b88a6914b21dc45248a390ee228a455c8771155465e43b9196851f0104147464f90f2193a326c8790c99114643d84508ca721e4329464b90f2192a328c8790ca1223643a888c84d71b8413544ab8dbe12aa072c04f01c903a602780e88e3b1b7438e415f80a2057a073c04f01cd038602780e081c7013c07140c3807a030a09fc03f027d1bee36d86fa8dff1b6c37f471b8dba1c6a38cc6dd0e311c5e36e87168e2b1b7438a428d80820a3214ac04105290a4602082908527010414944c580861312261c0430985132602184c8898f010c26344cb8086132a224c87b0891112e43d844a889b21ec226444f90f6113a37ec6db0df91c0636d8700912321d4448488f90ea223a445c8751115222643a8888a683013c9a0532f90da4cba98bc041262d3b8e3c28ee2a6031e2c98052a590f24a92930c05324c1469e02191a6a5334a643ab5355832247a48d248b7916e00529a9c0e1014e4d460548774a69f13cc36f84a70ff54d363fd812b268d4d2e3b682f705ea1fec9a4c5af0b6200ca9a3c76d0ed602bc92852e1a5c2100a9a2c02f004e14fa9a1c0270b6d468e0f281df013e030a4d2c86f0f4215cc44e91a313494d0607f857d26714cfe2bc933d894a13c299dc7e10fd2217a99cc0a901c54cde178848306d943a636e82af21d14cd640a873910bd4cce3be8273060d4cc61d084850c092f86344867b17c14cbe438886f1afd4abe41987ab0dba1ccc957486990d201542ff532d8dc21db4148832ea657147c2b9531f88424c7a8c9d19322221b9c8c253298842055420346f9902a470c37c5327906618043f18862a64b1e8c3cd8c4c90d320cc2ff8601094e13c2433c8670fba21a2991c53901b602ba990c17d02f6218a98fc41f011d4c7668784d519ed4c6e41a8743083e218298cd0ab1fc60eec861531780ee008c14850759f1240b40fe9074a62b41e481881fd1f194c4e41a842102a21012988c16d24514c3e3f185e910c54c1636989d112aa1bac1df871f081a) (q (ReplayFast.packedGroup 6 0x145426555258e622192a91c4d52329548643b883b2989547e1718430aa3b061ca8dc10904b154661cf813b07b9466641a841d2331545e0c1861caa2b06a4a89c5ad27a50a2e3c8828aaa23048c0be815f0bd20fdc428550f8926057a60fd50f183e196c610550f8cae1994611550d8e8601c4047412382460494428c85710a21feaa85c341053554261dd8274a8ab13cc277920f28a9541e09281230ff50aae17782ab0f660da2a82c17d0be6057aa81c3a705ea113aa80c13129ff103ca7ec96511e9538e27d849b0266538c25c54fb8e0e0a72a7cc8f9123a051414d81e729ef0cdc07054f5a962232aa79c7bf0f761dd2a78c3d3027d53be40e8700a9db265448154eb825a0eec2de83df18f14176026804920b953363d788aa923f533448f54e9a9c604caa73c19f0c99539628784f4a9c725f447b54e1830e188a981c7670ed21d6406093030661537e27f88cea9bb0e64a414947908205744a38604a9b720fc3d982af0e2d53663af87730659535e3ca94d590362242204c5590ace1dd2200c4090fda1002a69c16f021e175c0a454d18bd61872a67c58101c9533648e829ca99703e4a3c54c9824e1feaa63c10f026553161cc87faa9871bc414854c18b0213d2a5fc06b00ce01b413a892711ea2384a5ec131001602d2a5dc3f307ce1feaa5cc6f3098d52de2ae84c2a96b044409954b393f623eca58c765026552be31488fca95b09e4a55c29f2953247448f54a7924e23d2a52c25d053d528e97988e4a94333443338d16a93f04c4a2b8146a93b020c2d0549b874a00caa4cc7e50809525e4598d16a92b33744588ce0a92717ac27a87330c4523f608a8197028e23f44835491812a02d40cb890511b1523e04e80f901c552363fb87e9080d522e29b86a70ca552261688290a90f49bca2a548585a60a3aa41c83508055206083898ca8ff07c40b29471022a239c47e814693e3010c4f8547d8de6132aa3dcc6b182611546515479813a030a06bc0d501ae125a6adc6650cb6356aa3bd1df13f951d608a8144a8e706041e88426a8e3025c067546f91fa05127f3c037007600e47f3546d856e0a82a35cee71cf21c1c77d5469919a260c3965467a6921802a32c12b00650d161728344a8c7097413a546186320a3aa2fc35501fa0e32a23c47905ca084c486843487270baca2387e5089d09be1c9826f0781512e1d0944aa8bb16942e2545b8f620ab438e54598262515e3b288faa8ab1ec43ba54538f462272a28c1fd1f0d513e1789412a71720249c5543b8742121ca1d943ca82b1deca0a544d91be23caa25c48305e21142a24c5230aa126f646889bd0c29511e3ca84691115508e41a9422a88b0e842419410a8870abc20554418242057aa08c2f128224e6a9c3c41d270d50fe1758467089150f641d8487114950ee3b48450a8730b948d254378f2a222a9dfc609277d508e40b9422a3cf1e8c8f354358f6220f42768714a86709cc40786eaa86320cc42f542f8fa62272a16c45713f94e1e1cc9386a857206c4454a0390761edc50154299026218aa13c3a30561509623c82e51419508e20e8862a8430e6420e83daa83f0b9c198541d81e602e2a0dc191086d506613983bea80b121c1d0883b280a2292a0bc5a70c65505625b86eca827118c90d53f788c64fda2bbc5270f4a15daa08c1c508a1503e29192a8a81b49bc3ba540ba696113aa04c83d0ff5501e40e91c6a7f3202c3c093f8a80b1da4a01c451038a1122a00c09d00654ffe418871c8bbb18342ee53fd8efe4e32145c28b0df54fee41e8716a7f3116c44153f78736112a932c7a524c94fd617b844ca7e7032c3d28344a0a307a40f69050a7e32354507529da53a094a9f7c08d011218929f6c0cb0f4a4caa93bc5a524ed4fae3b98330a7d3149c06587a50ae54f9e8f48432a7cb14b435a53e3830e1894043825886fb48841be53e187360f729d0c46727414f7e83081f11f810c961928774a75716949d553dd8eca232a9edc2e3072210da9ecc79508e622429ebc7b90ee94f561758448a7a714c43368650a7a30e6c3fd53cf814e03a29e6c2eb24354f2e0c2808ea7931fec9e3c4a309854f1641b87af11454f0e4088a00a78313342ed53bf8e3e217a9dec8c50c654eee0d491a0a773099414653b781fe0db29dac49f09dd4ece0f485dca7631dec305880d0b4a198c9d7c4b70b82152c4cd89aca75b20042d4860d274d4eae30685da8e7b1e3440c88888df31cf437c53a9918a1f6a9c0c78d27014e9e25b9390a74b029407053a3831218929d0c2eb089d278e231844e93bb149c2d489dd13c6497495b89b90c7215dc0fe85e2a73f2334499829aa73b176c4f789c2a7370bc4224497388fa25cc3a7539984e648fa9cbc8cd272b25441bd53938e424b0e3bd92c2a2af21344249156a32346448a853918cba4c144e9538f943a49744e9538da45e220a9c5c7811105467e25b860b0b4a20348cf509ba106212c84d5389917223929c3c81707b94e160a4938391f223029c0c819238d4dfe3c98888a6fb0294953537b814a038a9bcc82f11454dde38f860910cd27ae32c852313d54d6632c9358a6eb0e4421c53738dd24dc62e0936f935e275a9b6c7930cd622229b5c0ff01cd4d5e293935723514da64d189c4a6cf1e4c44553658f6a49a28c8c84b23214d8e33893618f26223a9afc79326bb) (ReplayFast.packedGroup 6 0x13ca094c12929915abe04996aead2b0d04b4a56af81da02dab56c3a502555aae3c786faad530c4c3ba56a7821a0522b52c25d05355a8e286808ead43215442d811cab4708ecad1569f8a161604277569d8b1e08a4a47569b932a01bab4cc5852d2f03fc07156958e0e0a82a68c50d030e5342b0ec3bb2c395a4e47a896508250cd628d810086570cac3b08334ad23024c03392f30eca02dc2588132ad1f0524b46d4ed09b55a2e41f8744ab6b16f424d94d32b6a12f2080c18702015a2628d8624ab93143c27955bdab92181aab9c28d2ae60a42a58c18910ba146c31049bbab7a094a30ac615296226eab43c1312446094ab42c49f0a12130ab41c5610b415a060c3967f8a261872b3ec095016d59ee41c86ab2c7159e616d808eacef059c1638145082a59d64b28900abdf058caf756738d6a1adc3da96719076229210cc219288159be04980ed019d59b639c87850f8959aea83815eabdf04cc47688f92bdd4a6e129929b082959a61fb83fd0ff5599e28684eeaccb046411c815e87db0fb41f187faacc70b548f84a5194a2293c047566185b6109ab2fc5170c45537e02694deacbb205c1cd85ecacb7005c00f808e87ab0f541e287faac9308c4b2454bda5e652f2b2cc549016d595e04180870c49595602481e92539594e28b81090b41594625084c4ac9f145c2bf85eb09dd0f5e16d8744878f04fc1e383d70ff559360fa95b6ac971ec438b5645820a1584b22802b0942030c18994f2814702840518774ac9317bca3c56478a2e05f42f7861cac8b1bcc26254b98a2a52e2b21c341019955ae164956aac83021404680c30056130aa38c1fd28e153d601b94f4ac7f126c38384d8ac7b08cc9d2547982fa5102080c03d0202023a2b3c56728f158ee2be85870ee958e63da88aaa6cb1aac9b254d788de535a693c4a30991347eb1c8d270cca199c68f56398cb6349a2c8c673038a47922c5c58b0b221dd2b1bc34d06b21dd2b1ac1110b7e538ab19c231288158c62eb81468ab304142ac80a3018558be08883bb026158b6041808b0f121682b15c2b9081d58a628787112679589e3789224ac4b05f42f7815eac47012c27f8707119a5886499829eac3f17dc092815eac3b0afc207561b89ea13dc0439619805603928eec08723b9585e15a825d04f1585616d82d30df5584e0b1810f040252cab08c5a12c1f1e242b5560d814e0d3407251e38216478ab05c03b0a022342a5bc511296d582604b80ccac0f206c40c8290ac0b1e543f084731115580e6ef87071bd958062eb8e14abff3bec3628f04abfb0294928547f81de51faafbc76d2bed57ee20e8e1eabf30144029948cabab575472a8e9f077a378aafbc3332bb60cc2afacddb02de3912af9c3b902da04c2af8c1632bdf043c0a255ed8fd21fdc1138221081557ae28b8624abd30ef4a3155e782e605ac6f755e591e604caaf1c0f9013a0382af0c041007a0ccaaefc0f32bbb025405a55db8db61b84a4455d983061892aebc3bd18f15756aea8de7076e3772aeac3b907763962ae9c03b00723972ae8c8cf11962374a5ec7652979573e1e98e1eab9b012c0238dbaab970274072559b8a1a566aae4c1890a1a1892ae3c8ff028d57166f685d71bad570e4e5896f086d57060428083084d3496045808d084d348e3148e0c9a43349469187211a4156fe62f8c65096e316aadec91311f20512ac6c6db0dba0b6c3a2808b084d387e36d86e12b19376670f8e1907763762addc58109e156e63738e40ab6f05940a355b5930e23faad9c189084d56c607b92f4ab5f01340248e089aa71b6c36e8d530e423542ad6c7e90fea1b7436f86030c0215fc27855ab8b7e31e2ad4d5a91092212c75255a99d5a213477d55a78db61b8416a8290a6e71dec25b9372ab4b39042de8e44ab471614a4755a19bb61b3c6f7559f8cee16a4319559d8db61b7c263519b80f60214082810b2335566e36e86df0bd613caaccc38905b61f12ac1c03f2b05565e7348df707763ab2acac511098d564e9128368ab2304142d0558f8fd21fdc36e86e1011206241588406a5cf1fa43f092e6ab1b0b4c148558b9c7238cc1dd8ddaab133bb477c85d71c21561e1c187c4ab0b0b2c15855838236027c92855818fc22222abfc9c9256210caabec4d51de155ee40c8890aaf3069c0d18032aaef1ed435891968517207414552978a1e4a5aabac7590ec20db2ab9c791238d55c60be85f30a1a188294bc2cf252d2dee42786e716f555be24f84c6aadb1d94098522b82ee48aaab5c261051955a61d382f50891559e38082d5238d55963cb83329e7b3cf488182ff226d558e0d4866d234155863e087bd0ee9557e028804f0495556e0d792592ab55576aac844eaab706bcaac8450a4b31fe492c55598ee60bd417b8f3eaaaf12dca9755558a62192aaa9c2d3052955460168290aa9f4b548f982cb2a7150ae474890888cb1e1c232942aa7fb20d4202535ba6b619849fe4df58daa37d2aa6c8132541552e0bc815eaa931fe431d8647233a11423ccc7991149551e409936ca4b3194c29e9258aa8b191c8d05543895a1ba2aa0c2d1071954fe356815d0bfd54f607a8377016a4bcc4a5553b873e04741f0553982160e32a9bc3a1089154d63d49268aa67272c46b55319dbe2712a97c6e92a5b152ca95c99d13ad470e2658515238554a616a8294aa4f)))) (q (q (ReplayFast.packedGroup 6 0x5f2e2479244af9316f486f57c78efa1ba294ac247048a034c94a57c5aa5651223edc5c1135e1f6abe1c57508695f062d687faaf7f1e7446454498cba5122bdec48f291d5eee3aa8434af731ee429b8774af6f20fc1578406af6b5c84bc357b3a99607723a8c75114015ec64168a00aeab0e74baa57af823604fa21cc8731386272450092b10ea610e2bd6c51309855e1e32e9786a06b064490249dd89aa27746fa46378a4e18da7c8d0e71f22082c81a575585d25d52bd5d48f03c15ea6020803d06555e960d8811b03c953be3db8491232d1beea7797a50df55e9e25197a48bbb209c2ee57a58a2a130abd1c02f03615e8609481b0a3eb1e248fa57838cba5e0abcfc83d1ded5e76044808307195e6e28f8550a4bb040c061493fa7e65e3492e893eaf331e0c4e5502d85ae0e327c4cf89041640b2bcbd02f04163e2abcacf852052082c86557939f1a40c410590e2af235e4482781f91eb95e460fa81f11f595cceb9990c3204e082c7c15733ae6641140fc8f5aaf1f0ef487b53cd9f923f8c1058f4a9e373ca4784820b1e35118623093ccaf1b169c34985270c715e2e0fc8f58af130bc42265559aab2496422745698fd6194a2adc55b0ad21dd2bc1c80d096e5e0cbc3c5a72f0d284676f899b14215e1e2918636af0b23544e85783aa621bb2250c4a109915dce1418032a737120c9cd576daeda5dcc261576589125d92bc0c183027d5dfe02a84eb00655df61d0924526625dee16682b0aef305f40af5443907e510abbbc5a70c6d12a625485b6aeeb0da495383708e1f55ac38786faaee75db404685152ee5498e93182b0aee70a3437d577190e2169c435576faab24964228576d8e02559c14649e193c21c2abb5c3a1090a1142bb4c2f109121142bb3c17b02bd5d96178921aaabb06bcaae57638232057abb0c2ef055209aa904d4db0766143c96092090ca11bae3bc88070dd55d7ebac95790c9a193c2da975d8a7a00cabadc2ad04d55d662d9853b0c955d5e29880c10f2e15aabaac27f04d55d4e1cd93a0aea30b943cf95c2ae9f1e1c92987dd1115570e43995c2ae9b50f43b496eeae971eb417383830f160da4912832cae930baca9b434386864b52ba3c2e70f161dd2ba2c3b329b65d0e28784eea4f31e2c29b9278aacb0e8422754898f2e5594a448330ae83067c329551f87221154a8f573f901e25bc4b68edf12b21bac42583beacab0594b2a550d8e825432a43c6dd290d502e43d940a8e131b5438456458a2e5912b48c16b2d2118560b78614ac470aecb1143c783020f1ab9ec50b0c3954060b6950093bb1a4c4ee534b90f64d2a9a7c055269d153e291854ea36321cc8d8565d90f65972b4ac2bb2d2956d627e95b4aa8b18ecaa253a78a2216824b9c69512e54e462d39390a32320349d35157a2ae4642775c2c91dd55cbe3c3972eae3305a4b8c52e580a24b92b17c16d2c5d58fe281963eac6305a4b1855e9856a57a2accc78b2b315cee0b58132a9f70aeca7d5509857e54229f6c68727d9097e36c825eae231614b88547d8a1e51f225cc2d509715b7e23896dea9870b54a61456781f2159ab32c1772cc9518e15a9462a3371d6c8cd55f78eb657daac7c17d2b1d53c60c094f0a9bb1074a6e4df58f3a37d21c9c4690725516e41f945aa8c30b44a3049fb82c627ea4fcc83913f127de16589f6ae7320ec502571781f25c5ab06c0fd2c1955be284956eab9703e4ae55577892655dab9bc5132b39533641b94cca76b14249da533f8a164cfa315c75d0c551c36284870ca427010490957358f72037c1b8573383e207d47d156ef890e54da1cfc39f2ddd5cc692b890f0342113a933c0c10db614c490a856b0eea068c0d384c124cd507e1c1941ea7d31a4c9f4572f88e6223ab96c82f25215cae12b8255011d5ca609d83e0ae4f14c4336864eae4b1ce477187a72e475a1438a57218aea10dab8fc83f0e394b2e16b92caae3b131401580c2ae370b4414656ab89865aac26357198bae04540a45717813a523c3dc80e0ae2b08b4b8987b927495c4e116937aae2308ec9b55407851a501c147570f85761b9cb86c25d04ed5c2e40a86faae1303f4072960d26a15c1e179836326a151f638884f0846b03fc2c2823526f525fe28a947c89731bcc1484009807625fc467800909715c1607e93a4ae071da43b98594ae0308dc45254938afe524ab7fc1eb2c115bf63ac876906595bee25084c2adf3253c48c56f79066181ab7ac0ff01c95ae608296b8a3c70b648f156f3815a02ac3ba56f18ac25a12b77c39d00655bb608585a0a96f127ca5b56eb8b0a5ba607f85a0adcf1eac29696e58f121dd2972c17925c95b8e41c9252a7a321ec9e856e18f6e125445256df8ce25352b6ed3a124065b6e0d281a124a15b66b1b96d781fa46bab6ac51f0a955b4e3f187eb10c55b462ff8833140e17f2b67c6df0dba1fd43f485fd06df142c278436786de1da41b347cd8f9e1f343ab53f7890a4fdab66c73129b555ee3c6957aad97193c32885ad0d754e6e1d0939aad9303ec9bd56c78b5a1a8432556c585da02bab61c7eb0fc6217a8cac4d50e424652b60c6a3258d5afe35488a6abdf043caf754c782c6531ab5ec7850df535463738d50ad77213c1dd8c82ad73158406156b78112021412c56b5932624cc15056b38ac2130ab58c089011a1872a64c4ef2c96) (q (ReplayFast.packedGroup 6 0x12e2c7cd8f912d94e3e9c7889ca4ab646c34892548e331e9c38c592385ce1eb41c18368a7bb1eb41b54135a7ba04d2c90c67b26b1247e12e891f04f1647ec6c8ce6b23b13b4303591b8f421a4444e59158f466452c8cc2e706d5645e3af87670f890c2e185831b0ee964563d08c48b227046cbc044e58e6a20f43d384e50e2964463d097988fb71b4c25b87dab21f02f40cd81e0b21b032c34e8fb2b11b6234934590b85d60e32c84c7850df7207437d59078a6e192ac82c2e52559502636e9408b2071e9c41e872f0e295f561cd97d4b1ef0084c7b45698d4a14dc2b4985eb2031e2c3e258ff8a325642956c431255a220ac62c7a7318963f63b3836ab1f70ba425c58f992b20efac77c78931dd619e3369866b1ef01d409f58f585ae485ac79c4e7095563c6028804f04811c3e3ee870eb1df010c01e856a8e331e143978718b1db189430154098b5a5022c3cc5310cd661e43f1864ab1d71f74929581185a65bf4acc4719b0221c62950c7dd254127864f089b6b1d3067c32758c58f0a6312c73c5190b4163960c593d2b1c70bc4226c46b033a1132bccc87305c6147cbcc58e18cde46fa9c9c8032725637e3be88d2b1bb484c20358dba5fa4ccac04c83f301161e63c99878a76711f4a8f5181896e46028efc69b27651d3623e98db2a3e1d348ef58db88fa1a6cc248a1d11394b6e46a92dab11311acc4458d98efa5cfaa6ac47129a9635e337873ca5ef171497b8630b1ab1dcc1b6573f87221154a8f82732e7d634643798d0b1a71e1cc6358d18daa1e6ca9958cf8f0e223ac66d1d313a1632e337888d903611c444658c9832221cca12843912da1d4431c58c7903611c4445574d88d65d327d2c1f91f49631639787c4b09f21e43368ef5309e3efac61c7ad10f21e24c1f49ed88b227b49c557ed8a4e5fb2c60c8a5114e1ed435a58bfa37e06e48de58bd8ed20cc2c5dc66d2aa962e63c5832eb16f0aa420158b58ff2526c29d8652aebb5d64bae864ab167069c29e8652b1630aa4bba58af8f160cc2bdfc6d52f7d1c2e3cd870aab7b56f43004283903a0a0c1ef56c78a625b1ac56d22b03b55d5e3369756b1570444a8058a9a3a6506aba8c6d52ea1629e07d80e2a87311e4a1c58a583524e82c51c66f2e5d628642085ad02ba1a8c300589f8d4253baa4dc3a329351cee3c882e70f5a0e0c3e283310e765642c4ec19f312511be40d879508de222ac4dc7730a7614f4af08032b11b1d9cc4658998d4254d2c4bc1af3125193e29b864eb12b1e1c444464f8d4e193ac49c6a3243d27b695689ecb12319bcc4546fbaee61bea8d5d1b90ea646aac47c64b038a194ac44c66f111a1f8c3f29888b11b16b43508652b1175b1c3b39268b11306a4337844f0ee61942bb1c041007e0f82b1cc6a52c715c8e0bb976285131e9cb91428385120a0c15851cf891e473ab91c72f2e46471ac43c0df06cd6216247974ab1071dec25b8523252219d4c40c9d3138a266c2a5587f918a274ac3ec66b26c161ee3489328b0f319ac448587788d6187ac24c87323726122be6d2a52f9a1942c3ac83f1ded61ce0d49726a3ef21e43d691f6a4ab495498758718492091405280e4a50f1eb494353f7833a4fdaba3c7ad2e8d61be28785feb0db1f8c303586b8c0217fc2d784f0b0d3572c121586781820782c32c2cb0719618e36a85272f7d618643b87b723ed617e35292aab0bb20ecb5fc4932d7d5b7e3c996deb0b7118cab1585990364db2c2bc47724a561562ce84c6b0a713548c458518fc2222ac27d3cf23e949a63509268b09b124cb38584b9076124c92958498ea621aac23c19d28956116236983ab0871aa4c20c19f2e4d60fe298866d27a64a94be6c5b30b6a5f343ba583d8aea505ac1dc38305ce4a028cbc51109951abe24986af232d608625b9820a8b3043c0b19458a7074e0c0a3583989264912234c3a1090e11a49ea583788d64e6ac1ac18704b160ce17596eeb053195cc145831873204f420d83dcb05f1ebc38a582d8a26132ac15c7a523b7476cb6a52dd9172058c96e470190321e3438057738086010438046fbaee61beac14c6792651609e3db84951155609633e91918b4e46429d1cd25274532ce25b8cb28bbb16942ee582384c20cbac10ca1313561702c0fc181027d607636a879d0a4e272ac0dc15b0b6204aac0cc72f29b54b7e42092deb02f1fa41d084852ed606b446181ab24a16056420934ab02705ec92d5811ad0a471ac07c6690cbe34bac06c76b0ff5602e419881707364d2c4f158098f621c52c03c39f0ff5601640b8399083a46641ef813d2ec5600e2d297b0a4135d1490497588ea71d4c3eb8430aec300a41d197610552098c3b385372ee9174e2e98a00b00320d440b841d10c95ffe37384baaffb00f401f81dcaff7197ca0b57778cbe5dda4f1c39b13c55fe63f18650afef12dcb6a57f5835e5daabf9c39b2ed15fc64188714a89312dca2457ef83fa3f0abf6c7a513955fae02980550e395fa63b9832eafcf0a6c49888feafcb197cbf057e3811a0ac2bf0c693265118de2d38636afbf098420357dd84c20ac2bedc7910df95f660888130a8b351640a257d7806e00ec2e457d5903a502abe9c47729995f460c8978caf631b54bd857cf87465d82be6c2f305de00ca9b7d36f0dd951262e49449025a02c40ed5421902e5082a21c48f2885) (ReplayFast.packedGroup 6 0x21e4be045298286010401f83de891706744f141438286189ccdd85cd335266dc2459999103a206c3ee99ad0cee4eb4667929109a7165c35a4143903666b468099ad0286666440d87dd30be337a0a1c48b1166050a1a2cff90b7e456a10acf8b041240ba0a1c1433332206cb9c8ca2828766ec2e699a90ada66643ee881b336e122c40e88270c1a169433f919524a64a4435a87a908ee205c30d88730fc2280c5dc8afd15f22bec57b8c431a1e032c3d282e5326e66bc8fa93cf02860dcc1a2894113de1f0c9e041438f120b943d280cb33321ea423b848b337619fccdb88730c1a1694413881d0da61ff43f287dd07561f147cd87370e6a167c047816108363e7c161840f12ba085414b83fb0e220d1c7b18fb9128225140a184d314024adc1ca85290ae5085638e8407099a050410a51958f3a4652cd4d84b3331248e36999a8800f0af41bb894d1246233c0038274b37f0974a559462a84b21cca1259bb891622cccdd4725896a1c9437459bd99e24d9466b59bbb376666440d99bd313233dacdec81b1a0166eeccc848b103622cc50199bd090e124c6218ca3177266d4cdd59bdb1d66662cddccdf26ca33dacdbc48b116666dacdcc19128361f6431946398b52064431c54258d26064429397ed12de2714cdc9424b36b1a1ccda59b7903633b2c9bc6d30ef664dc99559b588f2064429399b712de2714cda59b98fb218e2cdbc9a327d166d631c87d92579664e22c8c14afc3032cbf086933325627e3bd92c30cc6627aa0fc78b283d66ce13182f8addb5bb43e253ab904e4eaacccd9ad3332206c68b59b181fa0d44c3256c984365b226a1c6871a8566becd6881b199d66b6459848ab143628491c850d1435667e18480f5060d6666458848ab30b45e40fb8fc28917667c457848ab13f54acbfb45298a5222daa2ec60b28b960ae23c8434afcb14c433696c08917205c2458d14ad7f19f4cc24a058d2666aa245c8170fba122c50296bf176d281640b999f19d619942459999140a20743bc886d0da61f8cbf286a1313e62ec620982b19995f9640b999f3332122c67581e70cca15b43d4881d0c3633d43058a031882032cc2797e48917122c40b8cfeb333122c40b8cff102e1f74c2f8cdcafcb4ec4666448bb332205cccf881d0ef221b436987dd19d6122cc1489c524a65b842468c412fda3282245c7dd102e2074369999f0ef2196cccc8ceb0ffa2edc34997e533562714cc289a324a63334cd68ca109164fa462059ad90da1164bf68c11308a3102bf6c2e52fd96666cd799ad102e1f74ccc8bb6b35f205c66e59adb35a205c9b28cdcb35b66b440b867d03ce667c32d8627103a1f7494886b5330a165c66659ad902e33aa502c817140a3282cd5d30d0cbe4e3221cc4390c7166a625b877b0cc6476a502c7dd1409669e33199a0b34b195ca0b59a18b4a6682cd1c19f27a5479e41591e68b93169c25b865d0b91668630585c0a85f21bc3d0851f139625bc510942f08616206291865d0ef612dcc40599f902e206c689599d924a258a4f0c9e10bc5277641689dcb33719a49618e951105666635892aab3170444b43c16b2d0d51262d39448903b205c40e998b1a0d46c693f91d32361665e3d691f4b32b14dc3295993938a268c2bb470b809a012c385599189ce181acc7c789250d662e459998ab31b17bc30d598b903a206c6845989af3a4ae2cc3c815330d4ec628f93b0b30f1ea441792b4b30b274c4e2899b0a4612dc3bd854ab307274ca989414b30319b48df597f8a1a13cacbec5370d4a192a95ac7850e7259b499a86f9256a2182971c78b25c55e86b7997a0b2f75134a635979804e057acbbc121014a06c2b3cc5192cf165d629b9938b2e71aa4b96535d90264d72cb8c6b1257565be33f856d0a82182c331918d32db4774ca3596b833e522acb3c493115154fe133840689c3057442086ad0f72037c24791cf04920424cb382a9054a65a4a33953f0c0202ac27087f906da27d42025969830e145c0475967891e1ab44a386052e6a139c179949a819b024c06656d781fa5b5c3d580e6b2cb1e1ccb1c8131111658642d85e90ff5588e12e9622826b05bc0888134b2bf00ac014976caf8b4b0c25b97c4b2bb169c2e0595b90e227ac2d493a8b2b304fc0ed490f8f125da43fb890f250d655e0d491bca7af0bc49eb59558b521a2c98759538d164d6aca8c5231395653e924956b0e2d653622b8c6cb0230e24c08491f856a247ac31c87130c54a1e43d9286afff140cbff57b990f25ee28fac87923e9505640694148e1720a438558178eda605a961c80d25855d6e1d1975aa8671df4a1954eb881a53aa4eac77d286609cc4ea4c4d8f121f12625cc4b189a1354624594b8ef65fdaca4c2b30539651e28b85a0a6db4db40cf87e327a56516065984eb2871df491e594198c6610c5ce4c2788aa309ac9fcd030cbe197468b96df19a160be1a79864a78320dc9e2982f0cea4f022efc04d0092177ac9ec665199d5dce3c69772b27719acb63593981be475a8edc51f23b564de28f9298b05712dc28f82e5305564d60cf8242a93f043ca4f5933a37264c61728430b0cf067cc33591d907a6472c97c67b19c964b633d8cd6b25719bcc4e5929893e1312ac3c78b0f5a561ac93c5110985308660c86631841305e32d8667182d5be6b7c8252a81b1eaca06592584c2))) (q (ReplayFast.packedGroup 6 0x57e4d1387e90eda1fdc36d86dd0fc2118cd1d845134820e34a2f808702064d1c08c815b2b2e1d1430e8862b4830b649159597ab2e31b2d1dd5f90fd21fdc21f96db080601ecc3258ef88a657e4d13876b0eda1b6c241944b28265114b6d98ef17262a8c5c08b1710161de4ccd8b46aa6f08bc36e86e1348268ec16582b1070654dcd2381b72895691e3fb87e108ea07241ef5537b48268ec36e86e105960ac41c19a2d07f605e4083822f2bf2689c3b687f70fc20f6ca9b8b01011e345c4ab8ec91d3e67a428d8ebd109a3452d1dda41345a05e43f487f73476100ad21d6db089d6906afc87e90fee0424d219a41080e680e0bc9a02b4831d6c3b187c50a321fa436d86dd0fc26904167818710c61d12d21d5f93485691672c8e8905fe367ad21c7e90fee1014201817934831d8c36d875b0dba1f1428c8109059e54343a25a339d26399417f8da89d433a1472a82ff1b3537a615f82c31ca5104672d8ea1077637a2117c0412bf21fa43b1876b0fee1b6c3ad86e1082268b4168828f07064984201822f02ba5b7424b59a98a4e66a2208c411346e0b54cff5221a64268b2208c6eb24421042375c7e90fc2218a208da27082257e43f487e110c209b436d86e12b4e1f0c4a08d0b1a2e1de440386eb1316284cd1984530d9a220ad19c5170fee1f841ee81833481104642180412bf21b6c3708e4f1c72569c3e1874312820eac71b82fb05861044d21833724c25232d13c7e90fc21c7cd198861292d488602085172bf21fa43fb8109030e023c1649a270805104671c8e37082248841bc5a438a2e05f4972808f1c7238dc075837d08216906020876d0eb60cc41428105011d0b7615282dcb47f1db43ad832d18da4be697c8c14898b158426252d38db61b8402082d125a60a3ad1ec6dd0dbe17cc2795a3b820e680a117c6dd0dc227dcd1695f90fd21fdc36d87e12bb6681ca3083dd02325c8cb32822f268d68e672886e71ce9682eafc87e90fee0e0c1c4831d24c2682c2015a378ec61d6c3e25a338e3e1d8c3ad9a330f894be622d92f8a39b2c14580841d18da57ec3bc840d0eda1d6c50a899b078630548cd832f263e02c42cc859d19c252848e68cd08787284c4ac8a151dbe201c3bc845b04e6398437683c30b7a33bad10c65534266882d19da33292d68d668887211a2968ce3ad8b05346301c4d175411a82211d2d17d2e702164c7ad16c7e90fee1b74370840513ee5232d15c239092d56e6adc8e32b453071c0d99346b44f680c2035a0b8fd21db43fb875b065e68941c18389080e125cd05815704724d1ad12c76d0eb60cbc1c1838924c161463ad9850b4470eeca805a218cb6199c69759998ed61d6cccc5a138dc21b7cd095a1f8ec61dac3fb875b2db96866d0c8c6cb43b37842de8e8cb4371d6c3f081cd039e2242d0cc2731cd1685e1679260b42b1fa43fa87f70fde1f84111821d2699684eabc92a4b42306e42275a0fab3a3b92d06c6771a05682e3f487f70dba1b841588403045e125ad04c7e90fee0d541a88402b40f1b6c3708317340b0b441475a0384460962bd8d7b112d90efe1c8880f05c609cc9998969077d680673286e71db95616ac28402abfb0484afe510187720eec88059ff8a3263e2cfec7610ed21f12cf5c0f32efb05ac12953378f5a4cda944d28933d65df2a4bd4971a2622bc68a54979162525abb5c2f7035a5daacfdc5230a4e3302cfcc10720594b3628b92ccb3ef142c04759f5a15242e417f8f26b3e722bc6805331915e33b2944c485236612149449331059a0e840ce976908a267cc3b0954eb3e75da440e82b0b3e300c415684f0b3df216c2f659ed833a5daacf5c19d00fa01ec01e801b00860204998848525120b341d0815d2ed2112c22882b133d61dcc9fb81d1084e4abcb0859eb80f6005ccec99eaaefb4cc42429289059a21041d088c302ba4fdc0ce8d252b825da4228977d2e560bdccf5c0e50481277e50589df1be967a63a08743011d55562d69554b3cf20e42d699dcb38f14dcce359e58f5e20dcbf5537f90264dfacf1d9c532716786873870721b95fc639997f0b3bf4b140628572acc70104b31577d82ba1ab4242976b103a0bdcbbe93493239677602880550c0d4e269c480ceb3b721041d187faa81301542d688790ff6502436f9251010213c2567cacf15a6023acecc6ad04895a8e02a96a2b3af1e5444859d58cc6652ace9c80d0cc61f6a976c2c325d908463678210a2bb45747fd85bd22c9674650f8959144224ec76f877d05c60e4422a880f04e650cc18383bf333e0f043768503058a4c42ce7c5a92f615eeebdd91eab39b49fc3ea930eb1c71224c71422f880608bc20359cb8c0a5dd29fac0e1274a4fd2ce4c1eb1f65671e3da8594b38b142c27959c38722202c95659c190561a6c44e5807828621e43b5853d300d603643c980d0ca566ee414889cb36f1fac32388a2b35f4a9443c864d0ca214dc29d853d0d76526c41d87fab35b0ab4b8f53c38b4e4f0acd4c6930c69666605e856a8f9b1f34c8d582b8faa1f1c3e787d72381154e172982a8a9b154c3a4854cb1f31b7436d8744b1bf285476f9432af83474415853c18ef6201c3308882a32b1b4c43982e331bd456e369877b0a3e234a7dcc391285a115c40598f892830b54147481d874e0bd4228481b8a5e663a1c9c19d0725205e04f80328e6b) (q (ReplayFast.packedGroup 6 0x69466f5816d0572397412e83bb05362474d27c95d081d69261d595db1cba0eecd2756ddb492210cb6e851b109a3b6ad27c3b71bd607247595a4d84424ae2d25c1cd1d6569264258ee4b48f103414b81412919690eae78e1f1bd60eac0b58130b4834d3c76c5a3f83364942d1dcee1346b22acd18c897045d68be67d827318155be607b96f906ed68ae606872325e968a607780f71b79689e01f9a28b44b22c46835a21859e67fad0fda1f03d207ac6d952d18eb60424a8641ab8356014c3b1876d09124b440d5c7f70355687e6fd81fd1b6d687601f86e10dbe029408d8032b4330254a9e53e7832219f432d93e69c1f0b8c9564cbfa3a648fa648c8e31226094a613ce0f197e309c6485a179bfe38543838e08b41f1b3c76d5603ac0637dad05da0b1c8548b617f922cb41738d43838e4eb40b140c2828edab3371b7436f84f30d3e13c2c9fced90dce397ac66cda31b4e16f46c641ab83565da2ad2d5a51bb506b6adc8e4e835706ac0d69250a8e72034a3952f9b43a3a428e6c76d0fee690a77cc237089d39e63678ef89bd3089c4c64b87970e38da5c9ce790d9e38d21e1c93d061108be11787e90ec61d6c1e18b0516022e4c3e29a2f26592e4e1179605182a2c0458286db1a161b841e187e126360a3c3a08b931bd2107498f885d18da041408482730a521b3c7304de9845e0f0c5c987412b3a581460a8aff16062c0458286db1a161b843f0931b051e210c3f4886325f247340be92e518da67a413980eb0b3e397472a8e3319a212cc6f4924aa5f31d6c11787e10fd21c7cb028c150db6342c44587f7080a523423b9a1709063294910847118d94886a1998cd2a3d2e4e1e187410e3e1b6c685822f2c0a30543be8b01160a1f843ad888b08a61fa45c98c6d25f267a498f9220ae7f0b6ccff56dd85b263e2acbc75b0fc2222c0ec8888aafb1b6c3709a04a8cb38dc17e8e3c878708bcb0286db1a2a342c1e19a37182a1df43f487f70eb61f84cff888b05b60b3c2018477239a31b4b9f92ff88d632928e6c22f17271d6cc6343c382160f0c36e86db1a1668d41179605182a2c0458287f70eb61f845c9888b340e145c73492cb2bb209cc1ef8c6c97270f0c36e86db1a1668d477d8d150c2633ba1e1c2d933fd08be1178b9305b667fc1e184531a2e1b6c685877916022c145c9822f344e107421099e910ba31b497c919b0b3e4734a328c14a5f30dcc1c58387182a3114139943305c24bfa1e1cb011a2e2c1436d8d0b172608bca4b95fb083a1084cf48c6d07860e2c97c43c3845e525c20e8c6d172621745808b05084267a4afd8d170db6342c206876d0eb60cb42cf8c1507865196d1093f89727345c5c9822f344e1b6c6858c1528ca387cd0c5465a8ca08ba5c9c7630ed61fdc3ad8b0516025b741178b9328cb1074a4b4b93994a2c141179a270eda1d6c70f994d1d922e4c71881c128c92e4ed138ca5329a3b241178e1f160a1db43ad8b931c9e0734a324b93b44e565c6fb811103163b241178e1f0db6342c403877916022c1417d816b327e2eecabe8e15172657bc0a2958d333623ec6d792f3283955f658086dd1a222c14d13876b0eda1b8436f815d02ae33e401980bb015e036c27b957d19c164fe0f681e91dae0fac70a5597845e689c36d959707a2387c7348d0b18da09cc60a993f045e565cd1383d11c3e39a436d8d0b18da09cc60a8b05007e687ac9fc22f2b2e0f4470f876d0eb62c140e99465865e54dca325597b44e1db43fb8ec92b2e64fc0dd844f3413345cce7d94d1949383e707845b08b23162c9fda27045e387c7348ec90eda1d6cc9f5597b44e3b24117876d0eb60f4c68b8e692b2e64fe6d78333060a3052acbcb05007e1db43fb86e10dbe560c2278ca508b2305409d80bb00655636081831d038211d4a25902ca8e71de4ccd5465845e689c3f4876d0fee1d6c70f958d1a4a5194199832f344a0b5c92d838328e606240bd8df71df6102c70a849703ce57bc2de9a0ea8cb11d4a328d16aa6f1d6cd18546592ae3b225c3c6cf1d2129b69808a6c957b1084a8645299b2638dc17f8e32845f08bc2948abd2bf21fdc3f08b01170e0f7c23681d703a630546779a13327e68caa16cdf91b6a07c470b53c1859e0ac2970ce191c3a0bfc6c84b8798da2c0436d8d0b045e54dc2948abd2bf22e1c5c98475182a605cb6d8273177638cc6fe81e91c312e4e3fa876d0fee1d6c37086df065e074c05d81c128c92e1e6368d1710da1b6c685880716021b74688822f0a522af422995f90eda1d6c37086df170e0cbc060846703b202ec6688ca5342600cc1c88d0302b64f0467c99cf14252e1e6368b010db6342c11795370a522af4afc8475182a605cb6d82731776512c7198e1903d607bc6dc97111ccd2af63fb86db0fc20f6c6859a3f1a2d14a611795f90eda1fdc36d875b0fc268b429483db1a16345c5808c6d2baa04649288abd1cb209cc60a80bb06652af66368b010ec61dac3fb875b329a116c65296dd182914a6acb84670a512a2628d98f88a531fdc3f49597045e0c74d12840308ee0e0cd16876b0fea1b74d0584970a522e4c5518b8715122af4970815d10da202ca168391311e2d7c4b699cf16e1565ed16822f2bf21fa43fb87e12b2e11d429483df037a04ec0e99347341266c4d158402b1df0b2c9305597b1de4b24bce9a2d045e) (ReplayFast.packedGroup 6 0x1b6c370939f1b4600f404f94610382397475983bd036a39040b58131021a043c92880511c0d4e7e138829b25e6565c9cf8dc7012602d417d957d1cba0c1475995372b2e0a6c979939f1b8e024c05a82fb02160b5cabe8e5d071a0cdc3e18ee505825344cfb8765006e1d8c3b6816b0262043c7039a55119e234447388ff019a6934afd8370a73f565ca6887c31dca09c414d8765009e542c0528e5d05825634720816b297a04c417d810d021e494470392c934aa66c419b939f1ce9565e13880f301da39046e3958d830a086c95c54d184e20eac70f8e5d077a3acca6880f32a6f06dc72054d1821609c414d92f30fd21d8ca6880b50126371c11a8ee1114608bc44b8ecd29ef0d54b1e54d18756387c72e87c31dca0b04cfb803704e653440b081891db668144249468a9a30eac70f8e5d077a3acc16b87c304e63b94160827133ee00dc36d925b108606dc720816b29ee51a2138c29b25e6389ca688da32b1a3a3413887c32a6e3b92138c2711c820a6c9798e2729a2368cac68e8d030a04443b287630ed604c4031816f02c659f4aee8edb1c0e591c2a082fb0a2e594cd1e859533f2037c95c553785364bcc71394d11b46563474682711c8206143b6953700c605bc0b1967d2bba3b6c703854105f6594c1f783eb33f25cd495c558d81ea5214aee553784e239041d58e1f1cba56340c28e2729a2368ccfb829b25e600dc92d88432b2e03b46e3804f2c4a5814a9b5625830a66c4af692b8ab2f0b04aee827328d156361388e41030a389ca688da302220a6c3b292f30db6019c03595dd2d2a04c4a428eb31d1a681c16b87c31cba3b9413994f795ce6672138ce2729a2368c08899f705361d9497980370db605ac07995df348604c417d94851cba3a34139827105ae042c3e1838d1dca280c1179a2515ce210c210999d28d15346713811133ee0a6c3b295971c8205ac09883ab1c3e3974a68958d057a0b04d2d54d18dba1b7c27c806729a2534c7729a5509fe381ca7b8ed911fe13c4474856d0b0251c46e354d1820a00f476d9a0529a213f4772817b1db20b6c8f85597ab2e3a34b129a4b2d2b044414d876502620eac1de8e1f1cb958960c28105007a0a6c490816f02c63b6c703851723fa4b9473a82d31cba073475982fd2bd1565e01e811105361d9416b9597026205bc0b18edb1c0e145c97255978dc21b6ca308e5d077a692aac6ce2702220a6c3b28e4102d604c41d58e1f1cba0ef475996251d1a565cac656259c8205ac713803701ee233c47396251b8e5bfc19d833d1cea0fa47665625806e39040b580f71c4e00f409687f50fee1b8436f804f013a00cc09595a31dc207bc94e54858db61b8417d82ff290a3972afdda5107d6381aae9c3bd0261542e02782d705364bcc36d86e10082387c147946107560bec6d194bd2bba058c71395fd1c0d0a6e3b1876d11f60a6c16683ef07d269349308e071d9a57c41b6820d03fe696477054f79c0e1b7436f84f929a2534c77284ff1db213c4279857f0b0217347708dc7041627eaa69c2db10ba67faa68c4f90fd21fdc3f786dd0fc23b6c27e95ad348113461108258853739d43f4876309a20fac766829b3475163e11693a485370fac766892d0db61b7414d806902d605bc7208edb29a20894b128ed9004e163c772885d0a360f5a2c7d6950e0e371c15080fb29ed0a6e1f58ecd125a00dc36d86e129a66974ae98ee534aa692414d825d1cba010470f82d3051e0f3c2308eb30b1e371c07880ed34bd163e02886dd0dbe57f4713842b193e1c1c76c858f0bf613da14dd50b053e0a6c6e38707066e08ec073858f1db1574ea6983eb1d9a05ec025892d05b657ec72e825d2a160a6c6e38337067208ec0708e8d002e0274b2d8da309f2574c46555fb85b657eccff5a5f9b4651847465a5d856e0aecd2dce8d0f863b92a69c17b00a2021ca6982b5056e39749698e8ca9a703ac04383eb1d9a012c49686db0dba232cd2a8ee507ae57ec72e825d2a1603fc6e344d19cea012c49688fb006e1fa43fb87ef0dba1f84703840b02c6043caf881490b9a694474682b734ae3b84a699a5b010e03ac07f934f1196371c76c833b09a251b2d2dc1e734b609646e381f11c81534e0b1810f029217343f487f70fde1b743f0808b03124d3c76d94d31db1696e0f382591c8207a4d2cc2351c4d695e2e686dd0dbe17542ec8edb32fe3b62d28c1e734a2371c07e83552c7a389c0f4898d1c8169460f381f129023902d26c2d707d249841f783511d9a381c6e382092be1692602582bb119567de02580491cea0fbc703599db40a13fc08596a31db15c66209999d04e95b760e8888aaba703b46e3804f23c5000615c804b0db61b84d28803f34ae5b74ae99a4d1c82041c0bf9a4933ee104c703895d12c623e448e829b000209744688e5d05a251846d180ed1b8e013cd0e92cd011e389c76d850b2e323b62d26da512ba65b74d2b82b900961b6c370841512ba258c48e829b000209744688e5d01e651846d159f7b4a205dc02895d32dba00fc15c81073492104c8f1895d1dca247414d82a104ba1c1c72e8ed905a267daae9c16102e2059c7208e0702320144d269a26a73f012c72e95d304ba4e7ad2bda51081a0a5ca46803f00a205dcd2a91e31dc969462069a5334a1695627c9a0509fe68f476c5a538fee1f84d0383dd2bb5))))) (q (q (q (ReplayFast.packedGroup 6 0x504027803d013a49443b187f50eda1fdc5d686c11d2e08d411f85851c3a04ac2288e8b01ca0da43b686db0eb6074c09d8e89244a10ac729832d18a632b41398bfea9a33804ad186c71d2d52467188dd5046a3c12a42cdc92b363742a37c0fd29ed2d7698b83ef2b5d02e65ae80b893e30b6c4f853b78ec61db436e86e1059a0ac48fe83e902164edaa00cd952b9e366a4a7c051129d4e7e07b80f31b31382e0b981651c154c5e026804b1ced368e6d18ee8a4c31fdc3f084532e52255a752c1711d4948463f487f70dba1b8415883610809466e77d96011de13b96719800b1c6a0974086809d01f2376c3fa87f71bf604ac0e094f91c7a23b4ae94ee19c8e1b247224edd85b6485a76dc3d92b4d3b662c0870c80030004288959c9d9b0adc180833b2a793ace45294969d47058ca4f4e8d9b4a15bc6d54e7584562292720c199347d381e46f80b49bd718a42ec88fc9b8f042410181fd1b42680c6c74da39dea175c7064a5788b2220a262c6db0dbe144426249779dfe3ba42ec8e0c91c3562447085d10baa3822470cee70bb2382a10cc1790431027e0288121013d09c6a5180b4800300046f588e11db609c40e586cf1c8109c60008deb04e204640bb8a5711c2397401f8edd3426371a138ce0711c23b6c1388edd000237ac52b8e5d12ee2fdc6d14e5d8fd21fd402880550c05238672e8e4114ae23842f78e0704e257ea72eca5711c217bc70382711dba00046f5876b0fea06cc713c65117ef1dac3ad87e117ed371e01f875b24a204fcccc94d51a3d356e6ad8d650cae35f252bc0011bd6295c52cc18317f1295e0008deb14ae5c8c70382711dba3b6c52c92a50366368e3658e4097f3145c30e4a59800237ac52b97231c0e09c476e876b0eb61f8452c8e4117ef071c0e48bf894b300046f58a572e46381c1388da31db509c60008deb037e09c24bbc0011bd600fc37086df342655e4138c1cb1c4e39044bb827094af23840008deb007e1dac3fa876d0eb61f8452b805102ee0464b19823b24a202bc05e81d503a63b743288bf694af381c52c8a571c4d368e3658edc94b323840008deb007e1fa43fb811b033608dc461925094af295c0008deb0ed61d6c3f08a590396071c0e48edd17f315ac5fbc8911a3d2fd6027940094b339040f395fb04e3059408a80011bd6075c0ea8eb31b4609c4aef946f11b9295e0f380011bd6189c0cf8e27254a04540eb81cb03aa3acc7208da301e609c4a484a558a2e57624bbc0011bd607a40f88e2711a2371a4a7c11924a124c6498896292331d6cac048e19dc2238476e80011bd61d6c3f0894f123222424a7c76b0eb623844a7856b1dba1fd49cf4919839224624a7cee111c23b740008deb038e24663608e4091c33b840008deb03961b1c72048d1809e687240bc6dd0dbe6712138c2fb060a0c0472e957d1d19027e37086df007a205a005c2cb06a24982000c0011c4e044404f8ea304e20eac005950084e300047138111013e3a8c00582712a01117e04a80f5016909c60008e27013e3a8c005816d025a00dc3f487f50fee1fbc36d86dd0dc21b7c3f083bb07723974759804134a60a44ad39317052648941918e8d011a3b9417d8e751b4603d402595dd11ba233ca6f9a551db256ec9a64001813e3a8c0008e4104e20ee40db8eb284e30004720809f025a1dac3fb875b0dc21b7c3f082711b46234472e83df08be3accafb830514b229540dc95791dba15ac5fc8bf70cba2fd2468c0011c8209c404f812d0eda1b6c3ad86e134a6234414981b70661234604f87f7025a1f841ee845f800254da138c001036a3902000c09f1d4605b4096800101ee03cc0778e8d1b46371cd29803d0382013c11a95fd2baa3b847039a5703ea527a000c09f1d46002c36d86e100020eac1dd83b91cba3acc02093170526489419182fb1cea368c13880b5012249440909a471c0d09c646e88e112a25342005c2c70586696a000c09f1d4605b448c825304e23b340f386dd0dc2253c46e8977129a002c22f89f71cea000419b97051b8e07e40f88ee11c0e5924d07445f813e04b43fb87e107be3974751816d1d1a234452b8da30386070476e8eb305fa117c3328bf694af00dc17f80b5297a295c00694bf119523463b6875b065e0704196400b813e04b436d86e134a63a340058293244a0bec8cd8e7506ee0cdc19d93a51b8d002e04f812d1d4605b401b87f70db61b843f083dd081e54044b180050016043c46881c11c0e69546d18ee5016a0bec4a0494f813e3a8c0b68961081d246604f8ea302da04b401b86db0dba245448b89190eca25844a794851cba694c74682c329a20eac0988417000a210c42588cf1dca13e490854d1813e3a8c0969a531d1a0b0c0b680370db61b7437086df2b4e0a4c91282911dca0bec73a808d29be0ddc76c833b09e216046e35485922e258414dc16d2c3909c60fd81f71dc208d46e3409f813e3a34a688e4101ee05ac138829b25e600dc3b686db0eb657ec32a81c3038a565c6d18331290a303405c80b5297a203c292877b2a5d57ee3668edcab2f3a3416280f733ee1db436d875b0dba070c0e28da306625214d158c0eab1b15b426b550b865e11d2a68c09f1d1a09c414d92f30ed61fd43ad87e1036e06d40dc8eb31b4615ac76e8891060203d405a80931b8e08d49cfc64b1a3d027e138829b0eca) (q (ReplayFast.packedGroup 6 0x103a04fc6e117fe1b6ca3080ef00021fa436e87e10f8605146ea8db90dce261c6e48cb71a7637346ac805313ee37145ec809f07de36d44328dbf1a8a07b44278d4717ce13540ae8d7097b337146e68dc9049a00043f487f50db636cc30185d72b6a07cc6d88bd92b0609026acc0ef028a34ec6e689871b9200045ff87c31baa1b8436d94611b721b9c3f486dd0fc236ec3838d5910be36026acc7c3109237526a2cdcd1baa1fa436d86dd0fc221946df884f1b0134ee0778145130e37240008bff0f86375437086db28c236e4373803d01d61b7428b8d3b17be36ec3838b7712ed34ee28b8cb7000203bc0a289871b92126c5ff87c31baa1b8436d94611b721b9c01e806701d61fa436e805102fa023c1658dbb0e0e351469d96472522264c6e8822f0d2e136a69dc25d00ca588265bc0ef028a261c5ff86e10db651846dc803d0ec61dac2ca8cb72c8e00f40a286e117fe1b6ca3080ef1b72261c65b80510ada372400087c31baa1b9c03380eb0fee1f846e685991a7636ec16583ef011e36fc0bb94eb1b6134ee000849b0dce58fc4c7892112ea585c25e83ab0b7a48ac6d84cb78ada03bc6e4800117fe1f0c6ea86e7049a1fa43fa86db0dba1b846d98cb700f2145c6e686030bae35bc38382511b762f644fb8e41048132de0778db30002126c5ff87c31baa1b9c03380eb0db61b7465b8dcd2b5a175c26b8d6f169e263c38389751b7612f416585bd345a023c0c08db0996f03bc0008bff00ca03ac5ef8dbb2c7e1c1c4c9893329492f7e029897692f7018c033897a930f2ffc0758055102e142c691857f130e03bc0a2850b1a4615fc6e89a3d0d8a37324c3c03d0fd21fd43008977a59668b20a2c1450327160469141458eb62ffc0a281c10fc2070c4488001009e560c3fa876b046a192c04f818b007a0274928810d00161f0c37086db28c203bc03187e90dba181c0c9856d17be25dc4c38dd71be637746ef8ded0dce1c1c2ec8d6e92ef383477f81f512ed261e031806700021b6c2df813311da23cc4b58987196e35646b18661097d32de00084ad327e58fcd1c4bdf9c2a39a4a488df71d923bc40fa85d909030ef4a4f419397fe013c01e809d24a206649534145809e00f404e925117fe002c3e186e10db6518402c80eb0fd21fdc0a28481254e039419b835513fe2f7c69181932b4632dcc138e673462396a0c9c10d00021dac3fa87f70dba37e40958dfd1bfe3824d0b81d504ba126ca7d8c9f0ca2064c4964d238dba1b7c1b74cb780022f7c373809d01d612040728bff254e013c01e925100161fa43fa87f70db61b743f0894f2b460564c069827102e08bc65b8df31bbe34ec6f64cb7813a4a9c3f480eb01ca609c11787f70fc21fd4c0680010dce0cdc0f3804f007a4944086800b0db61b7465b83bd1a463b147378eb71a7734ec3838d769a470004373804f007a0274928810d0016018c03380eb03b20c7406185411a4626244be893311ee04cc2df8e7b1dd20974a7d4d23800212fc25d85bf09363ba265bc06300ca1b6c09888ed11e62414492961704f2386c73f800d1a76065a5efcbff013a03ac24080e506aa4a9c0a287c30fd2385476b95a3304e68c47824481828a013c01e809d24a204345ff87c30dc21b6ca3080eb0fd21d8c2b685850b0212045ef8e151c5a22acd188ed697bf1b845ff86db28c21f0c04e804f007a494408681450ada16142c0848101d632dc0f78bde996f002c00087e90ec61db43fb86dd1c3638646fc8e292c7e09747168707132622ac2288e25193e24cc117847b29f52f7e3708bff0db651843e1809d009e00f4928810d028a15b42c2858109021fdc3f087e90fea6034005806501d6000425687631a4638b44558cb7045e038419b8bdf347264fcb1f87072d692f7e36d867b17bd38b611c835501c1348e00087f50fee1b6c36e812b1bfa685c0ea86e71a4635da65bc09d009e00f49288585049a055c1224193800200ec36d86dd04ba1b9c45c81931aed12063fb87e10fd21fd4c068bff00160164075800100761db436d86dd1cfe399c7168e111dda3c1412e848109361b9c383963f17ca35dc4c78239117211440c98cb68903079c0f680e106aa3b4a0a2c14503ce07a40fa948f0b0a38b20a2cbff013a013c01e92510fea1fdc0a0812b0dc21b6ca30810d03aa3a14005806300ce03ac000848101ca15b42c28581028a39fc73b849b0bb225ee7298146828b0434031814517fe019c47f898512f61b04776497b8002126c26b963f0bb21f0c78244818dc22ffc36d9461013a013c01e92510fea1fdc0a0812b0016019419b897b120212044998e1b2d4a38624bdc10d00c60512240cbff06aa0cdc0e9800b0dc21b6ca308065120225ec4998e8b0902396cb528e729d1739bcb528e58890310ac2404e8597fe002c031806501d6399473d8e2b04ba07a44bb80e5066e5f9c0a249778282018c03380010ada16142c089771dd2051c24d8e5391fe261426b4bff81ee1fd43fb9a29273e013c04e803d24a253440a08bff1d26070c0ea812a97ff03dcd148bff0b0a1b0474b4bff81ee00045ff85b91d22145c2df8de103064e7cd14804f01d65344729803d013a494408687630eda523c07286c11d2e08fc312836933d2210c9db8e9b2cee3a125ffc0f7273e68a407594d117fe394e0f381f5291e161474b4bffa9a2) (ReplayFast.packedGroup 6 0x22cc6aa409f800212b497c8e931aaa196c6a74011802a018c00084ad0eda1d6c04f80f50c52052440b80111d1e38dc7008e910bae03440e581d11bc24be4198810f29c602cc60e40d1800212b43b5875b0ad603447494011b45a18a404f80ed002a03ac00084ad0ed61db43ad87e10022014cc77800b1b6e36cc6e6898d03ce23446d8803f2b9e07240e59a27035636e41998dc30ad6373c4489261060a3082468c5bd2bdd0046d1687c30c52052440b801500c6019c03280eb000223444bb8e451c6a682c721849b0bae136cb478993002258824bbc7c30fd21fdc3ad8185131a4cec92d840b318e124ca4b48d1b45a027c076801501d61fa43fb8dfb11a236ca0a4c7e90fea052430148d19bd2102a455c685163518a604f80f501da03ac28b8629115636f40c981870fd21fd412c822912f522ae3148517013e03b407586dd0dbe1f0c4558055102e566c27881931ba23754d16818701d600043b186db05ae4b2c12c8041317e36e43738b650cf61abc11748ab830e145c00088d1345a0b5c12c81e71156014c0058bdf242e36cc0208db11b725164af783bd0b7e370c0e88dce91571f0c4558dd51b921c1c6dd48d18f86145c4688977345925ee303861c91a3000436d86dd00162f7c6ea804111a125de3e18517030e1b744558dd515de000436d86dd25964b4c468cb750dce36e2455c1872bda0962314c517013e03d4076801501d6000425686db0dba36dc71b804f03261f0c0059a0b345a4b2c02081ad16e903462a485b91a39027e04f8da501a2566c0f1c8170293142cad640d18292079c04f8da500aa363c00a8d9301d600043f487f50dba1b8436f88170b9a18040f1850d1b1a13c44fd856d120223fc49388e91156362c0788d990f8636bc3149a15043a27dc03f80411b22365c6ca80972e1e034417d8337071918a66d587e90ec618a2455cdab002a364c3f48763044e18a6d1a8da083c700546c98001095a1fa43fa87f70fc206ccc0681cb17ee36a20a4c0151b260004256876b0fea05240e581b31c4e36a20a4c09f1b4a205c00084ad013e36940a48dab2b3663346c68d8f0b9a043c00a8d9300c6000425687e90ed61fdc3ad87e1298e23b447c814703c636440dc81b70ad636a44488d1f0346069c8df940883c707f40c98d8a8293027c6d28d8f002a364c03380eb0fd21fd433a8149306a18020a4cd8d021e000425687e90fee1fbc36e86df0fc257249a78daf0a1a63346d385d50c51027e6c780010fd21fd4266849b013e363408781e30cea176430388ab11a205246c5820b0ade25ea0a4c5d90002126c031806701d64dec2b684d7132a240c0a448d19156176433a800109361fa43fa87f70fc23644c06820112f619e45eb48ab8bb219d4000849b099a00546c987e90ec6079c4bd8e8d1b16089c4558685045d078e6d580151b26078c6c58229013e018c03380eb11a21504c1a8d8f1b1a043c00084ad319a538a468c5851b1e363408784cd000212b43f487f52dd6594c28c98cd1b4e180c6d785d70c53354c30a41e3813e3634000849b1b1e00546c9806701d612b43b5875b01e236643e18daf0c5225dc468856b1b52261c3738d952afa681cb0282591a3e067c0f14987800216fc25e897d11ee531a4bbc7c31b5e36343f487f70fc2022c0c281872b5a694c6cd83df10ca369cb5d8d9491a300546c980f11b32363403181b903a236446cf8dc7293e0eac1de95db1b2918a600a8d930b9a175c6d3823b830e2fe204fcd8f002a364c0bf809f0b9a175c5fc8da6813f00546c980010936363c0318067013e362c0788d990f8636bc0d98d91022a371c0a388fb12ea68b420694010dce5ffc0e584bd0cc636a204fc0151b26000424d84cd1b1e03ac3f487f50fee1f844688d91022a027c4bd856d047636ac303980d03960004256876b0eb615ac6d496530c52369c2dc8d4e8477013c01f8001095a1fa43b587f50452072cb089a130a2e180c35a409f82fe4bba00ac067000203cc0778bff013e362c3e1800b1b5e365c0c98da509361c1c00a8d8f173e364408a81e9047625dc26d94ed2b6d25de0c98da50b9a175c52c8da68477027c07980151b1e019c0778d8b17fe002c6cb87c31b5e064c6d28707173e36440f4823b0002126c02780eb1b1a261c2eb8da70a2e25da5cfc0010326369424d88d1046a36346d581f50bb2261eb4689fa802b03cc04f8bff0f8636bc0778d8b0016365c0c98da50e0e08ec02795fd002908ee00086db0dba01044c38b74802b027c0798bff01de362c0058d970f8636bc0c98da50e0e013c00087e90fea1db43fb86db0dba364400a803f02ee08ec6cf844f193e10ac6d0835504725994b8885fd1b564b340f782d117ca261e3738d948477027c0798bff01de362c0058d970f8636bc0c98da50e0e000436d86dd340e36543738d04802b03cc04f8d9117fe03bc6c5800b1b2e1f0c6d781931b4a1c1c02780eb00021b6c36e8987340e3654373801516ea38b49288da103da055c5f24015813e03cc5ff80ef1b16002c6cb8d9504ba00043e18daf0dce363408881931b4a1c1c24d805900ce00ec36d86dd01222e7c6d081ed002a22f45f28995121208ecb1f84db032e1a2c6d54b9f80021f0c6d78d950dce36343fb86db0fc20d5411c971107d636ac6cd83df03de0eec5cf4987849a076a0a2c92112be))) (q (ReplayFast.packedGroup 6 0xddc51a8a4910de00742799975112e2c6c5a68b510a3e12dc3bd930114ca293cbdf89d1272646d45ab92fb1535293e16f82e32fea2ac244bc67529de015c0478377146a29242478697164612dc592801d09e6010c9808a61149e174444b8621164e1d143909182912f010402192fb152a09cc44b9104949f12dc021889722d9292600e84f30cea2d7c33b8b7132ea28de33f8b2e946b123c00e94db055e5d1406f83678f860d9a1bbc057011e19d4a778377146e294451a8a490d0228ea524d8e1115e292251ac685146928de02b8a37011d28fe420814307321cd24f6c66913d928f625b91b4946f1a2433a94ef1601246e40c97728d3711c448d469988e61a6a1bbc057011e19d4a7783770d31246e0a183992ec50dde02b808f0cf60dda34dc2e70f2a57821bbc67529de0dda34ccb710d1228fa1bbc67d149d015e33a94ef009e01541bb80571666475c29b858b16e6123c33e8a5080af015433a94ef06ee014c02b8a51091e251c33f8b628b17014c02787730ece0dc21bbc67506ee162c34c848f2abe1a1458e868d033e2c8234cc699147a1a5c51b46998d361a7458e458b80aa014c02886751082181c3fc85ad0816123c2c586950d3a2c822c5ca370d2229021bbc05500a6013c33a87b923ae14dcb818371091e1a2433d8a4080af015402886750d261a645b98b63108248c2003c58b0f12012c81f80570b161e14909903b000e3c7482e850b0f821efcc94904120d2416417f86e714cd015e3c5858a800f41740238f67000e1604ae54007800e0ddc78e400780ae0bec00380471ece012c81f83512082001402e82ff207655ac1d583cf07b24114a808fce86ef015c17d80471ece159c2c54057800e162c0238f6700ae3c7407c809d065229640614057808e3d9c025903f06a2410419b800300ba54f2003c04b207e011c7b3835120820cdc001805d209e246c003953d1e39001e1bb9033009640fc0238f6706a2410448d83370b16015c02c805b00be2964a658327038e40ec7e783bd000d29663c4858a86ef012c81f80471ece0d4482083771237162c0238f67009640fc17d82fd060240ec78e92130f1e532a1bbc0471ece012c81f835120820cdc82e800300b2016c02e837712a2246ca9e82531e3a079c2c0948e8a131424c94458b808e3d9c07f905d009640fc2c58e13008e3d9c2c080e5005600a405380a90e265f8c278458b808e3d9c025903f20ba384c708835d06a20d8c2c587752c521f124ddc0ff0a161604b0c84f0930f5424a53962e92f7080cb044977988a205e23e8c2c8c5307740ef8329018512060f48165137503461dd8ffe813f1decaab4011802a00043fa87f70db61b843f08011013e37ec0e781c7036a07347068dd7025638142df80d11b6603c42408e011c2a51846fe91ed0dce575a240c09f01e21f0c70041939d2603c46e740b38afe348a04fc0150022027c0e386e10db602cca3081bb1c2e074c71e875b0fc207544488e47000212b43e181ad032636dcd0f80970902220470b9a1f0db61b743708be91b0609044fb9a0a8903005403188171a4615fc2e694af1c95064e37086db28c2000425681c70f8606b43fb81bb0eda074c2278e3d0eb61f840ea88910dba002c0688193341604ec64f8c8b08ae360a059c011013e06ec00a81c703a61fd43b581d50ca238dc0788db701a204ec05995a7346d02ce3ad87e11122391c3b6832d1c66519460f409f802200f400a806300ce000404f81b50382070c6ed8e47021e16fc09988ed12d602cc71b80f11b6e013c0c982351c82390c725948f09361764ac640b3802a38f46ed8011000212b43fb86db0dc21f84a308e3307c218a204fc09f002200f400a806301d6000425687f50fee1b6c370812b01a202cc6ed8db71c2e043c0789a1f1c6e145ca3087c317be38cc0d68e350902076471e83bd0262529cb0b4481802a376c0008e4703c716fcaf740b38fea1fdc095809f002200f403180eb0ed61b6c37087e1030e073c0e69a1b0ca202cc07885170c3a17340f194610f862f7c8f689771be238ac7608e6503fa12024bbc001095a1b746ad8d1f0a82666492880552c060154000810f0b7e538c54c8eb7077a397a0f1c0011c3a3a4c6f0811503fa16fca5940b38fea1dac0e786510002686c0c380d100c636c46e78db5021e16fc28b8d1f0c3a15042e694e32c26521204fc7f70022027c0f1897712f607340e787e10dc21b6ca3091ed343600043e180b31df637bc7308ebd1dea1b9c1de95aa81671b8400886db28c200040a488170f8602cc6f88ddd2b8a37dc2dc8d508167000425686db0b7a02cc7788eb71cbe64fcaeb40b3821e175c059497b802a018c0008e451bb6385c2de810f343e04cc4768149102e23e4b188e4292ef1b8436d9461000212b43f080150fee06d40e08e451bb638cc71e83e10b7a18a61de8c790f8606b20f1c6e100221b6ca30801500c601943fa87f701a204ac0da8ee4813f1fd43f08011002a1fdc3ad809f1c6e39146ed80f1021e36dc0c980d10292390c09585d70386070444880b2813f00443b587f50fee073c0da9a1b0ca204ac068809f0c5237342eb81e28c5317340788e91102e175c747409f8c52078c0788149013d078e0f18dc88c531fd43f484cd0c06027c0788db1021e02cc6e640d1807a1b8436f8bf48167019c00085bd0c2a) (q (ReplayFast.packedGroup 6 0x28b601e883b0eb21e4c45288a3100211dc24986750fb1276600d807f003a0ac401e883b00fa109c00c988b30ba057c20387e531291ebe01e87af08d647442498aa713b24d94934801d145728b453a49d9807a4744249883b08d60ddc22989d930be2ab24eccaa7007a474423b93c50cea1ad42cb88010fb31f6454f8a4516ae2dac5888391032216a432c8a488fb32b7c56082e50a4619643ec993113b225c43e4925e8fb31f641c89205032228aa4ecd9310aea4d643ea852313b219649548a3a9003246c00e8a83150e29c45398a7d150229ec3698801155f0e444ec4aad807a474424987af08d60074556926914ea2a9c516ca2d15be66d45634aad80f600f48e88493278a020435a8b1f0b41294e3d280cb326d0dde235803d309611cc56b8477151e10c41bb8a2c8863204c337989486ef01f403d825908a6006400b81b12ffa19543388a53081a0ddc1c8843094a700f4417881300fa01ec04088630c3a4d942d0443192360ddc529843112da25645738ab714b50dde43e8377156a2ab4b5f8aae95af2bb401e4ab7901e5062529c01d05ca0b8c52949d9904e656a068c0d1228e0ef47fa403d807a2c0249ed9d5246a60a244bc7870f521f123abc65d31050d9e3be8366807b3e4c437801d00fa01ec03f8081123629d457387a30da61d5c52d82e10efa00f45608b1f0b2e2b3c56f8ac70883149c91e9828807b01f403d807f01022b3c3c388b115e6658c32a954d12362b9c3ab8a5b0efa007453a82e125921e8c43a886f002e006c01e84b71246000456387ab0f8a1c7cbe3952f13ae147429189af0eea2b7ccd382f9088246f456b47579162472457945479026222a2a1c5572dd903461db80d08787116c3bf86d304e6151c8da83c327f2285449d889713950f0e2a1854907861d5a2a3c45b0efe27444ec898b119224f450983090a8e4fe244bc54506111ba63d397f08cd3197c404877f271a274a1dac4b70cd22a7201ec80d10122b9c48d8af8803b225c1da8897007a007454d8ac0803b1ba433186e9112e246c57384b7007a01f403d8041008601fc040801d25f62a3c1399109330619bc56f4a9da7f23a548da4a9b8f264d7244bcf93112d1a66418873310bd00f601e889710fa2a6a01ecb17007a0ed634c8a5a807b225c01e88b1171900f61da8ac1163e2b7c3c98897076a2c8457988231612203c3be86d3007a010c54e82e3072219c42b5851d0a5a21bc03e807b00fe02045678ac70b4e1e84a994a9d876a2c845798b09156e01fc03e83ab084e09cc03d8081153a2b3a55bcab7154d2c265848b112dbe2a7a58fc793007a010c58f4b2192362b9a58fc5310cd615aa54ec07d007e010404086250c263fa487f83b921ed29a65a0807d007e0104021808121fa3f942de862521fd0ed658b83b50dd301f403d807f01022b3a1dac07f00fa01ec040801d12362c7c34d8a6915be2b9c03f807d00f6020400e89d3138626ac4e28edf0b4e200c44b882310de1b4c25b877b33064e4c37485c914021c7c1da94db153929a648d8b79153e2daccc182730d3229a258fc91b112e1a6434d866f0cc622c4020804316f229a454f84b704e6442258ec34f080d2c6e2de9184962f2e34584c8b1112d1a36346935a957301249c24ab788d62be2558c2f128960e8493e82af107e5cd48774aa38222185254dc8b1115e2e3254cc6d325e12a5618090f094db4aa43aa99b894cf08140fe903294cb3e3c1008f5494c3428c1de90bc94b341cca28902a94a307148de4a49aafe18ca51bc82f2dc1251e86a97c91fc122b63cb832e912f280c580469782e23fc2279c4d524750dde55b891b157109263c08e0e80af024c07682710199007633a94ef00ae023c1248b470d2e09241bb8057011e225c00e8b390d1a2cd21b3c6d3119224dc999401d81be123c00e867532ea13cca6d82af06cd225e1bb869701be092402b808f0cea473c0cf867b16711a5e02b808f0d2e28dc33a8057011e00741bb848f149205744568897247213c436e94db128e28fcb304a4f833e493a524c69700ae023c342868116351a5e02b808f0cea53bc5a3824986ee123c02b808f003a19d4a77869702ba092444b8625128e13c491c8a37165e19e45b84a378cf61a1458f4a35901a4dca456c841080a10043fc82af09e2181a124c6970cea0ddc06f91cf091e057412488ad00ae023c020804329de28d497d8ee3146e292452796c10cf62b7a527c67501be473c247815d03720922524c04100862c5c5c08a6d154612dc13986630372442251bc75f0372658c03848ad8b2e22b251ac84102ba189430087e30ff247bc2139244915b015c04783770d2e19d44564947a9b60abc42e8400915b225c420815d091e00743d687890c4a43a42788607128e1f8c3f887f90fea491442e8c4d00e20d2444485572ac1225e420815d0c0261ac3fc94428d2f015c047867529de1a5c44b8a350b2e22b251ac681162d22b63408a36912f19d4a778897161122aea19845531b5225e5af859711551a5e1bb8057011e007433a8897146a1a5c29b981933c51a5e48d80430cea53bc34b8b5f16b63b8c4568b568d2f19d4a778a371236010c34b8b291dc622b45934a358cea53bc51a8a4f16bd28d633a94ef0d0219dc5b8489786ee015c047867529de28d452488970d02293e33d8b4a912f19d4a778057011e) (ReplayFast.packedGroup 6 0x25a41844e2d806a00ecbcd4e29900e1bb2713c6a525753896649845718b534e607a82b71a72117a70ed5e9077a24944798130802f005c9db494f802e253a70dc017259906ae00b81aa9c33005cb6d4e15802e4732708c0173425383e00b99e89c13005cc034e01802e5caa6ffc0172d4537f600b976e9bf3005ccd74df3802e4eea6f6c017330d138600b84e09bd3005c95a490f802e243a6f0c01732d1377e00b940c9bbb005caad4dd7802e5f526eac0172ab1374600b949a9b9b005cbae4dc7802e62d26e2c0172f99370e00b98149b7f005cc614dbd802e60fa6ddc017301536e600b985a9b6b005cc0b4db3802e5dfa6d8c017252936be00b975e9b57005caae4da7802e4b926d2c0172e610e7e00b839e9b43005c9654d9b802e499a6ccc0172ac5365e00b95789b2b005c8f14d91802e49626c7c0172a89363600b94869b17005ca054d81802e519a6bbc017269135c600b934a9adf005c8d14d59802e4d326a9c017268d354600b931e9a9f005c96c49f5802e27d26a2c017233934ee00b92149a3b005c8d04cbf802e49ba65bc01724ad322e00b92509843005c79f4c1f802e47f260ec01724012ffe00b91f08067005c019408f802e023a5fac1b3036e4e1a5f4c7ed10c52f9e03a8258815b02b429f4be5900e4afa3f9c0170fe60ea41d382eb28192be619b81e726d62be25efca032f812f6eb03888a97b3005c28b92b297a702342b09641050e132a5cfc83332c12e3643893c294e306145384481822a12021e1c86d078500fe1c8803e9703115cce14a05901228125bcc6572d7d2dd62e6996e96e721c4bf64b71901266aa48dd73712352dbe43d93d6902f11fc40b48ab85c622aa1dfc455077d295e3c08a5696d71b84ced472590061c925b2c2b5337d2d8e35198a08b9320342e449dd8f3a27725afc77b2f892d6e3bd97828263058c0984b57822257ca4ecc0ff13b1037629c80dc9563120c5584b51856a5a925a6c6a732e9206e36f881a969716bcc794b478d4a671a066c0ed01992d061d2981a9673050cc184b3582864f82597c14327a12ca60a19518964f050ca9043db82860f6a1f0c14307c10f760a183dc903f050c40f40078092001a592c6a133cd2c8e0a194c296431f7c3f087e30fba0f1a58fc1810306219a3edc80d0fb52c5e23c98c8962320ac8ef4b0990526342580c14323d9275640789d495f311fcc864af38ebe626a144c78505112b9e28c9492898b1314b224adf828654ea56bc0170a360b6496c4131821e04c208dc11b02ee057c0df81bd237e4e6c0d84acf8e224d3a563c1432c4d028692e855901425582007c20b02c6043c2ec800f2b8d26de5dc8ba308b22e5a2f1c5e317761a1c67045e38d121a145d545778b52178c2bb89a3136d2b0600b81a92a925dba55ac37326652a9e4098aa6955b204c4484aa788d6224254fc1eb1ec92a3e41e97ea94eb2a3c32d8a74951f2cec3328b6e950f204c03a805500a201e43ee87e331d92a0e58288b115ea22bccb28afc95031f743f1860294fb015402885ad2ded29ee0fb81f31ecd29d632b8b44930f274ca9892c287ef0fdc3fd459384ba261a2c6c5930b1a1dd2539c23d02bd0f7e0a183de94e3570412c4a6994d2184c3058bda94d32f3c3088bd294b7050c9154a4582f6587ca5d4a3b802e489c9424a2d8602117a4c2d34101ce038c2d080a70f5a5b92474c6850cf22f8a26bc0172cf1051e0f48146801f23a44c280cf001e135a378c49b09f612f21eac7fb07aa530c37883d70f4e66b2515c2d307a65544a7849d98b02038a42ac183027e050ca7885130c4252c442a96ab09460f1a48dc1830a26189430e885b10aa2174b5083c729e216bcb554865a67e5582400c41f29051f6641a88648f9321042fe860302ba1ae23d7c0170fd6217cb6982db27951a6e2009427080918a6079967c82971054b3a814a8b9703fca6745c382d2051a06ec2f301ba02ba1bbc5cb0f92170a068c79506560cc4131829080ff005c03f4081802e042c03fd1e32596218203ec7850e725c2a03dc40513ee101a038c01700a239c2021c8090cbe4e34bbb4041a7d24da4bc6401b805614ccaca856a802f005c97d801a807f202c22b99048037006c00bc01711662bca01ec47723a1005e00b8af88037005c00d8af8803b547c1398cbe8037005c03e807b1d965cb4c2580712e721e2c23a82592611006696a8733106a2bb41f48860802f005c34d8a8e802f005c00d801900fa01ec020804300fe0204312803d003a0ef487b90f50b7a2b3a01ec3ab00fa01fc213401d80fa0204312801b00f600fc03f8ff115e6184c567401b803201f401f804101020edc1dc80170c4a006c7f44017802e553200cc0172a9a006400e83bb002e01f402080810c4a29a442690fe803b006400b807d007e02043128ff9003721345794019802e55341d58017123601f401f8041008601fc5738427227e43cc373827301a2296c3e197a8802f11c42358017154e19bc01e984b002e19c42358377007a20ec22980190f6a4d9495588a5100219d423b87d8803301ec04085a0802f006c03f801d0f5e0ac4235837708a600f403e807b007e006400b8aa713b228b451588890eb21e4c3578259036218a2515c03d26ca01fc00e807d084e1f94c1c8a2a945b00f441d807f00fa109c00c8a2d11121f94203950f0805)))) (q (q (ReplayFast.packedGroup 6 0xc1679e8a9505fa0c1479b4a95952a3cc27fad15f1ffa16f48b34d6d860a1b9c6064bdd84e63a6a5ebcbd70d121a0c33e8d6c97af2f5c5f1867717b92f5e340867b17ad3fc6419986f10bd3cae01d8039006a3caa6afc77d273134fe34386831a7d2f165e28bcd0cfe2f725e2c6890d0a1a045e24d2d9abe34b25e3c6850cf61a245e34fe5a04207c47be4fa78dce140ca344f9386be4d043ba4f3f89aa3e9a789cb8d13853c160a1841d10c13bb6172847b08691ee63dc91ca9c1314ec7044ee58d4e377276bc48715d93b4e1cc841d07bd3b2e14783da9d8b13a42554eb79ffa0eec8814e9b8a4612dca9694149d2f12dc9b8941495631ecc1788483055e512c5589775014a0dc274ac7070e5627944b5891d09b2004c14f4e9181760bb40cd4e8f9dc6342a746c39115313a2e340867b1ad5223e157888e9d0b11acabd4e7f879e0a3273bc5150946131a739c111344539c608795f29ccf03b4aee4e5f889e540c3fb83a91bbd38b633793d89bfb04540fe81969a9306a46fe4d2780a609846d74d198db620543fd4c498ea619ec9de4c2f8ea619ecc3f4c0f930e4efc8c84af18f225c2a572c39907b52b5601b816b01ee2302562c1832cfd288e11592b8928b070c8df488f8f625c7c27480df091e0dc417982ef1ba200cc0ab9442910f11eca294753915e1d4a442c50b0b025ba23a9c88f110e1d4c4428ac48ea7251444388850cf6288c56687a3113a20ac68787530dd213346518cf719da4a2432b97e11771251644388850cf6288c5668945158a343a4a2ca2315aa646c3e787a10a4e221c4a2886f05ca223c1a1877711a52b5656a8887110a19ec5118acd128a352c3d3873325aa43a414b8c49322a49041b9966d189a352468c98811a6d2b564428a230cf62b5457287a3113a20ac67b4ae5910e2214562888e95ab221c442867b14462b349578d0e911f221433d8a23159a343a443cae5110b1c4c45889710f0e22240a1888f32ca11ac2398e2d19411c4e4428ad515e2221c38988310f4e2f2a389c7130cf6288c5668ce89797204c39991f32fd64cb442f8aff8a2e06240404af1910a553456ac713157f22c467548858e264cc23a9ccf7255e337a389c8af0ea619ec51188b1159a251431388850ce61e244498abf292e1e9c374873325aa47cc2ce862b0b2e150c389834917962b5457f48858ea619ec458954d23ca2bc23a9c753115e19ec51188b1159a25144b88627185e22146938e2908e611c471690e918ce547c6074e2d98d2547c6084e298b2e19ca693c6271a4e19cc3c48bcb9126310c6878bcb292d349e2298887318e11cc6938c3f13fa319a5e5c2e50f460d0a442c8af0cf6288c4588acd193e328c44286711942324cb669881193922164438bca8ea719ec5118acd185e114c4578971110a327c6878cdb0ea619c423998290f42332c6079799138922164588c2f115e1e9c7148ca319422214443867110621ccc42f85172dd938a633d88b108a622bc2d3865512e2224c7148cdf292e495487487d33262310a714c4530ea61954443867108e611c4cfd8631138a349c8748cdd199a64446084d27aa9e31044fe8c68985f22bc5118627197e1e2433d88b1159a11ac2338d131a1e553c8748c2e997f11ac3394c2f916211ac6894bcb88e6553c6504aff915e30bc315859d0f4e1e24374873325aa1e8c1a185970a860b7c3894af1b44a62043388ccc95cb224ca4b4ad58b3a1e243d386dd0e664b548f985970a86042c9269864959b1e6ccdd4ac5a1d2310a55fcd0f2a9a3432546c5091a4e60b42fe4637af8618da514c65f0a4e010c31b874b2e4114e633a8539278a19d429c883b0cf219f49559967179514e633d85391a2126b616497dc8a7314e433d867919c114e633d86770cea14e23f8c0a301850a9e153873730e9066e0cd93228ddb0b641658ef68a7308bc67c84ed907e1ec4bf5926d09da50d415686ed0fe235dc29c8595014e53ca376d43524da0b3c15684ed107e1ec4bf585fd323a056c0be8cbf1c3616522e3c87132a1154629784aa86ef2bac57889ad0b8e0ddc57b85510ce255343c38abf15ba00d401d8037159a631c0ec81d703a22a3478988110d9e1b1c9c8455186ee2bdc33785c686ef171c1bb85510cda2afa2a8ca290aa22b944578e7286ef2b741bb86ed15a9171e1bb8ad50b8e2b74cb28af70ddb397c5148ded15ca38a44e8927f26ca2b14c148acc8b8f0ddc56a86ed115e622c57f43778b8e0ddc4d6c9ad157e19549bf8af70cca2b324d6c6550cce1bb6cb28af686ef2b9401c8377157e154457b99650dda505456646ed957e274493f89eb0cde2b722a8c77b1c52275c457899d15fe1544716882f1ce10dde1bb86ed26fe2bda376c0370dd90dde01b837715ee1bb64038e2913ae26bca2e8acc86ef00e401d80370cd62b7456686770b52182c4068377135a26a476f927f0dda1d2431845c79452399c57b85c71ce737b457f4e7195ba617c56245c7959a1a0441680350076182c2d285c7135a26a44cd89b123b21354cb28ac50caa165c2a68abe8b8f00ec01b83770b8e1954408957b08e22a32733ce5f145237b272fc8af15fd15463bf85509c5300e401d87791c51396e41788629ca71be49e34e4b823a5e02720c86d0b4e4ea49864953932e254a2a8c0350076148c33085509c6b54ac8da49698782) (q (ReplayFast.packedGroup 6 0xe641418ed2a773143427853b78cae35fa9cfd39f275319e43428d02a73f64b46704dfd812e37f29cec2c32225003e27f800ea7332a6c23a52079d1635fa6e2d8d51b893fee1ae92068ab712b4000836506be156a7f9d56b2772100a1bfc38106fe023a7f5c19d03521ada786c0ef01e63c3278fc2fd06023c7a578cffb1fe60edc7f54287850e2bc2988c03726214c8e9cc932303de07d480f5399a0f240c410090e2a72703fc9d2538d92ae51ea9c2c51b0c393e463f284069ed33da47c8526d9f2646ba524c5a71491352e6a585271af941060c4861c9f3b15740f24f0b9f3a49b2784cf091e153e767ce978b208111163fd84452f414dfe8d08774a6e7280c15846f5a3421bd43ba5371973a2e5c9b4845b17714b663c892d8a6d32eb45d88bb916e22eaa9aecced26b3196c67253518a624f929a7ca0305f14d363f087f70fea35629a5da1f28593c2607b8f08a693077c0ee80c108e9308e40994369833306432c8c22a68f22843ba53158b522c5a83ac3552525188e03c80750c4540965d68bb90cd22ec27c0c2c325393dde83a8f7703d607a47b04f6f85aa4ee27accf6f1f0207ac0f48f589f033e040fe9024a43b03f403f50458ece040c3f84a9fa43a411454f9314a64742740f4906487930f249dc531f8cda5e82834c6650cae34027e2c3ab2ad53da68348fc51ed14c7617c83a32a7d4c3631f8672a61314cc05753018eb61dac2b552fd90020a52095c7f70fea04aa97dc2e918414be697c993d19854be6331866719d94bc603c80750c394bbe11292b8a5cb144cb7d4fc583ea3f1290ed045203d27ce1bb929c863f0c7c4f942d985b240fa05cc0b924394b660148290a5a71d6c3b68332a59b48942034321861e0c843ba52cb8ebe4faa964c75931794afe28684f4864b0c4419252b5815203a26c2c6d30daa3612959c26305254aae4ab845518250c9e19396a8a5371d7cbf44fdb82d64a72734ce691bee38c47398eac9fb307740ef80bf08e93f5698e8cde94c329847ea8fd9076e3f6a93ec1dd063a077a836cc5d019630a27ebd06d1fae42cc8508593215945561dd8136a22705c494d4f97809a012c0238f96805b00a40164f15806e00e401a8f14a0cf00acbd15039a2aa0afc16391129e43415c83386e7207129667908a5899170be4016c02d0361033e04b80ce825704ac645501b809249f27bbcf7703e2406a902c1f91ea5296652c92051ed60824807529583d207cc0fa9090a50b5bcc0194e359c6a0a4c37087faa4fb012c0238f56a2ab43e41609154a4df248413c50a580a60b2c0474a6194c20ee41dd90a49e97175c7514f499e963d22875c2c1057643aa34bd19d0d2d407680e81f3211940fe027903ea42b596c0614f4b9e9607ac0f48f469e973f240fe8f4a9e43481490a81f703e63d4a6f5c2011bd53c2e7858f8101da3c82782c8351e093e760f881f51f3903e602780f9011d4936288924ca4db3e04812820b21753c2e07980ef1e15499e2a096aea4c3327c64a8df519310a0e20392130e620a0a92cccdf1a1e2774680524d820a49327e8c7b32fd53f1e1cc83de992305ac6484f499e923f440f88fc6a4af0bcc9a8836a9e1303c407a8f0884e309c4b374057867a015a834c1f903e241a27e7c1f903e23f3a928c1f11e3932460b78163205d033e64880ce9f9705940b98fcaa49b596cb5c51c78dc21d6c3fb940707bd13460bc80fb09a104de0b694ff026d321640a91c6990332046425241809200dc46088f90c3a17344fd523d93f6515ca63523b8c5621dc43a9496a46b22bc5dc513390f621d445788b10c5632f26a1c67d1a8523a64748bcca23b21dc43c86b687fb0ff4b91922b02860fda1e6c143079a1fea88cc31924b9445688c9115058a0adc88e5115a232445415d9132a2330ae416382c3223148c620480c292f305f46ff44dd8bae58c4a7684dc91eb5f6421588f512f211726e1c3a11b8548be2d38c48a0e320f430150358a4640d2814cf8520e207f48145215a03241cc0f88f74a40b481410181ed03fe3d52902ca5903d607a47af43f78bd20fda533ca6514ce07a40f78f66801f15bc0074a65a40a299c53252059ed6403c105907aa403263412c818710c547f6cbd80b4a3e365940e8954c9ceb39d44514fff8cae3ffa8f7c659281d47b63748c9ea3c71e74a9147b78f6e22928efd0e92a9d475e2d4939d32a9138e271945a9bd320546f444e389c60ab4047871705b6100a8e8c1430dba20fca624bcb90622f2a8e6c1850212135a8e5c2e70db61e443ba465f8cbe5fec917938a9c37013c70d51a386264686131828ca33b05bc0b981751fb1055e013815701c145b605280ab06d9457e01b95d0a27f04142889682a21303fc027818909ad44161a89708a20709841a980530a2a1bcc909830b196e594287ec1212ecd43de087964ca1eb541caa550f38bae043c30a5013830e1872533c1eb14cd3dbe7b7906d03e2404a878c02d004e0be285ec27326664bf4a0a505d8b4a28d25a6c537169a522c25399e293671b54416860b0b4a21ae26a886b136648ea822c141262a07a40f88f7aa07f03f40474973905225ca81dc05100a610027ffc67d032260f4a0d4f3d80a60b3c0474f3184e63a5a71ac265052500761c884550039323ecea84b71c69320633d868119013216644867719092a564068811191d) (ReplayFast.packedGroup 6 0x2facb6a49b5a8a619b4a8991f70bde08d44da4d2f947e11d24dac497102e26d24dfc24d137e34bc995846b26614cae4df846b049a26fc69799f3049a26fc8ca8d2ea5371e6c414938ea32b48d433d8609115e465464487ab0b2e333c8c8966d1a1146562b69829118a1d4c23f8c43266e512c798c0ff26f534be677845308d634bc6814e8f895a3b8a697d29b177619f43048d171a5e20245b891db0ef22fae2568e8e937f09344df8beb26623f643c391f308a625ce5d68c9719d21e6c4b94beb849a26fc5f58f311fb31e1c8f98bb1193633f4344847d159a28748dc847108e6318ca8f8c0a9e6309344df8beb0c3220cc30b867b08a618247ec8f31153611cc1e49025032211f491750259926464464e4f318f0e2eac5188f309fb319ec3c3856d0a4e60a44e289c9118a4ac43a98fd90e9e205c55587ad290a5bb4b36871f23293f6623b89a30f421e1c8f98ba314622ed423d86d517361eb4cef9485172e5e645d44bebb3e62fac6448597115e2f746178cce9af740945d44bebb05223143a988af17bb2ee4514c47d194526fe677824d0c3220cc30b8a290f0e26fc6bd4ba1978646445f549778cfa25dc5d08b9917ba2faa6bdcb051fb126fecb286550f0e47cc2298bbb194a2c146818d112fa227249589439188a1eb4a42966d137e342a514c24d08a628a4697cbbb1a2e340c670867d0cd2165c6684a2988a62eec6528d171a064c14236819118da0e445144c89915e337a612cd7f1a5e309464483b51af50936944824ca60b345c68193a9267230525eec78317b94a6e33293b6a46f108c04751db8b4e4c14c1451959926627c64e4fd999c23cc63d5859b1783383c3e249bf99de334425b877b0daa21cc3ce989f23b626fc38f82e52b0e31124dfccd110e633bc60a83c905c6248c685424d9066185c229824d137e1e1c238847332ca204cc9591f30caa07140e8867107922f0450d8cd319ca325c62f8c0719d2330c673839105c6357c3c19862943721bc50d8c9b181633f46638cfb19ae0b8c3cd8922978318643d586ad0b361f143a18e0f1c3601441214a1b8cf6169c41999fb0c62271446289a30ea611dc44a93c3018a286c607932b19b1286e6498c03232a33224dfc24d137e0a0e1419330937f20cc30b85ad0d465f94c4e819f14fa623c0ec92e51c123b8c23a929b281e4b5450d9236850722bc6808283137e30bc3a98ccf118a165cc148cde937f11dc0ae9198850719ec6518afd08ea31ac3c58391102247cc68786d510525dc45c68a1d1386221cc148c4309c2337a126c8330c2e1824677824d08e211cccb2992b18da305432a86711a06204466883c90b4e3cc4685424d9a2e33bc12685ad0d465f94c478a5119a21d9cc8b8ce12cda1c7cc4f92d6849b33bc68b8665194a1864419861708a618246818bc1025a11d4126878b102a215c8f992d71b0a1f14ac3877917ca1eac6228a1516e63382096c5a710121994229846d182a4e2c50989ab0b8a04b4141424d9a0618ac6778d170cca114c30484751c961e2c1268fd90f8a1eac67093a9305226fc3684fd9994a31b41c88d17160a1d0c7078e011fb2166ca49424d994a31b41c88d17049a1b1c3348cd10b2e4d24a49cce1031628a25e0cd031a2e33bc339859719c24ea45b8877925ae157477142839066057420e8f05050646625dec669177a2f04a48c77916e1521ec4581c53119521662693c98b3e383a31bc1910c6d4ef68dd8886879318ac40a8785079258549de4cb38ef2303200ec77d0039329e6598ca69613169c58449c18f421e0c171951f285e4ac43e789c094a329448df43c980fa205477183c92791520e76f91b4a8f7674456653398f022dc2822d3392c6d23f635c81dd11fa4114b655467ad5e528c066521d809e48724ffd27d2f650dfe027937d25260dfc23a83a113fd26d64da8fb0a8cb061c95c54118c32185c03f837f0fca050ca08545ba37a19caa2bc5ad311d514e2d68531311d0d5e1a583570ee95146419861901014f46bc993d120ca07c47e149b5a0a607c44da54498fca100aa16c2051f0d056602881590472354aa13c49b09f6136aa0cccc719a2330c6499205832248ba06bd36501ad3f964b584da94cb299c5328fe503ea4812a07d21308da4892524c191149129465288672a81b2454cf54147822a051a6e3d8b31b8d502e7088d1ea81316b48e24af99ba210121fbc83910ee0fda3f9c7f70fe502f62b68af8803702f400d4855ae6e2152a00d7912f294bbe0bc92ee8d2f05ac34b522f8cae48ba533c18b14cd4fae438981c9a7f1a2469f4945928a46f25e5c7871795051e0b28146a7d30ad4a524ffb845a65da053c0a71ff53f2e0b58fcaa7cb1444b594e7f856a5c3239fc2d31cfd0a1e39f8286969714d45a54a3ba07628ea9f0c77b2891020628b8080826b00dc09a4db1891e36c26cdc7911b3529b633e8a6ca7af0afcb8c4dbd90f236f26d2c7731b49423e829908f040245e29e8c1f503f23d929e5d98521c5350e0f781f91ef52efe4748bc71a8523a65e388e892ef2efc33d8bc2902f25dc40b8479194923f62f291c50d711dbe04b88fc8797215c42883cb1c951d763ae876f0ad54ef640a873f10c14eee41993bb10c21cfc73b93bca78b4f1cb428606a78709042f78246a77f1f74c3653bdaade181a9ddc8330fc6469c3034283891e))) (q (ReplayFast.packedGroup 6 0xf263519456870f19b4708424d8d425cb2096c2ad006501fe096846b00fd04b6419807f025a16b443d824d0c2e119ca8a81a914a20f24a3283870d421114b65875f0ece23f41e596ec888b04b403f951514a20e1c31e81a9079217bc1268833088a1c4c02780fd252641d4a084713a8ca21ec52c843d2ac1111603f812d0352545452883c9070e1a841fed23517750e1e03f81a90b5a21ec30b8a7d243e0e1ca2b43c98b5a21ec30b86a3312e49cc53e83879b221d7c3b388510a8504b603f8ed702590dfe2d392f685b32ee45cb878126e104b6126838700fe5194233887b0c3220cc30b8453074204b42cb8cbf1a3e0b641bf844507fa0f2434493ca888b40fccd88800879335ec33d8bb086ff0b6403f8387025a165c68f8cbf049a519491a868906fd0b6603f846708c6093430b8833070e04b42cb83c926a660b468f8cbf0742519443d86190c1233bc612897717420dfc16c83fd8bde67bc20242d9a7960b648c98d0a86ff0e84233887b106610fc1bf85ef33de101ccd88a9e86ff438c84e932303d60ff44ff8fc2825b09341c3807f28ca118c30c86170d720dfc222812d178e4cc48348713279648d2389c43f20d248d487186ed9f8607ac84e412d88ce114c0968cee888b01fc1d0824d106651140e284450dda230c228881d1b86216cac246ed88ee1bb4998865533e63224c3d88c50e251bb603f843d10f6075c0e28b41197e093423186170c320e1c1bf83a128ca119c2298cef0d7220cc3768a6500a217a41fd8d1926a609ac65b95608ddb23a45f18bed17324ce45e644458c3220cc37687a7151e2f621c3d28900fd04b69828ce080ff093403f812d08e621dc3d4878724d220cc9b292530c32185c2228385070e0d5c047965b004a2a6c29f412d80fe20cc929824d0c325cb42f787a90d5e11dc93488770c2e114c3bb838b08764294555812d071e67bc203477780fe5cb42f28a04825b2bf451893e715c501fe0968473025a65943378777025a659403f824d1066185c3c3845308e22a6c0ec91df079260b49a98f2b154a25ce4b98ce4954b18244df88431436302c5d88ae119fa33ec631868914df11f4a3d4a1b8cf6286c23e8c2f2831286e5d49191176526fe64b8c9b0cf640923bbc12d00fe20cc30b860908a611c46778a9b07921ddc5dd8c1518da340c66882e307220644bda4777974e32d46549825197501fe03f8473025901fe096992b049a04b403f8777192e65940e886191066185c409921d0f0e210c2388a9b038a07648ef83c9305a4f0c9a98f2b08ee301c5688c5f19d2339cc97947a8eef0574126812d32ca074430c88330c2e204c90e81c515360f243c391df00fe195412186ad143501fe096847319de0934096807f0f0e0dcc30c86170eee0e141c3808f14de0b8c0478a6f00460094409845308e22a6c552976d163242f49674777849a04b4222c813263654e203fc83310260dcc30c86171556300403f838718620b842388c011962114c62c8a9b079232a485e8cba825b093430c8617088a1ddc096844508ea28fc4dac8af19da328c6808bb917ba4812222c12d049a186430b8445136a33ba222ccef08a62eec5828d031a2e329433e843b0322197c60a43f7870a0e1c047412d8c2e186412683f7025a11143bbc43b0bc322bc57e44458c2e186412683f7025a11d40a188af15fa51421fbc8330d4629f421d83f6825b33bc12686190c2e18245828d031a2e04b423a843b87120e2c04743f78b5a34bc23a424d87ee11ac1fb824d10ee20cc22987a924a65cb44fc93650bc249a421d843f0cea17942f78851189a54749b586731a3e2a7c6bd43f7849a21dc41984530eee4d9440983f724a64a444fc9965313211dc2f68655071e325c5d68ce519a60644219857533510fde1268777312209343bb881326ca21dc30c88330f52494c94889f90f0e225cb3683f70cea17942f684450e3e0e3c4df8ba519ae33ec571989f290a331a5d2d9650caa4a4433a925308ee114c52487a92cda28c45d994850eae2ea24dfc8970e861ea470d966d23e218245559485305a40945d28ca71eed1dde12688771066114c4df8e090eee1ea4929972d177a11dc2f287c510a20e3c6768c97175a4f9c6724e09a90e09325ded72d0bca1e2c502cb2708e91dde126972d0bde179433a883324a611dc3d4966d26ca26fc43b861908a641a47048809140a2ef43bb878b11064da423a8a0f028649fc8e985ed14da0e3c1248c0a977b41a423b966d0f8a215c3a188512a3a386c222838f177a2ec45718a9f1c1e167c3394bbda7ce2ef451893c8940b326c5d18c95193a1de45024e09a0d22ee46808cdf19462924cda8391188631ac24891989a5f3824a2b49bf93f209364df8431049a2fae9988cee849b26fc218824c934b46ec566424d97d626fc2d6824d1066185c22992351a5e29444d288af165e31ac6678cdf08ce304c64783c91a112696457886f1946337c6678bdd0f42269462187ad2cda3424c4f89230e3e0b8cac38c12934b147c34480cb27da26944cf87d3326534be5f5824d137e48d46979515137d34be34488af19462f7422994532a2617ac0c586e91a1e2b3450e91b91dda10d462182df332d2fae4df84531a2e19944048beb137e54544df824d136b114c5dd8d170cca202469789b517d729446688ce10efe220c50a899b3296) (q (ReplayFast.packedGroup 6 0x7b40fb8f789f372e745dc8457174509c604982709ea33f3c7a84f119e5249447884f379f6641540f890d0868b0d148ae4f35a2d6459c2dd8ffc868b0d142dc85bb1fed3bb616394de9d570ef4a2c4e8da0f607fc8194e8baad64684b9a4c1982ca094a60bcc17183102e607980b89cbf03cc0778f0e974311ec95e4b9997422e6271ac8350d3538660a194c49c130e8c2034db59b6a03dc0778f9a9b6b42dc0788f8a9af707cc0fb8f629a5f2024403880b18f134760f88fa084fb09f41ed4cb38f0232ca65fd0df1977417c0f88fbe9963286c68f424184821f843ad8891196225dc7238cb58d9e3bd2658ce11048132a6369887307225e148da4ca78b2e0392644c681341931666038c0d096e300a618c8731d1919163228ce30c2633d2612cc6313d6316a5f1c399083a508441a98dc8483633c12046458c22182c675461f8c3e19125d2c28100f91fce28592c089170bbcccb4241848237cc245426b884a48da120c26b173209ac322848b04824e340a187f30d76067c0f081df0ab2041409e86510fd6525c58fce0f10bd1fce2cb85990b3635bc09e808f292e108e3a1842310cd09ae2458df304d6187a38ac59f0b3a023a135cba10482122c9c6814325f21e242cb859f0b3a1aec0cf87f33346643c0f081df0ff21fac2da85b3258244fc09e8033011e559c38a827d07b60f5c16b8c1f33fa09aa552c08b29392a6616294688fe7067c0ef92f9027a4f24c00476f85a2501a120c48b0482347493c81af0d761fcc32242418fe60904322cbe30d861b1c86f424189162c7c29b85310ece2a9432486450fe61e2c24581e12b2213e428c850b0f8a525c0f095872b960c640ef81e710f2189c421886715321ba41bb824107d22e9486f907920623e3486d81690bae1dba5d2c6cf212e3efc82f918f21d603bcb2a42c185823e9a58fc48b154a067c0f081df017e1944a4b87eb0fc65b4c42f98110e82485a342c6850d023352552c7f309162a9435d8b1e954b1e2c43c85370f56166cba38d3b274a125c5d286cf1f7e2a948ba4bed85d200ca5d2c49721be433c40b8bad0c162eba58fc5e317c52a9640b8eab17752a66915814315311fce3f992f8953352ec3ec47f38c3e122c2cb98670d751efe3e188668c3f1afc552458390f24a3a245cbed174a2a6443d861f292e2f8c35b86b30b061fcc2cd8feb1ade078460080c30ec21efc013848b163e04fa30fc61f17ad033e07780ce980304143f847f390f60bac3c587f31cbe08dc9ea4bed974a165c69686b317c7463436790e297bb20d42034ba5974222045d24bc798c6116c6054ba59a3e2e942cb86b3154b1b2436690e088c35d4c11b846095332a9454c8ca2978327ac5d3c8c50ea52a66552897715312e967458ba51ae92a66680932f1a2e33dc41585a9292e508c6358391153265544f58ba69533270c54c8d09177b20d499a4ba799be165c6674ba58cee481a5d0c6c90d9a431a552caa5115e3292552ca8f154a2e668b286cf21912a96457994d2846525a547c65b115e340a541d00122920eec8834a7d9f1e08248194a5181fe651a521c78b24e128e63e2859b1e7928ce4588cfe9437000425680c1260128162478400930b03fc4c249ffa0ca5fbc84e49bf820a48c20acc159177126d6016906702424a124bbd06926b925ce80a8f7103e241ba38ac7a70e6e1c5247ec597299616563d5859491d303dc0798f368eef1ddc85c80f51e4d1dde07b80f31e691c4e81c956b222911160c192328793145cb7542d98002140c27d8ef085071fa43b1875b114a0d543e2415991662eda03fc07f0506056416c8b250cde111216cc28300fe2464419807f0fea0564cee8675009e014414186db0c1207440e2867126960b645198a411472464452142d980fe056414181c503a2581403b807331e21c4c247838c82b301fc14181590cde38420acc28300fe2464141807f0ec61fd43fb87ef0eb61f840eb81c50ce207640ac86191066185c9b2972d2dda17bc3a18e1b1ab10566141867102b201fc36d87e108d6182411789bf28a208bc36d86dd08a618247ec8a1b12e505660ec81c503a2075c03f87630eb61f8430c88330c2e056490e92eb1c3505663fa87f70fde1f849e181591ab10a0e30b807f0ed61864419828307920934a2b85ef0d3e0b64222ca831c210b663b187f50fee1fbc3ad87e103ae074433681c503b25bb43a18e1b269628c46ac4283888a01fc3fa828308ce20cc36d87ef0fc2118c71a80010c32185c3bb82d900a2013c029805500e629d4c7b8011306a399473d8dcf1c8e38347748df1056a05940f884fb24810b6614184450eee01fc23388330fc2118c30b861908a63864474972d26ca19d42f78977243a51949a582d891d30a0c03f84450fc2514403f822f26624654cf94777838a50ec3bb444580fe36d4141c28300fe23a4b9685ef088a013c00f802100e606c4c1a88fc888b1114474972d0bde0a0c03f87e10c32185c229945112ef19d43b1875b0f8a4b449e496eb1a3e373c6bd8e0d03e2391a222c8e92e5a17bc141807f03a20714222804f11fb4d2c51848e9850601fc4da822e8eef01fc3fa88330ce611142cb86b933b90a0e4fc807f045e1784141807e8e271d8c3ad87c510ba57e2141c7e128a201fc141822e888b01fc3b1875b0fc21864339859f28a22f021e5c63f14f9) (ReplayFast.packedGroup 6 0x3b9c5ae87e90fc2217c16d88430dba1b8473c86b50d66079c9b9949e9cf31d8c9bc8d2d1cf1387e35a848d0d6502be3f487e110be4b9ca428b872b420764a3b876b0fea1db43fb8673301a666cb758b5d1dce02bc7848e1f029204aca518b0b1c8a390c2eb8dfa9c3f000401d805107de524c6a98e511c3e043446583ab2ad9528e97387f70fc21fd43f4980d33363b9cb75947710861b74095934b00a6527e72889f2a93b1fa43f78149269a161411f86ba9bdf16e42df8deea937246468f54938eda1fdc1f58450a90f1f0c99d4e1f8eda1d6c70f950a9617000436d8b0b166e12dc5a74ee79dce00020b9ce3d02e63af2a29c7f707c21db43ad832d27193a965558a9308ae2bf2705ce0b28a538e671c8ea51c89372602680471b91521636d86e12b4e11b44a0547b8fd21fbc029800b07de4d32a3bd5e72be951c600084ad2b49360e00084ad0db61b747238e3d341606b44408d829adb38cc71e8d931ada393aa34c6b52e021aca71cc17502e638e2a29ce4502d237ea728c2bd056e3942a28c3192a81513630d8240a88b1c1c5a94b91a88a22cc4578b90a88b2e544588b8ea8771d8c3ad942bb1ce1f12a0cc7630eb65cfc3e2541180f201dcc7c521d8a62487239bc73717fd02363e1810b2dda02341c653fd976e184c5d6458d8f521e242c293cf0b194fd64588bb6a68f212c16043c3a23a0f0a95ac7890aae1dd28fcc87923f14a3635c94090d75409e43d8447268d16363ba858d25690f0e35b928d0d750cfe19f83c29eb71eac2bd877492e725cc7ad8f8303fa409a7adc1eb03d23d6a9f3c58526d549ce9398404a7ab63acc4a53c38052007c01382ed1bbd4ef6a4b86a10c89451e28593a4909b4edc4269146a76f212c4249140a7535fe44444f73a02e07c47b953a58aca5642773c4fb0a023b9a9c7d24927020a3401884c2a6ff14dc5525371b0aa48ca9b4c6b52dc61ae29aec7a90f561ae299cc841080d4b6619598fb0661472eafb832b2396038496c91aea66f472cab55331906617fc58d860100aa3fc43d7532fb3fa62e2995c7e30f914c3e62188af188903468f280d0a61320cc40985471df301fc43144499df21122982d9f11f95052e161814aa5f720ccb698602997b22bc65e521db1ce645a856c7791701428613398229f971c449e04c919f96324284fd09f215a0ad4850414b82ce052a194c31506521dd27e4c0331aee66426c0c5ff00aa360258dc7dd0fc618022f8d00d163646322f3c5f10bcd3246648921d02d23f228cec2ff04ed1a5e34b919d217e05b40b88fde89db1b7427652a18c32185c0474c858e62321287fc48f30d13fe67fc9140a0ab0aa482a8d769ff33fe41dd90fe97bf4a84948478fa2ce175c827426990761004202826917bd174ea9482d50f1e4dfa2e7c5cf0ba50c26139877d061148c6359923089e720b42794bcb8f4e2f2a97bcabf19dd4bae4588d029e273c4c99452cf9a8a5fd2947cce109aa344278bc3bb1e2d412e2428ddc8ba317442ec904aa50b013c02a8594a4cb16a42d38ce2a4ab102c2028d25183d46b636a879f0b8d04b641f98092c9613a409647d185c2149c43892550fa21f548d6991aa4ab149c438930f24aa27143e79264a2c71e049324dab835e36446d551618da6243a824c12509513f460a1826b10c5223e41f8fd1111d2646415882d1a21243e4398391102251da27ac50b09e9162e8b191610baa4122244c9910e5106ae0d58489331e162c4875273aef6102a938c53d0a76162c0194ddd835e557c6ee525190622054a92524185e2642a8ddc47b277a27f28a2c88723762e8275bceb7228948de12383eb048548d60b582c0a46714c4b0752319a5a45aa90fc14307ba40ee3f688609fef1f8c3f588609d1b3a347fb90d0a01f4074839820d201d2be681d8af89d9b024c766521d9f9632447ef4b2384c62c8a74ac2bb1d29322e18f87c106ae0e32641d0c11fc20eec8544551a076101457c87f90aa12f9e0398be6815702ac6454c7b98f6184c3058c8298f731d43088c7aa41f33dc64c845718c144f6bc493f4a19b2e5c5dc845b17393ebe7d79077219a07fc8174f67a27a3ecc0ff8f66a397472c1739592a40f0b0ca9e5195800600140cb4fa79f4e465486652058a224f1a8efc5112df546567d3907704063e2a5abcb572131464e9a087c10f7a5b628bad0e103da45da89ec2031f6528b618088db14592d5e89e8f452012459c8a88b57289a28b28b2cc1f2991457604e95e3055200ca88cc10913194246c4a9496a0ab0bcc9844fbd809a011c7de4e8d9fee3a327d9cfb3212207f482a508fa13a41940ff908ea0c345dc83081ff213141d69da920f2c1d2c5683a8b4520ea198c58a4b1da7fa20d458e51158e664f02883d2c90656507c3c59901158e489413098c524c5433e41a8e18a19320d47c88862a16f145479e508d87320f7283ac6650cce2c1a6bdc26706920be210acd7b042941a61ab8496a0a300acb4f503f9f8207ac84c5039a26e3eb419d911ea04b40940f699c8a04b42440fb8f7c9fef3fdc94a902103f64062429c85910a61fea80ec201040e40aa80ad119063200a4b8d4ff783da07a482a40cf83d6033a7aec1eb03d23d726fecdfd285651c27f5c8790a6e4bec52146858d0a33e433f8ce09fb3040c19087f09f5f414480e4fa79f4e42340f58fae9f4f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fc00b87f70db61b844a0973f34420f6c9c681728293075c09ada37002e04d428d93ef31f104d63b1875b0f8a04d470a80170db650643ad99ff05aa57543fb83dd0fc2222c00086eb0aca56fa09ac7630eb61f1405981d9038a07440a4801728ee67fc16a82b334425064000803b1dce4c5c46581350eca56845c392f51d424b84367962f1cc1061616b87e90fea1fdc3f787e107d6517c6ac41358fee0f7cac5813482571fdc36d86e128c20f8400b8001017604acc098d38802f061400b95f88493116412440178fee005c2a3818500ea01e43f487f529a668dc80999dd1446230a2a3c185002e0004256876d0fee1d6c2c999630cbe4c0450d81cd038e06d422785468cbf397402a805116162c546d145938fd21f8442f80170eda1fdc3ad81d10372072c0e7888b089e1f0c19885478fee061403b86e10db60a3c1f08051002e00045f3938d03ce3af46f388d11c0914a67608e931d4e39ec7328df11c560bf42c94185830a005c2a38529030e1fa43ad87e111164b444304185802e04243b1875b030a135c32f851713ea1f1232fc017030a042426b933a8a8f005c294818700fe2fe2112c7e90fde0892294d33b002e1fa43f091cd10c508961148225269912067498e7b0676373a1e5cdef0001064e0c982c7057639aa0c9cead05723a0a00bc1930fd21f8400b80af8f86218200bc0170fc202bc0c981890fd2020420e98f6870f516cca34017883a2a5c3ad87e1015e222c0c982d710ba062442195db070e042c6ff8517002e01c46c1801105ae06246ff8b5d2bb61b3460b438783260b5c05781890fd21b6c3f0810b070e145c00b80811c360f2a1c3c193070e576c54b80c125a50f2e16b840d06e60e345748a9314be4ba41df8aaa870f0e1c54b875b0fc202bc445819305ae062428b810b208248541e5438783262a5caed92d3032602bc0818a970eb61f844458517328e41044a2867283272a5c3f487f70fc2064c2948c59070e0f6c43086db0dc2151a1c3ca9718b2064c00084ad0a524c043ad8aad0fd21db43fb87e110c2569c19683870376113cccc938d129e38f47118011090238121c3d5d5152631ac70a8957070e25dc7604529952e31643b6875b0326159419880af0fd21fdc36d86e10fc2222c430859f12820f6c294818331ee5432294c7f707b61d6c3f0888b0eda0cc4aea8a9318d62fcc70a866d03b614a44778c5f18c6062c363865e98b302bc42e9a3693e7000436d8c58879719cc54b8d930796076a0c9c7630eb61f140578d6d03061b743a18e1b152e1d6c3f0888b10ba367c421800125f2391c7498ea70326373c36381710586011c77f959b2c8e3ba470684fb03e227ca6cfc0010eda1fdc36d875b0dc206fc22781d5066225041ed938d1cb23a246cf82ff18b135b63ad87631ada1f126c9c6e10dbe19cc6cb81da9adb2a5c05780010fee1b6c42e83dd2b4e34e6aea95be996b218457fc51720812a5e54b80af00fe1fa43f092f1196a2bfc4304cb58f862a5a60bc001007639946f892351e052a5e3b1875b0f8a2a5c00084ad1a72305c0e99300982f34e476d8a970eb6658c65a876d03a60cbc6b68c170d9a14a26b6ca97037a4a9269cc0af152e145c03f92f10c3a05f469c8001095a4c040e09999025534e6057807f152e4bc43ad9963281632d654b8e93015e01fc72387630eb61f1400086dd0dbe65fc77484fb009a0054421803b10ba3a9c0b88e98952f075c3f487e1152e2184057807f0e8607640e285170c3a32d40be92112919348e0b581711bc532d63f487ef0c3a4bc40be934c952f02bc28b8a6380fe4102375c76d0eb60cb4a299a4517e502be05786ea801737240059316826b39146ed8e1728e22a5c09a40af8e7e02bc0df873f015e0754ae781d725a61db43fb844f03021fa43ad87e110be4b9c44587c3002e05245c381731726394465a8a6302764e3265ac04b000200ec028804f00aa382c9a58ee7253a385c6c98f1f1a71298e26b80ff1aa505ce000803b1d7a388c0b98d9f1cb23a24737850105fe012c69c49dda5a6000436d8d6c815f02bc39f454794362502057c0af0eb6151c53187e90fc2217c3e186db0e3e02bc0e1876d0eb61b840e28e3d066225044ee4a63815e1d6c5318547838a151a531c6db0fd21f8442f87c30e3e02bc0e1876d0eb61b840e28331128238dc4eec7f707c21b74a2981a9033a38543398ae3219a39742cb8adb1596277457740af815e1cfe77086cd196902be3ad87e1015e222c057960528ee00043f486e10fc2076439f885f2b421f0c0a48b871a46391470b94710a5238cc280811114c60af4a7a4d23815e4b9c337876b1a4636dc2cd92851aa136deb678e789a4702bc33887e90fc2217c3e192e72c0a1b8439f81d90cde1d8c3f796eb1b6e50ec6918073114a0fac9a64db78fd21f8442f87c3170e052416d92e728ee1fbc2cd857f00e23b9c9a6934b00a6000401d8e512b9a4a72691c7f51a461f2435940af815e076c2b28673020a1fdc3f087f50fd26034313876d089e217c97382db31ce5bac038856d32d64d2c0088e431c2e36dc6fe8dfa9c8738dc7cd8a3104d538de3678ebc815f521c0574149802a38dc07a8d92815f51dc00087e90fea1f8442f92e72b422e1c16d9485015e15049e9859f0b2e01c4691801102923c2470b94711c860444a714f099a46) (ReplayFast.packedGroup 6 0x43422a1c7e517d114a62cb907489c7013c8ae44dd83163d9a240c80f195110be32b91da88231fe46e343cb8cae3a6a0a4c87902910f260f7901c84e303b4138412b885204aa00bc617002d0b662aa91de85af20349f042c1aaea3712141c7b109c508fe3af8542847b0b0c09b422f80720b02112c8091c8106b63458576832720b44f041858fc61eba0a4c66d1b3504d607b939c82570eac95540b389fa1372046c68b23ad011627e90f2802f2c6c7f84015901a3a5a008c4ff1d29002e15f8e728003005c00a807900ea189400a801100160004256876b0eb61f8405980451122686c0e481b70ad60f2c952808d0cb22cea022c0150166002c0088001095a197c53a9301036a4a9200ac011002a061c00b95ea802b002c48c812b008a00541e5800b1c22004400084ad0db61b7436f8d1f1ab615049808597036a0dbc0c28149026906160008efb1bee38c4778816f2c6904ae0058e11002a004400084ad17ed01160058919002a0f2c0058e110022005c00084ad0fee1b6c3708d1f19624c044a0973f039a2c04aea8c7d0cb631da00ac015001600440c380170fd21d8c48c94971cea546a00ac0110016000425680152602071c0da81cd0256011200ac00b1dea00443ad87e1002a06140e481b302fe22447608e151c56002c7818011002e1fa43b1875b10921b0c3e28eff14463b44452842b197a08ba0c2c01500163bd40008df10b7a3c0c00b884919d500560058011002a07240d981c71c5636a40058ec1002e1f0ccff8e93056605ce07a8a2c802b002c77a8df102de05cc6d480170002002c77a8501002905ce00881b5039a04ae00580170f865cfccff9a2105aa14a2022c00b1dea00046f885bd1e0612b498080170ec61b6c3708c4d28c22124d008d60802b1f0ccff9a211d260acc16a80f5030900460058017000212b436d86dd0dc2005403b805300aa50440088e473416393c5bb95b9051e58145c2866714362c3a008c6cd002a005c05980110b9a188a008c0172822015416c80510022014c022800b000200ec7068e7b1dd23c0c0b282bb09361c1c7f288c0802b002c00b8001095a1b6c3ad86e1025600540c98517143657640d693ef0c4a376c0b99407031216fc72791c72b72562c63c41ad8d9a00520c9c0150256002c00b861b2cae651c8df949a830b002c73d804b1d26000401d92f5272e0becd1994cb090100560058e47002a04ac00b861b2cae4fbc2e681850a2e023a0c2c001001605cc7818503007605840c1818902fa37c47538e0d021e0b1c55c4173802e2a220a4c72116ce358a09ac00b002e359c32d8e111ab904ae005873e8167397400b941100aa014c028800b0dba3c0c73d8ee91b465112046c05500a2005ca088e5d1616466c02986dd16262c3c046860d28d5023600b86db0dba3482005c00b011a1d6c3f096dc8017023400b800b282201d43f487630eb62e4445188a514461f12046c00b002e01dc04680750eb6631c21395f8811b002c00b807500f218943f48763002e002c5c888a5009e014404681bf2696124c0ac408d8166002c72e808d0fd21d8c09581db0c7e4c342cb94688257002c046801700f215949d286730d4a2e42059c00b009e01440e2934b002e1fa43b1949702b2124c452408d802e504402a805300a21fa43fa86db0dba677431188e116b22d3c5a987212bfe682a005c00b002e1b6c3b187e9114608bc0009497344a19c44588ceb096e3332005c135011a072c0e881b9039e0894a409a5325a61fdc1ef8e150eb61f8444594810166002c08587c3000200ec97782592a3a4e3400881612b5239641608ec8811b04ac09a87c3002e1fdc3ad87e1011a29540ea81d7037e385444581492afa0f6c4ee938d1c6d05263ad87e11116005c3f487632bee2ca46a994970706229411f93e6811b04ac09a9a530fee0f7c059800b0f86000401d875b0fc2023470a888b02924b4c4ee938d002a348c72c8ec9268e3a7a0a4c12b026a02342b29a532baa1fdc1ef80010db656fa046c12b026a005c3f487f50fee1fbc3f0845303b207140a496050ce211ac04683c902e50236d2987f707be1f0c1b9801700021fa43b186db2b520234452822f344a56fc4f98ca119d633346ec8411085e42f2046c7c32b52694c0598001095a1b7437089f7030a2e4c04683370326562c71981ad3416247a046c7c32b521b8436e89f7002e694c3fb83df01661d8c3ad8497011a4d940c98e452b1631ea0c9c0170dba1b3ca358d0c8293005c09a812b34a61fdc1ef814908ea5014a4b4149802e1fa43b18eb3026a0e241c181492b1e2f620a4c13507060e240a441858fd21fd43fb87ef0fc208fc11e8d58829304d43e1812b2b5238e437086dd13ee064c0e281d934a602cc16c800b000200ecd1697111aa6053c38a8673029200549258e6905823952095c13502160614c28812b2b9e07549698592825704d40c282d7021604ac6c9828308361c52141d5f70b2504ae09a81850216070c2b2812b0b25061609a81d703b207140c284710505061600b87e90ec60a0c23681851d650a0ea3d83e10f86005c3f487f70fde604c205934d293a1614141823f26d50f8608583e08b27005c81685479406525a1f0c5171b4105cecc68d588293005c9de8e44826b04d40eb9851026a072c09a801714aa04d40a48e15346e1db43ad81d50662)) (q (ReplayFast.packedGroup 6 0xd1a1cac1913352272495888c5142e0e542298c292b0e60eca0f87412b210e560c8882f28720e5c8d28433072a1d2c3e58883140630aa1cbc4770f6e30a21cacbef1bae308a04dc52d08ee19d49b287b510ee0bec3cb877505be3184631860b0b4a1504a0b89c3139249fc4d589ef2562273450687cb0fa60e5c1ca97d7334251748ec92770bbe126c09888ed11e622dc46f86d10a5650740f8809a9baf114c2398bef886a154c1718a0317dd370e2d38523275d367e86b8fb703e2416237dc2070402411a08fc14313c6370cba9846316724fdc43d8d9f083a118c9c3887b17d2047ca1088351672050c1d089e31bae1d8417b8b870df6101c2518c85135926de229983b136d298e69c8b5d01c518061f386008ff721d43c38a888df320d4aa687870e724cd437c8a63265917b60a1882f10ee2bb4b96841d07323c14a1187410ff617b42038df10c39391e3798e7707992f9e1158be698b31ef462c4e458f565642721d65700fe4772720c3d32ad538f652d81da9c730ee4b498e709c6f060cb918119245648642f48b909c6715946cc4e31a9da051a717c62500fe1872715c16528e937ae04a8dea9c4716144c2470d8a323cf2155c0a50b02172c38689d9276a08cc0cc82ab1b65385e2bf93b496430464b9183f307ce2c842f4876c9b4b1fc43c2971c9b33578c9a089e1299534763c58ca894bf0b6c5ff49db9a3a410a3d7d15107724022140c4671b323694a81819d0f2e00a470b8a5f05d6276c14083a90f5e388c94180c108ce155c3e181e529025474b978867103e219cc1990909c47119ca81819d075206cc0df97810c3e60cc35c4e1b9e4e1b247924e1981e603b47c743a9875206849d04da58182119c17594891b4a491c70bc7bd2505385617597f48b93274c4e189ab33060ef42e44e139aa2055497d4e119a5e220a706cae915c62b4c4c38ac28207040ca284c558ece18f49bc45698f6a15a4cdb997c98a71a3c98a4c5198ae3154629875718a1382e9908b869c0b16fc0994dfd90da458a2ffd685278a185c2ff4dfb87424e826fbcf05270e508c3a095169be3060c4d68ed29bdf5c9c336928c921b0b9423c8213121a4dd26f3c8330e69378e0eb83de835f06bc967472f8e5e3bdcab596bc9abf357c6efc8b11999357e5618813198a20ac43788351b9e324caa699651796114c23884730caa19bc6658c5b1806330c66386d5072220442d286811e2623546608d5f0f5637a46644ddb88d64792096d80900aa04b26ecce8b2ad60b44c43423184624662536c65b14d9373e235954c9a734f3c69c80e89b9312147724dc78732508c782931327093716171839108aa3ffa6dbc7a70e5e653a6d4c47d0d2a4a6a1cec6770b5249dc305865728b2171213fc39d04fd2fb61768bec9b47664c6524da19c2639340f48e2e9b3f20d40a18b8717c515de9e38d1887933a342bb83c89b3713540464d93935a101a6c1c2eb08ce4e840e198ae9adb340c3348cd09acf115c63147d18f421f423f0c78b0fc1358e8bb91710b7a40026b0d8ad048935764f09341258909fe13f83da938311544e04d5b9ca634626acc4631669354e0c888090722115c4418043141e1d54c544a45948a218a48fc8331aee247a69cc0a90ee91e3e40c883f0511174625687008b17162c2e8878e9a474904461437d85860df420a4d21a6d60d945a94cbd832247aa000c00123f132c60009026995300049e14c8b80024ad21e1c00107851636000858c98f700047ad45d38002174a2f3c0010bcd0ca6000832898f300047ec4c7780023faa62cc0011915214e0008852982f0004b344c01800241a25fbc00123250f3600083cc97d30004867448b8002122a5cfc001332d0c8600083209727000460045838002160a521c00114852e460008e18936b00044da435780020d5a4dfc001137d2e1e000966a96df0004936431f80020c7a37ac0010de92d9e000931e864f0004193432580020c925aec00124ad2d4e0008f92969f000487a4b2f80024412593c00122051fc600087f0962b00047254a4580022912432c00110c9028600080a0961700045b74a3b800228ea580c001331d0c2e000830a930b00044c243d580020f5256fc001297528fe0008a3e8e6b000439a4ab980025b5a556c001173d2a5e00097a0951300046ef4a5f800249aa516c001250d288e00091f694370004b7949f7800261824fac0012f7127ce00091f493c30004ba349dd800249e24abc0012e0d253e0009708928b0004b73491f80022cba48cc0012cb9028e00080a291df0004b1d48e1800258da094c00102510fb600083ec878f00041e348c380025582452c0012a0d22460008ade90a30004a2a484d80022c9a091c00102451fee00095108fef0004a7947f580022142204c00108111fbe00091ae823b000408e47e98002489a2f6c0010bd91f8600092028f5f0004905477580021dd23b6c0010ff51dae4198fd08ec70b949ba475b856e56c239fc02b006214ec61046eba4b233da370d03f21c11b7e23f8c408dbb0e6420346dba76e21348b4468b9ea24f3232fd293000203f482246238c465e5c0fc81f51ec5188e9ef90e08b270fecc8c849687933a341e4900f252a40622bbc1fb201d15ae2b58203040e07ec1078f6a840715ac812907b04063e3a2b5c56b0aee50b4839457783de07e47ba456ba04a) (q (ReplayFast.packedGroup 6 0x2e0c25b917f1f6a44943839187258651cc3e189d722722674766854c89cf0d5c24a8b05153621dccf287a92e5a3b8c2cb867509ce102406082df1596157c5718b2525e22bf4577805515b62b4c26a860b0cca46222afc8c710e2149c2af8b85168a2dfc535879d328660a22afc52715de32cc9f589c523522b4a273d72d15da48ccb9c8be70042007c4a1930b03b90d5e01280790986131c16c855f160a21dc03980770f522bb403e966d06ae0c2c1c64495960a612c24a84e70b6e195424a80730c4e19cc2ab856310ee1ea43ba863715da5cb436e856500ea09640ed8943b1ee20bc2fd4637ae5a0b7c33a8aed08ee114c21e8943149a2d1459586371575250e555935514611b7665886dc8b6f189c714449580e6008401280790cde2a6c2d0936525e216dc24a44e780aa013c2738b471c51139e03980790b4219b4571449590ee204c27383ed15d90e5e03980790f521684cf2887700ee5cbc39e9965319e4f54c4a83970e8a2a1c6268c59071a12549a8490d8cc232f2463c6d30daa2dda2fdc05300a217ea3fdc2e123591f4e57e87b191662bd2011d8c7004600948f2873d103211cc338976c8f2f585c392d4a916a11b76010801f260d1b4602a805316662e2c3d893fe8d8b184c3058b588d3f20d42fdc41d0db9160e02a80530f4e5c7a274c5370c9606e4cca44e7905e50a224dc5ad10f220cc68c439f83c2644c0f242339f1207e40fa8f60844f532c113823303b50be6012802b005e00c417c87fa81870414061439791461f749af43958daa2094487434782860e7c3b64343a26e44d436290b484fb00a41cf826b04f9093e6f183da82e72044c0140bd8f5227ca05dc3950fa64e3443c8c6b072202ec7cd80bd0316069c0b985370b2e166c4f08ccf01c2310c23c92bd12da26ac676881109ce12b4b4299a70b2a1a7c9074173817a062c05d8f9b0fa60e54635839115f62bdc57e938d05f6114c66f86d10d0e333c33697570182288c24d8c43029227cc17284790f4a032c95e890d1a120ba44b7824f1b5e33b41a18edf1286268c1cb8d130ae61d2439240bd872a2bf49c6878b08a613a43cb80bd0f5a507c1c180bf285502f605d84e908a64e341ca8afd0fa61e5c552951b199e3e6c66f868718d60e4457d8af710e6310c9b582e508f2267c3d280cb27da64dc4d389a31a12231c51093f3068e0adc0b980bd0f5237b46899269154a4e3417d920f2cbe18447c58f0f049e56c427c9590817b310c3d28f9b3412125cce08acd017a29649078d0f0bf6640a274c0bb072a2bf4635938d0f161f4c43c8537195231dc4f086a51886682424b8aa11399139e1ca87d3271a5d5c66780bb1f3631ac1c88afd10f2062c0d186d10a6e160c4f08bed188616cc2558479257a139c5a584e9256268249079325144a6702368c0bb1f361f4c1ca8c6b07224e3422986d119bd139e1ca87d30346062c05d8f9b18d60e4457e938d066e4af44cf939312da337c4f786a5168e139cb9684cd241e344c34193aa86870e546358ced102219d405d8f9b0fa60e4457e8873271a114c43c82d913c2310c23c83430d4a1a84506920f276a062c2d286e9257a5ec4687434381763e6c3e98395271a21e416c89e1188611e41728c6b07221e2cd0487a314a6062c5d0914512de20a44a183431a1d294e05d938d10f20b644f08497072a68247cd87d3188611e457e8c6b08a62734506c5110f2e2a9489f84c32a3600bccac40bb872a2bf49c6878b08a6067cc2e9a0901761a8c353920f19be1e5c6678ced11624ec46898d090e723b8c89f851109365bb205dd38d08a6283443c80bb05da14f446198ae941b0e543e9985d3412067c9c68afd13ee337c67688b11a261e84229819f2e4e333c57e873f10e620d42088a0d310a342462182e51245283643c8ba51a3216d401949f78f1621e46548c768da32bf443c818b0346267c62189e10da22bca4cfd3ed08f2267c8dc92bc939b3e6c34487a3072a1f4c1c88873237a483c41599c119da451450f88110b4a182c4f78a01162238fc3db8ece91bf14dc0cf86a718411f4e1ca8ca28f6f4774c1a44e78a6e21e42c189e109ce2fb23cbc66d0a621e5c060849b1a751d6e3539840872b0e5422b88af339e1d6c352972d0f6b22cc65044e789ce4e4c5a3475b872a115c64b8ea5072a115c45799cf192a1d6c71288b3194237b41268c9d2762483a39dc73b24491d6e45799cf072a115c3d4938d0f1621e433698432d8e03044fb85970b3a3e6c69c920f0a5230b464a80cb192e19943058fbb309e13548f6861a8da30ba4a0f87ad291e1e2c1c1991904c20cb224dc7bd25910e566358c4f072a126c04d8c6318d61a94b96875a8937126c63687a918ba4e343c5809b18c621e463584530da2316c33698432d8e5d5cc1d99411a7231849da8c290196317c459866518d23eec37484d518cd1b4663586d10eb722cc63446d198ba126c636809b18c631ac4368c4f152637b4b968c650cea1aa47cd8a0318520b9452945df958e1db2295c3ed10c5126e4578c6a8137313c635809b072b22bcca6409ba71a31ac04d849b11023e6c6278c5d116631a4cda8394893731ac457984b18d9026e62f8c6b0cb6189c6278a93271a22bc4598c6d18d24aec57699711bda19d47cd8c650322620404d8c5a88674afca72885e872f032c3d293f30eb6) (ReplayFast.packedGroup 6 0x633c337958726c647948cb846f23920bec24b82eb1bf61f848f081b9038606fc5ed92250062101cc3a80ad274621942b6857b0c062f5c0a783330c8a188a199ca6906651d1636786228c0b1f743f292548bc32e8c5d48b9b177618145d8454fa1a2438440b8a68866709c47e042ed83e209c20a7cf411e8a3c6478888d11e3903461c98519010a11cc8f291c9029e0b6c53c83d700e21f0c0428473286e1f8c3ca936323ca465c23798cf239221d406885a103865ab417694d9065a3b1457942ed96461784193414f810a0bb40a7408588de11cc042838b017e0342176c473286e1f94c6787c31b05053e3ca887505da1dd423994370fc6633c33791e526c611bc8e4854f0bc210ec19981d50386053a2f0c32d0af2489416a971f0e89053e1c4843b202a1d14bad85e1029e5ab22a7c47326c6639a1d6c3ad198e33ecc4f8cd6875b19f42d38631138a268c1d68cc1186666d464943ad96be30f49f68cd886671f943ee8333075a4b32176c7c305d9106664b8c3719ca66d466943ad82f226d471e42ed85da0b9c0708473286e2c8c17587730ffa1f943ee98cf0cde19548f2936308de1c7c8e487950656168405881d508322f7c9b286750c3619142ca83ad19c6339c6618ce50b521dec2a743ad875a33c4663905d19f50eb65ef86750b4e1d1c6628c5b186633346498827075a2c5a3a3c5a70eae153c64e8cf318ca341c3a38aae8b2b2ea45d98bb10eae2eb220cc4970806101451c929702aa1adc2ca428588320a145724abf90822e4251ac66f31d11ee61738383091e1ee2302c47b157d0e4ec2591c908e61e54c67846f286e4d8c8f2866f0fba1f8c3f28393163e1954c428605146728cc68146058c0a377c66846058c0a34546778d0b0b4e184c51a91910e4214e2302c15d157e11dc5928605248a182469295bd0c061ab494b99f12dda1e9c9394abf985e2afa592c67b164a325c23d8c36963f0e4c23998cf0cde47949b1846f30964724c428645163e49945998b2b19c633e461c8c9908f630ba599cd5f19a12cae33b8b2b1a2a33bc9d68d0a965727ac4e1867710562c9462f8ce71862325a592c8b12322341a58fcce51a0633c4663882b10de182c2d28c9b19f6318c1c899d2963327bc2794b1382f2546a418c0ff16dd17ae37488310e66050c34c88610bd65ac48ee84251bfd2c3e0ae9442961b5d542c14b07890a46ca474c8e9217603d479447618ed21d8407f87ee960b05f45444afd88aa46ea1a3c11d303d007e00f834684fb007c13e49f7803e27da46fc01f11bd047e00f811e95ef007c7094281803e0a020d7c01f035d2bd600f8dc895e7007c5f6491f803e247a39fc01f0e7d0f8600f83e08ed7007c3b54aef803e3f42574c01f23992b8e00f944c95b7007c82a4ad7803e4a82569c01f1f912b2e00f8daa9587007cc7a4ac1803e2c7a135c01f04d5090600f82408e2b007c38a49b5803e26d21fbc01f07ed2af600f93c88877007c21d4411803e1042160c01f05810a0e00f82829577007c6f44aab803e35224f8c01f13e1061600f81849527007c5604a89803e2f62080c01f02012a1e00f8ad68103007c04044d7803e135a53cc01f1db929d600f8abc94d7007c7074a53803e3802526c01f1bf1291e00f8df289c3007c2704a41803e37b2518c01f1bc1288600f8a88941b007cc8449cd803e37524d3c01f1ba1267e00f8af29287007c6e648c7803e36fa446c01f1b791f4e00f8dba8f63007c6dc4707803e36c236ec01f1b5d052600f8148866b007c19a46d1803e365a362c01f1b2918de00f8d908bf7007c6c745e1803e36322dbc01f1b15160e00f8d768abf007c6b8454d803e3542273c01f1a9d125600f8d44872f007c69d408f803e32da03cc01f184101d600f92168067007c0194073803e023a029d59f0c6a148c662405184124082027c1f51f0d008e80881f11ed900863d48774803f01cc03c80750042007c027805100a6546c5188a5908ee2b4c011888d153e04fc1cb4023804619c43378ac3185e2b8a1cbcf4903be07742df84732d723dda029c58315de008c24a8053072d12560118829092a008c039987700f263c4247804f00a2090c33a88b115ea2a4c5558a792a9a114c8dd449580e647c4011839791622bd21abcf7f03fa41aa03cc0230bc222c457a8077b2ca0714aa640738bc2008a02ac1bb315d014e41a85fa80470d5c0118b04804b1dec6e140238046014c2cb80250a99014e011859709ce00963388396804701d403c862500e60154012804f0b42130c9b28b472aee125432a86730f0e008c2af8ad300f2679403b874500aa013c03985a1168e1b144018ae91586014c3bd8dc31481014ecf2805500a62b0c25b8b7922fa448c8c1870716d1157e5a18b6d1626291c5bc8b7c892b125439e87d28a9b1ec45c744e791662bf224ac02500f2130ccf280750c4a01dc3a28495166e2cfc59d8b07167a2d0c32c861109cd125603c99e500ee1d143628ae9092a2c345878b130cae139e390918e892b198c8c0435780e601540278079092a0d5c27385a10a9a4d945a392bb0cea2b4c77180550dd2157c5b48b0f31022dda2afcee315d2659453a92f11dc6015402986370abe46242db917e8c6f449489585b7896e182c662455f8e0e38322a6d9651dc601cc03c85a10ada0154029804f16922e5458c94a10da2)))) (q (q (ReplayFast.packedGroup 6 0x24cc25a850d9cda0fbc74e922b02da37920abc06b00d2058436c86d70daa00bc013815b02ae046407183371bca15b40b68e9d07de0fcc736829d126a265426c8eb50a1a297c8b244b58db21b5414f44af86a25c12253cfb308df11bc10282011ebd11be7ba820b20310dc64098a4481b31ecc15783b3161e0dc427580d9134d11068e894db07662c3c44784a72e8510e62dd94c6801b012415f83bb22be04c4a5f88f3001a381a1e5c0190bd909be23c85270d260644a1287d50f8e1f3c3eb8438825f0304c91802da44a063a012c0250b2e33bc32b8025005a04bc338996504de61dc636862719c234549cf8ca508aa0e44220426f810a3052097c02519de195c09786e3152a345c3bc888304de0f2c1409a088797173c5fd426fa7f231b20d5c19d0355063e1c182e7317106361c182e7091e62e49129922825f283c93f982919c100b667786570b4e1b8c54a80250a82189c5df802d08de0f2c6398b31179a2cb46a68191031e06343bc8cab0502306c22d93f904e6153c54e8a151426283c25a84af1276256493f86310eaa0c24999999f016e0b1446e88cf117604bc13743cb88de33bc32b8627177e00941e5932888df2eec012867132ca02146778657005a062c31386b9177e064460a853325fe11ba299c6e32d6e4f8c14a918d2222184c1398c68805b189c35c8bbf19de1b8c01285330bc20214338927b005a0a4c2a591108bc3189c5df94170797231450b8627177e31b41e585cfb4120a0468b93f9182914ce31386b9177e33bc012909d0ce2173c1409a090a65173e3138bbf0d72427433886e30a66114c6139503052641fc2a5cc6d04e63052299c627177e0f2a220c6d326523c4c4e289c31dbe2564a198847156d0f2e68b949119c10bc64388440813f1e4c3388aa680872c0440d82f128961eb42418533034262c4019402599de1784012846705d6334432e852307424e840c59787138a1e2c5084025994a178404f8025101e189c1e586e50086283c2a58d29010a34ccc0784571105152e0218999013e0f2c37386e50a4633bc32e854a808733bc012809f07961784021880f0cba02fa021c0850722203c36988711a52169c46a882123a61b9c372826d0dc6189c699980f08ae354c4418bc3142626ac2e080430eaa149c21b8d1b0c5a66846948d33301e34ac3568a8d0ce64612021c39110e2169c46a8627301e115c4418a131aa6208493f871f2352010c2e78d2b0d1e232438287448d1f34ac0c586750c122f0c172868f188d1d1669894350cf2346a347d7cf02ba473c06c8d808c7322f4af243cb99a21dec1e58cee8bc31784668463584e618163bd83ca85af09cc32e8a3d16b6275c0c5899d135e0b5a2f0ccef0ef6009460a827307951656347863888df077c915846e813f33bc04f8cd08a9f637c9fc409f804a203c291865d013d009663f854f18e21b8c54a865d0049153e3618c7f310231c2296cdcf2e724bda239c52d161511bebd58a9e88d3182c64b441995de022c560440b8f0e20c2200c66f0ad10eb65db847d19410e4e2d286d5105a21aa199c7dd29310946406936f0b8104e6a0b86350a46330a068d7a503c102fec4086c3004902c692f875280f71f943ee97b700f502161c980850f7a1eac3d387ad0f521da48e4847325925bf4b8b89ad016202fc42080d127b238b40e186b91bf6125c20584010ff256f2068c8410f5a1ea43f187e52672102cade849731124d7205fd1c908e61e541e180d129ae675c5718a710fba3e42058c47325925c5c05f87ad0f521da48e4879501620f0c0688ae302f20962068c61b0cde073c0e18bd71bf6125c2b58a69040645da058c473259202fc3b492812e5e19bc3d587a9328e451c9959436810b11ccc6780d1320219bc33886550726021406881391626055442091c908e61e5443e887507060e2455c8b05087611bca1b91e5232e13e428585992456604c3f187c90d2e224cba7846907f626d40ed80b118f2405428e8fe70b2a10641d6825114c231a46288c631092064484d42519f2e094436790eb119e289c45a909b109607ac7cf4203902e3aa45dd414f82f24ae209cc08507265c8c8e484730f2a21d409c814f17be0ccc5eb8b1315c619c4552944102be37ec0ed93451b3231e44f0859304061782199c66f30f22b8c176caa52a35053ec5186b4827302141c9972301a24724239879510ea165c2cc814f027215ec3f082ed3146225c4da8c7903b50bb635b866f15c504e604285990b3604e4acc8070827311cc1c980852e4603448468138829f5adc6d3413988e62f7cb9191c90c36633cc80866f30262f5c8ab8c690c8a1ebc8b3408581a20e4c8e4847310ea633c237943726c6640404295870cde1f743f28bf70272494cba48605080a2a949d19119029e59cc5eb854f0e8a17820a7cb1b0afe2a0209cc473286e1f943f187dd319e19bc042879526c647948cb91c910ea053c5ef8139328e168435a850b150104e6c80838917ee0bec2b693650b3215ec2bf861b00e61dd41858c79301212ac0b082e9241a3cac579807b0272263419986cf1cbe1ff451c87471e760bb47d44a39a0163fb47f4962320091ff6831905b207a588c81b47478e8e3e541768f2c8e8f387475581f11f310cce30d86451fbe42bc81790c71c3a429a0a7d901071221d43ca8bf708e650dc3f287e30fba) (q (ReplayFast.packedGroup 6 0xae436c86d5053e24b449081651bca05ac72b908d008e3aec49a8997026e3b1c28a86f3097200c4263416b8db21b4c1dd827882cb011c75d8e9d0db21b540348e6d05720a7c49a8997026e3b1c6c4814d1d6248ac0b1c51515ca391c16a86f3106a5a2a0a6c6d90daa01a4736829f125a25d448e804b008e3aec03086d70da600ec28088c1097a16e475f81cb03aa38ec0798d9c826f1b54369884f058e1414394406987de3a740238ebb00c21b5436980691d8e213c16385050e52265c4b38414824b1b5c36985bd097901a61f78e9d07fe0fe46c486d90da601a40b183ff07f236243f1813702d604947438069059e0fbc74e80471d7613f402680610a32369c71d80f7029a3ac4bd384a3297215042b08e57245a367209bc1251d0e01a416783ef1d3a011c75d80610dae1b542e685f91d6a013427e84db132625ac4b291fb075648ac6f28ad51c7614646d34125826e01a41f78e9d07fe0fe46c486d90da604940b1c76d17222b1c9158e571bca0eec13c892112be0a6a092c3ff07f236243f1812502ca058c0b5ceb50a1e2b3a0b2c0eb059e14646d3870d1c76054407980ef1b3a37041a895e282c7011c75d84fd009a01a41f78e9d00c2362436c86d3029a3ac45938ae51cae48ac01c8de511960eec937414d808e3aec27e804d00c21b5c36a86d30076582c0378963132a25f426d84bd0c1a16f42098de5075648aa034c3ef1d3a0fe46c48165057e0b0c0928e571d0e09841a9813700d23bac0bb86c4826f055436240698616267c25440479b1205f40348047026e39b41f78e9d211a059416382bf05861f8c09285e91d8e395c743851b1e7a4894ab58261164e18841c086ef190a498a09bc0471b120ae415a82bb026e3a7472b8ec7108217a42f983e7155a146c1ea413785720aec74e94b11d8d011e02380e182fa2fe2023c0e10db21b540238e6d053e24d44ca80690dae17342f7815d0be63b0c75a84df0ada15bc6e0948f1e62076a070c6d90daa011c736829f126a26546c486d701c217342f7815d0be605347618eb51d8e137c28d856d0ade26146e040e18db21b540238e6d053e24b43b2804b00d2379401b817d1b121b5c10c8e21022222e40488097012a37046ce80fb044203840e797791d7e058c01783a50b7e3ac428997ad0c4203e42ad8800808f01a46f283ef07f20ffc74e908d026e38ec0b596810432388408880371b121b6436b81710fc62d3c110800b1b82395c02380972ad609841649573116e0bec19a88d91cce36720b8c0611b121b54369861b2026210c3fa84f9082a3b1c244896282d704dc71d83ef1d3a0fe40348de5006e018436b86d50b9a05742f98eb5009a05ac75884fb09b625ac46080eb306905ae2f4817d1b12144c0b58ec70fea5a220b5c03702fa05340b5899301d62594039829b0592395a0b5c5f31d6a0134030814d09fe5a6a09bc3fb1d5e01a41f7908d1d3a37940be821d026e3ac4289816b0bde3b0c0fd977d1226245c4b589610536395c0a6817082d705f41e681750c4104de0be821d026e0fbc74e83fb1d5e01a46f280370b7e3afc0b583cd2226086c421804d2ae23ad21e6c1e703da5104710421b843a018410d929d0a063b1a10ec0f71d0e0b2c544416b80d2379401b80611b1217bc0ae85f31d863ad40fd804d09f64a7407980ef1b3a38cc6e0413787de3a74034908d07fe0fe46f2817d1b121b4c0b581370776395c10e876d1a322b1c37b95711d8e3ac475a86f1130225ac0a6965e843b0b24130817d0fc617a45c381e7043659fcab9421b8a363cf431080eb02eb210c8894171b24a3b1a0b5d22522aa395a0b2cd8905720b1c15f8e6d1d8e395c1fc83ff0bbd058e03094b482af52d4710414d8dae1b542e685f31d6a13fc26d4069829a01a474e817d1b120acc15c82c7057e39b47638e5707fe48ac28d83cd00e617a48ee414da45605f46c486d90daa053448e829f1cda0ffc5c885e917f1053603483ab1d3a0184d2740699b122c841f583ef02ba48aca6e861a80c31b6436a806900c238ec0b5817102ca379474e8e0307de48ac73694ab00d71b64369814c80c3018c03486d90daa018475d816f02d205d46f28e031d3a06cc08c83ef07e63884736829f125a4bcc035414d87560f4c10e406b9b12072c0e38ebf1b3a025405b96590a823ac490283c680c3018402d80690db21b5c36a806b1c06058c6f2814d1cda0a7c49681b30a9505360ab806b1c06059c74e81631bca018c030805b1b121b6436b86d307e20fa41668eaf039606cc0e38ebf1c4236740ff8115012a22dc45e88d911fe2424aee9659016e05340cb82fb1d62150433085cd0cba3904289885517aa2f4444894b1271d055e0358e0302ce3a740ab8e6d059a145c529415782c63794030805b00d21b6436b86d5053e24b449788e702ae370410d854b9c42045445c80950a67071c6ce415782c637940ab80970a1b06cc710421d84f2395a0abc1e700c6018402d86d90dae590c45c8eaf022a0874710406b80d6057411d406b80c2016c03486d90dae1b540ab8dc100d6043409081191c42379404b816d11723a7449683ef096b0a7c736406b80d601a40b08d890db21b5c36a954b2a0a48642e685e91d6a2e4426d899312660a7c286415780d601a40b08d890dae1b5407d81572a96541490c85cd0bd23ad45c884db1326) (ReplayFast.packedGroup 6 0x1b5436989e5118203cc07a8e3b1d0e2a1c2228ec710861ca20a3c06f1d6202e40c182b315123a1c16182c5057a3a747638e570de628aa05cc06f1d62011c7018ebb02ae05ac6ce81651d7e52dc75a84fd0172072c4ca8e3b1206051c15a416b82ae01bc75880471c065bc40e381bb1d6a38ec71084fd1c6202e20b2c6cb1c7614340ab803900de3ac428880471c0601246c486d90dae045404a88b911f6170c0f3820103fa3b0c7118dc082af17340378eb1008e380c2ea85d71d86385c75a403980de3ac401b8de50072395c01a8d9d029a3aec08285610daa2bac28880471c065bc45e99205099625fc75a807520e23b1c2eb8e9d24a2213c5aa414d820a14440c18bd300e504962e68ac4812f011c701804900c21b6408a80370dae18e404b8dc1026623b44b580910daa48f4b0981e71d86629cb4e80fd8ada137c75a40f78db21b5c9c440b98dae1b542eb84da80df01bc75d86d30dae049428084bd0b723afc0b88de5008e380c36a81bf1c4204540e58e3b019e03dc05c8eb481ef58c4a768174817302e4092806f1d7605c46f286d70da6140425d8541097a16e475f81cb1c76033c0238e03037e388408a803b0092018436c88850a16451c6e085a11b3a3c3404b810b117222dc74388e51196236422f8375019902e6092806f1d7605c46f286d70da6140425d8541097a16e475f81cb1c76033c0238e03037e388408a86d50ada02cc75a88850afe370476185d528fd01be09286d70da601bc6f28517017238ec0c3810901ee12ec25e85410b7e189430e8ebf2a9a06e41c340f78a2e02e471d8187021201cc159806f1bca140c27d81571d8e3ad44968ae92cc6248474e816b1cad02e605c80cf808e053470140b98a2e00ec0238e030092018436980b91d3a06241f086251d0e210c42e80f71d8e140c54c40b980de37940238e030172078c75f40b98dae1b4c09280cf1b3a03f42a084bb0a063b1c2ab80f300de37940238e03021e01846c4968701720eac1dd82fb1cae1eec2e940fd81e6011c701806f1bca043c01d80fd09f63ad44428dc12d225032067c06f1bca145c01d8061038615949d28e210ada075407e84fb1d6a22140678dc081fb011c701804900c23e0407e8e87058e05920eac7ab1b1203dc0778e871b821f042be8c7881fb011c70180491fb501be01d81d51d8e140c07e8e3b05763a740238e030092018436a86d307c23a1c16280f700de265c39342bb81fa38ec36b86d3024a07547638503097612f40c1803b0daa0b1c15d8e870a2e042c54490a505a239b472b884b27d21ca4151c9971269086e30e88330c4903f636986d7024a075476385030976071c6ce854901f907560c1812500761b5c369851b03aa12ec25e86c51d0e0a8c74e82bb1c76042410d42bb8586011c70180f70cc6595475f82b5837e3882151c85d14a9086e535862483ab060c36c86d300da13ec75a86c51d0e01a471d8157021224b4b3189211cae09dc17f8532829b07a40f881f51c42370411a8ec280d3060c5738068824b00ec0238e031312260449988e3024a38ec0a684f900da140428184fb1d763b1c75a81d51d0e086c6f2821d01fe04146e08d9d03e20334b378337067615b47368279a8fa00c47e5421b91f2011c70180490db21b5c087821b116e079c0f8809113b2370210ec6d90daa060c79e84b483ab053428181658f863b1a0a6c1251c76260447c897d0076011c70181d5043a37940a6816504f1053610e8de5007625f40a68ebb008e380c024806100de0acc1518e8705860b1415e8e9d1d8e395c42e83d32b650a8e0238e03009201844be803b00de0acc0a68ebb043a379414dc183151109e67158e20843b00ec4be81251c7607544c088f90437011caf88e0283ab011c701804900c207a40f881f31c423704757946f1d0e03dc03782c3056e3a741f48e6c829b049471d897d11ee011c701814d1bca043c2de973a82eb175ca13416581e606ec6ce414d9302049471d814d1c42049471d81bf0d963afa0a6c8f9008e380c03081e928e904964c0803b024a053475d85bd023237920a6c187131224cc0ab898112d6260c36a86d30212145c039862520260acc42185cd0e52509c7638eb51e7a05320abc6d50a02140c27d8ebb1d8e3ad40c381090e1a0536b3181379cda4fa472b412592fa23dc0238e03024a531c6f24125930200ec08cc0471c06012436c86d7038e06cc6ce8e21012a045445b40fd83963afa034c6c71d85011e0348e6d026e05ec02382bb056e3b1c3628e86808f04dc02382d30db21b540348e6d053e247448981191bca03f475883eb1d5e14446d380711c76041407f8d9d1b8207dccf540478db21b540348e6d053e24b449080fd1d6204dc0bd80471d761b4c72b8e7f05f604942828ec70d8a0b6c743924d05fe3672092c6d90daa01a4736829f0da604dc08c8935132e24cc6f2803701fa3ac40bd804b008e3aec03088cd01d627c476388490e51046609b80691cda1b6436a86d3023248aca7883ab1cae0ad4a5640fd826e01a473680fd1bca04640a682b529e2395a07ec0471d76140409b83eb1d5e01a473680610db21b542de8125131225f449988f7053e0a8c15b833706823a1c6e080fd0b1e055a09bc0691cda011c75d86d90daa3a7415c829f125a25d40b28de5026e3ac40b8c501024904de74e80691cda))) (q (ReplayFast.packedGroup 6 0x22bc4588bb915362eda22cc5a51416135430592a2888b0374019436d85e62d744ab836c88830e8cc5b44398dbe3452103c46f041a083c1038f52884f083c1068f6488333dec105901e882715dc26543f18ff218021ead17904163ec21e9d10121f20ef48a143cda2d60e1e80683b922a50e0616182b9222d0dd612081a90ce50d4e17598ae867b4f347e78f4703ea1a2a010c87700410cd603580cc80af015c7d6431188766402169d2a90aea506a168c2e308b219f40c891e914da10dc46287cb142e295a160ca4118d10afe213925b05a60cb215dc39102e50ad6b91944103b50aae38e97430e2d0a7e4c589592866212c55b4185821254740c242878c36187a141c8a70d62630213ec14307da423211fd11d0d6e191c5f4422988ee007210ec6632fed07fe07387ab0fdd078e0be861c83ab16cc25541878a3e21cc17293ed0f4a4a620bac7e5207505c60a18418825f6114097416b906617fa0a2c3a30289036624780d882cb0e6422041638ee21d820a9c8330c32022c0a9986a82af4b2c8e5414d90f20b020a3c6f50529051641f8282827f1d9c11f413783b64c340f241259b0e00946bf411985ca11eca17410f8fba5122080c101209e422c0ff915882031bec843820d202d03f61a8929281ef161c5a9876111dd033e4198ef8819b23bcae540b99e42327205bc2b904ba0edc0a289e8812f04cc911977c812b04a40d8409195ae20cc9df8607162a16bc13e858280df216c56f406dac5624c45a8406b8f5a23843e2406984c60c444a0406185a2139a023c5610a2204147228da4807301a46f2806b1d76055c03680cf1c7601bc75f85bb007236740da80971c4100e60358ebb00d237940378ebf0b7601b40678e3b021202dc0ab80471c06043c01c804900c21b6436b86d5087218e44768091012625ac6e089d901fa038a037c06f1d62144403680cf1c76157408485a10ada01ac75d8157008e380c0348de5021e00e402486d90dae1b540e78d9d01723ad426f898f117202540dc8e20817315fc05c8ec2816f079c036c0471c0601a46f2810f00d63aec0ab85c311f601bc75886d500da15b40598eb50afe3b0c05c96f11b3901b636b86d9008e380c0348de5021e00e402488b90eca01ac75d806f1d62144489f8d9d0872024c75f8dc10aba5ba2035c069019a02dc0368dc100d601bc7588f9d14a1033605b806d1b82033475a806b1b3a01bc7588511008e380c0308d892ca65b244c2855d1c4208a475f8deb1d8502de0368dc101fe033475a806b1b3a011c70180691bca043c01c806f1d62144402486d90dae1b542b685851d86176426f898f1326265445c8933120602544fd90f71c42079c1068e3b27263abc0c3833706c201ccca48e6c80db033475a806b1b3a011c70180691bca043c01c806f1d62012436c86d70daa03b404988bf117224cc4c781010ada03dc05b84d9019e3b1c0368e3b053e061c08490b71cd9040636b86d9008e380c0348de5021e00e4024806b1b3a024c45c88fb2be2011c701803900d23794087806b1b3a012436b86d9012622ec46e80cf1c76499cb2940cd80d636740238e0300d23794087803900de3ac402486d90dae127cb278ec30172599c2e680cd1b82024c10592dc819b04040378eb1093e01ac6ce964f1d8602e4b3385cd296e3afc0238e0301fe4e9c2a080cd03ce08047988e20820301ac6ce806f1d62127cb278ec30172362407580f501da4e9c7438dc10aaa03ceb0688c2819b01a46f280471c0627ec47d86c125e638ecb3e96c91c4102e60238e0300d237940878039009215b42c08dc101da024c10580f6816f1b5c36a84ff09b101ae0378eb10ac201a46f28511008e380c9f284cb00565ae405b8995120601ac4fd80cf1c76061c08082870c4901ae0378eb127ca00ac03585610a22132cb5c879105b236242e68e450c360c9cb8540b780de3ac4b788eb527ca00ac0358ec709fe1b5c36a84d90ada44fa035c06f1d625ae417d810500d237940238e031b12131472b806b124a23cc09883bb1d3a062426b406b80d2379436c86d31cfe54247368c1d1d3901a60378eb10a221b6436980b90306051c0348d9d0ac204140a693e5099601cc72b802f2c825e0417d828b04ee52a410e406980de3ac405c81830a22011c70180610da603cc0348e8702161b1454490a505a204dc7638e6d1cae24b449984ff1242240475a96172e7a0eac2e696a7027d01a6079806700de3ac405c803906e601a476384ff1d6a52dc24f96851d7e593c2a08ec300d6236408c86c11c7501ae0378eb1016e5abc04a8dc105563882034c1470172060c0378eb10a221b64369806b11d601a4039821d05aa24b472b8921233901ae0798067028e01bc75880b90a22011c7018933043a042471d80cf00d6244c60c40698172042471d80691d6a033c07f8dc100de3ac46c4966f019a15bc19e833b1d863abc7368ac5088a17941fa87f480d701bc7588511028e02e4499821d01fe370404989270072011c70180491b121b6436b88b7021a5e04035816281e7051c05c803900de3ac428880471c06012403086d70daa03cc4b5891d026e3a1c07a88cd13060594763821d021238ec0348eb5024a136a0b2c1470daa1b4c39341378172060c0378eb10a221b540858a89214a0b4409b40f3828e02e401c806f1d62011c701804900c2) (q (ReplayFast.packedGroup 6 0x332054c50b2981011e7948e1911d2004c87380eb1c9a011c3af87730ece02a42be8b2f01ca42c419b818101e6142c99f84a5110a4fec42840f38026439c033806533c21cac4f2891d0541011e7948e1911d23934023859701e5011e0238f291c3223a40098e4d110a230cb0680f921620b2c1339809056103e600990e711d23ca40c08e191c9a230cb06856d21ba019c03299e101f21cac4f2896b2c7e136486b849909910606425884921860f8487040f99e5223a470c8e4d118658342b6801321ce019c03286e30e4e27944b5963f09b2435c24c9926808f3ca470c88e91c9a0d34461401380261f0c4744013802639342ac804721a21f0c85d80f11f1e02740c080f8808f1f0c0098559217603c47c7809d008e03e6ae5806d8b9623f2023ce4d002642ec0788f8f29961594871804721ae018c032833700da09d485880f921562d44496891d0eca25241bc82fd219607040e9907b1fc6044470240f988ee146407c825d047a106c8614275813a0d8c1ae89be847b03e4a65856521c642ec23b8e4d008e435c12e83ab027a3f8c2df823c84bb55ac8d1928a80db0b3c16d82d52162430c855811500d9060604e836506be26fa08ad0ab21860edc98c81d32195004e0098f8f01e21f0c85d401385f6018c72687c311d20604ae585870afa0c9c19490ab0026432c85d82cf05b642c405b90c2802739343e188e90302572c2c3857d0652432c19390ab013a172c86e95e303ce0bec28c80eb01f205dc08a90330026442453c90e11e963f8a009c7c311d20604ae585871c9a15f4193832905f6146407c856d215602742e590dd219605dc00990bb00c647ec86141819c9a0b9c0c0857d0fed06063e188e901821f0cc7f88e88027019c032895d12be25ac490827528c6096c00990b109b21c0c9e04177877a0edc7f1818121850456865806301d608e42c7817b02ee434483d8a6111ea3f8a059d0b104ba03c47c7837311d2027403280eb1c9a439c19d90d72d720bec230829d066e0ce42e595cb2bc6434486e99e10ada161c2be81e72c7a08e4194907b2066432c08a8e1d01663f8c48d90e088c30dcc47480f11f1e0274b5c82fb0ac214440338e4d125a24d449089951cfe1b8c26485092ca2126486e99e109b215b44f095ca853b53ec14e90dd0e063b6219dd0e7216203c47c7837311d2018c03386e70676118417d82fd2996432c0e981d9038215047f190e320f604442df94e9097d118687387252e1d0cee87386e70a0642c415e833706763e3c230970f1252265c393870313766782230c2ff1e520bec19b833b1f1e572c2cb94ca88bf17a455f4395837a0e52227d52926a61f12224c6d3096e148c3bd82e30b4e21cc51e827309022744cc188991191109640680be884746d42a2830887fb036c56943dba4e2194a1cdd21d0ca507c67e681f11e9d0156232973900a90e560df8240815b15ec056405580aa525a1bac0f506f50d4e17b803280ab0154040c425027a2cd202ac055084602020c4cc8919e219ec67c408180aa0e6c0a1887b010220cc2af85b71bce1db42d7871510f60694a1887f714d6166c29f40818e2a553402a839b01025cb40c4810b2482113c5fa837483131074040972d0e2a553402a8b3503120424082824106a60e545658672872b0154b918be30e7260020c4c055023b29ac43340818736050c43d811d00e614442cc8ee3012217ec3b6882f0d765d942248461071a0bd40408eca823b0e6c0a1887b0b36042c04885fb0eda020441783db0d761124230876905ea59b414740918d66387c57640818736050c43d876d10a620bccfe84490d75015602a9387073601541ee81892bd501560c195eb106a060c0a18081073602449d082eb00a902469fb887b073638dc0a1811d0eda0ff40c18517072a278c0d28bf91232179c2d780910b3e28345f143958a2e111c1ca43fd8306145c90d956905ee247c30e4395830618943e9861c849b042caa040d981b22c3c1d982ef05e60e946d94159872a2ee40ac824d013e2ec47138eb8813f2eb41fe8baf0c1605641ca8bb9013e2ea44578677177646445208bb287fb09340ac8395177222bc5dd86ab2e5909360ac809f17522eb45d583fd14822ecc49e93b1176209345d743fd872a0ff20acc159072b117c1ca98d717610e562448bb708de2eec22f809f175a169c8f287a908a611c42358b9d1746280c3c7967117362ed423b8394891311bc5dd8a4108bd11be22f86f927e9117e04f8ba9175a2ecc2378b9d08e212245d8845f177619ec8c8954d27f9122623798cb173911be5d98085172e027c5d48bad147a09cc64789d70c0a2eac4d78bb1233e19bc8df8bae88bf2ecc0428b97013e2ea45d6845f13ae28f4c698b9c88bf027c5d48bad133a26bccea919f17564d945d7409f88be11bcb9c8bbb115e027c5dc446f88be49ec0ac445f975a11bc5d785a508be1ea45d1848915362edc413883b140659c49488b9b08ee134c335987d30b21cf42298b9d22c22eca244c46f08be1e245d18bad17720564332972d15da29049a88477176600843bc82df17022e742f58a030bd911be22f87a917462eb42378bb902b24d94934953514822eac5d88675176660a43698779138a2dc45b989b7173511be41c87893276494c5d8936508ee2eacc1489c9256219c404294d5172e547c5ce445f9776) (ReplayFast.packedGroup 6 0x11dc2058453089e03cc5fe8c99192a327413993b1221a324c36691c5036e429a079c08501e633646798a03104e169461e890f0196372a079c6d331b2302450188270b4a243c5f840ad810a19bcc448c0727aa1cf464b8477323d02ae42186130c8a6264672402182b2053442180210c26191429695350d56021464b8cd3180e0e4417184550a4e1b24169402182b221c40a68805010a00842968c07192e0e441718455283625b44b888c501e647bc6718cc32dc619c423b873d323d00860a687a90f0e02140ac8843075621d432b80212b8229c49d1883b2e72280cb3888a3205a07fc1f483eb112e09dcc738671197d008632b85a7029a1ea404281590cfa20141d5887510765ce450196711146102c0f88671004202ac1bf85c50a4626a461991b1192500863d4883b1146280cb9c85a70f0e189c43a956b089e2064caf99b30042147431889c31356170425693811ede101c3b685f7209102ae0ac867d029a1ea432b883b114621d4b38840b03e219c423b8a032e72189c402884301560ec41dc8a49192646449c885d1193902ae33887a90f0e021405680ab10ea26d4cc690831f3e07ac85f40ada7c60744bc79140815725cc83380ab015a00820f8c5a70f0e021443888430756633c39e844f04f64f8ccc68a9f031606f43198c8303e2270c4ed884507760ec47318b8c84f720148a78ef3221a21141d783bb25b509de16d87871a4a21d463d857f0b2e0be48d0971f09861c041eb414d829a22c41d598891a06376c012414d810a22c45dd88b1182a329422a839105c6210c43a8cef1ffe340c33790910e7a1f8c3c38d0b053e09cc3be98d9127225b41838477040610dc1b987ad03160db40a696990c9909d6246846b033a113422587690fda49d2131ccff25d6098cb9c8c9a84c7098c17d8cfb146620ec13a9857244109d667d8cff0e3e1c8467e889724a63bdc085982e84c7021460541e1810604140f0411588aa1e84348951f022a4ac43be8a25113a208c68341158f42045212ec813106a303a012c0251a1504e60c886950e9e15d409c423d9e2e3cba100cccd19fe34346758ca11b522eda0f7c46b19410786a20972303b9074e6508ab11a19027604e894721a616ec7ee4181906a0fac7058a07182d05de4168d9a826320d4295412788821fa451d82f300650456171852710de547c8d592b1143a1f32079c8270b521d442ca40e5904e20141c88c52819b313c1378c5c8193021460882e105c63104c718ca0818755dc66e40b38ff20e8c0938942813b251c2dc85bf1fbd01c60ef81e1245661a2036c8410e69019e06088ac80cb33fc650826f19b9014626e84a700a23df2031c0631ee242140fc906e80c7018c7c181ef1f45018e0f582052185011e10082051ec9004e7d091530416410a008c0112162011c0758e4d00ce42ec0788f8f013a004c0618275194d004e3c5804700ce42ec0788f8f1c9a018c0668067002667f2031c071215601b402380c10f160bec03390bb01e23e3c00890b10026439c03180651c9a0d744f0832d0166074c0e0827b1fc641ec49288f32fb101c60368067217603c47c780471c9a03046cc82fb002242c403280eb01e60c8c19b836101be432c8688379129a252c478892b08ba10ac83d9713037640cc0988fe280db019c85d80f11f1e011c726801300da561c079406d8756019c85d80f11f1e011c72680c11b321e2c00890b1002603ac8558115059a01b460f807102ee432c18a81c1019a0d84122406d8b321444ae597db06c25d2c0e083ef0489019e00890b1008e004c873806700ca03ac72682cb0f821ef40c0806d05f60e0c18c830f063a030419090ab219602cc39689e7124209ec13b83ab02ee096c21d82b10a16045437482be81671b8c37384a121ad01b63e087bd01460b2c2ac89bf1a4635ea008c06d1f1e039406480f121760a5c023801321ce39343de81810022437428580b3061e0c844328579094a5e7c27740b38026439c0368f8f01e242ec0c080471c9a1f043de80a301ca0d0486880c9018e02cc08190ab01d61fc4b5c85650b2e435c37e86e71792351c2428f05273265949c690ca81cb01b47c780f12176011c72687c10f7a03942b091df18f1039600990e700da3e3c07890bb0302011c72687bd0f82028c033806521ae08f4855831901ca098c4df423d8dce2d44151872c81cb0c643b740b780c6019420a40b380da3e3c07890bb008e393419b80b70f821ef41c180a3137e5ae417780b2816f01b47c780f12176393402387ad07c21f041c18b930aca187a059d0d7008e004c873876f21561b9c85581150f2d01b602380131c9a0274036870333c2172c99f80b321760d641a68321137d02ce036801333c2011c04e85cb0f5a0dcc023809d002601b4cf085cb0e064cfc72689e10ace1f12036c04700c6393407280b3218608f4ae5857d04ba42ec03682fb064e0ca485580b7219501b6ae5857d013a01b212ec0472b9615f404e85cb1c9a0c8447e423d81660394023809d1c9a08f485d834d137e0bec18c90ab022a2d9211ec3370166430c00990e700c60194a36891d12ba212c20a40b381ca011c0758e4d01661f0407c902d061e033207cc09d069a0e0c4df40b381ca0a5c85d8047013a004c05990ab23fe1f12079c09d23fe572c2e580cd0afa0c4c47e40e5808e39343ac87690f5a))))) (q (q (q (ReplayFast.packedGroup 6 0x466139877d101e1b4c22a82e3072221bc3d0915b326e5e6428f89c102324adc4ad83672b8623242b88ab7078203c44bd89d1006e05b44738eed2865098ecb286710401092e398871b2ad64922100c0852a9a1ce47718bbd00fe5ac4289938e83e3376c65241d383a607be37c80c283a7032406183ab1a1633bc0128d03325628d467c8ce127622a6c66840c98756030c0648158822b074c91040c99026021443a8dcf23e26594aa680770ce219bc0eb81d90d6e1ae49ae883300fe033c2c28abb06e2554c8e18a591696125c5a097cf0889030e0428021075621d460880c30cea0454338866f19d6333467f89d3138a3b7c51e8d070f1a20640f88d15053e30bc16f80c905c611dc9ae8775075a1ae40f795690a6a5db20f8c021022a33ac3388ccd010a30443378cff018619d44e989c51dbe28f468381f102b209dc8f241f1804204546758671199a0214608866f19fe030c33a89d3138a3b7c51e8d070f060eac06486b119ba4fac68688371b6d074e139877d101e0b8c22a839112de25b476f893b12b246d4999999f156e0f0428182c32621045608a883b010a00846088a030e7a310468387870f52494cb9c98cf05c211dc65084532442547c38f896f0f8a24ec55a4115810a00846088d15022a34340e981590e7a341c3c387a7319e114c0f782e3276611f44b7922112761c7c87d933283a7008468a81d3194202146088ceb0e7a341c84887e303e2337451a859719fe112466641f1810a0084608877d0da603243d082f1191e33fccd18ccc822b008467580211a2a04540e98ca1072221bc0618675102207c467f992b146a33d4322839319b907c64088021018619d468a8829022a074c650839101921b5443785a70cae235c789829f0b2e33720e9c429054104560108d15018619d40428c11022a62242358e8519fe33ac683827333064d84666411582b232841d689a52765030e01081f10186092c0e981151a2a33ac0ac86710cde07440dc8ccd19fe080461784772f1210e20e9c0210496345467580c302b20214608870304c619c43378ccd19fe30bc6e281d284c7092c08ac29301860564010824b1a2a1a240f893e319d65adc0428c110756341c14a8273022a444432b866319fe5554666424b83e2092c0e88bde84971cf406181f127c65adc0ac8085004230441d58d07052a09cca9a811599ea1914341910e818700840f8825504ae0a8413a8d0d018631041d9873729b5030e010824b19fe098c68a82a104ea34340428c1101860eac57e847b104220ac6db8cf509da045466e42a1804261dc65042758042098c68a88290daa092c67f8ceb0cae169c40880c310e203241c88f1311ae52542cb829e84c700841258cff10e20214608957704ea3374650839119d660a44e189c92562547c23b94cd1a1a05cca9a8cf483e3008404281f1049633fc06180c9182233ac1318671199a1e0c4e989c513924ac414f8d152aee09d466e8ca127d6547cbe98d0c853f00846758ccd010a304476f8a3d1a0e20643c6878307560a746868db70e1e1c6214ec6d50f36171a143c83d1b6d098e01081f1049633fc6758657010a030c43880c91822098c77e828719ba149cc1488c52a6a34543d088d30efa341c149c81921210a1e01081f119d6165c04295771a2a092c67f865701863bf40648c11199a1e0c4e98c2f138a22542e340c38cf619e40618d1484c733ac32b8cf50cee09ea125d92b146a067c3378cf519ba0a4c33f827a83e300840f8866f04960a1caaa8262850f07c4337828685275c9c131cccd0cc633aa125c02103e20564337826319d609ecaaa873d049509ee30d86452319098e343868319ba46fc67a424b804233340f89889194219bcbac8159010a304468384c9147a12dc4e8918521aa474c0fd951e83e30564042802118220eac67f867d04961b3413b8263194233ac0f888191a0e09cc16b8ccd0ce245ac8888293052a554ca8180892f5e0e1a0f8c02102b233fc13b8ceb010a30449b381f11999074e0e9843884c700840428263182109de0108085182207bc131cdc519d5092e010815919fe092c32b8cea8497008433e80851822438c3388ceb199a37140f781f185ae479468340ad8cfa1a246814021815a612c010403d807a547a056c8b101590536309865732b902b605683ab1a0607c4668814d015a340c1d58024829b0eac042814d19f221041318c15015a340c32c802130ee32941c888190e5e3444412824b273e33847898cee849720943c180ad1a06148c420802102ba11541c88871100a21d435684e1188a1fecba8896f11ae062ca8f85a308ee1db45b5824b074a0ff2131c6d30daa342c6db8d10829b0084c3b8ca5072202b46818085100a0eac413826319a2656c36986d50299098e0568d03075607c633880f2829b342c688883f1b6d03ce39e8024815b00844028843010a64ac51a819f311219bc4588ca5182a33e4670887307220b8c308882726da33443c180ad0f4a1e7462292091a2102b628f8cf919de186c2d286631de654ca055c391309100860108159029a210c3d480ab015a3394131808510324794605935f08a611ac6638c9b0f0621cc1c88a032ce21e3c61d847719fa64c436a896d030e05cccde40ad829a210cc4c861b015a0534c4c87a90f0e05641d58875010a19bcc448401312a4f54c67873d0fc6) (q (ReplayFast.packedGroup 6 0x50c51f8e0b233100fe05b88b3066e20ec3d4984b2522494cc2f926902b211dc06b80c30efe00fc426863b0226191466e861b1de6061a089c14330960f2a01fc42910fa02ecc15803e81af20ec9298477252219d4c2581590f5249a4c2f80b710f222cc19b842910fa14c43c4858d01ae044c08b8a410c8a337430d9944822f21f421480bb31ca0b942a9896f2562268c50c8be518ca33645c087a501961d242b941138176056443c87e30c8e18ec1cb84751f56422406581fd19ba382c82640d790764a44c258879066e16340ac87a924d2617c426863b01ae17ac3228cdd0c36032c7df40d78bda343427a864519ba33d430d9852818720ec929847730960b9419b8ccd1482030c064c143079500fe3bf8187007e3172061cc5b215a332205bc8b3115e21f432a86670cca2204061878b19d633bc3d4984b31165cb405b839726a2330a05bc87d115e22cc33386651102030c6758cef15da11dcc2581590caa15a43d48a410d9a1afc0c599b7288e213405b8cd8818733ac32a8cef10f20cdc214984b0ad2622cb9681591986338c66987890b1a032caa785ed09ea33a423a8f3e816f220436686bf0cca199c3bc80b7018627f462f40c3b096056432a85690f521e2c4b889111986334c298821303160e5a00cc83b24a64a44c4585693096201c3bc87e50ff20e8c1f18a4d0032218421986d10c921c7caa181d4816f22bc1728c6d170201de3328cee807b12b4217401d818600dc4178813010a07bc03b801d007a02dc9b28401050608a460540b7818607bc00e803d10264d7c04281170cde302c6638ce5191e335a01ec43119f5007603b81ef0186204c01b935f010a00746068ce719920b8c3318dc50f060564abb8a3719b230f433c9329138a27248d692b1007a341200ec077072221cc0618813006e4d7c41780850da602dccfd80c905c611543be8273003a48fc23b8799119103266018c07127a301205bc62700ee030c409803726be20bc042936525760a0c33a8477003a300c12e8c0680ef07bc0618813006e4d7c4178085026601dc6068c03180e24f46078c050cea4aea03bc0c3102600dc9af80772e9a324a03bc1ef006e5d3464e8635192d00de061843101862a6c05b81ef00ee00dc0ac80c3004203245708add19f61a246e78bcb193629bc67e40c9806e056403b8695016e07bc0618dcf32ca553432a84530272325c0b68c9c816f07bc03b80c3010a30340cb8c0b32ca19c412f40998f1a092cb428c8480ef00dc0ac8085075630540cb8d0319de00946e281f0806f00dc08980771a0619bcc20992b146a334467c8ce116ea33ba03bc113006e021403b8c0b0cde6104c958a35180630246028b75180d01de064811303ce030c08c992b1066045c3388cc700ee1e0c56e84550722030c409808500420eac5e58263016e33f4d17809880ef64ac0648429006e030c9cf878723e201dc0ae859904864c24cec80d70a99046608980c3023210c467841198192044c1c8887301860eac4158681022e19c43378b3319ca169430599d304c602da08bd9650185026604c923e8227044c31380c90722030ccb28bcb0ce2074c407825f05c6045c3be939f33f604646618b0919950466224811919a5097e06180851806301c33d825c83a7030ccb286710756098c664867b016d045e06185992a9a114ccb2867100ee47c408980c9072200dc409877d04e620d498d801d247e1c1c23d927f186e30cc33d89d28227030c1d58263004903260649877194903261d580c30192098c08940c9826619ec06180c9022e325c0b6c2730186660c0b641178186032413981170a59032604281d2806f030c04280370192074e6e78bfc8193030c33a80c903de00dc089827330ee065c64d99650ce2325ccc18c92832f10c4061416d9536324a099c0c31b9e10c464d41179026660c9af8dcf1925044ec3b8c9c806f030c54d81ef0cea030c0428037181a300ccb2866f180e097460540378722074c0f78675006e332405bc0c332ca2f2c3378d0519ce33ec36a8829171a270c4e9403788aa0b8c1c880c903a6079c33a8021101e09cc01b870310520ddc57e8099126e255455b83c102da0a7a04cc82915fa1e6c139877d101e1b4c22a82e3072221bc4e791d3119223543858437093a045c3178099032e241c48589611176254412f8299022624e44c5895928662adc1e0872302da02dc914411386120dd499940378192074c06180371796332a01bc273101e1b4c22a82e3072221bc01080370f460a4c44d827712b6235c55b83c1022605b414f8939131650cca0a82c7026653f420a429f84e61df4999999f25d909de139877d1dbe24ec13b943284eb09cc3be880f12de25b449d895904e90a4e139877d08aa0b8c910951f12de3b7c49d8277a36a4cccccf84b3058a0dec4a9872a806f1df4369845505c621bc01b951f12de3b7c49d8423139500de3be86d308aa0b8c1c8886f03ce008423d827723a6232421b85250a46148414f8111032e241c4b08037115627541618292806f0e4422a82e323a610dc0f38111032e241c4b08273004200dc1df82c7052705b420a403783ce04440cb8907125e242401b82c528da0a4c12f805911790a7e139877d101e0f044b4895b0a8a520a149c1e70222065c9ca890a84ef09cc3be880f126e255413ad333333e2adc1e0816d25d9) (ReplayFast.packedGroup 6 0x1b3c81840b99066417c05c8fcd266a08acab7821f0a02415a115c83325f62a040e4cae910bd02e6419817f0366095c0e4901f26624134115905308564cd45608a6b0fca2a048d38867089628ac05c421f9066173482f93352ade415c2de86c320ca087c551901e824b08cc6cf401d803a049209bc01d026d02ee00e80ba8137007404d4321803a28a218cc01d0dd50c5600e930e862700745504309803a4e32183c01d12ed0bf600e8fd485f300746a542f3803a4d22178c01d25f104ae00e812a85cb007453a42dd803a312a16dc01d1a3d0b5e00e8be085ab007452542d3803a3422167c01d1b0d0b3600e8c12858f007466742bf803a2bea151c01d18850a8600e8d6a853f00746be429d803a344a14cc01d1a1d0a4e00e8ca2850f007466f4285803a345a141c01d1afd09ee00e8d0084ef007423a4263803a321a12fc01d18d5097600e8672849700746374243803a35e2114c01d1919085600e8d728427007465c4201803a33b20f8c01d1ac907be00e8d5483ab007463e41d3803a32ba0d5c01d1a6d065e00e881e831f11a464c40f581ea374a0a6c15b0b5a194cbb083da807f107401f814d07b237da0a6c41d08da2b92097c3a32fbd02d604980ed11b602d2089c3d315e1034629393f9142a283cce68dfc80f7165c021807a815f1eb453583f70f8901ee3d6878900f661140608383031e1d740578ee3025e06349128831323102be00e854680f700745019497003a0344501859721d213d40898d2d0d6601eca118475271a459c364923080f73b8c06887ad0f125ac4057814310ae216c22787c52f9e2c1403d40af829a0f8441a80ae829b1e24771801b1406165c87484f502261acc41a862b0f5a1f1455e94b1047605f42a8848f1062056454b8a6481a3280c068813d803a2faa068c01d1406525c50185970f5a1e243158ee321d2006c2ce859f0a9a04f43ba89f3081214bc99e89a72f961ae4b68807f306a034209ec01d0f5a167c2ce854d0f123b8c00d862b05de160c55f8475271a113c09e861915ae0fdc53582dc827b18ac3c48ee300360bbc2c18abf0b3e16742a6884110ce0d142a18abd245628241ad8404826700746d18d168233007467b40438356010a089c7ad0f122234298848b03aa1b42079c36b2f7a0da2066c2a91c11030e00e86890d0635d204fc01d292d02164529778806304f46a086771a7900865018112803b0084042801d006102665d398288063634c5f9402180420074c698c5e8043008454d809880430264b6f81ef013200c433896df004222c406180f30e7a49ec6308c6513f24d94501877d02b20334614403181325b7c018409981321e1cc638031806200746314099826602640cb8119185e224cc3b9837013e22c421c41199b9e02660cb98d30266046441a85a7324227143c18085003a313c0e982e318ca0a7404c8c668233007408c4133b1a604cc0cb814d1076634c37c8757003a31920a6c0c3029a33d401098d318c105360cb814d03e200843c186590a46169c501953531a619d431889c50ff630a20a6c197029a07c6c6981ef803a31a20a6c5a70cb2148c29c8631138626ac042802110060534c698c67050e56fa0e9c67b3101065e00e98d318b5061e92892628187634c0c38a9b0062007463186770b9a007462f8c690ce200c4631865704f6030c018984b09a5061e018801d31a6318c33b8c5f0b4a182c0428bf30b9a21d462d8c252322270c63289ab13de1e3440c888911161644229846b03a2313c171820118d2186c41388030bba22c40a0839d0266079c7d79035042a1ea4205416d8f061fea07bc0f71a4104f633f86791ad1035e58c8a1e806f19fc4168458806310c4018801d01ae19bc01b87873132535439e8c6118ba316c62f93b118c900c6aa398890a6219ac3c9801d010a5b7c6349363116204cc39e93a90036070405e937100624d3a09cd28f19f104ce00e8c6c823322c463440d78cde659406b4117839a2a7a06bc401006f00dcc658c69018722c463640bf903a0d4c22840b7948e62940d4863d0c6d019633f89b2807f11b4846403d91660b94214803f007a20ecc25929124a6056433a8477018633fc32d80b7017e0b44229887f18222ce403282850b36166403940c3807a20ec9298477252219d4c258159007e0b9419b887d1482044c05f8c631ace33ec40583910ef225dc95640bf885221f405b8457013502de32d9354807b00fc172842910fa525c41a88af1a0633bc40480b71e0a00f4d0480251ada2aec3d5939e816f202432d887d292e22bc39c873325ae36146888779017e1e7c1788cd10b2e338201eccef106a3c142cb802519c24cd47718609007900fe43e803f0186525c0cf80b702ba1a8c5b19893249e46f400b8733027d02de01f88af19f20cdc43e94970186035c6368391101610a405d8835016e0b944368cef0b4a04643f18117266a1a6496b8d8513224fc45f2411999f233bc30599a332d6334467086850f4a248c1c98d0b2e4a344208bccf919de169443e949701ae31b41c8880b085202ec5fc87f90fc620d4210931310c211dc39989912381035e41a8143147e0e6420e8f0528464c6c3a0873323ba01cc09e83df2642364a061c03f016e22bc1728337085221f4a4b8497040620d40618c6d17021de468588150e7201f4430826d081a3ee2061c83510f2))) (q (ReplayFast.packedGroup 6 0xd4419b80070442016402d804d07de0544152805f21ba42ec861897917fe438402590e680bf001c0048049055e0574054805f001201241a8836306ba0cdc0f3804d1dde44ec204809680bf001c004804906a20fbc19b81e700b2016c02e804d00be3d0c8a6913b04a65be448b82fb05fe25848858fc5081d017e003804900120abc0ae80a88097213c9764049800e08e40f3800900f2016402e804d00960fbc0ae804922e64524b0d87112226212c8bd4049800e012c03c822d0092013484a8a77023611eccb38b028097001c1108079009a437411c90d1009308e4024804d018a29dc564815d2c362b64a6680891606377441581ad15c10026025807900124daa025c00702ba012c004804d225241442e5400980960134894807901ba4ed48938007010a08e48908221216208b484081e71cfa05140a5982700b2016c02f805d057e2b2456c8a910236094c581882b0011052e025804d22524ed489391212102079c73e805900b6017c02e87ed10425da415f8ac915b22aa45488253001310b4215880b1226245c482919532a60894004414581ba012c003808504720884858822d210201e4bf9814502860eac025804d22524ed4893912103ce3a04003805933162aa47f7842b223e05941f994dd07b24afca72911b21da1bfc8968b7b226105160428007045a5fcc1d5804b0472448411090b12102079c02c998b15523fbc215911f07320f4420140dd800e0574042409780b60174a6582fb2df1021606e8145009642c4042912100f2523c799800500b2016c0a5908103da046c16a82530856244c48a911f120a4bcc8ca86290cc219a4897809703ae3fba0a5c085009601e4a478f33066e001c001805d26f63fec9be8083222e5104a9e814b0602071488f4145809642c4042912100f210a408d8f3121010216241804b06aa445c03c948f1e660cdc02691291d02001c0018085028a42049bd83eb010e020c88d92c12882481c55f82fb060209dc88f414580960cdc02e9a1905f60c0417f911f21da09dc1d583cf07b2446cc558fee810b012c0038ffb02c6420203cc04b009a0dd400383fb00f255dc0a2807901be0224042419387de001a06ad095229a401c005910a80f301e40a280d502c72aa4570819102b1035606a804d0b0242520a2c0d52896001c0a283fb06ed05162c081448237016402d81ed0235051602680d5212a10a4003805900b60e84228816303ce088486e811b832a4a7c12940dd89a2001a06ac007045a01e40528ffb10f6001402e804b009a16042c3857d272644a41a8835d02360d841f79413200e453499b9a23221501e61bc8aab01aa01e48de8007045a0de4b3d8aa9145e11f458140d586f20216026858122e501e61bc8537000e0124025804d06ee0fbc1ff83f92c722aac042822d01be035406d948b02a2193c03c85a3028a0984127922b06fe03745b08b8915161e7c0c940dd8092012c02680dd150a29fc3cd819281bb0124025804d08f61e8c64f8193156502265548a7708f62c0a042c3791556001c1bb83ff2c7221e4b9180892e4e1cfccca87e30b6a02145c384e301164f1c06e837a86ff001402e900122922a0ca80437b8406358c56840dd8a6e0aa406e80788113001c1ff83ef10f25104257808901065c542c782a90da21b742d981c503862e440ab8ff3060a29721bbc04b06ed0de6025800707f60dde02683758b0244a2012c0251a050dc67fe904f1d6e3a8a139c25f059a09cc169436d82b2067c13d436ba97a257c20b436982ea0f7a1b3cd3f1789087e08485170a9a547428b821f29c10d7e1f2876c86270c4c149426b828605c4430851704d50d6663a8bcf1aae34d434e8eb686af1dccc7e435383660e520f4ca09260a2bda011c35306ae07a40114353a04640440f58f56869b40a47ae8f7284674774119434787aa414a1a2d42324550d06832917903e6438a19dc5a519c90ce636893d2866b050c1f683e916190c9e12e839e86470e2c97142c18cca4d620b4c1690ffe0b020efc1db0aca077a168c1a904b9026e04d8c62858b0fac9e840e3b2f2038a0e6c1c7039a4232023c9ff008e1062102c2c520f23e3410290e2858b350c37642bd80564d0a150c47f28960a8a119d6b1071908be04580830c321daa115c67b0d020a82105c47f0f0222043e84187902a061a0b4c80b100e315a0adca3f109a1aea0a5c1a70b5a1b7432580b305520bbc3b399ca821b118c02a40f5902a1ce43ec4027805e009c0ad8af881e35cb469640b9858e22bc668404f8cb60b42022c20b009d00ee36780b910661734078810d0c3e1ab43e19335007617d4ab790d50a321ccc278802f2172210c0f3804502964302022ce4903ce0f1c1158fe107563a8a01dc519017205a441981410b9a079c97d860321b616c473b84fd21aa00ec02280ff020a3e34793809304560eac79390b900923a8c7f094f1215267d415e80f4845739240f3822b11a23f82022c84314f23f8404e8044821b1d043a18a5281e302e40a0883310861734433885f0fbe2a0458d91a70d5a03c428581090a9903c60f3850b01e2042c5618fe1013a48f2078d0e52172645ccfe82c5021a03ac07887770b423e343c48334821b435401d850502d201241179383137a42a408694f1013908ae42c83468393072443140b982ba02e410fc9f9013d02e682f88430172) (q (ReplayFast.packedGroup 6 0x56443b8aa50fee639c3e195912a1e0ad403480eb21e20bec34b80b5001630a4627803d04bd02d67eb909f06fa02d2005c6cf001607ac841907d07763f4a005cf791e9a3e7c0058f94815705640fe8aa501a20fac08e40a381761e24298866d072e09dc5cc407380462bb41fd802314822bb410486a902b21a9400c87a910ee07f431d8c5500e63b5c50183e90176219c336834d2a4e09e413b81d7095601d63c5811080e720bc43b814306be396a011c2090d52056400c802300e6296444f81fd0c7618f40808a590f5221dc248884d07ea02ec3b6834d032e09dc18f8329064a1e1499790a1318a4f02039c02304121aa40ac86a100320fec0b9402384121a943508073005e16cc29d8651004606ac539808b010619b42d0402380e614ec2d9865104121aa40ac86a50d4200643d4887714b2406c01184770c8a04049e9820d109a02ec1a6849104ee0c7c194832503ae07bc17d878b1eb21f146da8f1519220adc38f820102320a1c14e82c704be4bd42d28803104e02ac26784b10a0d01ce10486a902b200643d48877018e296444f810100e607f431d884c80e702ec1a682770f16028c4d384072b823494acc807500e604443b980c882230e5c3ba863b2d5a2bca051c53d01465b12080c48714b1031e0d58a03090e082435086a903560fac35287a902025c8c0ac8019018e19b408881ef83de22cc6204111840204641438299053a0b1c41280be818f13dc0ee93e5018e191408886cd03de0bf48c441ef807a0832088cc4111660a8a063c6971f2e027432290d9217e42bc7ef8f8b20ee434c86f82b9022213eca7194f50cce031c16e41ab84121aa43508159003205ce3228fa6820320dc1554045808a07ca064c9f326fe1dd200cc7a910ee49a430d96b123ba5cb45769973105e60d411480bd0a620064626834b053631641c6826b061e016200cc229017a1ea4934861b105e2bb4b96887710ae006421e84430bf61db200cc7a924d2186ccb991dd306a08a443b8a6b0306280c399871f017a0b7c06480bb0cda0bcc0c599b70fea0e3c00c81ab1316490c080829310e6097c14c8173023104067138a410f5249a4080926083572bb423b8a4112da284c21a82930cca2f9464e4019b2e6032405d8aed08ee00644b68435192d006671387a924d2262c921801903de07c46fa81aa8033290400c8101195908b661b8c39187e13cc61a42298f5249a430d8e2732d908966718cc519e651cc08c422199c6331425b8cf283fb2a7c3668a9f0d9201747c581fd20ed02d68598f231f06428c17f80b4841f083c85f86c92181083e36686cf229d08363da829283f7046414c828714160b1a080c019007a30f2076c2771add025e0ee927d24b9017e72f8f2501da3e2a028c15902ce014407d8159115254740fd81d10396073c4c6809f2d6e44f4080854310ce017c1ee87c3012e0c220fdc1592a3a03ec45481fb20c21b2484741fbaa3a263404f933103f5082641d9290840f05645328167092e027c1b0869e83f719d4b698bd709d20d9a0a6c67517ae641c1b34045829a01147af81f920550146103805083ef05645eb86b703e7078479b41ed813e0bac23396ee83ab079c1b386bb03aa078653d8a7c83ab079c35d83671e6d06b60cf825c832b46fc16d41939e8a1b3c794416984ba0b6c9914167879209140ac4165868e109c7e1820920c9058e24b83fb27b9055e18d830b114230020a6c04503f6083c7aa414b8cfa0a0a02fc7df00bd05160d48dfa826f06a443c866d1bde12544a2411f84fe160a05bc1a90f6202da08dc78908e6010a07ec229049607548c89377130d03e63ff880b18d10376405816881ab2f1c13140a583220292068c10903c103163d680f8817f19fc22c40b7a896047a042c6190109026e05d809a808b083402240b38fda0fc2040c463010102b623380b6815302cc208400380063ef2052d1e9086a1d2cbdd4097a592055a044c77f121900360b3800c810b022c57b40798cbe298a03bc82b07221d3202fc7e710c5017681886c9205d016e02e805b1f5a07dc8ac405da18a3e1410790ca80b707ec7d2404d809a500202cc39f0cda04da026d73307720cf2025c26f054500ce019804b15da0a12025c03315da01dc0258aed062a00cc0ac8203074250fc60a862b009231b441a93f9142a013402c80b90b2e1ae40d48a9327a501664d1893b05c24fb467087ab1576342c19f9332809b2bb41d0943f182a18ac0248c6d02b22aac68180ad01a233842cb8d6d19dd012e0198aed0c56357460a87ad066e056442188351576342c0258ca505c60124636839104ea10dca0d818b1a06231c67783b5017101260a1804880971eb441a8abb15da512ca2781a9004900ce45788b1053a056423e9133115e11fc4498293062a0a843d68d5d106a0e8455d82d3289e06a40d281a104f600cc15492fd2f9d00ce019881b04022de41634049906a4664a11845f1c15009eb7a82468013158c07b4005a09e45640f990ca8007012403c936b00f20124b4b804b00120d8400383ff0006009c15783f900f2012401580a5017e05341b7804d02c64252001c009055e0a9400383ff06c20cdc0258079009203f4a47800500060174026972300b200ac05284f72276401c7a1914d240e540406a82fb07563fca02cc04900f25a5a025c1930011012602480d30012) (ReplayFast.packedGroup 6 0x6e40e7855d029a2d5c77192b3060a0042004c07b00e65cb4004824104ba165c021830700e601ecb968009048209742cb878902b2021406480e9024620d41d08055029202d4225805b21de062c87e80e7018e061c932802508fe31220a4c07300f65cb40048241019209742cb80e900be048c0b483eb031d002600480739dae1ada008c073180d0026183972d17ae056403d814900121b3c00890e304ba07140eb81d90a8241ec7f18f2902de59f446e88f1296a182c4578cf880135cb45eb815910f643848c6825d038a426481f800922e905261838119050a09ec08085a921c246340e2814921321d4c4dc8b10831f01ec43d81df087a05320b4c07b07d65cb443d843f088e090412e814d99161eec4334123ae5a2f5c0ac807b108601140f08a650c46299c21f835304820cf432a8123024a14042de8ce5029a3124677414d8b5616a430a4123ae5a0564532807b008a10fc120855d04b902d617a83a7280501ee0a687b7029a02d403d812328f2056457686b717ae165c16882db0681048e0a680b5010a21ec0b483a12ef21144091944b046667f20b4caed0d6e059a078c257043e063a05ac4850169039e5e3827a81ab0b4c6858cfb19e634bc34640b5816a01ec2cb859b0b3254740ac808501aa187416d818302fa4c8c21f8d6e81ab01ec048c59704b901ee0a6815900f62bb435e91dd0f6e065ca3c817d01c615aa03dc0e1029a1edc08691dd0122021443d80e7034210fcbc0807b04ba35ba03dc14d02b202443db91dd10f6039c9bd843f280204340d09781088e03c4b96808500f6145c8208315009a097c6368bf301aa082c62e407b90f61eb458082d9191601ea073c15902d229943c480e706ca0d8403c419782ce4dec0fb418f94d605d20b9c73900fa1e1412691b6829b0214c23848533da0e8411991dd262629accfe408585d6119c19181ed07521e2c43d810d160e0e849cd8ed705024e840ff817305b60b440c78085306a053456b86170e860e248db85a0829b05641e1977927a102163c583232da602140a683c306a60f342f88c5e831f1e2c0f682eb08ce0c8c58383a1274221ec9cd81ff021a0a0476b97490a9a10842cc818e810b219c535874102aa02140f493270b12290a0c7c15905b60b4412c86b9058905ce43d878b03da20d41d0810d0502465c0b8cd5b1dc5055e1a7948128ca053c86440b18b4e19ec32b80b082a30544502414b8c1200ea06cc0d925120c4a0a4c2a10641050650182a28253196c0948a4100fa32946368c152ad6202c1c8878105c6013c9fc92d50492056450a8d1108ee4fac6ec8ce08253189c5018024822304644f5827a82030464305820080970a4c143804b04f502e605c82c681a3067c353888f169902e605c8c9301a200f461940d181a2280c66840b9ae7202e207ec7ab2cd903ae0cf8b6281a3224c05c40c9834a0bdcab240c798520a8c22d8bf0817b21e44f040b5ace6121c35b40a3846e08c204ec78b11860cba04dc41d073200fc13f97cb222a4b7a049c0fd04c5020e0ac82d7029501d63d683830b264b1202fc1592e4606fc0e58a6480bb04a48b681b0803f3e841388f388037115c04d401987066462006cf1b1e2207d40fc8f068017003410486a9003e520400586a104325adc134800d04121aa400f9481001606dc35081b300361924323801910ee213405d8a033312055c3e188670db619147fc8c68803f003410486a92232082402e889f003e003400581a70d4a1a8410c801b0d521ea4501931d13e60bb202ec01f001a002c10481b70d421aa4b5b81b3003600645768645107642347f980bb1ff231a4459825e803f00340058209036a06dc35082190d525adc0d9878b283e0cc419582e9003e1ea441d908d06661a6c14881490511007e006800b041206dc0da878b036618fc32386a50d521ea443b990104fa0bb496c9232801b006c104800b0c92191c0c586a902b21a94350867500321ea443b81a700ea114c0068aed148220bc23b801f04ee1e2c4f0831f320200048f9871f0e860b7c17482b102621f9442c84070282017402f8c99192e327c64a85a523c5017e439843512da25c44f78911045a085c0658c5d19b6335415d8cd280bb063c21a897112220842006c7a92ce2082400580750d42191c00d86a50f5221dc44f800d2c662e4460b8aa504ee05240cb400d8412002c00c863f046a1a8435481590c8a00343668cba801b002c00c82090d42191c31f801b00ea070411a81bd0c8a017c01181a30f5221dc02e8e1b1f16024c4268fdf0c7e437c324864704ee0bec3c5832523fa0004853809d0cc62bcc00682c70982083c0cb83ec80eb08240058647109a0064104800b0c7e006c05d8b98803f050c2f58171003e217c219808309562af48e1401b8352002eb9c801b0015008e50181ee8017082435286a914060bb4005401b84121a8405186a900321ea443b8789017a14c403a866d111a4f4c1cb87e30ff21facb6980232d6e66245a78407263a099c00d98c5056102ae6498213096e074a051ca0304121aa488c800b84121aa49f3800a80eb1a9435487a910ee1e244638d3880e7182c604400b84121aa40ac86a50d4200643d4887700462bb4520807325aa508c76b8a030176028c055863b18aa465c6d684ab00160d340eb807504ed002e5208aed10860d141f588670e82)))) (q (q (ReplayFast.packedGroup 6 0x1ae4029922b291e18ac1d5828100320b9c5cf8ffb03ba1eb4645405980160b9c5cf8a8e809f002c0f382e7173e2efc35c992307064a0400c878b0f5a014c3c581e71e62013a029c0fb03a23c0403c404f83ce368407b402380160e0c17383ab03ce008c962800105024a045cf80750d720b04023c04727a207145324047836e0744023402383ce0d8491d8d5c80030eac05c86670046013c1738383315e1eb40008019320203fcc73400180161e2c3d682e703ce0d841fd8053038a06dc9e880010d71014e00581e700a6074453286b90c7a02f2029c1e705da2a7a027c00b07061eb40f382e7291e03cc03a804f03b2070408b404f8f160e0c173873b0659008e3d6804d00460212026c00b115e305200cc7ad0031012e00580b7092e5372022c19f0d4e27da020c00b013d00c60e2863f0372016a015c8350e7220545de849b1969008e05687e080431eac2cd859914d60c4200dc15d0286107478280cf0e72026c5f1400b8f52002c2e680308017006c10080230056006c005804102b2021413d8293053a00845018287336a0a8a020c01b0089008e00d8041004601163d486af0231010600d800b04f5008e0ac802b108607b400d88770cfa04641498191334a27249588041050e1aacb3d8d1d29de11dc0118088808300ac42181ed00360a4c0ac814103220102015c7a9309a006c3d482cd287a056400d800b04f619f410087a905260644cd289c9256200ac018c0532ce100ae0058a0326ca0a1c14982e304f6064402582a308f250e4181893e804721dc2368335023e213200dd7390036008c010d72d0d56025200dc02b004200ac022809513f2056457684772e5a19d400582c1140600c400d8c97192a30b43d280cb26ad006e00d80a48063002c0398030808b3b5c015d739005622cc66e40318016326a015c02b13f2002c015953526d212440f7402b841a612c00588b300621ad40ac8cf500160b0401580f918d2115c1c892911152208423b80a506764702015c15919ea186c00582c10f5221dc0a18cff0c8a013c0c88177231a304484c8d0d04ba1e2c41b8b66803f056402294790ad50076b998f0b0586500453281c3037e23a4006804d067a0c041b5400f892e09dc066828f1f8d001657f8005001e1a9cc20996b033e145c3f589f70c3a404c0c1817d048a64d406d822711be412c13b812f1f8d003e007861b000a165c16d825d0172079c8ee96b110862bfc07e982d05a612dc8a59139026a28c486a400f8c36003c00e861b001e040c119831d012a165c01f807d05b60974b588aff0536044c6408092803b165c1c1862b0141003e30d80050b2e097403d91dd2d6200741c6800f1dc601f428992e52f5a5a145628061005664e407680a3012d003e30d800523ba5ac400e838d003e2bfc00783491409003e007861b000a165c12e91dd2d6200741c6807b15fe5cd4909823b05361f0c1b480ec803f5ac4582400f8c364774b588005003a0e341a5819b160a186c8ee8005003a60bc96a96b1071a0d2c23b8597305a037c16d825d017201ec04a823b05361f0c0f280970c56114c0c5823710ca003c25b801f059d003e7da900320ae43548c3917f230a03bc007401f817212dc0558215138e090a00ec597012a145c12e80591d220b6c8ee96b115fe18748098161030605f40f2809708da00743e1819903ca0c3418b83831d221e2c17d856d025a18ac510825b03ce210c71a82372c7a007c06193d7047a0eec1388f4e818708ac88840599dc601f439c828b0a26018418b839e800b001400ac5970171001630d87b702b25ac404a8aff0a8200543c28ee300fa144c97297ad158a18740be80c7000a097416d86b720ce4c8a002caff0c365ac400a878500fa150477192e5158a031c289861d02fa4f1c04a815901861edc3d588790eea2fa443c81590176468c0a389e1064a125c02c8004818f1eac43d807b13ba35648d08774802b150430d809502b2030c304982d05a612dc3bd8015018e277405b82f1023209cc2d28250802b150430d809502b2030c3db8aff0c1212dc06385370cc60a4c25b887901920254439828502321694415801533a609b41c78391049e097a064c159012a435414980c9050a278423e849722dd032604a815901864614406828502320b3441585a5334212044d4825f136208fc5889092818f097416d86b7230902fe09e877f25ae2024c108e10816b02fc08c409580a62bb2048c59d0a51020664c8119007a30e202ac7330dd2142cb764053801611dc24384930922056402a972d004219d435a859701720b6c029972d0cea0084520800b0526326c6278c99193a03749ad85c9192d014e05c80730322014c4e492b10102022612f876305450206291801b011101ce13d803d1875015624981590922121c005807300aa083404888b30232097c07282a280ab002c2438493092201cc02a883b10ee050c5c88307057a083404a8081012322cc13d40818c36056433e81912132425c04886b480ab0154039c29d188200f465040558c2222cc08c4011820e0042021c1090021004e0e89a10802301ec004898d0f7e021403d80092e5a2f5c17682590022022c43d898502fe05e40408161131a0564009871f0e661ce418c88af0049004e4218085060e05940099065201a011c389843f1c7245aa008c25902fe02044c6887b03a2) (q (ReplayFast.packedGroup 6 0x1c5420f82cb02ea101a003c00b004a22bc17e80748007002c0ac800f008218ac00180110a2e547403f93a5130a001c71b85e90be6117c0ed800d328e097416880890216190c05d982d095600c4368849705de058a006c00b0022001c0078517274a0104001807f2a3a18ac71b81db0bd201bc22f89850c3205643c4866d0b3e155c2ae8715015e2efc5358ee3263605d4006810f00b60b2c883830933fa500a006c00b031611dc1fd8497010a111c4618025001a40e418a400d8016039c917813c800f002c020862b0022145c4c2800f274a000c30c807f2a3a20cc0ac884314ca500400681bf067a0064336859f0aba1c545df8a6b024a0acc20f80071c323da4b9985032621006612e82d10b5a2e4405d4011800601040088009802e0022008c0110082000c419800f003a1f8c2fe850b0b42042c00c401d9066218c059806d04b9006602088330c561f8c3f2814314b617f420980190ebe47cc99e40198016003c12e94570ca60b4405d813d0bc63fd2008c0410006167c2ce800902aa153408e400996361a6443440038016003c020862b0032000c00481b905da446400880510a860534021849706b62f72004c0030032003c020862b001216742ae8985003900260018019001e010412e80090fc62054c5991972d2e0076005815900be188c092833d0b7a04f2004c00b001e0974552800300320564020862b001229940ea864102610026798934101fe194c3f58ac0800700640208b1300060564043808b0e82038ca20886707d615aa001c00b2e462c4c00c8159001e01043158985000605ecb168aa510ce19b40a687390f761f0c00489b503be15ac03485931da609da001c00b06ce2c4c020862b130a006400793a50326386401a972302b2210c0af9441056a2ef4017856b08a613bc1fd83eb0006219c34b80630e3e1d0c3e183810e2a48a4112860f0dc1006628b81e300165474020862b0a2e261400f800f06ce056432a8843008e187457f996d02c258b43368557003a0024600400f80960564020862b001e187c28b8985005203849e896b115fe65b418398730dba122c00c402980160104315800f0096187c28b898502b201fc30c80291c6e17a422f806f03ca564408285e30f12555405783071f860f348364029a7a20bc4aaa8306801f012c020800f22322c4ca8e9326801f012c589800e80230044020400f80960104007801185da16740c298ba801f012c88c80410096010c0058041106a012c1b396b7002218ac00c87ad21d20334b36802900b21f940a1840705221edc1ad886729ca042412c817f05da019c00783090b163cd41ac4059808248048ee886280531eb4199805d00a100660058835092e38d4199873310c10046005804b008220d4014801900b20044083814f290248041998157092d0166005862b0c3e002428b8bf707c21f0c00f8175092e18740be8b1c8033002c020804b011a1ef430f807f00522efc0ac862b00b21e2400c865f060e3f0c10293cb27a20b140908a1b036248ac1e6939b20d90236083814f28ca4cc202cc83505b60164044c8350c561e147718739102a05c40b583e710c10166005813d01722a3402c40298016010402580a90056178c09e8029258e555425080b905e201668c284b725ae0b4a014c00b00821b7403c804b0bc65d6427b805905e204dc0144079855a4b52014c00b0096178c02080a9106a00ac36e8029254e5d640ac862b0f1237bcc5d853126e2122c3f18c01036a080c7058f3680eb002c080811904f60a1c142882b011901c600580788097012c03a85170082167c2a680710f8605d4044861d214a4b7a044c04100e2012c03a85170b3e15343e1817502fa186458e979d01820244005804b308234b4044804080e3002c025804130821e248f9807102a634b427a8089860e0162038c00b009601d428b80410112167c2a698410f12079c55e861d1c5e1c540578f0502ea67f42e6815d251201c41cf92df250206ec9cf82c9011f0c241b840898016010402580750a2e61040f3825504ae03c410f901314a62af471792df0b9a0574944801b059242949dd9917189a583c98181c7061201e69cf837080eb012c020861f04aa095c55e886700e716742a640618fca1fb4560405980161ba48c58053827222bc17e404b8082012c02995910b42095c30f996d1c86006c193405380160b6c02087410a16145c28896c31dc647546969185231a04f43058220809f3fdc10f96c280970104c4e94e70fc61faccb681c90c3d0066086800b03ce01245df80188093002c1cc81430cda01b435d86dd0916125c0258d273009006600581e70d72013c024820324760062024c00b009e079c35c8ed50091013e315800b03ce125cc2287ad0d72107441a83990f12050c5f48a97009e0334203820706b60d8415281cd0eea2b6c04787b702762ca407a800e809f079c0a1818080332fa48cc94dd083a20d43c4814303ce1eb4c228441024e26d451d85af014e2d3c2b540018002006405c80238016199c9fc8a1513361e0404f88af19c25b542568ee31a16087409e4019801600040f3809f116622bc08d800b0f5a116c17d83ab066e3294094839105c6340c6f7866d0916062c36e93db0d7620cc55d82751a150006026800b013e002c1d58023324600040f382e7173e2efc02c804f00321eb43c583832502) (ReplayFast.packedGroup 6 0x1724169404584f600d408c807b06422f0201cc009000a013c13d802b0f560564020883315760b4c1008b790029002600d8005001200b401c804500960122010c6190041012e2769289006a09ec12f8293053219ec1c886d510522b3450f8b8d040101260048118808b00e400486ad023100e6004802d000a00d413d828701320802016c005003600d413d811904be19ec9448075005a0a4c14c828707221b544148201060e3c4a016d28909c201ba004c0050b9a006400a8005006a0024002827b006a001400d85cd00321a0441589eb0b5227144e189ef0bb6133402086e9053200b40429847054605b4166402d84be1eac0378293106a1ee40958c311576020200dc041005a00e423b801b1b8d00e6002802d0072006c00c4039800a00b400d827b006a1d4c4628111002900b60868005006a0564190827b0526064491782008057012c0014017ad862bfc7fb400f906a205439c8cb517790016007825f0082080400b8a3f000a508a00bc201002e02e4020800f04be00d400182870bd60a644148a3f0169005e007825f0f62010400b819f0b2e012200bc201001e097c3d882930cda010401a9409118e5c9c08c81010546165c33a85eb1056221c14380d70531003e020802d0756189c01a886f1086003c05d8293040200ac4088017023220ac34085a515fa01dc030836d118d005e14982bf05f600d4bf2998102b2017419093b32562045451282d3159a005c14c402b817200b417d83ab001e09dc05d8039052600d4100802b0b5a009c1698a3d191e274414391d332d64ecc0ac402b8402204417880b9072200d44378119020220ac34085a515fa280403b87db00c226840ac82d32d9a03440fd400f805a003c1d08201017200ac1698a3d191e275c14389af32ae467c08c402d808200b402882cd008a000c33a86a30232011414383ab006a21bc70a820101760a4c40891bb0722018403290e9053100b61d5805110f200d40ac8689008220d4166878b028a02ec14991bb00c21eb46ae838305ce278451195871576146407b89f506ae56440164051806a20ac4148041059a046414c878b255e16b43d387330dd201e427296ed09d60ce2014d19f0051009e3158739102a01f43c2883302e2218413283c52c2a0a3200fc1450109004e2ce8012803301440014017854e6064a9c98c480231d6c3f999a2801f19b40d78070801b19540ca4009978209ea003c061115e00f402340038082000c008800702ba0022003c00d0006001c0ce98472ed61214013400780be0044001800f0082005c003806b003e00643a093a4800f2ef4a1186553082167c2ce854d000e219a00fc0410022003400b8bbd2846000c007806b00321c7c39998e701fe007c05c819303ce09740d69935017648ac0ed822504ee0bec138808313be4ec46824019b22e0062035c00d00220104001800f0c561f043de894f0f86219c0d69236802f0034008800303ce003c020862b066e005c1c1806b003e02240c994670a82123c04340898aca0282035c0410022003431580170f860e141c187c10006003c035945f018a155c043d42304ee06b46b0400b801602fa041c00b0279020600580d480eb002c06c40738016020a038c00b026d0096005802480df002c189406d801604ca034c00b1a05019e005818880c7002c9cf406180160c5202fc00b0d09017600585e280b7002c96b405980161aea02bc00b1a21014e0058c4480a3002c359404f80161ada025c00b0d71011e0058ca48087002c67c403f8016338201ac00b050900c60058c6c805f002c60a40298016342a00ec00b19dd005e3d68337001a004400181e7001e0104315801d0e821d0c9d28193002e15042ab859f0e2a322ca3389e1003e029c2a68150803f3f043678f8e802f003c0068011008200743a093a50e6653943a1800331ce034c0c987ad2cda079ca11848f031a09dc1848295002e0c1402b8342803b1eb402080110006003cc8b8c4d00335b0cba0825c802f002c029917280271e242cf80ae8023000c00780113082067c39f99470082021c8ee8a4f247203ac09f947d25a9004600780110b3e0972008c00b0006079c007804100221734944801b0c2e01fc30c8ad702ba153453582a7263605d496f93bf05920b2c9dc99fd005e4e94c57939f2f02023a008c00d0006003c00881c301c243fc0b340118016010403d8d2d106a000c0f3800f0a2e651c2a6855d0aae2fe4b588ee302fa060c008801306120a5413b904f1ffa3adca2c4013a11a0e647e3940f080d00460068003001e1954020803f031a61c423b8011000f1ccc00340118016000c020803f031a34b441a862b02ea101c14b9225013a4cbc16f83730016020418a91e700490036005800d0082000c12a825714d6013c00781b903960744008806110ce112c03985a104ba142c28891d51b8e02ec09e86851fe9004600680410006095428b821f01e2294c92296b0801b0104001825504ae29ac027800f039e06e40e581d103ce088c00699fd073662bc0088517043e03c4529921f00265ac4184821b0b9a01c416484068023003c00680410006095412b8a6b009e06e41cd886700e60972006c0030446010412a825714d6013c00781b9039607440069841139a5d0409f8017328e142c9c3848f0176162c040400d8006088c020825504ae29ac007883504ba))) (q (ReplayFast.packedGroup 4 0x1c4ee9957021a00bc02180310c16169422d800b0f0a28b40b94007800a00240418041115e001c2cb80b9001a14dc43c8047007a014c4f0802f00da00549c5818b142646f44d5800f0052010a003c0090a6e293c068800915ea001c0024015800a22bc0418047005e01b44f68477006500363338014801300141608041001a0064031802b003602e412e802100d200740a58008804322bc002401b801a001445780190042006c029402190661eb40098abb045e009200dc02b0032001401e9289008d003600287ab115e020c034800d10662aec012805b045e04342128047017200f40098052801b001445780690106019c021860b002a00260028809084a4e44747805a800b010400480050042009c00d81010006182412e800d0075006e013802100121824002801b00320b6c12e803a80370084356801a804f00240168027020100b62cb8002804f002430480210b9a00b400286ad02ba20cc3c48035004e1c7c39980390e125b4c2cf82e4807300d414f82f9016207c2013c867083e108438a4021800a00ac2cb800500561eac00d8833157602e4006827b05a61094100401b82020026002800900e600ac01c801b0b2e0b6c12e918c8037010401c801b04be001413d8009005601cc0ac859701720b6c022807f0042009c100825d22d6) (q (ReplayFast.packedGroup 2 0x22bc020800900e2011c01e80610002004c11780308017001400388af007e000c33a80410012067c35180430106182c2d2800b0cda471400880170dd21c7c8f180568017020c00288af000e000c00486a3008600fc02080b9006e4ec402b805b0f4e1e1402a40078012165c05c8005001a14dc45780410106) (ReplayFast.packedGroup 1 0x28007115e002c0ac800d0172000c018800100460184026803d003e011a001c009000e000c00580590b5a056a006c0070006002c02c8159000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39428 : (runProg 6 (evenMask 217) (s39428,get4 s39428 0) p39428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h48 h64 h78 h91 h96 h104 h106 h112 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39428 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2948 57),Z7142,(R u1 Z6 1)⟩,⟨Z718,Z3837,Z718,Z718⟩,⟨(R u91 Z1388 91),Z5114,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2238,Z6186,Z2238,Z2238⟩⟩,⟨⟨(R u68 Z167 68),(R u64 Z3174 64),Z7329,(R u68 Z167 68)⟩,⟨Z897,Z4222,Z897,Z897⟩,⟨(R (R Z1574 u27 27) u32 32),Z5382,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u48 Z2407 48),Z6440,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u68 Z371 68),Z3428,Z7527,(R u68 Z371 68)⟩,⟨Z1090,(R (R Z4466 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u4 Z1833 4),(R (R Z5630 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,Z6692,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z586 68),Z3632,Z7808,(R u68 Z586 68)⟩,⟨Z1211,Z4690,Z1211,Z1211⟩,⟨(R u104 Z2010 104),Z5854,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2762 53),Z6934,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2999,Z7185,(R u65 Z25 65)⟩,⟨Z736,Z3884,Z736,Z736⟩,⟨(R u91 Z1430 91),(R Z5155 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2292 u106 106),Z6253,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R u65 Z207 65),Z3257,Z7399,(R u65 Z207 65)⟩,⟨(R Z942 u27 27),Z4308,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1692 65),(R (R Z5518 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z6498,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z424 65),Z3489,Z7602,(R u65 Z424 65)⟩,⟨Z1118,Z4524,Z1118,Z1118⟩,⟨(R u53 Z1877 53),(R Z5666 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2668,Z6781,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z631 78),Z3683,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4951,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u104 Z2078 104) u112 112),Z5994,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u53 Z2820 53),Z6988,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 (R u91 Z3041 91) 121),Z7235,(R u68 (R u65 Z64 65) 68)⟩,⟨Z752,Z4092,Z752,Z752⟩,⟨Z1481,(R (R Z5244 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2328,Z6318,Z2328,Z2328⟩⟩,⟨⟨(R u78 Z274 78),Z3327,Z7440,(R u78 Z274 78)⟩,⟨(R u4 Z986 4),(R (R Z4422 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1744,(R (R Z5587 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u48 Z2458 48),Z6554,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z493,Z3539,Z7692,Z493⟩,⟨Z1146,(R Z4578 u106 106),Z1146,Z1146⟩,⟨Z1924,Z5729,Z1924,Z1924⟩,⟨(R u120 Z2709 120),Z6860,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u78 Z686 78),Z3735,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1313,Z4996,Z1313,Z1313⟩,⟨Z2157,Z6061,Z2157,Z2157⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7028,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3100 u128 128),Z7284,(R u4 Z149 4)⟩,⟨(R u65 Z840 65),Z4146,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1531,(R (R Z5343 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2356,Z6382,Z2356,Z2356⟩⟩,⟨⟨Z328,Z3378,Z7480,Z328⟩,⟨(R u53 Z1027 53),(R (R Z4439 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1796,(R (R Z5607 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6618,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z546,Z3583,Z7749,Z546⟩,⟨Z1172,Z4619,Z1172,Z1172⟩,⟨(R u104 Z1963 104),(R Z5776 u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2741 117),Z6909,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3789,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1339,Z5034,Z1339,Z1339⟩,⟨Z2214,Z6122,Z2214,Z2214⟩,⟨(R u121 Z2932 121),Z7078,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2952 57),Z7164,(R u1 Z11 1)⟩,⟨Z722,Z3861,Z722,Z722⟩,⟨(R u91 Z1392 91),(R (R Z5118 u32 32) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2242,Z6206,Z2242,Z2242⟩⟩,⟨⟨(R u68 Z171 68),(R Z3205 u128 128),Z7358,(R u68 Z171 68)⟩,⟨Z905,Z4250,Z905,Z905⟩,⟨Z1593,Z5396,Z1593,Z1593⟩,⟨(R u48 Z2411 48),Z6454,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3446,Z7542,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1101,Z4478,Z1101,Z1101⟩,⟨(R u68 Z1848 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z6716,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z592 68),Z3639,Z7823,(R u68 Z592 68)⟩,⟨(R u120 Z1221 120),Z4707,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2014,Z5914,Z2014,Z2014⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6938,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z3010 57),Z7192,(R u65 Z29 65)⟩,⟨Z740,(R (R Z3922 u32 32) u96 96),Z740,Z740⟩,⟨Z1447,(R (R Z5195 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2299,Z6266,Z2299,Z2299⟩⟩,⟨⟨(R u65 Z214 65),(R Z3261 u128 128),Z7407,(R u65 Z214 65)⟩,⟨(R u91 Z954 91),(R (R Z4371 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1703 65),Z5531,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2443,Z6520,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z431 65),Z3496,Z7615,(R u65 Z431 65)⟩,⟨Z1122,Z4546,Z1122,Z1122⟩,⟨(R u53 Z1887 53),(R Z5671 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2690,Z6790,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z635 78),Z3707,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u121 Z1280 121),(R (R Z4979 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6014,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6996,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3069 64),Z7250,(R u4 (R u1 Z90 1) 4)⟩,⟨Z756,Z4114,Z756,Z756⟩,⟨Z1495,Z5266,Z1495,Z1495⟩,⟨Z2336,Z6336,Z2336,Z2336⟩⟩,⟨⟨Z291,Z3341,Z7449,Z291⟩,⟨(R u68 Z999 68),(R (R Z4427 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1763 u106 106),(R (R Z5592 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6562,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R Z517 u27 27),Z3545,Z7702,(R Z517 u27 27)⟩,⟨Z1156,(R Z4588 u106 106),Z1156,Z1156⟩,⟨Z1942,Z5741,Z1942,Z1942⟩,⟨(R u53 Z2724 53),Z6885,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3741,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1319,Z5006,Z1319,Z1319⟩,⟨Z2161,Z6074,Z2161,Z2161⟩,⟨(R u57 Z2917 57),Z7038,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3104 u128 128),Z7290,(R u4 Z155 4)⟩,⟨(R u65 Z851 65),Z4178,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1535,(R (R Z5349 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2365,Z6394,Z2365,Z2365⟩⟩,⟨⟨Z333,Z3386,Z7491,Z333⟩,⟨(R u117 Z1056 117),(R (R Z4448 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1803,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1803,Z1803⟩,⟨Z2581,Z6638,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z555 4),Z3589,Z7761,(R u4 Z555 4)⟩,⟨Z1177,Z4632,Z1177,Z1177⟩,⟨Z1969,Z5793,Z1969,Z1969⟩,⟨(R u117 Z2745 117),Z6915,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z706,Z3797,Z706,Z706⟩,⟨(R u91 Z1372 91),Z5045,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2219,Z6134,Z2219,Z2219⟩,⟨(R u121 Z2936 121),Z7090,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2956 57),Z7175,(R u1 Z15 1)⟩,⟨Z728,Z3875,Z728,Z728⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R Z5124 u32 32) u96 96),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u48 Z2248 48),Z6222,(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨Z175,Z3209,Z7367,Z175⟩,⟨Z914,(R (R Z4263 u32 32) u96 96),Z914,Z914⟩,⟨(R u91 Z1597 91),Z5417,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2415,Z6474,Z2415,Z2415⟩⟩,⟨⟨(R u1 Z392 1),Z3465,Z7561,(R u1 Z392 1)⟩,⟨Z1107,Z4502,Z1107,Z1107⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5646 u32 32) u96 96),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2649,Z6728,Z2649,Z2649⟩⟩,⟨⟨Z615,Z3647,Z7846,Z615⟩,⟨(R u57 Z1242 57),Z4728,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2022,Z5966,Z2022,Z2022⟩,⟨(R u117 Z2786 117),Z6944,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3027 121),Z7198,(R u65 Z33 65)⟩,⟨Z744,(R (R Z4072 u32 32) u96 96),Z744,Z744⟩,⟨Z1469,Z5234,Z1469,Z1469⟩,⟨Z2316,Z6286,Z2316,Z2316⟩⟩,⟨⟨Z228,(R u64 (R u48 Z3270 48) 64),Z7420,Z228⟩,⟨Z966,Z4386,Z966,Z966⟩,⟨Z1723,(R Z5550 u106 106),Z1723,Z1723⟩,⟨Z2447,Z6537,Z2447,Z2447⟩⟩,⟨⟨(R Z461 u14 14),Z3503,Z7630,(R Z461 u14 14)⟩,⟨Z1126,Z4551,Z1126,Z1126⟩,⟨(R u117 Z1905 117),Z5701,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2694,Z6803,Z2694,Z2694⟩⟩,⟨⟨Z651,Z3716,Z651,Z651⟩,⟨Z1291,(R (R Z4983 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u121 Z2125 121),Z6030,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2844 117),Z7005,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3086,Z7260,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u48 Z767 48),Z4120,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1499,Z5328,Z1499,Z1499⟩,⟨Z2346,Z6350,Z2346,Z2346⟩⟩,⟨⟨Z307,Z3355,Z7458,Z307⟩,⟨(R u68 Z1008 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1773,(R (R Z5597 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u48 (R Z2476 u40 40) 48),Z6586,(R u48 (R Z2476 u40 40) 48),(R u48 (R Z2476 u40 40) 48)⟩⟩,⟨⟨(R u91 Z525 91),Z3550,Z7724,(R u91 Z525 91)⟩,⟨Z1161,Z4602,Z1161,Z1161⟩,⟨Z1949,(R Z5755 u106 106),Z1949,Z1949⟩,⟨(R u53 Z2731 53),Z6898,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3775,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1326,(R Z5015 u106 106),Z1326,Z1326⟩,⟨Z2194,Z6090,Z2194,Z2194⟩,⟨(R u57 Z2921 57),Z7053,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u57 (R u53 Z3122 53) 57),Z7297,(R u68 Z159 68)⟩,⟨Z875,Z4190,Z875,Z875⟩,⟨(R u78 Z1545 78),Z5362,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2394 78),Z6412,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u4 Z340 4),Z3415,Z7509,(R u4 Z340 4)⟩,⟨(R u117 Z1064 117),(R (R Z4457 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,(R (R Z5617 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2601,Z6646,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z563 4),Z3595,Z7773,(R u4 Z563 4)⟩,⟨Z1181,Z4646,Z1181,Z1181⟩,⟨(R Z1998 u40 40),Z5804,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2750 117),Z6921,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z710,Z3803,Z710,Z710⟩,⟨(R u91 Z1376 91),(R (R Z5060 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2223,Z6154,Z2223,Z2223⟩,⟨(R u121 Z2940 121),Z7123,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2977 121),Z7179,(R u65 Z21 65)⟩,⟨Z732,Z3879,Z732,Z732⟩,⟨(R u91 Z1422 91),Z5136,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2278,Z6238,Z2278,Z2278⟩⟩,⟨⟨(R u1 Z193 1),Z3228,Z7389,(R u1 Z193 1)⟩,⟨Z921,(R Z4276 u106 106),Z921,Z921⟩,⟨Z1659,(R (R Z5512 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2419,Z6484,Z2419,Z2419⟩⟩,⟨⟨(R u65 Z415 65),Z3472,Z7576,(R u65 Z415 65)⟩,⟨Z1114,Z4512,Z1114,Z1114⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5661,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2662,Z6745,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z626 78),Z3671,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4920,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5982,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z2806,Z6966,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 Z3037 121),Z7211,(R u4 (R u1 Z38 1) 4)⟩,⟨Z748,(R Z4084 u106 106),Z748,Z748⟩,⟨Z1473,(R (R Z5238 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2321,Z6306,Z2321,Z2321⟩⟩,⟨⟨(R Z254 u14 14),Z3319,Z7430,(R Z254 u14 14)⟩,⟨(R u4 Z978 4),Z4414,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1734,Z5575,Z1734,Z1734⟩,⟨(R Z2451 u112 112),Z6544,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u78 Z467 78),Z3530,Z7663,(R u78 Z467 78)⟩,⟨Z1134,(R Z4558 u106 106),Z1134,Z1134⟩,⟨(R u117 Z1913 117),Z5717,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2703 120),Z6835,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u78 Z682 78),Z3722,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1300,(R (R Z4989 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2147,Z6046,Z2147,Z2147⟩,⟨(R u117 Z2848 117),Z7017,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3093,Z7269,(R u4 Z144 4)⟩,⟨(R (R Z809 u96 96) u112 112),Z4128,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1509,Z5339,Z1509,Z1509⟩,⟨(R u48 Z2350 48),Z6362,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z321,Z3372,Z7469,Z321⟩,⟨(R u68 Z1015 68),(R (R Z4435 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1788,(R (R Z5602 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6602,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z532,Z3566,Z7738,Z532⟩,⟨Z1165,Z4612,Z1165,Z1165⟩,⟨(R u104 Z1954 104),(R Z5762 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2737 117),Z6905,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3783,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1331,Z5023,Z1331,Z1331⟩,⟨Z2207,Z6106,Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z7071,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u121 (R u117 Z3148 117) 121),Z7303,(R u68 Z163 68)⟩,⟨Z888,(R (R Z4204 u32 32) u96 96),Z888,Z888⟩,⟨Z1567,(R Z5376 u106 106),Z1567,Z1567⟩,⟨(R u48 Z2403 48),Z6430,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3422,Z7518,(R u68 Z361 68)⟩,⟨Z1070,(R (R Z4462 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1818,(R (R Z5624 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2607,Z6678,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z577 68),Z3603,Z7791,(R u68 Z577 68)⟩,⟨(R (R Z1204 u32 32) u56 56),Z4682,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u104 Z2004 104),Z5826,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2758 53),Z6927,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z714,Z3823,Z714,Z714⟩,⟨(R u91 Z1381 91),Z5080,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2230,Z6170,Z2230,Z2230⟩,⟨(R u121 Z2944 121),Z7132,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z2949 57),Z7148,(R u1 Z8 1)⟩,⟨Z719,Z3839,Z719,Z719⟩,⟨(R u91 Z1389 91),(R (R Z5115 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2239,Z6193,Z2239,Z2239⟩⟩,⟨⟨(R u68 Z168 68),Z3183,Z7348,(R u68 Z168 68)⟩,⟨Z899,Z4230,Z899,Z899⟩,⟨(R u91 Z1590 91),Z5387,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u48 Z2408 48),Z6442,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u68 Z372 68),Z3430,Z7528,(R u68 Z372 68)⟩,⟨Z1091,(R (R Z4467 u32 32) u96 96),Z1091,Z1091⟩,⟨(R u4 Z1834 4),(R (R Z5631 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,Z6694,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z587 68),Z3633,Z7810,(R u68 Z587 68)⟩,⟨(R u120 Z1212 120),Z4692,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u104 Z2011 104),Z5855,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u53 Z2763 53),Z6935,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z3000 57),Z7189,(R u65 Z26 65)⟩,⟨Z737,Z3885,Z737,Z737⟩,⟨Z1435,Z5170,Z1435,Z1435⟩,⟨(R Z2293 u112 112),Z6254,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3258 u128 128),Z7400,(R u65 Z208 65)⟩,⟨(R Z943 u27 27),Z4310,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u65 Z1694 65),(R (R Z5519 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z6502,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z427 65),Z3491,Z7607,(R u65 Z427 65)⟩,⟨Z1119,Z4530,Z1119,Z1119⟩,⟨(R u53 Z1879 53),(R Z5667 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,Z6782,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z632 78),Z3684,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4966 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R u53 Z2821 53),Z6989,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3052,Z7244,(R u68 (R u65 Z65 65) 68)⟩,⟨Z753,Z4100,Z753,Z753⟩,⟨Z1484,(R (R Z5245 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2330,Z6322,Z2330,Z2330⟩⟩,⟨⟨Z277,Z3331,Z7441,Z277⟩,⟨(R u4 Z987 4),(R (R Z4424 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6557,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z506,Z3540,Z7693,Z506⟩,⟨Z1151,(R Z4580 u106 106),Z1151,Z1151⟩,⟨Z1929,Z5731,Z1929,Z1929⟩,⟨(R u120 Z2710 120),Z6866,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u78 Z687 78),Z3737,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1314,Z5001,Z1314,Z1314⟩,⟨Z2158,Z6062,Z2158,Z2158⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7031,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3101 u128 128),Z7285,(R u4 Z152 4)⟩,⟨(R u65 Z843 65),(R Z4151 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1532 78),(R (R Z5344 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 Z2359 48),Z6385,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z329,Z3382,Z7483,Z329⟩,⟨(R u53 Z1032 53),(R (R Z4440 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1797,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1797,Z1797⟩,⟨Z2560,Z6620,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z548 4),Z3585,Z7751,(R u4 Z548 4)⟩,⟨Z1174,Z4620,Z1174,Z1174⟩,⟨(R u104 Z1964 104),(R Z5777 u106 106),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2742 117),Z6912,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z703 78),Z3791,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1368 91),Z5035,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2215,Z6126,Z2215,Z2215⟩,⟨(R u121 Z2933 121),Z7079,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z2953 57),Z7165,(R u1 Z12 1)⟩,⟨Z723,Z3866,Z723,Z723⟩,⟨(R u91 Z1393 91),(R (R Z5119 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u48 Z2243 48),Z6214,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3206 u128 128),Z7359,(R u68 Z172 68)⟩,⟨Z908,Z4251,Z908,Z908⟩,⟨Z1594,Z5403,Z1594,Z1594⟩,⟨Z2412,Z6458,Z2412,Z2412⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3447,Z7549,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1103,Z4480,Z1103,Z1103⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5642 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2639,Z6719,Z2639,Z2639⟩⟩,⟨⟨Z599,Z3641,Z7827,Z599⟩,⟨(R u120 Z1224 120),Z4708,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2016,Z5954,Z2016,Z2016⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6941,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3011 57),Z7193,(R u65 Z30 65)⟩,⟨Z741,Z4058,Z741,Z741⟩,⟨Z1450,Z5206,Z1450,Z1450⟩,⟨Z2306,Z6278,Z2306,Z2306⟩⟩,⟨⟨(R u65 Z218 65),Z3263,Z7408,(R u65 Z218 65)⟩,⟨Z956,(R (R Z4372 u32 32) u96 96),Z956,Z956⟩,⟨Z1706,Z5541,Z1706,Z1706⟩,⟨Z2444,Z6524,Z2444,Z2444⟩⟩,⟨⟨Z436,Z3498,Z7623,Z436⟩,⟨Z1123,Z4548,Z1123,Z1123⟩,⟨(R u53 Z1891 53),Z5679,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2691 u56 56),Z6798,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z637,Z3710,Z637,Z637⟩,⟨Z1288,(R (R Z4980 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u57 Z2102 57),Z6018,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6997,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 Z3070 64),Z7252,(R u4 (R u1 Z91 1) 4)⟩,⟨Z757,Z4115,Z757,Z757⟩,⟨Z1496,Z5283,Z1496,Z1496⟩,⟨Z2342,Z6338,Z2342,Z2342⟩⟩,⟨⟨Z301,Z3351,Z7450,Z301⟩,⟨(R u68 Z1002 68),(R (R Z4428 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1764 u106 106),(R (R Z5593 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u48 Z2467 48),Z6564,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z518 u27 27),Z3546,Z7708,(R Z518 u27 27)⟩,⟨Z1157,Z4590,Z1157,Z1157⟩,⟨(R Z1945 u40 40),Z5745,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2725 53),Z6886,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z691 78),Z3756,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1320,Z5007,Z1320,Z1320⟩,⟨Z2162,Z6081,Z2162,Z2162⟩,⟨(R u57 Z2918 57),Z7048,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3105,Z7294,(R u4 Z156 4)⟩,⟨Z859,Z4184,Z859,Z859⟩,⟨(R u78 Z1536 78),(R (R Z5350 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2382,Z6406,Z2382,Z2382⟩⟩,⟨⟨Z334,Z3388,Z7496,Z334⟩,⟨(R u117 Z1058 117),(R (R Z4449 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1805,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1805,Z1805⟩,⟨Z2582,Z6640,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z557 4),Z3591,Z7763,(R u4 Z557 4)⟩,⟨Z1178,Z4638,Z1178,Z1178⟩,⟨Z1975,Z5794,Z1975,Z1975⟩,⟨(R u117 Z2747 117),Z6917,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z707,Z3799,Z707,Z707⟩,⟨(R u91 Z1373 91),Z5046,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2220,Z6138,Z2220,Z2220⟩,⟨(R u121 Z2937 121),Z7091,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2973 121),Z7176,(R u1 Z17 1)⟩,⟨Z729,Z3876,Z729,Z729⟩,⟨(R Z1418 u27 27),(R (R Z5125 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u48 Z2254 48),Z6224,(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3211,Z7373,(R u1 Z176 1)⟩,⟨Z915,(R (R Z4264 u32 32) u96 96),Z915,Z915⟩,⟨(R u91 Z1598 91),(R (R Z5509 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2416,Z6478,Z2416,Z2416⟩⟩,⟨⟨(R u1 Z396 1),Z3469,Z7562,(R u1 Z396 1)⟩,⟨Z1108,Z4504,Z1108,Z1108⟩,⟨(R u68 Z1859 68),(R (R Z5650 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,Z6733,Z2658,Z2658⟩⟩,⟨⟨Z619,Z3649,Z7849,Z619⟩,⟨(R u57 Z1244 57),Z4730,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2023,Z5970,Z2023,Z2023⟩,⟨(R u117 Z2787 117),Z6949,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z3028 121),Z7199,(R u65 Z34 65)⟩,⟨Z745,Z4076,Z745,Z745⟩,⟨Z1470,(R (R Z5235 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2318,Z6294,Z2318,Z2318⟩⟩,⟨⟨Z244,(R u64 (R u48 Z3276 48) 64),Z7423,Z244⟩,⟨Z970,Z4387,Z970,Z970⟩,⟨Z1724,Z5560,Z1724,Z1724⟩,⟨(R Z2448 u112 112),Z6538,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R Z462 u14 14),Z3505,Z7641,(R Z462 u14 14)⟩,⟨Z1127,Z4552,Z1127,Z1127⟩,⟨(R u117 Z1907 117),Z5707,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2697 120),Z6815,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u78 Z679 78),Z3718,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1294,(R (R Z4985 u32 32) u96 96),Z1294,Z1294⟩,⟨(R u121 Z2126 121),Z6034,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2845 117),Z7006,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3087,Z7261,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z779 u14 14) u32 32),Z4122,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1500,(R Z5330 u106 106),Z1500,Z1500⟩,⟨Z2347,Z6354,Z2347,Z2347⟩⟩,⟨⟨Z315,Z3357,Z7463,Z315⟩,⟨(R u68 Z1010 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1776,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1776,Z1776⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6590,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z526,Z3551,Z7727,Z526⟩,⟨Z1162,Z4604,Z1162,Z1162⟩,⟨(R Z1950 u40 40),(R Z5756 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2732 53),Z6901,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3778,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1328,(R Z5018 u106 106),Z1328,Z1328⟩,⟨Z2195,Z6092,Z2195,Z2195⟩,⟨(R u57 Z2922 57),Z7063,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u57 (R u53 Z3123 53) 57),Z7298,(R u68 Z160 68)⟩,⟨Z882,Z4198,Z882,Z882⟩,⟨(R u78 Z1546 78),Z5372,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6414,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3417,Z7512,(R u4 Z345 4)⟩,⟨(R u117 Z1065 117),(R (R Z4458 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,(R (R Z5619 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2602,Z6673,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z564 4),Z3596,Z7779,(R u4 Z564 4)⟩,⟨Z1182,Z4648,Z1182,Z1182⟩,⟨(R Z2001 u40 40),Z5805,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2751 117),Z6922,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z711,Z3806,Z711,Z711⟩,⟨(R u91 Z1377 91),(R (R Z5075 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2224,Z6158,Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z7124,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2979 121),Z7180,(R u65 Z22 65)⟩,⟨Z733,Z3881,Z733,Z733⟩,⟨(R u91 Z1423 91),Z5147,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6242,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩⟩,⟨⟨Z199,Z3229,Z7390,Z199⟩,⟨(R Z938 u27 27),Z4278,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u1 Z1663 1),(R (R Z5513 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2420,Z6486,Z2420,Z2420⟩⟩,⟨⟨(R u65 Z418 65),Z3473,Z7585,(R u65 Z418 65)⟩,⟨Z1115,Z4518,Z1115,Z1115⟩,⟨(R u68 Z1864 68),Z5662,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,Z6749,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z627 78),Z3675,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u121 Z1268 121),(R (R Z4924 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5986,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u53 Z2817 53),Z6977,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 (R u91 Z3038 91) 121),Z7212,(R u4 (R u1 Z39 1) 4)⟩,⟨Z749,Z4086,Z749,Z749⟩,⟨Z1474,(R (R Z5239 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2322,Z6309,Z2322,Z2322⟩⟩,⟨⟨(R u78 Z262 78),Z3321,Z7431,(R u78 Z262 78)⟩,⟨(R u4 Z980 4),Z4416,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1735,Z5576,Z1735,Z1735⟩,⟨(R Z2452 u112 112),Z6549,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u78 Z472 78),Z3531,Z7670,(R u78 Z472 78)⟩,⟨Z1135,(R Z4560 u106 106),Z1135,Z1135⟩,⟨(R u117 Z1914 117),Z5719,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2704 120),Z6843,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u78 Z683 78),Z3726,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1302,(R (R Z4990 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2149,Z6050,Z2149,Z2149⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7018,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3094,Z7273,(R u4 Z145 4)⟩,⟨Z811,(R (R Z4138 u32 32) u96 96),Z811,Z811⟩,⟨Z1518,(R (R Z5340 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u48 Z2351 48),Z6366,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z322,Z3373,Z7470,Z322⟩,⟨(R u68 Z1016 68),(R (R Z4436 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1789,(R (R Z5603 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6610,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u91 Z535 91),Z3568,Z7743,(R u91 Z535 91)⟩,⟨Z1166,Z4614,Z1166,Z1166⟩,⟨Z1957,(R Z5763 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2738 117),Z6906,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3784,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1336,Z5026,Z1336,Z1336⟩,⟨Z2210,Z6110,Z2210,Z2210⟩,⟨(R u57 Z2929 57),Z7072,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u121 (R u117 Z3149 117) 121),Z7304,(R u68 Z164 68)⟩,⟨Z890,Z4206,Z890,Z890⟩,⟨Z1568,(R Z5379 u106 106),Z1568,Z1568⟩,⟨(R u48 Z2404 48),Z6434,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3424,Z7522,(R u68 Z365 68)⟩,⟨Z1076,(R (R Z4463 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u4 Z1822 4),(R (R Z5626 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,Z6682,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z580 68),Z3611,Z7794,(R u68 Z580 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4683,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u104 Z2005 104),Z5827,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2759 53),Z6928,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z715,Z3830,Z715,Z715⟩,⟨(R u91 Z1384 91),Z5087,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2233,Z6174,Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z7133,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2950 57),Z7153,(R u1 Z9 1)⟩,⟨Z720,Z3840,Z720,Z720⟩,⟨(R u91 Z1390 91),(R (R Z5116 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2240,Z6194,Z2240,Z2240⟩⟩,⟨⟨(R u68 Z169 68),Z3203,Z7350,(R u68 Z169 68)⟩,⟨Z901,Z4235,Z901,Z901⟩,⟨(R u91 Z1591 91),Z5389,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u48 Z2409 48),Z6450,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3441,Z7531,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1093,(R (R Z4468 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u4 Z1838 4),(R (R Z5638 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2618,Z6702,Z2618,Z2618⟩⟩,⟨⟨(R u68 Z589 68),Z3635,Z7812,(R u68 Z589 68)⟩,⟨(R u120 Z1215 120),Z4704,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u104 Z2012 104),Z5856,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6936,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z3001 57),Z7190,(R u65 Z27 65)⟩,⟨Z738,Z3886,Z738,Z738⟩,⟨Z1436,Z5171,Z1436,Z1436⟩,⟨(R (R Z2294 u106 106) u112 112),Z6258,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3259 u128 128),Z7401,(R u65 Z212 65)⟩,⟨(R u91 Z948 91),Z4312,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1698 65),(R (R Z5520 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,Z6514,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z428 65),Z3493,Z7608,(R u65 Z428 65)⟩,⟨Z1120,Z4534,Z1120,Z1120⟩,⟨(R u53 Z1881 53),(R Z5669 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2680,Z6788,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z633 78),Z3686,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4971,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2086 57),Z6002,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2822 53),Z6992,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3059 64),Z7245,Z88⟩,⟨Z754,Z4110,Z754,Z754⟩,⟨Z1485,(R (R Z5246 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2332,Z6330,Z2332,Z2332⟩⟩,⟨⟨Z281,Z3337,Z7444,Z281⟩,⟨(R u4 Z989 4),(R (R Z4425 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1761,(R (R Z5589 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u48 Z2461 48),Z6558,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z514 u27 27),Z3542,Z7694,(R Z514 u27 27)⟩,⟨Z1153,(R Z4584 u106 106),Z1153,Z1153⟩,⟨Z1931,Z5738,Z1931,Z1931⟩,⟨Z2716,Z6875,Z2716,Z2716⟩⟩,⟨⟨(R u78 Z688 78),Z3738,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1316,Z5003,Z1316,Z1316⟩,⟨Z2159,Z6066,Z2159,Z2159⟩,⟨(R (R u120 Z2907 120) u128 128),Z7034,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3102,Z7287,(R u4 Z153 4)⟩,⟨(R u65 Z845 65),Z4154,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1533,(R (R Z5346 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u48 Z2360 48),Z6386,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z330,Z3384,Z7484,Z330⟩,⟨(R u53 Z1038 53),(R (R Z4445 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1799,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1799,Z1799⟩,⟨Z2573,Z6622,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z551 4),Z3586,Z7759,(R u4 Z551 4)⟩,⟨Z1175,Z4626,Z1175,Z1175⟩,⟨(R u104 Z1965 104),(R Z5781 u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2743 117),Z6913,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z704 78),Z3793,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1369 91),Z5042,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2216,Z6129,Z2216,Z2216⟩,⟨(R u121 Z2934 121),Z7085,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z2954 57),Z7167,(R u1 Z13 1)⟩,⟨Z724,Z3868,Z724,Z724⟩,⟨Z1394,(R (R Z5121 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2245,Z6218,Z2245,Z2245⟩⟩,⟨⟨(R u68 Z173 68),(R Z3207 u128 128),Z7365,(R u68 Z173 68)⟩,⟨Z911,(R (R Z4261 u32 32) u96 96),Z911,Z911⟩,⟨Z1595,Z5406,Z1595,Z1595⟩,⟨Z2413,Z6462,Z2413,Z2413⟩⟩,⟨⟨Z387,Z3462,Z7557,Z387⟩,⟨Z1104,Z4484,Z1104,Z1104⟩,⟨(R u68 Z1853 68),(R (R Z5644 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,Z6721,Z2646,Z2646⟩⟩,⟨⟨Z612,Z3642,Z7843,Z612⟩,⟨(R Z1229 u96 96),Z4722,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2018,Z5958,Z2018,Z2018⟩,⟨(R u117 Z2784 117),Z6942,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3013 57),Z7194,(R u65 Z31 65)⟩,⟨Z742,(R (R Z4070 u32 32) u96 96),Z742,Z742⟩,⟨Z1459,(R (R Z5222 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2310,Z6282,Z2310,Z2310⟩⟩,⟨⟨(R u65 Z219 65),(R u64 Z3265 64),Z7411,(R u65 Z219 65)⟩,⟨(R u91 Z958 91),Z4374,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1712,(R Z5545 u106 106),Z1712,Z1712⟩,⟨Z2445,Z6526,Z2445,Z2445⟩⟩,⟨⟨Z440,Z3500,Z7624,Z440⟩,⟨Z1124,Z4549,Z1124,Z1124⟩,⟨(R u117 Z1900 117),Z5685,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2692 u56 56),Z6801,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z639,Z3712,Z639,Z639⟩,⟨Z1289,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1289,Z1289⟩,⟨(R u121 Z2121 121),Z6020,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6998,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u64 Z3071 64),Z7253,(R u4 (R u1 Z92 1) 4)⟩,⟨Z758,Z4116,Z758,Z758⟩,⟨Z1497,Z5305,Z1497,Z1497⟩,⟨Z2344,Z6340,Z2344,Z2344⟩⟩,⟨⟨Z302,Z3352,Z7456,Z302⟩,⟨(R u68 Z1004 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,(R (R Z5595 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6570,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R Z519 u27 27),Z3547,Z7715,(R Z519 u27 27)⟩,⟨Z1158,Z4598,Z1158,Z1158⟩,⟨(R Z1946 u40 40),Z5752,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u53 Z2726 53),Z6896,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3758,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1322,Z5011,Z1322,Z1322⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R u57 Z2919 57),Z7049,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u57 (R u53 Z3110 53) 57),Z7295,(R u4 Z157 4)⟩,⟨Z864,Z4186,Z864,Z864⟩,⟨(R u78 Z1543 78),(R (R Z5351 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u78 Z2383 78),Z6409,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u4 Z335 4),Z3412,Z7498,(R u4 Z335 4)⟩,⟨(R u117 Z1059 117),(R (R Z4450 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1808,Z1808⟩,⟨Z2585,Z6642,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z560 4),Z3593,Z7769,(R u4 Z560 4)⟩,⟨Z1179,Z4640,Z1179,Z1179⟩,⟨Z1977,Z5795,Z1977,Z1977⟩,⟨(R u117 Z2748 117),Z6919,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z708,Z3800,Z708,Z708⟩,⟨(R u91 Z1374 91),Z5056,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2221,Z6142,Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z7102,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2974 121),Z7177,(R u1 Z18 1)⟩,⟨Z730,Z3877,Z730,Z730⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5126 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2266,Z6226,Z2266,Z2266⟩⟩,⟨⟨(R u1 Z180 1),(R u64 Z3220 64),Z7380,(R u1 Z180 1)⟩,⟨Z916,Z4270,Z916,Z916⟩,⟨Z1599,(R (R Z5510 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2417,Z6480,Z2417,Z2417⟩⟩,⟨⟨(R u1 Z398 1),Z3470,Z7567,(R u1 Z398 1)⟩,⟨Z1110,Z4508,Z1110,Z1110⟩,⟨(R u68 Z1860 68),(R (R Z5651 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2660,Z6734,Z2660,Z2660⟩⟩,⟨⟨(R Z620 u14 14),Z3651,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u57 Z1253 57),Z4732,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2029,Z5974,Z2029,Z2029⟩,⟨(R u117 Z2788 117),Z6954,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u121 (R u91 Z3029 91) 121),Z7200,(R u4 (R u1 Z36 1) 4)⟩,⟨Z746,Z4078,Z746,Z746⟩,⟨Z1471,(R (R Z5236 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2319,Z6298,Z2319,Z2319⟩⟩,⟨⟨(R Z249 u14 14),(R u64 (R (R Z3286 u32 32) u56 56) 64),Z7424,(R Z249 u14 14)⟩,⟨(R u4 Z973 4),Z4390,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1726,Z5565,Z1726,Z1726⟩,⟨(R Z2449 u112 112),Z6541,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z464,Z3506,Z7647,Z464⟩,⟨Z1128,(R Z4554 u106 106),Z1128,Z1128⟩,⟨(R u117 Z1909 117),(R Z5708 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2698 120),Z6825,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u78 Z680 78),Z3719,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1296,(R (R Z4986 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u121 Z2128 121),Z6038,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2846 117),Z7012,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3088,Z7262,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 Z785 78),Z4126,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1505,Z5332,Z1505,Z1505⟩,⟨Z2348,Z6358,Z2348,Z2348⟩⟩,⟨⟨Z316,Z3359,Z7464,Z316⟩,⟨(R u68 Z1012 68),(R (R Z4433 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1782,(R (R Z5599 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6592,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),Z3563,Z7728,(R u91 Z529 91)⟩,⟨Z1163,Z4609,Z1163,Z1163⟩,⟨(R u104 Z1951 104),(R Z5759 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2735 53),Z6902,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z696 78),Z3780,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1329,(R Z5019 u106 106),Z1329,Z1329⟩,⟨Z2196,Z6094,Z2196,Z2196⟩,⟨(R u57 Z2926 57),Z7068,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u121 (R u117 Z3136 117) 121),Z7299,(R u68 Z161 68)⟩,⟨Z885,(R (R Z4202 u32 32) u96 96),Z885,Z885⟩,⟨(R Z1548 u96 96),(R Z5373 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2401,Z6418,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z346 4),Z3418,Z7514,(R u4 Z346 4)⟩,⟨(R u117 Z1067 117),(R (R Z4460 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,(R (R Z5622 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2605,Z6674,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z566 4),Z3599,Z7787,(R u4 Z566 4)⟩,⟨Z1183,Z4674,Z1183,Z1183⟩,⟨(R Z2002 u40 40),Z5816,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u117 Z2752 117),Z6923,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z712,Z3808,Z712,Z712⟩,⟨(R u91 Z1378 91),Z5076,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2226,Z6160,Z2226,Z2226⟩,⟨(R u121 Z2942 121),Z7126,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2981 121),Z7183,(R u65 Z23 65)⟩,⟨Z734,Z3882,Z734,Z734⟩,⟨(R u91 Z1424 91),(R Z5148 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6246,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3237,Z7392,(R u65 Z202 65)⟩,⟨Z940,Z4294,Z940,Z940⟩,⟨(R u1 Z1677 1),(R (R Z5515 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2421,Z6493,Z2421,Z2421⟩⟩,⟨⟨(R u65 Z421 65),Z3477,Z7586,(R u65 Z421 65)⟩,⟨Z1116,Z4520,Z1116,Z1116⟩,⟨Z1871,(R Z5663 u106 106),Z1871,Z1871⟩,⟨Z2665,Z6761,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z628 78),Z3677,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u121 Z1270 121),(R (R Z4939 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5989,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u53 Z2818 53),Z6979,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 Z3039 121),Z7222,(R u68 (R u65 Z62 65) 68)⟩,⟨Z750,Z4088,Z750,Z750⟩,⟨Z1475,(R (R Z5241 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2323,Z6310,Z2323,Z2323⟩⟩,⟨⟨(R u78 Z263 78),Z3323,Z7434,(R u78 Z263 78)⟩,⟨(R u4 Z982 4),Z4418,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1736,Z5584,Z1736,Z1736⟩,⟨Z2453,Z6550,Z2453,Z2453⟩⟩,⟨⟨(R u78 Z478 78),Z3534,Z7679,(R u78 Z478 78)⟩,⟨Z1137,(R Z4568 u106 106),Z1137,Z1137⟩,⟨(R u117 Z1917 117),Z5722,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2706,Z6845,Z2706,Z2706⟩⟩,⟨⟨(R u78 Z684 78),Z3729,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1305,Z4991,Z1305,Z1305⟩,⟨Z2151,Z6054,Z2151,Z2151⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7019,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3098,Z7275,(R u4 Z146 4)⟩,⟨(R u1 Z814 1),(R (R Z4139 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5341 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2353,Z6370,Z2353,Z2353⟩⟩,⟨⟨Z323,Z3375,Z7471,Z323⟩,⟨Z1018,(R (R Z4437 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1790,(R (R Z5605 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6614,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u91 Z538 91),Z3581,Z7744,(R u91 Z538 91)⟩,⟨Z1167,Z4616,Z1167,Z1167⟩,⟨(R u104 Z1961 104),(R Z5765 u106 106),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2739 117),Z6907,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3786,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1337,Z5028,Z1337,Z1337⟩,⟨Z2212,Z6114,Z2212,Z2212⟩,⟨(R u121 Z2930 121),Z7074,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3158,Z7315,(R u68 Z165 68)⟩,⟨Z892,Z4218,Z892,Z892⟩,⟨Z1569,(R Z5380 u106 106),Z1569,Z1569⟩,⟨(R u48 Z2405 48),Z6437,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u68 Z366 68),Z3425,Z7523,(R u68 Z366 68)⟩,⟨Z1087,(R (R Z4464 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u4 Z1827 4),(R (R Z5627 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,Z6689,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z581 68),Z3613,Z7798,(R u68 Z581 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z4684,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u104 Z2007 104),Z5830,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2760 53),Z6929,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z716,Z3833,Z716,Z716⟩,⟨(R u91 Z1386 91),(R (R Z5102 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2236,Z6178,Z2236,Z2236⟩,⟨Z2946,Z7134,Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2951 57),Z7155,(R u1 Z10 1)⟩,⟨Z721,Z3854,Z721,Z721⟩,⟨(R u91 Z1391 91),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2241,Z6202,Z2241,Z2241⟩⟩,⟨⟨(R u68 Z170 68),Z3204,Z7353,(R u68 Z170 68)⟩,⟨Z903,Z4242,Z903,Z903⟩,⟨(R u91 Z1592 91),Z5395,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u48 Z2410 48),Z6453,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u68 Z377 68),Z3445,Z7536,(R u68 Z377 68)⟩,⟨Z1098,(R Z4476 u106 106),Z1098,Z1098⟩,⟨(R Z1839 u40 40),(R (R Z5640 u32 32) u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2623,Z6714,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z590 68),Z3637,Z7813,(R u68 Z590 68)⟩,⟨(R u120 Z1218 120),Z4706,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u104 Z2013 104),Z5862,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6937,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3002 57),Z7191,(R u65 Z28 65)⟩,⟨Z739,Z3889,Z739,Z739⟩,⟨(R Z1446 u96 96),Z5192,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2295,Z6262,Z2295,Z2295⟩⟩,⟨⟨(R u65 Z213 65),(R Z3260 u128 128),Z7406,(R u65 Z213 65)⟩,⟨(R u91 Z952 91),(R (R Z4370 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1700 65),Z5524,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2442,Z6518,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z430 65),Z3495,Z7609,(R u65 Z430 65)⟩,⟨Z1121,Z4542,Z1121,Z1121⟩,⟨(R u53 Z1885 53),(R Z5670 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2689 u56 56),Z6789,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u78 Z634 78),Z3688,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u121 Z1279 121),Z4978,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z6010,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6994,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3061,Z7248,(R u4 (R u1 Z89 1) 4)⟩,⟨Z755,Z4112,Z755,Z755⟩,⟨Z1487,Z5257,Z1487,Z1487⟩,⟨Z2334,Z6334,Z2334,Z2334⟩⟩,⟨⟨Z289,Z3339,Z7448,Z289⟩,⟨(R u4 Z990 4),(R (R Z4426 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1762 u106 106),(R (R Z5590 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6561,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z515,Z3543,Z7695,Z515⟩,⟨Z1155,(R Z4586 u106 106),Z1155,Z1155⟩,⟨Z1933,Z5740,Z1933,Z1933⟩,⟨(R u53 Z2722 53),Z6884,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3739,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1317,Z5004,Z1317,Z1317⟩,⟨Z2160,Z6070,Z2160,Z2160⟩,⟨(R u57 Z2916 57),Z7037,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3103 u128 128),Z7288,(R u4 Z154 4)⟩,⟨(R u65 Z849 65),Z4167,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1534 78),(R (R Z5347 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 Z2362 48),Z6390,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z332,Z3385,Z7486,Z332⟩,⟨(R u117 Z1053 117),(R (R Z4446 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1802,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1802,Z1802⟩,⟨Z2576,Z6634,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z554 4),Z3587,Z7760,(R u4 Z554 4)⟩,⟨Z1176,Z4628,Z1176,Z1176⟩,⟨(R u104 Z1966 104),(R Z5786 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2744 117),Z6914,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z705,Z3794,Z705,Z705⟩,⟨(R u91 Z1370 91),Z5044,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2217,Z6130,Z2217,Z2217⟩,⟨(R u121 Z2935 121),Z7087,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z2955 57),Z7173,(R u1 Z14 1)⟩,⟨Z725,Z3873,Z725,Z725⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5122 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u48 Z2247 48),Z6220,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3208 u128 128),Z7366,(R u68 Z174 68)⟩,⟨Z913,(R (R Z4262 u32 32) u96 96),Z913,Z913⟩,⟨(R u91 Z1596 91),Z5407,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2414,Z6466,Z2414,Z2414⟩⟩,⟨⟨(R u1 Z389 1),Z3464,Z7558,(R u1 Z389 1)⟩,⟨Z1105,Z4496,Z1105,Z1105⟩,⟨(R u68 Z1854 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,Z6726,Z2648,Z2648⟩⟩,⟨⟨Z614,Z3644,Z7844,Z614⟩,⟨Z1235,Z4724,Z1235,Z1235⟩,⟨Z2021,Z5962,Z2021,Z2021⟩,⟨(R u117 Z2785 117),Z6943,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3026 121),Z7197,(R u65 Z32 65)⟩,⟨Z743,(R (R Z4071 u32 32) u96 96),Z743,Z743⟩,⟨Z1461,Z5233,Z1461,Z1461⟩,⟨Z2313,Z6284,Z2313,Z2313⟩⟩,⟨⟨Z225,(R u64 (R u48 Z3267 48) 64),Z7418,Z225⟩,⟨(R u91 Z961 91),(R Z4382 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1720,(R Z5549 u106 106),Z1720,Z1720⟩,⟨Z2446,Z6533,Z2446,Z2446⟩⟩,⟨⟨Z456,Z3501,Z7627,Z456⟩,⟨Z1125,Z4550,Z1125,Z1125⟩,⟨(R u117 Z1903 117),Z5686,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2693 120),Z6802,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z641,Z3713,Z641,Z641⟩,⟨Z1290,(R (R Z4982 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u121 Z2123 121),Z6022,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2843 117),Z7004,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3072,Z7254,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u48 Z765 48),Z4118,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1498,(R (R Z5327 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2345,Z6342,Z2345,Z2345⟩⟩,⟨⟨Z303,Z3353,Z7457,Z303⟩,⟨(R u68 Z1006 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1770,(R (R Z5596 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6581,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u91 Z522 91),Z3548,Z7723,(R u91 Z522 91)⟩,⟨Z1160,Z4600,Z1160,Z1160⟩,⟨(R Z1948 u40 40),(R Z5753 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2729 53),Z6897,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3763,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1325,(R Z5012 u106 106),Z1325,Z1325⟩,⟨Z2190,Z6086,Z2190,Z2190⟩,⟨(R u57 Z2920 57),Z7050,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u57 (R u53 Z3116 53) 57),Z7296,(R u4 Z158 4)⟩,⟨Z869,Z4188,Z869,Z869⟩,⟨Z1544,Z5361,Z1544,Z1544⟩,⟨(R u78 Z2384 78),Z6410,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u4 Z339 4),Z3413,Z7502,(R u4 Z339 4)⟩,⟨(R u117 Z1062 117),(R (R Z4452 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1813,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1813,Z1813⟩,⟨Z2599,Z6644,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z561 4),Z3594,Z7772,(R u4 Z561 4)⟩,⟨Z1180,Z4644,Z1180,Z1180⟩,⟨Z1995,Z5802,Z1995,Z1995⟩,⟨(R u117 Z2749 117),Z6920,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z709,Z3801,Z709,Z709⟩,⟨(R u91 Z1375 91),Z5057,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2222,Z6150,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z7104,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z2976 121),Z7178,(R u65 Z20 65)⟩,⟨Z731,Z3878,Z731,Z731⟩,⟨(R Z1420 u32 32),Z5130,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2276,Z6234,Z2276,Z2276⟩⟩,⟨⟨(R u1 Z186 1),(R u64 Z3221 64),Z7388,(R u1 Z186 1)⟩,⟨Z917,(R Z4275 u106 106),Z917,Z917⟩,⟨(R Z1603 u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2418,Z6482,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z405 1),Z3471,Z7575,(R u1 Z405 1)⟩,⟨Z1113,Z4510,Z1113,Z1113⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5652 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2661,Z6744,Z2661,Z2661⟩⟩,⟨⟨(R Z621 u14 14),Z3653,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u57 Z1254 57),(R (R Z4908 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5978,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u117 Z2789 117),Z6964,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 Z3036 121),Z7210,(R u4 (R u1 Z37 1) 4)⟩,⟨Z747,Z4080,Z747,Z747⟩,⟨Z1472,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1472,Z1472⟩,⟨Z2320,Z6302,Z2320,Z2320⟩⟩,⟨⟨(R Z250 u14 14),Z3317,Z7429,(R Z250 u14 14)⟩,⟨(R u4 Z976 4),Z4398,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1729,Z5572,Z1729,Z1729⟩,⟨(R Z2450 u112 112),Z6542,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R Z466 u14 14),Z3527,Z7649,(R Z466 u14 14)⟩,⟨Z1129,(R Z4556 u106 106),Z1129,Z1129⟩,⟨(R u117 Z1911 117),(R Z5715 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2699 120),Z6826,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u78 Z681 78),Z3721,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1299,(R (R Z4988 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2131 u106 106),Z6042,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2847 117),Z7013,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3092,Z7268,(R u4 Z143 4)⟩,⟨(R u78 Z786 78),Z4127,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1507,Z5334,Z1507,Z1507⟩,⟨(R u48 Z2349 48),Z6361,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z317,Z3370,Z7465,Z317⟩,⟨(R u68 Z1013 68),(R (R Z4434 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1787,(R (R Z5600 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6594,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u91 Z531 91),Z3564,Z7730,(R u91 Z531 91)⟩,⟨Z1164,Z4610,Z1164,Z1164⟩,⟨(R u104 Z1952 104),(R Z5760 u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2736 53),Z6904,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z697 78),Z3782,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1330,Z5021,Z1330,Z1330⟩,⟨Z2198,Z6102,Z2198,Z2198⟩,⟨(R u57 Z2927 57),Z7070,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u121 (R u117 Z3142 117) 121),Z7302,(R u68 Z162 68)⟩,⟨Z887,(R (R Z4203 u32 32) u96 96),Z887,Z887⟩,⟨Z1553,(R Z5374 u106 106),Z1553,Z1553⟩,⟨(R u48 Z2402 48),Z6422,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3420,Z7517,(R u4 Z351 4)⟩,⟨(R u117 Z1069 117),(R (R Z4461 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,(R (R Z5623 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2606,Z6676,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z574 68),Z3601,Z7788,(R u68 Z574 68)⟩,⟨(R Z1203 u32 32),Z4676,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2003,Z5823,Z2003,Z2003⟩,⟨Z2753,Z6924,Z2753,Z2753⟩⟩,⟨⟨Z713,Z3809,Z713,Z713⟩,⟨(R u91 Z1379 91),(R Z5078 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2228,Z6162,Z2228,Z2228⟩,⟨(R u121 Z2943 121),Z7129,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2998 u106 106),Z7184,(R u65 Z24 65)⟩,⟨Z735,Z3883,Z735,Z735⟩,⟨(R u91 Z1429 91),(R Z5149 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6250,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3256,Z7398,(R u65 Z206 65)⟩,⟨(R Z941 u27 27),Z4302,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1689 65),(R (R Z5516 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z6494,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z422 65),Z3488,Z7594,(R u65 Z422 65)⟩,⟨Z1117,Z4522,Z1117,Z1117⟩,⟨(R u53 Z1874 53),(R Z5664 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z6779,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z629 78),Z3682,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u121 Z1271 121),Z4946,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5990,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u53 Z2819 53),Z6987,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 (R u91 Z3040 91) 121),Z7224,(R u68 (R u65 Z63 65) 68)⟩,⟨Z751,Z4090,Z751,Z751⟩,⟨Z1476,(R (R Z5242 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2325,Z6313,Z2325,Z2325⟩⟩,⟨⟨(R u78 Z268 78),Z3325,Z7439,(R u78 Z268 78)⟩,⟨(R u4 Z984 4),(R (R Z4421 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1738,Z5586,Z1738,Z1738⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6553,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R Z490 u106 106),Z3538,Z7689,(R Z490 u106 106)⟩,⟨Z1138,(R Z4572 u106 106),Z1138,Z1138⟩,⟨Z1919,Z5724,Z1919,Z1919⟩,⟨Z2707,Z6848,Z2707,Z2707⟩⟩,⟨⟨(R u78 Z685 78),Z3733,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1310,Z4994,Z1310,Z1310⟩,⟨Z2154,Z6058,Z2154,Z2154⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7027,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3099 u128 128),Z7283,(R u4 Z147 4)⟩,⟨Z833,(R (R Z4140 u32 32) u96 96),Z833,Z833⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5342 u32 32) u96 96) u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2354,Z6374,Z2354,Z2354⟩⟩,⟨⟨Z327,Z3376,Z7479,Z327⟩,⟨Z1023,(R (R Z4438 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1791,(R (R Z5606 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6616,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z541,Z3582,Z7745,Z541⟩,⟨Z1169,Z4618,Z1169,Z1169⟩,⟨(R u104 Z1962 104),(R Z5766 u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2740 117),Z6908,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z701 78),Z3787,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1338,Z5030,Z1338,Z1338⟩,⟨Z2213,Z6118,Z2213,Z2213⟩,⟨(R u121 Z2931 121),Z7077,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u64 Z3173 64),Z7317,(R u68 Z166 68)⟩,⟨Z895,Z4219,Z895,Z895⟩,⟨Z1573,(R Z5381 u106 106),Z1573,Z1573⟩,⟨(R u48 Z2406 48),Z6438,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3427,Z7526,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1088,(R (R Z4465 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u4 Z1828 4),(R (R Z5629 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,Z6690,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z583 68),Z3620,Z7799,(R u68 Z583 68)⟩,⟨Z1209,Z4688,Z1209,Z1209⟩,⟨(R u104 Z2008 104),Z5837,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2761 53),Z6933,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z717,Z3835,Z717,Z717⟩,⟨(R u91 Z1387 91),(R Z5105 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2237,Z6182,Z2237,Z2237⟩,⟨(R u57 Z2947 57),Z7135,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39428 ok39428)
