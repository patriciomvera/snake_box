import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s39573 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7852564533) (lf 7969885230639977381902) (lf 155653)) (node (lf 34636696870935) (lf 1144014369970962486) (lf 891813886658396216) (lf 34636696870935)) (node (lf 105015777091751) (lf 7600977391653600460852) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761685926038) (lf 1130522264061280282) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 1646745) (lf 3162383) (lf 891794095449096212) (lf 1646745)) (node (lf 99517413531813) (lf 1026943869403299936) (lf 99517413531813) (lf 99517413531813)) (node (lf 138551150198964) (lf 131955086458956) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510305311) (lf 1044959919931719728) (lf 6510305311) (lf 6510305311))) (node (node (lf 10805715085) (lf 3326265) (lf 6789194537325686030362) (lf 10805715085)) (node (lf 11745452171) (lf 981902372551442460) (lf 11745452171) (lf 11745452171)) (node (lf 127008023109831) (lf 9298167932724164952142) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044961022799544484) (lf 5682263784414951669772) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10805780629) (lf 3252619) (lf 7969885240535582031904) (lf 10805780629)) (node (lf 11216124826914660876304) (lf 8043618180232095678508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1062970472097415308) (lf 1130506870092955662) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315497005) (lf 855760900383555596) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1204359) (lf 1007707) (lf 693635711844433940) (lf 1204359)) (node (lf 105014032031895) (lf 15033171973) (lf 972885277557784644) (lf 105014032031895)) (node (lf 1405154423310975000) (lf 8043618185729653817398) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384969) (lf 1130512368859136032) (lf 14564384969) (lf 14564384969))) (node (node (lf 7453250302387237781643) (lf 3293463) (lf 6936696430122569564182) (lf 7453250302387237781643)) (node (lf 96218610196643) (lf 1008893184392282140) (lf 96218610196643) (lf 96218610196643)) (node (lf 11732696719070564040734) (lf 138552827412566) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 8523472927) (lf 1022425979681292348) (lf 8523472927) (lf 8523472927))) (node (node (lf 14161207443) (lf 3342663) (lf 7969849208440028119066) (lf 14161207443)) (node (lf 103915460059277) (lf 8043555122140730982430) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047159881) (lf 9298167939321234718810) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498697) (lf 7010438364923710062604) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 102815008776331) (lf 1089543) (lf 7010591500505180471332) (lf 102815008776331)) (node (lf 3959857203) (lf 8265069181109560524844) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 1022413882368851988) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 6936642382528994508814) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1220741) (lf 2089087) (lf 738671708118220820) (lf 1220741)) (node (lf 10625756950164884652048) (lf 16912539772) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105016045559987) (lf 9371954895824997842998) (lf 105016045559987) (lf 105016045559987)) (node (lf 120410684874907) (lf 1022425978070679588) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 25840603766799) (lf 3309861) (lf 828744800177422358) (lf 25840603766799)) (node (lf 3288670247) (lf 1035926877187244060) (lf 3288670247) (lf 3288670247)) (node (lf 9371806279240076607646) (lf 139653278580836) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510321745) (lf 1022425980218163268) (lf 6510321745) (lf 6510321745))) (node (node (lf 47832447049751) (lf 3342681) (lf 8117306070738196004896) (lf 47832447049751)) (node (lf 34637904994343) (lf 131951999451166) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893198019) (lf 1022401787203895308) (lf 13893198019) (lf 13893198019)) (node (lf 893027) (lf 6936696424625011425292) (lf 893027) (lf 893027))) (node (node (lf 33537051025429) (lf 927828393717252126) (lf 8117414160427787976742) (lf 33537051025429)) (node (lf 31339638464533) (lf 8264979110216524578862) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1022405086409916438) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 7010456380421731205134) (lf 1974385) (lf 1974385)))) (node (node (node (lf 598041) (lf 3260675) (lf 7010591491709087449108) (lf 598041)) (node (lf 12013838499) (lf 1144027563976278094) (lf 12013838499) (lf 12013838499)) (node (lf 33539064504365) (lf 8265105217603160948794) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718491165) (lf 124805710479398) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 7600842271574581174406) (lf 3211569) (lf 990874387568263190) (lf 7600842271574581174406)) (node (lf 12416589993) (lf 16912449564) (lf 12416589993) (lf 12416589993)) (node (lf 13758963909) (lf 9298167931624653324364) (lf 13758963909) (lf 13758963909)) (node (lf 843875) (lf 138003205521488) (lf 843875) (lf 843875))) (node (node (lf 7896026205551422750854) (lf 3539301) (lf 7010609512704666730528) (lf 7896026205551422750854)) (node (lf 105015105904783) (lf 9371909846634584522782) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827885064449117683724) (lf 1130524462145044492) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 6789194529629104635916) (lf 1958059) (lf 1958059))) (node (node (lf 85837127663781805736280084) (lf 11678048302) (lf 7969849220534656024624) (lf 85837127663781805736280084)) (node (lf 846777897163571348) (lf 9371873826633658515502) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120960373522580) (lf 1044959918186889238) (lf 120960373522580) (lf 120960373522580)) (node (lf 958547) (lf 7969741115451901263886) (lf 958547) (lf 958547))))) (node (node (node (node (lf 548871) (lf 7986798679) (lf 6493929535256949604372) (lf 548871)) (node (lf 4228112411) (lf 927843786880041018) (lf 891816085681651772) (lf 4228112411)) (node (lf 105015642742935) (lf 8043744285419708792884) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1022407286104293408) (lf 1777753) (lf 1777753))) (node (node (lf 1006739467) (lf 3293455) (lf 1044916484390387732) (lf 1006739467)) (node (lf 6641602578041397330052) (lf 1135030260460388448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 119860592590926) (lf 1564735) (lf 1564735)) (node (lf 8523620431) (lf 1130507972423172152) (lf 8523620431) (lf 8523620431))) (node (node (lf 1204243) (lf 3473723) (lf 7305703371390492999706) (lf 1204243)) (node (lf 1417261) (lf 1135026961187029020) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093574) (lf 9298140915524447191126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 6789068428839538032652) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14563942553) (lf 3375485) (lf 1044923081460154400) (lf 14563942553)) (node (lf 132503030849705) (lf 117659287601196) (lf 132503030849705) (lf 132503030849705)) (node (lf 5436465167) (lf 1130512367651176462) (lf 5436465167) (lf 5436465167)) (node (lf 16175177901) (lf 882782498147827724) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1335435) (lf 2056411) (lf 6493974571253223391252) (lf 1335435)) (node (lf 855771900802187414) (lf 15301640197) (lf 1044956066809086032) (lf 855771900802187414)) (node (lf 12416639145) (lf 113261912113206) (lf 12416639145) (lf 12416639145)) (node (lf 1777817) (lf 1130522264463933472) (lf 1777817) (lf 1777817))) (node (node (lf 80999653353768227677749252) (lf 3490077) (lf 7969714098252183502870) (lf 80999653353768227677749252)) (node (lf 127005875314855) (lf 11543085084) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911243935) (lf 126458467762266) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510321745) (lf 1022435875286089788) (lf 6510321745) (lf 6510321745))) (node (node (lf 1220629) (lf 3490125) (lf 891797393983979546) (lf 1220629)) (node (lf 130304812916909) (lf 8264961087021922041886) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270277) (lf 9372081016405773746266) (lf 14564270277) (lf 14564270277)) (node (lf 15638257893) (lf 5903651734897633214476) (lf 15638257893) (lf 15638257893))) (node (node (lf 120409073868939) (lf 1089564) (lf 846766895268331556) (lf 120409073868939)) (node (lf 12550840499) (lf 8265123224305089069100) (lf 12550840499) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 1130507970007253012) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735087) (lf 5682272792713718054926) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 122887) (lf 17114808510) (lf 747678907372978196) (lf 122887)) (node (lf 123705863954577) (lf 17046757502) (lf 123705863954577) (lf 123705863954577)) (node (lf 103916399648923) (lf 119859250413626) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224362949183415074970) (lf 1022435873675477028) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 81605370723237347941498886) (lf 3260711) (lf 7305757412386998288406) (lf 81605370723237347941498886)) (node (lf 3825541157) (lf 1144014369366392860) (lf 3825541157) (lf 3825541157)) (node (lf 13624713411) (lf 138554572243056) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 1022435875822960708) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 84023517546408279848181766) (lf 3473755) (lf 7010510433512864399392) (lf 84023517546408279848181766)) (node (lf 91277957943850287122169894) (lf 8043699237328807100446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698504331) (lf 1022408384273760268) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 720652911562194956) (lf 811083) (lf 811083))) (node (node (lf 51131384569883) (lf 1134993976576671774) (lf 8117423167627042734118) (lf 51131384569883)) (node (lf 93091568025196665124454420) (lf 117659421818926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352197) (lf 1022420479572934678) (lf 14564352197) (lf 14564352197)) (node (lf 7584161873) (lf 6493974567954688507918) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1187975) (lf 3514795) (lf 7010609506107596963860) (lf 1187975)) (node (lf 1351717) (lf 1008923973201428566) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 9298140900131284402234) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 1130524463889874982) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 2214731791) (lf 3375413) (lf 6936696432321592819738) (lf 2214731791)) (node (lf 3154485291) (lf 1008918473160097820) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 8265105228598277226574) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 1022438076188426328) (lf 1859747) (lf 1859747))) (node (node (lf 3825410071) (lf 3457383) (lf 8117414157129253093408) (lf 3825410071)) (node (lf 7010555477762724118670) (lf 9371927861033094037534) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849541) (lf 1130485979371716622) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056363) (lf 792710505600253964) (lf 2056363) (lf 2056363))) (node (node (lf 1302559) (lf 12080021509) (lf 8560172052492199690288) (lf 1302559)) (node (lf 1499191) (lf 9371954891426951331886) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 1022408385213284378) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 7305703364793423233038) (lf 811059) (lf 811059))))) (node (node (node (node (lf 286739) (lf 1900760) (lf 675621313334919188) (lf 286739)) (node (lf 4228112399) (lf 13825515598) (lf 990895278289190972) (lf 4228112399)) (node (lf 855785096552431766) (lf 9371927873127721943092) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12691792317210438467608) (lf 1022418281220735008) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 10403029131) (lf 3227925) (lf 6936669408524805292054) (lf 10403029131)) (node (lf 8412526040113757855876) (lf 1144040758115811430) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 34638576082975) (lf 131955220676686) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523571287) (lf 124806918438968) (lf 8523571287) (lf 8523571287))) (node (node (lf 1812127763) (lf 3309887) (lf 6936804518712649908250) (lf 1812127763)) (node (lf 33538124849165) (lf 1135030259721961500) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416071) (lf 9298167937122211463254) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 7969660049559096819724) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 32437673631771) (lf 3473789) (lf 7010510435711887654948) (lf 32437673631771)) (node (lf 797232803100295312) (lf 131952938975276) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131405532684431) (lf 1022438071222370318) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484301) (lf 972854491232206860) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1597603) (lf 8389500989) (lf 720657309608706068) (lf 1597603)) (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (node (lf 833265998702641304) (lf 131953610063926) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241869851) (lf 1022408385884373028) (lf 6241869851) (lf 6241869851))) (node (node (lf 112709673787531) (lf 3244321) (lf 7010501420816051503126) (lf 112709673787531)) (node (lf 127005875364007) (lf 927837185984806940) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833775) (lf 125359358771296) (lf 140200551833775) (lf 140200551833775)) (node (lf 794713) (lf 1044959920737026108) (lf 794713) (lf 794713))) (node (node (lf 10182836929063844724740) (lf 3260753) (lf 1044919782925271066) (lf 10182836929063844724740)) (node (lf 130304812884109) (lf 8855274911780210950174) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 9372026976508780085344) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 7010456379322219577356) (lf 15638257865) (lf 15638257865))) (node (node (lf 981886983952621706) (lf 117656804573212) (lf 990882084149657636) (lf 981886983952621706)) (node (lf 12282388643) (lf 98967723868206) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 124804502519828) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 7010438366023221690382) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1171591) (lf 8523849825) (lf 7010555462912068419604) (lf 1171591)) (node (lf 123156108132496) (lf 1144026464598868044) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015911211163) (lf 139650460008506) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057755) (lf 1022418281623388198) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 113810124972175) (lf 3440941) (lf 7305766419586253045782) (lf 113810124972175)) (node (lf 7046897705) (lf 1144016568389681180) (lf 7046897705) (lf 7046897705)) (node (lf 8338874188302428700867) (lf 8265069198701746569292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101296856) (lf 124807857963078) (lf 15101296856) (lf 15101296856))) (node (node (lf 100615985488019) (lf 3318163) (lf 7010555469509138186272) (lf 100615985488019)) (node (lf 97318524510375) (lf 8043708244528061857822) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 1022421578413490188) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 6125057699778824273932) (lf 1958125) (lf 1958125))) (node (node (lf 33537319477261) (lf 11543085061) (lf 1044926379995037734) (lf 33537319477261)) (node (lf 103915996995749) (lf 131953073193006) (lf 103915996995749) (lf 103915996995749)) (node (lf 14161584277) (lf 1022424877619511318) (lf 14161584277) (lf 14161584277)) (node (lf 132507192074417) (lf 8117288046444081840142) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1187973) (lf 3211529) (lf 8560136008302017871892) (lf 1187973)) (node (lf 55528894341157) (lf 1135024762902249558) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810909) (lf 9372026955618059157562) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305037) (lf 1130507971886301232) (lf 15101305037) (lf 15101305037))) (node (node (lf 3288473613) (lf 3424567) (lf 7969714100451206758426) (lf 3288473613)) (node (lf 3959775267) (lf 1144026463994478620) (lf 3959775267) (lf 3959775267)) (node (lf 98530627489893313900199942) (lf 9371909873022863589454) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 5903597691702104670220) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5972893717) (lf 3441003) (lf 855771895499833376) (lf 5972893717)) (node (lf 8781505959783715618958) (lf 9371954882630858309662) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 1130491476929937422) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 828739302619283468) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214846491) (lf 1008905281503756340) (lf 8560280138883256778800) (lf 2214846491)) (node (lf 30239992635415) (lf 112162266251316) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151175) (lf 1130506870898262042) (lf 5839151175) (lf 5839151175)) (node (lf 2056403) (lf 7010609502809062080526) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 1204357) (lf 15571026104) (lf 6789095454835348815892) (lf 1204357)) (node (lf 88521357582479) (lf 14362402902) (lf 990896377800818750) (lf 88521357582479)) (node (lf 31339772813337) (lf 9371954894725486215220) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777879) (lf 1022421579755667488) (lf 1777879) (lf 1777879))) (node (node (lf 11476787339) (lf 3162391) (lf 8559982887014198624278) (lf 11476787339)) (node (lf 56628003266595) (lf 1144046255808168048) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823216672815) (lf 123159664394326) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523571231) (lf 1044959920468590648) (lf 8523571231) (lf 8523571231))) (node (node (lf 12013707411) (lf 3342661) (lf 846761397710192666) (lf 12013707411)) (node (lf 97318390292645) (lf 1135039055815114780) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286981) (lf 9372081014206750490710) (lf 5973286981) (lf 5973286981)) (node (lf 1071984270166999206) (lf 5903633720499123699724) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 50031738740763) (lf 3244417) (lf 7231916400593078714404) (lf 50031738740763)) (node (lf 1080961229026295952) (lf 7896125292435443646508) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 130855776895118) (lf 1130488178797658132) (lf 130855776895118) (lf 130855776895118)) (node (lf 7584211047) (lf 5534689832924518449166) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 172037) (lf 139105000063196) (lf 6125057704176870785044) (lf 172037)) (node (lf 53328528777233) (lf 16107217008) (lf 53328528777233) (lf 53328528777233)) (node (lf 94905178124558541550665754) (lf 8265069186607118663734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584816600607743361050) (lf 1130506871569350692) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 918813498284261508) (lf 3178789) (lf 6936768487716607623190) (lf 918813498284261508)) (node (lf 8486322024707362447494) (lf 1080959575597105180) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1144019321196298414) (lf 139653010145376) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 794657) (lf 1022435875420307518) (lf 794657) (lf 794657))) (node (node (lf 12147925139) (lf 3211609) (lf 6493992592248802672672) (lf 12147925139)) (node (lf 8707709976289488486540) (lf 113260301500446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 124807187226684) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 6051252709085342334988) (lf 15638241449) (lf 15638241449))) (node (node (lf 18143888236557) (lf 138547525812252) (lf 828753596270444582) (lf 18143888236557)) (node (lf 6863008549520194945170) (lf 8043600166933097791534) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 1130524462681915412) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 8559964868217642598414) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 204817) (lf 211114689265776) (lf 7969786154746709934100) (lf 204817)) (node (lf 2617548835) (lf 1008919575289135182) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150619963546) (lf 8043708259921224646714) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 1130507971215212582) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 113811198828687) (lf 3440943) (lf 882787995705966614) (lf 113811198828687)) (node (lf 15637749927) (lf 14630469660) (lf 15637749927) (lf 15637749927)) (node (lf 13490495683) (lf 8265123241897275113548) (lf 13490495683) (lf 13490495683)) (node (lf 15101264032) (lf 1022438074980466758) (lf 15101264032) (lf 15101264032))) (node (node (lf 6715326495144419672198) (lf 3391845) (lf 6936804522011184791584) (lf 6715326495144419672198)) (node (lf 97318524477583) (lf 8043744273325080887326) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140365) (lf 124803965648908) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 8117306059743079727116) (lf 1941675) (lf 1941675))) (node (node (lf 51129237020685) (lf 963864887317676076) (lf 846773492338098224) (lf 51129237020685)) (node (lf 103916265447573) (lf 8265060175009817395246) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832672917) (lf 137998776270870) (lf 14832672917) (lf 14832672917)) (node (lf 132507124990128) (lf 7010501416418004992014) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 1253521) (lf 3326217) (lf 8117423157731438084116) (lf 1253521)) (node (lf 99517145063587) (lf 1008926172358901850) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021037) (lf 119860458373196) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232520908) (lf 138000521101360) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 5436219409) (lf 3211577) (lf 8117306067439661121562) (lf 5436219409)) (node (lf 12550774955) (lf 1026933971449659420) (lf 12550774955) (lf 12550774955)) (node (lf 127008023060679) (lf 9371927887421373104206) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 6936615359831718608908) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10268893333) (lf 3482023) (lf 882793493264105504) (lf 10268893333)) (node (lf 11215841098488869093392) (lf 98967589650476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990904631520952460) (lf 1022413881966198798) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315693645) (lf 7969840193544191967244) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636831121423) (lf 12214919222) (lf 855785089639366712) (lf 34636831121423)) (node (lf 93696104730988573316399126) (lf 123157382692916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 1022425977399590938) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 7969849201842958352398) (lf 1728691) (lf 1728691)))))) (node (node (node (node (node (lf 286725) (lf 8523800679) (lf 972855590743834638) (lf 286725)) (node (lf 2080595991) (lf 12482723845) (lf 990893079265935416) (lf 2080595991)) (node (lf 105015777091735) (lf 8265060178308352278580) (lf 105015777091735) (lf 105015777091735)) (node (lf 972895731106496662) (lf 1022438072027676698) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1646761) (lf 3211535) (lf 8117459186528457113620) (lf 1646761)) (node (lf 125905692598437) (lf 1035951068523839584) (lf 125905692598437) (lf 125905692598437)) (node (lf 138551150198956) (lf 138552156323916) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510272591) (lf 1022420481854636088) (lf 6510272591) (lf 6510272591))) (node (node (lf 11879456909) (lf 3359035) (lf 6936768489915630878746) (lf 11879456909)) (node (lf 12550758563) (lf 1008923970718318620) (lf 12550758563) (lf 12550758563)) (node (lf 7896134315035445444742) (lf 9371954909019137376334) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062975421309026468) (lf 5903624713299868942348) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 12416393365) (lf 3449251) (lf 8117459193125526880288) (lf 12416393365)) (node (lf 97318524526761) (lf 8264979109117012951084) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695823) (lf 1130507969604599822) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 7969849200743446724620) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1335431) (lf 1007675) (lf 7969687075554907602964) (lf 1335431)) (node (lf 105014032031887) (lf 15033475168) (lf 972886377069412422) (lf 105014032031887)) (node (lf 101717107974313) (lf 8264979114614571089974) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564384921) (lf 124805307826208) (lf 14564384921) (lf 14564384921))) (node (node (lf 1155085) (lf 3326231) (lf 7010483406417541988374) (lf 1155085)) (node (lf 127004935774371) (lf 1134993975837704220) (lf 127004935774371) (lf 127004935774371)) (node (lf 105015911309487) (lf 139652339056726) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913288357932333449246) (lf 1130512370738184252) (lf 12913288357932333449246) (lf 12913288357932333449246))) (node (node (lf 12013756563) (lf 3375437) (lf 8117423161029972967450) (lf 12013756563)) (node (lf 103915728511141) (lf 95668115193886) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 9371954915616207143002) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 675616915288408076) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 120407194820747) (lf 139647037456389) (lf 828752496758816804) (lf 120407194820747)) (node (lf 3557187619) (lf 8043744281021662281772) (lf 3557187619) (lf 3557187619)) (node (lf 62127843434573) (lf 1022418280415428628) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 7010429358823966933006) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1351813) (lf 1040447) (lf 8117306064141126238228) (lf 1351813)) (node (lf 10625756950164884619280) (lf 17046683653) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105016045559979) (lf 9372026953419035902006) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020867820241098) (lf 1130512369127571492) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 43433863667727) (lf 3162407) (lf 7969822184643240591382) (lf 43433863667727)) (node (lf 3825541159) (lf 1135006070465789980) (lf 3825541159) (lf 3825541159)) (node (lf 4765294659) (lf 131956831289446) (lf 4765294659) (lf 4765294659)) (node (lf 53332555735073) (lf 1130512371275055172) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 84022336846697872777953286) (lf 3359067) (lf 6494001599448057430048) (lf 84022336846697872777953286)) (node (lf 26941189316623) (lf 138549069316126) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698537163) (lf 1022405085738827788) (lf 14698537163) (lf 14698537163)) (node (lf 893003) (lf 7010483400919983849484) (lf 893003) (lf 893003))) (node (node (lf 51129237069845) (lf 963857190736281630) (lf 7231979452087373643814) (lf 51129237069845)) (node (lf 33538661720085) (lf 9371783754641110941742) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 1130491477466808342) (lf 14698569923) (lf 14698569923)) (node (lf 7584210993) (lf 693632413309550606) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 598057) (lf 3293443) (lf 828743700665794580) (lf 598057)) (node (lf 11476983971) (lf 1144027564110495822) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504349) (lf 9371909862027747311674) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839366271999406604316) (lf 137999850012710) (lf 12839366271999406604316) (lf 12839366271999406604316))) (node (node (lf 7600842271574514024582) (lf 3244337) (lf 6051252716781923729434) (lf 7600842271574514024582)) (node (lf 15637815465) (lf 17046683676) (lf 15637815465) (lf 15637815465)) (node (lf 15369576645) (lf 9371954907919625748556) (lf 15369576645) (lf 15369576645)) (node (lf 1876195) (lf 124809334456400) (lf 1876195) (lf 1876195))) (node (node (lf 1253401) (lf 3359079) (lf 7305757417884556427296) (lf 1253401)) (node (lf 105015105872015) (lf 8265123216608507674654) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 1044959917515800588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 6936768482219049484300) (lf 1859787) (lf 1859787))) (node (node (lf 85837127663781805736280076) (lf 927837189810274350) (lf 8117423173124600873008) (lf 85837127663781805736280076)) (node (lf 828761849185206420) (lf 8043744282121173909550) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 120960776175764) (lf 1022405086678351898) (lf 120960776175764) (lf 120960776175764)) (node (lf 958515) (lf 8117315068041846112270) (lf 958515) (lf 958515))))) (node (node (node (node (lf 155659) (lf 7986798647) (lf 6789077440436839301140) (lf 155659)) (node (lf 34636696838159) (lf 13690830853) (lf 7969885255928744820796) (lf 34636696838159)) (node (lf 855785096552530086) (lf 8265105214304626065460) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1549291054346977352) (lf 1022408385615937568) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 1812045835) (lf 3326223) (lf 8117540251321749930004) (lf 1812045835)) (node (lf 8412490009117514285188) (lf 1144037459715145824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148527) (lf 123159127523406) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510207007) (lf 1022424879901212728) (lf 6510207007) (lf 6510207007))) (node (node (lf 1543675923) (lf 3506491) (lf 792718202181648410) (lf 1543675923)) (node (lf 26941055131685) (lf 1144034160575987740) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466157489704943750) (lf 9371927891819419615318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 6936642381429482881036) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14564139161) (lf 3391869) (lf 8117540257918819696672) (lf 14564139161)) (node (lf 132503030849681) (lf 119858310889516) (lf 132503030849681) (lf 132503030849681)) (node (lf 43435743043599) (lf 124804099866638) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484325) (lf 8117450174931155845132) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1597579) (lf 2056379) (lf 6789122476433113088020) (lf 1597579)) (node (lf 855771900802187406) (lf 15301910628) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12416639129) (lf 117659958689846) (lf 12416639129) (lf 12416639129)) (node (lf 15101272265) (lf 1022438072430329888) (lf 15101272265) (lf 15101272265))) (node (node (lf 81000833945388945089052676) (lf 3522845) (lf 8117288050842128351254) (lf 81000833945388945089052676)) (node (lf 100617059360931) (lf 918828887084204060) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866543) (lf 131956025983066) (lf 140200551866543) (lf 140200551866543)) (node (lf 794717) (lf 1130522266342981692) (lf 794717) (lf 794717))) (node (node (lf 29139004497941) (lf 3539277) (lf 8117459189826991996954) (lf 29139004497941)) (node (lf 130304007577741) (lf 9371765731446508404766) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 8855464099248444571744) (lf 15638012101) (lf 15638012101)) (node (lf 16175145191) (lf 6493947545257412608012) (lf 16175145191) (lf 16175145191))) (node (node (lf 837756402512576650) (lf 1105948) (lf 8117414159328276348964) (lf 837756402512576650)) (node (lf 12148170915) (lf 9371927868729675431980) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298487312) (lf 1022424877485293588) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7449731119) (lf 5903633721598635327502) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 188423) (lf 140204511707326) (lf 8117315071340380995604) (lf 188423)) (node (lf 88521290481808) (lf 1008918475643289676) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916399583387) (lf 123157785346106) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126020317460381850) (lf 1022438072698765348) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 81605370723245044590043142) (lf 3309863) (lf 846759198686937110) (lf 81605370723245044590043142)) (node (lf 7046766629) (lf 12482723868) (lf 7046766629) (lf 7046766629)) (node (lf 13624729795) (lf 139654083887216) (lf 13624729795) (lf 13624729795)) (node (lf 6510288929) (lf 1130522266879852612) (lf 6510288929) (lf 6510288929))) (node (node (lf 84023517546408279781031942) (lf 3490139) (lf 8117315077937450762272) (lf 84023517546408279781031942)) (node (lf 91277957943850287122169870) (lf 8265060166213724373022) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 792710506875322380) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 7969714092754625363980) (lf 811051) (lf 811051))) (node (node (lf 18143888187405) (lf 1144001175697211422) (lf 8117450189224807006246) (lf 18143888187405)) (node (lf 103916265447603) (lf 119858445107246) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564352149) (lf 1130506870629826582) (lf 14564352149) (lf 14564352149)) (node (lf 7584161841) (lf 6936696425724523053070) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1253511) (lf 3547567) (lf 846758099175309332) (lf 1253511)) (node (lf 55528894275619) (lf 1008923973335646294) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860061) (lf 9371927876426256826426) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853197) (lf 1044959919260631078) (lf 14832853197) (lf 14832853197))) (node (node (lf 3288473615) (lf 3424565) (lf 7010483408616565243930) (lf 3288473615)) (node (lf 3959791659) (lf 1026932871938015260) (lf 3959791659) (lf 3959791659)) (node (lf 56629748359235) (lf 8486466157483194499150) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 1044959922616074328) (lf 1876069) (lf 1876069))) (node (node (lf 5972893719) (lf 3539303) (lf 8560136014899087638560) (lf 5972893719)) (node (lf 8781505959783715651750) (lf 8412724190796216795166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1022401787338113038) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 8117360102938608271372) (lf 1663147) (lf 1663147))) (node (node (lf 18144022454295) (lf 12080685108) (lf 891809488611885104) (lf 18144022454295)) (node (lf 34638441930791) (lf 9372026949020989390894) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401671) (lf 1022413882771505178) (lf 5973401671) (lf 5973401671)) (node (lf 679987) (lf 792711605111881742) (lf 679987) (lf 679987))))) (node (node (node (node (lf 548883) (lf 1900728) (lf 8117243013746342936596) (lf 548883)) (node (lf 88521357615255) (lf 13825531982) (lf 1044938474622943292) (lf 88521357615255)) (node (lf 855784546461073558) (lf 8412724202890844700724) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549291054346862616) (lf 1130504672277626912) (lf 1549291054346862616) (lf 1549291054346862616))) (node (node (lf 11476770955) (lf 3277077) (lf 7010456384819777716246) (lf 11476770955)) (node (lf 1368103) (lf 1144040758250029158) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 138552290541646) (lf 69823216705583) (lf 69823216705583)) (node (lf 6107619359) (lf 138001057972280) (lf 6107619359) (lf 6107619359))) (node (node (lf 5570224147) (lf 3350935) (lf 828746999200677914) (lf 5570224147)) (node (lf 90673421238059478307651620) (lf 1144037459110920220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286983) (lf 9371954913417183887446) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 8117234002149041668108) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 50029859676187) (lf 3506557) (lf 8117315080136474017828) (lf 50029859676187)) (node (lf 1080961229026328744) (lf 138550008840236) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 130855776895174) (lf 1044959917650018318) (lf 130855776895174) (lf 130855776895174)) (node (lf 16980484269) (lf 990868890010124300) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 7158066364012550996100) (lf 8389369917) (lf 7969714097152671875092) (lf 7158066364012550996100)) (node (lf 18144022470673) (lf 15436128358) (lf 18144022470673) (lf 18144022470673)) (node (lf 1531963) (lf 138550679928886) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 1022413883442593828) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 112711552835723) (lf 3277089) (lf 6494001593950499291158) (lf 112711552835723)) (node (lf 6715398561535624495238) (lf 963865983540641820) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833759) (lf 126458870415456) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510288929) (lf 1022424880303865918) (lf 6510288929) (lf 6510288929))) (node (node (lf 10182836931263069331460) (lf 3293521) (lf 8117540254620284813338) (lf 10182836931263069331460)) (node (lf 6936768500368374268044) (lf 9297996769550045495326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 9372081019704308629600) (lf 6107537483) (lf 6107537483)) (node (lf 15638257833) (lf 693631313797922828) (lf 15638257833) (lf 15638257833))) (node (node (lf 981886983751221386) (lf 123151744991239) (lf 792724799251415078) (lf 981886983751221386)) (node (lf 12282388627) (lf 8412526041208705155118) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 137998642053140) (lf 6107619411) (lf 6107619411)) (node (lf 16175194287) (lf 7305586271203111387150) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1237127) (lf 8523751521) (lf 7231916391796985692180) (lf 1237127)) (node (lf 1008894837821472912) (lf 963883579015348302) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 102816351084699) (lf 7600977394952135344186) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555816989) (lf 1022420480646676518) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 113811198713999) (lf 3457325) (lf 855766397941694486) (lf 113811198713999)) (node (lf 11342766245) (lf 13690830876) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 8412643151291691417676) (lf 1613893) (lf 1613893)) (node (lf 123709823844512) (lf 138001997496390) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 118208171532435) (lf 3342687) (lf 792721500716531744) (lf 118208171532435)) (node (lf 105015240155307) (lf 8265069173412979130398) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132458688525) (lf 1022424876948422668) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941731) (lf 6493992581253686394892) (lf 1941731) (lf 1941731))) (node (node (lf 51129505521677) (lf 11543814188) (lf 6936804530807277813808) (lf 51129505521677)) (node (lf 103915996995733) (lf 138550143057966) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832836805) (lf 1022425977131155478) (lf 14832836805) (lf 14832836805)) (node (lf 132507124990184) (lf 8560009904213916385294) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1253509) (lf 3227913) (lf 7231979442191768993812) (lf 1253509)) (node (lf 88253503491431971867082756) (lf 1144031962022789206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570745373) (lf 9372080998813587701818) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980386013) (lf 1022424879364341808) (lf 16980386013) (lf 16980386013))) (node (node (lf 5435957261) (lf 3473719) (lf 8117288053041151606810) (lf 5435957261)) (node (lf 3959775243) (lf 963883575726948380) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821735768226848774) (lf 8265123242996786741326) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598382910851810972958756) (lf 6051171644292049518604) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3825475609) (lf 3457387) (lf 7969849211738563002400) (lf 3825475609)) (node (lf 8781505959233624260750) (lf 9372026940224896368670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 1022407284896333838) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 8117396131735627300876) (lf 7584194637) (lf 7584194637))) (node (node (lf 18144022421519) (lf 1035926879402246196) (lf 7010609525898806263864) (lf 18144022421519)) (node (lf 34638307581975) (lf 113261777895476) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1022421579353014298) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056371) (lf 846754800640425998) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 1335429) (lf 2056315) (lf 6936669407425293664276) (lf 1335429)) (node (lf 105014166282391) (lf 14630469637) (lf 8117540274411494113342) (lf 105014166282391)) (node (lf 11511025036863824265240) (lf 8486529193584326639668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509769) (lf 1130507970812559392) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13624270987) (lf 3211543) (lf 6125039690877872898070) (lf 13624270987)) (node (lf 56628540203047) (lf 10603446300) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672799) (lf 125358687682646) (lf 69823216672799) (lf 69823216672799)) (node (lf 8523538511) (lf 1022421581634715708) (lf 8523538511) (lf 8523538511))) (node (node (lf 14161191059) (lf 3162439) (lf 7969840201240773361690) (lf 14161191059)) (node (lf 103915728511147) (lf 1144052852273938460) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047028805) (lf 8412724223781565628506) (lf 7047028805) (lf 7047028805)) (node (lf 1071983720075411622) (lf 6124994649384040972300) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 85231410240267290920763402) (lf 3277185) (lf 792723699739787300) (lf 85231410240267290920763402)) (node (lf 1080961228892078224) (lf 8265060173910305767468) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 130855776862350) (lf 1022405086275698708) (lf 130855776862350) (lf 130855776862350)) (node (lf 8523751535) (lf 5682263785514463297550) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 303109) (lf 139105000063164) (lf 6936714443421567451156) (lf 303109)) (node (lf 10625473221738958618640) (lf 16107233392) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 94905178124558541550600218) (lf 8265123229802647207990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439179) (lf 1022421580024102948) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 918828891447050372) (lf 3195173) (lf 7010555464011580047382) (lf 918828891447050372)) (node (lf 8486322024707295297670) (lf 12080021532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019321196298398) (lf 126459138850916) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332555800657) (lf 1022438074443595838) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 12147957909) (lf 3227993) (lf 6789140497428692369440) (lf 12147957909)) (node (lf 8707709974640019669132) (lf 117658348077086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 124807858315334) (lf 13758980291) (lf 13758980291)) (node (lf 16175145161) (lf 6125039685380314759180) (lf 16175145161) (lf 16175145161))) (node (node (lf 33537319477275) (lf 10603446277) (lf 8117396146029278461990) (lf 33537319477275)) (node (lf 1482805) (lf 8264961095818015064110) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 1044959918052671508) (lf 1728659) (lf 1728659)) (node (lf 17114718415) (lf 5903651735997144842254) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 335889) (lf 211114689265760) (lf 8117360107336654782484) (lf 335889)) (node (lf 87650737709102135901454371) (lf 1035941173053407310) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9224218816401005428890) (lf 8265069188806141919290) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725987057741) (lf 1022424878693253158) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 6420178585566483398790) (lf 3457327) (lf 8117450180428713984022) (lf 6420178585566483398790)) (node (lf 11879653541) (lf 15033171996) (lf 11879653541) (lf 11879653541)) (node (lf 13758931139) (lf 9298140910026889052236) (lf 13758931139) (lf 13758931139)) (node (lf 123709823844512) (lf 1130524466037358662) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 7895918115861830975622) (lf 3424613) (lf 7010591498306157215776) (lf 7895918115861830975622)) (node (lf 105015240155279) (lf 8265105202209998159902) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132458639373) (lf 137998105182220) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 6936723446222775697420) (lf 1958115) (lf 1958115))) (node (node (lf 51131384569877) (lf 1008900883457245228) (lf 8117414165925346115632) (lf 51131384569877)) (node (lf 101716973625493) (lf 7896134300734210031662) (lf 101716973625493) (lf 101716973625493)) (node (lf 120960776290500) (lf 1022435872735952918) (lf 120960776290500) (lf 120960776290500)) (node (lf 132507124957360) (lf 7305649321597894688782) (lf 132507124957360) (lf 132507124957360)))) (node (node (node (lf 1384593) (lf 3178765) (lf 8560145015501272629268) (lf 1384593)) (node (lf 99517413499043) (lf 1135026961925505114) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 123158993305676) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510305367) (lf 1022435874480783408) (lf 6510305367) (lf 6510305367))) (node (node (lf 9731956877) (lf 3227961) (lf 6494001596149522546714) (lf 9731956877)) (node (lf 11611234443) (lf 1035941170838618140) (lf 11611234443) (lf 11611234443)) (node (lf 118211393151171) (lf 8412724217184495861838) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062977070778040516) (lf 7010402336126691033100) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10805780631) (lf 3359091) (lf 7969876233336327274528) (lf 10805780631)) (node (lf 91882494582086001678942224) (lf 100067101294636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1062962225558880396) (lf 1022418280012775438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693613) (lf 8117414146134136815628) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214846479) (lf 927841587856785462) (lf 7969849224932702535736) (lf 2214846479)) (node (lf 105015777091763) (lf 131953475846196) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441649815) (lf 124804905173018) (lf 119311441649815) (lf 119311441649815)) (node (lf 137454121795762) (lf 8117423154432903200782) (lf 137454121795762) (lf 137454121795762)))))) (node (node (node (node (node (lf 548869) (lf 8523800663) (lf 990869989521752078) (lf 548869)) (node (lf 34636696870927) (lf 12483338298) (lf 8117423179721670639676) (lf 34636696870927)) (node (lf 101717107859607) (lf 8265069185507607035956) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761685827734) (lf 1130524463084568602) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 7379454317793767374980) (lf 3244303) (lf 972858889278717972) (lf 7379454317793767374980)) (node (lf 125906229469349) (lf 1080987064797626464) (lf 125906229469349) (lf 125906229469349)) (node (lf 1135011022429913260) (lf 139651667968076) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523620439) (lf 1130506872911527992) (lf 8523620439) (lf 8523620439))) (node (node (lf 11879587985) (lf 3391803) (lf 7010555466210603302938) (lf 11879587985)) (node (lf 12550758539) (lf 1144031961552699420) (lf 12550758539) (lf 12550758539)) (node (lf 8486430125394151096454) (lf 8265123247394833252438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455))) (node (node (lf 14563877013) (lf 3187075) (lf 972865486348484640) (lf 14563877013)) (node (lf 97318524526737) (lf 112161729380396) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436465223) (lf 1022424877082640398) (lf 5436465223) (lf 5436465223)) (node (lf 16980517101) (lf 8117423153333391573004) (lf 16980517101) (lf 16980517101)))) (node (node (node (lf 1597575) (lf 2072827) (lf 8117261028144852451348) (lf 1597575)) (node (lf 105014031999119) (lf 15033171975) (lf 990900775847329862) (lf 105014031999119)) (node (lf 101717107974297) (lf 9371783759039157452854) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843417) (lf 137999447359520) (lf 1843417) (lf 1843417))) (node (node (lf 24740957921293) (lf 3162395) (lf 7231844335302459260950) (lf 24740957921293)) (node (lf 100617059377319) (lf 1144001175226662940) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015911309471) (lf 123159932829786) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 124807186874428) (lf 1843297) (lf 1843297))) (node (node (lf 14161240211) (lf 3440973) (lf 882790194729222170) (lf 14161240211)) (node (lf 97318390243469) (lf 98966650126366) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270279) (lf 9371981937213971415130) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960214593576) (lf 7969669056758351577100) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 120409073901723) (lf 98959536390151) (lf 8117396144929766834212) (lf 120409073901723)) (node (lf 3959873587) (lf 8265105209906579554348) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192783) (lf 1022420479438716948) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 666610815545278478) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1613957) (lf 17114808558) (lf 6936723450620822208532) (lf 1613957)) (node (lf 10625756950164750401552) (lf 17046741118) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105016045559963) (lf 113262180548666) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020867820241050) (lf 124805576261668) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 81604190059559036492267526) (lf 3211559) (lf 8117396137233185439766) (lf 81604190059559036492267526)) (node (lf 7046766631) (lf 837769590141796380) (lf 7046766631) (lf 7046766631)) (node (lf 5570617411) (lf 138553901154406) (lf 5570617411) (lf 5570617411)) (node (lf 6510321697) (lf 124807723745348) (lf 6510321697) (lf 6510321697))) (node (node (lf 84023517438318590189256710) (lf 3391835) (lf 6789149504627947126816) (lf 84023517438318590189256710)) (node (lf 34637904994319) (lf 139648580960286) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893197963) (lf 1130491476795719692) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 7231844329804901122060) (lf 892971) (lf 892971))) (node (node (lf 33537051025421) (lf 1035914784774340638) (lf 855775194034716710) (lf 33537051025421)) (node (lf 93089501971846011145191444) (lf 112161863598126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698569875) (lf 1022407285433204758) (lf 14698569875) (lf 14698569875)) (node (lf 7584194641) (lf 8117261024846317568014) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 7969822183543728963604) (lf 79791760605869320014184452)) (node (lf 12013854883) (lf 981902375437156438) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860085) (lf 8265123232001670463546) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305051) (lf 1022435873809694758) (lf 15101305051) (lf 15101305051))) (node (node (lf 1187857) (lf 3260721) (lf 6493974574551758274586) (lf 1187857)) (node (lf 15637881001) (lf 927853678659469340) (lf 15637881001) (lf 15637881001)) (node (lf 15369609413) (lf 9372081008709192351820) (lf 15369609413) (lf 15369609413)) (node (lf 1892579) (lf 127558583386192) (lf 1892579) (lf 1892579))) (node (node (lf 1677910037) (lf 3408231) (lf 846764696245076000) (lf 1677910037)) (node (lf 131404458746023) (lf 8855419026968287068190) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939107644646129676) (lf 1022398488803180558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859755) (lf 7010555458514021908492) (lf 1859755) (lf 1859755))) (node (node (lf 85837127663780156267462668) (lf 963865986829303854) (lf 882802289357127728) (lf 85837127663780156267462668)) (node (lf 846776247694688404) (lf 9371927869829187059758) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1761367) (lf 1130491477735243802) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 6936768483318561112078) (lf 974947) (lf 974947))))) (node (node (node (node (lf 286731) (lf 7986667575) (lf 6936651393026784149524) (lf 286731)) (node (lf 2080563215) (lf 13691297868) (lf 8117459208518689669180) (lf 2080563215)) (node (lf 855785096552530070) (lf 9371909858729212428340) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12691792317210438467608) (lf 1130494776672829472) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1812062219) (lf 3178773) (lf 5903651740395191353366) (lf 1812062219)) (node (lf 8412526037914533249156) (lf 1144039658738401380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576148511) (lf 125358150811726) (lf 34638576148511) (lf 34638576148511)) (node (lf 8523620383) (lf 1022425979412856888) (lf 8523620383) (lf 8523620383))) (node (node (lf 1812111379) (lf 3522875) (lf 8117360110635189665818) (lf 1812111379)) (node (lf 26941055082509) (lf 1026943867054456860) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 8486511197877514797142) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 7010429357724455305228) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 6494001601647080685604) (lf 7969822190145161576596)) (node (lf 132503030833321) (lf 123156845821996) (lf 132503030833321) (lf 132503030833321)) (node (lf 5302181903) (lf 137998239399950) (lf 5302181903) (lf 5302181903)) (node (lf 15906676941) (lf 891789697402585100) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1335443) (lf 2072701) (lf 6936696429023057936404) (lf 1335443)) (node (lf 855771900802154638) (lf 15301640199) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12416622761) (lf 119858981978166) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 1130524463487221792) (lf 15101272217) (lf 15101272217))) (node (node (lf 81000834017446539126980612) (lf 3178785) (lf 8560009908611962896406) (lf 81000834017446539126980612)) (node (lf 127005338427555) (lf 1008900880973791260) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866527) (lf 138553095848026) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321697) (lf 1022438074309378108) (lf 6510321697) (lf 6510321697))) (node (node (lf 83417800140907063963435012) (lf 3178833) (lf 972862187813601306) (lf 83417800140907063963435012)) (node (lf 103915460010125) (lf 102265185058846) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 9371972933313251541088) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 6789095450437302304780) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 981871590588432522) (lf 112159246352412) (lf 8117423166527531106340) (lf 981871590588432522)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 1022425976996937748) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 6493929531958414721038) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 319495) (lf 140204511707326) (lf 6789194534027151147028) (lf 319495)) (node (lf 1008894837821472912) (lf 1008918475777507404) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015911276715) (lf 131953878499386) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 1044959919126413348) (lf 1810525) (lf 1810525))) (node (node (lf 96216999387275) (lf 3375405) (lf 7969840199041750106134) (lf 96216999387275)) (node (lf 3825606697) (lf 1008908577555300380) (lf 3825606697) (lf 3825606697)) (node (lf 14161600707) (lf 139654889193596) (lf 14161600707) (lf 14161600707)) (node (lf 6510223393) (lf 1022438074846249028) (lf 6510223393) (lf 6510223393))) (node (node (lf 100615985504407) (lf 3539291) (lf 6789194540624220913696) (lf 100615985504407)) (node (lf 91277957943850287122137102) (lf 9298077834343338311710) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388921925) (lf 1022418279878557708) (lf 44535388921925) (lf 44535388921925)) (node (lf 614443) (lf 8117288045344570212364) (lf 614443) (lf 614443))) (node (node (lf 33537319477269) (lf 1144001175831429150) (lf 891803991053746214) (lf 33537319477269)) (node (lf 101716973740197) (lf 123156980039726) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832787653) (lf 855766399216762902) (lf 14832787653) (lf 14832787653)) (node (lf 62129454063665) (lf 7010483402019495477262) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1384583) (lf 3383707) (lf 7969840197942238478356) (lf 1384583)) (node (lf 55528357437477) (lf 1035945571099918422) (lf 55528357437477) (lf 55528357437477)) (node (lf 33538661785629) (lf 9298167921729048674362) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353243) (lf 1022420481317765168) (lf 16980353243) (lf 16980353243))) (node (node (lf 5435957263) (lf 3473717) (lf 7231844337501482516506) (lf 5435957263)) (node (lf 3154468899) (lf 1035940071326973980) (lf 3154468899) (lf 3154468899)) (node (lf 47834057990211) (lf 8855401038958056620110) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731139018789) (lf 1044959922884509788) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214797333) (lf 3309929) (lf 7231979448788838760480) (lf 2214797333)) (node (lf 8781442908838841073806) (lf 8855446048566051340318) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793849485) (lf 1130488178395004942) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023323630321834) (lf 8560081960708442816524) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 18144022454287) (lf 12080701492) (lf 990888681219424304) (lf 18144022454287)) (node (lf 34638441930775) (lf 102266661453876) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973401623) (lf 1022418280818081818) (lf 5973401623) (lf 5973401623)) (node (lf 111830139851395718072385586) (lf 8117360104038119899150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1769656) (lf 5903651739295679725588) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 14362001413) (lf 8117540273311982485564) (lf 88521357615247)) (node (lf 1515577) (lf 8855446060660679245876) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 1022420480244023328) (lf 15101272279) (lf 15101272279))) (node (node (lf 13624254603) (lf 3293461) (lf 693636811356061718) (lf 13624254603)) (node (lf 30239724216359) (lf 1135039056419192944) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705567) (lf 139651802185806) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523571279) (lf 1022438074040942648) (lf 8523571279) (lf 8523571279))) (node (node (lf 10134659219) (lf 3547567) (lf 8117396139432208695322) (lf 10134659219)) (node (lf 90673421238059478307651596) (lf 1080989262411497500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028807) (lf 9371972927815693402198) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 8559955859918876213260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 50031738724379) (lf 3539325) (lf 6936768495413189017636) (lf 50031738724379)) (node (lf 8855234388183685070992) (lf 139649520484396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 113813011087502) (lf 1022399588717477908) (lf 113813011087502) (lf 113813011087502)) (node (lf 15906480301) (lf 1044912086343876620) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1089541) (lf 114852565098911132447113276) (lf 8117288049742616723476) (lf 1089541)) (node (lf 53328528793629) (lf 15436144742) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638710399003) (lf 139650191573046) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107586635) (lf 1022418281489170468) (lf 6107586635) (lf 6107586635))) (node (node (lf 112711552868493) (lf 3326241) (lf 747680006884605974) (lf 112711552868493)) (node (lf 8486285992611741450374) (lf 981880382318559260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551768223) (lf 131956428636256) (lf 140200551768223) (lf 140200551768223)) (node (lf 794705) (lf 124807321092158) (lf 794705) (lf 794705))) (node (node (lf 99516071190675) (lf 3342673) (lf 8560280126788628873242) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 9371783745845017919518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 9372026978707803340900) (lf 6107553867) (lf 6107553867)) (node (lf 16175145189) (lf 7969687071156861091852) (lf 16175145189) (lf 16175145189))) (node (node (lf 8043618172539877081226) (lf 123154362794012) (lf 8117360117232259432486) (lf 8043618172539877081226)) (node (lf 12550824099) (lf 100067235512366) (lf 12550824099) (lf 12550824099)) (node (lf 1761491) (lf 1022435872601735188) (lf 1761491) (lf 1761491)) (node (lf 17114718439) (lf 675618014800035854) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1368199) (lf 8389533793) (lf 7305703368091958116372) (lf 1368199)) (node (lf 123156108083344) (lf 981897977524863054) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227824150620029098) (lf 8265060181606887161914) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 1130506871703568422) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 96217938911371) (lf 3522861) (lf 7969849206241004863510) (lf 96217938911371)) (node (lf 11879653543) (lf 13825064988) (lf 11879653543) (lf 11879653543)) (node (lf 11953832472922519257092) (lf 9298086866831360507980) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709823844512) (lf 1022435875957178438) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 118209782145171) (lf 3514795) (lf 7969786161343779700768) (lf 118209782145171)) (node (lf 97318524510351) (lf 8855364983772758523934) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140421) (lf 1022425976460066828) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056429) (lf 6936714439023520940044) (lf 2056429) (lf 2056429))) (node (node (lf 51131384602653) (lf 11543830572) (lf 828759093828583472) (lf 51131384602653)) (node (lf 99517816152213) (lf 139649654702126) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832836757) (lf 1130512368188047382) (lf 14832836757) (lf 14832836757)) (node (lf 1085498367919587504) (lf 6125057700878335901710) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1384581) (lf 3260681) (lf 855765298430066708) (lf 1384581)) (node (lf 88255274378863047984037892) (lf 1144031962157006934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665325) (lf 113263388508236) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103322218701) (lf 1022425978875985968) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 3288604689) (lf 3522871) (lf 8560009910810986151962) (lf 3288604689)) (node (lf 11745468587) (lf 981897974504865820) (lf 11745468587) (lf 11745468587)) (node (lf 118211393167559) (lf 8855419053356566134862) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 6124958620587021942796) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5972959257) (lf 3539307) (lf 8117423164328507850784) (lf 5972959257)) (node (lf 1450033) (lf 9372080983420424912926) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 1022408384407977998) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194605) (lf 7010609501709550452748) (lf 7584194605) (lf 7584194605))) (node (node (lf 34636831121431) (lf 1144013270325116980) (lf 846777890384609336) (lf 34636831121431)) (node (lf 93696104730989123407855654) (lf 117659824472116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839052823) (lf 1130507970409906202) (lf 5839052823) (lf 5839052823)) (node (lf 1859795) (lf 8117414147233648443406) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1597573) (lf 1024123) (lf 7010456383720266088468) (lf 1597573)) (node (lf 105014166282383) (lf 14630821978) (lf 8560280146579838173246) (lf 105014166282383)) (node (lf 11511025036863824265240) (lf 9372080995515052818484) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272279) (lf 1022424878290599968) (lf 15101272279) (lf 15101272279))) (node (node (lf 11476885643) (lf 3227927) (lf 6493974572352735019030) (lf 11476885643)) (node (lf 88858040197222780681601030) (lf 927828389891653660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216607263) (lf 126458199326806) (lf 69823216607263) (lf 69823216607263)) (node (lf 5839118367) (lf 1130507972691607612) (lf 5839118367) (lf 5839118367))) (node (node (lf 10403111059) (lf 3211591) (lf 8117414153830718210074) (lf 10403111059)) (node (lf 97318390292621) (lf 6862963501421172195358) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973352521) (lf 8486511200076538052698) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 6493929530858903093260) (lf 1908841) (lf 1908841))) (node (node (lf 102815008776339) (lf 3309953) (lf 8117360116132747804708) (lf 102815008776339)) (node (lf 1466419) (lf 8486421102795223040044) (lf 1466419) (lf 1466419)) (node (lf 1071970524325265550) (lf 1022407285298987028) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211023) (lf 5903624714399380570126) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 565253) (lf 139104999932092) (lf 7010501419716539875348) (lf 565253)) (node (lf 87046200935750735069642768) (lf 16912449541) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 94905178115550791936065562) (lf 9371927874227233570870) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 121510733439131) (lf 1130507971080994852) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 918828891648401540) (lf 3227941) (lf 792716003158392854) (lf 918828891648401540)) (node (lf 1384489) (lf 918833285130780700) (lf 1384489) (lf 1384489)) (node (lf 1144019321196232862) (lf 131956697071716) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510321753) (lf 1130524465500487742) (lf 6510321753) (lf 6510321753))) (node (node (lf 810731505810817156) (lf 3277145) (lf 6936714450018637217824) (lf 810731505810817156)) (node (lf 8707709976289488437388) (lf 119857371365406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 1022398488668962828) (lf 14698520779) (lf 14698520779)) (node (lf 16175145129) (lf 6493974566855176880140) (lf 16175145129) (lf 16175145129))) (node (node (lf 51129505521691) (lf 10604290078) (lf 7010609516003201613862) (lf 51129505521691)) (node (lf 33538930286629) (lf 102266258800686) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 1022401787874983958) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 6493947546356924235790) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 598033) (lf 211114689167456) (lf 8560081965106489327636) (lf 598033)) (node (lf 11208532131) (lf 1080977169192976462) (lf 11208532131) (lf 11208532131)) (node (lf 9224227823600260169882) (lf 9371873833230728282170) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555702301) (lf 1022425978204897318) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 7600770206283894702214) (lf 3522863) (lf 891795194960723990) (lf 7600770206283894702214)) (node (lf 12416524453) (lf 15301640220) (lf 12416524453) (lf 12416524453)) (node (lf 125907840311491) (lf 8412724216084984234060) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1044959921408114758) (lf 1859683) (lf 1859683))) (node (node (lf 7896026202252887867526) (lf 3457381) (lf 7969822190140798730272) (lf 7896026202252887867526)) (node (lf 131404458762415) (lf 8855401012569777553438) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 1022435872064864268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 747674509326467084) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 11677319173) (lf 8560136023695180660784) (lf 51131384569869)) (node (lf 103915996881045) (lf 8265069182209072152622) (lf 103915996881045) (lf 103915996881045)) (node (lf 120960776290452) (lf 1022438071759241238) (lf 120960776290452) (lf 120960776290452)) (node (lf 132506990739632) (lf 738668409583337486) (lf 132506990739632) (lf 132506990739632)))) (node (node (node (lf 1646737) (lf 3195149) (lf 882786896194338836) (lf 1646737)) (node (lf 125905692565667) (lf 1026943869269082208) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916332548268) (lf 125358016593996) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510305359) (lf 1022438073504071728) (lf 6510305359) (lf 6510305359))) (node (node (lf 10805715087) (lf 3277113) (lf 747682205907861530) (lf 10805715087)) (node (lf 11745452195) (lf 1080977167783411740) (lf 11745452195) (lf 11745452195)) (node (lf 127007486173379) (lf 8486511193479468286030) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062977070778040484) (lf 639588118269378572) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 12416393367) (lf 3391859) (lf 8117450185926272122912) (lf 12416393367)) (node (lf 11216124826914795126800) (lf 8264961094718503436332) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1062970472097464460) (lf 1130504671069667342) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389501005) (lf 8560136003903971360780) (lf 8389501005) (lf 8389501005))) (node (node (lf 4228128799) (lf 963870384875814966) (lf 8117423177522647384120) (lf 4228128799)) (node (lf 101717107957927) (lf 138550545711156) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 137999044706330) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 7305793436785970806798) (lf 8389566565) (lf 8389566565)))))) (node (node (node (node (node (lf 155655) (lf 8523800631) (lf 5903633724897170210836) (lf 155655)) (node (lf 2080595983) (lf 12483354682) (lf 8117450201319434911804) (lf 2080595983)) (node (lf 105015642841239) (lf 8486430114392524308532) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211594469526) (lf 1044959918455324698) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 1138699) (lf 3260687) (lf 990873288056635412) (lf 1138699)) (node (lf 125906229502117) (lf 1080987064931844192) (lf 125906229502117) (lf 125906229502117)) (node (lf 138551150149804) (lf 117661569302606) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510272543) (lf 1022421581366280248) (lf 6510272543) (lf 6510272543))) (node (node (lf 792721505079378060) (lf 3440955) (lf 7231916395095520575514) (lf 792721505079378060)) (node (lf 6862972516324592599178) (lf 1008926169741606940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466154191170060422) (lf 8855419057754612645974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 65427989127207) (lf 6493920523659648335884) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 12416458905) (lf 3219847) (lf 990879885126402080) (lf 12416458905)) (node (lf 132503030849709) (lf 113261241024556) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535523106831) (lf 1022425976594284558) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177933) (lf 8560145011103226118156) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 1204363) (lf 2089211) (lf 6051252713483388846100) (lf 1204363)) (node (lf 720663361889681550) (lf 15033491552) (lf 990910671452045392) (lf 720663361889681550)) (node (lf 12416639157) (lf 112162400469046) (lf 12416639157) (lf 12416639157)) (node (lf 1777865) (lf 1022435873407041568) (lf 1777865) (lf 1777865))) (node (node (lf 42334217805837) (lf 3375389) (lf 720658409120333846) (lf 42334217805837)) (node (lf 127005338443943) (lf 837764092583575580) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551866551) (lf 125358956118106) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321753) (lf 138001326407740) (lf 6510321753) (lf 6510321753))) (node (node (lf 7748434236364146507923) (lf 3457357) (lf 8117450182627737239578) (lf 7748434236364146507923)) (node (lf 103915728511117) (lf 100066161770526) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 9372026973210245202010) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 8117243009348296425484) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 120409073868947) (lf 229381) (lf 7010609514903689986084) (lf 120409073868947)) (node (lf 12282405043) (lf 9371909854331165917228) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1022421578950361108) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735119) (lf 8117234003248553295886) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1105927) (lf 140204511707326) (lf 7010510426915794632724) (lf 1105927)) (node (lf 123705863954585) (lf 17046683655) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648939) (lf 117660227125306) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020867820175514) (lf 137999715794980) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 81605370651179753903570950) (lf 3227943) (lf 7010609507207108591638) (lf 81605370651179753903570950)) (node (lf 3288670245) (lf 12214255644) (lf 3288670245) (lf 3288670245)) (node (lf 13356277955) (lf 139653412798566) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 138001863278660) (lf 6510288977) (lf 6510288977))) (node (node (lf 84023517546404981246148614) (lf 3440987) (lf 6936723457217891975200) (lf 84023517546404981246148614)) (node (lf 34637770711055) (lf 7600977379558972555294) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504387) (lf 1022407284762116108) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 7305631306099873546252) (lf 909355) (lf 909355))) (node (node (lf 51129237069837) (lf 1080950781048127518) (lf 7969849215037097885734) (lf 51129237069837)) (node (lf 93091568025198314593337380) (lf 113261375242286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836819) (lf 1022408384944848918) (lf 14832836819) (lf 14832836819)) (node (lf 7584194609) (lf 6051252710184853962766) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1106053) (lf 3482023) (lf 8117396136133673811988) (lf 1106053)) (node (lf 8338730055520019054755) (lf 981902375571374166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064438813) (lf 8855419042361449857082) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977997) (lf 1022438072832983078) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 1140973581) (lf 3309873) (lf 6789122479731647971354) (lf 1140973581)) (node (lf 1400875) (lf 981896874993221660) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 8043744299713359953998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 138004279394384) (lf 1859779) (lf 1859779))) (node (node (lf 2214797335) (lf 3424615) (lf 7969840204539308245024) (lf 2214797335)) (node (lf 131404458745999) (lf 9298140884738121613342) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114897932) (lf 1022399588314824718) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056395) (lf 7305703363693911605260) (lf 2056395) (lf 2056395))) (node (node (lf 85837127663781805736230924) (lf 1008901982968873006) (lf 8117450194722365145136) (lf 85837127663781805736230924)) (node (lf 846777897163456660) (lf 8855446057362144362542) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106587207) (lf 1022407285701640218) (lf 48934106587207) (lf 48934106587207)) (node (lf 811091) (lf 7010555459613533536270) (lf 811091) (lf 811091))))) (node (node (node (node (lf 548875) (lf 15638143161) (lf 7010438369321756573716) (lf 548875)) (node (lf 4228112407) (lf 13825064965) (lf 972880879511273532) (lf 4228112407)) (node (lf 828762948696850582) (lf 8265123228703135580212) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1549291054346977304) (lf 1022413883174158368) (lf 1549291054346977304) (lf 1549291054346977304))) (node (node (lf 9597722763) (lf 3195157) (lf 6493947550754970746902) (lf 9597722763)) (node (lf 8412526040113556504708) (lf 1080990363332509798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 126457662455886) (lf 69823216705591) (lf 69823216705591)) (node (lf 6107619407) (lf 1130512370469748792) (lf 6107619407) (lf 6107619407))) (node (node (lf 5570207763) (lf 3162431) (lf 8560081968405024210970) (lf 5570207763)) (node (lf 33538393350157) (lf 1080987063388209180) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528773) (lf 8855446079352376918102) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 666609716033650700) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1269787) (lf 3441021) (lf 6936723459416915230756) (lf 1269787)) (node (lf 132503030833297) (lf 125355869110316) (lf 132503030833297) (lf 132503030833297)) (node (lf 113813078204559) (lf 1022435872199081998) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 8117459182130410602508) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597587) (lf 8389566557) (lf 7010483405318030360596) (lf 1597587)) (node (lf 855771350710796430) (lf 15301927012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12416622745) (lf 123157516910646) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1044959918857977888) (lf 1794139) (lf 1794139))) (node (node (lf 95117487743115) (lf 3211553) (lf 6936714444521079078934) (lf 95117487743115)) (node (lf 127005875298467) (lf 11677319196) (lf 127005875298467) (lf 127005875298467)) (node (lf 105015642808479) (lf 139652607492186) (lf 105015642808479) (lf 105015642808479)) (node (lf 6510288977) (lf 1130524465366270012) (lf 6510288977) (lf 6510288977))) (node (node (lf 10182728842672787832836) (lf 3244369) (lf 990876586591518746) (lf 10182728842672787832836)) (node (lf 130303739076749) (lf 8264979101420431556638) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 8855473106447699329120) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 6936669403027247153164) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 981886983952621714) (lf 113258757996572) (lf 8117450188125295378468) (lf 981886983952621714)) (node (lf 12550856883) (lf 9371954890327439704108) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461164236816) (lf 1130512368053829652) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114734831) (lf 6936651389728249266190) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 581639) (lf 8523849841) (lf 6936768486617095995412) (lf 581639)) (node (lf 123156108132504) (lf 1144026464464650316) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911276699) (lf 138550948364346) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555817037) (lf 1022413883576811558) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 96217938927759) (lf 3391789) (lf 8117414151631694954518) (lf 96217938927759)) (node (lf 7046832169) (lf 1135009369000722460) (lf 7046832169) (lf 7046832169)) (node (lf 14161633475) (lf 8043708269816829296716) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 1044959921273897028) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 118208171548823) (lf 3342685) (lf 6936768493214165762080) (lf 118208171548823)) (node (lf 91277957943849737030778894) (lf 7896134291938117009438) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132458688581) (lf 1022420478901846028) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176133264657432618) (lf 8560009903114404757516) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 51129505521685) (lf 810742499986800684) (lf 990883183661285414) (lf 51129505521685)) (node (lf 101716973740181) (lf 125356003328046) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832787605) (lf 1130507970141470742) (lf 14832787605) (lf 14832787605)) (node (lf 7583965233) (lf 720654011073822734) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1646727) (lf 3178761) (lf 8117414150532183326740) (lf 1646727)) (node (lf 55528894308389) (lf 1080981567373705302) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810925) (lf 9371954898024021098554) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766861) (lf 1022421580829409328) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 2214731789) (lf 3408183) (lf 720660608143589402) (lf 2214731789)) (node (lf 3959808043) (lf 1135019264605519900) (lf 3959808043) (lf 3959808043)) (node (lf 56630687948871) (lf 9298122896727891165262) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 5460875833932270125068) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3825410069) (lf 3359083) (lf 7305766425083811184672) (lf 3825410069)) (node (lf 8781505959783715651726) (lf 9298167906335885885470) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 1022405085873045518) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194661) (lf 6936804511016068513804) (lf 7584194661) (lf 7584194661))) (node (node (lf 34636831121435) (lf 927840488345157684) (lf 1044931877553176624) (lf 34636831121435)) (node (lf 31339772698647) (lf 9371783757939645825076) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1022420479841370138) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 828740402130911246) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 1138821) (lf 15571026104) (lf 6493947549655459119124) (lf 1138821)) (node (lf 105014166282395) (lf 14362386518) (lf 972881979022901310) (lf 105014166282395)) (node (lf 31339772813353) (lf 9298167918430513791028) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384969) (lf 1130506871300915232) (lf 14564384969) (lf 14564384969))) (node (node (lf 10403045515) (lf 3326229) (lf 8117261029244364079126) (lf 10403045515)) (node (lf 56628540153895) (lf 1144046255204073477) (lf 56628540153895) (lf 56628540153895)) (node (lf 34638307647519) (lf 119861129461846) (lf 34638307647519) (lf 34638307647519)) (node (lf 6107553823) (lf 1130524465097834552) (lf 6107553823) (lf 6107553823))) (node (node (lf 10403094675) (lf 3195205) (lf 7010609509406131847194) (lf 10403094675)) (node (lf 90673421238057828838834188) (lf 1080990361923141660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416069) (lf 9372026971011221946454) (lf 5436416069) (lf 5436416069)) (node (lf 1071984270166999238) (lf 5682272791614206427148) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 32437673615379) (lf 3383707) (lf 7010555471708161441828) (lf 32437673615379)) (node (lf 1080961229026328720) (lf 7600977387255553949740) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1071970524325265550) (lf 1022401787740766228) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9298240007367613317292) (lf 8117540246923703418892) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 106501) (lf 139104127525053) (lf 8560009907512451268628) (lf 106501)) (node (lf 53328528777241) (lf 16107044869) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558541550665770) (lf 8043708257722201391158) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107586587) (lf 1022420480512458788) (lf 6107586587) (lf 6107586587))) (node (node (lf 774698310208405636) (lf 3522851) (lf 8117315072439892623382) (lf 774698310208405636)) (node (lf 8486322021408760414342) (lf 1008901980485435420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 860289795624386718) (lf 138553498501216) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510223393) (lf 138001460625470) (lf 6510223393) (lf 6510223393))) (node (node (lf 10268876947) (lf 3178841) (lf 6125057710773940551712) (lf 10268876947)) (node (lf 8707655931444491223180) (lf 112160789856286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 124805710831654) (lf 6107521035) (lf 6107521035)) (node (lf 15638241481) (lf 8117261023746805940236) (lf 15638241481) (lf 15638241481))) (node (node (lf 18143888236565) (lf 131950455947292) (lf 7010591501604692099110) (lf 18143888236565)) (node (lf 12550824083) (lf 7896026214343152943150) (lf 12550824083) (lf 12550824083)) (node (lf 1794259) (lf 1022438071625023508) (lf 1794259) (lf 1794259)) (node (lf 16040911055) (lf 8117243010447808053262) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1630343) (lf 1729451534465237088) (lf 792714903646765076) (lf 1630343)) (node (lf 1335331) (lf 1008919575154917454) (lf 1335331) (lf 1335331)) (node (lf 9224227824150620029082) (lf 7896134307331279798330) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398229021) (lf 1022421580158320678) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 113810124955787) (lf 3408175) (lf 8117423158830949711894) (lf 113810124955787)) (node (lf 12416524455) (lf 14362001436) (lf 12416524455) (lf 12416524455)) (node (lf 11953940559313576148996) (lf 8265105227498765598796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101296800) (lf 1130522267014070342) (lf 15101296800) (lf 15101296800))) (node (node (lf 118209782210711) (lf 3375461) (lf 8117360113933724549152) (lf 118209782210711)) (node (lf 105015240155303) (lf 9371873817837565493278) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 1130512367516958732) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 7010501415318493364236) (lf 1941707) (lf 1941707))) (node (node (lf 33537050976269) (lf 927836090298646572) (lf 7010609521500759752752) (lf 33537050976269)) (node (lf 103916265447589) (lf 7600977388355065577518) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564237461) (lf 124804636737558) (lf 14564237461) (lf 14564237461)) (node (lf 1085498367919587504) (lf 6936714440123032567822) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1646725) (lf 3293449) (lf 7969849205141493235732) (lf 1646725)) (node (lf 88255274414891845003001860) (lf 1008926172224684122) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100906021045) (lf 117661435084876) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353229) (lf 124806381568048) (lf 16980353229) (lf 16980353229))) (node (node (lf 5436088337) (lf 3178809) (lf 6125057707475405668378) (lf 5436088337)) (node (lf 11611234467) (lf 1008919572671741980) (lf 11611234467) (lf 11611234467)) (node (lf 127007486189767) (lf 9298140911126400680014) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132901) (lf 6493893502061884063756) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5973155865) (lf 3285391) (lf 8560145022098342395936) (lf 5973155865)) (node (lf 62125695688749) (lf 95669054717996) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464516) (lf 1130494775464869902) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389501029) (lf 846753701128798220) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214846487) (lf 12214902838) (lf 8117414170323392626744) (lf 2214846487)) (node (lf 93696104730989123407855638) (lf 119858847760436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1022424877887946778) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 855761999895183374) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1138823) (lf 1040507) (lf 7305604288900155785236) (lf 1138823)) (node (lf 87421577519247) (lf 14630838362) (lf 891820483728162884) (lf 87421577519247)) (node (lf 1405154423445192728) (lf 102266795671606) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123709622509721) (lf 1022425977802244128) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13624369291) (lf 3277079) (lf 6789122477532624715798) (lf 13624369291)) (node (lf 88859811084653856798556166) (lf 981871586225405980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11732696719070832541726) (lf 131955757547606) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 8523538463) (lf 1022424880169648188) (lf 8523538463) (lf 8523538463))) (node (node (lf 12013723795) (lf 3260743) (lf 855768596964950042) (lf 12013723795)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047094345) (lf 8855446081551400173658) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 6936651388628737638412) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 120407194820755) (lf 3342721) (lf 6936804524210208047140) (lf 120407194820755)) (node (lf 3691421747) (lf 9298077842039919706156) (lf 3691421747) (lf 3691421747)) (node (lf 44535523156041) (lf 1022408384810631188) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 6493920524759159963662) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 1155205) (lf 1139548160517701820) (lf 7231862348601457147924) (lf 1155205)) (node (lf 10625756950164884652056) (lf 16912523388) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 94905178124557991190806554) (lf 9298167919530025418806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733373595) (lf 1022424878559035428) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1171471) (lf 3260709) (lf 8117360108436166410262) (lf 1171471)) (node (lf 2751782949) (lf 1008905279020367900) (lf 2751782949) (lf 2751782949)) (node (lf 1144019320927797406) (lf 138553766936676) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332555800609) (lf 1044959920871243838) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1237015) (lf 3293529) (lf 7010501426313609642016) (lf 1237015)) (node (lf 1433647) (lf 123155906297886) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1022399588180606988) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 6789122472035066576908) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 15944730714125) (lf 10604306462) (lf 846767994779959334) (lf 15944730714125)) (node (lf 33538930286613) (lf 8043618181331607306286) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 1130488178931875862) (lf 14430134467) (lf 14430134467)) (node (lf 16040714415) (lf 6936669404126758780942) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 335897) (lf 3162371) (lf 6936804515414115024916) (lf 335897)) (node (lf 11476967587) (lf 1080977169327194190) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 8043744288718243676218) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 1130512369261789222) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 7600842263877932630150) (lf 3178801) (lf 972859988790345750) (lf 7600842263877932630150)) (node (lf 15637749925) (lf 16107044892) (lf 15637749925) (lf 15637749925)) (node (lf 15369543875) (lf 8855446073854818779212) (lf 15369543875) (lf 15369543875)) (node (lf 827491) (lf 124809065988176) (lf 827491) (lf 827491))) (node (node (lf 7896026205551489900678) (lf 3506533) (lf 8117396142730743578656) (lf 7896026205551489900678)) (node (lf 131403519221903) (lf 9298122870339612098590) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 1022438071088152588) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958091) (lf 8117315066942334484492) (lf 1958091) (lf 1958091))) (node (node (lf 85837127537679366701088780) (lf 11678031918) (lf 855780691592855600) (lf 85837127537679366701088780)) (node (lf 846777897163571364) (lf 8486430111093989425198) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118761350267028) (lf 1130524462816133142) (lf 118761350267028) (lf 118761350267028)) (node (lf 958563) (lf 8560027918612425900046) (lf 958563) (lf 958563)))) (node (node (node (lf 1384601) (lf 3244301) (lf 8117450179329202356244) (lf 1384601)) (node (lf 125906229436579) (lf 1026943867054456839) (lf 125906229436579) (lf 125906229436579)) (node (lf 1135011022429913260) (lf 126457528238156) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523620443) (lf 1130524464560963632) (lf 8523620443) (lf 8523620443))) (node (node (lf 11879456911) (lf 3309881) (lf 8117315074638915878938) (lf 11879456911)) (node (lf 12550791339) (lf 1144027563506122780) (lf 12550791339) (lf 12550791339)) (node (lf 127008023044291) (lf 8855446074954330406990) (lf 127008023044291) (lf 127008023044291)) (node (lf 8707908163813707907236) (lf 8117206980551277395980) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14563877015) (lf 3424627) (lf 891800692518862880) (lf 14563877015)) (node (lf 11216124826914795094032) (lf 102266124582956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8707854107422429315212) (lf 1022420479036063758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 7231979437793722482700) (lf 8389500973) (lf 8389500973))) (node (node (lf 17044242358287) (lf 981884783385329718) (lf 882806687403638840) (lf 17044242358287)) (node (lf 101717107957911) (lf 139650057355316) (lf 101717107957911) (lf 101717107957911)) (node (lf 118761685926086) (lf 1022435873004388378) (lf 118761685926086) (lf 118761685926086)) (node (lf 8389566517) (lf 882783597659455502) (lf 8389566517) (lf 8389566517)))))))
set_option maxRecDepth 524288 in
private def p39573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33bc9cec085273703fc2cc4a7b94f63424042869b01fe166467b5397a6ce1cf49c188290ece1d749cb8d2114f61a243428cf71a121664311939981fe02129cbc67f196d4e56042838b17a54e4e042838b09714e460ab840ea71f06249c6c10501094e265208084943f21443128a228c6b209c52488030f4220a450f882b140e206c4f0849305de27e421389ed08ca0e8421b8909120e25e44c1897312fe1d3c31a87ec93f3209c524882b140e278424984b913f20a6c72c4cbf8eba32fc9c3c7350fa532fe9c1875d271232fc170873d0fa94e0e3ae93798e761f4a65fd383271a32fc9c3882714564de49c581050db14e269c48814a71b1d743ec5383a71a1cd49c1538d9022062c4095383904e32fc9c6818703164e0a9c6c8150c5a209c9c5ccc110a232c2540ca7d150202129c4ccbf270f4e1c428862519614e1e4138cc0a7074e0c660538585364df29c1c8510db232c29bec827105612e49be538180ca09d49bfc8bb10e14df615c8e58a6f748f44775379945e02129bbc05524ce0ad4215801b25314dd6309887580ca21d449e537387b212029b5d36b10e54dc628e81750d92184c9b7c5af26db24ec9b5c981125d4da61c78084a6cf1d743e9536580a20dca45ec981117906c60c58084835f06c401381aea6c71874300536190863af29afc3870f660dba9aec5bd099a140a9adc413081604740be815aa6b30b1c1395357876e0ed4979490d921a24544a64847904e1ed44235345901a4d1296dc82925b54b6641292d8a45b16dc91652659046065432b9264a6ab2454486535391e64d464bc8968a5bf208c24792dea69f208c1d2848d086d4d3692c8988a6974bbc3b652e58dc24b929a4c0ff01b94d1e3b187f50c914d160a083f8a68713bc38553418f0a20ea99fc1bd039e407299ec5390aed4cee2958084a67314f42db866b0c9122964c288a4a66f21d4032533591624cce4c088fa927f24fc47fc95111fd4cc630a931890db21b4466532f8f0e1f4a996c7b30fb14cae4b9874ea653129412553278f5e2112992c7890a864c0a991c7b306d54bd6334883c931720ac3fc83b5076e4bd4325486590ca262a990c2ff0ed94c7e41584ab0f7a213298ec0d90b314c6e2728576a63316d430053178ff2177298ac99712854c4e41583050352116a988c07d01020932987c7b10fa5212e3d7884aa61b04740b0530b90560ebc2528456a61316e42dd8032872f20ac9844393872e01ec1c95309895a212a983c82b095a2122982c15708254b060db92c0a6071ec43b653018a8a150401952ff8dc21c3a97ec6e50f6e140438d52fb8a724bb2258c4b1108d4be637286e9056925be436896f0e9d252e3a78989132e25ba434c869129525164c68944a5ef152497ac54700654bce29f853b00654bc601781ac899f027c267812500654bbe37386e90065249e4bc8926a5db1e5494e52eb8dc61e2c37e52e981b20bfc254836e91bb055c20648678dc22414484886510ce235c4b28973069e1c3c2c5874e90d721ac46e48d991b2259e4c18966a5cf0ba41bb8348a5cb13bc38752e382060e62970c74f129225e44b952df874a10da96ec2ef074a10fa96dc66d10714b663398838a5af25e446d52d581c60384013807902b54b4e15987b9056d4b4602a82b30f7249b2967c41f00ca23f443ac97710e94b361d987fb02421032965c4c70a094b2602182d304ba0a32963c40308614b160828254a587015416a8357056502de01f8327016d4b060b6810d025a08fc95fc88f257b261c45752bb8b7a191295cc0ef0475046e08d81190ff54ade1d48454a56b0e9c20652b380820e9c1d9813ca563010c17a825f07361cd414552af8ff217fa8c0d2af230214448c252af8a2614748bf52ad8082060c04252ab8e26149c94647158dca1c543b652a984ba0a2a953c057099614e428152a58dc61b9c27352a385aa0b4c19a52a19c3e1444711529f8a4615da94ec82b05f21db294dc2c1058e44da946c05525194a6602a82d701094a5e08b813ca52b12dc3de84baa5270b3420d5291822e060c09e528f8a7a1db2938d27106f14a3615b80310a0d4a2e0c3824aa513015c2938084a3131f2c3e79188a50f0c9c1cd5285824a16dc0d65283904e1fea940c32d24e549fe1f28430a4fb0f5c218527b822e0f6c09e5279a4e602e43ca8334a4ef11140d552758202092a939c03f016d49c647088bb930e22ea934c05524d149b6169926ca4df061c1294f5d82023d72936c05504ba0ada935c35724cd49a615b801b0109499e02a82d50571246e4c2891a9247208c2998195124621b4481894324cb10f492ac7eb0c71248e453892324aa078a3a2c8250f1620ea3a0c741106a2624436890312f610dc3a587ec8e831d043a287ed086e25fc4c18906a4c71994930c6250da9497e2db8665248b20a4922525d8f7e167292dc19f034600ca92cc997120548be917864aa4af13ec019523b8f0248ea92ac6cd0ac5494e0ab8600a4a30ea41f2524f84520d6c113524d8dc61bea925c89d13022212924c5291021491e41485bd248b150c3215243905248d2920c287247f1b8c2728702a47b2634482523b814e0c5a91cc3a1086d48de4408985125948d62a192338b7a192a918c3a5087948be2e185c50065094637287b905621c6a127c24f00f20942916c66d0c8548ae03c807f0735) (q (ReplayFast.packedGroup 6 0x4d9c538875d0fb218d444c873d0d9a36046c4c0ff1b120212385c7a10e1536063668d809b331d9c3ae862d1c4136063ae81b511321d9c3128e20913306d49c193670e7a1d743ec8cbf14e218d449d872b0dd61d9c40a8d81113203fc36c8e209b031b343658ee091330214215842f02fa058c9568d991dc236cc6ec810b1b0203a46c68dcb1d0a3adc0fa8899047d3a16413882b06b612e26e5c82b039a12047534899809622b44c288990bda05126c0c17d1bb2012c21581631b023adc0fa8243115a261444c8145028617942f783f31da64a347314d99810a10bc0be8163255a20a441587c101ee36042d5893112ee22cc122824303d212040d78dcb039a06ec6cc45ab8b5a16ac28e85110a2e152c76b8ecb098e139a6e5c0f71d56372c74e851d03ea16b4121893112ee22ca6c0c42b085e05f40b18827105635a425c835b03d20cfc1c3824308fe4f144568dcb1b0226140258881019521ce4c0887300c9397e49a823d122622d2721c5ad26d601926eac73d101e3a4c3668dd5010a03fc41387670eba388430e8e430b323252721c7670eba16647214e559646124c5964e43905232243488c869c4316646454dd59d261b346c4c6230c5a4eaa447c06526fe09ca40dc17d010906d62c1938326ce1cf43ae87d9197e29c431a893b0e5620a4415881b0a0a1424015802f111e389450c81b5269237f46c681ed0d72362250cc72b25963b1c39e893b1c4a14242f285050062209c41581e9143236bc731804d0c32205477081750d9614643088937130a22646ea9393029e060c6ec93b71b6537561f48403029237626d7c357056928660f48e250bca36bc6c680e914323b842fd822c943305d43658519143136be3f880ff1b5d223e9c1858326ce1cac65f8a710c6a206c282802b0a121d743ec873d0fe2223c07f93491b5f0214311814f0c0135a625e84bb071610ac042488fa70632fc9b38a710eba1f6431a881b0e7a160c3958509111e160c39585090a0a00ac0178d690d9a1cf449d88270fe220ac2c48d891b5e35dc41385fb04421b646c18843197136be113822b029e055c9c94d899afa17ec36c8b3e9afb1fc46bbc6190c0135a6414882b03d206d42c481f11ad924ee9c789f91029223e3f885891276205430089f902fa223a49dd38f0c46223e9cc8d70903732fc9b38a710c6a1d743ec873d2706206c49d88150b0a223a6abc937146b261444c488f93f2013c7708e250a2605d4365888f010a4ab40be8db31bb217bc3088937130a22640fb93b692771cf430c85830b0a4ec43168085111f03fc2c68d8c9037160c65f936714e218d43ae87d90e7a4e0c769881b0c324ec4316808501fe16246c4481b9da632fc9b38a710c6a1d743ec87fd0eee1cf438e86eb0dbe4e0c40d87f10f82205476b86c70a3a27e471080f702ea28d42f286030c2205f449d8939010a26044c3838f020624bc4478d570b5e00dc2ab854b0ab21bbc7618edb12b6139c4c185d90062263c6d7828b106a072c09983c31c8528d69c193670e7a1d743ec8cbf14e218d440a89f90b061b649d84a198c2224ec4c08a139162090a4fcc187271918d63ae87d90ffa1ddc395871d0dbe206c3f8876700a6014402b85970c6a117c4fc880f0c06284c51a87a3143220249a18963132e255c4c486ef106a27fe269864d0bb50fc63d1880b268625941f8897d931a25f43f649f98ece01443ae80570b2e01540298829104e1fcc20789f913fe37646b48dd50b0e284a4ffc76700a21d7402b8597142627fc02a80511afa0fbc73185871aed35f674985871af927fe02b80551d1e0fbc72f49f9940227fc34a89fa8c6b1d9c028875d00ae165c02a80530e561fcc31a840f13f23a9c7428d811caa3a8c6e583ef140f161c4fd49f980a61fcc02a840f140e11a451a89d5070e27e2503c82b140d18d63fe87770e561b7c415880f278e281c02a8469146a18d41c389d4a78f1fc402980570c061d9c028875d0b2e3a9c7558d811d46372c2c385ef14a54f169e28b7f08ca2de29e2c46908de2fb29e1c23d1b5336a444e53c186822ed29dfc987111d38e671c8244a77b146430953bb94f621c29dcc8b104894ede0858144a763209c9d893b5a76a19ec33e867f19e14ed69da8d030d1e344a9dac6910d2a33a29d8c829104e4ec469193b399e61a6c68253b19052209c9d693af9a161a0c67c53ad8d0a1a2467353ab9052209c9d4ccb9274f32943488c9894e31d7453887d8a74b18a404253a382fe05629cfc37f083e4af699988e290fb4af443e5397930623c29cac8012713260c4bf87eca70b260449d537d915a38f64c288809c7324ec6d4c981116129c69b3872b0e7a32fc9c1882b272e20549cf8a7100d601e42178187030605f42158e391b520e1c9be8cc517a60a6c6194da9905638e43758391052236a271ccc4f091e30ca6d4c82b08fe36a41ad87f10ece1d7430085991c7232826d4ce3d1b523a741e18bfc9c731a1434d86d91a0129c639e939f10521fc43b3875d1c720e2c042928900a6180c5384e398e7a1cac40a939f105638e42138c4f14824e546628c3309264e1271cce3927114e869a889089c731bac415838f0522313c415847f17262ff423082711c714e7e4138ccca72f209c66693670e7a4e0c41487670eba4e5c316861d14e129ee4c3887c94e329ec348869514e2) (ReplayFast.packedGroup 6 0x29126b8c31b0ed928660388067003601d47558ec3056a268639589738f5a1f4a01ac0450df628ac51f83bb00e201d40da8035072223ec4b1847f008200fc02189d308de09c489e8f552076072c4d4496380e201d41c887770dbe1ffc1dd83af0a9e29144e9846f04e2277c51987a905d2200c2a984891d1e1d843ea871d0de2255c4ad89971306258c468870d06820c4a2a9c9df00ea019c00d82b50eee01c400b80430aa6465c8c883431fb2037c4aec7b10fb1154e519880313be0ba43d4807500ce006c15a86df00e2005c02184a501b626f44ae871d0de2255c4ad89971306258c468870d0626154c1a184451fad25765198067003a010c03b87d50f62284428280c31ae123ee39587158f5a1f522a7c4a7109500d651f81b50a9e1c5401a88fb13be124c50248fb8eee1b7c3ff881d007e01144ef8a050f52119417783a1086e240c484899712f2255c4c4897314321bd201ac1b51efe06d451f854f0e2a1ddc36f83e90ffe20740388035002e019c24489a113be291450284b308ca0bbc1d080db086e23ec481899712ae23a437a86f1078e0f2428d816f05a24b3a38ac7770dbe1ffc40e803f00ce006c0218075075e0be419d845f1de611740c78f7f13be26a4753849d137a069450e8659106a26444c7898912f2260c4cb895d11d6250c37886910e3a285c98288dd056a10543d687170e2a0f1c29792549eff212c5224ea7808200fc0218ea69de7129c2528445148a18ce4de85538d321a8434f8a1d142248d450b454f947e1ddc36f87ff103a00fc02281b50c66212c52289df0f523bcc502846505de0e842498437120624244cb8979131225cc41a874f0c9a14bc2bf8a0d0aa6153c7bf4ef38eee207401f8043075e0be422e8455066e063c22f89a91de61f4494e8f570a5e20d44c487fb132e16c432089430c722872779c3af08ba277c033801b00ea3bcc24e89bd034a28743488a17260a0ad43d687170a021a545084ef3808200fc77986ed20f63e1c0e591769de7010401f804520e645b40e58f7e8c6718cc3958a330c661c742448a3f0eee1b7c3ff881d007e01144ef87a51f8e281423282ef07423bcc21b4fc78e3a1ddc36f881d00e200fc00b806700860be425384a5066e0cec52280db137a1f4422f880313523d5c41a899112f225a438584e90d42166c5084f57807e011432686610b02283279cc7071e8206fc8744707836e072c79746338c6628cc44c8401102518ce2448a3f0eee1b7c3ff881d007e01143198707140a277c23282ef074210dc3d28ef3920624244cb897912ae26244b986ef143320d43a7864d0a9e14bc2bf8a0c8e0f129c2528a45137a2044312868d144518ce50c8375091228fc3bb86df0ffe20740da8a1f140a277c23282ef074210dc3d289031212241c4cb89791306262446d897312fe20d41a4874f0c9a1c1c29787ed0b6218cc3218a1c9aa317dc3fd4a1f894e291450f88108aa3010401f8da71aa2072c70c454d8ef2200436f882305de0e8421b89031212265c4bc895712e61bbc3a785510a9a356276dc0710082010c17f83a906e60f8c22e821525153b5e1dc87fa9da7208c177848b086d3b2e36792c49d870ebc17c841308ba102c109928a9d5701cc03893289d4f40f489f81cb1ead3a8e1e3895d12f223b274ec3af09463a3e24384549d0b00fc021838705ea0cda714c3131c43256c4c188d09c271d843ec4e0da5ae24226eac0410086372e1d3842707c5370e1388e369b330afc7354d89a77601926c0c35506b611726b8cfd51fbe1c247ed4d45870e121a65fc7b305fe128c1b94a7180e201d41c848fb91f600fc0218ef301de3f1a47dc03f008623ea50cc03f00861f543b0833691f703a40738f3891331eb438c46fb8dc61cd437d488190a2288a42ec6190bfd18d64bc895c836b06d451f8041008a209c3f88a4510a2288c2d5c6250bbd06d69c193670e7a1d743ec8cbf14e218d449d88991c4a06d437587c110ba07a42d588151c2618a404280e5071e040c07f8d811a8a35c41dd80490112031c44288811302261447d892d143216b40318061084128661c78827105621446288b9508d2120c70b45ab8e561cf4413882b0f82203c71486c70b5602140be842f0856370c6c083870972286470d4d8190564f1423f8e169433209c41593771c1a0fcc61a8bb50926307a2d5c0e5020603fc2d58d451ae224b40448049130a2204063485d913206d49b3873d197e29c431a86eb10b9266e0bf840e90bb4e0c3ae87d91276209c4158a1910ba03fc0428d5b1c36266c6288cb9168a12343168c35085620526adc82710560d6c25e499b9056266c31688150856356c5968d698936307a6adc495091e2c9a4cdcc4b092a2cfa42ed3830eba1f6449d8a191c4a20a4413882b0f8235c40768d5b102a16ac6b4892d1262386c4c289771102266c42e8d81011a06bc6f24d818092031c24e80c89ab7286441387670eba20ac6cc8085071612f470d85991086325250cc6b51c4922660da8cbf26ce29c431a875d0fb21cf49c188991baa360450c86b91b1207ec6c64a198e7a209c3b3875d14322ce45a28851167e18b49ce4a1982e61ae439e8d890e7a1d9c3ae8d8d01d2090c45689851102356c76985991431356e6c687670eba013c2748597191618b404281031ab602240634db389263ada6c0d383197e))) (q (ReplayFast.packedGroup 6 0x1b34365920ea3231d943b180a125dd463e04d80dca31b014402a836ca26f1b8c37e881305ba3bca87bc735102142be3bd8271062541ee83d868d0cfe2d9a83dcd210d322dba7edcfdb20e7015c30250478dd21d941468336a07718a440a5039871e257250fc42b143d3f5e7eb86890d0a33ba7ebcd010d3634424cdc42b133620627eacfd71fa93f7e30c88149fb7181430084cd0a093f662da85de9faf1a2433f8cf69fab340434a8d209f8f3e1483c81cb22e93e1e2a280d701413dfe0c482549eaf06dc0e58f369ea305fc0be88149de72044409818b08613b6e31686d89d8717343fd4ea78f623a7629c85989d1f188c3024e858b6e1fea50fc4290109286639e8429102525fe7a1902f03b245d24b4c62b0db1258e02980550825250e87990ab03fe3f42481c01f004206b2474cb43196e08d457048db8c4e20420a6c42b029a103244cc7b126f121b637087a510160a6c3864641808201142a9463390da240a2a8c5f9102914be36f895711d21bc41e3834d8e3a105440940678dca226201aca3f103a011437d8041036a00d474288db145627ac4e986df0eee1ff46ea89f700ce28141758469074a0d344258a45100e4b7c4818907132e260c4c4897f106a1fb432685b10bc10d361d28e8513a611a417580450df628ac3fe86df103a01042448437120e260c4bf9327148a201c42887ed144616c42d540679baa27dc02286fb14561ff43bb87b3103a01cc0388067003a01d403b82ff263e0ea41a68a4508be26a47ab88351312265c4a1863308ba154424d89bd034a28743488a170a5e1b943fa926906e6087c06c85050c0d154617f83a908ba26a46ea85510a5f1db40c787fb0a5e190450e455180e601c403a80770dca15449348eda8c674c7c52284a9088a18ca297c76d0ff614bc2d8863891b700d474287b3147e207402286fb008200fc02183bb0ffe28ac4e9877708de09c446d847f140a40ec7aa83a105d6258c4cb8903087a06fc4d449638dbe255c46686f106261c741ba87d491b700d446d931f1489236e1dd80351d0a28fc4e9846f008a1bec515827111b6121c0218843234d236e03983bb00ea06d401a80450df628ac74289d304e2258c21889f700e20064033804300ee12a40ac88db0dca38d46e2926907de38c246dc035095206d451f83bb008a1bec5158e8513a609c44b1801900e6019c0ac8075086227dc2378071008601dc46d9269090e467c85783ef231d258e17f8e851d39241647688d392f2234a46dc7b30e561c641ab88fa8aa718942f14035947e207402286fb0082010c01a86e50fee154c4828a2b13be281451988db13d61ddc3fe8dd507ca0f8c4fb845f082a122c1d2829b101620d41fa9397131d24162a98035147e011437d81b50ffe207451589df140a1ddc23288db106a26244cb89031d5612242498f7e91b71fd402080450c9a17822a6c54d1495154e0338075006a4be43728071007e010c4ef8a330aa627ac6ea834d08ea27dc1c889d30536393c6a4830d1c61154e01a86e51466277c033807525f201cc02080430776154c4fb8431053639446cf83c11c61154e02286fb1456019c03a803525f21b9451f8071036a153c52288db120a3b0c2a949058eca1fdc22e854f148a277c033807525f226a42a8849d137a4c140d288f1942e1a4450e48db947e011437d8a2b0ffa00d43728a33036a258c7e38a1e914b06fc6f1470f8082010c6d28e3707823a0a01aca3f008a1bec02080670036010c03a81b5006a3a3c420870f1456277c50289eb0dbe1ea417784931baa0acc4fb84b91132201c1d28a330536470c8c886ed0e1a25944b4898d12f2241447992df07ea117c20a83e68e1f3a3c40e80450df601c4033801b00ea28ac4ef89eb0dbe1ddc3fe87a91baa0d3415989f708be11d444c880709320e444e989a914660ba47ab829b106a26444bc88db12d20d3c387870d0b1a1c7450887b10fa90d36020804324a1066e8729029037e3cf201aca3f008a1bec039804100ce006c0218075077600d4159843111323a9c478819b1456277c4fb8a3309320a6c4528a1913ee277c519829b0932201c420806700ea006c15984bf043a0d3250cc03f0086117c23789d305f20cea1a6c7770dbe28cc4ef87ff0776010c1a68a1913a50d363d4881d007e010c17c833706ea26a47ab8835132225e446d8969069a1c3c274858d14221ec42cd48f1908201cc1dd80750862019c00d82b30082010c25c89df140a27dc5198493053622920cdc073077601d4218806700360acc02080431456277c4fb8a3309320a6c0cd88a5a36e411c1e09190833727dc4ef8a3305360e7c3bb84331082019c03a801b05661ffc0388041007e010c25f81e911e20e444e9846f04e2463481c91371ea2463c42880f502da072c222824521ee22b4045810d114a066a478c499100e1ea440e803f00860be419b833b06ea117c22289a91eae20d44c8898f12f2260c46d88f1069a0fe405f813f044d3aae1779238943309c4243918e91331cac44c4035808a1bec7538035145628fc3bb87ff103a277c502849308ca0bbc1d084371206265c4c488351eae26a201acea7006a28fc02286fb00e201d40da8a19072223ec515855380ea019c00d82b500e20e441d787ff0776274c237827113be154c244849d082626f4109848726153a9e0da8e8fa64e) (q (ReplayFast.packedGroup 6 0x1fb44c4544586320f9aa21c87311094d161d29344a8831dac19c543f874a10e2a1ec1010af550ee16b82b8a87301ec03f824ca69706a40d38451269550de03e84e6a86b16d42ee543389b6176aa18c191087150be1d483e0a85b11140d7542b82f60562a14c2870f1e1c0a21dc2eb0875509e3df876ca84b0be422a542387521feaa10c45b05fe12faa0fc09901c5507617c92b6a8370c0ca0cc3052611505e0499272a82b09ec19a5413830e021297ac53d25e950464c988a903c5503e2808592a81b48b43ab92daa8171ed4422540980520ee2a03c5b70bb550163dc8716a80709841445401898e140a9ffc6752731033618080cd06dd4ff627385daa7f70b6415953f9830610c29fbc26505654fd608d83cf02794fce12586d8a7e311c441a491989aa246403253ef8f1620e29f6c5250a4e20429f5c2ff06e54fa604b80daa7cf204c9f2c52d10294f8e9ed8810a7c319c436853df823a4f760be8158a58f4b1c0178504a7b70b9439f53d985c210c29ebc87111960a729eac6730bb94f4e1b7837105fa0ada9e8c8e710e14f3e0c1813ca79b0bfc22a53cb874210e2297c2710a5d4f2604b80e2a78f046c09e53bb90e2239c1bf53b7828e4eae51a8860a747188c40a531b8a721e34338931aa73b1e3498d53998f2220e29c9c09701b94e363ab8838a70704740d5537f8a72164a9bbc62510314dc6335936b8b6e190a9b3c7bd10894d7e3de884c8cdf1e443378838a6b30bbc9ac535b8f164b629acc46b106a4d3421d53438f2220ea995c7910cee20e297ac6670c854b9e171873ea5bb04740ac52d590e2239c1c052c78c0a17fc2e08158a56316f432152878eee20d293ec7bb108949ee07f80e08b2b1d7c2ca5279898e141a297c8010a5d0fc637083f090cf1eac43349238cae248a92ac04f24a91d0640e8740a46b014491a50478dc6411a932c53324c949de4b1935aa45f20a4917523185b64ac27abc03f24f13aae07b93709d0b20249a14daf90524bd26c0c8291d09153e413854e8963209c25849f9839e3d5a4cfc82b1b011c1e0e68706933b208c755499780964eda385c6e10e15263602a8dae930f0b844fc498580764d624c1c17d258d26063cf92e692f7014c96a497989164b724bbc18324f525d616e927c92e3024493b496d81224a124acc103250d10ee411843a8ddf1b7c377412d807204b213ac03b04e909de01d827684e700ec13944d5807a135226bc03d09ad02b601b80ac815300dc05440ab806e02aa0a3c04b028d051602581448297012c0a54149809605220a1c04b028504c601c8130818b012406240c980920322063c049018d032e02480ca853f013414f429d809a0a72099c039026504be01c812e92ab208c91844f1809e13c2279c04f09e51c36370870c919f26344674931931a25623f6c9970fd900564bb8014919325dc46448bf92ee22fa472c97711c9221e4bb8886923f25dc498491592ee247a463c981118d22764c0889c91232604448425b922a096a47ac91511e9235648a88d491572454455492992aa24a2454c9551151256e4bc932a91d7260c47549539306256a489c91312a5253e489894e9233244c48c49419226250249ac91312692546489899e9243244c490491792a225b2488c9511221239e4a888e69197254446548c192a22302487c9511339230e4c3891690bf261442f48b7930a243a43cc98511851fb64bd87ec8e9f25d43a7487792e21d3a12dc8b704b5019643c806490e321dc032486f90e20192430c86f00c90056430801490c7218c00a4437904610da21fc823087d10e64118438887b208c21e4835903a20d231cc8210c711bc636f86f08de71b7c37946f58dbe1bd28c7c051231d40e63c49038a6bb014c9d1534980a24d229a3c78712b906d641281b4a683015c9ae533985ea4d7a425c82710954ca64129340a64f209c99352d185a64b42969c05525a502de08180b6a597015c96552e98f7e4ba2986c053261948ce4149232a57720a495d52b790564ada954c2d325514a460209290a5570b64955529780824a5a985c09125010ace02a82b2856b015415a42b780aa0ada15dc0550575141e02b85068a17015c285450580ae1412281c0570a05142602b85089093209c4244845904e2112426c82710990ae602a82b88517010c14546479052191a322c8290c891176415845c8c9720a432546439052190a324c8290c9148b6414922c907b209441e40bb807e02ea05cc03f0171099e374826689a31b9c268413d808204f206fc05101bd038e02880e28e371b9438d415b80a6056a0aec05302b90586029816082bf014c0af40e180a2038206dc05101b5037602880dc817b00fc05e415980a6056237ec6e30df91c0637187008e331b9438c47178dca1c5a144c04305110a460218290851b010c146428f80860a3a273c04509cd1156415845488af20ac22b44599056116222dc82b08b51bfe37186fe8e071b8c381483f904a20fa41dc825107520e64128838a5f320a499c46fb8f061bea96fc829268d4a9602a92f8a51b0114952485f90be005292ac0f924a949a649785aea4ab1444721523997a20a6c661523581b6026404d876ca3a31f2c3e791d0a41f33245e983771725470e28386e7099a1fea8dbc7fb024e46428cfc765060a0c0c3fd85bf8b7e17040195197a32e45943639166a32f) (ReplayFast.packedGroup 6 0x56060819272aaff0ebc206557d876a0c0c22a557b8e364fec38b55798e060b7c9264bd78b4e16945eb5577830a4a5aabac1030af555ce3c39571820215f2ab7c0fd27d155b60298051045d559e0d2898b2acd55aeab2845aaad314f43338646aacf0694ab2845c93171fe44c555658ed60c0c182922eaac704147bf55618dca1f72aafc5df0ae21772aaec7852ab711dc41d47dd8b6a1fea3edc7dd0ea21f6a742c6e11d0955660bd815aaaaf1eec1cb555582fa057a4c5c64b0a92262aaa9c5bd0bfd4ee643993b8aaa31e3c19c554f85b60e42aa6c3af08a925ce39389728c3f091c30f86d8aa9725bc466554984921b62aa3c92912bd551616f8290aa87176c2f185bb2a834f3c40a553f8b722044a9ec52b09cd54ee2f1953987b22052a9bc729102d54d63c187350dfa0f6c40c5533904e54c61d387faaa5f139437d552d84ba0acaa0cc7f92a22506422d52418f2a4902a95c33d067209ec17d8032aa53109c95a55278a864daaa29c78f28a523d6436829b12d623d41fc5525aa3e05fc0ad935d0bf2101e20387faaa47056c259815ca9331cf401a8084a54f141c28192a7293154860ae951f8242047c3fd551d811e03ec93980b929b6036c29c87bf2701546e0bc815925661feaa8cc0fd042a092aa8bd50910c154560858130aa271d443af857a8b031c6c39f45798b021d5c2bc456d8aea15b43b64e5f81ee397c2d45511876a0c0c22d550f825a106c47f8894aa1b1e3c37e550b81ee22c4497823d0b5207a42c194daaa1328d443c8143053a07a419f80daaa0f03bc01b804b021621bc9df8e38aa0b1d643b5857caa07061c07e89209c73072c097459b821a06dc097406380c6017c02d8e390c1916562ca859a90e321c4473837aaa03171c3fd548f80fe523aa7fc14300220a72a7ec18704a953ee1cc82e105c62062a79c5270a1153c610b8848a6e314f49b84e9d8f763a72a73c7bd096a2132a72c7510ebe15f29c0c79528d125d60c389748e4700ec391871f2701537e082839900fe0952a6ec1011efd45de28a8872a2df020c1cc516d874e102a43fc793107d0a9602a8179022a0214152815890f717243fd40ad80ba0184a6f94dd22e6539c8a8917701fe040c8b88fcd1e86144428b808922de45b405685d70ba640bc4bf917529e61564055887f10f6224471e812f018e042408581e902b6428a8bbd4e529ce4544a6f804522e2144428f916f22ee0b8c94454e7a9ce53c2a7cc123012211240d954e7a9ba45cc31294dd22e645c428b916d0ba645d435491710a2e45b4a7394dd22e6186493c872b0f9e32d2a7bc1230ff553d6085812ea9e753748b980610bca17ec851810b041a04bca4d8996a9e345bc2889170a9df098414654ed87aa04f2a75c12d29d3002c05454e7a2ee147c8b854e5a2da145c8b854e38c321422a70c3ff0ff5537e314917329bb14748b84e19812202e2388c09d035917de65c8c850cb633322cfc12d2936051212bc089019102b6030805d0a1a160c70c8e1b0a22167c28e916f22e6015c26385030bca17dc2fd90a30b123f343fd8257015a537c87540ad808a018402e93c9012e048c0f480df006603fc07d826122a23d0c89f830d015a21fc44e89970bae40ba12bce1b1c3214448b7851d22e6143426385030bee147c8bb92cb0ff617ec85185e50e221c4c02b804500c2018c19f94e121d6025c091803304ae0bf4a6e836b119603fc9a482e3114207a40428997030a40baa70c51122de14748b9850d098e140c2fd90a30bca018402e818f29bf04441018229028a536c44d8f4314f602ac0e385d322e9537628685110a3e45bc8bb92cb0e0a1c4c14f9148a9b7023c07d80dca9b31fdc20754d78a86192a92bc5bf297e17fc0a99256a9ab0b6c14654d3a6025262a68c2dd05154cee32a865915d12486022933a80274cdc032889f1242051c00984f0a99f147436480f71c85533625c80d90975532e2de8600a9934c242ef54c78222050aa62c08d018d530e28e8ee49ab703fc1ad8d5b2469245e201815e8e4b21c448b8724a98317b46ec54bf8b7e1802a5ec7f90c0152ee093803286970bbc1a552798a4649e2a5cc25904e552de192828aa96b119c55d54b3a96611842318aa8a9672dfc2368acaa9630d6c07f8390a95f11c455454ad808a00fc2bd54ab88020d5ca1d54a990a23322a3cc82b28f1529e17c8458a91b0ebca464b1990a22c62a52c1010179528e0bd815ea94303f4070549f8f6e0abc38d549d825a526e9df889aa9331edc3b65497812206b2a4ac0970359524e0ff8fcca92311dc1d4883b0eb2116aa3ec3af094e51f4a3f548f80f20e62a46c4a305fe1172a45c5330ac952263c984791075521e1588412a90b04740ad5483835e43aaa40c42728e551fe253884ca8fb1d8422e547b8f2620eaa3cc3af0ff551de13888010de151d6232899ca8e70e9c1f044b18f7a12c2a38c427102951be1d3842707bd51b617a8338a8d70bd41b7546985ea1db2a33c271078d51963128810a8c70b6c1cc546188921feaa2fd3010ed95176471945ba6661082a2cd19f08b5503e3db940ea89f1ffc3bf944ea7e31ffc9f84b6d96e621445b6545782f20562a2ac3a908b5514e14386fca8a3202c14d886d26a74d4c1fa544f88de20d2a26c6e110164e22a25c3a908ad31c62468c70a8930bac234934ea88f)))) (q (q (ReplayFast.packedGroup 6 0x21f411e55b1822a04f2087c10f2b5f1e4c96c55ad8f9e38caad4c51110dd09ae37186e904d5569e6f68de70782365a9d2c6ed1c39295e0b38144945f03d496a49ed809e012c6e9472381a2166211bc2370d921b0c77442379dc61afc76f410f88f61e4c08795a914ae08dc391852d04711c8e23d87931cf656a452b84790e4600fc02095af13511c8e73d928d08f608dc8e887932b52295c0878723102a17544f68abb09d628bc39e8adf145a56649958ad30b4e569c6d84cbb887a1d3431c4a2f93564e924f6ce7b08f61e4c08795a914ae08dc39188150baa474451795ad13da32ec27549ed93da40ec04255ad8f26043c73d95a908f6295c11b8723102a175451791d10eca1cf417183372b5a06dc65d8bfb26562fc405c85a7012237eaad6c4eb1c1e388c3e78bfaa3a31b8c374918985be0a3265dc6e30dca072c65d873f05be56641e086cd1d2132ee3ad86e30dd21cf43ec828d064e56641e08d4c95070b7c19b4a2f8d72366a516d5a31c391c8e4078239a7662a0a11bc79308f656a452b810f0eb61b8c3728309102628bc04182bd05ae0b8416e9189251a56b4acc95a32b421bb45168cbd19762b7411b82390e4609648e88e4e945f11ec3c995a914ae28bc08755af8cda281400c8017036628740ca8de31b2e072c6a04a2f9de61b8c374828d10221d6c3e9862710261b8c94695ad2b32568cad086ed145e28ac50f55ad8dc6382471195ad1c3956a623d875b0dc61b94374879300fa01ec038959b051a4a34ad48e091c463874ad5873f2b5b38bc37687c9197956ae1c787d8a51b4cac94655a98d72043aad3c6e315762b741e086ed1d22203c77255a38d9a3b12ad0c6cd1dc956663668e449507388c3638e2690e30d0c4384a5794ae2a0a9d9c6cb0d9a3b7a8c4c38d05ca1f5273dc793107139be02095a09a3b1fdc37286e9081a103c25782b494af01c40398254944b1b8c372806f00da1cfa087c10f2b3118de1d18d5f039636da1d1c1cf03a634f2176ceed037a568a087c637064e043c1d1879308f61d6c3b286e30dca0bb440993e7144a1cfc16c836b276528963ad87d885db2fe4193832d14461d6c18482ed0fb21b9465986e3196228945108cb50e3e1b8c37288e5101e4f6c2868a571cde383c7198e771cf6125407b826f02ea284e4398a1294af1f3c7118e451d6a3b7c07a849304de05d49e8837891cb3b943e78e808c6f288c3c9883908f61d6c37186e511ca01f49f393ed15064de456d8cb1196632d438f8637102238bc6b185d5039636ea31bca23101e1d6c3b187f50bfe18da472c10f074611ec3c98a571a3a289c4724d1d94461b8c372807b208e0e3c9738cb1196632d45e6871f09263afa472ca570746043c51187650fee1b943748793231223949d982b51a394ece409810f07461fdc16c8d1d88163472472c18b010a0b84472518994461b943748811102a0b9450f82b51a3b1b946598bcd185e124c14d8e5695070bb4540cf7f1029295e087847b0fee1b8c372879315020e0c1c392e71de6258c5118a5695031d6c3b286e3066e4b241b54a578dc61b941c28387143e266e973881291cb0b7419b410f88f61d6c3b18299021e01dc04193e7130623949f686378b2618da472c7f50c42180231bc2990ec61fd44ce864b0c6e1e845ad885f8d362d4a3d0c1a3033e4bba31bc69f0ac71a8467442998eb61d8c3fa805300a2015c303859d14d61a6c52c410f8f26210423c847b021e12f425d82992b4d15361c387d885331b8c374840108520a3414c83851446287a14cc75b0eca0cdc1b6803f01f6287a087c47b0dc61ba4ad3810f04d70b74146410f8a9a569c244879310721d6c37186e50fb24f6c408810f0baa36ec6d087cb1969043e37286e30f261d6c3ec93db102220e40878e771d0238cc3e48d2b0dda174c739410f8dca1b8c3c9875b0fb24f6c408847b082a1d9419b803f05da20e40878e091c5e46243718d2b0dda174c70e410f814607a423d8bf907461b8c3c9826b1962117c1d0829911d6200408783c68533241c21c81b715b509ae09487f50dc61b9437392db2656347427386910bbe1864686410f92ce09ac1638801074203d40b680390f2620e4326881f08be1b7418488032712043c31b84391212249c5128243115a22c4459887311ca4b6c99582990702329463d885f0ede1f3c29b85628c6f1d8c3fa818f036e18dc3258b068a9b569c24483a30f2611e423d845f0eb61d8c3fa87f70dca1ba4373882506ea0c9c170898d13061534779899b095e4b143d080ff0b32141430392db133b21049da93b28f431b9450f801700322a0c4f889e70f42267448492d7069602fc11392db036515361708983091221043ad87630fea1fdc37186e50e3a203c9ed8601070e0e3c8e184b90b2610ac50f8a57150227c4a5689e70f4e1532ad3c79325b63f7c9d344eb9c2238241e08d9a874711e462542edab3653f214cc8030e4213ac385425b85da0a6413583a304b556961728430ab47381c77681cf03a636ec6b195a1822e567e04892eeab3b1b8c372808100fe1cfaacdc07b020a040482355999972565e3ad8844ab2b1eec42655938d2219fc6304c5f98be1a14632487590ea1832ac8c7510eb20dbaac7c78f249956360bf85fb02b9562e2fe87faab1322bc9df812cab0f0b5c15b55858e262042ac1c25d0511) (q (ReplayFast.packedGroup 6 0x546a47ac80b11e90a9602082a4a08f1d4c82352c180724b02b6bc16b2dad5ae60b796b8ac3f05bcb0f567d81da59f2b19c0ed2c6558d60769634ac4705acb1155f7857e57daad9c1672b65582601f960884b71b7c12d4e3982da38e2a81c2e52a0552a642994a8a96b1184a5a533b8ca24ceaa57c46f295d5b6608196d8ad4311dcb5056938a7e5a4aa64c1392991590e16e9642acb305e4b2c54b9857e52e2acdc7532b3557f63a995fcabd706e4af5516d884e45b2742c7a31d0925ce3c1897284af039c12b54b785b652da48bc17d122d265e0b289968e17200c385498d85aa26324bcc82312f125de020897692b30b844ac55b581d60dfcada88deadab03ecb6a5625811e5892a96c2d32a59573607d95ccadc712ccaca54018a4650020dac75503694b4612e92d0a597148c96552a980864aa2b70c7bf01b20dcab6fc4a72a995abe1d696aea0bf072c82f56dd870e51b2b6dc90d087906c617081b0adb30b6c192839a8c1f0b6c144460b8c16018430748618a3a03e443045d18ba21feab6bc5ef0222051ab6ac08f29b61efc06d401380260014000889f028d5b4e025816b10e55b46926828aad9f020c03e83910f660e6ab66c589041a032ab65c7b10fae5b263ab8598ad8f187430256c58d5e16242d456c385a205dc43956c18f121f5ab3dc5eb2cf55afe0819696ad7b03fc9f456bba46e16a2a74c12f061253a2b5cc3c102655ade1b0876cad6b1d443b08334ad67027c04e876c816302c401956b18f9e3052b57c3ab00655ab63d885390f0e1db2b55d22f034e00ca2aec77d0a6619542ae56a9874a0fe49bd8436a84720aca1156a787560eb498056a58f0e14e4753835501fe48d2a23d3f1073e511a678ccf116c22d5c3478b6899e35a9467886971a155a9634e869319f15a8e0c0824aacef1e1496c4371ac5e0444b3b436986e21d841b456a1a56e20fe3ac883ead235a442bb569f84fa099ab4ec46915995a6e1d793ccad330404b4bc09124e55a563c382e3124215dab49c0b31faf0bec0504d339fae34cab48c79524e615e2a7ac16529e95a3e0be840302b15a3620e9667028502ae04480aaa47f1e3491f568b80fe01ec12a40ab81ce02aab44c31f0ed95a1e0f4824aad0b01fc03d824aad07096414e5681807a145c99b487d90fa02aab3fc525010959f60469632acf71abc3085679836e07ac11e56758b12031aa7bc3c10841295e2969674867b179452b4125824a53da199c3330eb20cf2a64c0270042006401694c8acef492c0a1567583122472ac4d589047936a652b8da9048559ce2938506ace30a24ac7828cacdf15c405c566d820202e2b35c10124e559a6079855701554f0e0b381eb27860512b33c8ff114152161099484accb022407380c6acc71cd43c187d4acc3547c0ad565fa77e59764578244ac2b042cb0a565b811e03ec05c5659822a08940ad565787f61feab2ac2df2511594e925962e939b16dc32249cb939a272c042565181223d5a8bbc04f22ed593e00c80210109593613083b8ac97005c00f8084ac930f343fd56478a2216142d454eb94f653aab22c07900f60fec1e58430899313242734919809e130c48c5643879a0a32b20c1f714ad58fe3db87188b3705b42cd563d824a16dc0d9563b87b24a42b1cc093012a1db2b1bc039048a22bc45893bf10e6001c097493f8c2624fc21056358b1207ec063558385a6560ab19c587018d4b0e20492c2ac6307fc1a180c4ac5f07fca6255f3807257cab16c2192a3958ae11193e8ab571e24ad556298ce620f2b13c17f29092a7e54e8a9f0d2a2a92b12c0fb24e5247601f81010109135628784c309e21354461891c8b1f11ec43f435f8b1e16443b6435586aa0d7c3b656238bde0512b10c05900b6107c49f93bcac3f04341e0812cabc70b0caf1561d823a4d72b0dc2b52c3300a406d4277857e096413b56178b6a18642ef4005922a4cdc00284f0942703d45095615839e4afe11e92bf025d584e01e8519266d584604680c48e0f1c1c78081bb1e15043e3c9810f107557b6af681d103763502b07c3350676040c05c560d8bde3782b05c09725dd5826aea959eabfb1d94afe5607884e09aab02c05300aa5362b01cc4b091e30bab00d5e51c6a3a0c1e18da2abff03a46c555fd8676535419c52a3a5460ada603c709180d57ee0b2810b028557e63fb821d0432104aaf1c3eb0835577eaef8ecf0a2e3b926ccd5e31b323932afbc3c3297157d60ba816d1b6957ce99b8893025d57c607d95ef811e036aaf6cdef0372353aaf5c0ef2bd3022c05454d58dc61ba4a6a55e78cee139aaf2d5e51b4a0ef46ce55e5877e0f0471b55e385960b1471855e1807a00ec71f55df8a3e146c762488f84b2223aaeed5dd039a06ec6cb55dd9b4a06dc6f755db81de03dc6ac54eba77e53aaaecc039007a36aaaebc40128d5575600f80690171574e1ed826aaba33b943648eeaab9f01340248d74ab9b023c06f48718f9a21c2ae5d5cb1d020b0473555cb859e0b1472755c9913e0512ae3ce1d036e37daae2c7c127b5570e4ad89090879570677187cd1cf956fe0bd95bd8436092aacdc0712b3556ee3ad87630b261fd43218dd30b0a17ac6738dbd0c6237720f0c43903c222a448555b9828a355c30655b781ce4cdaad9c1b92b6556c60bc95b0ab6b38f406255b381de022c0f580a910fb) (ReplayFast.packedGroup 6 0x609e9938cb4ae370bbc23380a706ee10dc319971ab04b0bbc9a654698f7e51a2c11c19516c560863d896a4a69b4d3421b544988d251249a6d34d10695f4e3d697d2b03f23ac1e3581d8536241c9cb83f4b03700b40d5581980f6090606793d2847f08fc02c8240b02f547c0b053a192f24e8443657d38f065f4ac02c2ef30095d8e41182eb0a625d8ac0ac477256e1d64aad5813ad6606cac08d2a9081d38863b7837728ee3884857566d812259b2c07d6b3035560361758b8cb0174c743b5836eb0130c041b9580783f63fc2c02c7ab0a6225bac01c761067160063c1924cafff1e2419b57fd8ff25e242a3864a89bb137426857fb8f120ce25adc69116b55fe6177843cafef14f495856f58ede256a602c6e12de9300e6028c02afeb16f4929578987625e22bf9c79308f620ea4a5c5310f56252a60ac75f2465301660a85a318095fc6424929510895fbe3c28838afdb1b843d1894aafd70f443fd57e9808601041f2570582f25c12abdc5010f6e55eabf3c69f1a095bc625796f090bf0a6c97f45638ac61a7c42f45638ac62d6abf0d7e12fcb5f94350869919e55f9669186971a055f8e1168229012e037abf0cb7116c61a545a953218f664c82b76c7b32dd95f7e2938604afbb0b541c856a5ad4a4d1abedc1a9034e4bba8b7c07d22dd5f662598848afaf0b8c3e957d58966212abd6d7ad08b9416e25681a520b55f4e39387d6afa31e1cbb557cf9ff6435c0f99174af9b14e42bd57cb8efa3372be4c4b310995276085816529395f1e9d58144af8b5accbbf57c383ae3ca2be0c18904a55efe17c96dea8d31e4c0879468802b00540a257bd808a010c38157bb80d200caac4c1b72b115ee63d984beaf6f0ebc25297170342258c0ce92eeaf6b1d8c3fd57b3894a559abd8c52110e95ebe0d29568af5b0be424352f787564bda692cbe505623492bd5c7b70e2d5ea6b5787faae0706640c88b0aa9971874a65534980520ec4b8182ab04be1d7c2a19348af4f109c40b57a588ba11641d4848690fb07ac43e57a38a3e21cabcfd79f22e95e860df8f4caf3f11148b4579d87525c52bcdc05500ae1c6abccc76b066d5e5e14e88c99192227abcac29b13015de612e82b490fb022c07781b910f95276a4e8142ab1304340b695888dff1e3437f48cb8dc25de2431c8cb10c55e4e2a186469daf00bc0188ed6af23150c98e4015802a227abc7c7ad2d815e3637087a312b55e2e2de87faaf130ecc01957878f7e150c3b65785812206cabc1c2b1081d32ee98a925919755e0610b824aaeff04940d9577da62a18e2bbdc19516d15de6404938891b30d2446c870cadf70eacb7d57778f6a1c6221fc823128e25349c493550e9610fabbac8732a155dce7e9820d21595bee17b96faaee3010c01f8332aedf06440cc8b08aedb00ac01781aaaed714e42be528f8f0e4a3a18ac0a70f020c52bb4c07f00f20e42882c5310ac941468289105037e3d92bb3d06f1ef6072c8b45765a1ca080c84e57638f02256abb0c2e107215d7e7e5820d21415d7608e968eaeb7075c0ec9168aeb33f4410690aaaeaf07dc0fd8faeaeab401c1068f9caea73bc41068f18aea30be41d4847508b5507623a941cae9f55944c5845aa0b711743b0884c8ae7416c88681bf1ed515ae2b585730ed93dce88a915f03723dcaba6d48f2e513c560e681d11e295d2e2998638ae9358e405c5747839a07447845745ac1e024419d57438a724c72ba0c10301795cce3a8875f0aed5cc63c8933c907f20fc22d4fc7ae625ccc0e78fc6ae7f1ca438c573d84fe099ab4dc4a32d355cdeb9b914ea5e300ac9785421a842115ab9dc4a92e115ce687281c51e795cde7b181b922055cd603e808104953f1eb9981c321c925fe7e3897f039e074c7865733a02e06f48145731a2ae416c0db910ca0cf419c88a81bf1ee55cbe16b82b4ae5b1d7c32552e1a5c218e2b95d22b2e530414125572785c60e6ab92c09f012215f2b91c12503595c8619c965b28d55c7e029805104594d261b5934906e55c761558368ae371dd418a571981fe0e6aabcc7032af20a22b8bc3af094a117298ec7bf26395c5617f84a908b91d3e299874f12b64d544a49264ae27024405d57118f121f62b87c2ef074a5c3614d83f506924b5c479541585ee5052b85c17d02b55c2617f92b6ae0f03442ca556b834a55aab82c11502b55c0e17e82ab04cd1bc63bb87fd0de15c0629e8646a5ef1fe41d692f70c955bfe32286470b8a152401956fd8b86151c32156fb84f6099ab7cc7b10b315bde3c482f906695446b749510adeb0bbc3d295c39046570a91dc7790dbe09c4174846d12de233491d56f3a8fe1d84b6f56f18f660bd41c3878906d64b2419a56ef85f25532b76c2f50f121db2b75c5bd25e95ba6014802d03591fae40f87a905de124c4ad8909129210fc3f58638aa970ddc174954b06295b9e01482f72c1d4d4e405829b26a65b9638f886cad8b0e842319430ac6f05b4b1b493f82ee24faa4cc73b2931534e37294d28027012c0095459905651629a5c82b26954afe0b692beac2b059cb0a49198a1e2462002c04f000954fe2e4953eaa1f05bca8754cf82ea533a8cfc82b233d470e02b91c2ad871474b62567b8a425b0ab3cc5132cf50dc60ff8370a78704449e15631811a58c2ac9c1672cf1317eac98c5eaa0f059ca83551b822a))) (q (ReplayFast.packedGroup 6 0x12f2c9ac7f706b60d642055933822a4642c98c6e30dd20c8cc97c2db051564b63ad8765095e347410c836eb2571d6c3b284bd06da03f412555c1ab823bb2acdd59b25152416367824e878f0e8440082eb04e242bc48283c6b253392c3768eccb24f1fd4c92c5290bb9362670e8d531bee03bc0b68d88b247205429692e6b24307e40f78d931c0e582e08e960ab23f17ec2c9591b8dc61b9416c991ab23b14b439f591ba7ca1cfac8ccd931d7e0d1474059178eb61d8c040815b09ea165a710c2e91c416456c8a86cd0d96489ac8ad18b0d8e461ac30c38b30c1644e299923aae2f0c140d0971698eb14cc29a8c74b2230414bb05907b20e5edcc8548d790a232b2467c8cf11ad643e5e5837717155eb665a884f196d115ebd68456b21b00c41578504ad931d44b64590b8b6a51e2c84c78f0e521bf2c83c041008a585ac82c6191021579e30c85b5030605f4b0b86032bce13ec96558ff87b210c2c7ec73b0e7a0212b7fc7b100ae014429c8596adcf1ed4bcd5655adfa496cb7f53a38e561c5a9b1c0432ca92db65b686850d22347a5b6cd0f0cfe341a0d3c1a7281a332252ec78f04fa5b9a0d3c1a72746332cc7e8b6d31fe1a842de99030cca497cc5596fd14ba5ea49b1590380a6015c303590194be297401958ffa7462d025b6cb6d19961a3465a58fda746069c6658c9f0d3e2d029b1c5b70cca18549b185dca747069c66593a31899625e3728d80a747214451d93a31472559a9d1ccb53156150c648869b193e532c30e821b0db14d8e30a9896834f21240d384ad1899069e626927d1682212464884a70d161a7464f8cb5182a069c2de93632d1e4e8c0ac572d8ebe62aa82dc1a520b61fe4b965457822a515ab3fc0572cfd63ee3639218a73f0b349cf443b88ce10ea1a4c7a5069163e63bf8473106963de2058221081d4d162469344b1eb072c7ba58f38f0a4b6ac78c3a10ffe4d32c0ec1412d511e8e40487a2af5320a43b185492f515ed641497b50c955bd6405981c8e87151406b859c8e831b7cb7a45678fce1f7c3f287e90e81157e2b387430abd63be4c8863528ed3836234877f05d6242c4c98659032a20d43f1843c8693122c769829b1c1a0d22c0fc3a128ea11943ff981eb1db0b7c1454303876a0c0c22e58ebac7202daa08d411289d42c618690b0b1d33fc48b081f3218d639e26f85e0a5cb5ba414747a38f464b92c72c54709a1638e330877d27e163860488032af1720a4bc558df808601041f153afa76a4ebabe4d7c90eb654cac6ec04d111d5cb6b96884cb1b71144ab258d98a4e1412b6ec7892db960164119804b1af064421e58d5863a5602c69cc5131a311ac57158cf86222e52c66c0ff06b25f72c65c68b19f1307e2498499183d63263d8859286270c5c0788312b18f13ec2c9533582e6091499a841ab18b150cb7c549fb0661404a07949f02aa4c02c61d2f51c32192ac60c7892d6a1f62c5fc7b3251d62f63c39320b177189440a58b98e6a1f6ac5bc7af270d62d604b9382b167164cc58c5250a0d62be04b81aaa70f1e0c9c358ad820a0e6a916c543245962ae2db86650c8562a60c480850a4a1652c05c0d90f7e0414c0558a78c2a16d492958a58ba6544a6bbc5b51aed628e014802d03650d4616a826306a20aca447c2bf111d53fe44e88c729fd628604480c4b13f1fec092863d0365560e1919582b13b547c0ac589b8a52011402880ff0361564e19396bea6fb07cc074959326fa584243fc47910fd62660d289ccb12f19944e686d3312b060494b5893817602f4b899741294a009c03c813d1f8d6246081839ab11f009cc46c0790279622e14d8cc69d4711b47515889814e2e52c43c7872e2a1fdc9ab9320a84f0bfca1358858ce21b5ac41c08104a9157628c851d0ab957ae33289cca917195ca454d899b1257aac40c7870fb161fe2f185b909cd61f608595f292b714cc4ad52eba5d6560c38c587b88ca2ffa990c82b26415d6e0e5975aaf0f20a4bc3528f90524a3ab61c0ed2d855b3607696ccac6303acb1857cd8f0e5f32bdbc7652f6d51de3bd9476aa070144a81564384c2590ac3cd289010a61de0288594aa2f0134a8b54478ffe511a751c77b28ee09c47515875afc603fc116581d874a607476958738cd261c641c89478ea221123a5c947129a4e249aa874b087951263bf9448b0df1e2cbde586d81b24972c35c86b069d61a65d8837716f13b4e1d28ed28b3f042c2cf443785de10dac33c38709716196644867f191560e63b59838b0c7131c27358618f661f52c2fc0d1020d61762db94d6973f1dcc5cf545f8f62517aadcc16b2b71616e026804b07f161262ed85dd09c26122c2cc4e70bc1615e3af857eb03f607c483585584f65b9ac29c82305d61dd44ad585183222d92c27d84f03ba07547a1584fa2ea07447c24cd38b4a169c6694c018b4e3002a34c82528d115363c487b30a99613625c822ab09714a42f0584982760212c23c6150da160e63df9838b08b1efca3558438d3e3422c20c2f50f660e1c1b5583f995a0654570583d8f660db2c1dd2cb0bbd60e606c836cb06f19b44e6443f887e18e2c1ac1952e97195cba558338a02181a997c7b1265d4e369c686468e5b0bd41b644f98e5a1eb427c8716b06309fc381555185f25542c17c17902b960b6236982b85d20ddc18a4c15982a2112c14c2f90721) (q (ReplayFast.packedGroup 6 0x40cb259272914b22940e581b91b2d51de37186e9325d4f16a7e825502f6093c03f8d1ca62739146a385571c7d370e6a985591d8905466e1845f199a1b8c6608777148a29249898151327609bc3ad8753084e10acc7e8bff0fb238a61ba838f07162e545ea827128ee0ba47144dc3948a333452486e319824c4c0a8826f2c0e109c21598fd17fe65841c78dc2a627630c13752c3999a61ec6284e9994921d943fb8e6f08b6634a65fd55f09cd264e6a78e9f0aae3a924a5c1cb1c5d0e8e6a18e0f061a3822185c6e90dce01c4bdd42a585160f5c19c4151a626291415283a304de1d6c18594d902a22d14bdb8d1d09060b64b604151861653643fb840d15c64c4c96183e3148a3a6415283a32c0a64ec13781e9197e120c62884bd02a206441b18e6f094336f46b581f31bc50c2e57193130fee4b0c1f18ccd1d320a941d196050eca1d4c4c98b452e0a12847048e0f0616378c73783371a860c345ca430b903a1b8c66087fd0eee117c36e818f0322064c6288caf08ea523496f866b24862e545ea864d190a3254185894b1069264e522960526261fdc96183e3022a4bbc5718129199a1b8c66087fd0eee1b9466382a50746117cc9d87f50eca1d4cb8b81570906314465183370166028c7378c850cc220d44c8899326a222a474281e5192a0654a6b8cae89432b8c11a8cb90942063c0c98caf0cca4b7a250d3130fee4b0c1f18a452c0a045497783bb1d320a941d1993b07d21d6c3b287530dca1ba49e28337172a120ca2c8445012e102c250836f299f0b6415a54599bce37ac1868d40a78b39bc04781fb1ad54b0e52293131d320a941d1960532761d943a98bff0902121cbdb8337168a32fcad884eb2586569c08e959ea5872b8c11a8cb9036e06f40c981ed1b6e32bc6b286672cb532fe3fb86e50dd21034a6c844509460ad416c8e2f1bc207ac70343a38fee1b8c1ef8cc132b23332152d3132c420a943fb83df2b6258045ff42a5ac423a64989993b04de1fdc15283272b36102c65f8475094a56c41d18bfe914b22946cd43a389d62b8c5a283a30fea1b8c11a8cc1199a32e43bb87fd27e2264431a86ef09a616aa65fc7f704de0a94989995131be1202152c4832c423a649899605327609bc3fb82a514e25edc24383e3197e111420582d5254932fe08a8a712ed21d943fb86e30dce117465f92c3232252c493d808305c65f447178d631dda139c1768ecf0ab62bc2961c76302065d04b1296951c5e381c6c982ed03da2a9265fc1150eb61d4c2ea85d92bc232fc0819293afae0e4265fc6e50dd2263453887c1232252c493d82bd05c6160c7178e6b1dd60134a678ee4854b5234b10811d04de64d465f838b262658143fb848731be0f8cbdb92ef054a06a4c8b97b732c53a6613786e50dd26584b10810502f63a6416a82b5070e4a4c241948d0426092a949c26f32c23a6437286e905aa0ad41c39621258605ec08293132c0a64ec3b287f707be55345228ccd278a63f47584e99b2c258840bd87f70816086cb944e8786da12f245bc7fd26b112861848e991d0239347178ebf02e64a4c186992111ee358c45b9625323212826d3ce3b1d0e0f046d3531384de1d6c3a9931329aa47443ea53138086581413787f70dc61ba4caf83e132c2588416d8179022a0a2c9b492ef070e4a94205965902ae12f4a2c9313012e645ccb1cb45195e1a5c64a5961b2ba09bacafc26f326265763ad87530fb1656e7a89620b2b31d943a9833517fe370e6e18b94b2af3b643618ed0a6d31b8c374804305b64da414558f78dca1b9c2fd8506acb31b94374898d2c4258143fb86e329aa64c4a5b83e1022a5c14b2c98f72321655671886ed1cb5654e0bd824ab2a358143fb8387071a0c9c95281510815370e2378dc2b29719c4273593b84de1c74c615937846a2b8ac61c75b0ea61f4ab10c7f70dca1ba4206898d29b14e969d28e0882a31d943fb8753066e566c1c3838d081e12f4c9b8151044a4642acdc7650ea60cdc1c3838d25491c36404870ca59f00ec16493b8a4a7035c2cc496982ee1464b1092ce8de33b4476085571aa909bec9d842732965194665993b2b5a1b8c6608bff0ede652c37293db101e651428685270de209bc4b4810f199a2ffc6288465074220743718cc1100209ac5218a470dca331c3b187f50eca1d4c571848106763aa475099512b36494cc618989195e19649f859519d4a3aa440e86a50db6385432680f702ea20d443a898f0bce232a4b4d93b328a10ac522994b2f6e092c37186e512d24f6a378d93b0dc61b949ed8527328a332cad6810f101e10ac666881d19822ffc135993f32961bc47248e4112ae494c1258968a4a71b8c66088010dca331c52287f50dba494cbdb8ca318a220242f383a10fd956b65ff826b327e1b8c6608b9504e239341729945073656b4722594bb276332c3718cc1197264fcca58855084e581c6668bff1c9a043cca7c2711729652e65c880f328a53f411c593b99961fdc40988153236103cc5d8cb9329664ecca6c855199964ee3a992db3275652e3ad87630bf6055c2c99949968a1a2c64a59478fea1fdc3f7821b042e46daca2c6e30dca650e03e807b0e7d636637286e731b1650637286e33246204ac9fc6e30dca330438f8cc6b27b2f541bb8b94b277328c65c99398cf632bac9bc7f70dca1ba415a840b31ee) (ReplayFast.packedGroup 6 0x96e3fb876508b63a0c54986e531be0f7c1f083f124da096a11dc2971d062a4c0a8875b0fea1d943fb86e51ca2372471498df07be0f849369457022a07a4110821b044a4bbc6f797b51c2a35fc735808702e603a41b680c517862f9471e8195115a08ea714ce2917fd39ae3fb86e30dd2637c1ef83e1296e64ca728c2971d06054437286e907de394c15b8e4f85b2204a714c2971d06054437286e90776105c20c8e4f1ca60adc15d836324d649b403f82d91afe39b4b008eb11c52372472892971bdd394604681ff327e56d2714c1151c51393e14b8e8308320eec0a886e30dd20fbc6e48e4f1c5201fc0bc828d2bc9393e1dd82971d061b8c37481152bca47441468eb101061c2475098f7102d38a60ac81e90442086c1128def1c2a35fc07496111c7a22b411d813d2bb92a4e0298055152534de69b8e2898e7393c238846318e5393e58d846515a138a669d810f17fe2e542368ae29a772ffc666847115c534de00a82970eca1fdc37187530dca1ba41ef83e117aa17a4c76810f199a3a6419c96dd324517a614b8812898b37a46de83ef1bd9096ea2b8a92802b054437286e9067e0aec00a84b90bd2395a00ac151067e1d943fb84c508ba12fc12d845b0dca1ba415d82970dc633045248a45311637a45718d371c16041410e8d75011a0054bb4839331fa204a69bd931036e06f40dc8d9f1cce35242ec8103064e6554bb4839331fa39aa262c6e50dd2054419f82bb14922914c4583f1097e395a12dc33f02a21b942f48d3a802b1b94663880b0f4a290c52386e319821ba40a8833f057637a472b84bf03d234dc14b8e51021e5d447148ccd17fe26444c789950ffa0e7c12d841926a24e5c1fc944d25fe04442f984c5002934ee37281510dd20cfc15d8e57097e34ec2228e4ea49314cc6424e4f82a21b9466386e9067e0aec72782970eb61d4c409871d10da25944328e290fb216aa714c6e319821d8c3fa810f2ea233345718bff0eee4fc432686590c9232ba69dc7650fee1ba4373845b034206745248a4500652a4e6e483ef1ca50c2e40587a509165c3a14bc29728ca0c2a2d5d93d19950c2e2d5830b251a0c2c14b924894e729cc70f4a918b064b2a546c2e10ec61fd43a9857d0bba040c9564521951a148428f8ede951b530c7754a759dca1c247304a739c161c2471745ab8b56252a530c51b0a423b22527c18331fd280637286e92b0d268e2828ec093330fc4b8a430b852e630c18545ab852e630a185c7f50dc61ba4185826b07b60b74145810f0b56252e665994d19710c2e4cc830b05c20a5c0a886e30dca33046638ccb0e3e20447798eb103160f644ac8dbb1ac618943728cc70dc6330438f92c512962b8a4ccc2970dc61b946608cc719961c7c47246f1a74a38ba185c29702a21d943fb875308be0c2c1f28ef305c20cd4ad68cca87e306741f8430b8ea6117c41d830b00da0b8416b86f10eca1d6c1b6836b0082117c3ad87630eca1fdc3a9885708b612a408b934b29291bc6185806d00821d4c22f883b02a21d943fb885708aa116c25f811707e30684977430b8ea6117c41d829710220c2c1f845e9b1162f52185c06900fa010422f875b0ec61d943fb87ef0ea61b9442b845508b6045c9a586190616470c0d080970b3a33c21f8c29711b62924956429782a21b8c37282e5101e38a414b8a252b3a4f6cca2892127da10c41f885e907b61bc242bcc5131a23332378c75310761fd437885db0ce23a943ad8763199632144c985a32cb6165c64a46f18eca1d4c6668e9915c60cec2398b948bd30b9414b959d144a65144908e290fea16aa1f8c2e502a20a5cace8431144a65144908e290fea0f642d542979c521a9440786e502a21ba417282b70e3a1f0437881510eb61d8c3fa86e30dca014c0288057134628045468a930b2e180c5318a7509de34ec7688e5d1b0e3b546e9851d052e03b42f496d307e226643fe88568de3657439d8e29101e1b940a886e905ca0adc3ad86f1149e24ec36d98d303064ab49b498ff2b56040c7188e53319e3522527ce610ec61d4c022803f295a293c72d85571a911bc6c3d99170dd22f5437886e502a20b9415b875b0eca0dcc39d8e29101e2984c6986da94c338a43fa95030b551bc637282e517aa49bccae873b1c52203c3ad87630fea1d4c1ad86d90b32061c49d891d31b229844908a91295a293c37885ff09de29cac8bd95d0e760b94956838b17a961ee0a8987ab1a71fd437186e7329616aac45d88b186961eeacf829b1869567e3728cc6a4df1d6c3a9838b0fb138a665c8e29101e1b940a886e905ca0adc3ad87652b3e0dac1b980ff30f649bc11c587b8eb61d941b987f50fee5b84c6c8239042a5ed42ff93aeafaf05f4b27968eaf770874937559fab3e203c11c995d2cb30414a7e559f9c52203c3b187f50fee651411c926f263a567c10b97b5275d38a665c880f02a20b94b2c84311c5208e2b4acc51091630d2b2cc1870471567e40782390fea086c3004e298eb61b8c3a986e51c524f6c3ec86e30dca4f6c2178753322204140878a49293138a603e94fc94330b9437186e527b624eccae426f986a054613798c304de1d6c3a987d904de1cec38e86e3198205440878b950ef6291452486e914320a2c3a9883b08be567c5ff8e2931fa287ccad559f8ea620e43fb842728e2566e2ea83e2a9b3))))) (q (q (q (ReplayFast.packedGroup 6 0x281c7604879882a4f9214ec1050dc61d4c37292e7102a52647658838800727d46a28da70006387408281811191000e6a28da71c620b0c02686e30dd2107c47b88fd10f20a740018259266e38fc07794b71aa5369e0b1817302d238746e881050eb6211400a88431b4d37b60268e3f2bc209649eb4d459c6227d402082c3009a1d8c3b286e30dd20fa41f783eb1ba23acc029811528ae4bbc6a281e9044a08840508e1d1b0a37dca5b81731ca25844af0944291933b1420a87f70dc61ba446483bb1bda03cc0768d531b0a52dc54983de9c631054409841513ea394c6e883ef00c201743ad8763102a061476288c90a220eec7608ded273663624fac4151c5227d41f78dd11c62394e286881531ee3b142888ec09c63105471489f507de37441f58eb31c6238747288dab1c7e0f040b795d90586013499b88fd0841394607480ef1b0a354c112835b011e039406d4a618a1a298428a8e35b1ee3b02718c4151c5227d41f58eb307de374408295be9c531fdcc9883e129a927d66d5816f058638fc12c83c1053a21e447b841a91930b0ca6a8e3f04b20a7443c88f713ea38744648e291b5605bc20d4e29a9aa38fc4fa8e1d11920b0c12c829d10f223dcad88dd102d21072464c3c1119206046d549f582e638fc12c82c3053a21e447b841e91930eeca6a8e3f078236ac12c8105049656c409e81e91ba204241f7816913ea23240a14ded9d8a0b0c026841d11ee23f443c829d0006096499b8e3f2bbe144402182db25123b026d3d5bd1d6535161f483ef07d63744759817b0436056269fc327072534ee19696249a6f023cac04a93811e02da517d93128ee3a7c18481d1015127d616183ef0539267e75989998eb61c86426884300291b7637286e9067e0d1c15d8e5a8747329c1388b8a852f646c409426f83e635aa11dcded02a307ac0f68d66802b05446d380150912266411d8bd50dba0e8c137875b0eca1fdc1b58b45091a314422a8d450e4108ee4cc86dd002a12240a88bd504761d6c3b286e524da53541b5423b87461b7469d826f002a05443b286e30ea61b94374829707d6267c71b8e53254608ea4cfc6dd133e0e8c240429787461b7469d899f052e1204741499f93322f5452284c4933309bc00a84890eca1fdc2458497168a31445248a4513311b76137801509120a5c3b287f731be1b742458497168a3144524899987e2117236ecbd5002a12240a8875b0eca1b9436e926d06d62664a3b46dd802a12240a8875b0eca1b744cc8da706d526661c387208dbb05446d382970fee0f8c1ef83a3002a12243ad876506d60dcc0288e9b04650e8e137801509120a5c0a8875b0eca1fdc37186e9021e2664628848b0dba637c5248bd510261574c76836b06e60f8c54980ff07451b76374810f0dc60a3c36e801493331ba408786e3002a1224c0a828f0dbb09bc14b81510476204c38e8e351c9a0fac2ae8e308747204c40a818531f908ce4cf8482802b054461a801517aa0e8c36e823314921c843a9838724de0a5c409881532621fdca4c818507c6121a390c297328117a637286e905aa0ada262c99900aa1d6c3b284a926ca26621d1c1511a6e1d6c3b283a31b4e0db21d1c2331a6e0e8c3fb82970e4227d45ff8a2f18a205447148e5109761d943ad918d0fea088c11284c52f6a32bc0ca8ae28747054469b8e291ca21fdc14b872113ea1d943ad918d046626642228bff168a11d45718b9532ba17a43ad87650fee1b8c374855d31da6514ace836d07c6092cb129457074651624ccc7f7133127d6c6f89f4945f0a5c0a887f7145e0f8a1d1c3a303d606e469f4df381fa5a8a6f6cdc103fe35ba6d3c55d0bd128be3b2875b231a1fd43fb86e50dd21b9c93683dd06da0dac25d80d5044a088ca5d472187761b741198d370e42369c517818f0fea1fdc5a28ae303265ed46574da78e42063c1dd86dd04661d943fb845d09011c861dd87650eb634dc8c686dd04660a5c0a886e50e4228bc1b5836f1be649b474d8da6945f12a4240472187761d943ad8d37231a1b74119829702a21b8c37286e91d3256c4262836d056e157403d807f057a4a5c6f68d6b1bd6381c20c8049090e092cc9f8cc719820c246f18721148628ba262ce9b1be60d8c2624e9b80821ba43738097022e00ca74cc3bb1a6e1b7411981510eb61d943728e9924da47441b58481088a38a47034e9987761b7411982971b4e569c736c445090139ae3b887771a692a96b81977b154939463ad876506d6157475f4e298e3a17a26bfc3a505d64d3269cc61d02bd34de00a8bd48dbb1b7408782970fee1b8c3a986e91072204c40a98ed2b352f96112812695276514b93470f83123b2a36ec6e9021e1b8c14786dd047638ea36ec6e9021e1b8c1478233002a1d4c36e844517aa08ec57184a91bce2d140c992db195d1b76119810f08f9157637286e904b70b6415b42338ea60054acf8d371d3620ec119423b97fe653c6604233852e3a0c5498d3910161d6c3b187650fee1b7437187530476116c12d870f082e10641f8934b17ca38546668cc1148e290c6578ae3168a1ffc3bb8659046608d47568835288e32e44c885b3124e18943388ea9190a157443a4be58ec61fdc3b2845b0eb60a5c7418a930ea6096c387934b07e20a5c6668caf15c6093c32c8bc31d59096e0a8829704b62ffa5e1c6cf1029) (q (ReplayFast.packedGroup 6 0x32c72d8039009a034c45d82570582220c70e816d1d8a1b744648eb311c20d0c6c2833f0f9e21cc49782232792160cad185ac91c33b143e786dd27752326160804d10e6238c1a08e529107267c0c3808d019604a43ad8883119201c4034810101fa651c6a981bf03ae37dc74f8445108a64aa464c1870196396c0468e730582034c45d8257009a1b7401c9781049637dc10d821d1ba236140b294432c61220e0c3808d1ce6034c45d80cb1cb6095c53d88831aa604047398e5b1d8a1d6c3b18765049608746c2836d0b320d0c2c48ab0918b040444dc1872f01220e05580a92bd202246fb8d85042e21e607e928a81571b8c3748309061a534471f408d81a622ec0658e5b04ae1b7453d803910f236140468d530112220c70e8187020a267c44d80ab0152370c1848ecd28ee644471f833f057e27d496281e904361b3cc508dd11d925b4c442489b830e06fcbc08df6910721e46c2808d1aa6022406988bb0196396c12b804d0dba3b1453d803902da28bc0e58e3f01560afc43988b1110a226c0fc88831d65226e06385a10479220e0f48a0703da3744bae8df6811b21e46c282e101a622ec0658e5b04ae013436e80390eb61d9437186e9296e040c71f82bf11060c9cac983911bee0cfc1b9808d113638740b681ed10e62214062489b830e092c12a94a509524ffc24148838dd21b8ca5b8e3f10f20b840658e5b01a622ec9df81290eb61d943fb8e9f07ca0f0cafb83092b0202446fb810d038204b40b681651c3a3744c88898306e521e606988bb0196396c12b93bf00a2220c71f88791c3a05b444d803f011e4bbc0848a931d3e0f0c0e6812c913700e40658e5b01a622ec12b88831c7e0afc36e804d10f238740b6887311624efc53d8d53039653a471f82bf01fe0b841c894b107360cfc7598ded1096005424d92b89107014417080d314f61b8c374804304d60a2ca5b83d707760c246a98e9f03ae53acaf481651bee582c6e8487981fe0b8406988bb0196396c12b86dd1c7e096415f8879072252c475989f50072085410c80d51bee3744086816507e6545a43cce5b1c7e0afc12c818705c20c2413983bb086257e4b9442579d8a1b8c37480f901da03cc7398d851aa62a4ca5b8d371d3e38fc18495f681971b7476282d7254a032c07c80ed1ce60d646c240cb819628042028dd102ca0b5c952833f119200e4439933711c6227c4e78e531ce5032e16b92a5067e28042008eb3080a374437186e904ae227c44388791ce60d646c2820b3142032c6a985830b0e52dc7608e3f31b20b2c767487994020b1cb038e3e81a7226c06982579402101420083e91ba2095c75940d3825200e472d804d1582034c6e8816510f21b744378ec501e6354c3fb86e30dd203e407680f71ce6361470e82e1296e2a4c0c3927e8dbb3a0c7624257841e57ea069cac1110605f44cc8eb30dba034c7398257118a354c4d18d85044a0d6c06d802702b1231644189991d661b740698e7311c2143403b825705c205f456080531cb60134462812900721fdc37186e9296e38fc93f8259057e256414f98fd1d9e1c2476085251d923b140b88d4510dd268e44189991d661b740698e7311c214340be8ac11cb6013401c80e7314207a40af86211d9205c46d348e184ae0b840be80532fae02140f4821b044a00fc70e8d851aa63944c5042578dca1b9c03e80ff020636147628d5304ae160c2c389a281a7396c02680390eb61d9437286e706ea0b04470836d14c234e403e80d301fa141470e8ec51d8205b4ad44d3982fa2b044cc8eb30eca1d6c1ba88e106da08940ac802701ba057c5308e5b0582013401c8d391d9205c4437851d1d8934e63ad8763323d298607c8ec491c3266475988e101ca03c407a80eb1aa638746c2808f0436036a470ce5b05821b744cc8eb302fa2b0402688e100723a64530886f02da05c470e8ec9043634e41294a618dc61b942868a611c623b3a74cce5b05821b744cc8eb31582238401c875b1d323b3c530893b02da387410d8845097d3a66ca287c106fd1b764cc8eb302fa2b0472d804d00720cfc36e8e7305820d0c6c2822502b2009c06d80e501fa3874762816d10de3a0e28e95df101e3b2236ec9991d662b0444182e113060eecacb833f002a12fc0f486dd044a088470e8d851bee3944a6286892b11394e07c87cf06fd38c6ae2837e933312244cc4da790f221ba6a2c0f701e603b470e8d531b0a086493a4ac18eb62b0420187218e423aca43cc6e30dd2016c15f82c1058a38fc7398ecf326252dc43c8d5295830fa444d8dd102ca042c0a38a2d8bca1b9437385ed0bea3b24c588ec0940f07a45038d8501fe0d6cb158df703d64a2c70e4a0783d207cc70e89f5830e5ca24e7c2e10dca1ba415b94ab254a10141ac83e91d6637446c2820b2bf524ee02682c510dd2326026804b1cb610146e8487982523a7c0eb88c905c222bc0518753107621e470e8187020a109c13595fd1c7e0e6c18883c3139e5262464cec505c224e445787f710f238740c3810524fe4d8c4078ec12cf23b2243cc231145a0912001cdab07d217a472d87f70dca10540018e29053638fc1f183c115810a760018105053a0fa41f78dd102f6092c36ec21b04323acc36e8d84853b105440982e3053a0204039806b12750a7620a875b0ec621e414e805100ae58147628d850b2e) (ReplayFast.packedGroup 6 0x22363fa805300ae180a441c65315c11c8608a92ee8dbb4cec39086dc90e31b0c0e98ae88e43194c32b8ce08dbb4cec588864f15dd176e4298ade8b5b52a4bd6457f9612196c573455d8cba197c66d40078ec61fd40038ecd0c8615746fb86310afe354c0e386ab160d15fe00387630ea615fc2bb965a8aff1d6c3b185991b0a15fc2c48ec48aff001c766855d1bee18c43b187f50c8633cc3548ec48abb1d8c3fa80070c86000c6d5875b022e095c2ae8d531cde024402980571206640c0d98dd10b3a0e5c51693b514cd15760018dab04ae028c3b18753000e15fc6c28ecd0eb63b142cc8dc30d521624668429d8fea176a12bc0511d35023600185d51b55001e0038ec5000636ac3578256800f000c6d5875b0ec61fd437286e7000e38740c0808d03d24c4412680fd1b0a1664103820d0a0a37dc6e881170baa17fcaac408d800636ac0038e1d0fea02346fb81170baa3b24045829d0c02326214ecec5000636ac020875b0ec6014cb0582131b0a16642c48b52811b000c6d58ec50082063c2ea8ec9053a023449b8e3d146a16b46e88053022a1574977808f010e361407696748b5b044451681448abb06040208053022a4644285c219083b03f4126429d800636ac3b2875302d605dc6e88e8b2b62574c1ec8e3f1d3e0a746a9833b038a0c44556429d800636ac139c18102020952003c0031b56001c0ba8256800f3b140038df703e203dc0018dab048622c49c2808d04af1754764408d9d8a000c6d5851d0c1a28b404581151ba1022e0018dab00821d6c3b186e50dce179451685eb1ba23b0402997050a16494c977400781ee000c6d585d51d9205d428e8007048622c4008d3850c25001e0018dab008207dc0fd8dd11b0a014cb0540038eb60234745816f000e000c0088e7304ae354c01f808b04e63874ae380f501223b1420e86b7053a3acc42681fd002a090c14c88b125de4ccc08e841b07da374220ec6a5133e0a76003800304e638740e68e9f002239cc07a808d1d16571c12b8d5302de0a744b88109023a37440fb8a2d1b510a760088e7304e6387407a808d1d16001c00195c702de07a411082431ba222b40858a2d146a5902139c0111ce60234745816f133e09cc0f48217043608746fb8dd11b0a043451680eb1d8a05142c4965284e709cc0468bc3133e001c00187630fea3b340ed81c31d3e37dc2228643035d09ce0088e7304e63acc12b8d5302021d6c3b286e50dd209549e2807f02f60adc6e88e5b06d60fcc9e0427384ae354c08080111ce60234745816f0dca1ba412781e9042e086c10e8df71ba236140868a2d028a227c12a93c5110e01fc15b96311cb5095e0038003037e072c6fb8e1d04ae09cc10b824e84e702340038003002206fc6fb81cb1c3a095c1398e5b1ce63a2c3ad87650fee3acc1b5840b06820fac5da42738eb61d943fb86e50dd209cca1c8217042a084c1b7840d057509ce37286e9056e4a94c96824e84af001c00181d91d9a072c70e808d178500460038003011a3a2c37286e90022354c0e585ad1c3900460468e8b0eb61b943748011053a396c4c687208023001c0018e1d2b8e0734ac98e9e800f02347458129059a0b247398e291c7d000e762808d1d1605bc0018dd1021600446a9808b025a224c00388bf01f2095c7398e5b2c4217a2045c08d1d161b8c37483bb07820efc71f8e9f065a0a3a008c0031ba2042c0258ec5011a3a2c0b7812900721b8c37480f3000e04b41dd83c11c7e38a48e8828f1ce63b3caef83090f9a4b52003c10b00963b140468e8b02de00e437286e7111a224c51a93370a1a577c2888ec10a0e17940a383e907de157472d40039d8a0234745816f025200e402986dd110623f444988e1000e3614024886f1176022c71f83c12c3e04b46fb8109002209cc0548d53061a39cc001841c81531ba4373803f31c1022e76288e100721b740468e8b02de001c6c2804910de29ec441889300a604a43ad87650dc61d4c37486e7008638a4739808b077604b4084800b021a00cc6fb80911aa602a418498ed25523b3c3eb8e5b06da1f341a18ab8811702340948e291ce60124745816f00721b8c37492c923a20a3c72d8ecf061221c2003cec511c2220c44986dd00a60234745816f00721b8c37489591ce6001c71f80432c1637dc086812d07760efc96491d1051e3a7c72d8ecf06120cb449d8d5314f6022a003c883112625647398ec511c21b74029808d1d1605bc01c83c12c3e04b46fb80070022582c437803f1176354c186827292b3014c0468e8b02de04a47148e3f0782587c0968df70212582c10f80732d7a64d40ac48e1811a3a2c07280f901da03cc07b8e731b0a354c70e829d011e086472d835901b5220e76288bf110603e407682571ce6361472d88c985aa0d64952488380723b1436e808d1d1605bc99b804d1cb6001c0468e8b0dc6220c9648e3f07822692441c1290fee1b941dd83e32a1e0fa493646dd8a1a14742888e351d91022e04580f1015116b614e8e5b131a267a069c8af277e5ae2065c33708f902ae1ad962a811b034c45d812900721fd43fb86e90dce3b1436e80cb1cb6013412b808d1ce60b044418e1d02da232475988e1067e0d0c6c280510b5a02ac01f80fb011e00cc5f280da815716b444180cb1cb6023473982c1009a1b7401c8d53015636222d6c08d1ce6))) (q (ReplayFast.packedGroup 6 0x1b9496580450c4a204c94c89cf1b16361c6c98d911aea1f2436087091a5d273e0c481010a52011494c875b0eca626c516499f8ea6174c2eb88a50ec615f4294875b0eca1b8c3728625101e267c973873f32360b7c4e78a2da9b6573410e836a939f1fdc1f18d8b1aca36446bd8d791ae61b041e096b0933f18943a985d30bae22943b1857d02020624022875b31fa21149b88053133d0236022808d139e2044503c815030e28640348254811b02344e7c52b1021023637186e727c2139a003c08d0dca001c00044e9811256d21cbc5830d125f82046c08d000213a41cb89a31c3d1aa63ad87630b310e5e05f80010eb61d8c37286a90ec61d6c05f859700020e5c2958045135e273c50c903b000214ac37186e50e7e26bc3ad8753124204143ec49cf817e1d6c3b282e305b239d472e836d06862ac21cbc0bf0eb61d8c4e785971dba1d6c37187530dca2bec1cb8af8934b0594c3e48e1880a2802274c08d09d202fc470492d9dd217bc6ee48e18ec61d6c2cb8ad4914b1fd437186e7324a139a1cbc71f0fa62bf2095c1012d45023605f80010eb61d8c3fa8397011a378c4528e2301da238471586490386366c2eb8e270d761474095854b1346165c70f85870b5224b471e967d032632224d1c0bf139d04ae71180bf0eb61d8c37186e709ce01f429180bd0b2e387c087812a91c3174c2ec86a7102122966f18d43114a071c2ec8e2a811b0e5c000808d11c2176400080bf11c2273c4d28a2d0ec61d6c2cb8a070002174c51781bf1aba268c6ac4a2f8002174c6d88db51347161c4d14a2d939e174c3fa85fe940f35540df8dac939f1d6c3b186e50d51269600088e11bf602fc6fc85871bf21d8c000875b0b2e174c6ff87f50bfe268e2f58c8691c3238429588da933317bcadc412b8b0e04aa470c7630dc61d4c37389a2827b01143fa86e30dce020403f806b00f2062409e84e6811b02fc000875b0ec61b9404686a98b324b2a046c39701190a5614a8cf30cb2340209ed84902790a5632f865319ed04f63fa84e10bba0604b27813c825704ac66a8659199d04ae32b866119ed02363b180010eb602fc2cb88e10fea1fdcbda812b0bae17642ff89a51332152c14a8a07040e59f44429385139e3ba431886a9011a33ca4e7c5eb0d5e182a14aced11daa3b64357808d052926663fa85ff0fee5ed43b1875b017e165c4e78ed11daa266491b96c2939f273c503cedf1dc617ac3188ce6939f081c076967d111624d4b6196470d523ba24d2c7f50bfe1d8c3ad80bf0b2e37fc6fc8dfb1c0617ac35486d119d104ae00088e10202012437186e7134a273c294818909ce152c5038df91bf6365c70180ed0d5214440ed85a91bde24bc4968935117a38f409596872c6504ae01c8087001a49cc05b8309065a37ac6f382c7130a04ac0324a07840e281c76c8ee301da59f444589350d6a591a503c207038636c46d680ed0d521444b5d967c939f1fd42ee49a580021b8c37385d30ae21a9c46d84e6933303b4a62962f03d25c14add48e18dca001e2c192cb000d0e5e05f80010eb61d8c372839711c216649658007133202a43fa86e500021d6c3b180bf0b324b2c30389592d32043c02289a5139e211400a49cf90821b9400092cb131a1fd43b186430c4a267a4d2c75b0ec602fc2cc87f50c86294c6738cef0cb236dc7718ddd041a265c5a7889f042e0fc4443884d1d76315cb6684930029266600087630dc61d4c3738999324e268e2be84e6933f00543fa86e52596181c9da899da75a26724ccc0bf00021d6c3b186e50b324b2c00380010ba61b9496587f50bfe25c4643898d931a17ac2f68dd2931b3b542fa8dda92e305eca4248e1872e02fc000875b0ec61fd437285991c464b2c2c48e1f11c2174c71382390bfe17ac36c8ce892b31b8c37380910ae250dcb3748e18dca4b2c6cd8e230ec61fd43218e2b03b21aa46a188e10fea18942ee40a980a602a2470c7f511c2296430380a9823a02a249dc101049904c601c86e30dd222444398131057a0b1c1dd828d1c111a9e3fa86e30dce14ac65f439780020e5c3b187f50bb2190c05f875b0dca166496580070bae1fd437292cb0bfe045c02286e30ea61ba43738ee31c563ba476c81810d5e17ac94b88e119d6294c977972509ce020c2958eed0e12399c15b842726ed0e5e08b875b0ec61fd432686430d4e39bc04880571206640c0d98593000e0e5c5298a550d220052470c75b0dca1ba4674899d19fa33cc349801516a62134a7384b3042e2f7415d8c390536382a353c7630fea193432180010bae02fc3ad87530dca16642be92cb000e023414a86a70d523b7a14accd10cae33ca046c64d0da1001e2c4858d1da100060008625000d000e2f793c280030a7400386a5000636ac0468e1d03021b3c4cf8ec91d8a147400081152b62086c0ac968f077610247458e5b058624fa000c0011bee001c0468e1d0d9e3b24762851d0d4a3744516820301170444adc4001800e023470e86cf1d923b1428e899f000636ac3ad8763022e095c10b808b1b0a166407682951ba208340b58000852b06043fa86e50dce5c142ff850500fa092a000c0031b56095c6c288e1126e0a5451a80010289238676480070d4a183214ac0490dca1ba449b893d1c7a28d499b8149028a0af41f4800b056e031414a8e5a811b023411886d9000d) (q (ReplayFast.packedGroup 6 0x221235fc6a7000e05d435f8db1007221d22acc0071122596caed44f38002000c003855900060004290806509e621c445985d91b5922ce2ec85851b6121c6290881700ca1a9c003817500724dd2390c039007600dc3908d3c8d4f294c47089ec89e7001c0ba84f30d4e1afc2d48011125d1afe2f58ed0846f06dc11b46a78002001c2acc0e51122576c047966e89e705d430689371236156407b80f511223b4473b84f3119229d22acc60d127a04c40028ed080cb000400180070dc61b9437392cb0a4649e42c184e70bca17642a585710ce204dcaed81750c1a04c44a08d591b6200dc0e589b300c908de08695f2826f4ecc00340038006001c11887630ea615f409b82371dd235742ac86db10e108de003813701ee000437186e70ea6000c3b1857d09ce148c295850d0102229411b81750d4e183449e9385116222cc490892d03a606f40ea8d551a82353c027929707ba1afa496cd5f1db200dc0dc81d1009e380c75693372c760b4474a492181ee0912459c00701ee000437186e70ea61d8c2be84e70a5601bc02282ed04891a9e0038175026e000437186e70ea6000c3b1857d09ce148c295850d0106020403788a5046e011437285e50d4e0bb47768edd011a28bcb828aed03d213bc72f46a78d4e0b2c40b86e50dd2574c6cc8e41056e17bc2028dc48e43351cae98d4c8d4f179439082370dc61ba43538037145a574c1468d4d077624fa390c9ed2b620454bd3815c8d4f05d407b823726e904de00086e30dce1d4c00187630afa139c291852b0a1a229400382371dbe35647728ed102ea00dc077804f026e17ac43a413785a20b2c74895d31c89000e0038001008a000c07280f701ea224473b8051011e4bbc09b80512cb613845468816826f1a9c171813712410a560f682948c93192470181b71b6d19260de81cf1b2d184e77181cf1b61000e00188108c07014c390400380021a9c00181832075000e37186e7000214ac273854b0d4e001c11b82310dca19240ba800300ae4b2c93c8e6f0b061b4c2f2924302623b8c6fd81bd14cd04c628e85a926da1832001c0070c9205d437186e7000214ac273854b0d4e08dc0018ed11db21474058806d057a0b6416f8e6f1cba39046fc804d007606f49dc40038c921b8c37380010a56139c2a586a7000e08dc11887f5000604c40588dfb015239bc3018dd70bde1b6c53541318a26013c0ba806d057a0b7c1718e6f1bd6379c01d8a1310ea07a42f285ef2e0a36f2001c6490a26013c00381750dc61b9c000852b09ce152c3538237000606f40dd8ee31d5a04c4725803b01620af499b887511661794496824303d25c12058c6e30dca295439f4003831e144c027800702ea1b8c37380010a56139c2a580450dca1ba43098a730e7e1f040018053022a02c44904a73857a0b7c5588e448c27001c37186e7000214ac273854b0c2629563e08eaa8c27144c02781750dc61b9439f82bd05be184c49b893d270a38f499b950b14c200ec6b946498dc61b9c000852b09ce1a9c003823704621d8c3fa8a551cde19245398dfe956300ec9dc4a73800e3ba40de82310da6299e3188b0694c307b4b3e4a559dbe014402b8a252dfe363c76a85870db62962001ceab1bf63b440018dd68d7f28b46b18d5d1abe351c0ba86bf059621d2529c04f009a3972517cee50ab2358a516c03b006e351a503c2bd254a3662448c0f72bfd13ae6b28dad1b620a562c38e5e827b00e401d8d9c825f1d6c3b185932b990236775960d1db9001e0038001011a04bc6b7413187ba4742097c051008a1d8c37187530dca1ba43738e23026204bc295813d09ce4a3430c8629101e175c2e992791c22366c2be8e1f254205bc07d808f009e5264042803325ce0af40848e0f01f257ca097c1311c460144022875b0ec61d4c37486e71c5e20443e987c90bae14a42e98d9b114a38ac2be86c101f6023c0198109025e383cc4d8812825f152c7118e2f0a3e1b9407c85af125e224409794f502c605bc6e080851c2263dc16b8a73162d04c67118051008a1d8c3a986e90dce0a5471788110a3e1f242eb85d31b362294715857d0386076c2a586c1011e378c70a80332c16564c0848dc11c1e059407c804b026249a214ace2300a21d8c37187530dca1b9c29584e7251a04f42eb85d30c3218a44078d9b1c5615f493c8e110072070c0ed80fb2c4a387c950816f1bc63854a4c8309009e4c2cac9991b1c1213ac7078e0b01f2223a09ec6e30dce14ac273854b251a388c028875b0ea61b947138239102a14749ed87c10fb203fc54694990ae2058c6a1861301e64dba046c001008a023414a813d145a14ac5034a2d852a204209ec001011a04f414a800110221c2637186e70a56652a09ec2950da204f437186e7102214ac273870904a9267e3e488e4852b0a542e985d7114a1c240c4862504991c263b187532ae10a56372861924f21894294928d0ba6175c45280450eb61d8c3fa87530c8615f43848d8b1b22361c2cb858505291c2637486e700a2023c516408d800202344cf8708945b00cc3fa87f70432085409347098ec61d6c3728619145a1c224cfc75b0ec61b944cf8619145b49e42c9408d8002023440886e30dce14ac27380450dca20549ed8a192dfe26ba4e7c17b049902362c1808d133e1c263a9875b0fa6174c2eb88a50ec615f408081890a52) (ReplayFast.packedGroup 6 0x49e202fc0070002000c2eb87530ba622943b18dad0afa017c00880a91b2a059c048854b008e368407a8db10a2236dc36180610b5e24d445a893311ce090c0f481f31aca03ec06d9625067e0c241be405f8002000c2e985d7114a152c00380471b4203d46d68db10a2236dc36180610b5e24d445a893311ce1d4c3b1857d047e091402f816706fe365419f80a91b2e07b40978d6480c3011c00080030bae1f3c6d040478002000c2e985d7114a1d8c3a9857d008e001c35b80070002011c0588002808f011cac9800100c6000c2e985d7114a152c003806101ee3b8c6d88dfb0b36225c4a786310cc5018602395930002018c00185d30bae22942a5800700ca36c46cb80ab1aca07b4086888b1c7a24d4456823d00c216a44d185871b59043600381ed0002000c2eb86e514c253145488dac81571ba437194b70002000c2eb80651b3a36c40239593027a018c2e988a50a9614a400380450fea1fdc028808f1192626c9778d9f1b46049c02682bf02e663dc6d685112ee9019602395930206000403180030a52175c00380450eb61d8c3fa87f700ca014404792ef0212049c95f98f703d2164c06e4065808e564c08186e90dc652dc0008063000614a4003804500ca06c40558137021a36f437486e3296e000400185d70206011429481b1008e564cad38dfb0fee0f8c3ad87630dca05fcc7b80850b2e0b8c16a8de91bf2381c2c38c06821b04340f692be826f001c0b68001000614a46bd8d6b1b1635cc6b382c931ee361c0278511046d02ae003813f01550196003816d00a6015c09b80650157042c95f815104dd019600080030ba6175c452854b000e374c6b38dbd0a220a52023c1030dd21b8ca5b800100c6000c29485d7000e01143ad87630fee0f9403280ab313606c4448805300ae165c0238137054a374c6b38dc51b92161c1e189ee854b001c0b6965f29e904de00388910002000c2e98ee31b16375c0f99614808f1d8c3ad80570b2e01540238053000e22440b680010006175c3fb83e50ba61b94cab81371c8a3a946c58dd7078607cc2cf89f309de27ba09bc0010006174c00386c30a22392c6ee8e67057e2692055c00701561adc0038001000602ac058c5d3016104ce28a933681631ab477140ab8002000c0328063000e05b437486e3296e175cb008133277e22bc44a88ff020602ac02d80f711223a4404788c9047e106c73081e907d6036c1ad8eb481570004001806500c6001c0b686e90dc652dc2eb96012cbe04ca032c0010006175c37486e3296e04f408180630ba614a400380451b6e36c436180f700ca014c0bf98f7036202146d68da3057a013c28881732771019600380010006175c6d880f70ba636dc36186e90dc652dc6ce80631b2a0194b1096011b4617a41648d9f07de4cd2032c00702ce000400185d71b62174c6db86c30206018c452854b0a520114c4d81b11aca015c0f98dad0a2213aa031c0010006174c2eb80070c6e0044ac980631b6e07546d240638002000c2e98007039e073475640118002000c2e985d70c92001a001c00700021b8c3738003002214ac27385d90a9615c405582e300c601940588db503963572055c001002214ac37186e5102a65749ed40659ab2072c6d840638002000c0088709000e08c411c8ada8023205c00880631dd601941628e652c0e2802031c13700220af440b800100061484003875b0eca1b8c3a986e50dd21b9c03182cb015615c4273852302b6280420082b511c20a94135828b296e0f5cb9042a59b3a391471d8dc51c821b2408581f51331056e37186e92b9652dc6cc40ab8022018c1628137102e001c0ad8e610d9202aa0adc1370022018c1658817057a0b3c152805b11c2056a152c7650dc61d4c3748e33054a09aa0adc6e50dd20ad419f8a0107d2100400388c92c0e36746a38e3b1b8a35cc0fa98a1249657ea055c0ab00be016c15e86e30dd2367cae58d491b32371c0e5826b05160eec18494eb2b6622bc6f4823d03e607d46ba808d1cad02ae02f805b057a1b8c37488e11b3e35246cc826b05160eec18481cb0155018e09b801100be016c15e88170006001c37186e92ba236ec0ad826b05160eec1eb83091d6207340318d63015753acb2e408d81fe02aa031c1371b76001c001881700220004ae8815b04d60f5c75881cd0dc61ba43738571296e139cae585231402018c202808c82b7016c00380011b32281c7268a0108020cfc16383e9080a3afc7408de103ea2324afd8d93113e4df44438e07314225646b141378002176400140659dd60b2c72440118002000c2ec80111b6a001cafa881700ca1a9c00080031dbe03dc29082371bfe04dc4ac8d5c826f004400380010a4257d46da8edf01ee205c03286a7046e37fc01c886f277e3bac76a9177116204dc02281cb2a0e38e411e8ddb021207a4029960b2d1e363c0fc8eb880cb04dc00380010006004476f80f7102e105429086e30dca1b9c96585230b06139c2ec86710a9615c4afa8db50b52357439081cb125e26cc4394011800e08c411c88170a42019400384f30a96156400886a702ea105439093748023000c0008521102e019437386e309e6152c2ec85590d7e139c040807d0d4e001c0ba89592cb602e40138087002200e411b887310ea37e46b588850bca17bcb198dbd03d2056a008c1751b5a365c6b28a610022)))) (q (q (ReplayFast.packedGroup 6 0x28e2356c88f108a1d443564881852a28e2438c27524fa2912290c0cb147d00d6065803514190a56993888e81970a544f597f313a6192406597e9111e20ec3a8884d09121e441ce8041008649449948a39141a2814b8d89a8852b0eec14a807101964ca441d87910b3601d43c9839530de010c4ef8a2b1472274c506827106ee21c223dc47b0d8e1b2c818447ba10a1b34819429580e2032c994859b00ea20ec3c983950a42279c542888113b5032e14a80cb08ee281214ac45f111e166c14a871d08f6277c4fb8ed312124d4443687d5a81628ca23dcdd501950a56065859b08f629c444787d51472032c6ea888f08f60a5423b845f0693166c4ef89d306ee0d22448c1cb036e3caa14ac59b003601d442397770566100414a46ad8b3601c401f804300ea1d843d786ac8c8320e43c9847c8693166c4ef8a33140a27dc129c2ef0691032e22f888f30de01d4065948904a61ed4a3f8ef30c821c742c3c59b13be28ac4f589d31c4228e2129c0cb111e61bc03a807704a6129c77993270e7d094e424888e8197223c2cd8071007e010c03a889104a612ccbea80ca84a722544de8587002e00640d589eb140a01cc038852104a6005c2cd80db143a288c4d482350082010c03a819921c640547dd83c121ce260c44bc20d2119225603a859b00e2223c01f80431096032e42683990ea21d8406548939002519a448c07500e610c440a8ef3003600641dc986f104a01dc448873f0f0a20e42e3847d021e1fea448d40b111f09d4522488b85361e8a02fc05f1ffe16147fe474f90421d3a3eac7850f5e1f5213bc77b04ed09d613a8a3f008201144458a230b0e585c50e867b142d222e44596771471222e13a8a3f10a614845114881b0de00fc021804506ee148453e89f104e23d4c8cc932b1496155c8cd48718b4e466a390c3c307823dba384c63f03651bfe02180450dfd1afe2cd8071007e010c03a879505f21ab61cc833684eb220402280412c2e09d2353c7ad2745198e24994748c93166c4ef459f873e167a01ac787006919063958ef28c27123c2348d7e8b37166c02280412c2e190429085870c25190602280412c2e166c320827584ea23c2320c881147d18de14980668c631cac40846138c2629a433f8a648c271a143488a768bd30dbc96983688b53012c9db45878b6e010402285868b3f1b7c9ca459ba6ce29122c3c66d0bc115668198f4b037e43c2290c6730c8113ce794855721dd13ae1018faa880b44ec1e1915886fb1fe42f042ed8ff2177a167d0eb2926428a162d0352f4243ca152c795066d0a76785902d0372406a14bc17320c90a561d398de84ef1b7c4b788cd215d09d602080450cca16dc2f0426f8f1a5ef212cc3a72f15091602a80530ff2104a11fc05500a21dac3af8372847b015cc3b42378a46618a0a8c08309ee0ad209ec19d076e5c5209bc037009256da097c34306f104b6969946b056504365ea80d3892a2ef2058c40301574a5442284ba80cb49f4a05850880c7172c3fd4061863a505a02fc58d0b12487a02dc00109a60a72008c00109a6004202cd7c10c01011e00084d30fea177a003d5db00c203dc02c80e500021b8c374803f296e22445498e4500a2023c4648ea525de398408480470dda3b9402d80651bf6018c301800700be36c475a8895078607bc47f92c12bc63a4440793b280cb1ba437194b71c8a39bc6d895f706125afa031c0f71bae018400086e90dc652dc72280470dda3b9444888c91cc2014401f808f25de2a4c75280e50fea1d943fb8dfb08b6049c0dd80631d6a104c1f984351589018e171803f0fea1b94373835b025e59cc94481850c01016e07b86e900c21b8ca5b8e4511222324730825900a200fc04792ef02122a4c02c805b01ca1d943fb88b9117e224c02f8dd72a12018c1f48eb506b658ac06f927d08b6533202fcea5007e0192023c0f70dd2018437194b71c8a22444648e6104b2014401f808f25de04245498ea500b2011c75a805f117222fc44980631bae019605486032bba36c41e1812c80c7016402d80e507e6542202fc25900b609d41849580808f018402382e101ee1ba437194b71c8a22444648e6104b2014401f808f25de042402c805b01ca1fd43fb835b000e52c4b1580db025e375c093830903d24ab413a852511723b7c51a85ed0289011e07b8061112223247308a931d4a1ba437194b71c8a016402d87f70dca3a441ef83bd183609dc45d88f90836578c14d8eb506b62eca008c7f50bc1001e112835b01b5000ebcb81428003001c35c801100c6017c02380010006174c2eb80070dca186493c80650c2639dc7728ed1059e1454b1b40658dca0004001861924f21d4c312875b008e00443eb899f1a1e34bc5438b0f000e017c0b68039008e000400185d3008a073c1768e7d1db20b3c27792548023000c40780630ea6000400185d30bae22943b1857d000e017c0b680390a521b8c37280b1328a1cfc30c8297057a0b7c93c8a5300ca02ac00881cf2d2e3a547258e671db20c241e08511111d02ae003805f02da0914b1b88af0a224efc055406580be000400185d30bae001c3098e911c8a034c03240b1808e6572055c05f0002000c2e980071db2390474681cf2d710196031800700be05b400080030ba6175c309824480c7011c003806181ee03d473b405f8002000c372805f0c32) (q (ReplayFast.packedGroup 6 0x56bc4e84bb3a7fe00dc01e9677146e282c3ba867327de28a4379895f12522ecc507925f134e522c50d4be58f1240e4573930e8de71dbc3794bc390325d843ed4bb3806e00f429887730b461582594c2470492021238fc4151031159601b803d0a6619542b246f3807600f438f86f2962f169c2af48a7807600f440086f48fc31f8c3f08037007206540f28cbb114d2c2601b803d0072139491f8f8b20fe0cb41ee9579005200b4c46928095f700dc01e910495f31ff437a4aef83064f1a576c3ef293901160be821b0089180e36e855d1a41005e00b8602898b005c26243f1802e0fc250cc01714312b9e00b98fc958b005cbd44ac1802e59fa55cc0172ca92ac600b98da952b005ca4f4a93802e621a548c01731512a3e00b9848951b005cc3c4a87802e517a542c0172e9d29f600b978894ef005c92d4a75802e5ff2539c0172f6529c600b97b694d3005cab34a67802e4bda532c0172ad5298600b96a694ab005cb574a4b802e5aaa522c0172ac91e8600b87a0947f005ca954a39802e506a519c0172831262e00b898a945f005ca694a2d802e495a515c017297d16fe00b85be9447005c8cf4a1f802e411a50ec017236d133e00b84ce942f005c50f4a13802e4e3a4c3c017130d284600b9356941b005c9804a07802e4bca502c0172611280600b922e93ef005c94c49f3802e4a22019c0170065021600b808493e320ac41481ae93df085c4f796a30302093cb94807d00f603f431294712a6a1f6c4ef872b31021f643ac89f1056e0db499384be93e300c4b7484e70cca501a4f7c9ef042e27c4222824f264e12ec25e94710f661b3cad597ef090527c64f78101020a03f410b948113be27c425f84bb2dba1144928836d25525f4c93649f1842e52044ef884493df085c4f6d28b049e092c316881493d701ac12549e785820b348dc49df8f5e5ee24edc7fd250d274e00b87f3076e0ed417c945e937b0ae4a1d82d9103126ce3fa87f1302d26a61238eda934b05a40a148a592e216d445248cf88e250423bfc79f119d184e3bf861280ef0e8403b49a388ca63c24ccc03b31b9260635293ae92b3200475144619056509a069c49d01a50f1e23083c68abb194c2ae439790820e5a4a7c0fd2f7524fe29c8722926b122cb7a401b8a4a006a499c2bf2d0524be08094fc925b12b482d49218cea5cc248dc6653131245607398a091f316d4c8148f1842a55ba470c183030a2062467c7752a9522fe40e9446917700f448c48b9802e14b4171938e91670f74ac148af859a284a452c2132a35225619296be801f08340b2810b0bea003cae4488fb2921a343448b3889e313c4239847116f1102e209840b02425c2a443c0172fb64b7a440d2b300c521c60f68fb690c716d430c85dc90bb2924513885110a62904bf78a3a825f0b049e8812e9037015c02985bd0c0d1f569bf85952daa53923a1d32f268e1e1c29c87b10dce1b94000967309a6165cbe695752bde0e1cb12472f802e4cbc9a382e30f6214e475385932d4a03fc94487f50c463d443004715a65e4d1c17187870f6214e4be885770206134c00092fb26420e42380c3a70fb91bfe3c389a08dfb1cbc38a46bf8b060e5cbf0867d16d11ab636e8647160d192607f93e901ba14e41aa429f809a218c14f459b83d60512278d4af1575003e4438915018e003c27845878216588a261c4c30a1e135a290c2e906ee2604467831488df16d442e4349802e204440a82e528250d062db95eb312a177214ac0d90f7e12a49f54275802e1efc280871b30da1d0c15693010b7e054c303426f8d361a845ac41b1868a0d0c8e440db9fda3f8c1a08ffa805f00ac01781b281871e5417d80b3066d01d69b881b280e72dc4594848f165d01c60be989c808b100cc4e404384425d72020c5a70b46316a01fc017010a06c41718812806b1e0c39a86fc803b005c029881a803717ecac6802f0a0d00663a887610675005e00c801d04ea166c6ea8017110229144ef89f7074a122c00d841526a61f5200dc0170b36277c00e8dd513ee09d452288810032010402183e708be3b4c48493512dca1f5200bc0171409006600b8a05003a011400c942914550066021804500321c0c515401993a61484234801d1baa005c021804514561c043c18729069228e200bc275148a00746ea801d0082010c92884750b36030c00b84ad1096277c44a89d2802f030c039801902b2007403880410086494412580170b36036c03a801b056611d401f89df13a626a44fb89bd06ee28e403380351466029c14d8ef51e7607cc78d40c3803a166c020804324a211d4538807300e2005c98380db049649f44ef89a9137a28440618fc9008200fc77b81cb1f3d032e1748467062a18cc769401d819628fc00e8a0d0c92274c2cd89df13d611bc324826f0e3a1bfc2cd807100ea0a541cc888f0196006c021888106ee28ac38f8271146646543da9777109a11fc25382b284df00744f58295019628fc506864913a611bc13785868c93166c0388075052a0e6406586bf09025dc203bc7ff08ca609200ec8711422192435689d300e20a542cd80750d5a0e5403b8871111e005c06f801d008a0ba4a05850500be22bc45988a5116b16348f548b3807e010c77e8fdd061a3faa457c7810a6227ac14a80cb0b46155454a8a8f103a1ffc23797ed1069229614a889586ee) (ReplayFast.packedGroup 6 0xee25d2c265056d2df65be81411749314e09f894303d607cc7e24c418d6a1ae48774c39832a2cc260ccaa516692e864208ba317412eae2d98c1897530a6c2904ba197422ea25d3cb030d222c1a5d1cba70cfe1a145d14ba7975619ec5d34c1fa25a1b348784c19832a5b6cc1a4c118ce61894aa14ac58b4e2b12607cc630cf631aa546d707151930360df81b9205d302e07f8084977704945dd4c09959a2a84c118b2e959b3024566819318c930260c88199160d2d6e57c8b5b16e2344c3498d2297d355b4117822901fa02121dcc02707712f9e02a82d9010922be0b988ae97c31754aa04bdf8f5248ea5e0c261051d0e5e3528396977750240d947998f3e1e743cc8bde9767140427a93e297431a445d24b9dac2e2e6611b846e97032e0433f868518112e06607869118152da660c8c110cf630325adcb5b2fce2d8a5adc69916b5032e1bb80ca96c32a7c34c86a115e9280e348869515e5256e4ad8f4322c2075c817495b940607344ad4b5997ce168c5ee4afd8b4e168457e4b2b961e2ba42d18af692ab126455746338c662552562c5a3174101ce039849515892c7618886ed171d2c5e2f695b88083010462a85a518a52a9e58e8b8103262a9a57dcafb0f9e1f2c8984afba2161f248874a1588ce2852562cac518812be657c868d0d0e1a046854af995f22da433d8b6095f31a1433f8b58958b12346374a99afbe204254aca9518de31042458be8952b2a545e0849918452a56249848f17752a2e35a86b922c9298e249848b09222caa528d619056528f69f7878b104a20542e385d30ff655e4518c2610e0528a639492ea8e3f1c7438f4a21972e2e747428b988ac7158c34686890d0a2d3a4c0d3b51301286e50d86cb0d9a485a50dd1730d8e45c21cbc3970cfe1a345a8412f8a1e04ba4ced64b2c9e06ca4c0c99d1302348a50ac2eb0f021d3a22cc75908b120fe1d48477107d1d0e31286d08e5f1cbc3a19820941f469c8f983c120d1282e31f81ac940763d483449e9a2da4aa46e549dd87560a2a4e8c427102526ee2538848934f151c562498580f210c242fc7a510bd258608b81ac92bf294454c85a71515256e81781d11e19254e0eb8f3e925724ac15944d989b2189c2ef492b85ae393a494c82125c11c9e954872724d9249e16f82e507c52496342867f1a111c9e393980091db612c2ee48df85ee5a7a45ec3d92b61003607588e311be22f471e8985001a031246dc00b07be0eac15948d5806e03c499b48ab80965b5c28993aa914f1c04ad846ad8c9a1b7466c854b0d5a198430145af8f9e03e42d747e1983e2ed42478bbc8f1b32041bb8bc480170e9c1ef4003858253fc44280c500160034001477985b60f7a3a6c72910251bd639888da8a8b251c96c44ff85a65de2158c8250f5a1e143b642af832a2bfa128c7b72f364bf415782510b7e1514a0742518f6e5e6c54a40d58cfa1a0433f86a5276a2d5c5318be1095e055c12882b10f72521c27f8a7d01aa6022379c47512a519be29c957501fe49e42cb46359042256a2b0c561230607248b14561837a06ec906455f940a13421e2c037007600f401c90431e0a15c481f41e7831e61720efc1df146228840f38a150abe15843798a3d0cde28dc33b9329104a00f40008a0b0b6a18647ef83c50ff643dc1e588ed145227a431a8779114d19be3798a3d104a15840f38a1514421bd433b8a0b0cde249447583c588be00f4000803b007216d47ef87fb082a0f2c1ce83c513d11bd63a2883b14521e444ee8a0a8de7288449586f314411586510856113751bce993878c8ac35fbc51b9399141627742b0455f94621f84326855f0ac34fbc514455f8c9a5fbc51b8037007600f43b786f312be258449488d5107220f43c9879108be274450583170b4e1d342b041e79442157c0f386f5141619349cc87e1947a197c4d346f58c9a193c50d85b70d06491450741e7945200ec01e88ab14161de44ee8a37124e28f4bf787852652117c0f386f5114e27a496d955d134e286c3f08a0283cf117c4af88a9125219ec0f38a1a924f1de457c895f10a224a45218afb124d277637995470cdd22ae4ee88ab273228f24eec677137728f4455c85110aa290c9938a368abf28844558a3d0abe290c3418927a4fa283a2afc55f2fde214c51b466f806e00f458b455f8cda19ec50d41e78c9a00dc01e80390cde282c4d381e70d9a157a455ca21124e22aa495c855146d249e42a98b7146d22ae510878d90a2290a0efcbb303be30e22b2c61d21ed077e01b803b0072269c32c81df145232ec3c68a0b0efa15944958927115623544c881e527e2063c0c9819513d226ec50183a92ea25c544e889dd05d20c5a3c6c9a703be28a465d86590f1915963be85649977269c22f847108d611cc4f48a0313a2254e143924105f21e3cba2975083bf196401b80390eee1ff457c895f12a622a4494898f0aca276cc7c93f1141611ac4e889e90c4a19c45019751031e077c11886da95f300ec01e877715f11e36338878c98af1cd4a294c39943618945d98a3124be19942db94072596554c4d38a0f142a13bc61c8a3718ae4bd45054c578cc2168c9124c398c4a1994a03925f2596554c50a8a0f264e1a6c5214c1b812206aa1a0c66506812c2616e8430868318941a092628f1b00f43c684e51612481a603c4ad10952ece5188a3d1766))) (q (ReplayFast.packedGroup 6 0x20a4413893881ab1a949d880dd0fe612244b18829104e1fc43b4875d11ba055c98281870c0e180416b85251582284cc8680fd1cf20dbc15a8d8d068a1c1406a8d2481bb0374540821902b2037454082151bfa086410e8eb71052209c3b3931d15de2efc6108c3d032a2b22610c82709162f525dfcaef1bb220a441387f11056309460783f307da60cc731943b1d252bbe414882b0cfe2bbc6108499177d2bbe247849317712a0606e88290ece1d74415859915de084c10d8dfd1d6e2a0467c867f186e123c62c4cf99052209c4158cf9055e3172592c67d0d1232ba577c7670eba16640ac4a818cfa1a2453ec827105232ba4f3c8511fa905663528d7d2761037641488270fe21d9c3ae86a515f203743008dd9031205642cc8d8d072e083449c41598d4a107206ec829104e2be43b3875d02f60564013811d1bfa279c07e80dd0b2628f62fd86b11dc1279e41488270ece1d7435285991b1a0e5c10389398d7e2d5a48cc6b50d723892461c3d300c5225e7a581c521e120de1ea87fa808b086c022882b104e12ea3c5d14b0586457a383c3bf07864682375c173259d163616897a28a8b0b24a7b44eb86b2135e16a82b289ab599c20d44c384d60744383429d83820714781426b9e720a72102d09321d607cc7e041df83be08140f782011f55077e16781ed03d63ec2001c343000506660f88064801f163400740b195962a6c0cc8ad880cb019410384ea80cb225c7dd4013964a2fe411a8aba80134cac00986730011017e10e94a08013004c00486d08027002440a8811030e358c6aa82550162211403e87af0f6a077c9ed4009802600240c4805f1a8e61c493e88450f5e17549628f7f020203f46a2806504c33bdc7cf81bf1f7902c640a881105ca061c12a884500fa1d443d787b50e7e350441d40138a8a004a02fc6cf30e1004e1278d47017e539c42287510ec21d7c3d787b51076537c058892f29fa0284009881104c2650a009c8450ea220e441d94fd00d201ec3ad875f104a004c2e9880f00bd02c642287af29ce1d4441c94df24fa351c0588009102a004c2ea8f7f0ba604046a2806504d50dc601c80ed037e441c87d91090aae0b0c48c426b84d641548298f070b0a17d42ab84d484d703b41358f6704fb14442c2800e84d706fc88391090a2e33aa097cf61209a06fc88040b1816261c433994fd150102c66978105020201ec03e80bf01622054408812f106e19cc42287af0f6a1cfc130cd4103bf1be46a4412f80d201f440a8811143201e403d882510724fbc3a88793109a59143fd953f2a76353a058d87100260414080807900d201ec00488250d9e20dc6a3927d108a1d843af875b0f5e1ed405085d50ba6171c3fd84d114aa29f47798431328628f438184792c9a351408f80651e3a40240df908e80cb1f3c6408c910b4232d2004c8250012062400980650dc61e2c3a293ef0baa1b3c12782551a8e4b1493e884500f601a408080fd0ec21d7c3da80a10cda174c2e387031a821fec26897eb04c25f6451e8ba500660c24084811f01fa04040588f6923ca47ac82b8feb06e242f2058c0fd020203944f380b1009609ac13e816903be04bc77e8fa5037e3f0a097c10101ca130c26b81bf1eba3e240978f8c89af420483e812f2091130e89290fd025e44a213ecf711fde48048ff837120c509ae56d8ad90cfa2b52058d0dd2182404486c8f23212a013c287816f037e57ca032c00903122094c3886cf264e2114a0587510eb620ec12782552fb201ecca18ef310260f2ca80405f8b8e3532009c52524fa21143da94e28013002440880130e52204402b8527102a2864412927d109201940228fda802720442938815264e502c9ed40099ac6354c697881510223594172818707ae10c400496432592004c4c188488027104c2598673049d00266b38479102a061c40882e507ae10c425883e904d620945778d65106e355437587290df209f415a8d410d4a61ccbec81af10924a2c05880e501fa017c00490852092415c7d29081202214642f6858d058205ac00940098012488c7c8900321be0dc62878cea801305c428c93bd127224f446184d7098600248e691eb0582584a02fd22100be449486c8fff06e241f26b3c81507ae061c40882e51a9e21226b2c83927de20f43c983d72a89358e0808815030e204494594a52fb25fccad24d539aa6355640a81052516539c99394fa9aa715146a4c815030e20444128d47108a1d443b087af0f6a20e441d833704aa3524ca195a51a820f2c3ad8ec299d716346754d4f8862129c23e4d4d8ff613441e58a7d1de50dc60b883709a9351c4a3e847c9a8f53c41274d4596562bf45694d41a49a093c0c3870307ae5f64ad24d3d9a7a59dc56f4d3d95b62b7c3c2932907963f7c96d8d3995ae19ec56c4d378cfe2c02697c9471075348e26d80329a432b7c55bcadb10aa2b8255aca070af52ace55a8ab70cf62aca685c1b331ca00ca684c3cf252133f630e86d899ef4eac0a14cf3989e25e46194cef940e4bb23c7c6e30f1e1db22f7c16b0bde1842675c0e7001d022e28e808a99b705c40ba81772055335659d8b450d222cf2668c31b06520d7a667c097013a0dba453d705114e515a65fcfbd21ca07cc8474cbb805a009c1834c658cd24e32631d01d21d6072c798452f8fda14ba62ad17520f206dc89143b98052) (q (ReplayFast.packedGroup 6 0x3d240df851e860b0c1406f4d8d9b1a3e9a2bbc7530ec615da4eec9dd07c137be56c8ad50d1e2b5a691ca071a4610124eec9dd07cd37b60e88f6a9bd711142414de98dba15fc5834c8d8aba44bc90881c51f2527565548377155d146e3e0839309a2146c646920f13aa29542784347868e46d2301c377155115762ae86030cc2196466c4de185ee2ae26edc2f714012d4e0e090f29697070c8774115822a60ba197c3e107ce1fdc1974b47968e2d2c2d18b5280070fbc001435786ae0e626ecc3ab07c5375e62990969bab05fc0ae4d6783ee359a6b8c3291ae136864fc902503723c4a261c17f1b410a7681881d71e9109ae261826b053a5f0c80a4dd39122405a6e8cf2d0396406245dcf451e8e3cfc79e82cd1175372659682351895371e78a8f7d039641c26e2c1cd03a23c3a6e1c7510ec21d6cbf583369b83074c0de8f2e9b7b018c1e98d949b770b8c6054db783a23cda6dacf4d038a43ca6d9cf270396404a6d8cf4903b2461a5d5cc7b194a312c5d58c98840342ac8ba820121e506c60d880da9b5b3c3c0e990869b57118c2388c4e99d702cc05a969089cf209c25984ad09cd146e28d90571fd63da48f58ceb217936a63a987650675369e2db96fd26e26162461c8c3278d337618e832b0ed9334e6698cfb19a6168c66e4da58ea61d9419c4da3830a046ca7680629b43209cb304d9fad2202e26ced06b036e44626cdc757288135f63a89802986f28146be4c039b36300c61b8f0303ba40d26cdcd9b03a207340ea8f129b375d9c0e781d31e1530de0ed975b1e99300e7a0975b20592cae8b5903703ae3d3a57ecc3718052b963e08b2b15fa169457245258a4a14226cbc1bf1e9136560c293c69b270244b1e4d918f2a15f26c6c1cb039e3bfa6b4c4951ad135f6c738032878346548e983c1209d0cbe197968899371d5cbcc4c8da0d6482490990cb1fe63ddc28a8cea89cf17246be84e68abf326c646868f194d10162af803287871014813902b077a40b21dfc3bf078641ac1e091a8877f0f0c1df83bd20812e7e3b88775173d358e64185a7196d0f0e8d19063078647d26a6d67129de358a62ecc5d1b19300e6a6900702d240aa5a5cb47169530063e08c030b4a300262ec0f518b9363662e80f901e23d226c5d151041e4272591cb2306ee2c7a6c4c1f103ee42626c2c1f7219535fe6bf91f921a60fbc8e24d7f9afe43041f590b49aff0fb41f991b896df0fb41f991ba96c70fb41f99144840b2d2c5b78b6283bf08140ef4b6f8caa2dba61ecc3d1f9d193e327865b16cd35f63738ed69af712c46bc96e32be135e607d808f13ce536a6bac1fb1f5135ce3dd8d558b3215062ca85410a0d0b3e01e80f71aa9077e16781df1f76082c8464d6b87d6426a6b3c1f1211d30de0b68c369acb0b1c166913a966b03e459a451fa06217548c3451b8a3e146a5e0cbc1051e358e37487fa8a3f145c28f91e89aab145c9dc4d53846e131c9534d4f80aa0b540424405880a0efc1e0913c852f336c14b4d4d82de05b40b2909e95db2bb482b4c0b80a2302a6a4c0e501d201440424d4780aa021228dd1ef0a364792102c1df040a07e40fa8fa880bf12c4424927d00bd350694a96b7096d2bb68ea90bd15da46ca692c2db05c20f9a68ad5332fe133e67b687c91ed1317662e80ef01ee3da262ecf3d01e6454a62cca0d24b903a60748c5d18b12d1e2d385a5168d317607980ed1de131667a480e71f9d03a607780f701d23bf213cc27907c5165e8e18596987b08348534c3782e6059c8054c2580a203ec0424c21a0ba1f2482b4c0f965a123c5a24be385b60b841f14b9b909e29225c3c85518f61954652452b8a56131c11b87290a092e163e08b8694fb29f4513478d8f1a2e125cbd031202207cc7d249e1958a2e6c2d28b9693ab27841bb89d497b32cfc42a8b4297af1f045dfc5ad12952e1e907885512712e062d18c8a96d351741bc4b598f822f5c5ac8bd8966b03ac7e74aef95de2e142d18b8695df1f041bb878d0b462f1a291c0570a460212564cfc3158307cc84a4a81974a49b41f249cf80aa273a53ec855148128f6085814693cf539c06f49cf94aa00cc12e83e48267013c0994939971a0ddc5e6415d823a057248cc363096d23763e78f9489eb1f3c84442af89120fac1b48bb482b31f845ea405980b224620a8c6850cf62c2a06ecb8116d1016635a805881ab1fc40bd81890c01016641488250d4a037402c86850cfe056406a815702a1056641488270ece1d744158b5b1302317c98e859917c608746d940d580b2037441487f10ece1d7441286a50c0e180406a859913cd0356292818910521fcc41286a501aa0546428907a81ab087407e88dd13ee4c1202cc0dd1052209c3f987670eba20ac06a8c0f18d61a0433e8b3518ba055c2c9859900b213d4206841301fa273a06ac8270d4a035475b805902a2056410b8dfd14fa19f415741519052209c38240599052209c3b3875d0d4a164c2cc821d01fa2be451e87f100b1035606e88270fe61d9c3ae8755091203542c9859901fa24e498e8219081a104c0c382d713ee2b044f981510a4613d47708ee704ba3b1c92694c11c8e1bb468a49398ece1d7406a859901fa164c24480dd1052209c3f98af909ea24e42068413139f061c4fb493981fa1a944e740d59052209c35280d502b21c1634098ca82b3) (ReplayFast.packedGroup 6 0x2884b8d8c5c869720e45c38ab71c4a06c635a8a8880ef21240978df903624d9c93e93c9108a1d6c413862510921224130864d0b8e1fec22781af281a39b455b824f17b201dc61e8dc51b0901de5ec824f008230045ac87c508c601dc474975e84c321143af875110924dac41c81af049e111469041b1825e212411184ad2fb221143ad8827024a37e4312927d0f821d7c3b08751281614949b381b10b8e174c3fd964d07722eec381940d1cda5d141c98261082a203c1e3851a84c312b45f983c115c906c6bec8625108a1d7c3b0875126ce49f4424940b26d61722097c62524fa18a4422875b0ebe1d44424848926ce502c41384e70c9a171c2e9864b0ff60e740d883bb2a66508c1d586792a4224ac004883b2fe65fc422f83cb025e02fc1a58260836306c441388450eb6139c2e387fb0ebe192c2e986270c4a1d44424940b0f8219e441d844108fa5fc41fd881309860c8c38192e6898721143ad84e70b8e18943af864b0cf20024261864d24fa38d45a387cf1ace5d920d8c849095a209c422875b09ce171c3fd97d9077218a4a90875f0c961934312927d0ea2502c2928679001220ec11389e72c8a03fc57e8def0a3e168c0d844e78c4a21143af87610ea24d9c424940b139a20e427385e10b762a0c5cf8b87169a2a8cc1887c129be3dfcca18ac895072a0c4228751107227343128b9f849e2d365a68ab6950718a442484e70bc216eca9188450ea22734312876126ce49f4a0597d90b911be654180848b9312b441c84811a4220e42568481170e07a43e0821d29be3dfc19c8ac900f603945cf880f05723512273c8450c521d6c41385c910f6139ca9994232a42345431288450ea220e44e68b8707560eb43e086270c521d6c3af876126ce2124a0588270df23484551c7c1043a537c7bf80a1159201a461b99428df3508cbf583cb09060cdc4098dbb29be089a273c8450eb6139c413887b0ea220e44e6862524fa21245c386f9174a2f146018ae5154644ba5e2c625049d2e9624086f98882093c69044e7908a1d6c413887b0ea220e44e686270c4a18a43b0936724fa2124a0597d9095a139ca9083b9226e1ce437c880f174a12b4240960f173e32341df8346973f2e7c25684890b462f1272dd423035d395e22781ae9ac7119c2358b9287ab1ce438183d528052f161b88d6315da2f1403b8bf09ca329541f24e4f9e4607cc77e4e4d8f921f3c8ee42cf80024ee4167850f1da139265e4867b179539162278c1a97e70efc5fa8e4517e5370e3b08751066e370cb264e4796ee2e4c5bf807716f139163418bf89c830ed40194e1f80f610c263fce1f22e131d6ae1874f0a62322262ecc7918fe2f1463a8c049757312433d8c4694f32eac5e682ef189527e63e48a789123076c35681c321d112863ca83210ed9066e448819a847708ec25048bb93f20b140de81d31e0106c662e81b10c9a174c28f87cf112240a445d81bf21c936463ca8d91159f174c2bd4aa398122154551976f159d38fe0ec81db1e5d38ee0df81c303823dea705c795067137a6c5294e497031d44c2b4aed989e21546254ac195da2e040f68ac097033f0c0f58fb495132e0463d4a799fa643d40ff90ac8cab2934544865514f100fe08192e300da00fa6dac03f00da0e62559cab31b690f060208c010f9e118c1e04dd786b649ea6dacda11b6e3d240ee916495671f3c6f6499f933e2aca6d0cdb71b6a45a26a2ce0b23d933e69e383cf00c5334e081803e997f27845ec4c21837206f47c948dd99f21f2c46e4b878aba37a25a6c55d058913d661087cb09e92d2e0b38ddc96930f644094ac9970e2d32562c185104e21143ad88c293c3193c4f08ac516922b224cfc99f169640c2629c3272e812e1e3e78b8695df1f0437286e3323a23924cfc99f156527863e7864e878f01046008cd315de0f1c4f04b878f9247c25a6d1ed0f9648a25a4c1ed03d61f3c7da4ac58f9e2bb2327ccbf158a07b40f58fac840b08143278b4d0ca22d22562cfc903fe42724a1c0ff007d06c67e389430f9e06c24a1c7cf0a3d06c64cf81b12061180e301894286971e645ac8041086e242496b87cf069528865628a2095db429c7e781ff21dd180e2ae860315650b166d082c4956744bc84381b7230d267e0e781bd2041250e5ec8de910e3375c62988711285180e3e78fc686e32e1c6b1412f95fa539c09782618a3e0d1a097c5250f820e4c6a28aef112209840978f3d06e240a21a3c7c129ce0e4c0f48ab30c062bb20d8c9f91695036e0d880db068e478a472c8e5133e1f2c73b4e39af4a120a2d1c5a30b4e322a71ac51f1bdd1b768438f93037e44ba2bfc55d0afd1ab60e781d5037a406a1e8c3d1280515fe36e857f0d5938ce389840e9c631b7c45f4e25a30e421c0e58f929c4342ac1058fd09c3f3e040e590749bdb387c71081d51bd9388679e81dd22ad387e8ed914f03a63d8a6fdce1f1bf63c1c0e8904e9c3f453c79e81d7205135fe6bf8c2a9c3b07ec0fb8fb89c235bf49784e0ba1c2480c8e79005000705a40014dfb839607347b14df98442589a4f3c9e7044d34863e08c031a41370629f80a09b6f36dc6e08f7b037244726e9c1c903ba3ca26dbc1bb03aa36da6e3d26d174a0f8a595cdc7165522466e9889103723c1a45ac8b51fd5147e28f8df71e1e06e48104df7836e072c799451fa1de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144c2f74709813e1c22391c7b10e4513662dc84d897031e144d0459b82ce166a137c69504dd2cd60b29514947b059451e473981ea2cd2158c6e50561137629d84dc85071ce41414b598102579a5a9c1f103fa37d232acdb90caa38b25a6d0b11e412d1e0fb81fb1f6d2c960f881fb1f892c6e6b48c348e0b5f841cb8704821b51e4c4e40d3821a034c2488c50894358e42504afd845a5c7c08e803295eb32e4572cc8b0d2a3292564c0f501ee47b2560c0fd04a92ace16f82669513420c544912a95471f042d5885312712a260df8f8e95071b742c484c294f333844278ce2946320aca304a219e3207648034a03905611241f887fa93f33bc40ec8f9c93c32c944f0499b933627e457f867f15e927e633e868916152786c328c9493372c4c57b8695160d250e1f683eb216d24ee56c865115c1230ebc9918f0c8d128625092729177249469448918a725a423e4c7c910aa214c58d47c99626213c58847c597422e8c5d7476f9aca44e4164914c8e071c0c5018af50d362c02381cb0516161a3c57f46f9a9b657c4b2d96250a7251a22b5c4d300020d9c1b0856a8d871b9c37287630eb662ca356cce319b21a4466b4655839e06dc702438595b21a4456b4107820e1be21c1c385070602120a8c655162605445824655974e054469b45c98b921954356903503764092356c6ad0392405232ac5c9112207345a945c98b9240b4356906e8b9322448b481b722390de600683788b47168c0dd81d51c09168e75781bd1be10b1616288bb0b463ca40ec90148b47071c0e18f028a3f147c6d890308aeb2b8c4298ada8a3f36b40e581cf1f250a0e141950c8a371dbc3ba8b8e89cf277414844c39f4e3bfc0df8fc4880b070c71f43d58052098c7ab43c7878e07c40fb9096878f43cc10190aa87733ca41018f18869706440c98c68807f49f401f412f822e06ca020c117292d00fe02087c126ce0d2c09781850c4e00fa097c0410baa04ba1b8c46904a504be020812f06960ee4b8288450ea220e41e3875b0ebe212441385d70b9618949b58b810ff62f6472b8ac106e221c21a5c0410baa01041a5812f2e0a21143a888270eb636f441d83d51af21d7c312936b02362f64a4b89e087ab061449d8cf931750d2e02085d5008204bc1a588450eb61d7c0c28404869721143af864707aa01043ad8827069637ba202d2970b964dac72d43d5978a04be02087c1025e4d9c8b78185007e4d9c1c988450eb61d843a888271b7a368c19d43bf80a2250a097c0410baa0104bec8115109212b4422875f025e35e427382270122045c28f412f825e21143a88839109212b4bec875b0ebe4d9c02088270236172c9b587fb077e35f428d8ded1bdd0efe1e98dc308fd0d2e0c288c3156504be4228041158a35f43ad87512816209c09787c10bae172c31287fb07aa650c7bf412f908a01043ad8185104e33e44094041808205fc4138849108a548c3ad951e808304bc3e080410b924d9c69f84052be2040c2d196d90732349417182e109861f2461e8b971b0a0efc0e68aba825f01043e085c9025e01041a586550aea1f042e493671a7e20ec2028bd88cab17243e08041025e21143af875100820d2c2e481031c32314c41d86418cf2180e2db864a825f040c097434b908a1d6c3af927d008235e442485c90b461014a0588270c825ccc294860306964dc472b887a86971f04560834b101e1952301c5a3080a180a32ad39d13351906422875110721d7c93e80411af2172408185a3080a180c70c86d710e22b0432380650d8618a4313865519a5180e422875110721b5c5ec45c9904e01042028849108a1d6c2e486030b8e049472287fa8c0721143af85c90b8e192c93e80411af2168c4f084050c05172631285c88c072ce459e868f167517262e488450ea220e43ad927d008235e42d18405104e32fc04893712e451726422875110721d6c3af927d008235e42d18405104e4dac30180912e45168e020810103121014125412fa6ce04ba2afc48309020cb41f1451b8dae2e12202c51b29ce010493e95cd044e21143ad8849095a1014413809126e25dfa202d7d90082502c41387c1109249f442286271af212b429287510ebe1d6c28d8227012204942af8e190ba6171caea989f00f610142688a551de628c439f455f908a1d6c413927d008235e428d8227024a0244424875f095a147e9b581b28a370104273c62529b9130e70e9772878f375c9af927a8783190424043b983125ca21a5c9f90f923622130cdd1037206dc784419b80ee1f3c0cd412f8c5a18ac6da407780ee40846fb90ee80ef01dc6fb81b91e1d01de6cb9030808321146f48625108a1d6c4249367025e01dc02082610b8e54cca1184b6868f2e5c61e81cb1c9d010603b88450eb6209c09781250c4a49f43af87512816149442484ad042e010441d83470b6e068c6c0936b0756174c53e8d0a868f19e46904041909212b4bec8077108a1d6c413812f024a189c3af940b0f8201042db940d1b024dac6f58dc30796174ca14899a8083117c0978849042e12b4bec8077077621143ad8827024a37e40c7862524fa1d449b3940b036600a4495834b0b8e174c33c87fb2fd61c0cbf9839d0796204c38e8041068e1e6453c855f17561b7c3b78c5d18ea0bbc7244041909212b493e940b26ce12240208ae516b21f1421c890926a2) (q (ReplayFast.packedGroup 6 0xa6600a82990f410cb6240862701220c8419683311b960d9433c94f9036602d42af802117890d966ea80910ba6171c414819f0cd618fcaea96092cb61db411684b92f0e0d943dc96fb0a4a342a132c2651255304e63889db27e2304a3e2cc6118b631ba0ccd71f0b6e28744148199045102569b88e1901720254301440d881a203cab187db1c6a1f12687c7f91bb51f16206880f2ac61f149d44a1d8fee1e84bda4199833254823e2c7db1cb91036206821d042e558c3e284ad1a1e10343e28f7f00d25374256821b042e087468e86c32d922efc4159491107620e46ca84410b8e287268ec40d042e1f142568e4e8f8b558c2068217043a1f149938d0f8a8231a45d0c60313012b3eab98787159d1f1671a8f7f00d201ec206821b042e1f1468e93a90333180c0cc8d808f8b3dfc20682170972204c72489812e0e4c7495598388d5b1ab405387c4800703ac00142a9855258fa206cf7f2ac601a407e8ba1264e150472d95631efe03f45d08541264e0394034807b29ba07a43ed8e2118d206d43958525130216dc301940d0c86068c72289710f4200c4206989f1c3a29546d68e2497433dfc07e807d1a1e2e844238d7297433dfc07e8d0f2d921b0c034807b00fa06245d0882b1cc22efc41d883908925402730c82b1cc12e867bf80fd1a1e5b24b8386c31cc6399401798b10f6e2e842cc4e65a45a2efa731d85d275139865f48ded2a41397e6258cb909262f32687c8491a1d033696980cc9cbb50345df4d0f9302343ca068bd69cb729a44c04e57836232d2727c9811c9360dc5df4cd78eae335a698c75d0ece166262dc69b18b5343e6988d0f0d3633fa722c1a3033e2ae42e98d0a9c7f445c83481bf1ee938d601f8cb49c4b2a549fb91bd23ae47cc86380031fe13886ac8932c9c3b120c24095ab075a370a5a9c4f516a6237270dd0e9040642826fccd0321d6083c8464d5b9ab61e143c983929bdf06c46f74df7aa62605a6f7cc910b4232026f6d479075e376e51c845c9b4b61fc2ee48379b4a20dc199428985ba0a22390cf0b0e423d5266ec6b10d721ad48c244e785be139a12fc25f325d2e0e3658cdc8b2f1ec439585968a8315045c196ca8a831ec42cc96cb0e5615026e0c3011b8110361d8840c8d7b1af4c7d4d1386a612f2681c2030412428a66ec6c721dd2eb641485431bb6359a344c68919461a0c64a49a587da2692097c091025d2e0e293859496e3158c6898b710d3a340a588cb11175a11cc2358b82975b2eb42338c6c83e707cc71097ce98e71cc427b940498e31ddcbe54b2f9e82071c8744b1196225a74556407380e631bc597849b184505de0b58177213d30760b9816721852fbe66e962495671fcc206448f891e2aca598cc7317de11ac60e4ab3986231c45b9448f9862123c598458195661602598c49b166103760b490a880b7016c06e4de1a40a074c8b04dd18d0a64e25bcd4b3296a2de26bcc85317f535d66ba8d789b770c3489e4db5874e109cc08946e9b67327c4298ca281bb20f406e4db1996e2b6c2398b8c9b5b32dc56d8d9788e22fe26c6c8290a8637846b342fd85fa62fa06ecd6901ba362664c8cb90d36549c6454d85a6e231ea6b4c6ab32292f162178bc49ac713c45708b9308da2ff2234c4691ac62dfc2398c4e88d32b2c554846915c12e8e57388108d131a243428c86924b0bdc01948bba9c2205a441c8292649037606e8bbe8e2b523c9ec40dda75224946bc8715110622ec4c08af910560544238847301ba2e8cba882f90f120674ba2827b150d1c5644187151301249668a8d75106622ea441d3a91ad2220c6c28d789177249445d8d189b0b32b4650869110ad220e9d48d69110522ee33d88ba9aeb1af436291669107220c6564d69a75235a44288c509ad335a46ba8d79a42a1b2c8b44d7588d621445714d698ca221446574a8da3862a3268acd1515b5359e3c493029acb589405d80950b31356633c8d3f2c4a3a9a6a2ce2d0372358213cc3ab04f134fe33c85d32f9934de6d990aa9a4331340ca8caa9a2b329432c8cb699f336347e84bafa0f2448c0df8f848ab7338c0538bae86bb1ae41ae45558002156c2aa8d5884031ebcb8841f599f208020f9cd1503ea07cc7fd4d15a1ae07e47db4cf999f207d40f5912299f3425c0f790d68b3b1ec42ce42a186d21ecc15682a127a533861df87d899b33b8c3668e2a99af1d7c3e94cbf871a121a5ddc3b7088e2a1a4dccbbb13713236506859883bf077c4df4c7587120e2c042438f89060e361c6838f01092d565aa86810d1633d25aacb650cfa2d52634c7570ebe1f6262ec851192530de39a9136980308b4222822697e71c8c3ab895c978b10b404244e9868a13a25ddc85113692eae014981a974f0bbc3a74355a31e0d525d2d60319712e863b397c486bb1ad48c3435386a60d743b64b47968e5d625cfc2071f991f8688f8f81037e41d20acc7e12d2a05625abc517133129d671e89148333152453a4065833201940fb8d7496272c4c59f4b53837e2bea589c8531689166e088859a95ef2d4c6f282091c352a7654e8aff0d1a2bda583c11d292d29e653c885310aa339235fc6bf16261a6458346bf8d021a3458543978d7e5f841cb8b5693a71fdc4e9440b8ff2102a2f7d7572ebd0d5e16a8356852f05b414b4199831e0662022c403008915160b785448a27) (ReplayFast.packedGroup 6 0x224426984db24f20004423821d04461b4c43d85d714aa23ea173c43705320b9c196c32d01b25b2411e89a90a82226463a432d847a26a43128be52a922b9c5e142e79006332c4018c511006215c196843705ce0a62206cbc510290b9e3b8925f186a328c65783a5101a06542d9840d17fe159c5ea9743190a60d44a4894d10d2184c9a893551c1a1ff421e943f172a330417387470912514c38596e10e3a13146634567a4be32bc0ca86590ee20bbc3cf848b26b2159c3fe874f19824c6c642463385d618cc18a493182fa54821fcc3a5287e4dec1fc4803886e10a621482988e1b1a4464f44c585261c32196c32d10063142196c43705321bd421484c501b2292419644c58dea10a42358ccb17aa331c3b882ef0f3e1b8492f8caf0e9e10ae3cc8c848853213c64f925f09890cb631298bb2a922044214842b142e1cdc19646f58f6e5e6c31298bb0dea552450b4531900a20246634437886e4c9c298492d999a21de656869119412196651868f19291fb63488695190d1f8e644869b192d18e63f387e50fd2184c31c45318a620a623d1c73528c914c65b485311262328a298cb690a62321c34a8c968a631a6c29847998c4a4f82298c691191110de4b184370a6224b46504531989e328466494e728165f643cc9371104633146498bd31866320c37082ef05361dcc298887712ce1e8a21bc29912c610dc5b48c4729ce502cbec8c9f08d61dc464b8c9d190e2f2461581950a6a0e946024437853210dc5b487ec886f0a644b194e72fb22da44ff803f0ee22124244940b08d65194c5d871d082a2e945ef8e850d1e259491e88650da2193441a87e3086e2f2a5efc68f19512e962358c8f185224d45e3496392c6328c4b18ca112ae258e14c896316d224c64988c9496d319943a14a93a41617b4864496392c61a6c6494a69a8e22204a404a1d8baa1b624ffcc910d1e32aa4b1c84f12b31a6c6484957909e327a498c68f195d24b6649868f1959200e4278c4c8fdb31143478c488e170a1cc8444c5909e1a44655440d901a16cc32c819508190a6656d80d181a249f414c40d1898a503406893270531034614c80d12aae24b426244718272049a068c7ed196e312c14c847101a2502ca73846b0b6e5f249b88827102a211442487510ec21d7c3ad880309121fec301964912120f2cc1392d72e8a1c2a401c75f0eb6180c6c0818f073a5fe45e6447188e21fb614c927d098b287464c4471853203449b894e709022054bec8845102256943af80790306061ca4786031c3237ecc138d7d17090a6614c8ada881b1ffc2388835117e26243a4977c847f131425498bd047e2a4a14cd3a9081a0694c2e82988e9716e4a19470b979a2e34617979519651bee25283af14e2258c6f646ef8a92151c11f80328cc70694ab68a688c27208c3a545f18b6660d2206ccb9081a50349d344e3878220f2206c40d189632dc5df80d10c2632e4a3886ef0c62200c5138c99185e4ea42f8938b0f061cd437d98611032138c5e245f18ffa1ddc1d2863119661b8441185b710221c74498866312ca1fb42f8870a8ddf18c46598c2f179a24d420a88148cc7255c4c487770ffa276c377864d09a6501a309c663197212040688bbf17f232644ff83a112b24ea461785b70a9a2e34309869b0c9a4914645495997f243dc40888152de24e2c38e841512b22e32331ccb9179a2fe43319355275226549b898e318f527fe3ff8bf892631ff449888650dde27fc41a432db28627cc2ca426184c20cb250ecca50d1e322a209c3a70825280e17f98289307045c4bf493998423d22495d187225e06e47c948fb89021722401c805100634323e2c2cd16d11ee649c8cb48d5b14cc5ef440d996e11ac62540d181a200fcc1340d181a24ea21b2cc63181a3d0c0db8f0c833308ac4c1822681bf120424183ab04f60f8a068c0d1081a503406f86ad15b5037e31486030a921d8cc2e85b7105206641b280ff06b6037a356cd89034a063c06893710c4e18a472e864d0ba61bec5138cb7189632c463a8c710ffa2f3472f935887e31fd450e432da0563cfc0df90e681a30344196983727510d961158227080e5482196cbbf01a24ea4634860281a32b6c3138629081a0d940689329281a1f6c39e829917e62b9c4ce84452e3d0a6664c8cb90d36322a13cc4b9045903461b2832d1b62034413c82990f720fc214ccd59130109e6068832d1b620d943e282990b6e4dc40d281b5031e18a432685d50ba61bec3ed880f0e7a1ab43fd89dd17e60e7413c40d1865a0d9420687db101e0342196c32d275122de40787da865b0d9419687c598d24daa196c2990b6e4dc40d2832d06ca1e240da818f0c9a174c31f86fb2dda1f146be833306725b0417b873d0ff60a341d38cb719622e945e68c4b18e222da3e2c5d30df616dc9b881a3033e06943c488fb036a0254aea98c100f62fcc3fd852529de0eac685432d86ca0cb49d447b9a68e2602356ca2715cd0cb60da840d034a16dc14c8481065a0f4c3fd432d8b6e06d40d284812a62375462b819f0c4e369c196863f2dda12e411685b7036a54c43c486270c5236046e18ce087e32e1cb8986ad1ef509e63e28d331826262492c980d0879034631386291bd6120c243971f105606940d0844907e2280c43d8dbd140a1bec4f482791baa021460080d113010d965df940d2751))) (q (ReplayFast.packedGroup 6 0x159c00d8c87065a167e33e8c96865b159c298832d193e167c01f800919b9167e2b38db3065b14c4068832d01ad159e21486830acd167633684e28acf006c2148531281a19ec64445318ace328400d87470a624c9c42a8c9e8acf159c00d86830e8d159e00d8c9300361d1c2988855264e3242298c01b0d121d1a00dd27d003514be23382eb014e1e044914521a9662de45f6451bb21e32aa24cc79f174d079e32f86531959006e0f3801b0932146c33f8c968a37006c34281e68a0f36ac5f6846b17f91266916868510a232820f3c01b03ce11ca21ec67b194510ae2f585f52199079e00d842b245a2e545ff846d1492121c66687310cbe3144a2783a105d6262492c81e7087910ae651801b327248b4215849889fb1cdcac78529102d131602880570b39126600d8ca3327231445ff83a11492333442b80151052150c24c88831b1a5bb417d8bd5175a063cbfc9355132a638c3358c848933006c352894a8857006c2158473b272328a215c1a530b910a62148743053110a616c867305310e8e05d988f01790e7e1cf83a303a606f479543a3a21a06e47b5439fa1ca455c0e38f3c85533dcc15481d3037a3cb2154d0e7038e3cfa00dc2d901ae0a6414a801a854f5ce40dd81d11e550a5623b962880370a6416c801b01ad09167b7905f22b10536162844512fd006eb3b814d073e0aa400d9717017629c425282a728f2091414a92e9074610a423943a3995e32ac5c58c79321e029c4218f64803705341cf82a9054e13f400d83a3085611ce5ea8691179110ae1c98429885211cc215870c88e71a4463b442b898a10aa1d1c3a31795006ea5296252e26006c36c44299042331c5ff8c85172a332c370846d08e50e8e5fb8caf19562e2c6168ca918f211b424c8ba8873f11e4b1442a98f2219d4490976b24f258942ca42a78cd20694bc9414d8f6e20ac9ff9489170228a427b82a71aca0e4cbcd832d073e12941d7814d05521c64c2f8084873f0e8c5ea8b7717622f445e48bcb176a2f3c40f88070eea0e7a1d1c393074620842148ccb17f62e4464086ad197910a63cf84290a0e2dec2628c268a0f146c4108807085613145f88c7718fa0e7e1cf846d0b661b7c400852e898b0ddc41080a71a9611cc348846d17e910ae3488b88885320845ff8c85172a644c66043a387262fdc6578cab171630b463c8ca7073e0e8cc16881f100e643c05386df10023d4c46893890b622f02196c669034a4e3216cc19d055b1d1c155d55701ad067614c874701ae0ab416c819c852b0e4c09e8295055610a20cec2990e8e0cb406b819d0a62141c06b874705320ab40ce842b09fa14c42628489194229046648c33198a2f4c5c9829b0d2232b4bd787311906117c29044c58a0e10ac27e8bd30dca508c3db979b194213145c98cc909120ea441581a50a865ebc2e187311562320c6b2845f1f0e1db429086130f2e0a4cb9e4531833a3332239c0a70a661dfa215d751034a24b20cec2ad05321d1c06b82d9033910a6506931c85b312941d4882b029a45b44e894710dea0b642968a8c833b0a643a3819d065a10a43a34223909e2f420cec2ad05321d1c19680d70a620a640ce881d19962f545ca87710f3e11cc174925f195e1964111842b119a234c4c888350fbe25bc98d9248885760ac215422385d21e7c3b88cc10dbe276c4c886350855067614c80d7283a1bccba8819d034a085c0c78ca3195e332c5ea85b3044625944a2974b0fd913f625480d925d213f414a419da83a12a4372819c8a6312a406c92e9052a507427ed22b05aa62b43854223986a331cb728cc0833b1edcbcd941d2ea24bec0ce81a1044614c438d96fb09f914c623a82f92a5a5b24b0745078cc621da156c2990e8e0ab42b3439d8062141a156c2990e8e035c156832d073a1a444ab439d873a0cb4427895714762fec6558cc3100a06942a197af29ae29cc32386e1190216c4618864d0efa22fa1cec84f0b3e497c65542a78f6e5e6c15342ad8e8e0a641968bff19961ffc14c80d70e8e0ab43948659103a1dc49f88cc7194614c44c789890dc216cc4659315117e0e7461a84a508ae063cba5842a8e531ca41968cca8e531dc45cd8bff198e328c65785310dc206942a194d714e6191c2d88c350c9a22fa27ec4fd00650ab614c87470b3e1edc5ff88030cb21bd41568d17188616cc40687291cd638c469a42ad8cb220743b88ca327e216cc4c782ad0e531ca43a6973f05af0b5c7794803a4be32ba2cfc9a100ce1cac3c496c9319a1f6a156cc35101a167a153c13d0952036414a82a7055a200c115459f97fe167c660480383422bf427e8c588e8f035c98387468fdb621464247478e8e21943f687468fc71e1c2be474781ae0a643a3891b195d1d1e06b829912361f8a398c1a51316299218ac2eb062a233498a925924c918e62998a1508ce0b9a2f8c3771791035e06b8299086f19cc3a142e78fbe18e206bc2e7189e1cc4a7382e7086e1cc4b71829924be035c2f84733838e445a2f8d83f19422f4c6568c830be2243467942a78f7e5e6c3df8c73054e2ca2398c299086e0b9c2b3401b8b2a006c11347198f6e5e6c1548b2909ef13dc39897aa8e1708b40ae822a8c2729dc50042a98e660aa2153c2a70e661c622b3d25f125913163488cac85cf10dc93e82e681af1eec4138e9d0ce224fc9bf823d01ae) (q (ReplayFast.packedGroup 6 0x11cae984850002134c3fa86e30dca1ba411c82cb15ea0344a3785e50c02561c00b815b010e023c35480ed119a388c3788d6f0b1233ea165c7650fee116c3fa97b5000200f43718c091bc637fc6f38e07000e233416586ed16d629fc68d86932f61141645e87f70fea5ed424287630dc61b9437382e504722f9406885ff003a149c282872317652f9602395d3090a2f94ad8946f28ad22f63fb87f52f6a011c24288bd07b2006c11c881117cb1fd4300875b0ec61b943739673108a164c4c6801504de33a2527cbed1c4d287e40882e5149e0f649e7802103061d4c50f9373090e52345f8949917c930063a9810f07460f6441d4bfd97fa01f40348a1910212ff624294fc97e31d6c40895ab3289121631286d10db2292c33984849497205440887f5111a2ff42ff448597e21b62083c6cf0eb61d943fb86e30ea61b943ec99450e7e4e4c4938107090906a63b186e90dce06a45254bfda7da28625f8c75b108a205440886a5033a2f7e0c3875b0ea62f7c9454a1f943e121a19bc3d7066d23360ba8dff03763aa2076d5cf0002134caef803d119a389c7178e231ade03b4bd848cdab9e000401e8007119a21d44428edf2c6a363a5f6cd5d03a23aa25f2d94507311fb6af687ed1a8607146f14bdfae522f3e3ec99449793006c125431588ce0c525e1c11d18352f06192954e9763168c7168de50392385a3f0cf9d03ae3bc227cc1af0e224ada15bc08509f20ada35dc7b327a510165d787e10d7610125d6d52d1bb20aca182c4831c720ea4b8a83049753064c0c88c48966b526c59a4491892e12446114ba7874e54824a9c95323c50aee0dc8f5e84c71d6413182ba86ff0b341bf92bd08352e9650285dc8a633e5c298913283cf079c68a4b238fe6048cc0949f996462d02153c2a72e6d082e0e7897f03f2082c51081f2839f33e40e789f897272e4c8ad4b9b9706307a5c9c3ef22912dbe014801f004e0bec543498f832a2cf2363c807232e263c23d86c716dd05de9958176935326a48c54405a2423e0c0df9076838f101478581c72035263e4c7847a8e8f2e4c3a381bb039a405a5c9d14f209e06dc8814177a7de4ff206ec177183a03748ae4b7980520a3406148978c3200fa3bfc77f112e07440dd8f3491c728144714b6f838243c2597ce711b063a2472c80031b9d29c672692130f9647621a4c60500ae2a641a44a238426180248dca2308b900766bb990508de149c00e401b803629c46bb990505ca246a295d6170a5611ba57ac01b16f229c40488b6f0b862cbc57a8e1896df055cc8397f516dd2de600d8b2f16f22bd4b2d4b79803629c40cc82e532092dbec51893e965f006cad893189653455436391528d974164365902888b3116441d4afd97a62f544288bcc95eb16d4aaf4ab18c361812546c44508f929de17c941694e70da40ac4a719fbe006a532d06b1eee072c8b248e389ca177a468c5b530764aba3cbd5910f2d15664688558918f231c4714a5d8d6228ae86a8ff923f6471c00191e094531ac435a92168c67119c3194a1780f2025250ac0770d8e1b342ac49ffa35a478c1868f8485770aec15949e18eb2384a37ec7b12d921f6215dc6fd057526a60dc8f96931f1b3436581b722590e8e99583a292cf040c4b3471b8b6a1c6a4c2c98503a206ec78b49859e320714846496f807a00ec8d7496780c25d224b2c713299d258e2da85e092872dbc4a190c489d347dc8ed8ff51ef6074e16684e8839f074c0e78eee92a73d940e99150929b4fecbc782ba924756c46bb47b792464452122c2452e8e1edc8ac494b82b238fa4a4cf5b208a072c8a342bfa536450c15f9138904320845fc433186420cc43b649459c66205a49fc60500ae28aa31acf7b0c6a4472496c579140e33aa491d0971f8a443400190fe8387419c49181c703863c22491cf2d03b240623cbc2f50f2e0cda490d1e31ff647f486b80032391246e0ab814f086124366d08db71ba62cba47dd0eb038640ba3c8c7930f225c4a0dec8fb039e06f480f48fba10606dc89548d191a23c440dc902291a3072c0db8f348e8f1d1c87248078e6e201a466d38510e6183402680491fc1232e46591850a3245e2465c51d0a2e45ea3cbd46b25a20da214bc29719b6232a0bbc17502ed1dfe8b3877f22350a0e3cb90a0815f131c11b95d50506297429180af0065232e465915c8b0b16242c28fe8919705bc0b99032917f1624800487b8c461884042487793c22bd2117c4b9045d21a68b09117036e41a2432d5cd309920862318c4a8e9b1d34357911b1ef206fc83648079b3a4592402cd6b213d200e6e2829c8fdb57b470a47b792a640aa3cbd00d03963c7a3bfc1b91ef11dd67bb911903724592383cf411b76453a1dec707207a0ef4830474da23241ac0df8f768e8f070481443d584ba0f522b6c10f0ad91cde39b81bb039a408239bd0ef038240c2394c5b5307617fa38dd5b10e33175430046f59bde395a370c51d10e91ab6b0b92cb08dd19d603e98828cc718147ed8527102d194e59a949b2bf515b617c87931afa366c3b64061820601842b64635837e41ba309c5dd0ad2177a2f5c181258a1f622e1c07b130916ce8278f63037e440a2cfc181278d159ea7e81871c3d14c60df908a865b5da4962401b8a620cb400d8429acee034200dc01b0ace321c19685310f0a4b6c2cf432d8852) (ReplayFast.packedGroup 6 0x20622bbc3a91235158e3ac87610fa5155e42395950e5115563dd8c8c8a8f065431c44df89be0a2a296cb451682213c5a14519805600c42a38a0089e7083c14142e385c6256a195c32b09e5143e69386931a2d14165d4898f165913ce68c86931a5113c65af869116cd135e673869f16a1134e1d3840e831b04ec0c6448589e643b21f8c1931831060e000818327ea1fea1dfcf19214e155c852438f939e5bea16cc6a505b10d9e1b38b050d262c2a1b3c6990d3e2c021aad27b000203fc1aa432b8d32610a066ca6506562caa05ec0bd2e8201ec066435d800222ea1a8c4090e5a12f2195c7cd1bf50ca62f88b888633386c0f881f72121041e0838df903ee424a188c00106520d4a171c1fd04220b3a066d65b017602f41b4802901990b3e3f08fca85972e5c0e68c3c857b07f46fc42af855e08240fe82111f750abe1578b9f21d50abe0f881fb1f8109b600084070975098e4c58a670901097e350869f15e5095e1b384bc84770cacba0420589362ed20d4c2cb15c5007600e8fde8333135c4a6410f86a2098a083c1f11a0503b6355835c81d3188454c40878f12274a027c31904bd011e094826a802f00f44b4401585260aba008c16b1155001e10c824a8003001c00084d30aee004402880150d5201a400f80170ec618946cf89b5135e26b42d085551dc5001e00a801100da001c00b875b0ea61c3c3ec8aef136d0056008888d00ae014c00b898d1361004600a8011008e1d4c41c875b0fa6189407640478eb61d4c3e98007002e1c3c4728ade802b004430c80070eb61b8c3a986e511721f64ca2991d002a1d4c41c80070312005c3ad8625049a0a644228256802b001c367968a8023204440a800714324fb400b875b0ec62f7c4228a4b0b260fc43814007808e005c00380510d520c4430c89b513621a0c4d74007802a004440980470a5a6504003804f0fee0f841ef818526d1013e0238629002a53540088813008e14b4ca080070ea620ec00b838d19a61c8cb008ac309e2158a008c047101e1d6c3a987d3000e20ec00b8010802b001c3ad875310761f6400b875b0023211424240078002134c00a8577062200543a98839000e00446298047030a013c4098b4905c258ec96f8627077e56c411d808703320812043ce2b19b203a2027c6e50dce011c30c98b1010e0c4400a87531072001c0088c53030a013cc9880170dc6203c29692e705c635240838555170e26b4443838e820f38ac7258e9519b21baa074cb4b0fdd021e000850f0a2e3b42008c0150021001e0438753000e005400084d30aee0c443b1883910260044b1d80e8810f1d4c3ad80070fae0c4400a95c1002a3bb400084d30dc6204c66c87ed325234aa003c007002a0004269857706221b9437380470c3262c400b875b0dc61d4c40788390fb26474512991b057a294c0088087020e155408786c50d82388a087ccdf112e29e2083c7631cde03a696f857e810f3364000803d1c563a540b982ce802b011c2ea80e910261d6c422804701d214b43fb826d07c6021c18886193282005c00a81070cda0542083c505008d021e3ad87530fb2021c02380e90eb61d4c3ec9945144a5674136810f0a5a005c30e88450d861c0c333866903521e8470c810684db1d6c37187530dca38a416f87d93239043e3ad8845008e0c4413682e301d21fdc1f180170eca005428c810f08fa1174a5886a9306e266a28cd9410a5a141600b8629137232fa188c625008d09b63ad87530fb209b4043c047002e021c56f426d808e005c3ad87630fea1874422864b0d861c0a12bc0150f922c6211cc57515bd03a6023880f0fda005c3ad86e30ea61f4c11c80e904ae021c58a42578002134c37895990dda568211cc047101e1d6c3a987d3002e187442286c3002a1c0c33482ca81d3005c5878087912e15d2023c0471029013e02788c914a5011e023851904ae1b943748183252e109cac395cf022e58ecae986d9002e21bc07482391b52000426987630ea615ec36c80170dc61ba43738ae9161a26d45569313132600cc1368311010e350c6ae81750a0921be737823913691fbe0008e2b1dc6380c6af8ddd0aae21f228cc0170db2146411c87ef0eca1fdc22d87531076011cae98da90002134c3b187530af62ba458889928fdf08e400084d30ec61d4c28c857b008e574c36c80170dc60f6455f8ae9161a4c4c1388aad021e287a28cc0470db208e440885190306005c60089b517462c3c00b8ab68fdb000426987f50fde1b8c16e83d71a99001e0038e2301f2383a391cda90eca1fdc94b856308b611a2282c505002e000401e886f26ea29ec76f96691ab9158e6d4800109a61d8c3a9857b0dc6264c71b8aeb157a09c455545198eb61d4c0818bce809f013c0248d868a0b000428b85191dbd121600a82cb95be056e4278ae081db21145df40a98036093a00bc0170c32005c3618485015203443ad88450d1102a600b875b108a005424286190d86158a00bc81517fa205402380a904ae1b943749291084e561cae78001002e58ec52785192ba636a401e86e3047203a435480ed1b324dd40ba8e091c2a350c58e8e2e81db12143ad87f531b221142ff801501a2158a054c0170fea1fdcbda87ed008e12143ad8845102a0f6400d892316b5005e02384850fea005c73780a900ae640c4c6823914d5005e40a8505117a)))) (q (q (ReplayFast.packedGroup 6 0x2e49b881e900d601a4010801f00a2014c0d6824b00c90d1e03580692d0d02e611e81e900a601444f580651206206c03786250172225c537869d14bd02e6037806900a6014400f89ab017221742ea8347171e257a037c069098a26ac0358a270d4a4c9c037882d0aca06741254a2780d601a412a84c4933b018c1f044c580de20b45248a27133a26ac262801f004206b4993806f105a1a9457744c5898a19349b589ab00de1314330865f0a7a498c52644c5a4c626ac2628a491482206c0ef44c5949226740288053168e18fc2628b73171f1a343508a5896e718fcc554aef95de0672524d327149129f60fb8fcc94832144037499d80a2014c1138a7c855b12b406b41df81a22cfa037ca410042077c00f806f03562dca037d8f32fde01a4035806d03be01bc4ce805100a60ab41134b1d8f5e199a156c9ab00d601a402b8053055a09520efc9ab03be557400d41df83be63cc48141df963a01ac034824b00a2014c0ef4b1d80d601a4125805100a64ca42228b1c96e701a4035824b14fb01440298b1c944f29044288a268827015402984b3082529b653e8a3a939729244298a26939301ac034806d00de272c42789c893fb27f44f2829b14d922fe45f922296df015c028805321ba16247d944d3884e134a577c61515dd27ae03489ea8807100c0384aeba6e216f4414861915d635da42fc80b10bd2dae0918e4103552d96a058cc286e30dc46594b61976e19ec5dc4b5f8a722d7a27bca5502f90bde3ca82f70ccd0a8eabd92fd0a0213dc1518d47029e3a3a5afc7950ccd2d760fd8fa096a3141c570850716a211945654b518a0e2aea292c52529e62042574c783186d1f862da88251aee2ba441287e11aed22ae43e88ab0c010ffe1ff8600969f025c2f74a318c3228c24dbc35b136d2a4e032887d1525151e32b8546969754dc6da4b0b821a2d6a550c29915412a7e08e942a92cb2d8454f8b0b0d2e2bfa293c3d302f9142e0b394c6873b149c4b287130739022e2f686af01150b460bd850a82670b4409944cb8056132c6cf4705824a5e12000c78900010e5e382839691af235c6574b4980362aea3ebc7850fad2cd625f89df06d92cce964872c8acb15943cc81b531762e642da861d03063f6246cc80b11b12c8e5918ae0965b061c9ec4b2b82062f02591c46515752c7603289be9633303c24d848d18a12c569a08644855b006c35286cf0c0a035c156949103391c5e936825d25a61c5a588c2ad153123663d2829b11b12c3e387935c92cf00fc36c423b8c3a00fa030c96700c208ea586c11b17c12c067a8895495eb2cd44cb4af3844221f2577c05320e52bae387835d0a562ba4a2b435d902e0d749ee4ae98ff63f7a568c70f02c11fde2da87f689ff13fc6e54285850a00d2561c74528f62e3a55fc5bd134e48ca54cca99033929e60b0811f14f12af610b97508f03507c3c080e290130bbc404829b30392ab60c0947294e710445394aab8ff2173c1f04aa5879e05f2543c01b01ae0e9c9c8450f950e143c5b940bb851e00a405d4a99803620fc06b48cd83ba0754ba9422397a6088c54c47d5830250d2338d31b0ce214e43ea85992d924a7c3ae8761119a5cca54ccbeb109e2f52492c2fb12492a4e5498f9d040e4052549c1fb03e23e6a1f8caa515a20fc463544d789ae335253fcbe30721135e26b8caf0d3e325a287ca7f0a1d2a1e53f8a8716b9255e4ab8d16950f1a7c3488b6494ff1a6434f8d0694f7189436c44d78d320af63498ca2820f0af4083426f99e2135c678826f0d221a645a74a79a8ae55541f046a98f121aa2534ca0d318e00ca533c42f10291f867a887e094a716fc3b247818136199a3b9c7730f022e42527c193187110ae2158a9294975db428c44d784de135a34dcad50d362b5a518c81507961fb2279c4f312b52896c448c84803b64147ef82e50039287e0c98195166500060008b6e9433000459149d380022e9a4e7c0011aa10186000806092cf00044b3433180020cc22cfc0010b3d24c600089309103000444049b9800229a24dbc0011ab5101e0008406936b000468949b1800237da17ec00105f926be00098be9107000444149ad8002359a4cdc0012a61264e0008bee931f00045dd498d8002603a1a9c00106a5128600084a092d300045184955800259824a6c0012e91246e0008d7091cb0004a9048cd8002354a464c0012f8922f60008da2917700046de48ab80023652453c00119dd229600097ea911b00046a0404580020112443c00119a121f600088a680e30004038464980021922380c0010e0121be00088a488c300042304819800262f23fdc00129c11fde000928280c700040314259800209623fac00131d51fbe000990a8fdb0004bc547e1800262723eec001150d1f5e00093208f9b0004b5947c980024a3a3d0c0012dd9174600085d08edb0004b5647658002508a3b1c0012c590496000812486bf00041af475b800259223a9c0012cad1ca6000958a8e4700043ee470f8002547a378c0012a391bb600093808dd70004a9946e9800251e2373c0012a491b9600092348dc700046c046c580023b0a08dc00102351b0e00092cc8d53000494e466780021db20bec0010ff5043600085b510563f7c6bb817d021918e624b8c348c43153455445f192aa2b1a2bfc4b128fe51f425383af0f6a5ba493b972f299e) (q (ReplayFast.packedGroup 6 0x37d238cc5b510fa1c622d8d27d0b611cf66cb8cb68c9f101c25b45b18b62124c57545b1994a124c59f8533a4fa1a5c64545219b0a3292249d82729ce2f3456d801b0926312c24cc5b50ec9124e56d940b2fb249f4424884509121d4424982ef104632cc6178c8b04a60a6c4058ed30f8e219a249c45f08d620ec65b409b8136192a21fcfdf21ee060c5ce43838706065432b87730a6612642338b770a4216ac3f584930fce1f7c3f287e9087d14861c1849908ce2e445bb843308d2117c3b98521158512661c184990a8e16c43cf879b0f3a2f5493e8bc68b630e0c24c854717a21ea43d585ab24fa324224cc6570a6606541738773172212645bb452185de1e7c2998657032a208c21986df0e821d3c49489090a4216c44bc86eb16f50e0e4ea8ade85eb0e0c17a87951c160cd405a828100a9159e350869d16090a8e15185670f8206a22b3c64f0acd1bee2f185df0b6e19e2327c897104e152c40a88110c9e16d40c1852a8c9f215456a88450ebe193cc558ad70ce31a3c56c464f96061a74550456785462b82264d2bb0c3216f451142a389922b6c15192d8899313240048501912e3372264c6a50ae90a8e4a384370ae909d628082752e0e0a8a254c5c50065116626d8924888f049c01944418f621e1c9499346876b0e1c17a97fe8607544414642e9b1de513a0a8d32b107e20942cf81512e6a18949f78da484b720fc12d824f0dd24fbc60893ff2a7d0ac69958c8084b751f4bf7887f291a0e4c3f7883f04b60ac41748ad70d3e2b8a174cfc7073e56c4b12864e856351f4a46887f0a361a642d5425ba656096a13bc67104dd096e54d97ef10fe52341c9883f13f2624c1cf415184ee0544174423faae609520c5c8250e45054623b823f0f0a209437d825b02a205f41da8441088e263cbf7818b0e76062c39e8825161a0ac4b0b85df0c5223945f442b18cee59dc41285d309920ac440a88110b86159cad28b5912625f8a0a8c45908ee006c42096770b6a054212dc6fb08ee2ba211fc47705fe1f5c254948d047e270c18187b3104a2e04bf7938703162c3439d825b09924c8c2ef86291355116623b801b103e11dc00d884b15c50ba6994827784ee0ba4a48801a85d3207c22c82e908ee2932174c47700360ba440fc4ad15c50ba64e18477104a0ba43128673141a167c36d42e988ee006c983857484ef2924a48801b14a609dc09e84a913862104525857484ef294c3cd847908be524400d8841103e2abc4ea8aa905d22aec56c857526564d6c5698add0a6609da529d491149b006c56f4a4bb1764f3c5064a49a922006c56f949100362104b148574948b5da4b944a418cfe1a6459f49fd93fa2d6a51fc21d1ad117762ee953f0bc528ee5768c4c9383103404089c0936f1e144db87d88317204c408818b27b21f6a4f5c66d13d528ce2da8a329473171ca384a33880e35da0e7c14d0422073a231c463279528be19095048b4b02cc2d241db83b617ba516c4bd290523ee62a933f11f5289e87581c1205d284e0928c1a9423061c945972901fa575c3964a0d8c4a4f52504ccab0d322d02503c0d31caa2d12502c4230502002a1a3c87b068d28063528b6d1a4e19ec68b49fd803605424fdd48110fa54a24f5c8292dfa27349b585b702fa027c00f49e590a22cfa376c06d0dd9278e2da8fdf0306218a4ecc6650da1007e00f8b6a89ef007c27b49d7803e2afa492c01f1249272e00f8a689393007c52949c7803e292a131c01f04c5146600f85188aab007c2aa4577803e15da206c01f0819238e00f88e2856f007c15b49c5803e2e9243dc01f10f524b600f892c8e63007c39849c3803e343a4e0c01f174526fe00f8bc480b7007c02d498f803e263a4d5c01f18e90e3600f838c8707007c1c149a7803e39424c5c01f1a45229e00f88a6810f007c0434275803e09d245cc01f1171261e00f8ae692bf007c4d3493b803e2ae248ec01f1521240e00f8a8e8fbb007c3ee48f9803e2a1245fc01f14c1217600f8a549037007c48e4805803e295a2dfc01f1489169600f8a3e899f007c51c44c5803e28ca209c01f13150e5600f8a2e868f007c5164295803e16fa126c01f099d08f600f8a128173007c4c34085803e2842037c01f141901b600f8a0680d7007c5024069803e280202bc01f255900ce00f803280ab007c042405380a62d8c5c94053900a428a028c01f0bb204e455a4025a4321adc8ba402383ce24ea010c6e30cf1007e11e96e70172014402b859500a601bc4d58021003e008c01280551382640452d801b0826539c98397f313f6278c50489d706ee119c1294055847a23e4029806f135601ac034805503be0a544e3803f27e50156341823d2dce02e447c805300de26ac034805500da270c537801b0826539c2d297f3072a27944fe89d906ee46ca11ec24d047a0a564d5801b017223e4352829501ad02e647c8053135602e41a384c5033a2722262c9ab11f2014c1a381df1036131416c89c2903726ac47c8053068e077c02880570b2a0b644e044c5817223e401f96e700a613144e284ef00ae01445b785ed117d13164d588f900a60d1c16c81de868f01bc3528a6c849b014c4df423d939602e60378a3a80a708f402b8053017218140f4806b00d20d1c12684c519ba29aa262c69d0d0e29621a3c0b903d20144029834700ca1b4c33289028173) (ReplayFast.packedGroup 6 0x404c0df8f26806f006c06b8a992d425d441558304801b001c16280fd001a2ebc10e95bf0496093c0c486a50a6203140df8f27006e3e3cb6b8d570a2500de16280fd001a2ebcadf8007018a06fc7938d611c76087494581c30496062429881632d0a00dc2b982cd083e23dc51a85ed1479031616280fd001a2ebc10e824b02c656fc0039013022203141018142818b001c78981c50c6a0b1407e800d175e56fc8098db9043a4a2c0e1824b031214c412786a502c65a1445088a311fe25042898a89006e15cc166841e806f52c44438dd6801b001c16280fd006e031412a824b0d4a07a410c8b11202617944218111001a052a062c0c5058900de1628037018b061c02ec189102900de00381bf058a03f412a824b0d4a07a410c8b111e4e179442195fb001b2284451891112261a8c0ca849e800f0b1407e9025000e00dc352824b0432425c00685310c2a2c4201bc00715820b12003d025058a05ec0c490970a62001c006824e800f058c162817b212e409479b80070216031c0a388a31282062429881870386075c31a805d018a00da063c2c5031214c40bd85ed212d031603f82cd0592443406290f880bb1a9402e8610806f058c162817b212e409479b80070216062429880370b52147489740c586460f44b8c97692fde08ca006c1e900360eec2f68af4800f04a405182c5037e1fac00680fd018a2ebc0038531018e425c08583ed07e6070c87f818729fa27dc352850d162d031e09480a3001a0b14044c0fd0432654a003c2c501fa06240448007212d02260628baf01120fb40e140c5858a087440f4089858a03f40c4928b29fa08743528baf16220fcc30d89f721fd00363f5812901460b140df84c3001a0224022909704fa059409480a301120fa426180e700921fac442889d132e179406285ed0a61031609480a3058a075c31a81bf00721b7406281050ae6203c0ba97a32269031694581d329f9022609480a3058a003426187eb037e070c06395bf212e02240628885113a05c44cb85310bca3dfc0e9c6a51621031609480a309861fac13e4089837e028c09481c3058a003406395bf212e0fbc87f84c30112039c3f583e92d0a092c0c4853102e22214062833f0572502c25f4171837e0fbc87f80e700921fac1f480a3025200e444e967b132e161c0b840c7814604a40e1816f058a075c31a800d0986039c02487eb07d206fc01c8105018e15cc36e86a5049205d40e990ff0f6e0d0ca5189150bca221437088730a6214442fd8a8883a704a405181bf03ae18d41f481750dba05bc26180e700921fac01c82d5110a38f4439858d03a621842889135212e14c454485fb25550b5605184c304fb2a0cb3241d382de039c02487eb07d206fc051812900722274439858d132e14440b8c7e92269031e0518129058a1b74082807b038605bc00684c30112039c02487eb07d206fc01c824f0036086c54190970f6e031c13e8dc7110a2a242c687132269003609480a309861fac16281bf175e00340e182d507da425c0bd81d30252028c12a82c4801b028c0948baf0fd60fa40eb8635058a06fc0c3800d049653f400d86a507760f5c87c8379221a02e4170862b109214342988a9902e217942b28611073224dc19f8a7486f3039c1a282c7061a0de2006c0a3058a04142e185730dba0eec1eb834521f20b1c186800d1ca50b560518129175e1fac26182c503860b540e9c1050ae61b743e781d285ab04a405182c5037e070c1f6909702f60fac87f816f0fd61a941f4824b00360eec411910d1a9e0b542868bad067e5e7448a80d7110a179430d93850c2214c2411c2cd068a2454a2d88848fd7028c09488230986039c3f5482383d204a405181bf103f0b1407e83e92d0a092c945817b0386425c1f783ed21fe2ebc1b18a508fd707a41f481bf1c0a04a405184c30fd614c41068b0f212d1fae09480a3037e207c35284c300920b143f581e910461b8441fc20d212d1b8609480a3058a05c401c817b008a5ca40e186dd0ae60b343704823898608445d7481f83d2093c16247eb8bca0fa40f481412946425a3f4ca890bca4aaa0bac2c5059a0b1c0e1897521f101060808095008103de0ba80f7026107ae088804b03d603dc67b47e7843221f226fc03109bd1f9636797c08fbf084c54f47a9a01e08347d1479fa18e08347f840a58e8227c459f9457049e0294275c4eb03ee07ec79086f11f6113ae8518f43041a1bc47e640a5849e515c3a0811713e22cfc01b87a9009602942ea81f7015a45cc106816b0bda3f3404b81ad035618f4275887501e645c2275c4eb22b634240be44eb8f3e0b34161957d1b1613ac8a440a58e82515c12787a9167e07dc3a08adb049e1f7cb1d94570f52012c01b811713e22cfc056915b117608340b4879f22e63f342f6809710ea06b407280f1014a4fa49c98d8b0f7e150c923891b16f91e7e164879f227d1f7e051984f1bc11ea68518adb03a2431c59f80a3022e07ec7d8809703561ea49f493930f7e21346bb87d799321a7c65c47a980f203fc94b90bb07ba11d45a68b8c8f3b08347f34741849e2cfc3a08adb0f5221f43ce83648f53041c59f479f859a0b0c8a888b322911e7637882ae8e8320ac41487408f371e6c10382031f611e6e7e0820d21251dce51381bb039a40723a7ccb9093a125424d8bcd189652346174741959a))) (q (ReplayFast.packedGroup 6 0x95417a86a5253e2ac401b40118022006c00580072c4a0014a53917500761722008c01b0016001cb128005294e08c42e48011007700ec114404da82a0d64b7d403bac4a03ecb2d811502f216d401d82f52b9a00f6aca81588077020c30b89028023448c0dd9204801700140039625011e03ecb2d800b0462168c2e486f100362814008817902ae30942708d7b006e2244344400b800a001c07d803b1c0a43cc3788763001500ee0039625000a529c07d8011011245d45d885c922d21bc4ad8843502ae163c04a8d7b006e215c3528c5e80230014003962500221bc4af896d5176228445594011800e001407d82290017006c005825529fa2ab2005c6a5266200da002c0072c4a596c04780fb001605d40f4801b043a0894ba8810903ea00f4ae684b9018a42ac00885c9009a452c50290ab074e0fa429c8795000a4a7c02b840e800b461c08885830ac263242c985f50a220e640a596b522ae227c1ed82c101f200140b4915e802304441f4965b0a7258943ca80fb1a760c8419384a122820d7c8ab9733230e00ec163918301f217d40088511231616a4294816302d23094211915e818b001c00581750036596c07d808f043a58942c7822502125d4401e84b9074e573429c81f50f2a06dc06284a12e6603bc2e8855f0802412a077c007007a5734b12965b0f2a07d4062853901f61284b99832106be0c9c69d800b036e023c0ba821d00360894084975109720fa414980ef078a3f1c0de899f20260b04288816703d503be00d83d9150e175c51f40c5801606ec003965b01f6023c0ba821d2c4a006c11281092ea200f425c83e903ea5c041dd81e906121724119850b1142230402691c1297246ac1ed832523ee03bc8ed404dac4a2814ae6965b0f2a03ec20080c507aa236c15a811b063e0e5201ec1f5000e596c07d808f001605d410e962500360894084970103d21e5425780d906c60d6c1b0856b2df624b40e983350b920f6c14081352c9e1434119804d009600f48a5404d809a00f48af83ef03dd00f60dd91db240e484435b91f7007a22ba119d0cf037642aa0e9c007001605d410e965b044a07d42b5835b06c60cfc00d81e92c4a0c2469d896f03a6013411990ab21c2436c85f81b70d6e145c80988af07b24312119c01b077608cc8ab917d230e450428b80f9133205a40b2915f07b240d2119c01b07762b240b38233233a47b45ab91e6846706dc026896f00360eec0f482c124e252e48d891af20861adc28b83d9115e46920e9d193236a42dc8a591cb239e0b1c07a804b02ce5a0435b889f03a617942cd41f5800e596c07d808f001605d410e96250036089408497012ea20eec0f48bb10caa38b46ef832707b239fc74b80ef07d20fbc25c83631cd105d63788149905620a42824147909e051a006c34b0019002e003808f01f63814378821d044a002c084d27d13cd002e00580071c0a1bc410e90f3044a425c0b3804b2c4a006cba881e92cb612e492783630ad6443456490ff2df6449c496912f0582042435b968103a6227c19e400b800e38143788225212e596cb80821d21e6006c0f49625011e35ec00591150ea61004b7d806a80170fa41dd841501de44341928327001503be0b380f5059a106c47b9333146a22c40a48dd104850316b2d86f1095e573429c80fb13261ec41ab400782ea08cc062800703ea43cc00d890d07b244540b983dd21f20b2479b80ef077607a4121945b116108ce06281f521e61adc89741f5800e03f40c0825502ea001c10e80fd0d4a042c01b41ef985a30a434a8c34837327dc30d834882eb001c6f98007018a43cc702887d078e1ae436b8b3e818b06e40f789a9000e03146a28175044a21f20bac92b02ea0f1c04541ef800e06e46a288bb1219074e1568a988373031400380fd030208741254147949e614463340c7a392250c86b83ef23f9031600380c51f0a06e48ba80fd03022f2406280071d7a3e140dc91750fce435c088818101fa071490283dd07a60f648fe80c707d20fbc8e48147049505c6553819503222c820a3c0071d7a1f9c86b81690096060407e81e902e205140a392c506b21a949339561006d051e8d682c91f0a478c4ff814682e3179458886b52431051e07888a1113e239c46a83810a1a1f2c5f3921c818f03140038ebd1f0a06e48ba87e721ae071490283d923fa05a41ee91ad05920eec08880c703d25a32063c0071f0a06e46f99174818b0314003890d018e051c15493cf02320f0422e87591072115a0a3c0c5000e031cad881750222006c0b8890d082a0fb40b489a5114223fc0a3841f05860b341cf88b305761e2a0a3c0c5000e031cad881750222006c0b889a5114223fc0b483ed03a60b2420f40c7818a243400383bb07ba0f64154814702e2074c16480c702ea3f7cb8241d3a28206e47ac41759e4e06e4855417183ea07bc716887c828f001c062890d07b23f7c0768b10818b001c07e8181018a086412a86a5006e050e30e83488217060407e825504324cc2063c11107da05a426a89a4818b37cc003400d943e2d9a003c007058a03f4044800d018a044406381e9043a2ebc1f683f30386061ca7e86a5006e179407389f70a1a186cadc853081cf3d7c0df904a806f006c01b944b01ad031e16280fd04960624298824f0d4a058c0038089018a044410185ed028a228c4a0860a818b) (q (ReplayFast.packedGroup 6 0x6c323825b14f62cfc61d87e102823412065c0730036093c065989502a1032e03993ef0036152c06540cf8176195c32e8073019e05dcc4a817082ef033c05d865d00e605dcabb86db171905de05d86570cba05c65c58b8d0b6e2832067c0bb0cae60dc5c540bb80e6006c05d80cf049e0546039883d306e05441e040cf8176152c039989500364fbc065c24f2e6a18946d240bb8176029c039801b0196033c0b8883d08be1114bcf81772b624a4485581f322be025c1f692850dd22dea0bbc8390f0a02ec05393ef1722152c2ee8625112e2e344298b9482e301cc00d8b1e819f01cc00d80bb014e028c00282c52b6221c458f40cb819601cc00d940d035d032e05d80a700e6006c879983702e102ee2a580732fde02ec0658f4d31261f3c8c340cb80e6006ca52972b1ed61f3c7c940bb8a9601cc9f780bb00e64fbc5fd8b9104e232f205dc01b01765294b4282911eb102ee7a680bb228101ce3a18072817b01ccb7e86250b6e05dcb9a86da8107497c56c407390721e140398947047101ce03988390f0a20f423b93ef104a020cc3880bd13c60a6205ec825097612f41d3842713a251c407c93e70dce249cbc1873e810720e43a8884510721e143ab883d08ee4e642c780bd26d6020a05ec853190a2e54628852f26d632ba041ccab0cfe332a039c58f27de20940ba88390ea2213441c8785047220e43c2883d010618640399399019e02f462980ca819f327c3428cca819720f4041861900e6033c23b93990b1e02f44298375186a2e546288c850c66169c053893880e720f423b93990b1e2b6c0688072810720f423b93990b1e06e456d81bd00e7093c06580732e26020a0dec1b915b620e43c2883d2732163c9f782991fbe204421683d9196a02f4c568c530736147cca182750de906e66b486a50b1e4fbc4128175019f163c41c87852d1662b433a80cf0eb21d5c3a8883d08ee06e405e936b140106e630c840d01fa0dbc0ac86bd242e1b0490d40cf90721d4442640cb90721d44426883d08ee032c074824f1ad260dc30c8af88197163c9f7882502e902f641e847710721e4c3ac8751273215d406780cb017a0f647ef80d101d301cc3a040cf8aea20e43c993992e26033c4298c85172a169c32e80a71f25033e41c879327325c4c2ba883d08ee1d643ab875103720dbc66780ef0376033c0d580731305033e14c80cf1fbe03a44df41bb842a093a0dcd7130aea2a5455189531eca093c478855b053216642648ae4817b15d441e847710721e4c3ac87512732032c05e8a95154623eca529050817b20e43c987590ea24e6405e836f058a093c07e968b0cea0a6443d840c8197214c6428c51172a30d432e80cb000a0dbc5ea4179904a209c5df4175a8e203e44f440e181c21ec43724173a37e47641a18ff282cf0e9417787a5053621b49d088f512d607fcc3540f78d9203da011c6a50045058e1948c9e82af125c404414d8ee621a20a5c14d1805051e4f8898c826b001426140b18a0a02c2093d7931629046e1698716821706243ea4109905615b207dc74905cd03e60c2888081eb124c14c40ef843e62d206cc6230102053c7ed40c782022b3a062c331065d029604b8648811f277439a88128117189c3148054810702944bf40579fbe0452026c943018d00f645c86d08077177c7ec840a806f0ef45074025838e18d2008c79f0f52075c77d820d1e4100361f881470019002e10782111f5d001e0a48e04800b002c00386f110563814414882707e200149b0400b800e58940058327000a0c2407d801b077650740088089004a00ec41386551c5a39fc1ec80f51d2e05cc01b815702b20cfc3e240378d7200da01dc00700225894005801b000a507469d80fb007600f401b804d1b9624c2026d6250112163c2af89d302fe35a201ec0070016006c00880050076023cb2d89630b6a136c27b403b80360f4c391801b07a6022407d803700c635a2012c0070022002c00d8089000a03ec47d83d30076009401b403b9d7a1c8a008c03b01b2001411480072cb65c04b12800b003650742c783270642023c07d803d0d4a00dc008804d00ae091c0dc4057adf60dac14a875d02f9013600380fb011e006c0028229001658942c7941d2cb65c0401d80d9007a1a9401b80111a76042c1f140118ff221740088606807b537412a94fd0302037ca73893f130100ee0028229000e589400d941d2cb61e5407d95cd00760134a7e92b500790136114801b0d4a091c99e80372b2a05641d392b5260a108c4fb85230a52181201dc0050452001cb12800b03d20c84b2d879501f6448c75e90d706be486402b94dd0116486a008c4c70995002e0039625000a529c00586f110521414702400b8016001cb128005294e004401d8083009a209c0ac8ebc8107001c008803b2b9a0224b12800b000a529c07d85910f7605648919205038241e40c0825500af1a94b638036809b596cae685390112589400d858f011e03ec17b804d0d4a00dc4e581390105013612a94fd03020cba01dc057000e596cb8096250036163c00294a701f602240268767104e381475e8eaf007610d442b824701aa317a026c0892c4a596c3ca801b009a163c07d86ed0236020e00d83ad07c2049ca7e85c105b1015e00396250036163c002965b01f61d743af87bd0f6600443b1803b048e2efa01dc01b0f2a) (ReplayFast.packedGroup 6 0x1b5402d42c7858e00ca164c2bb14050b1e26f96d08583374464b867f19450a7614e840e85770b843bc42ab8db2337414c429d8846109402a4295820225320f9c5f115c507664c387da830732bc65c80d38d0202f609380d3168202f459e88411482159426b412781a6049c5a041718b9e060a069c0d30c4a225c58940d38f82034c29680bd167a05c459d927d0d1e2ce20b8c17101a61f0429688151092209c201933082e32f64069c82501a619cc33b81710b6a1c8c3008719023e0d74295927d162505c659f80bd167a19ec59d40bd83b20a543718171107a02f422483c082e305c40f98b41112e27645ec429583b227320f9d32702e107660b881d9264e2d020ecc6650cda2f620b8c1710a5a19b4069c0d326562cda0b8d8f316862d140b8862513c905c64288b3f02c706f4c5d4127a64e2d12006c187001904663b289c709ed0436415872e81a7005c54d40858f36083c10882091f51011641f8fc48077034c8ed402581522052008c01b049e62ec006c01b2e525cd41279685010a206c1558011004a241401d80452bd60032022c01b2e6a12c4424947d108a49f4004940b008a1d443b084810a0e3f6c28483390b6610ac0b1400d8036241408c8127021a093c15581710902141c006872282e3006c4828119024e20943629616824f1fe41ff410d8232006c08641198036135a01dc0250036092c07e859f279e046438d86e300750096008801b049603f4b9a968510360214b9480250b3e248c4e6803b8eba1d9c413859904dd009600d824f05565cd401d802508660ebc22b840102e216fc47c85190c8e191409381a7090e1d7c2a485c50066237c2c08b5282e3006c127803b004a51f4155801b0da2203c30e8b530a1d00ee0048c6510721b44b6482c0801b00346f840258902141c01240118036093c00886250076006c1278171089227c436286d08077006c12780850496625400881d92e5203f40f9890502e21114424844913e23044391803b28ca121c14a839d0b2a09ba14ad84504dd088e14e8c9083b3006c127801102e211243714171803606bc0ec84808023006c04297292d0a5cd440d824b01fa00441fd81710dc606ba0ecc66909c505c600d80852e525a14b9a881b049603f40088401008a093c15584332d36129c084817100360a520b8d62902e105ce7f287cf1fe505c600d852d1ac605c411181730f9e08347f240d39ec6076482740118036093cc4a80110036519412740118556203c368801b13e2212415d81af1b5e18f4296817d0ff600441fe836901a50aee4f881252a9a1ba431e8710855722dc0de41d789ea23740eb8a70810b5a1421840418212010415d8085095a0b1cba8801b29120b2415587db03510b1ea3d82f9057602140209751003612b422d83af058e0b26b7b81a8858f20540c38b088577042408089ec80830424042821702020be4127824b03122314b2889d90202092c0c48041285e59b404896e911c60aea042c10902020be4415957d294e5074a1296ef0fbe0244b3696510ff20edc04288a700660b1c00d9307291206a43cc89ad0f5a1fe4a6e86752d1624fc28484dd29dd0b1e0d692f5049d0aae16f880482130aac312810885830e5c30e826e85570b0415582f92aa20cccb21845508b6226c07e8217049e0a4441582c70dc60aea163c6d11b3635f42cc83330086590c13d8427097e1cb4ac395852d8e05f431e826e85831b6408442bbad0a0c0a155d8bb02110aa66668b430d3e328214ecc93109e325214acccb034e2822148cd7d108909f65a388cd0bdd09d61ed93f884b75d540fd81f71f3104266be884505f25fec0848bbe846f1e1c2bd42338d562d1a118c8271639089635c86b5053a2a2a0a3ccbb028d082e1058cf50cf633b2105c6830cfa341a0ffc32b09e22dd203ad895022e5a64b368091283a01d20f9c1f30aa6093a0fac27b00d507ce0f9896305b2178c1be89630bc216dc0f98f7f2ac60a643f8807d020203f42bc8b8703ea07fc3ed8c691096165c4c041ff90922efa0fac2170d6a1b720f9c5e300e602a631280a883d72c6459341bd8db215940f581bd020a03f42a041bd8f62061c4c3824b19ae4c740de41eb8db2061c0f5898728c907be2b286a508520b620f5c6d9020a09242b2932718d262ac13740e781ce43fa0e9c7890675071e326874283831a6c57141bd8fb61f4c3c4991083731b3c53d4177897a12ec3df9783081e05446aa4171a1961f3c85c415186c6586a09cd37115b103763a58795282a037417d89250272271206ec795282a0cd419c8281016602d40358902819f214456d40cb99ba2b6a05dd4cb042633f2025c3530725005e73d80170462012c039926100361ae459f404b802e08d4118854b00e6012cb8983a33126267c3e797ef24c232d2025c017046a08c4039801b27de49845c68bf91962029c138940d194a195c0c98f5925ca3cda00bc0bb0cba152c32b80cf014e032c03988390eae1e1400b80dd0c8e0b14c49804b133e1f3c3128d1e81bb20f403983c100365c4c546804b0c4a218c06e96271e31037600d8b3f027e082c04b928512d1012e9f785dc802f20e43c2883d00e64fbcad883a31e32012c0a89291151a4a5cabb8f3f01ba3d0c03f922b1e960fb4148876f002e107c7a28901046e25042898f4682a301cc1d195b11e3220e43ab883d0782))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb4033810f270e33044ed86510bee1f2465740bf886621440f1814514c6044442a86a5105a02f496180c1017e019c39582d7102502fe17780bd186a4d3c48492d714c610cc19f84c1198e1e9414d880b237a0d3cb5482b9017e04fca1c98e881830bbc21992c3186a4d3c484935125ae2ffc5238a4308fe0c243c489a1198e1e9414d893502ce094c42f834f0832105c28a80c125a905160f18851028a10540ab845f079630d405e89350d02331cc4b8cae82af078c5318433067e1304428882d02ad05160f18a6308660cfc260811110a220b40a28157817a1a9442b824f326e45820a2c45f14c60bbc7ef8c35017a328c0ab8141101a331c31b96a8822321544288ccb03c6215440e8c31146e122c0a2811117f61ffc23294751212241c96b935102262d920a2c85524fa0962088d40b077621540f1833f24fa32443d58c3109160e94177881d19860c1440581110e3a204c20a83f5126a23cc41892d726a25e341a7858b10bd044624583a505de1e9447a94512742236414d886d02d20b34210811112d623dc4358e3d146a0d3c0a280eb0d065312089d39707421e94177829b101624d4129944d10da217cb54834f30b60b3420c811301d617cc28a97c683c721540f1882d0d4a2efcbec927d017a09663458c9083c74c9c0f18259024e02f212cc1e310a232bc21e885115c6006c11cc4271fbd078e428932703c620a4571801b0b6e266a0f1d32703c62144177833f086612f4503823917fe268c3bb8cc10e6a00d44098269082a607a11cc82904b22c04a9441e390a2197c9938ae283c3002435a9152830709c43bd88011212241c46988eb215e0c4c44983c902de4e7a094c3a1092a10e2093c6810d1a32ba00bc239077604a40c18017024e10dc00d836b0179060e11c8017024e0eec00d868d017904a600b866d27dd049e9f784370776006c093866d0305005e09480172fde10dc1dd82390036049c1c04129802e5fbc21b83bb0472006c05e812702520df465c4129824e0eec11c801b002e4ca423e845f2fde02f4094868d18a104a61dd801b017a08d409383990c9a0e840c8943103c2242c09488a903c6028c1cd84bd0f660ed41c389b716650e6e21b824f06ca19b40d743998a9a281a00bc239086e0eec00d8017196a02f4093868d19950e063368b0a86ab1f5c343868d1945005e21b83bb0472006c05e812726560d5465c8c7b002e0df6336836b8d3232921aad32b06aa214c6424355886e006c00b866d10a6060a11cc127086e0d54c79823886ab049c571932b06aa10dc56d85db0b6a209430c843e86ab10dc69c8ada824f0eec412837d07020cc4586812715b249f456a868f15ae502c3564127904a0eec1be8331161a0e0400d8505035e210421b8127001220949938849108a49f4bf8875106d601946bd835503360e566208cb487030df41dd859c86fb4c1c4f59327108210dc983812706fa32d43408caa86fb210421b9307024e20941be8adb0b6232646529489263e064c01f8b01109215fc5c687b9072630bc2368141217250b4847437d90824c1c093837d0d0249f4644437da60e2104345812686f310dc56d403d8dae31a401e8cd686eb2b7c151c2a315a50dbe34f8699192d0dae2018b010aa2101a1b4c0bd046a32921aec02d004e049403443598b0a22d21abccaf109e32b21a9cc51109e313a0adc15b12cd0d2e9958c7a867b5cb442240198f7a518c00c40bb867a187c05d856519fa275c60a8c65002206a219ec15b0b7a20a4a65856519fa1f7c0bd942b0a32009c27b801115bd056ea65815b0cca0cf20add6eb0cca4ac492392bb0eae1d7c110884d06960a8c578883902b50d2e33292b10b7a257c00d433da5761f7cb0e86d2829f165427d85fd029e1ca410984f7103622fc19e4337aaa613ec19b434387961c8a19ec5990ec23e1a19bc5bd24860cd60d184f6866301cc271432fafe62d22195d36717790ca63ce90ba84cf0f5ca1d8266864b080c1038fb6860b48e461843038ec21d4419b833885f717e44cd42f7879605f217ac40112310b9e24e8638840b08145ea42df8f9a282c33342d5844212b400d973b0e620b54aad97f3107a55743c883931aee034416f8dfb0d621ae42ea915485c3175466e42df8a3619fc2d542d5849e006ca48821730290b4e0fb8f1684671bbc32541c98392448c7c281c5240907261198f7503923cc2119c1dd0e65013e02783a90fb620ac1198499009e0b541d4955d0db21f643c3932700420b4a16ac04f0fb61cac39d83a913c2116c95b87b105aa51c44ef82211fb60aaa16ac3a90fb620ac119c80f1339013e1198811009e20ac1d48062846720ac027813b137212641d48987071608cc95b9327097e018c1554233875220ac267817c83830ea441584c502f9013e99383a907ca0704027845a83830ea41f281c1256e013e3b09387009d07060e083a907c2010c6bb41c1875220ac16f81c102fa171c36b41c185be0ea41f08043011a0f940e081a505aa0b9c44a822504662a6a0e0c2df03820b82173c3a907c25574a40880f097e335c40c802085c30ea41f083e505765444a40880f13be335c9c386a90515070616f808d07520f941f0973b16560a64112880f19ae5be40e042df87520f84aae86d919ba0a6466e86d90086023459f85ef28e212fc2a68db085ab63140d28b7085a7) (q (ReplayFast.packedGroup 6 0x51ca0b8d47102e20a041d386e3011640e4993898082e351c421383a707c606d407c416d904e4d9c025816d146612da0b6c04b0c2a502c93e89bb2e6a05b47ed8079258e50aa0b6d7352b7e3f6a025c21b266100663af8751104e012c0828018829f5bf42db89a711da09fc6d34145aafa2eaa093c97b2792041a087c2af18360b8a07dd74d02b5034e4f0809331a9001e4f880068193001443840b180120d5a03bc61513b101ce1d486e3001220ac1d487232ea219e4039979d053201dc0048bbf0dfe02c462e8c9481631e1c3d8832e80ef002403b868f11ad01de0048ca110a2328a039c0090cf220ac009872f072d004e5df800980260024a488009002611dc151843700ee0b54039940d16b6002400983a9031501de0099815001101ce009800908ee34ba00bc21b1aed00260048d7700e500260098073086e005c127968b104a002433a82d1029e503443b4073802e002421b8017049e01dc14c4017802e50340398127086e06bc93e80f519ba186401f820a80e7004c03980c90baa337405840c9819201dc05840c980260d0c9a18745173902c621b82a3281a005c0d780d1005e004c41280730c32204440a932b0e4605c413482ed0e8a54f203bd40d0581005e058801700ee004c41283310b9e1754552881480ef004c09382a301a609ac6929890802f004c03980b1002e049c069839326ce10dc00988250192186414c830500ed032621b8013054651c4064834301a1032621b8077897603a200bc0c901620a8c00b86b500ed03261708073002502c607d80b100260a8c08781450192225c40a816d07b21b2c0db8b2882db004c03982a3104a05c43a3414581f6043c42980b1054650346578c51032a0322087c01300e602c415180d3281a10dc5c68c4b194a0c5433b8c7a81f702c409382a3281a10dc6908cb501934394366910a8163098406982a30026049c21b80fb01622e345bf8253032a2e5444b8b9a8163034c08782a304c203ec3e387cf0f86589439c940d086e0ddc0648bbd028a02c46e490ee81f71f3c09382a301a6503421b851b194a214c65794e701620da487740c98546119c17580d3002601cc3269625014620b40ca80fb15f643bc7e181f91212242c469985311520c5c29b853503ca03240b68885111238f4999890f115a1514889880f1736216c34c824283f30a8c0ca80d32c4a10ec24481f9045602f2130c2a3024e503421b8d210729043e087826104e20a8c15882d70c12066ca9c801285af004c15182d72a72156216bd40d086e225c30c829910a611ca158c1270546034ca068437172232ac65a852f056109c609382a301a6503421b934305ae09c45c88cab196a14bc64042d7824e034ca06851b07061e32138c013024e034c21b94e704e22e341298b9484e31f3c15184670ee90986087812701a62dfc6268377177a05160938437189a312c42994e718a1043e21b80d30546043c05e8235171a049c65a8dc9281a0da43e185470695043e151940d0162004c794810f028a0c3487183dd07ae4054130816f059a004c1dd8127281a20b47ef8421120225441388cab0e1a2162138cfdf05ae078644b8814828b034c21b8b8d01a6503405e86811715043e06984370546503405890e91e520c3c135890d0baa043c5c18b8c802f034c9959740802709c421b82a30036093c009812701a6503400b884926ce21141c98751107611f422281e11882146c0c989f8802f049c00b8d7902890b5ea06843716b5049e9938437281a049c16b834f061226021a7c61913810b5e093932908ee5fbc21b882500fa01ec03c82d7264e0c141a1834f1356302c96284b90e150d3e0939329264e1e141a1895d086e50344c0431380f201f42448312868720941a18fde862705643d989ab30310b5e993940d024e10dc1cb82d700f201f4a0682a3265211dc0d78437049e5fbc3c280d3104a1ec44ae89ab0fea4e1c25e8a0702ea0d9407485d514350b5e16b830986120c4a197d3470cde1102189c785113226fc4c38812861310bc81d41278546006c05e8127264e0512093d40d1082049c13843059472266a151c3050612005c56b8abb15c61fdc69e932b24fa0a8a182c01706260c2456b8abb0b6a34f4182431390a60de2184d40d15b210dc33d8ada85cf10bcb2c881b28d9034ebf980d3281a005c5fb82710cf62fd2087d40d035e043a0f1c7bb16bd043e05890f081a7043cbf981e3281a034ca4481ae81a751ecbf9818b0ff20cbc0098437281a0b9c2d8801701a62fda173c479086e50341848327072e0c2437c8437049e5034189984505cd0c2621b824f05ae0c4c1b281570612281a197c82511550c4e25e84bb061351a41d883b300dd0c16412817c85cf281c0588a2c85af503421b839684e310dc00b8bf884d30f2c40a4259acb21f6a129c8532fe62e42102c68b153907ae31d895e83c7005c55d416985ce08120b3c82115b5004e21b80170025055e58c8b1b03d5051600b8bfe827f12fc23084ba8267093c065411382b212e450d410f802e0cba060cc45178e122c61440bf817e4c9c08840bf90a210cc4168857067e10cc0f1815910a2291c5218c35017e07a4088885505de20747698909120e4d5496b9351132a030466387a50536202c49a825310da217c1a796a9059a145407581690e4a04cc3fe88fd02261082060c6a5105a) (ReplayFast.packedGroup 6 0x4443748c4c853f0b0c14f42878d4a0ef2132c6a5260e004a121c2690fed07c630e81dd801a205205dc0bb0025075625883a70dd651c4213840f0b9613fa0e8c1d122c208447e541d183fa601a0e2c3c30e42072c5ae418387520f7a01bc03707ce2aea0bac3fd04c905ae408881505ca45bc97183f307261c546b492e728520a1c2e682f70675051642a82d6826305140988849048504c6098816b1096051405e8169140e0ebc4258cb9036a02f4127817500421cbc44741759ad218641aa416b9092004a098c13126be004a098c145109604c40ab816b2e1232e405e8681195e28c43438ca282d7212c0da854d17fe0bfc5ca8cb90f6602f4571824f326e0814186865f22d24f340c783b7119e0b7c3c38a248263212c0da854d172a1ecc3e0833f017a0fa49c38cc102623144175813d17fe0e840c198d715c504c63d98130828b210405e8495093a126c0b58c4b07320c3c0a28c2e82d702f424a885109361274420827107320c3c17081458f661534098d69b0262081209ed52928e20bec5804131a83a20ac9c38174817302e471041198d62489a084c9251c1503ce378831904d6026e6f9845f0de2026c4868e11012e045c01981ab028a023408486d701da0e0a04dcdf30136025c2ea89610db218f466e81190781026e6f9813d08be1bc40e28c4103aa074487780f30bb2175446584850db21dfc59f816b0bda026c3068131127a160c48f8dd70b5e0a9a0eacc4110fa07c450e8b3e838b37cc43e86f1038a07c405e413d9be6117c43e86f1130a025c08b81ab027a3c640ea8f270baa1b6479286b3167e07f4790808d02120e0a09ec87d0de226140e881dd2156175485486d9012e045c0d690a70d5e4dc42ec83bf18f501be09e806f263909660ce83148237189408d40ab862a035c055411b901e09640098849023653f2148c03f064d02fe05f8bd08237203c08287db00260404082811b049e03d410b84ad096621142e1875f06060c143018de9069607e435a92108383106448e411ba9fa0b7422f824f042e070412782910202041416e845f129e0e046be8d9b0b32203c21382dd08be0414080838106660f346be807b00fa253c25c82e70e5a1d5408d875b099a273c28142918202041422f930705220e0220dc75d0ed23a1a16ec45f101e53f408285c30fb60e8cb79801284eb0b7413a4419820a03f437e42e985d20b52192c3050eca081218ac31515ad01161928044882f2c9487982071fa110563ca94150b4a00ca1d9d4710c5a26e218ac3150107020c0d4437581062b7a18ac315153649f434e8ad4862b21242f2808315be00fc93e837515aa0d5c36c82172ad219c2040c08100f2188c2064139909218740b64083959604e45578083038f2b6c0dcc0bf05a505c611c81708273153416987b3270e020c56d8acb10a22b8c56e8aa90962539c3fe8ac715361a04a24865b02722b4a041c08305a5058e0de880f085a18ac11e87da8107020c3cc8ad515a6071c0dc81628107159456b927d15c61a4404141c78aca2b5c3cc81c715961e8c56e86df0ffa105422f838107661e24c2a8671264e24ec18a869f153510563be883513222624993980515c62abc3d397630c41102e0de81a888070ee432341eda2c207a47f898e903da4b7488b4401875a0eac42e84c713150ffea5086d882db05b436c43fb888a013c94b43db87b64f2422e43f5875a11c21f9c10529f50fc655e941c87df0fbc93e801287df2d5459f8d1f0d2e33fa174ccb117f20ba45c643ed98f60bb44288c8487d7083453e43db85fe507a1eacd6915b5050e124814287a7557c0fc43d18976206425f438f905212a427b402d805200b41c74301860202821e5c7a510165c321e4c84d042e01a20ffc25f05ae0b844458252801300240ff42238012088a010c00900410aa600482a8878b002437d43c180121cf21dec0091475008e00480228773002432043b380122c8a1d1c00916a1098e004826285b3002416c439f801214b20d4c00903510e760048d6287370024283439980122bf21cac00916610676004819c81bf002406f41e78012079a1c6c0091a7d0e0e0048db087030024234437d8012391a1bcc0090abd0dae0048b8486d30024576435780122ada1a9c0091c710d2e0048b86868700246f5433180121572197c00919e50c9e0048bd6862f002422b43158012215a187c0090b590c3600497a4861300249074307801223a2182c00909050bb60048c8285c3002461942d780122f4a16ac009196d0b4e0048ae085a3002461f42b18012305a151c00919890a060048c6c84ff002468842718012313a130c0091a01097e0048c9284a70024650424380123332119c00919c908ae0048cc88417002465642058012121a0fcc0090cf107c61dc81f105a506de0048480832b17245098c0282ab2d3c0d540e9871a26ac183409b81d206dc57b82af03d21bc4083887d04d6212404d815514f22c3c92186d90d7d05560f48af701d227ec0db40e981d207f410490e881d345840f891168137212457b82af03d21bc4083887d04d6259447c809b03ca055405d819501d1079612f856715fd05560aa85bd0c964d24119409b92f6038c2de809a836f2bdc15781e90de2041c43e826b00122c8c6b194a7159506560f48204816f00241a98c4c8127002405b8327012638e20c5c9172e0a))) (q (ReplayFast.packedGroup 6 0x4a416a404994f600e61d18083017a05b40db80392e5205ec0248fbf04063eba024c207041a424201cc3a3036e02dc0068083017a05cc0248207041a44448819091059a03acad8901b007205bc88c85890d6a1f3c721851d028a446a0b9c3a3036e05b405b8083017a3efc1018faf2b6205ec7d081bf02e63be412f8101078100460bd801082db020c05b800d02da03f43f2881482db02dc0b3c0a901061b441274145815202da09cc0b7010602f411a83070253312c0a28139194a312c04180b702ce2fe465c80bd032204a49aa899531c64dc41f64145810602f409c80b717f22124244819108c64d544ca98e30a4104e604180bd027214cc05b8083017a08d41cd80830c5e06bc05e80b7032606dc12790e88273020c05e86990272020c05e868118dd04e65ff8083017a1a04041862f035e02f43a78083017a02dc1ca8659032618bc231935513fa265449198e313b6585c67184e51a5902de1ba831501570d5c09c81a88107006c56583150156020c00d94e7155e06e430a8ada8157006c56583150156539c557816d038d02ae00d8082809702ac02586a5064d012e05580bd064e06a40ce861d00961b62055c0bd096a02fc25980b710aa21143da80ab06d605141b48b8d06e230ba05bc4b3096a12241438845096a0c2425984890f6a02da055c4b3017e04e405540b7817e0b5c13882d505c20a8c17783a5047602da143c309017e0b8414382d705de21143da82a306160d3446c446983f206c49084467817e0c0a009d83d002502fe3e080be88cb301c00940b98172004a0e0c1c1002505ae3e0816a821b0434009417182e2004a230d8c100250f461e8801287f70fec009416382c6004a00cc7c1003103a6074801286270c4c00940d381a6004a1a7c34f002500f601e801283df07bc00942318462004a11bc2370025117659a8012837b06f4009404f809e004a0ecc1d90025074e0e9801288b71aec00940e181c2004a0bcc7c102f110fe21f801288af158c009408f811e004a142c285002511563e0972a88835ffc009423f847e004a143c7c1050d0ed61da8012887b1aa4009443b8aca004a21cd6f9002510de2a68012886b1f8c00941a98f8206a2000c001002510cec338012856f0adc00944318dfa004a215c9e1002510a62f58012833306640094425aff6004a063c0c70025108e318801288433884009441f8a82004a17ec2fd002510664d78012882731a4009438d871a004a1ffc88300250ff64d6801287ef2fcc009427784ee004a1fad71100250806100801287e7153c00943efb172004a1f5c7270025021e0438012806b00d400943df93be004a1e6c81900250f2e4f780128783261c00943bf8d4e004a1ded6dd00250e86c408012873f1f740094399b082004a1c9c72f00250e2ebe8801287131e840094387a64e004a1c1c76d00250d76b31801286b354bc0094355a6f2004a1a8c97300250d063e094de86131f04184406780ce004a0dac1b500250cf699c80128677212c00943378e6a004a18cc72b00250c5e1c58012861f1f44009430d8f66004a181c7af00250bce3d6801285e31e2400942eb8f0e004a173c78300250b963e0839285bf0e1c00942dd8712004a14dc7d90025097e3ed801281f74c9c05fc84924fa02fc19e84ab0536097c16e9307017a03ec34b869317ba04e45ed42dd81f62f2a14dc0fb05ad05160a28bcc851b129c1d783168047079c0118ada82b70c5c4e1876481f702fc93e833f109212b4009823b0272129c05e828d190e30a40a082dd02b603eca0594a3137a323c14d90b50f9e42ca16ec13924fa321c05e869319110a3642484ad017a02fc93e833f002608ec1ff8139094e502c36c973507e6204440a852527b60d6494583770b861bcc34e8b88817f2124256927d017a0a3405f8c8b0d3a326205fc849051a12b493e8013017e02f4009869d10aa094a146c849095a02f493e85b100261a2c05f425f90aa004a05fc85504bd02de46c871f079501deb74828c802702dc00981e900ee18bc1f740b7816e04e493e80be855b20a419b429d874e0a72150c20f07d5024eac980928317062c53c429f90520d7213bd71d054105b60b6884883c7209c0f142658b760fd2115c3510975088e2448a72834f09dc5ad419783d22a4a06cc527106d02de05b8cca817f004c03b86930d2e33b205bc0770d32004e05e80130d4a02dc0d4819d017700741248cfc816f1a94424930702720ab418a4013816e2d040bc801324fa5f64a0580d9320a3f7c39186ad079e569205bcb4105320994009829904560ef4a7380be80ef32ac03b80b7068101de655807700261b8c209844f109102de65585b70eca01de05d8c9f034e2d0403b8cab067a1a1c65a4077802601dc1f481a7091e32ac41480bb045612ec1cf80b70cca497c312940715a2088ca008957074a08ac40e880d0282435486890d71b9a13b42f384ef106620bc9c4897d120e23bc9a7943f1da61a849a283f705e20bcc0cb8a97053d069e05d831505b2004c05d831501ae49f464f8683192102ee65580bb00ed04469b8852b102102ee05d8433034d02ee1f480bb1aee2124bf88221182902ee1f480ba80ef04446558c31105201dc519884880ef08ac665885100ee32d2088ccab193e30c40888ccb0026497c4ac42a7875e1b8a088c5b7067a32d42588bd10456) (q (ReplayFast.packedGroup 6 0x57ac391836f016e075408740b783aa069a042c0072bd600e41468084813320540f8840a810b35dc26b407d807e02f4042887900fa55fc01c407d807e02f404288792569019603280991052209c3f9882b007e5cd4b42807d00f203540bd818702ee09ba03ec827105612ec01c87f1017a5ca412580fd00fa35b41068dbe80cb05240324099807e02f404c8209040e080c6e780891b05026601f80bd1bea083c1088dbf011235b2032c829104e02f456c869915c5011e05f81a8807f29ec003c0c1007e001c43e824f008e00e4032870f016e032c0fc809901b61bc4135830501c22b444d884b10b7225ec49281e281c328542d840db8182032c0fc8065008e00e4127803f000e21f405e82af01b616d47ec872307a6193c6e0840081b700e4387968f10fa26c40c5830501be5a4c03540998196011c003803f00ca093c43e80c1017a02641578b5b03f200e42da8fd90e461c041e9861308020c0426040998182032c0fc8065008e00e401f800710fa2d6c1cb85b51fb21c8c2ff856f080202641af40cb816e011c003803f0e1e0194127887d017a065416286f1055e5a3c98b8378816f04cc032c047007200fc003804d82fe02dc4aa4047800e00fc02680cb161e00fc003887d008e1bc41278065058a0f52032c03f000e01340658b0f00c9032e1d7840702b501961278cdd009a001c02386f1049e00fc43e80bd15b609ac19282f900ca2b441b285570e9d01363fc815b007e048406085b502c2129c5ad4047807e093c05e82af008e001c20380c1049e02f41578047094e16d45ad4047849e00fc0038b0f0196013405e8007049e065c157803f01b6057c4d9807900ca110c53b804681b7013412780bd055e16d40328007007e2c3c05e824f055e21f4221844d28421b1c2d84065800e030401f8b0f03f2093c43e80bd0bbe557c309856f0cce2854233813f2fc90136060824f017a008c20b4007904e1d9c3ae882b007e030402c8adb181237f45ad83970bca160c69885930bf638040268de501ee152c0fc834b000d010e021806d04f6326a021c57b08b2199a01fc0e10072093c0718827017a030406d8065008609946bb8387062a00fc07983050f2a039c293899b0c262232073c8270de216e449281e31bae0a941ee819a81c702f40328043097a12ec1b184d281c303ec19380c1017a093c06d80fb10560194378804305d60384039810d0afa375c20940e1817a093c06080db06b20bac03280431056039c374948d021a13140708dd701c6081403d8b7881cf02f4032804301f612fc1e8835b0825036e0fc834b078d0306301824f0a8620a4060875f0eae02f402180651bae104c0788780818303040908645023e14f401040c18a32152401980c107621b8a060c82910fa150c0b0935d022101f6375826d0812106a026c17b0839012602482a11f6207ec8514015809a01e40ae8015020203f4082807b00fa18fc31e824f03d20a640cf81a3060a037c0198797025a000c42385550a1213442e98a5d01821a0c63b85a11afd000e0ac86b521a647147fb91df000647e2026c015049e037c49d4015820203f4082807b03f20d2c00a81af0426628c14c83050f2e04b402680db16c1005618a810101fa041403d8573175e070c09a8345060a037c00a812d01cd05561a58468820f04940be86c500da25b411b4077888a112423a82f105f220ac37881070ebe055407096bd279201ec1ae844107fe01da0aac2df076a0e641ae92c8828f21240b44139a5ba285c58341299b363f5a091c1db168d043e65786590cae08ca083c2f910560ff41c483da81b327d4b948181285d0336178882b086e038205bc2fb161d020e3b480d88087041c11480bc8017002c3cf4039810600e4021824f035e199405b81670085028e4f880bd021e0b8c08e80a309d5010e02181b7010600e405b839b13e202f40e898af01de1bc408b84f2808706dc041803913e202dc05e839b00862f0c37885ee808712240db80b7010602f40aa8c030c9a0334021812305ca37ecc3483090ee20df49f8837713122ef492c96c4824700e404180b7036e05540b6839b13e202f409485ef315e048c0be4129810600e4021816f01e34d9c1934043819a06dc05b8083007205541cd8bab017a010c14185ef03ee03c409487590ec20d840a340f1811a0e6c8a78f4101e20a2417a8707227a252415f8387097a12ec19f83e906f6231c4994129807202dc1cd81b7010606bc0aa80bd008617bc046828303ee453c7a080f1205a05940668c030c7e2eac4f88245070e12f425d8257067e0fa433382e7051e0f0c1bf4043819a00e404180b702aa0e6c0779383008602740948387097a12ec2048012825302dc0db803901062eac05e860f038a2a2c53d8172819b00e404181af016e06dc0aa8c030c7e0e6cbb689f10322047449280cd02520bc411889b4825305540c8803901de06dc05b808302de04e4167839b14ca162408e8bab15160c9c094855504c105be36c8cfd2c4d033604180392eda24940d780b7036e300c31f8bab13e210940b780cc832306dc01c80b70736020c05e85ef315e27c40924155816e0e6c0db8083007202f4ad8811702a905ce09482b082df35f4199878f231105b60d789f10c7a06520a2c1fb1f46072c77d40eb944234da024c2a103fa08447d54039809200e41d181b71516) (ReplayFast.packedGroup 6 0x93c0f492c50cea5a2c40d801104ea0ccc0258848801f003c127802b03d2006c00f803f003600b4007801f003219d4b45803104aa4b1440d80fd1afa04a46cd802e806300c400d401f8036003c00f80318312299a00fc01b005600640d2800f070200b4b4586750346007c31f92c5103635f4017c3c9064d007eb7e893b134e09ec1c0400f805e006441485b7001e19ac60185e10122136c27b801b003e05f2007c02f003200ac008803110063864b89965b00f2039401a83c500b6067c057846f02ba0a6423d81cd1f9e429c8bf9181001d016e4018011017a04e41654035912e0c9a018c0c1003100be00c802b01821cda00cc019005e172413581f90ae2585c01a801b0056016c1c0802d052200c202dc0bf00e500be070801902f2016c0fc803500560e040bc832729ce225c07a8125005e2494008879500ba23243da816a80bb00ac1c0817900b900fe025944b0701006601a801900770404a7e94dd1029006600c8849064d00660f4804b00760c9c00c8d7c807721141934035849e038401f403183f20f4c059806a805700ec01a8327017e00e4413802b03f2017c44b80f529ce00c41a0805d0e9a04041e994fd15550176092802f0e0a0422018c327017e017c8cb80f4805700ec01a8327010a00c4015805d100e0244532405d817e00e40f5829f049e02aca73840306821052018c327007602fc01c81eb006a00b41c780692eda03d41938849042e2a2a016c031005900ee01a8327017e00e4413803b00ba24ec014814e80bb0c9c41380bf0076539c93e803900b60d040aa805d2a0a382a02ed4dd01b9016e2e48705180500ee1278194806b0c9c00880bf2fe2032c4244011802202a401d94810072038400880e700b6008407980a90076520401c882b006a0174b74810680bb039c371405b815200eca40803907e603cc02e839d006a004412780bd00de300cb8996252fee17bcb13805a807700d402e83051056081401d8006815301740548205060a20ac07b40a9806a004412780a901f227c406a40a98152039e1d783a7007102a607980350022093c3718117035e1c44b6f87ef0dd2173c02d401180ba00d407989f101b60ebc53d801110de625407c86e32a52109cbd396e9088a128c2078b4b299d00465b480f300ba00d44f88011040a00ee1a1813c802303cc01a96e901d6017453d96992d0a036c4dd83af2d36520452280a9001a00441ce803b081e0ad44a280e7077d03ae01a8a7b120a51c40ee40e78612213cc9e406f806a02f403780e7160e012412d84450245039e0e78c0280df017401a80bd012e58940d6814b023a01ba02ec05d01d600d406d80e72d0a5cd402089f5047a2052073ca7b00bb017401a80e700720ebc3718b0a81cf00d407989f101d6039c0b8405d806a03cc4f880eb017a5efc01c976d175606bc375838f0c7a2da40488097049e09f402e8af302d9039ea4083b301cd03ce01a800681d703cc075803501f611d44dd89fd006a03cc15380fb849e00e401f83a70dc503ce53d80eb006a001c06d844512e211d4006957e81d708e43f78038806b03ac01a40e1817e0c9a01ac0e10069038e4978378806b03cc25297170036038c23a882b01f60b9c213916d050a00d419b86c304ba0b1a07dc01b01c603cc2528475105627a407bc8bb28e103ce071801b02e20c12078c38d1301038e00d948101c603ae35297d9314e0672071c01b01c6039ea38817901f1038e0da801b28de22f4a3840e1afb20c9a06dc07d000d03562ea8bb0819f33742ea80ec819707a402540c1810a0c9a055c8290c7a0cd2051c0bd00920c9c1e68393024d022602381570976028c378895a810b4dc493e81b1070d01be0fe820f01d501760f48047009221f4171404785a601740678b69008e0e1402e404780ba011c21d80ce80bb011c1c38ae2808f02ac023831480ab213c1544037817a20ac2f787232619002e02e8085007202241d78b2d0016558c40a400b80ba021401c8089075e1f7c1db8037017a002c5b49494806f021401c805d01120ebc229957d312a041410a81a5048e00dc16d860f29de13f402a4037848e006c42480392afa041401b81f303520c3403782dd06e60adc3814089807255f4c4a8105279a5094bee82e53222291430783870036084c01b841103e5021602e8105010a0ea416492b6810b021405b81050112046c109805d0d4a21241a48258816f0414ab194fd10290226042805d0d4a212412c8615010a084c1238105297a181415d89f3102d021612780d900fb2da40d7405d842e041444d805d2e5101c618682df04560cf2032c1812e51017e127803f835e00fa026c6590cc231e2022c0071aee28a414c403d807a10d2004c1bd1029001e00480450012001c0268d772bd6135a026c03f00ca528c0388fde808b03ecbf84009807e00240bd972900ca001c05e805f008a0134368405f811200e4008828d035210c421d81e4808b00fc02280068013021401f80070012011636794708013021403e803f2d0a5cd405e804501fa017c46180090196259414e825102a1002601f80fd0496230c02f8005021602f4004836f0cb232ba022c085074e019400380bd008a030405b95eb0e46502c05e836f034e043a060c3a700ca001c06080bc81970d9cbc981e4818357ac391836701f60c5205bc0bd008a02141d38065000e)))) (q (q (ReplayFast.packedGroup 6 0x5ec0224019801e00a400c81f8805300a4007802b06620e1c0098007049e006c1f88027000a004425c8159175d00ae0148013000e093c00d83f1004e00140078011070e4aec25c815901a21014ab184130c8d00a60098007049e006c1f8968b0cea009c00b800f05e2004440d82952cb605ec181822e804f003c00982df002e104c1c44007802e004c015800f05e2007c0038667004e104a003c0310026001c00d9751001e1d7c18683b9005100ae0188013000e006cba8801f001e00441c1803d061a2194015403d801e009c1d04031801e0e1a013c00f0026001c00d975105be0e1c0134029800a00440ac84b911f5009e0098005001e0044219802b02b2024c0a64013800a003c0098027000e006c0f7830508ca00a403982c48053001c00d8013060a0ea4b8a801f06a6003c0f7867504360cb40148619069e108c1fb8fda8053001c00d8013060a0ea4b8a800f03de0cb400f8353043a5a2c23280290382104c5d04029800e006c009830507525c5400781ef065a007c1a9821d1056009c0088423102a099c209817d014201aa013c00700260014007801b03de009ca52966b125e00a4182968b07520f8c1ac828a804f006c00983050932003c0f780d101da004c00781ef00360c1423280728027001401e826b0b92589400f802728aa00c4003800f002200fc216842f036a010412f81d9101e0c643638a8101ea004c18984b90299010603096cf29b100fe0028027001e0f9c409833709cd00f60188027000a003cb45803d02025374a7e89dd066e205a01ec00f070e007c0139455007a003c18680312d16009c00f80050022023c08d965929fa108c07e8a8106d900c6003802f801e07ba013c01b000d007e002800f003e009c069826a804f009c102800f01a6003c00f8005058a29ec013830508860cec0394027803e1dac3b08769001e10f41c4802706420c6c100802b800a004425c815906c9009e007801f000a09ac18e831f08c1007e002800f000e006c0f7801f004e00bc0154027804e007e007800703de007c00280070036003c0f78031005500f6002801109720e044a54031acb20cb4082956307ce48c440b402facb25112015c00f0855009e007831b0855007e182800f05fe0cb4215401d83de001a002c007003600741e780050b9e005c0be401d800a175440a40198826180a00bc00f03690016002801704e60074002812b002d001600380050db2001400786a5070e18540ce40058022006408a8005044e001a002c0172cb6001497c81e68033003c0da89e2802f001c00d801f121a0f6400c8027000e006c00f890d07b2003c00b838b1fbe5c044c040278dae007e0078017007a005c00782eb29ca10a200bc017000d00665628814802f005c00d890d07b200640088057044d005e00b801db08e0b6200bc01d0302006400d800f258a007c2da801707ba0c9429387690881005e00d85b50eca003c01383811d5e2a9400b40278106109200bc1e9001e13a400b81c8803f00640c092c5139a003c1c3801e80474b1400fc41f130100764e6804d0416195c1764019800a006410c89cd06964cc416c4019800a27341a58cfd05b1003e0078019003e007441580bf0046001c53d8625312a1b441d485cf02f9008e352819d028633f200fc019001e0044a2b80bb0229007635280db2662035a00cc019001e036c35280d7003e092400e401f801e006406d86a519fa035a00cc00f003202fc00786a5003e07a400d83f1033a012c2bb80bf001e1a9400f819d00221f7c0a1401f8046007c00786cf017e2da4058809900aa0af405e4023801e5cd400f86cf004603f42064023817e00441d4800f16d2001cb7497352d0a20ac011942f01b20f9421780410516206c0eb817d024a093437b84f9027e1c8c1374023801e2da405f80b1000e5ba400887df2d0a02f4a168475089611542f481470d3264f4194401f8e86003a00cc6d90c4a003e1938019001e02fc44b80230cea5a2c017801f103600d40c087f904c60f4a00fc02f003e008c05f800f060a225c00d8019005600a401380310ff200843ca806d007d00c605f8305104e05f4452826303f2030ca7383408057209c00d80310b7200ac28c81f880630c14413801b10ba13dc0108795006200fe2e6857a80630c143ca875f0b9e16ec03580432cb2037a017c01f004619d405f800f060a225c413801b005e1e5451780310cce14ec29f885d09ee00d40fa8c9b258a59640c083e2806b5a2c33a881b0302038a018d4e5016a1032017c01f24fa03d444b8019108a1d7c201833103620462015c52702fa10042ef4023803e140407a401f800e006600c8841064d00560088217023600547bf401980320c9c00780bf007218641214019864e007c0c7800f08be004441380bf060a049401180bd049e4c34c5781ab060e027c015827f05a20a0400c880d02820fe48518293096e4a54188872c8057008c05e868704a5008e05f818f002249f4a7382d7065e24249a881ff28160a8a00fc855064e03444f8800f017e225c0d780390b6e0bdc40a4019802232e405f849106561234617400f81c2003c00f8011003200e41e7802b064e209c0be80630dc616d42e781151aea03d40ef81af00460322015c01f001e00e41e7801902f20da40be806308d6173c6b482d48033006400fc1e1064d0066193800f0302) (q (ReplayFast.packedGroup 6 0x69410a8022800700140c08001312a0ea44158723001e0cec0329519049e107c5b4826e8003001400780390006005400083cb00e900060018005002a04bc41480011b2600c400c801d001e00449b880952cb65c4c08184130c860e242ea84b9087e1c2a00ac0050002006401c800f0022005400f87df079609542118019006200746bb80d1001e00441898a28802b005400185b70062006400e88290072175449d83ab02f9007e00a93710b6e20a40188019003a003c00f843f0531007e0678002802b001400181170366025c04f800f087200547ef80190062260200ac019001e001400181170366027c00a84350662025c04e80312c7625dc68481d3070210e475787231301005600298a30006006401c800f03f20bac0284003801e06d4002800f003e0c3400a80031c32040c1fa9712802b003c1868001000a0bac00a87cd08320bf414d835501d1000e00f803100320074001802103f25e4430c81108043218c001c0310032000c00f8021003a000401c8005001e03440138c03079606ec9628255301609dc49d8980804f003c00f80310032000c01083bd0702007401c800503f202ac54584d9079606ec05c40218072003c18283d70769007e01880190006007401c800f003e00843f68a3102ea019c01382ad11a1009e01880110972056401c8019000610b4007811b101e21ec4ad810304bd008601880190006004425c8159007210b400e8001000a003c0ae80d11452046c407870b04be115c07f839107fe61d200fc0310032000c0028039024a06cc04b800f013e10e4216801131460acc03386ad1301005646480048007205400e8005001e000c1828619003e558ca6e80150826364200fc01d00061864002800100220574007830505e2037c01c801f06f253e419087f30ff20eb41cf895f071212e4ae6822c803f0074001861901a20014000801102ba037c18281e900720eec007801f004220a431f838902b212e463f81990d6e014c8518653205d008630c801f001e03c200fc01d0006186406880df12760b0200ec24f0025000e01c83e107560004002800f002207a4001801d18061f7c1e581bb2ac65a2c49d8413084208fc0ac8bad0662248200ec03907c20eac1d6800512765e12001c1e900720f841d687f30002001400780110e1218640ae80d1003a000c00f97132cb60e2413c401f8c3207a406882250007001400080110c32057401c800f079606ecab1968b08422eb4001401d8ba61fcc002800f05d619ac50c87052a25000601c800f00fe10bc0008305011e04ec01c40018022003c178803100020b7c0ac8433007210bc002801d061e06d40108189030a007c46487f912be031448d895a8043299c01c401f87c60c8c1f0401d807210bc4094001801e00c401c842f0032000418c8629102d0066007800503de01f2000c6290002004c007807f000a004400c80d1003a087c110845b0225007601c842f031900660408038800300e4217807900fe001400780110fbe0f2c0c481810376093c19d8dc703d2088c59796fb0032198c0008346803300e421781e9001e0cec1118a2b0d62034200bc059000a003c20980ed03f2174c2e3823729f205f2009c011002612ec0098005002e045cc57801128ae012405e40178026004425d8017002600e4002976d175606bc05e8049012e0e3a00bc00500262eac05e800f0022587407792dd27be4c345e1829700fe179400b8019060a055c03882b3028a45248b9915b015a3d0c7e682c3026e24f450d860c8033004400984ba802f0014009801113e20222009c00f0022004c003800f000a004c222804f073a004400b844f006d005e53d800f000a004c222808d082600441e889f10de2113c00b80211805005e0078005011a00441ef835d0826025c222804f022e0fec0d688e126d61c7432680cf05d1004e00289f1017a29ec0078011002e0064a2b9297252201e47ef8049013603340988012803302f400b8005001e004400c820500ee0074024401994f602f400b8005001e006421b9425010e4f240248005002200767a892dc803300144f880bd00220e74098895b01221bc4939807903d9005e007804f08be50741d4800513e229ec0988723002702f400289f114f6003c008930d009213ac00982eb014a104c0514013817a0fb40538b8d0d0e2e22003c437097d0016007801d001e004c1788005000e006400b853b09b616e4a1e8f7f0bbd005e0098007049e006c1f88027001e004400b83870971005e0098007049e006c1f88027001e004400b838702b1005e01680290032001c12780130ba6005cb4982190089005e003824f0036004c00880272d16003c178801f002e00a400c85690cce0bcc15c96fb046200f42e68383000a00ac0198153130100b600c8013000e093c00d83f1003e0014020885d007e00b413d803501be596415240418032001c127800f00260bc429f9693287a08647bf8044807f0064003824f0036003c01994c92ac63dfc20980c6807b4be400c402b90ba111a014c0192e0200a400c8007049e006c009801f005600fc15283d7007900fe0158013000e093c00d83f1000a038ca6e8268807b007c00b800f00320e0c1c3803b9fbe2602015c0290026001c00782f1003e00ec19c4029816e001a00cc013000e093c00d83f1004e003c00883870972056400c92c52ac6) (ReplayFast.packedGroup 3 0x17441f54007800a000c10b8011001e0e1c00340098002001400182170022003c1c384bf088a036400582df0739000e0008005001e0044001800d0032041400481bb049e5a2c00d83f114060e441d483e3061a0dcc93683512551002600c800f03de5ca40c48008803300340018001000a003c12f8019003a0fbc01083a9283a007c1f14021801a009200fd8ed16d25ba200ec02f0033003c209800d000200140dd824f067610e40d2803a801b004400287df0002003c006818702360054a8c81a5260e058c2118675258a10c47ed8980802b046c00781bd049d000e0028181000262541d4882b0e46003c19d800305b2))) (q (ReplayFast.packedGroup 2 0x22c155400b800e00040079307033a0014001804f088a0ea400897690e1603fc0678a7e8013001c000800f260e0674001804f14f6000400281a50006005c15540078006004c0008003000a003c02784450675000e000882b000a003c0088003042e11142278451002a0e1c0048007004250bc0c18df308ba) (q (ReplayFast.packedGroup 1 0x13a002c001000a001c0d083a90006003c008804f0896111400489c9069e3f7c30c807b0846099c18683170481002600780070012002c16e83170006) (ReplayFast.packedGroup 0 0x11c0018001003600c4009400180060004007800508ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39573 : (runProg 6 (evenMask 217) (s39573,get4 s39573 0) p39573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h96 h104 h106 h111 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39573 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2955 57),Z7017,(R u1 Z5 1)⟩,⟨Z717,Z4368,(R Z7712 u104 104),Z717⟩,⟨Z1372,Z5352,Z1372,Z1372⟩,⟨(R (R Z2238 u111 111) u123 123),Z6276,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩⟩,⟨⟨(R u68 Z172 68),Z3382,(R Z7152 u104 104),(R u68 Z172 68)⟩,⟨Z901,Z4652,Z901,Z901⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5594 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u47 Z2405 47),Z6486,(R u47 Z2405 47),(R u47 Z2405 47)⟩⟩,⟨⟨(R u68 Z371 68),Z3587,Z7332,(R u68 Z371 68)⟩,⟨(R u117 Z1065 117),(R Z4868 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1808,Z5736,Z1808,Z1808⟩,⟨(R Z2610 u122 122),Z6732,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u68 Z583 68),Z3854,Z7469,(R u68 Z583 68)⟩,⟨(R Z1208 u32 32),Z5107,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z1976 u104 104),Z6064,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2763 53),(R Z6850 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 (R u53 Z3122 53) 57),(R Z7062 u104 104),(R u65 Z25 65)⟩,⟨Z743,(R (R Z4441 u32 32) u96 96),(R Z7803 u104 104),Z743⟩,⟨(R (R Z1420 u32 32) u60 60),Z5423,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u124 Z2276 124),Z6324,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z225,Z3428,Z7192,Z225⟩,⟨Z944,(R Z4744 u78 78),Z944,Z944⟩,⟨(R Z1578 u32 32),(R (R Z5623 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u47 Z2421 47),Z6542,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨(R u65 Z428 65),Z3651,Z7365,(R u65 Z428 65)⟩,⟨Z1110,Z4913,Z1110,Z1110⟩,⟨(R u4 Z1838 4),Z5821,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2669,Z6755,Z2669,Z2669⟩⟩,⟨⟨Z639,(R (R Z3923 u32 32) u96 96),Z7513,Z639⟩,⟨(R u57 Z1242 57),Z5141,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,Z6122,Z2032,Z2032⟩,⟨(R u53 Z2817 53),Z6891,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3211,(R Z7089 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z782 u32 32),(R (R Z4464 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1474,Z5493,Z1474,Z1474⟩,⟨Z2339,Z6374,Z2339,Z2339⟩⟩,⟨⟨Z289,Z3495,(R Z7242 u104 104),Z289⟩,⟨(R u4 Z976 4),(R Z4794 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1605,(R (R Z5642 u32 32) u96 96),Z1605,Z1605⟩,⟨(R u64 Z2468 64),Z6602,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z512,Z3732,Z7407,Z512⟩,⟨Z1134,(R (R Z4987 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u117 Z1909 117),Z5966,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2722 53),Z6783,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z658,Z4080,Z7593,Z658⟩,⟨Z1302,Z5228,Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z6174,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,Z6923,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3323,Z7119,(R u4 Z156 4)⟩,⟨(R u65 Z845 65),Z4550,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1505,Z5552,Z1505,Z1505⟩,⟨Z2368,(R Z6426 u104 104),Z2368,Z2368⟩⟩,⟨⟨Z332,Z3546,(R Z7279 u104 104),Z332⟩,⟨(R u68 Z1013 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z1749 106),Z5691,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6656 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z545,Z3783,Z7444,Z545⟩,⟨Z1169,Z5028,Z1169,Z1169⟩,⟨Z1947,Z6016,Z1947,Z1947⟩,⟨(R u117 Z2745 117),Z6818,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z675,(R (R Z4204 u32 32) u96 96),Z7655,Z675⟩,⟨(R Z1337 u122 122),Z5267,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6226,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2917 57),Z6966,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z3013 57),Z7041,(R u1 Z11 1)⟩,⟨(R u47 Z721 47),Z4380,(R Z7748 u104 104),(R u47 Z721 47)⟩,⟨Z1384,Z5382,Z1384,Z1384⟩,⟨Z2242,Z6294,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z176 1),Z3388,(R Z7161 u104 104),(R u1 Z176 1)⟩,⟨Z911,Z4668,Z911,Z911⟩,⟨Z1553,(R (R Z5600 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u47 Z2409 47),Z6500,(R u47 Z2409 47),(R u47 Z2409 47)⟩⟩,⟨⟨Z387,Z3594,Z7336,Z387⟩,⟨Z1076,(R Z4881 u78 78),Z1076,Z1076⟩,⟨Z1816,Z5794,Z1816,Z1816⟩,⟨Z2623,Z6737,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z590 68),Z3873,(R Z7477 u104 104),(R u68 Z590 68)⟩,⟨Z1215,(R (R Z5118 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u47 Z1986 47),Z6076,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2783 117),(R Z6857 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u117 Z3148 117) 121),Z7070,(R u65 Z29 65)⟩,⟨(R Z754 u111 111),(R (R Z4445 u32 32) u96 96),(R Z7838 u104 104),(R Z754 u111 111)⟩,⟨(R u124 Z1429 124),(R (R Z5432 u32 32) u96 96),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6332,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩⟩,⟨⟨Z249,Z3456,Z7197,Z249⟩,⟨Z952,(R (R (R Z4755 u32 32) u78 78) u96 96),Z952,Z952⟩,⟨Z1593,(R (R Z5627 u32 32) u96 96),Z1593,Z1593⟩,⟨(R u47 Z2456 47),Z6550,(R u47 Z2456 47),(R u47 Z2456 47)⟩⟩,⟨⟨Z440,Z3677,(R Z7377 u104 104),Z440⟩,⟨Z1117,Z4959,Z1117,Z1117⟩,⟨(R u68 Z1859 68),Z5837,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2694 124),Z6764,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z645,(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7525 u104 104),Z645⟩,⟨(R u121 Z1268 121),Z5165,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2052,Z6136,Z2052,Z2052⟩,⟨(R u53 Z2821 53),Z6901,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z7101 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z793,(R (R Z4468 u32 32) u96 96),Z793,Z793⟩,⟨Z1479,(R (R Z5513 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2346,Z6382,Z2346,Z2346⟩⟩,⟨⟨Z304,Z3503,Z7250,Z304⟩,⟨(R u4 Z984 4),(R Z4812 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1692 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6610,Z2472,Z2472⟩⟩,⟨⟨Z518,Z3738,Z7414,Z518⟩,⟨Z1151,Z4994,Z1151,Z1151⟩,⟨(R u117 Z1917 117),Z5978,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),(R Z6787 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z662,Z4116,Z7601,Z662⟩,⟨Z1313,(R (R Z5238 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u106 Z2164 106),Z6194,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u64 Z2876 64),Z6934,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3337,Z7128,(R u68 Z160 68)⟩,⟨Z864,Z4594,Z864,Z864⟩,⟨Z1509,Z5564,Z1509,Z1509⟩,⟨Z2377,Z6436,Z2377,Z2377⟩⟩,⟨⟨(R u4 Z339 4),Z3563,Z7297,(R u4 Z339 4)⟩,⟨(R u53 Z1027 53),(R Z4842 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1765,Z5718,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6674,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z3789,Z7449,(R u4 Z554 4)⟩,⟨Z1176,Z5035,Z1176,Z1176⟩,⟨Z1955,Z6036,Z1955,Z1955⟩,⟨(R u117 Z2750 117),(R Z6823 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z705,(R (R Z4261 u32 32) u96 96),Z7665,Z705⟩,⟨Z1341,Z5297,Z1341,Z1341⟩,⟨Z2193,Z6242,Z2193,Z2193⟩,⟨(R u57 Z2927 57),Z6975,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R Z7047 u104 104),(R u1 Z15 1)⟩,⟨(R u47 Z725 47),(R (R Z4426 u32 32) u96 96),(R Z7755 u104 104),(R u47 Z725 47)⟩,⟨(R Z1392 u123 123),Z5396,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2267 u60 60),Z6306,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u65 Z206 65),Z3415,Z7178,(R u65 Z206 65)⟩,⟨Z916,Z4706,Z916,Z916⟩,⟨Z1567,(R (R Z5604 u32 32) u96 96),Z1567,Z1567⟩,⟨(R u47 Z2413 47),(R Z6510 u104 104),(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨(R u1 Z398 1),Z3611,Z7343,(R u1 Z398 1)⟩,⟨Z1093,(R Z4887 u78 78),Z1093,Z1093⟩,⟨(R u4 Z1825 4),Z5800,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,Z6743,Z2645,Z2645⟩⟩,⟨⟨Z602,Z3877,Z7492,Z602⟩,⟨(R Z1229 u96 96),(R (R Z5123 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2022,Z6086,Z2022,Z2022⟩,⟨(R u117 Z2787 117),(R Z6869 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 Z3173 64),(R Z7076 u104 104),(R u65 Z33 65)⟩,⟨Z758,(R (R Z4449 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1441 u96 96),(R (R Z5439 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u47 Z2299 47),Z6350,(R u47 Z2299 47),(R u47 Z2299 47)⟩⟩,⟨⟨Z258,Z3471,Z7206,Z258⟩,⟨Z961,(R Z4773 u78 78),Z961,Z961⟩,⟨Z1597,(R (R Z5632 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u64 (R u47 Z2460 47) 64),Z6562,(R u64 (R u47 Z2460 47) 64),(R u64 (R u47 Z2460 47) 64)⟩⟩,⟨⟨(R Z464 u42 42),Z3692,(R Z7386 u104 104),(R Z464 u42 42)⟩,⟨Z1122,Z4975,Z1122,Z1122⟩,⟨(R u53 Z1874 53),Z5849,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2700 124),Z6770,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4016 u78 78),(R Z7553 u104 104),(R Z649 u78 78)⟩,⟨(R u121 Z1276 121),(R (R Z5195 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z6146 u104 104),Z2083,Z2083⟩,⟨(R u117 Z2835 117),Z6908,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u64 Z3267 64),Z7109,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z808 u78 78) u96 96),Z4512,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1487,(R (R Z5520 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2351,Z6406,Z2351,Z2351⟩⟩,⟨⟨Z316,Z3530,Z7258,Z316⟩,⟨(R u4 Z990 4),(R Z4825 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1706,Z5656,Z1706,Z1706⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6630 u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z531,Z3756,Z7425,Z531⟩,⟨Z1156,Z5004,Z1156,Z1156⟩,⟨Z1931,Z5994,Z1931,Z1931⟩,⟨(R u117 Z2737 117),Z6793,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z666,(R (R Z4137 u32 32) u96 96),(R Z7621 u104 104),Z666⟩,⟨Z1319,(R (R Z5243 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u106 Z2171 106),Z6202,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2892,Z6942,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3352,Z7135,(R u68 Z164 68)⟩,⟨Z882,Z4616,Z882,Z882⟩,⟨Z1519,Z5583,Z1519,Z1519⟩,⟨(R u106 Z2385 106),Z6460,(R u106 Z2385 106),(R u106 Z2385 106)⟩⟩,⟨⟨(R u4 Z346 4),Z3575,Z7302,(R u4 Z346 4)⟩,⟨(R u53 Z1041 53),(R Z4848 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1787,Z5724,Z1787,Z1787⟩,⟨Z2582,Z6716,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z561 4),Z3805,(R Z7455 u104 104),(R u4 Z561 4)⟩,⟨Z1180,Z5041,Z1180,Z1180⟩,⟨Z1968,Z6044,Z1968,Z1968⟩,⟨(R u53 Z2755 53),(R Z6833 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u47 Z709 47),Z4286,Z7683,(R u47 Z709 47)⟩,⟨Z1355,(R (R Z5340 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u47 Z2200 47),Z6256,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u121 Z2940 121),Z6992,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z7057,(R u65 Z21 65)⟩,⟨Z736,(R (R Z4436 u32 32) u96 96),(R Z7783 u104 104),Z736⟩,⟨Z1397,Z5402,Z1397,Z1397⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6314,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3422,Z7186,(R u65 Z213 65)⟩,⟨Z930,Z4720,Z930,Z930⟩,⟨Z1571,(R (R Z5618 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u47 Z2417 47),Z6526,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨(R u65 Z421 65),Z3641,(R Z7356 u104 104),(R u65 Z421 65)⟩,⟨Z1103,(R Z4899 u78 78),Z1103,Z1103⟩,⟨(R u4 Z1833 4),Z5816,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2661 u123 123),Z6749,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z615,Z3889,Z7504,Z615⟩,⟨(R Z1233 u96 96),Z5129,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6108,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u53 Z2807 53),Z6884,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3205 u122 122) u128 128),Z7082,(R u4 (R u1 Z37 1) 4)⟩,⟨Z773,(R (R Z4454 u32 32) u96 96),Z773,Z773⟩,⟨Z1470,Z5457,Z1470,Z1470⟩,⟨Z2320,Z6364,Z2320,Z2320⟩⟩,⟨⟨(R Z276 u78 78),Z3488,Z7228,(R Z276 u78 78)⟩,⟨Z968,(R Z4780 u78 78),Z968,Z968⟩,⟨(R Z1601 u96 96),(R (R Z5637 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 (R u47 Z2464 47) 64),Z6582,(R u64 (R u47 Z2464 47) 64),(R u64 (R u47 Z2464 47) 64)⟩⟩,⟨⟨(R u106 Z476 106),Z3726,Z7399,(R u106 Z476 106)⟩,⟨Z1126,(R (R Z4980 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u117 Z1900 117),Z5915,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2707 124),Z6779,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z654,(R Z4044 u78 78),(R Z7582 u104 104),Z654⟩,⟨Z1282,Z5214,Z1282,Z1282⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6156,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2845 117),Z6915,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u64 (R (R Z3286 u32 32) u60 60) 64),Z7113,(R u4 Z152 4)⟩,⟨(R u1 Z814 1),Z4528,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1497,Z5534,Z1497,Z1497⟩,⟨Z2358,Z6416,Z2358,Z2358⟩⟩,⟨⟨Z327,Z3539,(R Z7266 u104 104),Z327⟩,⟨(R u68 Z1006 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z1740 106),Z5680,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6638,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z540,Z3776,Z7434,Z540⟩,⟨Z1161,Z5021,Z1161,Z1161⟩,⟨Z1939,(R Z6006 u104 104),Z1939,Z1939⟩,⟨(R u117 Z2741 117),Z6802,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z670,Z4156,(R Z7646 u104 104),Z670⟩,⟨Z1326,Z5251,Z1326,Z1326⟩,⟨(R u106 Z2180 106),(R Z6212 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6950,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3359,Z7141,(R u68 Z168 68)⟩,⟨Z892,Z4624,Z892,Z892⟩,⟨Z1535,(R (R Z5590 u32 32) u96 96),Z1535,Z1535⟩,⟨(R Z2398 u78 78),(R Z6472 u104 104),(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u4 Z353 4),Z3582,Z7316,(R u4 Z353 4)⟩,⟨(R u117 Z1058 117),(R Z4853 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1799,Z5731,Z1799,Z1799⟩,⟨Z2602,Z6721,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z574 68),Z3830,(R Z7462 u104 104),(R u68 Z574 68)⟩,⟨(R Z1203 u32 32),(R (R Z5075 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z1972 u104 104),Z6054,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2759 53),Z6843,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z713,(R (R Z4320 u32 32) u96 96),(R Z7699 u104 104),Z713⟩,⟨Z1367,(R (R Z5345 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2219,Z6266,Z2219,Z2219⟩,⟨(R u121 Z2944 121),Z7004,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3010 57),(R Z7022 u104 104),(R u1 Z6 1)⟩,⟨(R u47 Z718 47),(R (R Z4369 u32 32) u96 96),(R Z7719 u104 104),(R u47 Z718 47)⟩,⟨Z1373,Z5356,Z1373,Z1373⟩,⟨(R Z2239 u123 123),Z6278,(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨(R u68 Z173 68),Z3384,Z7154,(R u68 Z173 68)⟩,⟨Z903,Z4654,Z903,Z903⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5596 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2406 47),Z6494,(R u47 Z2406 47),(R u47 Z2406 47)⟩⟩,⟨⟨(R u68 Z372 68),Z3589,Z7333,(R u68 Z372 68)⟩,⟨(R u117 Z1067 117),(R Z4869 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1813,Z5737,Z1813,Z1813⟩,⟨(R Z2611 u122 122),Z6733,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z586 68),Z3861,Z7470,(R u68 Z586 68)⟩,⟨Z1209,Z5108,Z1209,Z1209⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u117 Z2780 117),Z6851,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u53 Z3123 53) 57),Z7063,(R u65 Z26 65)⟩,⟨Z745,(R (R Z4442 u32 32) u96 96),(R Z7818 u104 104),Z745⟩,⟨Z1422,Z5424,Z1422,Z1422⟩,⟨(R u124 Z2278 124),(R Z6326 u104 104),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z228,Z3430,Z7193,Z228⟩,⟨Z947,(R Z4749 u78 78),Z947,Z947⟩,⟨Z1590,(R (R Z5624 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u47 Z2424 47),Z6544,(R u47 Z2424 47),(R u47 Z2424 47)⟩⟩,⟨⟨(R u65 Z430 65),Z3671,Z7366,(R u65 Z430 65)⟩,⟨Z1113,(R (R Z4924 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u68 Z1848 68),Z5822,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2672,(R Z6758 u104 104),Z2672,Z2672⟩⟩,⟨⟨Z640,Z3970,(R Z7516 u104 104),Z640⟩,⟨(R u57 Z1244 57),Z5157,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2033,Z6126,Z2033,Z2033⟩,⟨(R u53 Z2818 53),Z6892,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 (R u47 Z3221 47) 64),Z7091,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z783 u32 32),(R (R Z4465 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1475,Z5505,Z1475,Z1475⟩,⟨(R Z2342 u111 111),Z6376,(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨Z301,Z3498,Z7243,Z301⟩,⟨(R u4 Z978 4),(R Z4797 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1663 1),(R (R Z5643 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2469,Z6604,Z2469,Z2469⟩⟩,⟨⟨Z514,Z3733,Z7411,Z514⟩,⟨Z1135,(R (R Z4989 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u117 Z1911 117),Z5970,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2724 53),Z6784,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z659,Z4088,Z7597,Z659⟩,⟨Z1305,Z5234,Z1305,Z1305⟩,⟨(R u121 Z2126 121),Z6176,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z2868 64),(R Z6926 u104 104),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3325,(R Z7122 u104 104),(R u4 Z157 4)⟩,⟨(R u65 Z849 65),Z4552,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1506,Z5558,Z1506,Z1506⟩,⟨(R Z2370 u42 42),(R Z6428 u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩⟩,⟨⟨Z333,Z3547,Z7293,Z333⟩,⟨(R u68 Z1015 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z1752 106),Z5692,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6658 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z546,Z3784,Z7446,Z546⟩,⟨Z1172,Z5029,Z1172,Z1172⟩,⟨Z1948,Z6022,Z1948,Z1948⟩,⟨(R u117 Z2747 117),Z6819,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z676,Z4212,Z7656,Z676⟩,⟨(R Z1338 u122 122),Z5277,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6234,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z2918 57),Z6967,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z3014 57),Z7042,(R u1 Z12 1)⟩,⟨Z722,(R (R Z4421 u32 32) u96 96),Z7749,Z722⟩,⟨(R Z1389 u123 123),Z5383,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2263 u42 42) u60 60),Z6298,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3390,Z7163,(R u1 Z180 1)⟩,⟨Z913,Z4672,Z913,Z913⟩,⟨Z1564,(R (R Z5601 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u47 Z2410 47),Z6502,(R u47 Z2410 47),(R u47 Z2410 47)⟩⟩,⟨⟨(R u1 Z389 1),Z3595,(R Z7337 u104 104),(R u1 Z389 1)⟩,⟨Z1077,(R Z4882 u78 78),Z1077,Z1077⟩,⟨Z1817,Z5795,Z1817,Z1817⟩,⟨Z2634,Z6738,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z592 68),Z3874,Z7479,(R u68 Z592 68)⟩,⟨Z1218,(R (R Z5119 u32 32) u96 96),Z1218,Z1218⟩,⟨Z1990,(R Z6078 u104 104),Z1990,Z1990⟩,⟨(R u117 Z2784 117),Z6859,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 (R u117 Z3149 117) 121),Z7071,(R u65 Z30 65)⟩,⟨(R Z755 u111 111),(R (R Z4446 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u124 Z1430 124),(R (R Z5434 u32 32) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2285 124),Z6334,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z250,Z3458,Z7198,Z250⟩,⟨Z954,(R Z4756 u78 78),Z954,Z954⟩,⟨Z1594,(R (R Z5628 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u64 (R u47 Z2457 47) 64),Z6552,(R u64 (R u47 Z2457 47) 64),(R u64 (R u47 Z2457 47) 64)⟩⟩,⟨⟨Z452,Z3679,Z7379,Z452⟩,⟨Z1118,Z4965,Z1118,Z1118⟩,⟨(R u68 Z1860 68),Z5839,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2697 124),Z6767,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7527,(R Z646 u78 78)⟩,⟨(R u121 Z1270 121),Z5171,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2054,Z6138,Z2054,Z2054⟩,⟨(R u53 Z2822 53),Z6902,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3261 u111 111) u128 128),Z7103,(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z805 u78 78) u96 96),Z4486,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1481,(R (R Z5514 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2347 u111 111),Z6386,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨Z306,Z3505,(R Z7251 u104 104),Z306⟩,⟨(R u4 Z986 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1698 65),(R (R Z5649 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2473 64),Z6612,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z519,Z3739,Z7419,Z519⟩,⟨Z1153,Z4995,Z1153,Z1153⟩,⟨Z1924,Z5981,Z1924,Z1924⟩,⟨(R u53 Z2732 53),Z6788,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z663,Z4118,Z7608,Z663⟩,⟨Z1315,(R (R Z5239 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u106 Z2166 106),Z6196,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u64 Z2877 64),Z6936,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3339,(R Z7131 u104 104),(R u68 Z161 68)⟩,⟨Z873,Z4596,Z873,Z873⟩,⟨Z1510,Z5565,Z1510,Z1510⟩,⟨(R u106 Z2379 106),Z6442,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u4 Z340 4),Z3566,Z7298,(R u4 Z340 4)⟩,⟨(R u53 Z1032 53),(R Z4843 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1768,Z5720,Z1768,Z1768⟩,⟨Z2560,Z6682,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z555 4),Z3792,Z7451,(R u4 Z555 4)⟩,⟨Z1177,Z5036,Z1177,Z1177⟩,⟨Z1957,Z6038,Z1957,Z1957⟩,⟨(R u117 Z2751 117),Z6825,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z706,(R (R Z4262 u32 32) u96 96),(R Z7667 u104 104),Z706⟩,⟨Z1346,Z5309,Z1346,Z1346⟩,⟨(R u47 Z2194 47),Z6246,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2928 57),(R Z6976 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7049,(R u1 Z16 1)⟩,⟨Z732,(R (R Z4428 u32 32) u96 96),(R Z7757 u104 104),Z732⟩,⟨(R Z1393 u123 123),Z5397,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6308,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z207 65),Z3417,Z7179,(R u65 Z207 65)⟩,⟨Z917,Z4708,Z917,Z917⟩,⟨Z1568,(R (R Z5606 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u47 Z2414 47),(R Z6512 u104 104),(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨(R u1 Z402 1),Z3613,(R Z7347 u104 104),(R u1 Z402 1)⟩,⟨Z1098,(R Z4888 u78 78),Z1098,Z1098⟩,⟨(R u4 Z1827 4),Z5801,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z6744,Z2649,Z2649⟩⟩,⟨⟨Z603,Z3878,Z7497,Z603⟩,⟨(R Z1230 u96 96),(R (R Z5125 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6094,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2788 117),(R Z6870 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3174 64),Z7077,(R u65 Z34 65)⟩,⟨Z760,(R (R Z4450 u32 32) u96 96),Z760,Z760⟩,⟨Z1447,(R (R Z5441 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2300,Z6354,Z2300,Z2300⟩⟩,⟨⟨Z264,Z3472,Z7215,Z264⟩,⟨Z964,(R Z4775 u78 78),Z964,Z964⟩,⟨Z1598,(R (R Z5633 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u47 Z2461 47),Z6570,(R u47 Z2461 47),(R u47 Z2461 47)⟩⟩,⟨⟨(R Z466 u42 42),Z3694,Z7388,(R Z466 u42 42)⟩,⟨Z1123,Z4977,Z1123,Z1123⟩,⟨(R u53 Z1879 53),Z5852,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2701 124),(R Z6773 u104 104),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4023 u78 78),(R Z7572 u104 104),(R Z650 u78 78)⟩,⟨(R u121 Z1277 121),Z5202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z6148 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2836 117),Z6910,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 Z3272 64),Z7110,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z809 u96 96),Z4520,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨Z2352,Z6410,Z2352,Z2352⟩⟩,⟨⟨Z317,Z3531,(R Z7259 u104 104),Z317⟩,⟨(R u68 Z999 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1712,Z5657,Z1712,Z1712⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z6632 u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨Z532,Z3757,(R Z7428 u104 104),Z532⟩,⟨Z1157,Z5005,Z1157,Z1157⟩,⟨Z1933,Z5998,Z1933,Z1933⟩,⟨(R u117 Z2738 117),Z6794,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z667,(R (R Z4138 u32 32) u96 96),Z7633,Z667⟩,⟨Z1320,(R (R Z5245 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u106 Z2173 106),Z6206,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z2906 u104 104) u128 128),Z6944,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3353,Z7137,(R u68 Z165 68)⟩,⟨Z885,Z4618,Z885,Z885⟩,⟨Z1520,Z5586,Z1520,Z1520⟩,⟨(R u106 Z2386 106),Z6462,(R u106 Z2386 106),(R u106 Z2386 106)⟩⟩,⟨⟨(R u4 Z347 4),Z3577,Z7303,(R u4 Z347 4)⟩,⟨(R u53 Z1043 53),(R Z4850 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1790,Z5725,Z1790,Z1790⟩,⟨Z2583,Z6717,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z563 4),Z3806,Z7456,(R u4 Z563 4)⟩,⟨Z1181,Z5053,Z1181,Z1181⟩,⟨Z1969,Z6046,Z1969,Z1969⟩,⟨(R u53 Z2756 53),Z6835,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z710,Z4296,Z7688,Z710⟩,⟨Z1358,(R (R Z5341 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2204,Z6258,Z2204,Z2204⟩,⟨(R u121 Z2941 121),(R Z6995 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3105,Z7058,(R u65 Z22 65)⟩,⟨Z737,(R (R Z4437 u32 32) u96 96),Z7787,Z737⟩,⟨(R Z1415 u32 32),Z5403,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2273,Z6316,Z2273,Z2273⟩⟩,⟨⟨(R u65 Z214 65),Z3424,Z7189,(R u65 Z214 65)⟩,⟨Z935,(R (R (R Z4738 u32 32) u78 78) u96 96),Z935,Z935⟩,⟨Z1572,(R (R Z5619 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u47 Z2418 47),Z6534,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨(R u65 Z422 65),Z3642,Z7357,(R u65 Z422 65)⟩,⟨Z1104,(R Z4903 u78 78),Z1104,Z1104⟩,⟨(R u4 Z1834 4),Z5817,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2665 u123 123),Z6751,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z620,Z3890,(R Z7506 u104 104),Z620⟩,⟨(R Z1234 u96 96),Z5131,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6110,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u53 Z2808 53),Z6885,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3206 u122 122) u128 128),Z7085,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z779 u32 32),(R (R Z4456 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1471,Z5481,Z1471,Z1471⟩,⟨Z2326,Z6366,Z2326,Z2326⟩⟩,⟨⟨(R Z279 u78 78),Z3489,Z7229,(R Z279 u78 78)⟩,⟨Z969,(R (R (R Z4786 u32 32) u78 78) u96 96),Z969,Z969⟩,⟨(R Z1602 u96 96),(R (R Z5638 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2465,Z6586,Z2465,Z2465⟩⟩,⟨⟨(R u106 Z482 106),Z3727,Z7400,(R u106 Z482 106)⟩,⟨Z1127,(R (R Z4982 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u117 Z1903 117),Z5927,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2709 124),Z6780,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z655,(R (R Z4069 u32 32) u96 96),Z7584,Z655⟩,⟨Z1288,Z5215,Z1288,Z1288⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6162,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2846 117),Z6917,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u64 (R (R Z3287 u32 32) u60 60) 64),Z7114,(R u4 Z153 4)⟩,⟨Z833,Z4536,Z833,Z833⟩,⟨Z1498,Z5535,Z1498,Z1498⟩,⟨Z2362,Z6418,Z2362,Z2362⟩⟩,⟨⟨Z328,Z3540,Z7268,Z328⟩,⟨(R u68 Z1008 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z1743 106),Z5685,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6640,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨Z541,Z3778,Z7435,Z541⟩,⟨Z1163,Z5022,Z1163,Z1163⟩,⟨Z1942,(R Z6008 u104 104),Z1942,Z1942⟩,⟨(R u117 Z2742 117),Z6808,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z671,Z4162,Z7648,Z671⟩,⟨Z1328,Z5259,Z1328,Z1328⟩,⟨(R (R u106 Z2183 106) u122 122),Z6214,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R Z2910 u104 104) u128 128),Z6952,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3372,Z7143,(R u68 Z169 68)⟩,⟨Z895,Z4644,Z895,Z895⟩,⟨Z1544,(R (R Z5591 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u47 Z2402 47),Z6474,(R u47 Z2402 47),(R u47 Z2402 47)⟩⟩,⟨⟨(R u68 Z361 68),Z3583,Z7320,(R u68 Z361 68)⟩,⟨(R u117 Z1059 117),(R Z4854 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1802,Z5732,Z1802,Z1802⟩,⟨(R Z2607 u122 122),Z6722,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u68 Z577 68),Z3833,Z7463,(R u68 Z577 68)⟩,⟨Z1205,(R (R Z5089 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z1973 u104 104),Z6058,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2760 53),Z6844,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u47 Z714 47),Z4328,Z7700,(R u47 Z714 47)⟩,⟨Z1368,(R (R Z5348 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2224,(R Z6270 u104 104),Z2224,Z2224⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7005,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3011 57),(R Z7023 u104 104),(R u1 Z7 1)⟩,⟨Z719,(R (R Z4370 u32 32) u96 96),Z7737,Z719⟩,⟨Z1375,Z5366,Z1375,Z1375⟩,⟨(R (R Z2240 u111 111) u123 123),Z6280,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩⟩,⟨⟨(R u68 Z174 68),Z3385,(R Z7158 u104 104),(R u68 Z174 68)⟩,⟨Z905,Z4658,Z905,Z905⟩,⟨(R Z1551 u78 78),(R (R Z5597 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u47 Z2407 47),Z6496,(R u47 Z2407 47),(R u47 Z2407 47)⟩⟩,⟨⟨(R u68 Z377 68),Z3591,Z7334,(R u68 Z377 68)⟩,⟨(R u117 Z1069 117),(R Z4875 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1814,Z5789,Z1814,Z1814⟩,⟨Z2613,Z6734,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z587 68),Z3866,(R Z7474 u104 104),(R u68 Z587 68)⟩,⟨Z1211,(R (R Z5115 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u47 Z1982 47),Z6070,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2781 117),Z6852,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 (R u117 Z3136 117) 121),Z7064,(R u65 Z27 65)⟩,⟨Z748,(R (R Z4443 u32 32) u96 96),(R Z7819 u104 104),Z748⟩,⟨Z1423,Z5430,Z1423,Z1423⟩,⟨(R u124 (R u106 Z2280 106) 124),(R Z6328 u104 104),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩⟩,⟨⟨Z242,Z3441,Z7194,Z242⟩,⟨Z948,(R Z4750 u78 78),Z948,Z948⟩,⟨Z1591,(R (R Z5625 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2454,(R Z6546 u104 104),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z431 65),Z3674,(R Z7371 u104 104),(R u65 Z431 65)⟩,⟨Z1114,(R (R Z4939 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u68 Z1853 68),Z5831,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2692 u60 60),Z6759,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z641,(R Z3987 u78 78),Z7518,Z641⟩,⟨(R u57 Z1248 57),Z5158,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2038,Z6130,Z2038,Z2038⟩,⟨(R u53 Z2819 53),(R Z6895 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z3258 u111 111) u123 123) u128 128),Z7097,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z784 u32 32),(R (R Z4466 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1476,(R (R Z5510 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2344 u111 111),(R Z6378 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨Z302,Z3500,Z7244,Z302⟩,⟨(R u4 Z980 4),(R Z4799 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1674 1),(R (R Z5645 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u64 Z2470 64),(R Z6606 u104 104),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z515,Z3735,Z7412,Z515⟩,⟨Z1137,(R (R Z4990 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u117 Z1913 117),Z5972,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z6785,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z660,Z4104,(R Z7599 u104 104),Z660⟩,⟨Z1309,(R (R Z5235 u32 32) u96 96),Z1309,Z1309⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2873 64),Z6928,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3331,Z7123,(R u4 Z158 4)⟩,⟨(R u65 Z851 65),Z4590,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1507,Z5559,Z1507,Z1507⟩,⟨(R u106 Z2375 106),Z6430,(R u106 Z2375 106),(R u106 Z2375 106)⟩⟩,⟨⟨Z334,Z3548,Z7295,Z334⟩,⟨(R u68 Z1016 68),(R Z4838 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z1755 106),Z5707,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6666 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z3786,(R Z7447 u104 104),(R u4 Z548 4)⟩,⟨Z1173,Z5032,Z1173,Z1173⟩,⟨Z1949,Z6030,Z1949,Z1949⟩,⟨(R u117 Z2748 117),Z6820,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z677,Z4220,(R Z7661 u104 104),Z677⟩,⟨(R Z1339 u122 122),Z5291,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2189,Z6236,Z2189,Z2189⟩,⟨(R u57 Z2920 57),Z6972,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z3015 57),Z7043,(R u1 Z13 1)⟩,⟨(R u47 Z723 47),(R (R Z4422 u32 32) u96 96),Z7750,(R u47 Z723 47)⟩,⟨(R Z1390 u123 123),Z5389,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2264 u42 42),Z6300,(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨(R u1 Z186 1),Z3412,Z7173,(R u1 Z186 1)⟩,⟨Z914,Z4692,Z914,Z914⟩,⟨Z1565,(R (R Z5602 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u47 Z2411 47),Z6506,(R u47 Z2411 47),(R u47 Z2411 47)⟩⟩,⟨⟨(R u1 Z392 1),Z3596,Z7339,(R u1 Z392 1)⟩,⟨Z1088,(R Z4883 u78 78),Z1088,Z1088⟩,⟨Z1818,Z5797,Z1818,Z1818⟩,⟨Z2635,Z6739,Z2635,Z2635⟩⟩,⟨⟨Z595,Z3875,Z7489,Z595⟩,⟨Z1221,(R (R Z5120 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u47 Z1995 47),(R Z6080 u104 104),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2785 117),(R Z6863 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3158,Z7072,(R u65 Z31 65)⟩,⟨(R Z756 u111 111),(R (R Z4447 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u124 Z1435 124),(R (R Z5435 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2287 124),Z6336,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z251,Z3469,Z7200,Z251⟩,⟨Z956,(R Z4761 u78 78),Z956,Z956⟩,⟨Z1595,(R (R Z5630 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u47 Z2458 47),Z6554,(R u47 Z2458 47),(R u47 Z2458 47)⟩⟩,⟨⟨Z461,Z3689,(R Z7383 u104 104),Z461⟩,⟨Z1119,(R (R Z4966 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u68 Z1864 68),Z5842,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2698,Z6768,Z2698,Z2698⟩⟩,⟨⟨(R Z647 u78 78),(R Z4004 u78 78),Z7535,(R Z647 u78 78)⟩,⟨(R u121 Z1271 121),Z5176,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2055,Z6142,Z2055,Z2055⟩,⟨(R u117 Z2833 117),Z6905,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3263 u111 111) u123 123),Z7107,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z806 u78 78),Z4488,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1484,(R (R Z5517 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2348,Z6394,Z2348,Z2348⟩⟩,⟨⟨Z310,Z3527,Z7252,Z310⟩,⟨(R u4 Z987 4),(R Z4819 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1700 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2474 64),Z6614,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z525,Z3741,Z7423,Z525⟩,⟨Z1154,Z5000,Z1154,Z1154⟩,⟨Z1925,Z5986,Z1925,Z1925⟩,⟨(R u53 Z2735 53),Z6789,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z664,Z4120,(R Z7612 u104 104),Z664⟩,⟨Z1316,(R (R Z5240 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u106 Z2167 106),Z6197,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2878,Z6937,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3341,Z7132,(R u68 Z162 68)⟩,⟨Z877,Z4604,Z877,Z877⟩,⟨Z1517,Z5570,Z1517,Z1517⟩,⟨(R u106 Z2380 106),Z6454,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u4 Z341 4),Z3568,Z7299,(R u4 Z341 4)⟩,⟨(R u53 Z1036 53),(R Z4844 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1776,Z5721,Z1776,Z1776⟩,⟨Z2576,Z6694,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z557 4),Z3799,Z7453,(R u4 Z557 4)⟩,⟨Z1178,Z5038,Z1178,Z1178⟩,⟨Z1959,Z6040,Z1959,Z1959⟩,⟨(R u117 Z2752 117),Z6827,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z707,(R (R Z4264 u32 32) u96 96),(R Z7674 u104 104),Z707⟩,⟨Z1347,(R (R Z5327 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u47 Z2196 47),Z6250,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2929 57),Z6978,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7053,(R u1 Z18 1)⟩,⟨Z733,(R (R Z4433 u32 32) u96 96),Z7759,Z733⟩,⟨Z1394,Z5399,Z1394,Z1394⟩,⟨(R u106 Z2269 106),Z6310,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u65 Z208 65),Z3418,(R Z7182 u104 104),(R u65 Z208 65)⟩,⟨Z922,Z4714,Z922,Z922⟩,⟨Z1569,(R (R Z5607 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u47 Z2415 47),Z6518,(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨(R u65 Z415 65),Z3620,Z7349,(R u65 Z415 65)⟩,⟨Z1100,(R Z4890 u78 78),Z1100,Z1100⟩,⟨(R u4 Z1828 4),Z5806,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,Z6746,Z2658,Z2658⟩⟩,⟨⟨Z609,Z3879,Z7502,Z609⟩,⟨Z1231,(R (R Z5126 u32 32) u96 96),Z1231,Z1231⟩,⟨(R (R Z2025 u104 104) u111 111),Z6102,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u117 Z2789 117),(R Z6872 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨Z35,Z3183,Z7078,Z35⟩,⟨Z762,(R (R Z4452 u32 32) u96 96),Z762,Z762⟩,⟨Z1450,(R (R Z5442 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u47 Z2306 47),Z6358,(R u47 Z2306 47),(R u47 Z2306 47)⟩⟩,⟨⟨Z270,Z3475,(R Z7221 u104 104),Z270⟩,⟨Z966,(R Z4776 u78 78),Z966,Z966⟩,⟨Z1599,(R (R Z5634 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u64 (R u47 Z2462 47) 64),(R Z6578 u104 104),(R u64 (R u47 Z2462 47) 64),(R u64 (R u47 Z2462 47) 64)⟩⟩,⟨⟨Z469,Z3696,Z7393,Z469⟩,⟨Z1124,Z4978,Z1124,Z1124⟩,⟨(R u53 Z1885 53),Z5859,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2703 124),Z6774,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z651,(R Z4024 u78 78),Z7574,Z651⟩,⟨(R u121 Z1279 121),(R (R Z5209 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6150,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2843 117),(R Z6911 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3278 64),Z7111,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z810 u78 78) u96 96),Z4524,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1495,Z5525,Z1495,Z1495⟩,⟨Z2356,Z6412,Z2356,Z2356⟩⟩,⟨⟨Z321,Z3534,Z7260,Z321⟩,⟨(R u68 Z1002 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1734 u42 42),Z5661,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6634,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z535,Z3763,Z7429,Z535⟩,⟨Z1158,Z5008,Z1158,Z1158⟩,⟨Z1935,Z6002,Z1935,Z1935⟩,⟨(R u117 Z2739 117),Z6796,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z668,(R (R Z4140 u32 32) u96 96),(R Z7637 u104 104),Z668⟩,⟨Z1322,(R (R Z5246 u32 32) u96 96),Z1322,Z1322⟩,⟨(R u106 Z2175 106),Z6208,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2907 u128 128),Z6946,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3355,(R Z7139 u104 104),(R u68 Z166 68)⟩,⟨Z887,Z4620,Z887,Z887⟩,⟨Z1531,(R (R Z5587 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2388,Z6466,Z2388,Z2388⟩⟩,⟨⟨(R u4 Z351 4),Z3579,Z7305,(R u4 Z351 4)⟩,⟨(R u117 Z1053 117),(R Z4851 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1796,Z5728,Z1796,Z1796⟩,⟨Z2585,Z6718,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z564 4),Z3809,Z7457,(R u4 Z564 4)⟩,⟨Z1182,Z5056,Z1182,Z1182⟩,⟨Z1970,Z6050,Z1970,Z1970⟩,⟨(R u53 Z2757 53),Z6839,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z711,Z4310,(R Z7691 u104 104),Z711⟩,⟨Z1363,(R (R Z5343 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u47 Z2207 47),Z6260,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2942 121),Z6997,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 (R u53 Z3110 53) 57),Z7059,(R u65 Z23 65)⟩,⟨Z739,(R (R Z4438 u32 32) u96 96),Z7792,Z739⟩,⟨(R Z1418 u60 60),Z5417,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2274 124),Z6318,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3425,Z7190,(R u65 Z218 65)⟩,⟨Z938,(R Z4740 u78 78),Z938,Z938⟩,⟨Z1573,(R (R Z5620 u32 32) u96 96),Z1573,Z1573⟩,⟨(R u47 Z2419 47),Z6536,(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R u65 Z424 65),Z3644,Z7358,(R u65 Z424 65)⟩,⟨Z1105,Z4907,Z1105,Z1105⟩,⟨(R u4 Z1836 4),Z5818,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,Z6752,Z2666,Z2666⟩⟩,⟨⟨Z637,Z3891,Z7508,Z637⟩,⟨Z1235,Z5133,Z1235,Z1235⟩,⟨(R Z2029 u111 111),Z6114,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2809 53),Z6886,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3207 u122 122) u128 128),Z7086,(R u4 (R u1 Z39 1) 4)⟩,⟨Z780,(R (R Z4461 u32 32) u96 96),Z780,Z780⟩,⟨Z1472,Z5487,Z1472,Z1472⟩,⟨Z2328,Z6368,Z2328,Z2328⟩⟩,⟨⟨(R Z280 u78 78),Z3491,(R Z7232 u104 104),(R Z280 u78 78)⟩,⟨Z970,(R Z4787 u78 78),Z970,Z970⟩,⟨(R Z1603 u96 96),(R (R Z5639 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u64 Z2466 64),Z6588,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R Z487 u78 78),Z3729,Z7401,(R Z487 u78 78)⟩,⟨Z1128,(R (R Z4983 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u117 Z1905 117),Z5958,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 Z2710 124),Z6781,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z656,(R (R Z4070 u32 32) u96 96),Z7588,Z656⟩,⟨Z1299,(R (R Z5222 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u121 Z2121 121),Z6170,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),Z6920,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u64 (R (R Z3289 u32 32) u60 60) 64),Z7116,(R u4 Z154 4)⟩,⟨(R u65 Z840 65),Z4538,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1499,Z5541,Z1499,Z1499⟩,⟨Z2363,Z6422,Z2363,Z2363⟩⟩,⟨⟨Z329,Z3543,(R Z7272 u104 104),Z329⟩,⟨(R u68 Z1010 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1744,Z5687,Z1744,Z1744⟩,⟨Z2507,Z6646,Z2507,Z2507⟩⟩,⟨⟨Z543,Z3780,Z7439,Z543⟩,⟨Z1164,Z5025,Z1164,Z1164⟩,⟨Z1945,Z6010,Z1945,Z1945⟩,⟨(R u117 Z2743 117),(R Z6812 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z672,(R (R Z4201 u32 32) u96 96),Z7650,Z672⟩,⟨Z1331,Z5261,Z1331,Z1331⟩,⟨(R (R u106 Z2185 106) u122 122),Z6218,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z6953 u104 104),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3373,(R Z7146 u104 104),(R u68 Z170 68)⟩,⟨Z897,Z4650,Z897,Z897⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5592 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u47 Z2403 47),Z6478,(R u47 Z2403 47),(R u47 Z2403 47)⟩⟩,⟨⟨(R u68 Z365 68),Z3585,(R Z7326 u104 104),(R u68 Z365 68)⟩,⟨(R u117 Z1062 117),(R Z4855 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1803,Z5733,Z1803,Z1803⟩,⟨(R Z2608 u122 122),(R Z6725 u104 104),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u68 Z580 68),Z3835,Z7464,(R u68 Z580 68)⟩,⟨(R Z1206 u32 32),Z5095,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z1974 u104 104),Z6060,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2761 53),Z6846,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u47 Z715 47),Z4336,Z7701,(R u47 Z715 47)⟩,⟨Z1369,(R (R Z5350 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2230,(R Z6272 u104 104),Z2230,Z2230⟩,⟨(R u57 Z2951 57),Z7009,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3012 57),Z7038,(R u1 Z9 1)⟩,⟨(R u47 Z720 47),(R (R Z4372 u32 32) u96 96),Z7744,(R u47 Z720 47)⟩,⟨Z1379,Z5368,Z1379,Z1379⟩,⟨(R (R Z2241 u111 111) u123 123),Z6286,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩⟩,⟨⟨Z175,Z3386,(R Z7159 u104 104),Z175⟩,⟨Z908,Z4660,Z908,Z908⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5599 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u47 Z2408 47),Z6498,(R u47 Z2408 47),(R u47 Z2408 47)⟩⟩,⟨⟨(R Z384 u104 104),Z3593,Z7335,(R Z384 u104 104)⟩,⟨Z1070,(R Z4876 u78 78),Z1070,Z1070⟩,⟨Z1815,Z5792,Z1815,Z1815⟩,⟨Z2622,Z6736,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z589 68),Z3868,(R Z7475 u104 104),(R u68 Z589 68)⟩,⟨Z1212,(R (R Z5116 u32 32) u96 96),Z1212,Z1212⟩,⟨Z1984,Z6074,Z1984,Z1984⟩,⟨(R u117 Z2782 117),Z6854,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u117 Z3142 117) 121),Z7068,(R u65 Z28 65)⟩,⟨(R Z753 u111 111),(R (R Z4444 u32 32) u96 96),(R Z7833 u104 104),(R Z753 u111 111)⟩,⟨(R u124 Z1424 124),(R (R Z5431 u32 32) u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6330,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩⟩,⟨⟨Z248,Z3451,(R Z7196 u104 104),Z248⟩,⟨Z950,(R Z4754 u78 78),Z950,Z950⟩,⟨Z1592,(R (R Z5626 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u47 Z2455 47),(R Z6548 u104 104),(R u47 Z2455 47),(R u47 Z2455 47)⟩⟩,⟨⟨Z436,Z3675,Z7373,Z436⟩,⟨Z1116,(R (R Z4953 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u68 Z1854 68),Z5834,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,Z6760,Z2693,Z2693⟩⟩,⟨⟨Z644,(R (R (R Z3997 u32 32) u78 78) u96 96),Z7522,Z644⟩,⟨(R u121 Z1265 121),Z5164,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2044,Z6134,Z2044,Z2044⟩,⟨(R u53 Z2820 53),Z6897,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3259 u123 123) u128 128),Z7098,Z88⟩,⟨Z791,(R (R Z4467 u32 32) u96 96),Z791,Z791⟩,⟨Z1478,(R (R Z5512 u32 32) u96 96),Z1478,Z1478⟩,⟨(R Z2345 u111 111),(R Z6380 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨Z303,Z3501,Z7248,Z303⟩,⟨(R u4 Z982 4),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1689 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2471 64),(R Z6608 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z517,Z3737,Z7413,Z517⟩,⟨Z1146,Z4991,Z1146,Z1146⟩,⟨(R u117 Z1914 117),Z5974,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),Z6786,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z661,Z4108,Z7600,Z661⟩,⟨Z1310,(R (R Z5236 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u106 Z2163 106),Z6182,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u64 Z2874 64),Z6932,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3335,Z7124,(R u68 Z159 68)⟩,⟨Z859,Z4592,Z859,Z859⟩,⟨Z1508,Z5562,Z1508,Z1508⟩,⟨Z2376,Z6434,Z2376,Z2376⟩⟩,⟨⟨(R u4 Z335 4),Z3550,Z7296,(R u4 Z335 4)⟩,⟨Z1023,(R Z4841 u78 78),Z1023,Z1023⟩,⟨Z1761,Z5717,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6668 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z3787,Z7448,(R u4 Z551 4)⟩,⟨Z1175,Z5034,Z1175,Z1175⟩,⟨Z1950,Z6034,Z1950,Z1950⟩,⟨(R u117 Z2749 117),Z6822,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z678,Z4226,Z7663,Z678⟩,⟨(R Z1340 u122 122),Z5294,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2191,Z6238,Z2191,Z2191⟩,⟨(R u57 Z2926 57),Z6973,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3098 124),Z7044,(R u1 Z14 1)⟩,⟨(R u47 Z724 47),(R (R Z4425 u32 32) u96 96),(R Z7754 u104 104),(R u47 Z724 47)⟩,⟨(R Z1391 u123 123),Z5390,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2265 u42 42) u60 60),Z6302,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3413,Z7176,(R u65 Z202 65)⟩,⟨Z915,Z4694,Z915,Z915⟩,⟨Z1566,(R (R Z5603 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u47 Z2412 47),Z6508,(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨(R u1 Z396 1),Z3606,Z7341,(R u1 Z396 1)⟩,⟨Z1090,(R Z4885 u78 78),Z1090,Z1090⟩,⟨(R u4 Z1822 4),Z5798,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,(R Z6742 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z599,Z3876,Z7491,Z599⟩,⟨Z1224,(R (R Z5121 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2016,Z6082,Z2016,Z2016⟩,⟨(R u117 Z2786 117),Z6865,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3170 64),Z7073,(R u65 Z32 65)⟩,⟨(R Z757 u111 111),(R (R Z4448 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u124 Z1436 124),(R (R Z5436 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2295,Z6342,Z2295,Z2295⟩⟩,⟨⟨Z257,Z3470,Z7205,Z257⟩,⟨Z958,(R (R (R Z4771 u32 32) u78 78) u96 96),Z958,Z958⟩,⟨Z1596,(R (R Z5631 u32 32) u96 96),Z1596,Z1596⟩,⟨(R u47 Z2459 47),Z6556,(R u47 Z2459 47),(R u47 Z2459 47)⟩⟩,⟨⟨(R Z462 u42 42),Z3691,(R Z7384 u104 104),(R Z462 u42 42)⟩,⟨Z1121,Z4972,Z1121,Z1121⟩,⟨Z1871,Z5843,Z1871,Z1871⟩,⟨Z2699,Z6769,Z2699,Z2699⟩⟩,⟨⟨(R Z648 u78 78),(R Z4008 u78 78),Z7542,(R Z648 u78 78)⟩,⟨(R u121 Z1274 121),Z5177,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2056,Z6144,Z2056,Z2056⟩,⟨(R u117 Z2834 117),Z6907,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u64 Z3266 64),Z7108,(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z807 u78 78) u96 96),Z4510,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1485,(R (R Z5519 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2350,Z6402,Z2350,Z2350⟩⟩,⟨⟨Z315,Z3528,Z7253,Z315⟩,⟨(R u4 Z989 4),(R Z4824 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1703 65),Z5655,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,Z6622,Z2493,Z2493⟩⟩,⟨⟨Z526,Z3749,Z7424,Z526⟩,⟨Z1155,Z5003,Z1155,Z1155⟩,⟨Z1929,Z5990,Z1929,Z1929⟩,⟨(R u53 Z2736 53),Z6791,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z665,Z4128,(R Z7619 u104 104),Z665⟩,⟨Z1317,(R (R Z5241 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u106 Z2169 106),Z6200,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u64 Z2879 64),(R Z6940 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3351,Z7133,(R u68 Z163 68)⟩,⟨Z879,Z4608,Z879,Z879⟩,⟨Z1518,Z5571,Z1518,Z1518⟩,⟨Z2382,Z6458,Z2382,Z2382⟩⟩,⟨⟨(R u4 Z345 4),Z3574,(R Z7301 u104 104),(R u4 Z345 4)⟩,⟨(R u53 Z1038 53),(R Z4847 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1782,Z5723,Z1782,Z1782⟩,⟨Z2581,Z6713,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z560 4),Z3801,Z7454,(R u4 Z560 4)⟩,⟨Z1179,Z5040,Z1179,Z1179⟩,⟨Z1967,Z6042,Z1967,Z1967⟩,⟨(R u53 Z2754 53),Z6829,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z708,Z4272,(R Z7676 u104 104),Z708⟩,⟨Z1349,Z5339,Z1349,Z1349⟩,⟨Z2198,Z6254,Z2198,Z2198⟩,⟨(R u121 Z2939 121),(R Z6986 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7056,(R u65 Z20 65)⟩,⟨Z734,(R (R Z4434 u32 32) u96 96),(R Z7782 u104 104),Z734⟩,⟨Z1396,Z5401,Z1396,Z1396⟩,⟨(R u106 Z2270 106),Z6312,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u65 Z212 65),Z3420,Z7184,(R u65 Z212 65)⟩,⟨Z926,Z4717,Z926,Z926⟩,⟨Z1570,(R (R Z5617 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u47 Z2416 47),Z6520,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨(R u65 Z418 65),Z3633,Z7353,(R u65 Z418 65)⟩,⟨Z1101,(R Z4894 u78 78),Z1101,Z1101⟩,⟨(R u4 Z1831 4),Z5813,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2660 u123 123),Z6748,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z611,Z3881,Z7503,Z611⟩,⟨(R Z1232 u96 96),Z5127,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2026 u104 104),Z6106,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2805,Z6874,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3204,Z7080,(R u4 (R u1 Z36 1) 4)⟩,⟨Z771,(R (R Z4453 u32 32) u96 96),Z771,Z771⟩,⟨Z1469,Z5456,Z1469,Z1469⟩,⟨(R u47 Z2308 47),Z6362,(R u47 Z2308 47),(R u47 Z2308 47)⟩⟩,⟨⟨(R Z275 u78 78),Z3486,Z7223,(R Z275 u78 78)⟩,⟨Z967,(R Z4777 u78 78),Z967,Z967⟩,⟨(R Z1600 u96 96),(R (R Z5636 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u47 Z2463 47),(R Z6580 u104 104),(R u47 Z2463 47),(R u47 Z2463 47)⟩⟩,⟨⟨(R u106 Z470 106),Z3725,Z7398,(R u106 Z470 106)⟩,⟨Z1125,(R (R Z4979 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u53 Z1891 53),Z5903,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2706 124),Z6775,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z653,(R Z4036 u78 78),Z7579,Z653⟩,⟨(R u121 Z1280 121),Z5213,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6154,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2844 117),Z6913,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 (R Z3285 u60 60) 64),(R Z7112 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z811,Z4526,Z811,Z811⟩,⟨Z1496,Z5533,Z1496,Z1496⟩,⟨Z2357,Z6414,Z2357,Z2357⟩⟩,⟨⟨Z322,Z3538,Z7261,Z322⟩,⟨(R u68 Z1004 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1736 u42 42),Z5673,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6636,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z538,Z3775,Z7430,Z538⟩,⟨Z1160,Z5011,Z1160,Z1160⟩,⟨Z1937,Z6004,Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z6797,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z669,Z4148,Z7643,Z669⟩,⟨Z1325,Z5247,Z1325,Z1325⟩,⟨(R u106 Z2177 106),(R Z6210 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2908 u104 104),Z6949,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3357,Z7140,(R u68 Z167 68)⟩,⟨Z888,Z4622,Z888,Z888⟩,⟨Z1533,(R (R Z5589 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u106 Z2391 106),(R Z6470 u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u4 Z352 4),Z3581,Z7307,(R u4 Z352 4)⟩,⟨(R u117 Z1056 117),(R Z4852 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1797,Z5730,Z1797,Z1797⟩,⟨Z2599,Z6719,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z566 4),Z3823,Z7459,(R u4 Z566 4)⟩,⟨Z1186,(R (R Z5060 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z1971 u104 104),Z6052,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2758 53),(R Z6842 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4318 u32 32) u96 96),Z7693,(R u47 Z712 47)⟩,⟨Z1364,(R (R Z5344 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2217,Z6262,Z2217,Z2217⟩,⟨(R u121 Z2943 121),(R Z7003 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 (R u53 Z3116 53) 57),Z7061,(R u65 Z24 65)⟩,⟨Z742,(R (R Z4440 u32 32) u96 96),(R Z7797 u104 104),Z742⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5418 u32 32) u96 96),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2275,Z6322,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z219 65),Z3427,Z7191,(R u65 Z219 65)⟩,⟨Z940,(R Z4743 u78 78),Z940,Z940⟩,⟨(R Z1576 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u47 Z2420 47),Z6538,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨(R u65 Z427 65),Z3647,(R Z7364 u104 104),(R u65 Z427 65)⟩,⟨Z1108,(R (R Z4908 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u4 Z1837 4),Z5819,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,Z6754,Z2667,Z2667⟩⟩,⟨⟨Z638,Z3892,Z7512,Z638⟩,⟨(R u57 Z1239 57),Z5136,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2031,Z6118,Z2031,Z2031⟩,⟨(R u53 Z2810 53),Z6889,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3208 u128 128),Z7087,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z781 u32 32),(R (R Z4462 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1473,Z5492,Z1473,Z1473⟩,⟨Z2330,Z6370,Z2330,Z2330⟩⟩,⟨⟨Z281,Z3493,Z7234,Z281⟩,⟨(R u4 Z973 4),(R Z4792 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1604 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2467,Z6594,Z2467,Z2467⟩⟩,⟨⟨Z493,Z3730,Z7402,Z493⟩,⟨Z1129,(R (R Z4984 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u117 Z1907 117),Z5962,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2715,Z6782,Z2715,Z2715⟩⟩,⟨⟨Z657,(R (R Z4072 u32 32) u96 96),(R Z7591 u104 104),Z657⟩,⟨Z1300,Z5227,Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z6172,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2848 117),Z6922,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3317,Z7118,(R u4 Z155 4)⟩,⟨(R u65 Z843 65),Z4540,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1500,Z5551,Z1500,Z1500⟩,⟨Z2364,Z6424,Z2364,Z2364⟩⟩,⟨⟨Z330,Z3545,(R Z7278 u104 104),Z330⟩,⟨(R u68 Z1012 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z1746 106),Z5689,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6654 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z544,Z3782,Z7440,Z544⟩,⟨Z1165,Z5027,Z1165,Z1165⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨(R u117 Z2744 117),Z6814,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z674,(R (R Z4202 u32 32) u96 96),(R Z7654 u104 104),Z674⟩,⟨(R Z1336 u122 122),Z5263,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6220,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2916 57),Z6957,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3375,Z7148,(R u68 Z171 68)⟩,⟨Z899,Z4651,Z899,Z899⟩,⟨(R Z1548 u96 96),(R (R Z5593 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u47 Z2404 47),Z6480,(R u47 Z2404 47),(R u47 Z2404 47)⟩⟩,⟨⟨(R u68 Z366 68),Z3586,Z7328,(R u68 Z366 68)⟩,⟨(R u117 Z1064 117),(R Z4858 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1805,Z5734,Z1805,Z1805⟩,⟨Z2609,Z6727,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z581 68),Z3837,(R Z7468 u104 104),(R u68 Z581 68)⟩,⟨(R Z1207 u32 32),(R (R Z5102 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1975,Z6062,Z1975,Z1975⟩,⟨(R u53 Z2762 53),Z6848,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z716,Z4340,(R Z7706 u104 104),Z716⟩,⟨Z1370,(R (R Z5351 u32 32) u96 96),Z1370,Z1370⟩,⟨(R (R Z2236 u111 111) u123 123),Z6274,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z2953 57),(R Z7010 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39573 ok39573)
