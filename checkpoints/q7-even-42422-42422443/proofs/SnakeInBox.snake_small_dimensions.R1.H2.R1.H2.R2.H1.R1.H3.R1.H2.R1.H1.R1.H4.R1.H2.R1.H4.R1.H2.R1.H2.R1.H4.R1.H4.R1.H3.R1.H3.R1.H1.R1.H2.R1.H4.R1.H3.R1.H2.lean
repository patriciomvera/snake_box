import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s36482 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136905775456441) (lf 8191201127926667378710) (lf 90117)) (node (lf 15100813457) (lf 17046741118) (lf 15100813457) (lf 15100813457)) (node (lf 1515697) (lf 9150422816960100646942) (lf 1515697) (lf 1515697)) (node (lf 123710025162959) (lf 1022425976460066828) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1812045835) (lf 3195149) (lf 6936768496512700645414) (lf 1812045835)) (node (lf 15637749925) (lf 123154228576340) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 1135002771930923054) (lf 14564335817) (lf 14564335817)) (node (lf 9003056068993060733092) (lf 1044959918455324698) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5570207763) (lf 3359043) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 126455514972206) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 1135020364117164086) (lf 14027448465) (lf 14027448465)) (node (lf 1859787) (lf 1044938474623098940) (lf 1859787) (lf 1859787))) (node (node (lf 10404369013426501148682) (lf 3506545) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1144034160575987796) (lf 66526426882133) (lf 66526426882133)) (node (lf 111830139851395718072385586) (lf 8191102044336818536462) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1204363) (lf 2089211) (lf 8191201130125690634266) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 95661135872005) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 8486529181489698734110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9371954918371161194654) (lf 1022425976594284558) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1206973497100812292) (lf 3211543) (lf 7969840217733447778360) (lf 1206973497100812292)) (node (lf 12550758539) (lf 1080989263820882020) (lf 12550758539) (lf 12550758539)) (node (lf 14027415693) (lf 8412724199592309817390) (lf 14027415693) (lf 14027415693)) (node (lf 1908841) (lf 1022413883442593828) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 3244369) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686377) (lf 138550545711156) (lf 16174686377) (lf 16174686377)) (node (lf 14430134467) (lf 1144039658134208566) (lf 14430134467) (lf 14430134467)) (node (lf 16980484325) (lf 1044959923018727518) (lf 16980484325) (lf 16980484325))) (node (node (lf 18144022454295) (lf 3441021) (lf 18144022454295) (lf 18144022454295)) (node (lf 1116994424494424216) (lf 139653010145376) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117015867454570648) (lf 9298239994716249522262) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2007157) (lf 6051252713483388846100) (lf 2007157) (lf 2007157)))) (node (node (node (lf 188423) (lf 17114833137) (lf 7969786161343779700768) (lf 188423)) (node (lf 1368103) (lf 837768490630152199) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 837764092583657516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 1022435872601735188) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 113811198697611) (lf 3195173) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318390243469) (lf 10603888670) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 8264979113515059462196) (lf 52232238784527) (lf 52232238784527)) (node (lf 128108608659625) (lf 1022431475763118118) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 711652314142883974) (lf 3391835) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339638579221) (lf 117660227125306) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232775721043) (lf 9371909862027747311674) (lf 52232775721043) (lf 52232775721043)) (node (lf 16175194343) (lf 7969840193544191967244) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080563215) (lf 12080685108) (lf 2080563215) (lf 2080563215)) (node (lf 33539064504365) (lf 6641602572536254922782) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020317460381850) (lf 9298194964217533874272) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16443547829) (lf 8560117993903508357140) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1253511) (lf 1144052860462170336) (lf 6936768495413189017636) (lf 1253511)) (node (lf 2751782949) (lf 119855693643830) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 9371972904725949218860) (lf 5973286983) (lf 5973286983)) (node (lf 1876195) (lf 972859991139221526) (lf 1876195) (lf 1876195))) (node (node (lf 5436088337) (lf 3260721) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 119858310889516) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 8486529193584326639668) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893027) (lf 1022425979412856888) (lf 893027) (lf 893027))) (node (node (lf 10268893333) (lf 3178857) (lf 10268893333) (lf 10268893333)) (node (lf 134702591025301) (lf 136353267253326) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 963883575726997582) (lf 135804250415303) (lf 135804250415303)) (node (lf 13577312604388730732592) (lf 8191029986742780477454) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 999887088878043286) (lf 14630469639) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 3959873567) (lf 9297969747952281223198) (lf 3959873567) (lf 3959873567)) (node (lf 69825498701855) (lf 124806381920304) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114783975) (lf 6493974572352735019030) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 155659) (lf 136905641238745) (lf 8560289131788860375062) (lf 155659)) (node (lf 11208532131) (lf 810734803271188510) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 9150512888952648220702) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862815) (lf 1044959917515800588) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 9597722763) (lf 3211535) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 8560118009301034123428) (lf 138546787287045) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 9371783754641110941742) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563847118798918) (lf 1022418281220735008) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013707411) (lf 3260741) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 139649654702126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178595473) (lf 123151745450038) (lf 132505178595473) (lf 132505178595473)) (node (lf 1663147) (lf 1022435875822960708) (lf 1663147) (lf 1663147))) (node (node (lf 102815008776331) (lf 3473779) (lf 102815008776331) (lf 102815008776331)) (node (lf 66524279119897) (lf 123159932829786) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426865737) (lf 1035953265466703956) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007251) (lf 8191183109130111352846) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597587) (lf 14020088513050675347516) (lf 8560289133987883630618) (lf 1597587)) (node (lf 99517413499043) (lf 1035923580733145134) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 8855473070163815612446) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 1044959917650018318) (lf 1843297) (lf 1843297))) (node (node (lf 774698310208405636) (lf 3326231) (lf 8560289150480558047288) (lf 774698310208405636)) (node (lf 33538393350187) (lf 1144040758115811430) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906513037) (lf 9371981913024715604014) (lf 15906513037) (lf 15906513037)) (node (lf 57731273498665) (lf 1022424878559035428) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 98966046916740) (lf 3424597) (lf 98966046916740) (lf 98966046916740)) (node (lf 3691421747) (lf 688182) (lf 3691421747) (lf 3691421747)) (node (lf 5973385299) (lf 1135039055815114806) (lf 5973385299) (lf 5973385299)) (node (lf 16980484269) (lf 8191020978444014092300) (lf 16980484269) (lf 16980484269))) (node (node (lf 18144022421519) (lf 3383707) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094124059) (lf 138553766936676) (lf 4094124059) (lf 4094124059)) (node (lf 1794139) (lf 8486511200076538052698) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 7674566191972782178324) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1237127) (lf 2089201) (lf 7969822190140798730272) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1008905281503756340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 8264979109117012951084) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025113761) (lf 1022405086409916438) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7600842263877932630150) (lf 3162407) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130303739076749) (lf 125354929586206) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 9297996781644673400884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835915945) (lf 1022418282294476848) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 963857191810515078) (lf 3318163) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339638464533) (lf 126456320278586) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641470535) (lf 9371927876426256826426) (lf 52232641470535) (lf 52232641470535)) (node (lf 16040911055) (lf 5534689832924518449166) (lf 16040911055) (lf 16040911055))) (node (node (lf 88521357615255) (lf 1089590) (lf 88521357615255) (lf 88521357615255)) (node (lf 1423171021246464044) (lf 9297933719155262193694) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8389353557) (lf 9371981942711529554020) (lf 8389353557) (lf 8389353557)) (node (lf 8121147495) (lf 8191201126827155750932) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1253509) (lf 3260675) (lf 7674674287159932289060) (lf 1253509)) (node (lf 3288670245) (lf 131950321729590) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 9372080991117006307372) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 1130491477735243802) (lf 1876069) (lf 1876069))) (node (node (lf 11879456911) (lf 3424567) (lf 11879456911) (lf 11879456911)) (node (lf 97318524510351) (lf 136350985551916) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 9371981916323250487348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811083) (lf 1022439173552586808) (lf 811083) (lf 811083))) (node (node (lf 10805780629) (lf 3309929) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 14630469716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 9298122896727891165262) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175177937) (lf 6493947546356924235790) (lf 16175177937) (lf 16175177937))) (node (node (lf 1318945) (lf 15033171975) (lf 1318945) (lf 1318945)) (node (lf 8523309087) (lf 86867056181278) (lf 8523309087) (lf 8523309087)) (node (lf 69825364451407) (lf 1022395190134030348) (lf 69825364451407) (lf 69825364451407)) (node (lf 2039929) (lf 7969714098252183502870) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548899) (lf 16711884985) (lf 7969714100451206758426) (lf 548899)) (node (lf 12013854883) (lf 1134993976442454046) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 8043744273325080887326) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 1022405085873045518) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 10403045515) (lf 3326223) (lf 7674674293757002055728) (lf 10403045515)) (node (lf 11745468587) (lf 981902375571374166) (lf 11745468587) (lf 11745468587)) (node (lf 1794251) (lf 9298086850338686091310) (lf 1794251) (lf 1794251)) (node (lf 131407277777063) (lf 1022425977802244128) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161207443) (lf 3211591) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 12080283700) (lf 11879702701) (lf 11879702701)) (node (lf 15101206673) (lf 1135024762163740726) (lf 15101206673) (lf 15101206673)) (node (lf 8389533805) (lf 1022435875957178438) (lf 8389533805) (lf 8389533805))) (node (node (lf 120409073868939) (lf 3424633) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 136354072559706) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297449857048) (lf 1135039055815114836) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023603) (lf 8191291195521168441358) (lf 2023603) (lf 2023603)))) (node (node (node (lf 172037) (lf 2089087) (lf 7674584212968361459744) (lf 172037)) (node (lf 125905692598437) (lf 1135002772669693998) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 9298275992726942973982) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 1022408384810631188) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81604190059559036492267526) (lf 3277083) (lf 8191327254005001420868) (lf 81604190059559036492267526)) (node (lf 33538124849165) (lf 1144050653720461432) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963874826322060) (lf 9298276001523035996206) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 62129454227529) (lf 1022439172210409508) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 84022336846697872777953286) (lf 3473751) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 15301640246) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 1144052852273938486) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523751535) (lf 7674566187574735667212) (lf 8523751535) (lf 8523751535))) (node (node (lf 52229017165839) (lf 10603446277) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399648923) (lf 138553901154406) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 9298194960918998990938) (lf 52232909840411) (lf 52232909840411)) (node (lf 7852564565) (lf 7969732111551181389844) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 204817) (lf 2072825) (lf 8191201133424225517600) (lf 204817)) (node (lf 127005338443943) (lf 1135006071070359604) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 9298086849239174463532) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101272225) (lf 1022418280549646358) (lf 15101272225) (lf 15101272225))) (node (node (lf 1140973581) (lf 3309863) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 138549069316126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967751) (lf 1026919677798547508) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905372803241) (lf 1022431476434206768) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3825410071) (lf 3375461) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 139650460008506) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215052822) (lf 9298185936127558189114) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16040714415) (lf 8191020979543525720078) (lf 16040714415) (lf 16040714415))) (node (node (lf 122606352326807) (lf 12483354682) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021045) (lf 7600842271570151194654) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034767) (lf 9372063007504822370404) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523800663) (lf 8560289130689348747284) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1384593) (lf 3383707) (lf 7969840206738331500580) (lf 1384593)) (node (lf 7046832169) (lf 139646903238710) (lf 7046832169) (lf 7046832169)) (node (lf 99135754527527676485877828) (lf 9371756733043346669614) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 107598678076773038304280612) (lf 846761398985261082) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14026940557) (lf 3309881) (lf 14026940557) (lf 14026940557)) (node (lf 96218744414351) (lf 11677384750) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 927843783054671926) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941731) (lf 891816086956720188) (lf 1941731) (lf 1941731))) (node (node (lf 14563942553) (lf 3441003) (lf 14563942553) (lf 14563942553)) (node (lf 3825655859) (lf 16107044948) (lf 3825655859) (lf 3825655859)) (node (lf 9076798002144061571270) (lf 8855464089352839921742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132506789224625) (lf 6936696425724523053070) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10625756950164884619280) (lf 15436144742) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8523210783) (lf 1134993975837900830) (lf 8523210783) (lf 8523210783)) (node (lf 69825364418591) (lf 1022405085738827788) (lf 69825364418591) (lf 69825364418591)) (node (lf 13872496543863466033208) (lf 6936723451720333836310) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1335429) (lf 1040507) (lf 6494001596149522546714) (lf 1335429)) (node (lf 55528357404707) (lf 981879285692973100) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 8265123216608507674654) (lf 1613893) (lf 1613893)) (node (lf 122609976598687) (lf 1022418280012775438) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 13624369291) (lf 3277077) (lf 8191201142220318539824) (lf 13624369291)) (node (lf 11745452195) (lf 1135026961187028999) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 1135002771931168814) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266394278) (lf 1022439171941974048) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1220629) (lf 3342663) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 125356405981236) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 1026943867054456886) (lf 5839167571) (lf 5839167571)) (node (lf 8389500973) (lf 1022439175163199568) (lf 8389500973) (lf 8389500973))) (node (node (lf 981886983952621706) (lf 3219847) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 136901614280873) (lf 126458870415456) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043081) (lf 8265123247394833252438) (lf 136903762043081) (lf 136903762043081)) (node (lf 1859795) (lf 6789077440436839301140) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1220741) (lf 17114783967) (lf 7674593220167616217120) (lf 1220741)) (node (lf 8412490009117514285188) (lf 1144009971924451374) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 8264925065921484406828) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510288929) (lf 1022420479438716948) (lf 6510288929) (lf 6510288929))) (node (node (lf 113810124972175) (lf 3277089) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390292645) (lf 98966650126366) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1135006070465806388) (lf 1695823) (lf 1695823)) (node (lf 108807456308923179341512744) (lf 846767996055027750) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87421443301523) (lf 3277145) (lf 87421443301523) (lf 87421443301523)) (node (lf 837768498751226002) (lf 16912449590) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5704818709) (lf 1008908577555513402) (lf 5704818709) (lf 5704818709)) (node (lf 7449927759) (lf 7674638245168773726220) (lf 7449927759) (lf 7449927759))) (node (node (lf 52228882915351) (lf 11543830572) (lf 52228882915351) (lf 52228882915351)) (node (lf 1126003273486385306) (lf 139654083887216) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245001371) (lf 9372063002007264231514) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712114405) (lf 7674638249566820237332) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 598041) (lf 16712081633) (lf 8191327234213792120864) (lf 598041)) (node (lf 1035920284480454790) (lf 113258623778870) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489704943750) (lf 9298140892434703007788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827491) (lf 1022425977131155478) (lf 827491) (lf 827491))) (node (node (lf 2214731789) (lf 3457327) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 102266124582956) (lf 3288719403) (lf 3288719403)) (node (lf 131405666967695) (lf 9371909858729212428340) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150634525732254580904) (lf 846777891659677752) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5972893717) (lf 3359079) (lf 5972893717) (lf 5972893717)) (node (lf 99517816152213) (lf 123159127523406) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 9372026955618059157562) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510992464) (lf 6789077437138304417806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 122606218076303) (lf 1106004) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091053) (lf 9297942726354516951070) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701911) (lf 9298276032309361573990) (lf 69825498701911) (lf 69825498701911)) (node (lf 7986667575) (lf 7674539171474529533974) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1646761) (lf 3260681) (lf 8560226089090658467876) (lf 1646761)) (node (lf 12416524455) (lf 1080966174076698682) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 981880382318624814) (lf 15638012103) (lf 15638012103)) (node (lf 130307497435301) (lf 1022431474957811738) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1204243) (lf 3309885) (lf 1204243) (lf 1204243)) (node (lf 8781442908838841073806) (lf 117659421818926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716473473078722576) (lf 1008908577555300406) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958115) (lf 972880880249536572) (lf 1958115) (lf 1958115))) (node (node (lf 50031738707979) (lf 3408241) (lf 50031738707979) (lf 50031738707979)) (node (lf 31339772698647) (lf 119861129461846) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 1008926169741606996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958547) (lf 8560009904213916385294) (lf 958547) (lf 958547))) (node (node (lf 1297089471455625232) (lf 16912449541) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548473) (lf 7896044219945569435678) (lf 1548473) (lf 1548473)) (node (lf 123710025195735) (lf 1022418279878557708) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712130793) (lf 8191147084731138834454) (lf 16712130793) (lf 16712130793)))))) (node (node (node (node (node (lf 286725) (lf 16712114409) (lf 7969930271034297679894) (lf 286725)) (node (lf 1008894837821472912) (lf 17046683655) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1515681) (lf 9297996769550045495326) (lf 1515681) (lf 1515681)) (node (lf 123710025162911) (lf 1022431474018287628) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1812062219) (lf 3244301) (lf 8191147093527231856678) (lf 1812062219)) (node (lf 12416589993) (lf 123154362794068) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 1144009971319881774) (lf 15638077641) (lf 15638077641)) (node (lf 9003074083391570215076) (lf 1022407286104293408) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 3178821) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688749) (lf 131953073193006) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573321) (lf 1144027563506122806) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859755) (lf 1044959920737026108) (lf 1859755) (lf 1859755))) (node (node (lf 85232590957989897410068490) (lf 3359091) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 31339772813337) (lf 136353804124246) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769431) (lf 1035951066443415636) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023669) (lf 6789194530728616263694) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335435) (lf 2056411) (lf 7969930273233320935450) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 95666437537838) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 9150611968144450551838) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9371954918371161129118) (lf 1022431474152505358) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1206988890464952324) (lf 3227927) (lf 8191201146618365050936) (lf 1206988890464952324)) (node (lf 6862972516324592599178) (lf 1117018060839911524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13624713357) (lf 9371954891426951331886) (lf 13624713357) (lf 13624713357)) (node (lf 62129454243941) (lf 1022418281489170468) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 810731505810817156) (lf 3260753) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174686353) (lf 139650057355316) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 1117019159478976566) (lf 14430134419) (lf 14430134419)) (node (lf 1941733) (lf 6051171644292049518604) (lf 1941733) (lf 1941733))) (node (node (lf 18144022454287) (lf 3473789) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 9298276023513268551766) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389599349) (lf 6493974571253223391252) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 319495) (lf 2089213) (lf 8191147090228696973344) (lf 319495)) (node (lf 30239724216359) (lf 98964972666932) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768226848774) (lf 1135001672419295276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101321433) (lf 1022439171136667668) (lf 15101321433) (lf 15101321433))) (node (node (lf 113811198828687) (lf 3227941) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304007577765) (lf 117658348077086) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 8412553066105004310580) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789404873) (lf 1022435873809694758) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7895918115861830975622) (lf 3440987) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661834773) (lf 119859250413626) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232775721031) (lf 8855419042361449857082) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194319) (lf 8191201122429109239820) (lf 16175194319) (lf 16175194319))) (node (node (lf 52228882882575) (lf 12080021511) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860085) (lf 6862963501421172195358) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 9372063005305799114848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1135043461982748852) (lf 7231970434992514236436) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1384583) (lf 3162371) (lf 7969786163542802956324) (lf 1384583)) (node (lf 3288670247) (lf 123154228576310) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 9371981911925203976236) (lf 7047028807) (lf 7047028807)) (node (lf 1892579) (lf 1022439171270885398) (lf 1892579) (lf 1892579))) (node (node (lf 5436219409) (lf 3309873) (lf 5436219409) (lf 5436219409)) (node (lf 3154436111) (lf 123156845821996) (lf 3154436111) (lf 3154436111)) (node (lf 8191291231262545068174) (lf 8855464075059188760628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 893003) (lf 1022431476971077688) (lf 893003) (lf 893003))) (node (node (lf 10805780631) (lf 3211625) (lf 10805780631) (lf 10805780631)) (node (lf 103915996881045) (lf 138552290541646) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1135020364117213262) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194345) (lf 8559964868217642598414) (lf 16175194345) (lf 16175194345))) (node (node (lf 999887088878043278) (lf 14630838362) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8523309111) (lf 9371756724247253647390) (lf 8523309111) (lf 8523309111)) (node (lf 52232909938767) (lf 138001326563388) (lf 52232909938767) (lf 52232909938767)) (node (lf 17114783959) (lf 6789122477532624715798) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 286731) (lf 136905641238713) (lf 6493974574551758274586) (lf 286731)) (node (lf 11476967587) (lf 86870344515614) (lf 11476967587) (lf 11476967587)) (node (lf 97322144410151951708749891) (lf 963857187447930910) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610245099727) (lf 1022398488803180558) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 10403029131) (lf 3244303) (lf 8560136018197622521894) (lf 10403029131)) (node (lf 1400875) (lf 138547391594580) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 8412643134799017001006) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798886) (lf 846764697520144416) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161191059) (lf 3293509) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 12080037940) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101206729) (lf 138546787287094) (lf 15101206729) (lf 15101206729)) (node (lf 9224444023323630321834) (lf 1022439174357893188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 120407194820747) (lf 3252619) (lf 120407194820747) (lf 120407194820747)) (node (lf 11511025036863824265240) (lf 125358956118106) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426865689) (lf 1135032458745249876) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007219) (lf 8191201123528620867598) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597603) (lf 16980549821) (lf 6493992592248802672672) (lf 1597603)) (node (lf 125905692565667) (lf 1080959577006932014) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 9150620975343705309214) (lf 15369543875) (lf 15369543875)) (node (lf 6510338137) (lf 1022399588717477908) (lf 6510338137) (lf 6510338137))) (node (node (lf 1171471) (lf 3162395) (lf 7969930291925018607676) (lf 1171471)) (node (lf 33538393350181) (lf 1144040758250029158) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906414733) (lf 9150666020136072118318) (lf 15906414733) (lf 15906414733)) (node (lf 66528037642343) (lf 1022425978070679588) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 98966248267908) (lf 3359063) (lf 98966248267908) (lf 98966248267908)) (node (lf 3959857203) (lf 14362001462) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 1144046255204073526) (lf 48933972369477) (lf 48933972369477)) (node (lf 1941677) (lf 7674521151578461880332) (lf 1941677) (lf 1941677))) (node (node (lf 2214846487) (lf 3408255) (lf 2214846487) (lf 2214846487)) (node (lf 3959840795) (lf 139653278580836) (lf 3959840795) (lf 3959840795)) (node (lf 6376087579) (lf 8486529214475047567450) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 8191075026037589147668) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1368199) (lf 2089185) (lf 8191183119025716002848) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 1026919680013271092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486173379) (lf 8412553061706957799468) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101321377) (lf 1022407285433204758) (lf 15101321377) (lf 15101321377))) (node (node (lf 7600842271574581174406) (lf 3211559) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 6936768500368374268044) (lf 126454441230366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300615) (lf 9371783757939645825076) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835899593) (lf 846773493613166640) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1253401) (lf 3342687) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 131953878499386) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 9298167921729048674362) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040911023) (lf 5903624714399380570126) (lf 16040911023) (lf 16040911023))) (node (node (lf 88521357615247) (lf 442375) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107381) (lf 9371720695450234617886) (lf 12685107381) (lf 12685107381)) (node (lf 8389402709) (lf 9298240002412830916708) (lf 8389402709) (lf 8389402709)) (node (lf 8121147479) (lf 8560136008302017871892) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1384581) (lf 3293443) (lf 7969822192339821985828) (lf 1384581)) (node (lf 3825541157) (lf 138546787041285) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 810743594062610478) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 1022407285701640218) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940559) (lf 3178809) (lf 14026940559) (lf 14026940559)) (node (lf 97318524477583) (lf 138550008840236) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 9372026952319524274228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811051) (lf 1044959920468590648) (lf 811051) (lf 811051))) (node (node (lf 12416393365) (lf 3342697) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 15033172052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 9371909873022863589454) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057660081) (lf 8191048001141289992206) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 53328528793625) (lf 15033491552) (lf 53328528793625) (lf 53328528793625)) (node (lf 3691372575) (lf 963857187447685150) (lf 3691372575) (lf 3691372575)) (node (lf 52232909873183) (lf 1022398488668962828) (lf 52232909873183) (lf 52232909873183)) (node (lf 66527500640313) (lf 8191075027137100775446) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136904835801273) (lf 8191075029336124031002) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 94566925910060) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8412679154799943008286) (lf 13624729795) (lf 13624729795)) (node (lf 122610245034143) (lf 1022407284896333838) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 11476787339) (lf 3178773) (lf 8191183127821809025072) (lf 11476787339)) (node (lf 11611234467) (lf 1117012563281772634) (lf 11611234467) (lf 11611234467)) (node (lf 1663115) (lf 9371873826633658515502) (lf 1663115) (lf 1663115)) (node (lf 135805324288167) (lf 1022431475360464928) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12013756563) (lf 3227975) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 117659824472116) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948497) (lf 1144031961552699446) (lf 16174948497) (lf 16174948497)) (node (lf 7584194605) (lf 1022439174492110918) (lf 7584194605) (lf 7584194605))) (node (node (lf 837756402512576650) (lf 3449251) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622761) (lf 138553095848026) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509769) (lf 1144046255204073556) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056419) (lf 8191327224318187470862) (lf 2056419) (lf 2056419)))) (node (node (node (lf 303109) (lf 8523800671) (lf 7969732118148251156512) (lf 303109)) (node (lf 125906229469349) (lf 1144009971319816197) (lf 125906229469349) (lf 125906229469349)) (node (lf 56629748359235) (lf 9372062969021915398174) (lf 56629748359235) (lf 56629748359235)) (node (lf 53332690018337) (lf 1022413882368851988) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81605370651179753903570950) (lf 3178785) (lf 8191327255104513048646) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651620) (lf 1144050653854679160) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129756332376204) (lf 9372062977818008420398) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129454227497) (lf 1044959919126413348) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 84023517438318590189256710) (lf 3178841) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 15435874358) (lf 12148170899) (lf 12148170899)) (node (lf 5973385285) (lf 927843783457488954) (lf 5973385285) (lf 5973385285)) (node (lf 7584211023) (lf 7969714092754625363980) (lf 7584211023) (lf 7584211023))) (node (node (lf 6375612447) (lf 10603446279) (lf 6375612447) (lf 6375612447)) (node (lf 102816351084699) (lf 139653412798566) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 9298239996915272777818) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7852564533) (lf 6494001592850987663380) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 335889) (lf 16980517089) (lf 7969930276531855818784) (lf 335889)) (node (lf 127005338427555) (lf 1144013270325116980) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 1135001672419541036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101206689) (lf 846759199962005526) (lf 15101206689) (lf 15101206689))) (node (node (lf 2214731791) (lf 3326247) (lf 2214731791) (lf 2214731791)) (node (lf 8707709974640019669132) (lf 139648580960286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 1035926877187506228) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579048063176) (lf 1022435874480783408) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5972893719) (lf 3391845) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740197) (lf 13825114190) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 9371972912422530613306) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372026984762097385646) (lf 5682272792713718054926) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122606352326799) (lf 13825531982) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021037) (lf 7895990176750040891422) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701915) (lf 9372081021903331885156) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523800631) (lf 5903651740395191353366) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1646737) (lf 3178761) (lf 8191201135623248773156) (lf 1646737)) (node (lf 7046897705) (lf 139647037456438) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 837765192095285294) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076771388835266596) (lf 1022420479841370138) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879587985) (lf 3359035) (lf 11879587985) (lf 11879587985)) (node (lf 131403384938639) (lf 102266258800686) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 102260219002934) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056429) (lf 1022425979681292348) (lf 2056429) (lf 2056429))) (node (node (lf 14564139161) (lf 3457387) (lf 14564139161) (lf 14564139161)) (node (lf 31339772796967) (lf 16643981396) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 9371981930616901648462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16174948529) (lf 7674566188674247294990) (lf 16174948529) (lf 16174948529))) (node (node (lf 1297089471455674392) (lf 16107233392) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1432176570965278750) (lf 1144001175226859550) (lf 1432176570965278750) (lf 1432176570965278750)) (node (lf 69825364353055) (lf 1022407284762116108) (lf 69825364353055) (lf 69825364353055)) (node (lf 113643491687329514818043960) (lf 8560036930209727168534) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1138823) (lf 1007707) (lf 7674638252865355120666) (lf 1138823)) (node (lf 55528894341157) (lf 1116987274514333740) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 8412697169198452523038) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699579551) (lf 846754801915494414) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7453250302387237781643) (lf 3293461) (lf 7969930285327948841008) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 1117015861816655968) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 9150548926545760272430) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 1130525562998865952) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10182836929063844724740) (lf 3375433) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686313) (lf 126455917625396) (lf 11879686313) (lf 11879686313)) (node (lf 6107603027) (lf 1144037459110920246) (lf 6107603027) (lf 6107603027)) (node (lf 16175177957) (lf 1044959922079203408) (lf 16175177957) (lf 16175177957))) (node (node (lf 981886983751221386) (lf 3375485) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136901614280857) (lf 131956428636256) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043033) (lf 9298140915524447191126) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859763) (lf 7969669061156398088212) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1351813) (lf 17114718431) (lf 7969741125347505913888) (lf 1351813)) (node (lf 8412526037914533249156) (lf 98964972421172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 9371729710346070769708) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510223393) (lf 1022424877485293588) (lf 6510223393) (lf 6510223393))) (node (node (lf 113811198713999) (lf 3293473) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318390292621) (lf 10603642910) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784587) (lf 1144013269854765108) (lf 52232238784587) (lf 52232238784587)) (node (lf 108807751456828358694338600) (lf 1022420480646676518) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 118207768879251) (lf 3293529) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 17046683702) (lf 1482805) (lf 1482805)) (node (lf 7852433429) (lf 1135009369000935482) (lf 7852433429) (lf 7852433429)) (node (lf 7449927727) (lf 7969786150348663422988) (lf 7449927727) (lf 7449927727))) (node (node (lf 2080595983) (lf 11678031918) (lf 2080595983) (lf 2080595983)) (node (lf 9224218816401005428890) (lf 138555109113976) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126021967331868874) (lf 8486529217773582450784) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712114357) (lf 7231952420594004721684) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 598057) (lf 2040049) (lf 8560262115688654241824) (lf 598057)) (node (lf 1035923583082487942) (lf 8926167094) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 9371927868729675431980) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 1022431474689376278) (lf 843875) (lf 843875))) (node (node (lf 3288473613) (lf 3178801) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 113261241024556) (lf 3288719399) (lf 3288719399)) (node (lf 122609439695047) (lf 8486511179185817124916) (lf 122609439695047) (lf 122609439695047)) (node (lf 9150666052579047833768) (lf 1022420481854636088) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3825475609) (lf 3408231) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447573) (lf 125358150811726) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 9298276008120105762874) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510992432) (lf 6936651389728249266190) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 122606218043535) (lf 14362001413) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 9371729702649489375262) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690001951) (lf 9372063008604333998182) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114800375) (lf 7969687076654419230742) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 7379454317793767374980) (lf 3293449) (lf 8560262117887677497380) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 1135009369605242938) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 1008901980485500974) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229124) (lf 1022435873004388378) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1543675923) (lf 3309887) (lf 1543675923) (lf 1543675923)) (node (lf 1071953480082866318) (lf 119858445107246) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14027448521) (lf 1135009369000722486) (lf 14027448521) (lf 14027448521)) (node (lf 2056431) (lf 1022435875286089788) (lf 2056431) (lf 2056431))) (node (node (lf 10404224882845061103626) (lf 3441009) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 3691405351) (lf 123159664394326) (lf 3691405351) (lf 3691405351)) (node (lf 9076798001593970114710) (lf 1026940568519524436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974931) (lf 6936714440123032567822) (lf 974931) (lf 974931))) (node (node (lf 10805829785) (lf 16912523388) (lf 10805829785) (lf 10805829785)) (node (lf 1548465) (lf 8043618172535514284062) (lf 1548465) (lf 1548465)) (node (lf 123710025195727) (lf 846753702403866636) (lf 123710025195727) (lf 123710025195727)) (node (lf 16712130777) (lf 6936804516513626652694) (lf 16712130777) (lf 16712130777)))))) (node (node (node (node (node (lf 90119) (lf 16712114393) (lf 8191291199919214952470) (lf 90119)) (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (node (lf 1450145) (lf 9371783745845017919518) (lf 1450145) (lf 1450145)) (node (lf 140202833862863) (lf 1022435872064864268) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 2885902347) (lf 3260685) (lf 8560081975002093977638) (lf 2885902347)) (node (lf 15637815465) (lf 125353251864660) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 8264979110216524578862) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 1022408385615937568) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3195205) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 136351119769646) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353743) (lf 117653516222518) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056395) (lf 1022425980218163268) (lf 2056395) (lf 2056395))) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 138552827412566) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332425) (lf 1135030259721961556) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056437) (lf 6936768483318561112078) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1597579) (lf 2056379) (lf 8191291202118238208026) (lf 1597579)) (node (lf 88255274414894044227608580) (lf 1008901982968873006) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940565910847266820) (lf 9298185920734395400222) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9371954918370892693662) (lf 1022435872199081998) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 11610988683) (lf 3277079) (lf 8560136028093227171896) (lf 11610988683)) (node (lf 1417261) (lf 1135033558861054054) (lf 1417261) (lf 1417261)) (node (lf 15906513093) (lf 9371972905825460846638) (lf 15906513093) (lf 15906513093)) (node (lf 66527500755045) (lf 846766896543399972) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83572884127876) (lf 3342673) (lf 83572884127876) (lf 83572884127876)) (node (lf 8855234388183685070992) (lf 12482723894) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569923) (lf 1135033558256894006) (lf 14698569923) (lf 14698569923)) (node (lf 15906676909) (lf 6124958620587021942796) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214846491) (lf 3539325) (lf 2214846491) (lf 2214846491)) (node (lf 4094124083) (lf 131956697071716) (lf 4094124083) (lf 4094124083)) (node (lf 9150593986187843141784) (lf 9372062999808240975958) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131109) (lf 6789122476433113088020) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 581639) (lf 17114800369) (lf 6936804522011184791584) (lf 581639)) (node (lf 56628540203047) (lf 963869285229969460) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 1144008871808253996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179297) (lf 1044959918052671508) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 6420178585566483398790) (lf 3260709) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915728511117) (lf 119857371365406) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 8855274923874838855732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789404841) (lf 1022439172344627238) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 963853893275631750) (lf 3539291) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538930286629) (lf 123157785346106) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 9150566947541339553850) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194287) (lf 8560136003903971360780) (lf 16175194287) (lf 16175194287))) (node (node (lf 6375596055) (lf 12080701492) (lf 6375596055) (lf 6375596055)) (node (lf 68723570860077) (lf 8412490003615593103390) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305365) (lf 9150621013826612281444) (lf 6510305365) (lf 6510305365)) (node (lf 2023543) (lf 7674692292762348781588) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1646727) (lf 3195139) (lf 8191147092427720228900) (lf 1646727)) (node (lf 3825541159) (lf 125353251864630) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 9372026947921477763116) (lf 5436416069) (lf 5436416069)) (node (lf 1859779) (lf 1044959918186889238) (lf 1859779) (lf 1859779))) (node (node (lf 9731956877) (lf 3424565) (lf 9731956877) (lf 9731956877)) (node (lf 91277957880799342247591950) (lf 125355869110316) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8781587041621250719886) (lf 9371972909123995729972) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 909411) (lf 972878681226281016) (lf 909411) (lf 909411))) (node (node (lf 12416393367) (lf 3228009) (lf 12416393367) (lf 12416393367)) (node (lf 6936804533563976614036) (lf 139651802185806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 8265105228598277226574) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194321) (lf 5903651735997144842254) (lf 16175194321) (lf 16175194321))) (node (node (lf 999887088878010510) (lf 15033171973) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 3959808031) (lf 837756396002263070) (lf 3959808031) (lf 3959808031)) (node (lf 69825364451415) (lf 124807724097604) (lf 69825364451415) (lf 69825364451415)) (node (lf 16577781975) (lf 6936696430122569564182) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 548875) (lf 16712016089) (lf 6936696432321592819738) (lf 548875)) (node (lf 12013838499) (lf 981871589111578654) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1008893184392724510) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 1022399588314824718) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11476770955) (lf 3260687) (lf 7969930279830390702118) (lf 11476770955)) (node (lf 3154485291) (lf 138546787287047) (lf 3154485291) (lf 3154485291)) (node (lf 1695947) (lf 8486430111093989425198) (lf 1695947) (lf 1695947)) (node (lf 108203214782563297027211302) (lf 1022420480244023328) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795094032) (lf 102266661453876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16174948553) (lf 139646433132598) (lf 16174948553) (lf 16174948553)) (node (lf 1941613) (lf 1044959921273897028) (lf 1941613) (lf 1941613))) (node (node (lf 120409073901723) (lf 3375481) (lf 120409073901723) (lf 120409073901723)) (node (lf 94300641405253634983526424) (lf 126458467762266) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103971162662587912732344344) (lf 1144039658134208596) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023651) (lf 8560136005003482988558) (lf 2023651) (lf 2023651)))) (node (node (node (lf 7158066364012550996100) (lf 16980484285) (lf 6789140497428692369440) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 1116988374025961518) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576645) (lf 9371981904228622581790) (lf 15369576645) (lf 15369576645)) (node (lf 6510338129) (lf 1022405086275698708) (lf 6510338129) (lf 6510338129))) (node (node (lf 25840603766799) (lf 3195163) (lf 8191291220809935880252) (lf 25840603766799)) (node (lf 26941055082509) (lf 1135039056419192944) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332376260) (lf 9298239972726016966702) (lf 129756332376260) (lf 129756332376260)) (node (lf 66527500755017) (lf 1022431475628900388) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1237015) (lf 3408215) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 14630469686) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 1135043453861691446) (lf 48933972369429) (lf 48933972369429)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999))) (node (node (lf 52229017165847) (lf 3441023) (lf 52229017165847) (lf 52229017165847)) (node (lf 3959775259) (lf 131956831289446) (lf 3959775259) (lf 3959775259)) (node (lf 6107586587) (lf 9298185953719744233562) (lf 6107586587) (lf 6107586587)) (node (lf 8389566549) (lf 6493992585651732906004) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1630343) (lf 16980582641) (lf 7674692299359418548256) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 1035926879268028468) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023044291) (lf 9297996777246626889772) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101272273) (lf 1022408384944848918) (lf 15101272273) (lf 15101272273))) (node (node (lf 7600842271574514024582) (lf 3227943) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709976289488486564) (lf 131951999451166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 9371873829932193398836) (lf 114912858300559) (lf 114912858300559)) (node (lf 136904835899561) (lf 1022424879364341808) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1677910037) (lf 3375457) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 136351925076026) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 9371954898024021098554) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718415) (lf 6124985643284297842702) (lf 17114718415) (lf 17114718415))) (node (node (lf 122606352326811) (lf 1105974) (lf 122606352326811) (lf 122606352326811)) (node (lf 12685107373) (lf 6641611579735509680158) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 9372026978707803340900) (lf 1826911) (lf 1826911)) (node (lf 8121147447) (lf 8560181044298291658772) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1646725) (lf 3416479) (lf 8560118002699601379364) (lf 1646725)) (node (lf 7046766629) (lf 138547391594550) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 6862999539014284247086) (lf 7047094345) (lf 7047094345)) (node (lf 64328208785445) (lf 1022408385213284378) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10805715085) (lf 3227961) (lf 10805715085) (lf 10805715085)) (node (lf 131403519221927) (lf 139649520484396) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 9372062981116543303732) (lf 1712209) (lf 1712209)) (node (lf 109412288176133264657432618) (lf 882808887701962812) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563877013) (lf 3359083) (lf 14563877013) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 15301640276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068439) (lf 9298140911126400680014) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175145169) (lf 6493974567954688507918) (lf 16175145169) (lf 16175145169))) (node (node (lf 53328528793617) (lf 15301927012) (lf 53328528793617) (lf 53328528793617)) (node (lf 8523276335) (lf 981871586225602590) (lf 8523276335) (lf 8523276335)) (node (lf 69825364451359) (lf 1022399588180606988) (lf 69825364451359) (lf 69825364451359)) (node (lf 13872496543863466164312) (lf 8560009908611962896406) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1138821) (lf 9187586568371679461560) (lf 8560009910810986151962) (lf 1138821)) (node (lf 8338730055520019054755) (lf 837764097616855084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 8486466131094915432478) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612319) (lf 1022408384407977998) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 13624270987) (lf 3195157) (lf 8560118009296671146032) (lf 13624270987)) (node (lf 12550774955) (lf 1135026961187028997) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 963865983540953134) (lf 13893198019) (lf 13893198019)) (node (lf 128108608413863) (lf 972865487086747680) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161240211) (lf 3260743) (lf 14161240211) (lf 14161240211)) (node (lf 11879702697) (lf 119858847760436) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906933904) (lf 1135026961187029046) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8389501029) (lf 1044959921408114758) (lf 8389501029) (lf 8389501029))) (node (node (lf 981871590588432522) (lf 3473785) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416622745) (lf 139652607492186) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930391) (lf 1135043453861691476) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056403) (lf 8560289127390813863950) (lf 2056403) (lf 2056403)))) (node (node (node (lf 565253) (lf 8523735135) (lf 8191093047033168429088) (lf 565253)) (node (lf 125906229502117) (lf 1144009971790233646) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 783720896786710572) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332689952801) (lf 1022418280415428628) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81605370723245044590043142) (lf 3211553) (lf 8191327260602071187536) (lf 81605370723245044590043142)) (node (lf 90673421184014633310388236) (lf 94568603549726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 129755929673868) (lf 9372080992216517935150) (lf 129755929673868) (lf 129755929673868)) (node (lf 66527500738633) (lf 1022413883576811558) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84023517546404981246148614) (lf 3211609) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 16107044918) (lf 12550824099) (lf 12550824099)) (node (lf 5973385237) (lf 9298086856935755857978) (lf 5973385237) (lf 5973385237)) (node (lf 7584210991) (lf 7969732107153134878732) (lf 7584210991) (lf 7584210991))) (node (node (lf 17044242358287) (lf 10604306462) (lf 17044242358287) (lf 17044242358287)) (node (lf 1126003273486450858) (lf 136355548954736) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 122610245066955) (lf 9372026973210245202010) (lf 122610245066955) (lf 122610245066955)) (node (lf 7852433461) (lf 6789194534027151147028) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 598033) (lf 2072817) (lf 8191291205416773091360) (lf 598033)) (node (lf 783718705347707014) (lf 1144013270459334708) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466154191170060422) (lf 1144008871808499756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976446263456) (lf 1022420479572934678) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 3288473615) (lf 3457325) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 98967589650476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606508239) (lf 1116991671688134708) (lf 131406606508239) (lf 131406606508239)) (node (lf 9150666052579048063144) (lf 1022439173015715888) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214797333) (lf 3424613) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740181) (lf 117661569302606) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110882003) (lf 9298194943326812946490) (lf 122610110882003) (lf 122610110882003)) (node (lf 1974385) (lf 5903633721598635327502) (lf 1974385) (lf 1974385))) (node (node (lf 87421577519247) (lf 688133) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685058221) (lf 8043564129339985739806) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034719) (lf 9298240003512342544486) (lf 53332690034719) (lf 53332690034719)) (node (lf 7986798679) (lf 6493947550754970746902) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1384601) (lf 3211529) (lf 8560136017098110894116) (lf 1384601)) (node (lf 11342766245) (lf 102263507550266) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 927837185984872494) (lf 14027399367) (lf 14027399367)) (node (lf 134705812644005) (lf 1022424877887946778) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14027071633) (lf 3391803) (lf 14027071633) (lf 14027071633)) (node (lf 792729753094504590) (lf 113261375242286) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12396644407632502259728) (lf 963872580610506806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941707) (lf 936852083230507068) (lf 1941707) (lf 1941707))) (node (node (lf 7969822190145161576596) (lf 3285391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825655847) (lf 16912449620) (lf 3825655847) (lf 3825655847)) (node (lf 9076798002144061571222) (lf 1135024762163740756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8892402629997261095088) (lf 7969714093854136991758) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1297089471455674384) (lf 16644087928) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12685090993) (lf 7600896314765679738910) (lf 12685090993) (lf 12685090993)) (node (lf 105784551419033653416149022) (lf 1022408384273760268) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 13872496543862660726840) (lf 6789194535126662774806) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1204359) (lf 1007675) (lf 8191147086930162090010) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1135001673023848492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868501719538221060) (lf 8412724190796216795166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140202699514015) (lf 1022420479036063758) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1155085) (lf 3326229) (lf 8191327243009885143088) (lf 1155085)) (node (lf 11745452171) (lf 1035953267547095140) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 9298122879135705120814) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 1044959918857977888) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10182981044251920580612) (lf 3457359) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879686289) (lf 131953475846196) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1035953265466703926) (lf 6107619411) (lf 6107619411)) (node (lf 1974509) (lf 1022439175700070488) (lf 1974509) (lf 1974509))) (node (node (lf 8043618172539877081226) (lf 3391869) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622825) (lf 136354475212896) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570696) (lf 9371954913417183887446) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1728691) (lf 8191029990041315360788) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1613957) (lf 1148555360443678942) (lf 6789194540624220913696) (lf 1613957)) (node (lf 8412526040113556504708) (lf 837768490630152197) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 8264952087519248678956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332287299617) (lf 1022425976996937748) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 96217938911371) (lf 3326241) (lf 96217938911371) (lf 96217938911371)) (node (lf 95119232770189) (lf 102265185058846) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784583) (lf 7600896326860307644468) (lf 52232238784583) (lf 52232238784583)) (node (lf 132506789404901) (lf 1022424878693253158) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 118208171548823) (lf 3342681) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286643) (lf 113262180548666) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974708232082422267924) (lf 1144016568389894202) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523735119) (lf 8191147079233580695564) (lf 8523735119) (lf 8523735119))) (node (node (lf 52228882915343) (lf 11678048302) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126002723126591642) (lf 139654620758136) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126021967331868826) (lf 8855464099248444571744) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980549861) (lf 7674674278363839266836) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 79791760605869320014184452) (lf 2040033) (lf 8560289137286418513952) (lf 79791760605869320014184452)) (node (lf 1035923583015338118) (lf 9060384822) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 9298167914032467279916) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 972859989528608790) (lf 811075) (lf 811075))) (node (node (lf 5435957261) (lf 3211569) (lf 5435957261) (lf 5435957261)) (node (lf 26941189316623) (lf 11543412780) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606491847) (lf 8855446060660679245876) (lf 131406606491847) (lf 131406606491847)) (node (lf 9150666052578913616040) (lf 882806688678707256) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5972959257) (lf 3424615) (lf 5972959257) (lf 5972959257)) (node (lf 101716973625493) (lf 126457662455886) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 9372062984415078187066) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577312605488510795824) (lf 7674521152677973508110) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 720663361889681550) (lf 14362402902) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1135011022429913260) (lf 810734797969588254) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825498701903) (lf 9298276037806919712880) (lf 69825498701903) (lf 69825498701903)) (node (lf 16712130791) (lf 8191048005539336503318) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1138699) (lf 3326217) (lf 8560289139485441769508) (lf 1138699)) (node (lf 11879653541) (lf 1144016568860000314) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 1035923578652377134) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229092) (lf 1022439171539320858) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 1071953480082833550) (lf 123156980039726) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101206735) (lf 1144016568389681206) (lf 15101206735) (lf 15101206735)) (node (lf 1958091) (lf 999902478013808700) (lf 1958091) (lf 1958091))) (node (node (lf 10404368998033136959498) (lf 3457393) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 3691307031) (lf 125358687682646) (lf 3691307031) (lf 3691307031)) (node (lf 1777753) (lf 1035947767908483156) (lf 1777753) (lf 1777753)) (node (lf 974899) (lf 8191093037137563779086) (lf 974899) (lf 974899))) (node (node (lf 10805829777) (lf 16912449543) (lf 10805829777) (lf 10805829777)) (node (lf 1548449) (lf 8412553054010376405022) (lf 1548449) (lf 1548449)) (node (lf 140202833862875) (lf 1022420478901846028) (lf 140202833862875) (lf 140202833862875)) (node (lf 16712130745) (lf 7969822184643240591382) (lf 16712130745) (lf 16712130745)))))) (node (node (node (node (node (lf 155655) (lf 16712114361) (lf 8191327228716233981974) (lf 155655)) (node (lf 2885984291) (lf 774706000279355399) (lf 2885984291) (lf 2885984291)) (node (lf 103366442483872) (lf 8412643126002923978782) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025097375) (lf 1022439170599796748) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 5033385995) (lf 3162383) (lf 6936804525309719674918) (lf 5033385995)) (node (lf 15637881001) (lf 131950321729620) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 9297996778346138517550) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 1022413883174158368) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403094675) (lf 3227973) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 138550143057966) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573265) (lf 119852807913526) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056363) (lf 1022431477776384068) (lf 2056363) (lf 2056363))) (node (node (lf 120407194820755) (lf 3424627) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136281) (lf 139652339056726) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769429) (lf 1144037459110920276) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007267) (lf 8191147080333092323342) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335443) (lf 2072701) (lf 8191327230915257237530) (lf 1335443)) (node (lf 95119098552483) (lf 1026916381478387758) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490495683) (lf 9371972897029367824414) (lf 13490495683) (lf 13490495683)) (node (lf 9371950412022486253726) (lf 1022439170734014478) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 11611021453) (lf 3293463) (lf 8191291218610912624696) (lf 11611021453)) (node (lf 26941055131685) (lf 1135033558995271782) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027366541) (lf 9298194936729743179822) (lf 14027366541) (lf 14027366541)) (node (lf 57731273498697) (lf 1022420480512458788) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 810731505810817156) (lf 3391829) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466419) (lf 13825065014) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1144040757645852726) (lf 14698569875) (lf 14698569875)) (node (lf 2072813) (lf 6936615359831718608908) (lf 2072813) (lf 2072813))) (node (node (lf 52229017165851) (lf 3359103) (lf 52229017165851) (lf 52229017165851)) (node (lf 4094124075) (lf 136354743648356) (lf 4094124075) (lf 4094124075)) (node (lf 1117015867454455960) (lf 8412724223781565628506) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121131093) (lf 6936696429023057936404) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1171591) (lf 2089209) (lf 7674674284960909033504) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 981883683739484212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 837764094328520748) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321425) (lf 1022401787874983958) (lf 15101321425) (lf 15101321425))) (node (node (lf 7600770206283894702214) (lf 3309861) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915460010125) (lf 123155906297886) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 9150422829054728552500) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136904835915977) (lf 1044959919260631078) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 963857191877664902) (lf 3162463) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538930286613) (lf 125356808634426) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 9298140900131284402234) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718439) (lf 7969930265536739541004) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375596047) (lf 442373) (lf 6375596047) (lf 6375596047)) (node (lf 68723570810925) (lf 8486276979910565527582) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389402715) (lf 9298194966416557129828) (lf 8389402715) (lf 8389402715)) (node (lf 8523817079) (lf 7969840197942238478356) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1187973) (lf 3227907) (lf 8560081973902582349860) (lf 1187973)) (node (lf 7046766631) (lf 126452763508790) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 9372062976718496792620) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 1022405086678351898) (lf 1859747) (lf 1859747))) (node (node (lf 10805715087) (lf 3473717) (lf 10805715087) (lf 10805715087)) (node (lf 97318524510375) (lf 131952938975276) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297806) (lf 8855473082258443518004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909387) (lf 1022435875017654328) (lf 909387) (lf 909387))) (node (node (lf 14563877015) (lf 3260777) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 14362001492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 8412679181188222074958) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507191877809) (lf 6125012664882062114830) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 999886538786652302) (lf 15033475168) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523309103) (lf 927828389891850270) (lf 8523309103) (lf 8523309103)) (node (lf 52232909938719) (lf 127558583541864) (lf 52232909938719) (lf 52232909938719)) (node (lf 1144050661371723990) (lf 7674566193072293806102) (lf 1144050661371723990) (lf 1144050661371723990))))) (node (node (node (node (lf 286739) (lf 16712016057) (lf 7674566195271317061658) (lf 286739)) (node (lf 11476983971) (lf 1008893186875850782) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 1116979577060229150) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 1022401787338113038) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 13624254603) (lf 3293455) (lf 6936804530807277813808) (lf 13624254603)) (node (lf 3959791659) (lf 139646903238740) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 8855364992568851546158) (lf 1663171) (lf 1663171)) (node (lf 131407277777095) (lf 1022424878290599968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013723795) (lf 3162439) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914660876304) (lf 113261777895476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16175079633) (lf 1035945568885194806) (lf 16175079633) (lf 16175079633)) (node (lf 7584194661) (lf 1022431477910601798) (lf 7584194661) (lf 7584194661))) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289750265880) (lf 131956025983066) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 1135033558256894036) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023635) (lf 7969930266636251168782) (lf 2023635) (lf 2023635)))) (node (node (node (lf 106501) (lf 1139548161054703804) (lf 6936714450018637217824) (lf 106501)) (node (lf 99517413531813) (lf 1135002772535476270) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 9372026940224896368670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510338081) (lf 1022407285298987028) (lf 6510338081) (lf 6510338081))) (node (node (lf 43433863667727) (lf 3244315) (lf 8191327249606954909756) (lf 43433863667727)) (node (lf 33538393350157) (lf 1135043454465704056) (lf 33538393350157) (lf 33538393350157)) (node (lf 114362766885004) (lf 9372026949020989390894) (lf 114362766885004) (lf 114362766885004)) (node (lf 66528037642341) (lf 1022435873675477028) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 47832447049751) (lf 3424599) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550840499) (lf 15033172022) (lf 12550840499) (lf 12550840499)) (node (lf 5704933445) (lf 1144050653250650166) (lf 5704933445) (lf 5704933445)) (node (lf 7584211047) (lf 6789122472035066576908) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214846479) (lf 3473791) (lf 2214846479) (lf 2214846479)) (node (lf 94905178115550791936065562) (lf 136354877866086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107521051) (lf 9371972930014716657754) (lf 6107521051) (lf 6107521051)) (node (lf 8389566517) (lf 7674584206371291693076) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 139271) (lf 16980582625) (lf 7969840204539308245024) (lf 139271)) (node (lf 96218610196643) (lf 1080962875541815348) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023109831) (lf 9371783753541599313964) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709622460577) (lf 1022413882503069718) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187857) (lf 3260711) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 136350046027806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 1008905279020630068) (lf 122609573945543) (lf 122609573945543)) (node (lf 136905372803273) (lf 1022425978875985968) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214797335) (lf 3490145) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337364) (lf 138550948364346) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 8486529196882861523002) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718383) (lf 6493920524759159963662) (lf 17114718383) (lf 17114718383))) (node (node (lf 88521357582479) (lf 12483338298) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091067) (lf 6862972508620426952734) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034775) (lf 9298276031209849946212) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523800679) (lf 8191327227616722354196) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1253521) (lf 3514795) (lf 7674692301558441803812) (lf 1253521)) (node (lf 3825606697) (lf 138546787041287) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 8264952088618760306734) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 1022413882771505178) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11879456909) (lf 3277113) (lf 11879456909) (lf 11879456909)) (node (lf 131403519221903) (lf 98967723868206) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192783) (lf 9372080995515052818484) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958125) (lf 1022424880169648188) (lf 1958125) (lf 1958125))) (node (node (lf 12416458905) (lf 3391851) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 15435874388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 9371954909019137376334) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175145137) (lf 6789122473134578204686) (lf 16175145137) (lf 16175145137))) (node (node (lf 1297054836638023696) (lf 15435874309) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8523276319) (lf 1035914782559354910) (lf 8523276319) (lf 8523276319)) (node (lf 69825364418639) (lf 1022401787203895308) (lf 69825364418639) (lf 69825364418639)) (node (lf 13872496543863466164280) (lf 7674584207470803320854) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1204357) (lf 1024123) (lf 8191093043734633545754) (lf 1204357)) (node (lf 1351717) (lf 94566926155820) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9150548917749667250206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699579599) (lf 1022413881966198798) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11476885643) (lf 3227925) (lf 7969840213335401267248) (lf 11476885643)) (node (lf 11611234443) (lf 1135026961791287386) (lf 11611234443) (lf 11611234443)) (node (lf 14698537163) (lf 1116988373153251374) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394310) (lf 1022435873407041568) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7748434236364146507923) (lf 3293511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 123157382692916) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1144034160575987766) (lf 1728595) (lf 1728595)) (node (lf 7315693613) (lf 1022435876628267088) (lf 7315693613) (lf 7315693613))) (node (node (lf 981886983952621714) (lf 3187075) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 125359358771296) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509721) (lf 1144050653250650196) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056371) (lf 5903633724897170210836) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1155205) (lf 14093884496544902529118) (lf 8560027928508030550048) (lf 1155205)) (node (lf 6641602578041397330052) (lf 1144009971319816199) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630151028807) (lf 6862972516317008347180) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510288977) (lf 846758100450377748) (lf 6510288977) (lf 6510288977))) (node (node (lf 96217938927759) (lf 3244321) (lf 8560262142076933308496) (lf 96217938927759)) (node (lf 90673421238059478307651596) (lf 95668115193886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129756332327052) (lf 1035926877187260468) (lf 129756332327052) (lf 129756332327052)) (node (lf 66528037642313) (lf 1022418281623388198) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 84023517546408279848181766) (lf 3227993) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824083) (lf 16643981366) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 981886979388637242) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735143) (lf 8191093036038052151308) (lf 8523735143) (lf 8523735143))) (node (node (lf 2080595991) (lf 11543814188) (lf 2080595991) (lf 2080595991)) (node (lf 1126003273486450842) (lf 138554572243056) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610245066907) (lf 9298276025712291807322) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980582645) (lf 6936768486617095995412) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 335897) (lf 2072801) (lf 8560226086891635212320) (lf 335897)) (node (lf 8486285992611741450374) (lf 102263507337270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 9298122878036193493036) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859683) (lf 1022424877619511318) (lf 1859683) (lf 1859683))) (node (node (lf 5435957263) (lf 3522861) (lf 5435957263) (lf 5435957263)) (node (lf 1433647) (lf 11543167020) (lf 1433647) (lf 1433647)) (node (lf 122609573945487) (lf 1135006070466052148) (lf 122609573945487) (lf 122609573945487)) (node (lf 8855486620552901755048) (lf 1044959919931719728) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3825410069) (lf 3457381) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995749) (lf 119860592590926) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 9298239979323086733370) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129454063665) (lf 6493929531958414721038) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122606218076311) (lf 1089620) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091061) (lf 8486285987109820284958) (lf 16980091061) (lf 16980091061)) (node (lf 53332690001999) (lf 9372026979807314968678) (lf 53332690001999) (lf 53332690001999)) (node (lf 7986798647) (lf 6936669408524805292054) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1646745) (lf 3227913) (lf 8560181053094384680996) (lf 1646745)) (node (lf 11879653543) (lf 1026922978548154426) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 963865983540707374) (lf 14564270279) (lf 14564270279)) (node (lf 128108474179749) (lf 1022425977399590938) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14027202705) (lf 3522875) (lf 14027202705) (lf 14027202705)) (node (lf 1071953480082866342) (lf 11677630510) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 101553901350691461298454544) (lf 981886979388424246) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1941675) (lf 1022431477239513148) (lf 1941675) (lf 1941675))) (node (node (lf 1269787) (lf 3375473) (lf 1269787) (lf 1269787)) (node (lf 3825655831) (lf 17046683732) (lf 3825655831) (lf 3825655831)) (node (lf 9076770979996205891734) (lf 1144031961552699476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974965) (lf 8191075022739054264334) (lf 974965) (lf 974965))) (node (node (lf 10625756950164884619280) (lf 16644104312) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685090977) (lf 837756397747126302) (lf 12685090977) (lf 12685090977)) (node (lf 105785658228184424664121374) (lf 1022413881831981068) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 13872496542763149099064) (lf 7674638250666331865110) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1335431) (lf 2072827) (lf 8191183115727181119514) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1135001673158066220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 8486511167091189219358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9371954918371161194702) (lf 1022424877082640398) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 9887652990688889487364) (lf 3162391) (lf 7674692312553558081592) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 1035953267681312868) (lf 12550758563) (lf 12550758563)) (node (lf 14027415749) (lf 9298140893534214635566) (lf 14027415749) (lf 14027415749)) (node (lf 9076870067985174806694) (lf 1022408385884373028) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182981059645284720644) (lf 3178833) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16174686381) (lf 136351522422836) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 1135032458745249846) (lf 14698602707) (lf 14698602707)) (node (lf 16175177901) (lf 1044959922616074328) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 138553498501216) (lf 16711622809) (lf 16711622809)) (node (lf 1008925627905540248) (lf 8486529212276024311894) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9224480056518695862450) (lf 8191048004439824875540) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 122887) (lf 17114833145) (lf 7674638256163890004000) (lf 122887)) (node (lf 8412526040113757855876) (lf 837768495663366196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 9371756731943835041836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738332016672) (lf 1022431474555158548) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 113810124955787) (lf 3178789) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915728511141) (lf 113260301500446) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 837768492375031860) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835916005) (lf 1022425978204897318) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 118208171532435) (lf 3359067) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638579237) (lf 12482936890) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 9298122885732774887482) (lf 1761367) (lf 1761367)) (node (lf 8523735087) (lf 8191183108030599725068) (lf 8523735087) (lf 8523735087))) (node (node (lf 6375596059) (lf 12080021509) (lf 6375596059) (lf 6375596059)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (node (lf 1126021967331803290) (lf 8855473106447699329120) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980549813) (lf 7969822183543728963604) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1187975) (lf 1974497) (lf 6789194542823244169252) (lf 1187975)) (node (lf 1384489) (lf 117656670355510) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 8855464070661142249516) (lf 5436416071) (lf 5436416071)) (node (lf 811043) (lf 1022435872735952918) (lf 811043) (lf 811043))) (node (node (lf 3288604689) (lf 3244337) (lf 3288604689) (lf 3288604689)) (node (lf 3288719375) (lf 117659287601196) (lf 3288719375) (lf 3288719375)) (node (lf 122609439662223) (lf 9298167918430513791028) (lf 122609439662223) (lf 122609439662223)) (node (lf 909421) (lf 1022424879901212728) (lf 909421) (lf 909421))) (node (node (lf 5973155865) (lf 3457383) (lf 5973155865) (lf 5973155865)) (node (lf 134702591025317) (lf 131955220676686) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 9372080998813587701818) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488242360368) (lf 7969669057857863204878) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8191075032088930599054) (lf 14630469637) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3959873583) (lf 6862999530218191224862) (lf 3959873583) (lf 3959873583)) (node (lf 53332689936415) (lf 124805710831654) (lf 53332689936415) (lf 53332689936415)) (node (lf 16712130775) (lf 8559982887014198624278) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1006739467) (lf 3178765) (lf 6789194543922755797030) (lf 1006739467)) (node (lf 12416524453) (lf 119855693643860) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 1116988373153005614) (lf 15638012101) (lf 15638012101)) (node (lf 8707908163813707907236) (lf 1130525562596212762) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 1071952929991475342) (lf 125356003328046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16174948559) (lf 113255335444534) (lf 16174948559) (lf 16174948559)) (node (lf 1958059) (lf 1022439173821022268) (lf 1958059) (lf 1958059))) (node (node (lf 10404369013426501148690) (lf 3482023) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 93696104703966975552176150) (lf 126458199326806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 1135026961187029076) (lf 53332287348821) (lf 53332287348821)) (node (lf 811091) (lf 6936723447322287325198) (lf 811091) (lf 811091))) (node (node (lf 15100813471) (lf 16912539772) (lf 15100813471) (lf 15100813471)) (node (lf 12416589985) (lf 8855274911780210950174) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195679) (lf 1022424876948422668) (lf 123710025195679) (lf 123710025195679)) (node (lf 136905775456473) (lf 8191183113528157863958) (lf 136905775456473) (lf 136905775456473)))))))
set_option maxRecDepth 524288 in
private def p36482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86c15951ff88ee11f420b51fd8e86123427351fb8b3615ca81ad0351f560d24825401f80c6007c11d4871902e21c28fcd0bf12a147de87d82f6a3eb196c39d87d7048a1a2a8f9c7ab0e2a20a640b882891ab25fc46a491d92fe2472479c5e5106d21c643888f2a22314dc888495786721e7a473c34d12ae25fc47351f1806e00ec1898291059d36761308ec6877b0ba41de40a380ba367405151ef8e821a628f6c97f12ad47ae39b868890ef262c43b805c917b24940f888fd1179471e02e91c7043947a63d587150cb20dac1b48217077e19c441491e792aa264c4d051e582ca01ea8f1c55b0ac607928f0c1f723a6163a8efc933113f265c44f4985933e26143c051d183e247444515111a3be047444ac9351103266444a430f910244441874c498786312261fcc3f0786313a8efc4670b2136768e78874926f24dc4c58d6f916e07e26b5c0fb026535966b285cf0ba2174c6b54d659aca35bc2f18d9c9acb17942f48d64a3bb059c0a05139a2722202474c99311d1476e3d989879326261c3c051d9931624da8ebc8b3110f265c44351d583e2474e49b91d1931622da6b4d1d11ad2366a8e8c5e50bde35b2498c7d50a9a24c434451cf933222028e6c17101e601ea8e5c0f500f5472602088a10265359e2f285e91acd471e4608874a38b17245c551c3808e0bfa461c98b11854706075807a833305cc03d4197833200840cb4d698bd235a2190c323064201ea8dfc313237b1d1417d51bb82a2057c2a751b98a3e105422851b790461d3424b883d0f1e16ea8d7c8230b7e16f437e91ae852f46a42e0870b0a4e149414b8293005946d619b833522d924be4c9892ea36703dc03d48f791fe23da8d8c31105ed257e4bf895ea35f1e3c41e51518cb645428d6c7cf0e6e20da8d5c0e9018d46a638087990b81469e21d8688a34b13fc27251a3891a12b28d0c47f00f542f641290bb077642f419a833722e522ae4cb88aaa33f22e443cc87900b942ee4128709053e0a8485d48ed931623b2478c94911e14676398883692e725cc376517f892e45fa8b7c8250f3a0cd419b916f0b85466e292802c99ab20942de879d077926763d68cd490db21b44ce487190e2266c4145199904a0a6c1dc519785361c2a8cac0c309cd464e412829b0e9e0ed43c8883c927f26a449f50e5904a064424e90e52323209415081910775463e039918d80ee080a4a7c743224521be437894ea28301748a08390a31704340ca5189821a05228c3c7310fa620da2d0c57f0a9d16762ce80770b41461641283bca307209441e5181904a06348b1457986021d722b9c5790f1e15ca8bfc7430e1545f624c849500591a3632d868ca2f7198c3a4844f0fca1a7a8bcc27b04ea19f28bbc6630cce095a862d0c5106d25b6438896d0dd945d6376899b135225b24a0c99f128145ce24e916ea2e302640c7916f893600b28b6c493091e00b2873d0e7128145ae0148194a2d31a8c345516792ba26b28b2c6650cce00b28b1c51f0c1e170a8b0c7d10bde20da8afc99d133e25e28aed0bf12ed456e3959122a2b319843de87210cf9455e108825ca2ab030c8a9c29b05f5452633087252245269e8a489a692bb264c4ae496f92de1bb28a8c43b0d1924c64af897f1261453e37e86fb0b7520de40c8836a29b13b43ac514b877e101a8a4c9a9133523664bf88d8a28f09543a58258a28b012c12a874b21f9450e1c7805d228323bc43cc97510f144fe206845285db012c34882ed04ad0dbe01d8275041208ea1b2c3650f160dba054c037058a02a289ec15501fa046c0f9913b912a44e64cc88b48303147c2de417f830200240bf4109821604243cf5137865e0ed27dfc0390f7604aa1a1c7910f3a15c21a0cfbf06820d0c8504fbf9f8e0cf47df51358aaa15743cf5133807205ac03d51318d2a11e4887512f841208e2896c04d08261234228512ba2461c2c411819ca2531c8c38e86d689b7136c2098450a24f083c15146d58daa449422b8455099e1034256512588e611d425646d589b61b52891c825052a1c2a890c173090a446a88fc749223b1234385510f8096443a88dc04b04f201ea091c10702454466137838aa22f208c880911585221cac889c4910e1544464cc88dca21f09640158454a21b11d42678514a217013423c807aa2130b1c8805107820e0d740915105a2021cac16651038906203c3b686daa20300dc05448c19332230287dc04b21f543f613a90fca1ff002c000821d0e2e088287ec04b0412096287dc259003201ea87cc04b04ee096a487c997121d43de285807aa1eb0e741cf807aa1e7120c03d50f1831a4382877c1050251435641185fb21a943b63a884eaa1d71f7c2cc8570a1d3061c0c5802ca1cf21b44d550e58f3a170a85cd0b90b85438e224802ca1c3209414a83cd0771437e39483d905a1432e32c87b30e2e432a86ec32f06d919ee330867aa1b7208c24885c0905f207c3938491105e1e242e050d9872e0da286bc42b0059433e41190cea1ab125c2dd50d39046147c30584970b8543463d78719078e20a247ac99f11e9433e28f84970c1616ea866c81f105d432e10d8672a19311fc36d50c7910e265c48f50c58dda26ac4b7c99f12dd430e19a8258a183103423987b9085d42fe4d489a6a17b17043ce83baa177170485cc5250a4e00b236ac41308b11b4e36980790da9) (ReplayFast.packedGroup 6 0xd3262fc7150e32317a906c32f241a44da957c3b10f3d48763e0921ca55b1f943cf52ab89fa498e246874924c54aa63e0867aa4ab1ee492a52a7811200b2952c74f10794a8e09792a18b02153a94fc16102814a7611a867ca537196c3eb8986a5330cbc1db529787c2356294ac2a107714a4e14d9260a52305248c4810f076d4a3e43d899aa33f467c0f7528d90ee222a945c079251301d42d34551886215422d0c5190b4143663dd90d8a50f1c24168528582ce051a941c0ed09614a0613c825aa4ff01c403a8202a4fb0cbc1b45231a46220f293dc3fb05ed49e60b18140a49b14649265277846a1c94341527580de169a939c723085d49c63a8870aa4df0a541da526d865e1e7a066c093019949ae14a9260a4d30234880526784520b32932c4910b7549563ee9254a4c7113c2705261879644da92fc7b5130d497635084310d2d495635f86970d3a1bbc3a5917924aa095292dc6a10afa1fb24d3c9a7105149663a58696a4af083411b5255841219f2929c40d08a1494613d8254a49f10c4270524d8b021532925c97324931fb4923c95913194916391842d0cf5490e4c289aaa4830a6c17f523f87020d9a90bc721242d48f604880c4a47721b44c75239821a48de0b28140a46b0a1c36b52338f4a1a943f752318dfe0ee2917c98f0fe148b617d82fd05320962915c8e310e948a614d83b4a44f0ce4912c0230325488e04880cca443037c90fc87511c60c3290ec23506cd486e139826512e148664328888a42f1ef433d52158122031a908c4fd091a1382903c317062a01ea8f5c0eb019547a607a8202a34f09f411f5107850a1b5a85cc31d063601ea6b5c10d028126a63d385870fd9267e2b985710a4605024ccc5f9132f147c2dd49938b061fb24c8c2850db5138e37e84e29317103422a498990c621a24c1c5810fd9028e01780a292ff205c8f4429790460a5a4bec047242124c632d893092eb208c85c49738faa469a36ac04d0da925c632d9206877b20941de496b808235aa4b4c65b23d504ae01b812a92cf05ac883466f8cb219ba08dc03102351a2632d8688844700cc111421f8066087a110c03304410876019821c884700d4211441f806a107a20ec0350839108601a8420813f00bc04f40a1805e028209ac041026904ce0208132826f010409b4131808204c2058c03f016102ce01f80b2816b00fc05a424980860922125c0430495091e0218246823f00c408f4425806a1092112c03304490936021824c823b00c408e443f808a10fa220c045088110f6022843c888b01142224443808a110a345c65b0d15249e4cf892692a7267c4a9487b935221ea205c9a9081525664d48958925726a4495401392ea004a484c9751211233e4ba88ce918b25d4462488592ea22124b2c97512cd23864ba88e0911b25d4446492392ea248a48ac9751229219e4c588669227262c4b249079316241a466c98b1199228e4c588a2912f262c44b48ff9316244a46bc8ff11ad25564bf8972929725fc4be494993262642472c99311c924a64c98928928f264c4aa48fd91fa252a486c8fd121924f647e896a924b23f449e491b91fa249248cc8fd123124164a4896891f7252447d48f9929223e2471c94911c523464a488d0918f2524463486593322192480c999120922b64cc88ac90c7265c43148c9932e251a43ec99711911e064c4878090f7260c3c046ed92e21bb2238c91b08e1102e480840a80bb21f402e487590f60172439c87500b921a6439805c802721a4009486b90d6004a433c867002521964328012a2d31cbc32d9168875f20741d745b3903616ca338c6590ce119ce32c8672882701342095205808e48128ffc66523fd477602491dca357011c8d551ef8cc647ba8fec4ff23f946e602691b8a37f0a448df51b78c2246da8abc04b22ad0bb613b82eca28b09d48a251478096451a054c0ef015145e63309178a27f013489f51558ea245528c4c0492311458639e9160a2c7208c8b141819046060289bc825226d136e02684daa25f09d4897513184f644c2091c0390245440e1439102a213022c88442558096095212bc04b04ad0966025825884bb012c12e4455809a115222cc04d08b1114e026845288a301342284457809a115a41ec8211079096e025825a847300ec11c50c38096430a2dfc8230b7d16f641185bc8b87208c2e145bb904616ea2e0c8230b8108563338214882f199420b4129807204a2092c0390249032602380c8819b011c066469f8cc61a7a877c03921dd050e0248142828b01240a24149809205220a3c049028d032e02380ca818b011c06240c7808e031a093c039024d05060248140a42700e4095467d8cc219f2340c6610d011a76331869c8d37198c34d46998cc61a6234bc6630d2d08de01d8236847f00ec11f423b807608ea11ec03b047910be01e842e876b20941da43b7904a0eda1dcc82507710eee41283baa1a3205c868467f8cc219fa341c6610d05132e02384ca803f00ec00f51f18e3e47c28d4c823235145de0259176a18300f4860486390c6004a908c0c50126025604a870a882b115433284150f3d483e3cf81172411483638182a1053e1e7c905c5210a4600b2904c703241144460ac803522214826380809b22c9481e39b868a899703ac26692048827132c2098452a40b02540635203808e012c17c52018e2e)) (q (ReplayFast.packedGroup 6 0x12caa04c71d0a1a109c25854078ee6101aa02c71d09fe13949c384b28ed7039c91e47678ed61d9c38554038092011c0f35401831a45bc9fe519b8e120a7c8cd85baa7ff12442df53fd831a4ff48c2516f8f3a45ba9fec709053e0a844ba5393a72626329fdc7e510114fb6013823a934f269c41b4afba7da2bec42f8b0292e7196c4b953ed95fa2bec581885527d94fe60b18142a7ef1e742db90bb23094fd63a6861d23054fce4a486890fda10c42be8570a7e3113c95e93e70af61a7c8ee827b004e09529d9c60d10792bee57d93b315f94fb69068b06a4971ccc32d86ab24954f960b28146a75b268c9d5c94b0eb14ea63a6918295f72bec9d6516f8b8612748b74afb8e624ecc57e8857160e1c449d493e515f617ec57b93f127da1e749d553f18bf61f143e787c70fa22c045828af9089e16549f7c51f0ae14fb657b85fb10ae2c1c9da93ed077e20a44cd90bf106e4eac4dd89bd0a3e14942938af90be22adc0c69185053e0a8401653ed95ee17ec8c889bb137a4eac2928527005a4fa614f83b4a7cb4ecc9f28afca7cf113c3f28570a7cb215c9f68b0691e71f4447953a9a7662bf442b8b070e221cc457a93e527ce4ea442b8b07276a26ec4de87c7106e26b44d5892f10da20a41df93ed15f6147c85e8af915ee06349f453ed8b922bda9f5c5b721794f9e9f38af727662bf442b8b070b922bec2ff8ab707de2bc26b7c8771add4fa655b92c515e14f9e9d58af6a7cb17bc2f48af915f6147c2e685e90be62bec55b818d0b794f8e8c0818d0e1246129d5d3d127554f7e35787eca7af0d1433853b3a41a2c1c9d9920d160e215c57e83cf10862c243e387310e4e4f5c41b89ad12924f7c3578aff27c31ef486653df8f8e215c57e93b50fda161c57b53d78bb24f5c57c53dd831a0eda9ebc5d30bba178457d8af5156e147c9eb511f8cc6447a9edc9ad12921fb29ecc49122c54f5e0c69306a7ab4e6c33853d38bf249929e8c5c90b8a2bf442b8b06a79f036c184809f239e23729e6d39b0fd94f2e3f693c9a48e1a229e3c33302120db29e2c8e51292261c1a7852d0fe14f0e3f793c1929225ea9dfc7e50d2d4ef610d878123da19c29ddc32910f54ee635f8814a76f10ec49853b595ee1eb458387a72767214458253b18d424ebe180875aa75b212c58453aba4ca2bea9d4c85d1609468e27e91a2a74f1f743a9523f935e26b48f689490ce21fbc10b923ea74b1e441b353a38922464425a84ad01e244029d0c95312f14bfe97f89aca73f1abc338939b0fdd4e76357866ea737254c4c753998eb218dc3f653978e4612b425a867b01e21b34365807aa72b1e3c40a5393a17e20da9c8c7af078620a28aed15d106d4e3e1f18af0a53b1c9494e520d8b962bda404c82524191ffe087811110121ffc3cf538d88aa114489692cca71705149c4c111021e1e7a9c3c08901ca440498480c5270b12343a8934ca70710f4448c91911214e0614c825326ff1d2c17b537d804e073c93c537ba6ca21a225bc4b70dea12ba45ec0e1117a13d29bcc335053e0eea9bbc11b07164dd6478889aa6e71174204811d269610729b8c16902494dbe179934ca6db1a1c124536b8e4a19f29b4c0e1116e24840f884f5033e12e4984536782ca09e41d048d38d0e0924221891911a54476217872322394d9644f887d0262091c0cf82d701894d8e01780dd10d14d86439888102394d7e37b870909654d761ae8126a6b7204c24286d90d06204c9a4871b0db14d663e0868289d3246445444e389c613a2471c74710790c2e43a88e306154cde99b88bea6af01d42d2535580de16929a9c0f10a294d46098800f048d4d3e37786fd09654d3639592b2a697243444e534990261b6a9a3c10d23b94d162318876a6871bd438482cca6830e4c203533f8e521efc86644a1894212a4385533d850e121440986dca677056407d854702694ce6089808b0762066a99bc87d04914cd62cf84fd08a14cce089879ea66303ec08e532f841a08ea33ac67504754cb613a8254a65719dc36e53298236002404f53278ac60512992c64d0b4d4c8e0838124a64319dc217531f81fa047298ec4cf0ad6114298dc09703294c66463889aa62f0de4102824aa62b10344c586bf085d4c4e03f80b301424c468e78888a61f046c9678132a61b1db428a530b820605f409988a3115d4c2604480e5018d4c1e24b86130b85438e90592e70ae204fc871530584fa08ea981d17d2599468613f82389b5306a40a792f30206222c45181329b0700f48d04d7d9b52360c2e38d7c9b53172c2e48da8a603147c2ba4927924e263a97fc9490fdd4bf628e85191afd4bee85790ab0c6a413a6d3c5d90bca369a97cc7cd0f96344297bc87b13194bd60818130a5e7020c05952f188d63c6a977cf111d861a1c78f52ed8a6a0472975c7190f5a20a2974c8fd11514b9e9058574a5cb1e443ce8574931711cc4c552e385261c2a970c94913594b7e102821ca5bb0b0411c52db8cf649144c552d982da484a96bc29507714b560b8859f00e6080a969c163028d4b4608d92cf91022282966c7490e154b2e0458194a59302440ca529b86524a6a963d185066e0522962c51925454b0e4428898a5830a6c8c252bf821a050a95ec7490fca113c34b52bb84361ecc33852b990061a5a95bc3cd24dd4ad614882faa5670a4438552b18436) (q (ReplayFast.packedGroup 6 0x55c40e686150b822ddc9fb9573aade2cfaab8c5bf0b7606343c7851f167e2d9cab6956f16ed52a607d94a8aadf0f8c594556da9c2211c471884916a62dcc5b78b712ad71f2c2c187a3249555a65cf85c916d5559e2328409097a5462998c14d2661559643c95639272163a896c4e3131644b43a484e6aac31a941c8555f8b562de2469c0c7018a12e416b88d2a8b7516c35d54ff88a253fc22a5333822a4ccaaaec07f01a20282aadc7230cf954a625e9528aab318b42d585f4aaaf08141235555803a005c0b6848100f551d606c808128ea0282aa9c47700f553de04194f6aaa306eca7b554f83a2080aa2ec1db28b9553623a84d308a1552e48c805c85ab20143fd938885970b2c37b82d4aa930af425055478a721082aa2c4e9088153960b894e4aa8719dc36c554183964e1aa0fd41f0b1954fe34a8258aa7b11fc217553b846e509411d553982e6204c24285a2aa6f222c44b811aaa6b03b4880553388fa167aa98c0dd014154be04080a0aa5b05540d6951caa571f8c30b94e0aa53117c21e5527829e06848e88132aa4b0a1c03d54c982a209cc098838f11e2229aa54c14d299252a2a91c07f01a202caa90c47708a1547e0ec9386aa3b03ec89d551b821a0512a8cc54b0879545e140910aaa2b120432785a4aa27022c8825345808a4d12a88c7bb065e44d2a87c017003a01eaa86c20d06713efe7df812486bf0424092435386be0d4c3cf54eb83ae53aa994d1cf26514dd69ba811e8ab71204267855b08a1542e00480a0aa13049c7dfcfbf0211541e3ef87dd08a954161a9823aaa070a1c36c5501824e0d541b0879ea9ff1d2434c531f881a15844c584510fba13f42ce408f82aa4c7a046c08d011e1c2aa75c55f29d553f624081670abe167aa7dc4c1036202ca990c47f264153e617180b0a82b09d4a0a54f7897e02caa7ac1b525e54d860189360a9e700c40ac846b26c153c65a38b1907862ea2a77c4090d0e10faa76c07f013d53ae0b392bea9d32afc56285e915a5539e0729100a9cb00dc076807a899b133426c870aa9c7240448854e18e9a20f299fc7a310510f6e1ed933e85df184c2dd42e985d20bbc38554df83ae4afaa6ec5470265536e07e834902355366156809ea9170994a45532b88fe4caa8e9c6390a6a07c48e9858ca9af059c2af8142a9ab21d4478838aa9a7053c08181a123a204c2a68c0fd02b214d444ac11d112a1632a67c5670222050aa66c0250191532e130820504415326967811ca98f037ca1f54c58a2a530e38e84b4a983024c17480c8a27707c489d811ca97f11cc26f9252a1e703dc87954bd810602c2a5dcad3157a0f9c55b54b98a8e39924a9c67112a6256aa5bcf1f0c663c82a5ac09122c95106a208b969b53034c6d4548fa91e3a8c76d834b1c6952ce0698e22a9631d5c74954af9c5a056474b4d898d563622a56c34702ae046aa55c14d295303ec098548b86ea0e2aa43d4871e1a119478d4d9da916367475954a786964b7aa52c76f0da5528e0ae81551c81528644c811ca93f039404480c4a93b214ca28549b807600dc169549981b2525e040809ea92b2154a2854938cc2199c982549182c20414092548fa91e38e41a28e2ea91f0d1c1a48ea6a91b01d41179212a91709b41338e9ea91300d40198ea8a90f11b42348f069c0703640708e02a6532204994548588020b32a41d4511d015206394878707b24332a3fc35d287151f604480c886171d5c18549c588ee271278ecf191d2e3a643188e929e333c7478b86331e313c7631e86351e3948d63b89234a22303f4888547b85ba38a2a28c6610cc651426b0c4bd0a863582a3cc1692425477e09991df0b19519e0838128a8a35144a338ba38d561abc5d1547799c6339e3528ce6a8eb44e40f854398cc2199ca1c4dbf8cc2198c6decb990d4a2e5a6ddcdbd1b761abc6df4dbd8d4a1aac6de547389a6114aa38c66b1d1d51be0a78132a8db14e4588546b8042049aa34c78d0f32198c33285770aea133c22954678cc2198c5d2cbad0d4a2e92a32c6630cce0962a2bd46328ae3a5aa31c63b0c723c5aa30c6610cce0a0411d545f9d1e14dc74b545d89ae4c22a2dc90510e9271633186650ab61152185c2dd061527064e089c500f526ee4dd89bd00f551661bc8e48a8af18dc7495435807250d2a2ac14d0615514e7598e4506923baaa28c6610cc6513e5d38bb50d462ebaa26c16b2425512e330866316e22dbc3518b6ca5df46a438087990cc616eca1d860f00ca012c026806113e2167c97754498cc2198c58e8b1b0d462c62a23d43716215116330866300ca018c36b54439d4619ac76f544197321a8c5cd543f90ee506a915d22b061150f61b782f6a877062c0c39164a87309fc11d54379d123a0c1a48e2c9cc73c4c78e85471cc550d6083808b22c950ce3308663286301dc03a86d6a85f120c3b8942d81ee145294ec7c1253950ae43a88f1223150a637786f705f5509e1b79415284b1c9433d532782ce4c9aa11c1670ac611dc2d15421881a10baa0fc909127150762b4856f0f3d506e45b81f6a83309e412c5417820a05840a25415841208daa09c0ef220142061719080a7d30cd49f452518d3e494434b54118d060a0433d540f8e560b4a9cec19125294ae63d2939ca1331f7495c879e9e873d0c83982ad21314a0e07a9282a81b1c74289940b81da) (ReplayFast.packedGroup 6 0x11d498e52dd84fa4b7290dc7cf2435317e3888c5e92e31f3c4b8496b829a25aa4b4c7cf12d104ae0b4812a92cf00e44b34af395f62bcaae3c0e52b8d539e04494e6abbf05a499154c181d25302a10c473284151f6072947c91c71f8447152778f8249da929c47324a5104e23a8412a28b08248a2513f88e644fa897c03b225d57763a880c305fd576e3f09250abb306a40d68f88ab1b0cccac6489582b22252aebc7bf07ae4332aeac61b11c5574e24285a6aba312444cb419985060662ae7c27d046d573614286dc86c305ac909836106bd572eaad842eab931c9c866554388fe550aae3c08926121d4406255c583aa57143a8923cab8b075490a55c38a8612f421e55c18fca1a72adfc1db23d556f603c807704aa009c0a255bb8082054c43b52a9846e4aa411c55b98f7219f2adbc6190ae50bce14e82f3012956d634a8452ab6709ec34987f90db156c607584d703b24852ad7c75109c956b633b823aa5db03f40ac92ecab5709cc0af8876aa1f1c7c3ba422f824a484c010950f045e4402ad4c0ef276d569e074923ca18f431c27a55a58dfe1c2427555a38692047a89dc539227556860d194bcab3f1bbc37f82cc9177231c45d559da1622e245b4959b8b962e4aaccc17101ea360aacbc0eb019143ce14290f2ab2b026404b870aab2703dc14287710649134634784d108a556463b88990ab1f45e412c558d866200b2ac5c8b503e14cb6104932cab131d0c24695878e3a1c2aac2c9752b03063c01651cb82c6472aa0fd41f083949b6412926c85d30ba4abfc0e912f955b623a8452a6ab034ca0d42fd80e64d5217ac2fd0dfe0bd2a02c4910e4e25343c490cca7c31c849f045dba26e1efc37b90cc8a7714ec2ed8b6aa54716fc2e0851f0c4946363a7829b080a0bea811c32f079643627fec8230952022c8d4808c972f408c25645db868214ec2ed8b9717393976ab68ac6972f2b1c496c8472ad9176e29d957f173e46348588b8906822e5ca0295810bb616ec3c792a515fa2b1c1f58b2e8bb72dec3e585810a321eb440b8ac70b9a176c597812f254639744968403130a0dc47fe55818fd22182a02cb7b0b02208c563940d0406058c4248ba10be250143129007025e2cbaa02c4ff280955fe29d918d21622e241a08ac72b0655b65d083ef165d54461158214a4e749cc25944af895e12cc3919420a5ab4594860840d0f3e0cd4016518da16212445c44b9782e2080c03985a701da03d496a90b117122e7c411851f0f5a16ec25984af0de21c34391872b08322e5c2178ae32aee544458b90d10436268c8f686728a7746342e5853b177e0d0456883ef1671533e3328661085d5016a06871d280a080c2568f9b8cca198403b842e8a7746342e590b11726124408583412b064b5429d4e6181ce48522edc163299e537c2e0453b8b962b445c285db0afe146459c87d9025e168449683e1169e4b4c7cd8e5d1cc20fac29d8b07130a4a4c1948b20a31b42c41a08b7516d21244abf8ac11652560c5b389d913ae46dcac0918d2ada17049fb83e1167d560e28f860d0b7546368c68b28ab0346dc594878f0fc617048c6d18915822d9c09792d510922d4c5b8918d09de400c423858316e555feabd8b76aafb0c648de557b95820fbc594410b82d20494991810b0b8155de01280290a4a064c2e054058e3a1d0c27f9405095a1034892845528421af4ab4c4050ee94ff607693b7811644028c6c0f5231a14521a0c1ff068242c6ab485c50b8e2dd21a0c1ff06822e240ff90b10922265c4a6878f27fa1eb44f389eb16f64edc5a2957703fe55e65d083e3165d55de30a94e111c621244238b5917322e6c5ce95718faa160492553fd83fe2daa9dbc79d27ee4ff2977c711272142ce3d189a6a16307fc5cf50238e56440425b4fbf880620521a0d5710b962e4c24883410f1e25362e081cd0b750d062e58491132e2e142bf851903fe07ec0fe840507fa100c1a0859f00f2120423e95771f7e2eda1a0c40307fa10142e58491132e2e142bf851903fe07ec0fe81e90682408c424885b0e3a2efc5dd85d90fa21e9c4a684ad21662d8c8b089ad125e25242a687ed08761a845d887410ee925362ec84ed09fe18fc5b1894d217e4582811c5cb13f627fc03d8491132e2e142bf8bb72162408c28a861329c20bbc43087890a4a2054366842ea047265c5c290b316c6175c2779022a167265c30985bf039644b2811c9ff13f642d485581cd217a408c1d48b4ea163172c5db8491132e2e142bf90b116c614542eb84ef095a42d484d86ef0dee1cac0e982fb15d60c0c58350b18b9612444cb8b850afe184ca7085bf177e4c8c2ec8fcf0a7242c21a0c491132e2e142bf851900f255dc5db83411f7e13b427d847516c6175c31f894d217e45845df861511c642cc21d8bb09f7f124425684b70e461cac5d4910115d6008c0108089273a08e40929429169e0d945838b2106060f0410d906086832edc03c8491132e2e142bf8519104627fc4fd842d1b062ea497786590f620d045df861529c2211c471883d16c62eec5d8872d0bae1abc9db4341976e206441885d90fa221848ce88151f7e26b43dd898706822c82abbc07913fe212442d871d0a1a2efc5dd84ad0bb210b46c18ba90eea1cb43a1874116c62ec421d86a5126155d623e84ac932f183c4cb557193ae27645b48b750922)))) (q (q (ReplayFast.packedGroup 6 0x46a4b3885c0ad6313fcb5896ceadc709d412b56e18d5e4ae429987ecadbf208c3a29114adbb07940f080910191465e3a29196adb706440c79164adb320843a79114adaf16ec3c7883cadab4f144d0563f8c2a0634b1f51fd89fe47f2b69c6bd0ee95b463f1861b230559c629285272ce21c2ab67c71d09fe412ab66c4ff091a12c284dc63b21354b4607d814d25a15b2e30e94e0ad935654b2e56c7ac4a4942b2cd5d3090a59629ddc7cd27755b163a38696ad871f2c97b8982a5671ca4a4092b2a39321940a691c8ad831f8c3a796bcad7f187447156bd8c3620f2b5dc03d00761a0ab5cc7e30ae14a8628c92a0ad6f124425956b593422524b1456b38fda14cc33756b1a9ce1392b57c04d2416507408b56ad912e2482b55c5890b1650fa889c4b3222612d2b54c7010f3d5a9e27e8654a2e70cc48b956378c0e58dab52d58d0f3d51d60ad9474ad4713b432a56a18fbe4c02b0ac66b083d584e14d918507720cd419b96150dfa127424d9613009600b29cac78927295a7e2e48b94ad3b06341dc569b8ea2139ab4cc6a1083219eab4bc46d09e958de27e9636ad2b31843518c62ad271f7434b56918f161e4440a568f8e4656e2b46c4bd0d11233e46788b8ad171fb429592b8ad13012c026869ead0f091c46788a4a1af1cbc86b48bb91760882b42d3d317015a0e2e48b8ead03262c270567f8e5e1aac3e4868aacfb485417d566d865259b2b3dd1d703e14b469688130acf31aac3e487eeacef1c8c33f567591a221aab39c4970bf616fa4abc0290056255ab38c29d053200b2b37c7c90d1159b63d388e512920d3c29a87f0acd7147c3cf5669805610acb0249838f4e260ab14c7a72c5159463d39650accf1d4424b870aaccb022c0cd4927a6b21064493566380420492b30c75109c1249e3d3867d06d61a8408c892693071f2c4c1565f81c2549ab2ed3330335596e03b965980ea1b72493c9270a79595e2ff88e7a7fe57cc874477d8e26086c357939f0ce21df447356558e1e1abc3ac5653a7421d62b28c65b0f92582ab27c7470fc21a629e2c7a72789181630294e0ac9b41747bc81c31fd937762468ddcac9712dc23984aeac9300ec01b82caabb300940148192a5431f2c95051138a1610ba825c48d09653ffe014819c9fcb1c748894f8b86ca0da413e87c104713dc6821900b03723f827b7cf711fca070c8284f5b9ede40040d88f5a9edf06b40d48f8a9eb33d648258fe303863dba7acd5d91ffe06c47ac4f4b9f2e3eac0e18f4aac8f05ac991564583623d5ab21c2452c1d435e355875a9bbb13f42734dd58f82435a6e5cddd1b961a946ea56418d5e3762b1fd1850dfe1c2441e878f0b85128e25184ab0e1558f64a5875ca73f1c3c9cf563b8e1e1abc95c9639a7421d6ab1bc48d232958d637786fd095958ce23e842eac631cd43ad562f8d7e1f7434c50d78e4619ec86b867ca2d700948b5491b80ba246c27a562d8f721afcaad562b977a2e1cb14c7cb0b021fc2a2dc46d28b5589e0b68126ac4b0134226802cac471bf42e1562181e24eda9e4d3c90fdd25de9d092ba92b325644bb561f85ee0bd43a89214abdf57bc2dd561d8d563722b0dc099011612cab0cc049008e0792493c9270fd9585e0c685ff19ab335438485beac2b1e741d885c0ac270bdc8d582feac230d0c8ee857aa823504436d867aac1f1f2439786ab0d16491c3f7560d8052572ab05c81b0a362612b04c67d21921a0aab8c7a72ae1581e30380c303c5435e11690d6ac0b1a0ca088236a32b1d448ca51fd891a1c748fe94e709654e963c193a4a4cf0a4c933560387c60fa45f45601a3da252c33882ab0eb54ec63a582f727621a62affc29b226d57f605c84e2abf704140a155f9a7ca051c0b08368abef1c543d58670a2e71e7419991730b8557d624e802cabe7149424d85baabe312448ad55ef8f321c2a87bc51121ed57b638f95eb852a0b32900c28d240147d635291f4abcf1d1414883130e3e0bdc1b782cca81f1ecc35795e4929f1c7c24b894ea7a7147c9e953058e56503c98282d0a787008c0138194a7374f0c3ad49a58e2e1ecc35795e527364aea4a9c70f0d46254caf348d7878e0a3418190d12402235c4d255e986de567aaf3c6a323e936263578d88abcb0e143e687eea72f1ee49cb53038cc64c0a871c61921c5578e3c592b6a277055489d541f88ce507a9aac1af26a9474e0ae91d2aa3b053ca8e550182d654028cdc2a1233542663319098a66b11d499a537782ae4dda925c7d5249510560268414ab5711bcad555278206549aaa8c0d72aa142ce3e390b2aa5b18bca96529f820a4a7a9adc28726b54b6e39192daa58b1f64962513d806244f2aedc7472bb5570e23095c2ab47055cad151cb8092472aa6dc15729b553de06b94f6a9b3036ca6c54fb81ae53eaa77c46929dd4c7e240931ea9bb054ca6e54ed81ae53b2abbc49b2aed529e13094a6abab055408e531381a24c4a9b6c26726d94d261439348a62b11fc98a52338f9248ca205c65d081556fe3f095d4aa870a04aa155b589ae56faad6c4792b69564614095ac89a311e426845db890656421e8c3d10bb519d61408674aa2b05c4a8a550584fe5412a7ec64129f957860b69322a6570a04995553f84f654fa177c49705dd4b7e13092dea813123ca0452b98e1e4ae29aec16b26b925ce39c8972a63b) (ReplayFast.packedGroup 6 0x1f0493293ff0f3a249c1fc96468dcb2804502822d2cae5e42370d73b2f021f343f4832d103a5e6c425884907a2167429d90b10b0e2e4c5db8b852e565c845d88ba90f821c8cb6286a12d8626a437086e51d2a265431d93aaaf375cecbccc3e3177d591e3e089272c8e0db2b62c7e12d8a19ecb749252af2f1d1c3f086151079338e35586a519c55e2e42f83d0af035e0492e978aad771c84b5d579590960f4293ac07324e95e4e06190ecaf170f8cbc5979187c22b4abc7c94b2f095e3638793c18d5e4f7c9e09784af175744bc057898b962efabc0d7812f0f212caed578187c65e045ca57858e6613bc3ac57818b920f8cbc0578387be31c2bc0c5c5177e215c1e8577f8d5e2eaab90c7a72e424bdabbcc0832ef15df63e686ab27c6491e92389a8aef7241443556a78c025a9a97bc65925ee4f7a987c0fb261d595639984ef2ca95d7e3f2975eaef306d4985577789de1d72bbac7310eb1445641186630e964452b69c7412da55dce2e38b8ea3bf054c8ef57719b1e47d464c576f96d6217c5b855e58f525792bb6d3e117154f7e3d293deaed71efcae4568b903e5a2abb4c7a519b95d9e57383c116395d9614882ccaec7030c18887512569581e0ff9606aec30a443a2831305ed1b9e37385b2a66f081499b8220aebf113c2bd575d8e861c7427f83fb0ee95d6e3f2874b0d315d66038806f07410b0e1f78bc885730ae4161870a8d371d0434d46c38d861f943a084470d2d5d5e42f8bb6a55718049555755ae8a351aba9c5c91aad5d162e48b42ae871fb43ac857d2d455c16905916d2e0a00b2b70c72322da5b8401657398f4e1fa459183852c555cb63c49264ae2b01bcb9c56f990be2d2ab70c42b095959b64a487a70cb259b2b6bc48d2e295a2e3a892b2acdb5a2c4c342b5851a0c0c15a52ad8cc64ab29dfc74b277d55e637e9162a5d71e9cb7052c592564b128a7c10f02913376357960099b723941a64c6f8e8215321e8cb2f07a2210c5cf914f077e55e41e583cd25d6268c4af89a107a25b5c47196f9077e2124b368cdb19ba4f8c63756f987a21d3cabc829b229e0f2c1df884907f60bdcb36824119b659fc66e56d787a2210cb6b959cacdb1f341c2966cadaf0f44abc914f079a0f2c308860d0b9a212441c96f8a29f453c1e895db908656729d1c6ef27454b260ec92c8a7474d3c25a847b0a29453e1e88843173e0f44abc93a3256e1e443ce95db229e20f2aedd57907a24e8c95b83270f362124870860d0b72205c8ad87472e594e8e1e888432b3a55e42489745274655e40c6957915f60fac56353a3aaf24e8c1e8884323265bacba188390b9a1844b7c8b9ea7470f44421959d07a255e489b86ff0e125b5cabc832f07a244dc37f93b32ea61bdc94993e90c224e8c92995db16f62e645ac957117355d4e42483d0aea3075c948574f850644ca1e8c3d117415d06037832487a355e4ba083cf07a2578e3948c39abc643321e8d5792e820f441e793e1187132861e793e098732154ba78b9b07da31bc61c89a519415d3eabc974d879e48a43c595c887a355e41e897409f1710047c5574b8a1a109c25657498892105aba3c337031e0eda975d2eb15c55d06ba0959cae8b0edc3ce85c0ae870c6438e84912e895d065d087e910c255e438e84912e820fecba19745904a0a6c3a2920305ee465c33386630f3609648c2806b2db55d06248871d2af25d04ba1c3ed15f55d0641292290f36465aabcd73d2af2210c5d052ad8a3e4ab2b9ed73d165d5cfe24895c90f1216eab9ec3e316895cee3df83d72b915ce609e81fb2db95cde0138192ae631aac3e6895d129259fc1ba87eeae3b18640619730adff147c305971d21a555e65a295792b3907d63e685812c520ddc2a741f383e601440fa5579965e55e4b7f9736ae57196cb955737ae6e1854471832d10922074b96d72d0cb62e62b9bc3e1158d5bfe92e96feae5f268c4d0895f12925cbab7fd7371a360fa4b7f573787c25bfab9ad38902915cce1b887eeae63113c24690ecae5f59e41ba967eae5b2dec5cd8b992e571aacb61572985ea09ec9165727a61256c4259572582ca0512b91c529130d5a2e3d386af2d155c8629793cd8d5e4f3495c571fa8ce04a419b83b6ae3b1f9422793e7268e15eab8dc27b04b54f8e122967ea2df0634307916f27c55c663e3919ca1cf439c47957178e6223cab61c7a70a325b0ab8ac74309fe5ac4a1084acad33160428c87a71252252429e969913055c4eaca8192ae230c0c3ad433f8d5e1c3c3e387a7135e26b4b8791ed129219c419f87eeae1f1abc32c87c710321e9c4d789ad23da2524b458986ae1b030c3a891950e120bea9dec7c71032196435793bc92ef0c0c39a86af12ee1d6ab85c0c303c95c2637f82d0ae0f1cfc8595705ac4a5c0e2158416abeb57ccafa85baae030f7420356ffaba22b1a92dd2bd24b64f9ab7ec71f05a15bee35292baadf32d645bd8ae317362c5cab890d1173226843a3854cadef17342a6542b84de50aa92ec4912b0515363e585810a3224bc4a4854d24ba260ab7ac3c525d54a3e195928f27214ba63c38661225e0d9a2fad2e90be95bce3f1879eade3125c30985beaddf147c30685c2addb00ec01c836cadd71d3c9d956e98c2253829d9c7e3276557ee0b095faadcf113c3f2874924a15b9606182f4ad9f1d0c27f8774ace3)) (q (ReplayFast.packedGroup 6 0xf8c3df83e917e20fa4b87854f07c6314c50f87830e2a17248f990b313421cb439b873d17ce2fb45f7854d219e2faabd7c54f18a6368cbc557ab87c62ce2b87c54f1b46314c1e88a1f074a0fa4b87976f90be2b32b87d70f2e31580e1e28b3e98a7314cb018b3e99bb34ec1f18d0a98a749ac66e854f143e1f043dd87bf18a61c5cbb78d911b165c6439889af12961d6c181929319315dbe3df8cdd1b46217c6c24cdda4d62b74949854f143e1c546d187c70f422bec39f8837216626bc66e976e9b475eac6d197aeaf6b1efc5ba57b3a5262beabd8c7c72e324b849ef57af8f7e5ebc1f197b10b962d3abd8d7af07c62cfabd7d7ab07d25ebc2e58cf2af5f1efc67d57ad98064a4c5ec57abaf521efc56857a98b962b0274ac7d11705153e3dd8b731d2a172c3dd8b9d10be153ab46cb0507da2cdab1dc30105f558ae30a92a4a8571e243c186030af5153e3dd8b7328561eec5c8854f2b8b1734b964d2d8d4634b29f8c6a318554f761e593dc9a5b1cc43c4878312be252c4b48759086213b4270857b09c657f4ae2454fa7e220c43dd87bf0a9e2182618c6ff2d8d153ea1587bb17224fc42a78c310f764f4c5c14c31ac7645844d5886d186210ec69687bb0f125e04567962b15d244541f88b04ac575bd45a68da3a5260fc457d4d2d8f762eba618c7890f765e04567963b22c226b449787d10a32154c3dd812f166d153e9f8962b2c76287c3dd87bf0f125eac6ec93d31b461f448b08519135a24bcbc08c312f521eec3df8c3122c226b449785190fa25a342998d2d0a9d5a362189161135e47b43d08a1f0f761efc38787830cde1a84b4657ab8d4646b44d7895f12e64f4c6d157a98aa634b60978d2cad1b1a5c3a583f1196158ee3c490d50f762d82b15c7bb176950ae3dd8b730b923a529f8d42b1d2a17243c487bb27e23a545c885fd0b962e72a15c7bb16e54fc63dd8bbca4b75a343ac4a1f943e1f043dd8ba694631d147f24a1f8f822db450f8a3125fd452e3d0878924b528c63e08a1f146217245c5878922954f463a493f0a5ff172c1e84a3194621f045d55197a4c21bfc41e4dd387960eda6cac71d232d28c651897949a631f24924897098d31d1418c877498b3157c2ce4a318b96287e3e087bf175114a639e85e9106d0b0e29492ff10960b0c37087bf1a621f043df8d1f0f7e1e2429797190b9a0fa41f392651a2a17a49e88b632c6e2b42297c9af135a47b44a492ea85874bfc294884b0f7e1f043c58b4f079648a493593e90586374c65a8d3118d21c3c39a87cd060614ba161c7c70e620b0c5d4870f0a5f1abc6ca42c3a8560b0c1818a2f193e3204518965707de14ba161cc591886287c50e9657058550ae9e8830315d514be6128c030e1e1abc914926b0a5e2f641818bc8a5ff14a474ac7bb0f7e2eea294ce950a52212c3dd8789177a49942ff8acf07de2cda74ac52910961f043c48e951756452e93285ff15920fbc5984e958a52212c3dd86af22960e049e987a10f1249942e685ff25ee2e1c5698b3b1d2a58aa8a5c6af0a521c4442587a10f124f4c93285cd0c8e192c2fd849121b64bfc5aa8b870e7a14bc859830122954bfe35787110b02260c3e593cd131e106443684ad096e20a439583bf2b52101a97bc7c725fe5c624f0c7330e6a324a297c7c70e623652294c5c90f8214a429786af171514be2e487bb172114a62e487bb1722212c3d087c12d3e1cc43e387110b92205c19d89e11716277c32c8d950a5e1fbc3f692eb02be16242948951128e21ec4bd875906e2038ca15452f8e221f1c3988d950b92205c4ca898f23da21b495c95f7105214bc29982ab25ee2b841d2926b168536563ad963b12f614cc4a493de9b1736446ca86af1b155e9e5a186e11659374e4258dd29b9f1aac3518dceaf4b0cfcb8c52eb8f8e4baabd1c74d09c15e8639885f10fa220dabcfc47708a95e7624b86110b755e6e3ef8814adfb0c7cb7e552589065492bccc4972f255e5e2ec97918fa24672bc0c5ff24c95d963e38836a7570a649d5574b8186186424b90e9089243b2173c277041e0b9c12a57398fb620f29a8c8a3119a4d42b95c07f01610b1616295a8ae43051c0a087df27115bee23e803d008e03a40cc56d382d2048ab66c33723095b1624684ff09595b0e318909ead6b03bc25b56698e3a4b043cd91b5232d336e66d89a0a4e30a6c938566781f64d8299bc261266d591e247974aac2b1c5cb7d52e98f364ba28cbc825232d55462349614aa0b1c8cb3453ab9046599a7f2c8231fc94dee0419550a6931c6cb6952ad90464ab2977c71d2d994ace40f92b2a5771c5c95d52d5890a4d22962c20d2a0948fe021937a9dcb1e9491f4dcd809a4b52469c26711a52f6e1889764928b1a946e6494387c22f6a47bc3e107be2f6a375c943128a261c47b86eb075d249e27f84e08bfb17f493246e1af020cb440e86e11086212c42483d10b9656745c28bb707c25cac568979717611b8637097810f4e0f8c3e687e9065a20745c385190b02249c1e8859d0b962c8cb9c8bbf070a263c4c286591dca2eac1fc93e0924f0f8cbc08b870dc2215c42f979916462ee41c296b525dd1b961e08c688dc35e041f187cd065a207437085cb07a2212c42f969f170e2ee428c85812e422eac3e087230dca19f449386a10b9a17fc4c18ad31d2b4b144c649278e46) (q (ReplayFast.packedGroup 6 0x1e243c1861727a10b9e3a4844f2ebe075427542c3a29a4652103c3e717b107d63dd82c3040e07d417385ed0b921efc5f883e307da5eb2173c2c30f820b9c5f683f117a50b9e17382c307de0fb45ea42e7a5260b5c16187c117f60fbc5e942c385ce0b0c3e0c3e316590b9e3e082e6951317245bc4a5d8d4a4f2a173c54f040e07d417385d307a217a416183e30f7e3404b1b83e719010b9e3df8c6f05871efc17382c314ba351c9498c9e94bb0b0c173820703ea153c3df85d30bd217941e88a5d15124a4c5f34a8985ce0b0c52e854f040e07d42e983d10bca1efc5448c9d2c6e35a2544c1f50bd21efc544929319212a2650f854f0d4a1e845448a8b053657741208d3095172a2450f854f0d4a081c3e386590f7e1e843f68d31131e582c1bd8c8095131cdc50f854f0d4a081c0fa85d307a217343e386590f7e1e843c487830afa15c4218868912b6257cb0589952c6e32043e3973294bb153c10381f50ba60f442f487bf190e58dc69a42c3840e172452e854f040e172c1e882c317a1297694982e715e51f062e4820685cf1f04173820703ea153c3df83d10ba6172c6a347c185ce081c3df885f2eaa081c3df82c32ea50b9e10381f50a9e0b9c2f285d907a2217c1618b8e85cf0b9c1f68b2c85cf0b9c42f878303ea0f2c3c593e924d649841db81850dfe0b9c0ff85cd14ba2a2438482d70f123e2c9a0840704aa1f042ba81d503ea17a410385cd0f7e17241f68ddd1a011f061c081f50bd2081c2e6854f0f8e287c3e087bf0f421e0c2be933d0fe21a644ca85c907da34946808c431a521c5c6964a898f121e0ca4881250b2e15d252ec2070f7e2de42e483ed1a210b9e10381f50a9e1efc1e885d32b35081e0fa82e70ba62da40fa82e70bba17843c58a5d15824f743c4820694bb07d417385dd0bc20f8c5f4878905de33fa173c7bb15120b9c1f68d0685cf07d454483e705ce17b41f68be885cf1eec0fa85cd0f162a2c6838d0914ba296c1738cf30bca0f2c6828dd324c24fa40c28189005a1124a1581d52b492a2e1f68a8995ee2a2c9498a8895171eec0fa8a8b07c6341c17385ed2c6e2fa2545c7bb03ea4a4c69b85e90bda34ccb1b8bf6951334e41f18d088f7757140fa42e79a0e17a467f41f583ea0b9c59f929315ee0fb459442e783ea55ba103c2ef1a6507d62a782070f1207d42e583d12f020b9c2c5c5c916590b9e2a78a1f17ae1e240fa82e70a9e4bfc10342e7af020f8c10385c907da5ecc5e842a7892243a48b142079032153c50f86590f821eec3df833b0f42162c5468a89152a358c39e8a991afe12241738d8b1b225c6438797b125ee26bc4d5896f02be47b44a592b90ce21d643ad846704d60a9c10384f1238d0b9e2c587bf152a358c54c8d7f151607d42a787c7143e1e2c3c182e70a5226bc4af885f1b0a160c6ba8d0b07c634ec9498dd324c20a8414f9771030a30c2173c71d0b161efc54a8d63153235fc244873d0a9e1f1c50f87a10f161e0c29489af135a24744a487ed0d421a946c7874123de1a5c21884c509da1dd468583fb05ce0f8c1da8d3a9533162c0fa87bf0f162fe254ac4b90f7e162c5448a8d0a9e1f1c50f87c10f761e8454a8d8b1b225c6438787312f624bdc4d789ad02be47b44a58949257219c43ac875b08ce09ac071887712424e6427a4a958b161f043df87870f0a56245f58cdc8b171f043df87870f0a314c2c58a95153235b4ac48beb1a8e31be1f18d1497d71c7414a96d695331e240fa878b27ba1efc54c82ef1a692a663df83e31a021e2417781f4952b162c62981f50a9e1f1c50f87bf0f161e0c39e885f07a220dc4d6894913521a9454a93dd153231bc1f18bea98df34fc6378b4897d734946378d10953312444cb81f4952f1c743c387830e8247bc7f282e70ee92a5650f854f10be0f443e3873d106e26b44a489a90d4a1a840fa87bf0f161e0c54b8db10e8231bc34b8d9b1a2a0f8c6a38dd324c20a8414f81852c49162e62981f5033e153c50f87bf0f421e243c18c750e7a2fac314978103fe2a6454a8db32e321c3c35797b125ee26bc2be85890b1616048f6894b1b364ae4338875b0c0615d429b826b298e04f409f81251f552fae0fa854f143e1efc3c58bea98eb314c0fa854f143e1efc3c58c7517d72fbcbd88db327ba2faa63acc5303ea153c50f87c10f761efc3c487832f0236cc6b697190d5e5ec430389af0afa16048f68d9b25724aac2ba85370da652447e84c538a9e287c3df85c507a22f5cbab4bf9a7ba33725f7c58707a12fae6ab83e31a5107d650f854f18a62f5c0fa87bf2f5e2eda5f3cc91193a4aac6534bd78a5e5c620fac54f18a6287c3d081f50e2a1f1c3528bef23592f4642f8d4283eb314c2a787c70b922f9c6d183d10f1207d44d688370e7a1cfc5e883ef17a643545fc4bd197a2435456241f598a6153c2e48be71b460f4450f878317d614bc5fa81f517ad2fd61f8854d87da2aea0fac1f50a9a0fbc9e98bd399ee4a4c63c454da7a62b120fac949125e15341f78bd30a3207d22a6cb350e8215345954beb9292314c2a787c717ce368c1e88783106e1cb439e873f17ae15345fa83ef17f22fac67a929318ed2fe6678929318e92fd62a78bd117d62f4e5fc929317a52f465fa929317a12f5e5a4929317ae0fbc63e4bef935e26b48f689492d652fae300914a97cf) (ReplayFast.packedGroup 6 0x120c91a5379850e370c9bc9248a7972d441e28bbea47748ec59153b3850a2faa631c6610cc6318c630514d8cc2199c8a64c3f987e0f1c1e28ccaa6f31984331828708fe1b6299ecdf11d0e0ab47414a8b95161fba989ce471c1e06a4733425784f6095a97fce831d120d1474652f9890a2faa95ccec91d460ab46fc52ab8f1a1e1c3b68814a4bf198c332856308a9493674f866b1d79492638086f10959318e63386a518c5491ea388e82a47b137c89f523b95da086c5d54ce58cc2198c672521986924dda8fac7350e5e32a2672cce50d4633a28f7c6610cc62ecc3518baaa38f0f5411c4d738e5e1ccc6b951c181ca01ea8d2c32b07860d328c9c6610cc601cc03886d69ba3198c6e851758cc2198cb4a4ddb88fa533a6e8cdd10d5e1a8c6ed4dd18cc2198cb0e8dd0a2a31e343cc864b0ca215c215fc6610cce0afc8a6c27d0471452e74e94b11d0d435600495d49fa312e40654fab821a52d2345c7c90f4a1a94924868a9f1751ec7634e61a4ea374e240851487a30f445ce4dc389062faa676cced19ca1a946744da5977a2eac3528bb2901307acb7688089b472ecc5de86ab1771368606c8d8782aa07ba1e8c3d11b0d366e24091c09b170f445ce4d85972a17145d04a8187a22a026c0c3c7138135fe39286bf2b7135b65f787f08d9f1b3c368807a9ac7147c9324d578e9a12342754d558e860134023848d2349351e39e97649a871c548d686a32f1e26ba69cc7470fc25a2269bd19514de5e4a69ac03b2a2d34ce23b93270ac600a42284d2d865e4f72694c049009a15ea68ac329070a4f12685c7912c2134260c685cd19a9341e90c80b29a0b0c441674d018e56468a67fc42d29ce44b2546c18d2c7e1e443ce8a8c99eb13049894cf3973a2fbc6064cf186f2092a66ec04d2aa532b624684a7081a1392653c0e7193f5d642034c9d865e374a648c3cf2b921e2c1da4c77adde1bf49d94c758a3e125c17396fe98df0594a6f4c5782260652629c3c7134d31461fd91929863031491e929497f71234b4d4a6f88ea11523eac7d514dd2fe60f588230e021274b5245c390465aa42e14bf78a36497a5f8c499017e13aa5f6c6590e2a45d48f9487190e20eba5f5c6630cc21b625f4c711105129761488a5c97b30a1c1d04bd5850208e254cd379076e0ee43c58791066e1bdc37f82a12c0a4944206802c927f0cd414f91848dcf42fc49f851d0bca1b9c4794a6f8e724542535c731134d29763a791b0943f1ca48664993811600b24c0c8232cd524ae5f78dc30afe36923dfc1e1012207922a7c1eb007600e41b5436183d60cbcb7693fa83db07ac1b3836106d907ae0f5854f130207b44258bd483d707ac2a7898103da1e2449585fd07a2172c0f687892f3a1efc5b1492b9256153c4c083d10f7e566a0f5cbd903d51eee7ba81c11fd107ae0f688490a9e26040f69795143e153c4c081eb0b021f2c3df978d176d07ae2a7898112564bfc2a7898112562fbc1e88a5d03da287c3df833b0f421eec1d186e1132634040f588492b7e2f9c54c978c83d71b845358a6f17e207ac4248d28924f1234493499394ba54ac0f647bb8a9e260449583d114ba07b450f87bf06761e843c187bb19f629bc535899317e221248cb8d290c2e2fb24c9c61b232d1eee52e81ed0f061eec30d919714ba07b43dd8a1f0a9e26044c9892b07a22fdc3df95bf1aa91eee2a7898103da1efc3dd8be917d52fde3e686a5248e47d25f4c54f130224ac1e88a5d03da1efc3c18849232e18342e28db28f77153c3e6898112562fbc1e88a5d132607b450f87bf0f061c3c35787352efa4f049ef899512961d6c18187bb232e185c9358c508f7729744c982d703da1efc69a87bb1aa92a663e487cd1a4929765ec8993130207b42a78a1f0f7e4be45f48a5d1b42212c38786af0e6a0f444d4926b132a315c4a59710932707b44258a99132607b43df8bf7109232b25f4cbe91a212fde0f689810a9e1efc9498beb90922f9e69486e11aad264e4c081ed0a9e287c3df833b0f421e0c5ec8be725262fac6888a6f14d65b044258bf107a2264c5f6c1eb1a012fae38787cd0dc234fc42583d117de264c9e08d3497cf320464e86e11096321c1e88bef232e185c3878c8117ce32425f4c6e11a7d2f9e3e693c097b307b44258a998a9e4bfc4c045df88361ad433741eb8bbe161c35781ea930326040f6884916e12a36b11883c94bb21240f649938c2e4a924c0d7b5125626045b585c716d126064c084912f6a153c4958a1f0e2a07b43d0958316d61abcbc2897b12921cec5b3498183da5cb43088b529257212c0f6486f8f9610ec39c8a5c83eb212cace41ed83ea07b45bb473b8f96264a31fc73b0d1107b60fa892b153107ae387978509de25ec4c08947129221bc33786710fee18fc20d826b03d607b4a6a492b951a07d42a787890b960f44b4f93d3170e24ac4c14bd58b8a0f425e8c71d0a1e2a5e24884ac951b153c5ec8a97143e2f4435781f517aa2a346c04bd597a207d45ea85c71b0d2f6642f81f50a9e287c3578bb897ab17245e84a978a9e287c0fa86a51766153c50f86af03ea2a5c5dc4bd38f96493254bc6a1152e2f440fa850f16ee4bfc2a74bd183ea2a663df8bbe952b072c730492b8922263449585cb07a216ecbc085cd25422cec0978ad2951b17242e5978b1b692a2e91d933e8f77))))) (q (q (q (ReplayFast.packedGroup 6 0x324c27684311ca213940ed8f1c946f16c43318ca90cc22cec3cd92b7247625fe6a983df194916c647b82e10df21c0c37886630cce19942d8897f06225d8c95a82f7059e02f412c96a5006e00b403c8453146e23dc1708b3b1a42198c6748ccd15663bac78a83770876399409f8cd895670b84330866319ca33b251bc6f90e060bdcb5282e10b622cec690937923de348459d82e126f21984331885b1b4928ce17085b116763484330866319962d246a98d2f26f123de1708b3b0e061bc45198c2728c223dc1f083eb156632241888d5d059923de6908b3b05c2309ca3086a12e5a5a943308a33146e1be43818be3180a086c47b91b11795309e3308b3b146628dc1708d210cc6309c5f18c2d180a23dc2d88c631796086c751972d070a1a8c619885b185d318e1708b3b1466309c60288f70b62198c6168be30cc228dc69086f90e061bc418882cd059e4ad498493792eba1a8c6174c278cc22cec5198a3705c2348437c87030de2198c1f083eb1912332c5a485b115660c4416682cf256a4c249bc975d0d463562559c2e114662cec1f583e1191216c43318b491996198451b8d21189e4ba410d83851a4e5cb251bcd5307c2309a519cb3b0e061e6c33083b5079a28cc1f58ab3146e2eaa559c66705c2198411e8b3b1a421a846ae972d14ab5aa46384a37946e2cec51983eb0e061e6c8c283b5079a0b8469086f90cc2198c631837715665c3c52a8c7119da5ccc73291c31f560bea559cb3b06ea0ddc51b8a3307d61c0c3cd91850cce0b8433083b5079a08f41c28ab1156632cc633821b1c963a7c7d591c32d65318e33382e10cc208f469086631d463bac676821b18c528de519879b0e060ed459d8d21146e0ddc0d583fd1d1128de59d8a3307d61c0c3cd9185076a0b846908a3718e235746a48ce590b633946754d5d8df21c0c6ae4a37967628cc1f5866705c219843cd8703076a0f3411e91851a421be451b972d2d5235246aed6a524f535263c68787102a4d1c7324a378cce0b84330879b0e060ed41e6823d230a34843c687870d42205442d934722ea086c7254a338cce0b84330879b0e060ed41e6823d230a2cec690878d0f0e2f8c6138bcb04363a8cb968377070a1a847258c33268e20524bfc6f90e06011c02582fe8b631be4381866321fa524c17b42e18cc6199c6ae825d1a42251459d87030cc24984787920306ee0dd472689531d6a0b646548a33194a28dc65a82e11aba198c333825d0e06498459d920306ea0ddc7268f0f12a60b64b1c8eba85c309bc3cd878706c60ff4718897f1d0a055c35386a324410b6675a8ddf128a2cec690878d0f321e6c330878707be0fac16c82e105be357c6a98c051c2a07540ed81cf1cda170c76284071a920efc2d84953842e251459d86610cc6453418f95f707be357c5a48d531ab21eac4a9523bac7e5812901c6631aba199c12e8d211d6e1c0c9308b3b2c462c22787c6630cce357412e8d210f362cec3c3836b1e1e3adc1be94911ca13c3e6908b3b0f0e1e6c1b586630cce357412e837706ea52447264d5d9676348437c87030f36198c333878705ae48ec90182f705f6096487e96a504be0d9c1b583d52dde539c787885b1aba4f3c76b4f0f9676348478791ef279d45d68ba8c64a79f5cb47408e0901020ab49e7523b9a420c441fd923aa2bf1d6c8af8be8a6f33baca2983772b114ba662786611aa63484333823d26f2332a95cc6f90e064ae417d523b8df21c0c3cd878725d20d9c8a682f6928b520459d8d210cc2198c91d885510a20f5c369894525d25cce77583751d8d5cb67518eb306ea5a9474f523b8cce5204330823d0cc6215442886d3128a48ec75957118cc2198c42e885f0da5470e331866704ee0962555caab0096470aa2cd4591d11470e37c870323862aaa95cd4e725712aae3cd8aaaae1f153c52956ff9c9206d470856ef8072199c3328091020e00b2b59c6f90e060beab54cca5043630eab52c6630cce09ec12c569b81a602c444388b303dd5a565918cef977e0f0c5a84c3f8f361b949148afa8dcb30fc6af86e519dd58e63cd963916a248a4584566b9c9a39943438e58ac7358e4b3586f10f0e43345df566b878a2bb2b1cc6630f0e34843cd836721fa085c37c87032bee0bdc58455f7a9021984331830106220c7c6528cb5195e581438a91f52bed5166a2c8e84abef58e4afb537984363a8a2d8c5b117d9357633086631b4934866908d5d07be4de437c84010e0652d417b86610cc658146548ca52c7f216c3528cb29abb4de43cd83f90e060ed433086631aa62d24697c6a51a4f1a8c6ae885b1ab134869bc86610cc6348469386a50d4634bc42d8d2aac470f7cb0ecb49048a32229bcc7030df21004a5a82f726f23b1c76b82db161158469e58aecac0b19843318ca9195e1a8c652559b8c064a7aac4d0ef1cc93c3e8f78ed69baf566c7874dd1ab123a424a2cdd10cc2198c5da89451bad4bc6978846f08da3c5a978d2f11e3d571623184611e3d566e78d86871d81562674286871d39554e234846f1e11545e75494cb1d7952d63318667283152c6331866508aa182c229547b96ee2efc2e58ba0a8e33c143358eaa95574fec9604a7394e62aac1228a38a3df47bc5dc545fa8be38b2a15c66b1d5d491e9238e9ca7f706140c49164a6f3203c9bc53ddaf06332a91ac6610cc6) (ReplayFast.packedGroup 6 0x3c141be933a94833af446e8e57114205cc520853f128a3c2c320859e948303ec0a6837d026928f672b86630cca116c519895314723c342318f0508a6115426784d30a7e3c2c70f81c312d528e614388131b85254e22d878d0f361e4c33187871e121184a348952946719843318f0708d6521c78488132a05237675e88dd05b6100476648dd9d7a23742008ecd04c628cc78380e3061a28de33086630eaa1d5c786880f0da528ce75e84011d9a098c02180310cc6440c78688eb146e21cc06f8a32946f0554519c4031d1d288607081f08edf098c1338ecd0ede3c324a2c53f0cc619942a2854b1e125e7c78248f78086099c439476f8cc2198c40794a48d6b07440a340579c3e067c02b95372e55000e71d91c31d7a1e6c33187870702000c46d82451d520dac1a48b1a8007000c0ad8a0680071ad472b8003140d1ad602486b5007204148b283750ede4a7c47b89451c3e034c503c4051d1d251604481cf1bfe036474748f7a53e067c0248039020a459403e8265008623dc05e81cf1442467c74748f78482010c37c87031c3e0bfc47b8a2125191dbe13286610cc6116c4a28e5706f21dbc4a28e5700b2015422d8f0d290e554c23180f70ee619347828515221a12e42698f0b1c3e070c05a935111151ad61c088db06ea1ad24b3c6a51e192516330866308b623ac3b78f0c91d7116caa9846311bf497c78248db8f361e1c15f836929251ad671d815704ca3aa41028349048e21f4475838a88731fa4330866329490e3e04494128007000c1bc826500860e2c1c788df1d5252241028345048e3bbc43e88d111b610e406980d901be387c6ff8ecd0d5b022405444398fd21984331887508b610e478686ad0d6a347221cc6610cc61b4c9d98755061a3b32001c37904ca010c3c6879b0f26198c3c388eb11de227c43e8945049a000c0078135026214fc0d681a903423c2c70f8e752b623c1c070887908b610e246fc37904ca010c330866707160e3c19d9493047a518476682a51e1a037c18488df119a251412680030d5a21da3b7c2850ede1b5a21cc43912a71054782494584ca0de412340578df21c0c02b82ff23860bea02bce1f0dca01fc068819f11ee222c466800f0cc6199c12e8ebd00ae395c08180fb06fa39d471d824704ca098476f89671d51015e70f86e500fe03440cf88f7110e22cc44588cd01f2027402480571cea482407e80391c75015e024819f0f1a1be40eb81c91e1620f474782d900ae00e46d08e3a80af198c333825d1d7a003c0cf943b00ae0f8c5794057848e31e402b85d303ed1b96331866705ae0b8c37248f78cc6199c05894f905ae1b9612e8ebc8d17034c06f8e168b631a943518bb4886f5bfc1c3c1a103463832170c6630cce096412f806b23865a94a5a8661225e012c37c87030f360fbc17d82e11d463b247758033070e461455594e725723eacb778df9178a281c5e38e511c6a036c35386a328a90e1e33194b52d4a3bac333825900f2198489783871896533ca214387a38652d4330912f25710b8637c870323860bec1f786630cce09640358661225e012c3cd837705c2461455594e71f565bbc7258e4f1bda38ac156834917810b861f794b50cc244bc3318b4905c22f0c5fe8bdf04360e14b968c010d46216c5ff42e18cc62d2439b83770df21c0c8e182fb07de199c12c825f00f25a94a5a86610cca030c4a9845305c232f45208a3d19860ff42d88cc7070e1a943458ed71e2a3a74732857d086e076ca5b94c68b63214442e885b1992330466285dd1a850b86331866704b201e433286f90e06470c17d80c308a6012c03580bd005a0ddc1f7825f296a1984897838305c20d243eb83fd0cc244bca5a91c30cc6199c12c825f07de1be438182fb0096199403580bd005a01e4061845305c216c437247d79c9e041471946e5a86e041472445b18cc6199c12c825f0cc2037c0f788b911c20c2410d8b4685c35cb47508eab1c96011423181cf020a3a0c71780df0062467a16cc6630cce23dc2d886e5146e0b643eb82592d4a01ac5558a3285b316c416b82d905c225141df8c3e946f1b942d882d911ee0b8459d8d210df21c0c3cd824106fa0dd417f92e91ca225fe0ea91848dcb16c416c82e1128a2cec69086f90e060e8c372897f04820dd417b83fb1db525fe47b82e1128a0b641d18d2116761b943eb91c30df216c438182fb07ba254e2038edb039e0ddc72a47d78b621be43818a3705ed16c633382e10cc20b6411e8b3b0cc609743eb8e9f0b620e8c1ef96a927b91f5e33382e10cc20b6411e8b3b1a420dd47518a550cc629cc47b8b3b0e061e6cb118245230a2aa49fd45b18cc6199c12e82e10cc20b6411e88f716763484381879b1d6e3a7c1bb8e4d009216c48c290ef27f638c41a48a528b634f744bf821b189d0b661708b3b1a421e6c3318667256e16c412e93dd0fae3224b0e8eb706ee393416c89531d3e0d1451bc3fb1d751f5e59d85b10cc6199c12e8d2107be28d451c8a372e661f5c18f8285063a50cc6c190f324911f5e1708b3b0b6234841ef8a370cc6199c12e973328c21c0c37882cd1a422cec33186670b6209741ef8a372e660b843cd92b727ba251465a83c30cc225fc38a8ca90fae23dc37c870107fa5c448f98ca3134626844af894b12925794659885b101a32bc8fa91692f0a1d64344837d06ea)) (q (ReplayFast.packedGroup 6 0x46446d80571cea03f476f8157003e046c44d88f1113223141848663072210e48e18f0d2a2e1dcc3578ce6823f101408f8ea900ae39d407e80ad1dbe055c00f811b1132221476682191bfe0ab407f42199d9a047c75480f500ae39d407e80ad1dbe055c00f811b113623c444c8893061213b401886f90cc2198c1128ad513862c6c58c94e722020e2c10c8e1f00fa3ff443180d5162a122c58888790b5a14d4219840b08e1089608f8ea900ae39d407e80ad1dbe055c00f811b113623c444c88c50612198c152822525be3af458d838b2d4a3c321c5c0ad1dbe055cab0411f80ae39d407e80ad1dbe055c00f811b113623c408c866111b60dbc7668ebd06ea446207fc08101b6027a00fc0571cea02b476f830902ae0464018878d0f321e6c3c986610cc6199c332878706920d1c7548eef0076236c11d9461003e08f41b782c71d9a01e478682a51d7a37fc06d8043292e220c43b934511d63c14a39920e80af02b476f80ff1d1e015c1a383fd1ddd015e05681190f361e1c02b836b07163b7c08f80031615047e7548dff0e061bc476682cf055a2b5202bc0ff1d1e0e2c6ff83f7015a3b7c184815700621984331866700ae518411e836f1e1a0a9475e9329008621cc58d86a71631015e07f8e8f071637fc1fb80ad1dbe055c1ff8e1f023e1b9402b411f87fe387c056879b02321e1c1b480ff1d1e3b7c38084151cae070408f92d0882b03d40b1810d04064fe41e58999032d0ffe056879b02321e1c1b4803b01fe3a3c76f8157008e56c404881cb1f5645947858e5701f2251408d8893113e047c09a438b81fe3a3c07a80ad02321e6c3c3838b06d644241b443f781b61014766438b81fe3a3c07a93b71622520429a8b211e12172c3278b1681ff02b476f8157023203fc06f80d901a63b346ff8e1f11b600dc16280472b623eaca478f0b1cae25140d6930e81ff02b476f815701fe1dba184c6610cc6097c139826f1e1a3b343b884830dad047e33086630cce43f475e83791cae04340a08075238d03fe0568edf1bca195c45b88b911c20fdc754811f067603fa08fc0ad1dbe046446d8ecd04de055c01886610cc6199c3329461047a0dbc11d8f0d054a3af403c934506123c1416e845309a6387a07fc0ad1dbe046432b8de507ee3aa446d8ecd04de22dc47688b51102055c018811b023e0e441c5800701f6040407f87cd0f4e21dc72b89850b1223ac4c787ec87ef22dc47688b5118222040ab803104d60d24ad1811b07220e2c003800f020203fc3e687a710ee0874110887b0e2e25442ef40ad8cc610541fb80ad1d9a100c747815511ba22dc1ff91031e19237606f876f83de06cc0d78f0b2b62387a1ffc0ad1d9a09c42018e8f01be055451b8031114621dc4758a3c815b0fdc05688810cc2199c3b78dff006e022c96e82c51d523bbc1a583ff1d1e055408d80f901f645940248e568edf02b48e78a390ede387c03f809f054a453475482b111b91dbe3b783f7015a2204023809107fe3a3c0aa811b01f203ec8b28e57148301a40ea81409473036452a476f867650e4754834b11b9110eb55956487ef110c74780ad239e39d41fb8dff0ede0ffc766476f81b61dbca4b44439cea0fdc6ff80ad239e0554a4c8ab30ede2aa477743f79cea03f451b8415015a22041fb8e8f02aa046c19d94391d5228e4221826904da3b3491a8f0c94731054331866508b601545208a391e1a23ac2318e57147a3c144528453111a12e426994f51c3d290607880371e12554c4a984611e1a05947828287221528de0218a3687ef0ffc76683f714822ace07e80ad1102046c19d834b28723aa21fbc16f082a03c401b80ad118205640a68f091cae120488d91cb1d7a09fc75483f71dde0aaca5344439cea03f405688811d1e055408d833b28723aa41a58eef08862aa61fa8ecc88873a3c0aa8e750062037c43b888b0886387cad082dd146f52d475e444380623a3c0aa80df10ee22dc73a8037082a04643cc879b0cce19940238089005a045c0b2945d1e16069c0f886290c663c242408a72882b02b446080311e0e1054a5a8ebd071e110c76684031d1e055451b4a739022169a51bc26300860b6c51b921e94830fdc777476f8cc2199c15282ad23423aa2221c4431c3e1dbc6ff80ad239e55723b7c3f50cce198496e8ea9296a3af405688c111023bbc1a594a7054a504c0458e7501fa046c0aa8a54888702b446094b51d7a0e3c44080470ede3aa41ff8e8f02aa110c01b808922ca03e43568eef14670d2c08d4443a96a3af405688c1071e1dbc7548dff088623761fa8eee8edf011c14180ad239e1984333803b287208e496e833b054a37fc9949497029a39d47d58e5688870ac4a53438f9e0e198433380e301ae03747668e1f1bfe1ab496e838f1dde3aa415294a6882b116c51940ada96a22840188ebd0086237472b814d0ede28f443980ad14e63c1a056ca411d7a237472b814d0ede00c402188a1147a21cc07d841505ae033c4508911090211d42418f091e0a3c34a6e85470d0e067c05684431fa2387a520cebd11ba395c0a6876f0062010c4508a3d10e629cc5208f0694e7038c0708ecd14ab0ffc7474a419142237451e8e571d7a232c4888415090211d42418f091e0a3c342a3936d0d0e004422044159d7a237472b88a10f1a1e6c3c986630f0e29047849469082a) (q (ReplayFast.packedGroup 6 0x18e4679443982da12042d2430d88620c3405680031c76189421c8f0708b24a7c72b4459861a0b640c18e8f015a17343c687990cc2198c09681a90aee15f45648acb0d4a5ec4786876d159910e60c18e8f097e18ec5ac4183844a02b40018e3b0df21c0433086f10cc605a40c18203231e49fc07980f501ce52c436c8ecd1e0e387c2728f051e1a1dd43ab84bf175a16c46b841838b5202b43318665033e184c0e981cd03a2183c22c8e1f1cea395c782808302060ff477783a9030622bc45888a3111a5374a7b8f092a2a3c1a1c7c0031c7606840d48e75013e387a186c0ad044a183433186650c22116478280031c761854afd8e570cc20c3474781ab071e10e46108c1f182a1e942c187cb279a212461444398cc602b4112860d0c2a184433284591e0a000c71d95fb1cae0c3474781ab071e198421c8c130d4a122c78644398cc6199422c8f05071e000c71d95fb1cae19842a3843b1e12301c0b685a50d4a1214786438f9856305c21d8c08861b02b4112860d000638ec30a86f90e0605a420282031092100c766919301ea039c17e8edf1e1a3c1c70f82fb1e121b943f587571955089605680031c761be4381838f087249241128e8f02d203d420282032a9e211c20181d31cae3b7c70f82fb0dca0ddc63f422588720e3c112830d173a20fc858430d871e089433086630b8e18e47848589107e21144068ba917620c345db4589871e10e411286610cc610545d78ba7108216c43698f0c88730e3c33086630fd210e4245c8490da510e678684390fd2514221cc849071d102e33086631b750e3e1c787e90872198c330840a88e304148b2443988721c04378876d095910e61c782250cc2198c78688551b7e171c5d486a5176110ceb319100882b10545ce438f871e216c5ce838f044a215420ac5c717750e3e3308663071e102e36983f7a8a23c321c7c2d9015a214420591932866203440783f71e123b7c747815f071e1014aa78f071d9a395c235837704de038c02089c72285102e11286610cc63c34a2085c717522ec43518bb687ff0ea41be8b2487ef02b42e68663101a203c7848edf02be0e3c783846b01c218f44f489e51ade2e6490d916723590e3e0af94332326511405680031c7600e433086630906443487983090a2a1b5c7828ecd09ae09ec140804508c2387c75e948901aa21d48a188f106f20e4472b838d867643ba1c5c76d0da50c363518f0c844b567437894812bae2b843308b8b0cce2c5411e821b1d5108761fe90cc815b1c0437884b51e1602b473a85ab0e021e642dd80031c7600e43c686f10cc6199c332821d008e022401684ad020a395c4a28b790af611d4a39421d815a39d40018e3b0f1a1be438087991c3e089425c84e709d603c400f853f2922395c10e85751b5205b41018e8e844b000c71d9491015a39d47858e1f037a16ac38087990b761e3433186651cae251410e8c19182218b42ba857b1e0e1204229421d83ce02b638087990b763c2c0018e3b0f1a1be4083809f015a37fca1a808b00920134694819b1cae13ac8c189451aca2a4208fc7010de212d2056c7010de2027425a40a38c5e053c0f8409f808e5bba02bcf05003f198c3328a6e800f16345f7858e8007001c001400f8e021bc432984ac800f02b476f811904de09ac76688db1d51000e00f8f07015a3b7c0ab80031cae03ec0078dff00ae046c44c8007118a089202bc0ad1dbe1984333833b06920d1c7548eef058e08f2007c0031cae03ec020801f1e0e02b476f81570cc2199c06e800702360cec1a48ea928c208f4a4382a50145001e07d80411e0e02b476f81570062198c33288931132227c43c845b290e117c78284550a7e04d41bc96a51d79000e00f8f07015a3b7c0ab811900621e6c33187870092015c08f88ef11320c340038e1f007e21cc460809f1d520dac1a494db023639d407c800f043a08841858dff055a3b3458d8003071a10e44b3430b8cce199401b8992813f007c783830d0062015c0568edf02ae001c70f803f10e6473c08f88990092046437c87030cc21bc433386650076236c766830b0676046c07c800901fa00b473a808b1bfe027c1528bd5225e3c343ba8ebd05f21d5c16e8b02861702b408c88db1d9a00fc76f815700621984333836f28c208f475e8f0d054a0c2a003c01f1e0e0c3408f889900ae01240568edf02ae00c4330866707163b340038ea900763eac73a80fd02360cec1a3836f28c208f47778ebd1e1a0a9416388f71bfe473c07f4007823e22641c58ecd003e3c1c1868057009202b476f815700620d24a6d811b1cea001c0078fab10e600dc4608dff055a08721c5c049015a3b7c0ab811911b63aa41a494db023639d407c8a411f550c3607180e1140e3b3208fc01f1e0e231408f822581c6035c1c78ecd1c3e3af410cc27705d645da08fc031003e3c1c02b80ad1dbe055c43c80431d7a02b476f8661023e0dbc75483491385047e08c879b0cc61e1c87e836a80af116c235845f11be3c2200fc0571cea03f40568edf02ae007c19d811b113623c408c879b0f0e0dac33190fd29163af200fc0571cea03f40568edf0612055c0188665003e046c44c888111c222d408f8e8f04323b3406f81ef033e069c0d081a31e16395c70f84d7263a56d407580c71e0a0b5c0108045061a05048ee88790eaa50ccae24219815a) (ReplayFast.packedGroup 6 0x11ec710802101f238342bb8e0f1c4612cc2a39101036e18dca4091df108b2a245c245918206477a27cc3f700050e3627380030cc21994708953d06123a744588e8304da00cc023803d0cc6199c749846d0b22376c74b88451d0e452c46e80e309f2230cadd8e49020a4594044933d28323a141c692de89f3038c4908ddb1d2e18dc27c48458b22376c74b8e931d3a011c01e878d0cc6199c332878704323a1442280dd1be202240168637020a39242008e89102a1fac1bc8b9d1a46195491e8dd0908b22c474182191d0a081407485911bb63a5c74e8e9308da09b40198047007a199c33288451be2022401680f9020a39240a988de908b027405645919d3a3a4c2368e2d0b2237c406e884510e6055c0ac8e892df63a5a439c8b11d060864742820500863a741368033007a21cc8e788e12a5e399a470c2191d0a03a402386670cca02447d5802d1c9203e446fc37d247d21162c888b10df21c0c378914b0eea4cf41678ae68b2338b42c8815911bd164602386650cce00f4044802d01f238b47498e9d11623a0c330859101c63a1c10c8e85040a238416b88ed0236224c43e936d108923b6200943691d73a0c10c8e85040a03e404480e51c5a1e643cd8e49022e0df416293651d1a224c51948e184323a1402386650cce00f4044802d01ca38b474187990f361e1ca3e80c511c2392408b82c51d1a0db41a5837d1615238637c87010cc6076c09f96808b233a744588e8304da00cc749846d11c221e449c88771242376c716846d0cc2198c74b86370a6a13e46c4859091c31984022884491bf376c74b48dd9d123a743c687870afa1fac40a88dc916322c47448e9d06121e3438086610de2199c3c38ddb1d2e20543f588dd25ba12ca46ec6f90de2452c3ba8bb491630c24330866704fe51fc11c88b11d2e38b474e86f90e02198437886670a6a12cca2592dd2a1d22c6023803d0e021bc423e8173238212ca2d8c287226516b638086f101ea502a273c00309ce16c400194cf08f6198c25c913f0cca1984a9e88b11bb623742d6945091bb1e343c38fbe91633c6c25f8f14915f2c2c1f18b0c91472744442c3e313991dbe1f182d88b63198c25c913f1d2212fc3b744e7800616c42738661108b508474844e780060c24055800309ce1c0437c80ab09ca000c42288851f36000c23f86610cc61b5c4e98701281a360a442c0ab0df21c0c142827b1d9e3afc17c82dd15e9211605586f90e02198433184e709ca3c545ae8b5b0d461a945af885b16c1139e37c87010cc644fc273898b0c321804378940b0b1d16c600185b107ee0c2438084310df202ac27287030cc621148e18dd71d820bfc1718c8c908b3c6c05586f90e06198437886630eea3b4417d82df191632343518c8e90830534b33483f91a2223a3b8c5ab0a964c2a372c6610cc61b923b7c3091d251b963b891068d4f14fc9f245df90be080a2d8c431000616c42ef870109da1bc425980030e0210c437c80ab09da13943cc86a70b822d5c37286d916b11b9637887870b8e08745b146d98f321c042e08b570cc62d743308b5b0cca54f45a98e810b921a945b1884f16c11a9e38084310df202ac272878d0f324ff422c948116c61a9c2bb8b5316aa172c245864b16b11a9e6ed80028bbf1c0437c80ab09da139473385df13a650d46ed8e2d1d2e14d45a945df89da02b22d8c7990e0205dc2e084310df202ac27684e516ae16c42e2870108621be405584ed09ca2d4a2d8c45f01ae13d448f888726f516b637c86f12ad1163e7cd82028b130ddca64448b9cc6122c2a185451cb1122e788854b1cbd1166024810d0615110e07a8171040510e607682028817203436943f78cc21994a9e438fa99e01dc092430988f6533a056c7010de212ca02bc64d2491000e3788701095a000c32680ac80073c243cc80031c76524472b924900ae1c0418481070b8239d407c8953015a1e341c78e8f0c923c2c2ba955e80af14fc2a38056871f0e3c0a980ad0c52198c09995271152037c4928ecd0b1e1fa428785db07ed0c263cc80031c7652449248e571e1202b4380812500ee51a400f8f050a8e0c2473a85c116f216ac3238f0a86133c240018e3b2922395c924812500ee51a400f8f050a8e05ac76f830926e23a3c1c7895302a601040568629013e387c5b389db01a6110a186c78d0f3201240268576844b35f46e08d8f0b8a36c20c1c047254d02b60c18225015a000c71d87010f32198c2e0809f1c3e00fc1868e8f01a6102c31c8f09138a53ac40688111e0a395c7868edf029e0e3c2318273087250d402589f10d0e3af221ccdff005e467a205c30d1d1e000c71d82250f321c042e0809f1c3e00e4333866513d643a456381a92922395a186c0031c7608943cc87010de205a44a692830405060e1868b9d03063a3c0568225000638ec01c87010f32199c33289f70b8218e4083809f21d23c2470f94d7159e06a472b430d800638ec0c18e8f061a0894056860f08163c245f78f09000638ec01c87010f32199c33285c10c722a0c874440b80721c043cc816d0b4a0194a1d85c0861b102c7828225000638ec18680472dde46a2205c1831d1e089405686f90de252c44e2847908ea3c247868f070c7a102c3f5877508023b7a186c1831d1e387c11280ad000638ec37c870108620c3430584e52bf6395c0d484391e12)))) (q (q (ReplayFast.packedGroup 6 0xdc8b287990f3604b408b821900a60b5c0bd88a7015223447368e6b06fa555a0bdc0f9075a086402880cf28de04c429f801f06fa03e475f837729ba3adc76182832aa902a61d682d7011202a4023803722ca03e410c86670cc24b7402a80530006229c450889f115a240445983f306fa3aec1d481f302fe05ec2e2800d08390fce47d88d107e63aecaab8ea687e70ea41f94553ad0e04c227cc8a5122a10f21d6c0df0d16247c0708ed109f2154c02380370112459407c805100060eb429c8e33286a39bc2c484b909ae134c76a8ecf0c5e16ac2a585f50265162606f80e11da2000c1d685331da6120429c8e3302da247c3458047286a033c27c8553006e02248b280f90df21c0c33186650192114c2c78ed50c8214542d382f70d9e1fa4a5a8ed70b123b222c7cecf0f321c042e08e6f025a1e342e6862f0b56152c2bd864d1b310eb606f891f0d16038476884f9075a154e0cf81ad2612135c76a43ad89f2011c01b808922ca03e46f087010f321c0c3cd86630aa63b54ad884d71cde46145b794e716a62cfca408739075a0ea42c785c116d1163e5ba866116da16bc5f645538c5e07cc459889f28de14fc2a5801f1d9d13e60238037011245943eb8e4f08b251747378ed5034e13e42a9808f110222d40f94553808e00dc04491650fae14e400144f99c9e51743178ed487ef198433183f688173a0471495b11e410fde3b6840a8143473c44090d501410e2e06f81f8870f036404792c32a5d0d6e22f8878815b118c43c40038006376c05643098cc2198c1c5410b8cc2198c0858bea815b000c18480ac86270a1c6c1410ba5561b5a056c0ad0216000c3cd86610cce1e1c253831301c2037c46e8f171da2022496e80a91d5a3bdc1fb835b1c7e0db429a834b16210d6e25394e72902086438087990cc2198c04f85c12842375c42643138216000c25394630cc2198c27c92f10626533ca10806506b63c7c78d8f151c8a14d45b78387071a10ec22c84f51d02248444b808e870f14d444a94d101f20c2c740435b8cc2000c3cc83132842533c08594a3094e13e4978946303d21c0433188b10b820d6c09686a90caa173436c884f109a1a9442c884b05b246b43e789ad125e154c1c38f110a6a38f22a9c5cd0b1e14642a94859a89621645b9458f8b1e2164439cb9110a717245dd484d97620e3e5b785c917190e1ea3187990e02170435481e9071e5a9c1c346a98cc2198cace8dbf173a2134a204387808a1e6438085c128c607a43308655071e180c98486d9070e213c35486a52aca27544fc85c913bd213e4278b6c870f3c5c73d83871c49213e8e28ba88db3213ca4e438f8cc22df41c786a5109e2e0a1adc7990e02042c00184a709f20c4ca678661284222c42e0807900ca528c9789463007a1e3437c879b0cc6199c33281170aee00b404480a509ca08e443988e111da214c1ad88450db22dea429c7990e02170408594630cc62e645c685c917621b66427885312990d6e00184a70216198421d8b5916b61b64354934506b523b65b38b6f08762d4a470cf111c7a396473b853503425472458d46300e64edc37c86f11162237e18f877491631984331945110ba51022c7c43b0b1e1a8c5d48b5b0b9217ec5c5458f976e2d7c2fd9682871f19843318b67108a2dfc5be8b7b0d461a94b42885917050e1e0d188b08627251499189450626484a1adc8b703e206841c393691cb50c4e378838f28fe000c25384f925e2042ca3186f90b1e1dd44768313292223ba189c6f90de2000c253877501de0d6c3c390cd28fe1e6438085c1021607a401e88e112a6367446f808929ce11c418980c528fa0784303959c91bf384c46f8e1492a70a0ca3248ed8506198c3338e811cf639ac0ae826d11be096473648df8066237a2c7c38f28fe000c25384f925e2042ca3186630cce163c7408e7b1cd651440ae803304da0e6412c8e6d11bf010c6b7458f871e51fc00184a709f2042ca31858f072e5142238c04908e1163e00184a725e2042c01e86670cca3c7c2c7815d00920414470802d011238a21c7c003094e13e4978810b28c600f43c686610cc6199c3328787102a23b44a9838f129a514402481051d0200b40448e2911be238416b92dd1dae5b8c7c5438f8006129c37c879b0cc21bc433387870eea4b741b380a900420e3a4a9c94524252536a4194510b1f042c00186631cca163ca93853f131525167cd80028b2306842c8491f81be03646fb48ef82ba053c72f48ed82ba056c77348e1807e042c00186630346237c0f882d7116622e444392f3097244fc470887900663ab4a7b8eaa91c3097c8bb8d9c91bf068cb3d95a091bb0384a5948b1897e22f2439c031006638ba2c7ce811e363994b2f838d9e3e52e478a410b80060e342c7810a8b5b09bc9bb458f9bb63e6c07386f90e0219842c782030ca6192c2d6942109c116b638086f1261212ca2c7c3fd0f1a1be43cc8663039e074c2ba883d13160b64245879b0e060ed4273cb2b07c62d02085c4f9071a139c001810b1c161e6c37887870b1e16b42018e1907fa38748668369068e2c8458b85c7162916b670586f90cc2194c328864b1c4638947138ddd0a6a508471091511ac1163e2d687010f3216ec4a6864b0b1d042e7148ddb1c4a11bc2d68ddb1c4a05a43c687010f32198437894cf28420494a4895df0216) (q (ReplayFast.packedGroup 6 0x2147008409013e56c46f58e07035a152c05fd54512d5021e06c804f075a380c0bd8e0901a637a410c8df5010a380434380bf008e3eac04340bf80061984331803b153a19ac6f9408781b2013c6f783ad01a637a410c8df51c0605ec70480851c021a1c001878d0df21c0c3cd86610cc6021c15f8df30cd646140d28b491842076c41e876f1a39021e6f782191bea05ec70487030f3637f41dd80870cc60ea40d28b49157a1a1c05f824d1c01021e10c8df502f638240238663075206944e78b49157a4594343813f003e3802027c3ad01c2014400184190e061e6c33086630cce1e1c01b92dd009e23743568ead008e022410c8ef722ca3b0407c80870cd63c6c16283bd1cf20eec1d5847102fa0db471f889b06960ea40d288f1227a2f7ca4581db1dc64d6c78c43bd8cce198496e8ead286a38fca5382a52b510eae070804f1cb60eb446e82191d821ab477b87030f3639e41dd83fe858b03840278667075a198496e8ead11ba08647608205008e00dc044916501f21ab402888bf118a22640be81791cb505f677b803702f9021e0708667075a198496e804f1d5a237410c8ec1040a011c01b808922ca03e43568ef700a2021c45f88c5113205e472d817d88e228cc71f417980a2014c067837d26c9021e1028053043e0a94a09404f875a470c069804f02f2021c7108003075a05ec71486670cc24b74709866b1c2a1a1c2008e251c521e3433086630f0e205470c87eb1b8905e6069804f010e388400183ad02f638a4333866125ba384c3358037019e198c24081791c1a470c70a8687153e066470c83791a3905e6240800301a6013c0438e2108120eb40bd8e290cce198496e8e130cd600dc067804902ce066403d8e1904ee385434380a912165542054c20500aa014c46888c7120a092ca6583850d75021e00183ad02f6034c0278e290cce198496e8e130cd6033c00f8475049a133c713804d00061984867862f010e116492f8e0f1c4a16ac2998d7a810f00dc3c686f90f3219847068575033238648e18e1506f2377468c404f809e0216269824c809f0eb402782c50006011ca1a87992b6211640bb80370112459407c821902f6199c33092dd01a601443c686630af6021425c8087015238ac7218e2f1c6238f433586870a96367a054c05100aa000c29c811d112622644878909084a000c20c947129de4932043ce651d66102c7228f031e2a06b42a5834b261d02161d68089019e032418895a8809f011c01b808922ca0eb410c817b0cce198496e804f019e1e6c33180a9010a032416b83bd010e09340bc817d1d3e39ac755868716920ea41fd8ea682f303e400187010f32198c7238e4b1c9a3964b35820508124db45a485c102f2232a126c6630cca55b20bec003010e19ac04480cf010a03241d691ab008e00dc8b282190f1a1e643cd86610cc61e1c238945d027e170c952801f05b205f47218e31049a38f20bec08923561e3406780c9254a0b643cd87870f32170c001866b033e011c01b916501f20864330866302fa0d2c3568eff1d763bcc126cd670d0e36aa0bec05100a6198408d8893113222ac46294cb044239b4762800b1ace05f2043c3ad0112033c04280c905ae02a4023803722ca03e410c817b0cce198496e805100a639947638eb308e239141fa811b112621f4aab84012e6502160548047006e02248b280f9075a08640bd86670cc24b74027805100aa014c00180350f1a1be432b84b909ae134c1f9824d1e2a39947638e811d66379c2048471034e0814722883d05b220cc41a83f50236224c44c890f1156218c462843d010e021487f94cb0a9217944aa866d02fe0eac3c043f59c8a199c33092dd1d660d2ca2983f51e05093633383ad0cc24b740bd8089008e00dc8b280f90972135c26983f3083a069c126441d8432000c3c686f90e061e6c3318e6d1cd639dca7782050d0e245c41e91851692234416c83e726d9093633383ad0cc24b740bd8089008e00dc8b280f90972135c26983f30f361e1c3c687990b86086402980cf0006106437c87030cc620f48c2841d05b2031416b84f9249a51c4a778687122e2d2446883e3049913e63308c1b0ba613f460e441d8186199c1d6866125ba05ec0448047006e459407c84b909ae134c1f9879b0f0e1e343cc85c3043207a4028800308321be4381883d03c2461416c8471083a38f475f8eab28e2162446288990236536c1a584f88b13532c1a5834909f33bcc1fa8ee0883b0eb410c86670cc24b74028805500061064204841d1c62493427c8893121e10f42a18da70c9a3b0a27cc2190cce198496e8e9f008e00dc044916501f2046ca6d834b1d6e0fd475d441d8cc61a1c5a483e707c631f20bcc003006a198433182050cd621940bc8daa87e71e6c3c3878d0f32170c1d68219009e000c01a87030cc2198c7628eb11cfa3c4c7908205081219ac34394ef1b562444432918502f2353a0bdc4830dc902a6054819f034206b498484d71cf902a61d68089008e00dc8b280f90432014402a80cf000602a406484b909ae134c0bd8ec51d7e10242a584f9026505ee3cc879b025a045c07c83ad00a2033c0bd946f0262122c1bc955505063ba42a58ee082f70eb402a88a5113e2454459817b1e2618bc0f9417b825a000c204843d29de152c2458f2109021b92054c667075a198496e8089008e) (ReplayFast.packedGroup 6 0x15262a489fa8b1f1c9c01b803d092212d22a4c58f0a922a8c2a48a852e9a195a345c8570b8a2a022c7c015106227d444b88ab116222542e6868b2e7e215c2c7468b8f4a00543e387170a9200e401b803b00d601b442a83650d161b741c087310d5e4e7c9cd82ab055a3d1244ac9f5112e22ac4588857002a2fbcbd888950d172154949868a91635dac52148ab93ae225c42b821b067627d4034806b074201a401c803b00da169c5f78fb120e20d1c8354897802a0f3c4e783e31391225642a8a4e90b30bec8a382f4869b0e14194834c909f182c63a90d2906b0f8c50948338bba351a3ebc5dd0e7a269a3c2c3c721651e063d1834b06922a2a336c66d09691dbe32c91da8e2b0abc83246e5941a171c50746d9879a16220dec1bd036a3faa36bcf7703723d52367d02d0696411200ac0150d5b211c50044f987b213e2336c48d0a29005600a866d0b851aa606195a52bb919b64eb866d10962a6c42185cb155d1a2e53c86e114d119b64eb9795002a275c2e5884314da1b8453d46578cae1b8453b854914f5195e532854914d9005600a8a0083eb238c3f096f6802b19b4421874f0536195c1dc91850f220fec17d81f500ce0054308962b018d1a1e5308a47070a2a4a336c74f053601a4033806b00da238c62891f68caf210c3a7829b0cae0bec18c884b2b3a01b40338037007a184428a84b68cd729b45288385155d195e0338017002a4b240ec85f58c22031a2e1ca71151e2ac43708a7c8b5f114c2bd458f94a629242e98a468b130c44b2445498f7a5aea27cc2910e52526a274c04b008e1c2437e82fe88e3061419b92c0884b06eca5e441d80e201d4a3591008817451c95a825487e74b640f5835e875b01d403c9213024a07acb0642c59b162daa10ec21d168a0eb45a883f3167a10745a08425058a2d2c27c83f3167a0b145a5874303d62c3420589ab08e221b435090d115b21c7c27f88de88170eb45a8840b169a1f1c20e8b4107e62cf441b91ad0e7e2d245798b2507de5c7455e4471843a2d141d68b5108162d343e382e7935a25244d48b3e858b0eb45a8840b169a07ac58687a105ce2d2435582c5075a2d4410e8b45083a2d041f98b3d084b174c8678b4285cf10745a083f3167a0eb45a8821d168a1e2421285cd0ba617845a18abd092e0b9c8694425883a2d041f98b3d257a1a841d68b5108162d340f58b0d0f420b1616292f6883b08745a2841d0afe2cfa20ec3ad16a208745a285d9083a2d2c2058b4d2f6210945a3441d843a2d1420e847109d213e642a8b4e89d308745a285c709d22d0a238c3ad16a21f440f58b0d0f4211c44d044e987e62cf41d68b5103d62c343c487870f0a434456c938505de2bcc1f88abc884b08742128b4487e708745a2841d07e608745a283ad16a217740f58b0d0f421f1c6a389ad08e3252416287f0884b1ef41ff440b843a102c5a243f3843a2d141f9841d969a102e3db83ff969e0fd62e58b3e87e708745f78b3e877b0d247e543ad967e08745a285cb10862d3a10ec21d0757212c5a8421d843a21745a6421d843a2cfa185c6af0e621c543e3919d135e42cc97b91ed27ad0afe2e493d31685087615f821d168d0afe15f87890f7a2d3c2e4926516850b161c28b24857f08745a387bd169e17245a185ff157a0fbc592421d8fd207ac33488570f85060e42b8b4e813f027c0c1804f1c9208663788787043a14ea0c1c04f013e3924007c0030832003a04fc09f022e194c0c1420590a256720c1c087022e060c06791010df23ff404f86f10f0e0874ace4183a90214ec04f4179a1622e2208bc6f10e02000c20c84ac813f000c20c87010de212b40278087022e027c73387990e02170441381791d0e03547088085104e060c323959c83073a443c687991d3215ec2a5955e82f31e6438085c100061064330866725ba05ec923884e813f021c0278003083219843318667013e3a4c0bc830b0306012c0268e1101aa3a1c96e817b248e374454f4179809e027c74980870cc2199c08382051c22035474392dd02f10816001804f013e3a4c0838e2d0a7203e4028808526e63a420bcc0031c5a14e420c866102f6491c5b6409f810e013c02880530cc2199c04f4117810e013c02880530cc2199c08b81791d26027e06b80e31c223a1c0c1809f25ba23aa0bcc087019e045c9db9481009e000c0bc81071c5a14e45ba4179809e198c185818300ca012c0268aa71c22374406a86e51d0d045e043804f0006106433086f10cce1e1c0bc81170306384406a8e8725ba05ec92382bf07f6433208bc179009e021c067800308321e64381879b0de2008408b91012902086416292d90902081492386e507aa0b32162c0031d2e05f4299801f1aea151c7484219809e008406791012902000ca4695551d2e14cc5ba42058cc22ea20bcc04f1cce040c04387990f3619843338e9301ae038c7088e87011208640c194e725ba1ab408b82a529020b140278e8304323a14102833b25be05e445f42c5a89a516497f8cb8857f399c21b866103ba30920c1c0370cce19940c1417d8f1a1e642bb847528d1021e0018419023d013e02a80cf0006036406983ad009e380c6f4817b043238246fa80851c02102434380871bda05f46f7810303420afc22084e928dd0afe0428e0100061064380854b0a8e381c70284d70c821204a62417d8006))) (q (ReplayFast.packedGroup 6 0x132e26580cb018e145404987452b0d1c6e00a95248d9b0ab4a6c800b043d10f623e942328421034a83856321821b34391917929fd02ce0d08132801b223448a80b3001a10f2372c70f0e22347a36cc40908ba108235ec02f01ba21d2356c27f06ba4fb49ae468b836207c2343c02f01a221a233fc4d3018d19ae03980710db5195e06187512481181600a87510fca113c34f979317e2094c8be920b027e15ea2fec7a30f5e26722e1c7fd100e4cca1f9c16d07e5152638787cb0b064f02296c7cb09f3160c9ef43bd86224ad417a91452b3d0ace389828d06060aca1b8c329070a14aa169c0250052066a0a9c0150f221e746949749005903060f5833306d901b60a9813280d70a74060809a80d30a6c17b403d8e9658bca0a962c8073005402491e4806f035c25f80b480331bbc37f82d2802b01ac01b83bd007200f40f58069002a0efcb76879d0b86275c2e485cb003229842fe8a62802b0054035c039139d00661de86e113e900560358015003209541de803d06e21eac334806900da13e451a8a23145a212451586dd2c9e47ccb978a28877b01a43564371807200dc0f583bd06e229da1dec3bd09f30f7c4e443bd806e07ac00a8371144d00e601c803680cf3d3c1718fb2807b13e400a8a2f006e00e453d83df14d900de033806d0a5a15241de884b0a2a00dc01e84b68a9f0c0c900452d80d2280442586050fb6153c8db86570a591816b6596e90c0a153c37280150cae28941f58a628caf172c2e38a7e8b1f06bc0e08fe08a9f153c27c8a11002a28bc1f58a6c8a9f152427c8aad002a28bc2a7861d108e238c5368aaf0cd62a943d496428b130d24815454f80d2294c4258a4909f229442e58a428a9301a44248a008a5b2a0454d452b8f664ac227cc843077b01a4500437386e642941a58fc086e70d141de4069802a01a4033806b00da26ec1f689c880771f442ec8836807300e401d81eb0796437200bc3290edd005600b89d7002a172c42e89e6802f005c4fd4371807600f4391868286871ed440c87d3065221ec298835085c30104420401790a2005600a84f913ea1e8c2a4801705c2296c1f18a752526290c86883c704360e141948cda85c3005c27c8549002a27d4170834314ae5bd44d189a1133647b44a490bf06e24bac5344371806e00f49778a590b9220cc5308bd115010d0e17080170a9213e44fa829b252628ec86889a323da585495d8a670d5e198c3a58a691fca172453042e18a9213e4034806700d601b41708d81252600541f189ce85c300541f182e12526273a170c4f913ea1e8c00a87c7002e196440c91f313420dcc1b889870a36268c8f6966d0a920d0c1f182a505ae28fc527868705361d1418c82f704820b847f2437393ea005c27c801523e626844a488190f8e152432c83430cd21e8c41392330fe258a41b98987064e14ac2a787c3149a291495685c9148d14ae034806b074207ac1fc96ec86e700e401e852d0a563eec1fc8fc2868743441e3838506525b5200bc549002a13e44fa87a30f8e2064034803d00d60dcc4d089490b120e8400b8a8514ca292c1c283c70b1e1fc200bc06b00d216241d08373134225244d1894b002e13e42a48719054a00544fa87a30f8e209c1a183a307c6296c53383e91416195c35086bd0fda29a45f787310eb607fc18097008caf00ec01e9676868700ec01e83432ced163e472838506524f141a785371db90d0e2c483731342252400a84f913ea1e8c3e386a10fda0d0c2c08a5b2bca290a1a1c3731342252427c89f50f4600543e386a10fda15f43f7899b217e268c4a580170a921c6403480190b1e0e1452b8a6714be0a6c3a586bd0fca29a4398875b2e324ec418085cd2a7e0bec1a1857312fe267a2c7c3731342252427c89f50f4600543e386a10fda15f42c4899b217e268c4a580170a921c6400c8a3b149a28fc522874b0d7a0a6c3f28a4f0e621d6cb8c93b1060217341f7953f05f628241a1857303aa4b022c4c9f5007600f4949867f150a29943708a7686e713e42a4871913ea1e8c01d803d0cad005e27c85490e3200544fa87a30f8e206401c803b0cb6005c4d789ad1356257c4a4886d21a220a41df83c50b1e16244b887ef0fda0e041b28a3b14860dccb91401789f2152438c89f50f4600ec01e80170caf434441483c50b1e195c33fc72326b1195e27c89f50f46152438c882900d2019c035806d1b01163e525929314ed005e00a84f913ea019c035806900da1a1487d85490f8e20644d080170d5616245508a8514ca1d1418c86e105ee0a6c53b4017934225244d1894b12be005427c89f5235a1cdc2a487190f461f1c3f7896912e2005c1ba85dd097a2a043ac885f14d1162632d803b007a1a84355867f0d021c6c0f58a69150e293c1e38d14802f26844a489a312be005427c89f5235a1734033806b00d201b434290fb0f461f1c00b87ef0fda25a44b8857d0862150c1ba8a5f14b215cc35481408a9300542a48a170db229d41f18a5a8a93152436c89b68a9300542a483bf0b1220d22a4c0370076152432b8a148a93005427c89f50f461f1c40c803700760f8c509829123e216241888a6907aa0b3c5f48a3b0e4a268c4d0832b14ca47b4b3644f98a9222542c784f91435163e44a854909f2285c2c7868b143120d641a8a14912b152401b803b143a195e148872b1a09) (q (ReplayFast.packedGroup 6 0x6f23dac0752e81141e3a885068f631ec43da8b1897c7008c60b4bdf97be2f8a61ac21104b130ce1ef8b3a985b3dcc81c82dd207d30ae80f8f9f0692405a614cb7b0bca2e22613c7d30f9e1f446874be397c6313a612c1fb02e9307e074807a983b1efc0cd4c1b9e523cfc1a48f36983312343a484e4982f008419c4c15809609ec03d4507818648b2106c20d0479140e283850300f51c567a1871505560ac479e47158e2a3cda609d4e90bda17cc5ab4c118bca17a45aa4c0f87da2bca605cb9518131f045a14c078782301659183e31615300657283c116312ff62778b0e97f301cc03c832497ef0ab47a04a1394263dec1568f2697bb030ca144bcd979a31ac1f88bdc979b0fb41f78bcc97c730dc1f68c4097bf2f7c5f14bf397e6353468d83df19452fce5f98c8507da33e25f9c3e707c631ea5f2cbf319fa0fc45f24bcf99122f3c1f78c7292870f8c4a14bf387ce0f7c1f28bf297e33f740d48f6a97db01e403a859e97c731141ef8c3a97bf0f9c1f18c3492630cc411c4779a4961aac3bc893097a309bc6b74a79893629e25e5c1ed03d601d413f835f06d1266635192ba830b0cdc0c283b692ef11e436d49558f4e35b21e8c3d11795251e3d28947129219c43f7821707020d9a1e8c3cf27c20f423f9cfc9069241ca38bc3850f9a1fc21e8c85107a2146e39483cf18710f4642183d118c21fcc4218c5b10361964633885518ca1abc62a851b12aa31121e8c71710861fcc6d788571b1a17141e847179086266438b8857173a17146cb471793321c5c42a884310ae1ecc32c8d2b06520e143e68d932c162fbc91747178d5e4aec8f68995128e25ec38b884305b2215ca078d1b2caa340c393848d13d225da4ccc8550fe6210c6da8db90d5e4aec8f68995281e345a4bbca9119051fce1e795e310862ddc4288843079e21549f08bcb15da25dc914878b219a1bd438687f292ef4f845d58bb9177a2bec38b89768fe72eac5dc8bbd1676086c35783850f9a1fcc5f7858113322e1a5e5c8432e762c8a5e3d63d135d0a1e140828706d52f16149951097870ab4a4c4bad88fe10be208842e96fb4f741f183ed18d92d6e07e921895670d9c1988254956303eca564aaf805e036c43c4aad8f8e174c41b4aab968e0f145d44aa98cc21ee43cf480987962022553c7252b71154e018815501be21a2005c26326a2222c05880090016154a552c16d2a652a8e2af81d12bf52a860818545016502d626080b4953f508446e4a9d82be535254dc11907020da23f9c7a527aa1fca54cc69321f92a4e4c584e495230c0cb184a8f81ee50bc92285149517123c20b4a898e462094385915b0542541401642b58e260ad2543c08b03252a1619b8a2292e725cc8b3916095070424b134a818e56208c24892e314a50ad601780330569279616f89e484b7096c12e80790056114a00ac0151b3529fe00a8aaa94fb00549fd4a7b802a2a6253cc01517f129de00a8cdc91cf005447342a7802a0a9a53ac0152e9529c600a966894df0054b824a6d802a5b1a534c0152dc1299e00a940094cb00548744a63802a57d2530c01522dd297e00a967094b70054b574a59802a584a52bc0152c49295600a8dd494a70054b2b4a51802a43da527c01522e5293600a91ca94970054ac64a49802a56120ccc0150331291e00a8dcc948b00548cd4a43802a43ca520c015287528fe00a93f6947b00549cb4a3b802a4faa51cc015260528de00a90e2946b00549734a33802a482a517c015240d28b600a90b8945700548e64a29802a46d2513c01521750a5e00a8296864300541904a25802a42f2511c01522f9287600a9170943700548b64975802a25d250cc0152235285e00a9120805b0054016407b802a01ea50ac8251046065a509c2af05563c8a4aad5e512aa2632508c8212de5283e3cc878f0f2a1e24b9a4a0d802a12048d943ad82a204c2119c3ad00ea01e40929213005208cc2174a0b81d2329a504c7172ed1272638b89c886b701141ad4a0790362fda366c2690d99028606c80a0814703640514809865e2022500c79d1a1521be3d2886e93f75a7c5df499d8e862672458c0971161181630c860493eb1e541f949e9904a49c2085c483021519fe3d791a48237053408d449981d619fa035c49900d5279e309979893cb034cad049e18e6227824efc0d12e55276e38e964693af07ac93e47c383d649b21b3c1eb06cd0db60f5836c86d307ac1b4476b83d61f0a0e5c1cb0ed519d60f5867493ab0c7c1e695ec939f07ac77249c98f524ef24ddc70f2c01234e23188d2936f1bf49d1499f83b25c9a4cec48d2d61264e38e96d68efb1ea43be498583d657e24bfd4cf2239259e3f293d092ab1ea49dd49538f4a4e7a4a6c8232bdd25160f593c69243103499a491f802a121414291cc823703ec08d4909858256a21adc0e106b523ee1e38b2291e30054b6d91a88f6f1edc86648ef835e07047f348ed8a7203ec0a6937291d706bc0d58f6091c318dc82a48dfa4ca4ffc24893d324a646e423a8477224a12dc32a872b27f9237627e921109c6571c9a748bfa8264d22458c015053e56021b5c1eb06d522ae2af9284912f00c406f81a5233d22568ea8006911b22345f78b9d0afe305a446cc0d1816160c607484182ca05040a3856d271120d625a84b308f603ac28a40ff855e03fa3edc01521e9) (ReplayFast.packedGroup 6 0x2246624d4f9fc21d5c7f64d4d83623d4a477c8ef1eb91256271849508a93526070846d1add33ae6758ff69a87238c3a7922c8bff17fc7b281c11fa534be7ea81a71ff1339e0aa8ce696b70ddc5ad40a3835a028a695c27104d209bc63f906c9a4f31fc693420d841a08f4694c6670f3d31fe12f942718fd349e135827320cd0e461358349072134861a383909a37012c13b807a8d9f1b3c1a38349205d34660dd81c11fa9345e0d58fda9a2b01fca7d4d0f82ae05540a68fe29a1711942104c1f808e307a682c04b00f5340e2ff81af03563d4a3b8c1b90ee133f613e828306c933e667c80d901c23ce267ccf2d01ba40fa679ca2321d933b64778f7299d752a41bb909099d306a40d68f8699cf056c0a78f9899cb011c072807a99bb18e484d47619eda3f840e190428ebf12142d246df8ec21b7c3af4cdb8e221e8c8af47058de61c142594cd984de0e460ab93750721025614e809505f133360118238999730d487e836c97873cac7f78bc31fb1331e31d8639216d331695280c8998706c40d49008997b06c40d48f9c996b0e5c4304cb383563d8a056c045015932be16d82df1e9932ae2b581489953171c5ca4ca78e3a5b1233dc7b90cf532962ec85cf1729328e4b592cf2661324e0b385a4991f207cace4c8b8e2a2f7a644c82110461882642c1eb06b21e7a63fcc7f190a09c41319088990b31fc83f8267212931fe132827304de4212630d34b0db130e653b848524b130361758a8584ee095253dd2950059294e6c58d790bda3032527d093214e1d5c85446d7866e2802302c3b7077218143c886ff2d1118168cc90e114f513e691489e927d22a121b0c84310a22e445ca8b2d0fa60e8c5c483cf10aa2e3c30289af135a257c4a486d7162a4a4c57993e3171a0d845bc84f92ed90d864f183608c0b278cbcb883307de0fb45bc8b57158a2bec8aa92290c0a195c18a90c28daf2e3ca07976c8bff06ec0d281b71ea9002e16e800a837b15440de81a1034e3d822a8c551037a1b5a2a8cf651fa6070c80944c587c62ee220ac6e116a50b9e2e98b7881370cc4199832f0f3a318420a89d1164a026c57983ed16a2210c5a782e719122d0a173c84b0b8e2d1204dc32f082a32145a6809b0f4e2cfa04dc415065e026c5a28b3f082a0cbc6308857169e274419885c914a62d0a04dc415065e026c5a08b25190a2d343e68c7f16961e442c185ff098a2d3c4218b512f2e26b4173892f12925cc435087f116920ddc2a892588bff17342ec92a516a1131620a832f07e9026e197841501362d3c2ff8415065e32145a6809b169e1e8c63f8b4b0e22293c63096c116a21cc459289d106620ccc3ce879103fe180c2628c3916921aacb988c8f12f65a8c3ac4c398e96496452b80bd012e30e2262c30119162d24262925899175cc44bd90d6898b180c0ff8a57088e1efc09e8a2e8137293c1978415190a2d3404d88571689026e197841518fe2d2c63096c116a21cc459287cd13a20cc4199879d0f361e443cb8c8b2e3226bc173891d0d5e1aac5a38b490e421d2c92c860514ae10c459e80bd053a0234aca84ef0136121c2624a4f865e105463096c116a22c946428b4d0f9a31fc5a5833106661e743508a4f191e2d3c42b8b4519160b9cb8c4c8f8afa2d4459287cd13a21e8c3f6898d217e46742e68a63181632362e48b3e99175b045a889d10bba174c6454a4f8d420cbc20a8c7f169632145a68c612d822d443988b250f9a2744198879d149e2d3c42b8b4505ce20cc5568c8b967a2d0c53a9306949f0cbc20a8c7f16963184b608b510e6232145a689d106621e743c888270e2221840ff86030aea15c409e953f08f228bcb7282f5167a02dc0ea807b149e4d0460583bf0bd242ca642c32f082a21445a7885d0bfd309609e8c2498ff1054197860990aa2d3c42f85ff87ea2d1220ac79118c217fc424884b108e3214b6088430c1258ac16b8c7f082a2e42642c5ff108e1e44630884b10925b2c3ce884318f2321430d95bf107a1cb46458b27166e2cd45978b330f461c4435587c92f0a25ec4ae93f299170f7c9da8b0315fa2bd45828b010e221aacb98897b2f0932162ff879118c2211c6424c898c2a298a642c8490c120f7c63f8b0499071b4c23c913f282131fe42586e115ee58acaed4609ad962c9c59b8b2b16522cd430495711665182647186150c122cbc63ec5c5165931ee2e38b8498f32ce41ef8b068bff17fc1f18c790bfe0f8c428947b0bfe0f8c42e8c79977a1b845bb4c75ad3e2dda633cc65167117feb9d8b390bfe319459745ffae762ce44e68c6106620ccc3ce8c67165a17fc5314c678b922ca2630cc6118ce31b41f48c7187c22cea636cad318d70f8c55d4c6798c231ac6338c6d10862b42636c3e110862ce2635cc6b10962b1a635c3e110962cba55bcab707ca0f845784ab7956e0f7c55d4c6798c2319c55d8847159e1b845604c6787c231962e58b2898c7171c5964c61865e2af459283ef16a2316e425884307ff0ffc5a24c5593a20f144ff471b9436456a0b7c16f01ea1c6a628c291189f1984392870a9897041c9654015808e0052622c45f2a3131061058236987f12fc9bd8891087d025e048809705f530ee241930c9873078c2b581dc986f19dc9628bad0f3d0bb610482ed009619dc8978a1b0571305e0b8859e902f205c94741bd8346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x208c52f4a47904a291a102c7550b321bec1028a62996739f40d28e9894c74d4c5314c8f9eae06dc7b44c7f8366069473f4c7d913e25aa5d1cac515a6174c5634205a19e081237dc2050df6358a402d02d055a3cba37dc8230fbe147c86d8289100a44d499986fb1745163e2c78f5703563db25d1c51f1746436a611cad117875ea45634ba38326026c5f14b5b87ce4e3a21bc55f09ae10da26ccc23035e32ca207cac1158a1714563428987f2103c1448bc2881f103c1fe828907b2539c26c440f9746103c14493d9096e11f45ad959c97470a242078ba317874f64ace4ba389022d6e40f816d0b4e1f7c1f98a639bb6047a527cad907c62b5a4cbc7e32d79103e1fe840e8ff703d428a440f85124f6420781e1027a1fec24082050b4d1feeace88511b6a169a379c80d2ba5103e379828927b2067c30d86192b3a1d54415881f10a220b41e783d907ae49d420782c48927485c8ac847d2512495a207c7550546157c023853f106a12dc9af8dbf269e103c24991352c66032417b9415042229a407c87fb09de25fe5b28b2707c62cf23fdccf918161fec81f8ceb0b8a37aa3fdcba316b607bc45988b5113e473ca378bc28de70a2426cc1dd0abe078a12dc69504b50a8e0758dd285130a2404881d905461f8cb6592a50192211c93a42a38eaa20ac14481d90ff6218440f882d079e0f646b194e7012207540ec875505a6066c01382a309b21214ae9807528661b6c3f2933289b3539c3798a4e854749d42408e610cda030c26c82a312fd1fee3aa882b051207540ec80470b3220343fd82051046061c28f90cf132e57cc5208a630f3e15ec22986fd04221a62144c3fd0511293e6d38de7149e0ddc5978a7d98fa2ca2144d5d105111c162bd847708a50d5e63f8d2685130a248f1870506ae186427147058aba15940f2435785121d541ab882b100a186c2aad2a5107a1bbc37e97152aea169a1abc2890aaa1c14024813d021a15641ab85a7033611f468747058aaa49d4144875503ca186c430881f105a0f3c1ec93b71b7e26dcb644555851216642aa810d0ab236fc37d96650e0915562cc828903ca15546df86fb0e0a4ce464791348e0b36ec382965c8df720949574357904a0d5a144cdf30eaa186424096192a5607948f1882b027a15942ac85a7101a4af41444357876229f43cf4289821a1404246807b09d643b437d86f90f3e0ec48ab828906ae54326fac8b31b0d369e6d38df516ca174c5ab4df58ba217745ca4df38eaa08147304da797422d642f48b888de7412c9a786f31b4d288631d8a209be359cc90285be9bdf12345cb4671aca619c2608c2f1224d1b7636e86d300e209ec9bf80c89147228c50245e38bc630445ab85ef16f1178e5c38b950bc62d926f6d309293e539c246968a9bd73ce48489475203533ae6758fb89a033404a734de98dde1bdc17b4ca5a0ba410c3ab905498531c4485942e785ce2e846528b8685cf30a465282e69bcf3fe4802875720113066996825d06620d9a109d50d0672084c1664a9398322a4a11fc27d047d20ae415880510c137963988c271bc345743ae4ddf8e1e1c4c5724931830a3274093423f926208fa6ebc023041e44126d7d0e124d20ee2549c48d269e2a4c25b4d7b81ea193c6e94d03890a2642661ccc32c9933a66818dae988b12f462247618ec233a4b228ff89a5734ac7b8435986b20a049974345868a35ea525ca4b06d937563959123032d374619a802c908b21145b34dcf841e09521a5c48d2b5d0d161a58fb5068a3eb221bc43726250b4639582d09b9b09948454dc98e9e032a6e3c63b287d1b26364807a9b8b049ca8480212202047a250d2690941353e6a78fe7036e403a6a7cd4f1b861d5c0db90149b8706dc8054da7896e4d7c246847d12fe10342704cc39986369c7b14dc1abe645aa005c151001536fe6ed92489b7712dc012849324e536e66d08da481430284ac54db588fa12da498c93106d129ee9f4818514f52ff65fe8b16926324c41b24db194960da26d7cfed20ba06e480a4daba1fa30d41b3434b9af60d2c1a3905e8b3f0194030859e80170de40054da9909634ba6d3c1ad1f2934be423859c9a5734bc0d681a12039349e6938d2b20be09b484a4da582e60e826d0c07926ad367e55b8abc9b3b0a1460f4d9b891a5e8a6cccb17173e0f0c5a24d9397762d341e18b1e9b1b06940d58fde9b17056c8a04d0f811612da37ac6f5250d339e37797088fef1d543fb4ba399ce343a3fbcba3289d1fd639584b28eef1fd43bb87f69b13546c0f24d818cb2196c6e44d7d8e1e1e949ea93de9ae71cc46b94d7ba0c2423c1a48fb69af33fec1be908699c72f8c3cf4ce18eaa338c3578ce09ae305548cf46cf8d9e3e847d283451f4d35666b88d591f8a0d248374d7582ce546a6b2cd651f5116267d18589207935c66ac8347068a3eba6b7c37320e935b638893ad1ac1359e6e796411b8d35968238349206135863d78be89ab341a47de834b213d34a6a9d932f1a5133e667c8d5896b73ea482390311fce403c1378b5a9a1f343c7cb81511f49357e0d281ab1fa9349e6958d269abb1d5433186d3229533e606f8cf89ab333e407180db1e61354e0128ffe9a07340c0d081a72011340e7ef81ad2051308e7bc81c11fd930866a98c230d5630822ffcd030bfd354e35793f092af19944ab4cc581ca) (ReplayFast.packedGroup 6 0x18925becb7d179330b466e8639211a0b747c74bc196e2172c5db4b7d8eae18ec401c63720811fe640187f90f3d1ec658e8bb707862d2a338c7310bb219c43d88b669287082c430492b984e20da103c20712860f0c4954b07966a4a5c617499da34e26723b5cb3507c61daa4cec99d17822c1c2e58cbe960f172c623499d903226745838cc91a7e354469d87d12f2e14642bf821b135a1dbc19e906a960f0fa41e08be0933b2f241f48c4c932718e4801494f840e2f7c4a183c512572f9463948bf8532094c17f488d9e8e18ec799486f998e415c31b905a8ed70fbc5ff450d8e821eec28683e10ed51d0631c87408eeb377c6f2476b9a8215fc69e47438e863cec15890628e870abc1558f348e8306ac0d78f5e89cb24ac44683f109c91b565e68b7d19751436686857f1a25139627285870afe326a272cc970b0632521cdc7ad0f561ebc668420b90460e6c6bb820b11c228ec312850d0e3a1394b5b44ff95a60fac59d420b873635dc51284ff0c4a082a289c29b2af9143618f894f0c4a37da1cdc50d073638247038dea89cb1c743a18993133a023445f86d487370e6c86d85250a4e1e3c3ce84910e3a2c1c28696b710b637ac42a8823063e380c14b80a50e82567c016822b045253c46c984e5187e51ea272cb8516c621bc5d8439b8922143438e84ad2d6e216c4708855104616dcb0d951f0a260c643a2839b222e13943ba8a6500e610ac17a876b2b66255c04d879e8a272154289947b0b9655bc1ff44e58e3a12b4aec86250e863104272953d26921b52289c513177d3836a5d8e0b87d20fc45794e0990aa300a286c4910e3a1434583885b1c112c1e3a28a5e8a272c1c1f38b4e8a1b1434289820b1c161f6ca03420b8a1a144c38e8491104657cc2dd87650eda335c3c485272b2a00b4149820b276e572ca614e0b8a2613fc248885510461734ad886250316501c7058e0906321d149a6839b222e0bd43b694c304f209649298c0312fe36d492c85fd0e7a293c3e287191c0e269a704c8551c11382e1ca83931bf938266018db5187f172c61f4e078b96580c56e4e0588f611d420b4cbf878a0f1c65f4a7986ce4e943ce8a790b81380e3a184970e3e0a5a17cc25305f138061f38af09bff0f145274d4f878a0f1c5864c039a9e2d3a5e0c3c3078a0fa45e04207840e300c1f88c86840f0fa410347ef8f8e4e4c3f74df7904616ec47086fd1bee4d0a437c58310dd365e39890e70b6535de0c68a24925724ac6bb85830afe365a6fcc5c10b7a125c312439b853228c21ccc39b073137ceb48836691c337e44704de79be6379a6fec5130a1a01ea6f5cdeb0c7218ec8554df7aa921bd2470cdf711c241626fcc62b0c5e18b48294df78c7218ec85a4229845207b26f9c62b0c5e413a6f5d04f0c6e41326f3d0510c7242ba6edcac9159e1a945654dbf9eee07047f54cd78eca335a6dacd1917790cb619688709b1b2d2c262c4c5166935765b985c51721353ebd58bbe9a9b0b6c16f8f249a4f0b6c16f8f669a332ddc5a886e11675343e2e28b8e99d312cc3b2870a899703ac2654cd78ed21c2a667c719199d1b163a086c50d2d333e1478870996705b423e85a6994b1ea43d38cd6991f011c02684e298ff1ebc6674c6b90321f3c92191ac98b34d3c3ba4c418e3a5b3a1ccc39900f5249e2248926979f216c5e74c3f967e0f9c57b4c2180465cda5e7cbcf040a2fc65d18b70979f21441028bb69747172c5cd4a53aaba4c444ef45af8d3216ba102c3fb0409250e4a183ed179d02fe22f80be9447117c61f482d9a32323a415c40908ba110237dc63503e1188e51196608aa3243c22041bd837a15445f881ad1a99079ea7393b703cd175645988b5113e473ca8581328abb053c0f740b3820602ca21bcc7f1d3606fc734440f8baa2e8a1ebc6970fed0a2608692ca840b103c38086f1040a1d54144958310c25204311428985120ff420782050afa567442183d7079e0b640cb855d0df610dc65985e114a510de33187550cc21b4c62c84371aba51446c646fb8cc619846108c408abb1d547308dbe881f0a24102840f0eaa4974430882b07ae0f3c24988231ac6157489a9333244d188e86787551cc249d424993b72d6d124e28f90da881f576c1448755040a21841e783d707b220b4415840f07fa1bec24945d58baa2e842f68b888927065c40f82c50c46175424995d302ce17fca73904a89274af42498c6a8bab17542f08b948927207c62c91351a9e124c3fb8d8c8c470b1493a87550c46369c63584852ba601d40b386db0bfe031c065829d05e64dfa635cca5034a18ec8124c41959e2b145638ad315721cc43e38aad0f524f6a608cad318d62af237dc20505121d5437d840f07fa12042d396591cc201d40b387230db654ac8bd8861103e0f641e7911f032e30442ff46fb881e0a241fe8481040a1d542d38e6100ea059c95e952b10c220ac40f882d07b20f5c1e781970bfe135c2668ce9188258243fb440f8512103a102c2051b7e1bea345c0d30d1529d653a90d299f33d6c7b74c19a50230620dec1770379250e1ef8942816b035c05a4aa182ba2a82548c713152102ce0a780b299d71c44bc24687807e1a1a130c261262d30460498c10951b05a421c448f891e5c0a493c743124d27d63c789f494db18545464a5b804e296a185c7a90615298e3f28a6c94bf)) (q (ReplayFast.packedGroup 6 0xfa497b8ace84231a841eb420789ca52ec3a087ba8317061c42893e10032082c50f83db0f121e2c2008df7256e16e410e818b0c2607641088207256657a417a42118e522ee2103c3e715f22bdc5828aef16062bd457f833f22c1062e312968b07c9061e0c388e10b6e208c105886100321ff4403879f073a203c65a84011bd6062c1098d7727d20ecc31282bb0ea20bdc8a9825909be1a5a0c5c18711c216dc411820b10c200643fe88070f3e16e465a8401031635dc31282bb0ea20ef46289387258a0b2a0c5c80f10de1ff4403879f0b8610046f588e1040e1ec4a8683390eea0764acf8aa7042250a4a788b7d0d321a8c58041878032061c0c58942874b140427d87da831735dc0c7819109224fa401685252be6381431285010fb5061e0c380190416062c6f38cb5042758443b58a4e8317082c00c8861072e56c42db882308021ff4403820712ae1e7c532821105ea51ec5ad83fe830f12440c3818b0b761e7495b418b9aee12445e6915a830f082c24884ed0032208c4a1839709fe061c0c58311077a0a440ec872b269a44549b78de711ce16ec10982cd0e5a2f143d88517042e53c4387867128f60ffc40c8c2712560e941f189ad0ede2c2a0c5c019128613fc0c5839f2a36208c3d588e703ca0a4cacb872b099919c6b4a85d90ce21a8c5bf47ab8032250c27f8187104616dc3958775872e10043fe880704261e7a27fc82305760ef404885c303250aee55b84fe840f170c3fe880719c6064a00cc019040e0aec20395a90eb71c9cb5b472996ca2eac5c3854917791b2e5a88aed07822c8a262d76716950bbe31b86391e610aee10388e10b9a006442893e10416287c3c58407256e0c0418883e50c2613144bf89e109de1b2a103c0190416124420382070576588417786132e7d0bbea16872708f612d215dc2071aee006442893e1080e0c04105849109da208c50f87290f1216ec17785cd285a11ec25a82bb0e161cb4365c4c5043a36d433789af12961d7438784f987c62cc2103c019080e082c10386cb07a206440c793e9005a57cc312872709f21b965fa8afa8d9721449f0830109da1b546ef8c111b6a17843988bc70cdf5c64bcb8b82840f00642038a1f06221e2c95b8ab70439006610588610eb600641d18d77231213fc203922925265a44a3386cb02ea28ba00cc75b0032081c47085b7041621846f588230cde062c0c386e5149e5842372c76b01361fe452a466f91c237ac41186250dca1d44b088a4f0ed6026c33783688eb7081c47085b9041621843ad83a31aee5d443ba84ff89fe2bca3bac191080e0c5c18a922925265a445cb946702ea360a27fcbf509fd1d6e00c84070602081c47085b7041621846f588230eb6184c6c688e10b9a58445278aab0ed607ac04d87f90f3e21bc3ee86a30eea13bc5ae476b980e2c341e38b4e8eb7082c00c82071bd6101c36a86e5062a58444ce809b06d20d9c083922504711b964a793cb17bd1b3e66e8803207d14363e887d31655081e00c820b0922101c43082070a1a57cc47385bb272a50bcac980c30ea222fc69b450d9aee218420380f70602588424884ed104617342db910d0c2630ec28a89b72d2201dc23d9099147a36343ba947a840f082c4308407092200644119189040e16ec3ce8527272a290ca17959302ea1d44914946703265c4c1b3832580461c8c5ea42078416218420380190c4a0c94103850d0e4613e2286c625099e4954ad89189060213b4286466f820e1c8cb89450d8b9a1b3c28684a31bc914362868ad2840f082c00c83250c4a133c2db82070cdd1b563b58b06840f06440c784f927d2081a337c4070416006419283150c4a4624337810728ce064c04d8ccd06cd19be0ba84fb145d0c9631284cf179a56c42db85cd2312218420380f7060213b44119593064a1ed4b48827d21320d9c091866f0322063c9f48afb005a123c367877509fd1b3e59a8acd07de2ee2337c6d51b3e1d0436744a38e221c4c57542c1977e23ec5764207805a129454540198416208c203831110c22eb44708deb0b720b0400c818b030e184c10386bf0ea6313c1498a68840f1ee43d58aa68033208c00c8191031e4fa453440198e4a081c36a8235274a2514b898a8700310b061058bad11c216dc2dc8deb10c2101c188830110460b0487886130dca1a843fc872b0fea12b415d841909461cb404d87b129e21c3c3ad93a10cdd1b9647085b91bd60c044118be10f621cac3fa84ad0576128c3a987dd102a278410e86e518f20f0c5fe4be183d637cc3d5c815274e0ae2160c20b175a23842dc8861080e208c31282c10e561fd425682bb08fe447c88342c19bd6101c1889691256e1fd41608df30daa081e1038cee8cdf53c433787b30f562c821f2c21d29760f941f48b08975b082c430840706222eb43dc8be1151e184c1778be511ce1e7435f90f917892f868c48be117ca290c24881750b76519c3ce921c97cb4e549324be1904616e45f04bad84162184203882309221cac5f285bb272a2eb4241942f220e12d415d911e97cb082c20388610e5612442768311063a0c044118be121e2184c61d851508f612d415d870b0e5a1d4c3ee8815098a1b9610e86e52f122dda372cbe5135e252c3ae83e30dc92f961f1979716551316262821c97c31cac8c48625179a13ec8ad9713145a041c0ba4bcd89aa) (q (ReplayFast.packedGroup 6 0x334c5a486e1196d1c5e2c187168253519c094852721b52566856863d20a1132621880ab0991253e67d977d1a7525363d48716928b0634b7849438a3a365a1e0c6ab0781195e8aa865707f60c54861922892571ccc355925a91f71d2cb4948bf8e960bea438c31d193d21be1c0921c856f1c4c181828d056d205e3578d7c902b196c63542f985320be2405cd671b95200e532897490031e8c3f647f58f921fce39786ab2cfe1a2412084310d511f6e35084ed1ad91eee18090d68eb717bc4d3417982f21bae42382c4898b256486b43c1a7c62564548439b92b21d620bcc4af02f20f5c6968b9f17422dec3e889eb162e1ebc1e083d70736438457187190dd60b9c5358b9b14e2131457e46eb8dd60dbc5cd46eb973e0f041eb839b17422dec3e8875a87830f040c68178878305dc5cf8b170f5e2d146cc832b0782333c57143c197422dec5cf8b17168a0cac6cc81770f5e1f444f587bb0fb62bf4bb183c116b21fcc5c4851d09121bac2d947f394825b7a3edc3e717411eee5cf8b9b0e222e845bd8b9f162e36643d787d117362fcc39897630782269a274ca7f08e236549f484e914351ec653f829b14611eae06b90c725e51e9635792ba8f43127424d84e900591d6e398875b0e2234244d3477d831a500c53346eb903a1baa3bac6a112d11dbe3558cda8ed71c443d1873117d2269c4d189a112be252435589690a861fb23adc7ad18fd1d4e3ac830109da5c323a1c7dd0f724ee21cdd0e1193a0e6a3a0c79127151ca6128937e8dcb1fcc85146d59b12078a10ac29f066a0852005c0d500151b2e16f82e321051a8e0618bf28d3f21441a0469da30a0f7234bc1bf038a3f4a0c3c62b030d170651f85c08cf709fc11b467380ee01bc28a4671a33230c2103c207202206dc7f444ff837606dc7b0430f98a20a44a1e42af8f0e1e3440a40ff855e0c3c07f42c989fe0b22337d007036e409a2e1c71d18b116de23f8c148b6b1264012954c8b5b0d1c2d64587834a06bc7b544ff834a06ac0d98fdc89cb202c400879e875b0ddc1d64207834a345a053ccbd1ea1006600c87870de24334ace80190e061c0437886f9129a199433391a914ca18940018419014e4924b10811e814f46a400184190f0e1bc48669249023e329c05384fb08b250d443087db040d135614a96fc899b0c744db44c58e7e269a1e0cba116f617bc5ac401980320f04257c8510589128635789ce88a31e9435787312e324bdc4d7838112964ebc20343e5a3ae4bca1edc31101890f061e083db1aee56721edc0191cb90f5eb9e8ba087830064b9e947a874b12bc549439b973e2c5c1e38ae286df216c162435f86de0d7c1e38c4886df337c66083c518790d7e62e83c11a950cfe3d7832b10e1082e2bf8b828033082c00c885510a24f841738d5d06be0cfc6878d850b8a2f5c5c5433f96e22db4bd88b7685730cfc5b9423f857208fa1afcd5d0b0e0cfe2c18b66867303c425043258e8641c45fb90968593404c0db8fea857b1b3c5e4863b0c6e3dd416e903a852f1dcca1642118eaa2182105c0192b39081e20381751459061e84e86392085006600c882f0416081c4308deb11c2061c00c8a2510460a5c0f58cb514f20af4b78849121b61e743c78525272a43641af8bcb264201dc256963508a2084215ec29703d6208c6fc95770c4a1e743c785b5272a43641af932100de12b41928dee852f381c114cb4f16420f0457542078032082c0c38207196a12442e0878f0f3a208c0f68bcb0a4a1e242df836906be01dc037910d0a2a13540c58861102a4c8425a8211a2521c8c897869e840f006410584910b7e17342e085250f1e1e240c38a251046081c11492a310c20e7c9c58bc109da203c0ee80eb29ce55343ed89b7248a1a5c6b9821128f508a61d28860840f12442e0878f0f12218440a8483040e50b42034207944a5bc4a3d83ff07d2308a0c5cffd2201061e00c882f0032289410581871bd6062c65a969507fe0f8c633418b8416061c430801903165bc424890db0e5612b414b8525272a54f49908d7f2b3e0c443a9418b830e23841058861003237e431285b50fea4e54293878f0f3a28946f5882303165a549c28e0c8317208c53c90d90452487415e82c9024a28e4a1841878032289410584ed092217042df85170f1e149c2e6818b030e5bc439582970dfe1cb410382cd19ce129c0788861196a203c33d910d06de1a745e0821116a22efc5c38b2316763604388839b0fb2205a108c92b135e26ac4a5886d042253c45d48d611631084638797750d462d245d893911635081e07b8311136e51f4b9281dc831712442e081872de21cac14b8861272a120ca17935319cd061e24885bf179a1cac14b40198316063c0c88d77030e00649f48a1d005a57cc31282070eb657cc411951f0e4e324425686ff1959081e6bb818f03224fa401695f308020f445e695b122a61b920c5c18b030e214400c820b040e1004b9d821084270fbc1f48b2484231b3c47085b90b9a37ac9f086cb098a19bc6ef89af135a47b44a482110556572439384ad0f42087420c86731801084656f8ae90a5a2b92103c18b030e0064105973f2e7656c46379621092221441c08401040e184c39384b508f65d6428a42078b9a4f843128bcd0daa133c1039429219a1e0c3d0821d0422084c5768bbd0d962c8c3be8baa8427) (ReplayFast.packedGroup 6 0x179c5ca43098bda17c45bc42f9969a0f8c59b42e1a5260aea16cc7c71d290b1e0d98696854f0a9c0df81b3038e3d92153c587202606ec7bb4153892e439419a8152849b31c45a842258e621cf45af421989fa2b920c5c5e51285061e1e1833e82fb15f40c3417b8b82335208fcc8f0c45045e8a78984801f01dc007410b8e960be207fc3cd09a9027e3d18ca4810f573436e408590ae0d8202bc15d1129013e0aa8896801f01e461c4003801e0864001404d81b603fa007c00f0005007e2a888688007000c0308065003e021c2d3804c8007000c20c924900ae120400f80870216000c02780851d3a11a402b84192492120400f80871c5a169c29c817302ce3a2404f8e4904e60b82027c057010e007c0278117292a567208bc0870b3a000c20c92490cc6198408f80f10df21c043cc86670cca16ec478818b054e1834a408ddb05b20fa41ff404f8006106492480570902007c043804f021705b42d340858006106492483f700ad013e027808700064a2c2d3808502ce391473285392a5a23b479089c51e29021604392f880af007c04380030832198437886630f0e015c5e2811f010a172c2e28533021650d48d48117219a0b1ca158b8a822f021c33086631b6e08943528dac810b015ca258855003e021c331866100ae2f14a2b944b00061064653811f0e021e64ace91a90b76290422c817d1092189202bc057003e021c74e8beb0589015e043800308320c24924401f90ae015c42f8117003e13f4126401f822e191c00f878d0f3215c438085bb2922122c422401f810e198c33086d30c52000c5e6817b0216512c78f8e45022e191c790801f1e2a10242a1941e803f000c233804f003e021429f8e290362474a026c30d010e2eb402680490cc2198c4ee89f713da27c4352838c847703dc240819882f72f2ca258e9c810f021c0bd86f10f6e08ea043c1170ca6021a11dc53b010d05ee1fe808682172f940014087847605ec3cd836302160d9c330866725ba021a085c35725b2042a1abc35f02f608ec1b1879b0de2236c1b5948f0f6e2c8411ecb110b962c5a11dc3630216000c20c879b2492047c24080f102f608ec1b4836702da08ba11dc6610cce0d5c1c8823d291a08ea1c8c0030832047c1ab810b02da492407883630de21e343818793059a37121abc10b00061064924864d0cc2199c1ab823b17da0d8c240811f0de21edc42d9353219e56721abc003083205ec3c3810b101a0d5c1b187e9072238b47448e8d0a7234821c8c36302f6000c20c8787021620341ab885b291e013c001866107222c6420d8b1087231fa400180352892270c7758d8b1d390d8e1fd8390858f198433382c706c50e4608582af06be045c2cf8bed10a21be438087990cc656748d485bb11e22904ad883ff245a2ada1b1c36304790d7e08580578006106402b42af8b2a2f3a143c0f9028905ee408810b82f60d7c40782af0006106438086f126462e2403a9435021612c20bdc17b101e0abc42e879b050e0da4a30948f162d0a1e1af880f10ba0efc15786a1000610643cd86f10cc6045c276810b2556120c03882870cda58845cc8b9b162e52043978d6d173d0d7e40782af10ba1e6c08b810b00c60a04219836706be43bc0be884700310d7e407879b055e045c085828108660d9c37887b710ba2f1c3f48bd506bd05ee40782af022e042c14087e907220abc085828102f61fa400186391c823b9c7578ed30a720d2466c4bd58f360dac0018be70c7239047738eaf069251b2219c00308321bc408b885d101e4aac157810b00e2120c3368075178e10cc42e880f055e045c0858bc710a22fda5e3d1a9178d0e467168bcb1d120e44741435f8e061e6c1dd835f17a92fde40782af0f360a1c381879b0d392f9e3cd836b1796511a407c00308321c0437884b5022e2f9c1fc880f000610643c687990f2619843c3962117ee09fc1cb8d2897ef1c0c378948497d718e478f4be790ba1bc48d483f915552f9629985391c812f862b5814697bf566ca0b4bd580063bec71c91111ce52f36a5194ae9797000c20c945e97930ff41b44bc7a90256725e2cdbd17392e2600e8b889783065c98d91369427284c5ef425980f61b0c12c4bad80ca018c5f54b8980c204925bec74524592d666448b588e8307ac3a0456d8ada505a5bdcce705961bd48a4823a96b318848bf8624968b357c6e18fe09637135c8f54099813216e40ca43a180ee01e41d04b078b3a0062581c6631046125c9664b01840a36a250fca7b031200b24e7ca1f139d0b3ea1482ce95ff09cc6e64afd8c6e18ec8244af99af20ddc1ba8ff084af1a5412b440b84f2102a571d1bf24d246f253cc7c70fa62b8a50fc2db14f1256697d8a1f12b12bd62b985750fca114a577d2c105360bd445f8c3495d3500c53d83b90892569251ac573009a28d2572c4b72c6a34046ee4a8b8f061e242ba42cf85222a2c1674ae38f9e348a555c7b72b391a46348866a954f295c12e4a93855a087a545d2b5228a0bd24f0d0530fd6415a4cecd590dca18c44f0899c8d93166c2cc807a8d8f1b1c3644a6b94d64ada53fc15d23c129e616f8f7e94e308246eb4a6ba58a57aa533c279228d299692e9786929f253c5a44a3d993232043708c8694732f9c6c84a1f8c6618c482649e19f8e0d2483849cfa1023e124dbd47717692676b6190a092eb)))) (q (q (ReplayFast.packedGroup 6 0x30740f0417d82fa42743179040813f210c04f428b8e560a4c2584187889e495204fc84b2a5605e430e96bf2a5621241e08187013e0e6c1458b4b07be250a145c849030e2cd204fc09f1092061c1e08943166a0f7c5a5409f8e9a211c30e8849030e2ed4b6587910f065afca95884b07822084bb180c3058610041fd8405062a176cb8581e30daa505c0bb807706d2355c88792db2bba28e404f828b18be08a459a832d16950b0e0619763176a141cb7280751b4243f436a83fd06722b9c5c085830649061eb6587830c3a5afc3a688472a5621241e0819f1042131416b9763018614b43f982c30736061c28397292dca2f7403a824f04f243f4ac786d507fa4e9419c835f0fee3d145298f8c830f1874a9596bf01865b2c3e28791108e10041fd8405062a5c2c0f186d5282e05dc03b83691aae443caee828b030e2c7c4a789748737030c8ca970d092a101403b86d485871874424952b0e9a211cb5f96cb0f061314bb180c30fe614b43e282c31bb22fec30e88492a56211cb5f96cb0f065d8c06187f30f8a13b439784fb1aae10c44c5848710160e6c34442c3903a0b0c3a947f38e1a377c5fd84fb1aae262ca0842c38fe625744bd80c30586435c145963a8ea728f469244878e465042161c65b0e5e1aac3f9895b12ba25bc4bd8487058514b626297630c3a5b2c3e296bf108e0f045a4872f0a5a31346ad87130d561fcc4ae897b0ea6435a296d6bf16921874b6587c50a5a253e388872f0f461aac3f9895d12be25ec4ca93988a5b5b2c3c7884717c91316b65878f2d7e211c1e0852d0e26253c1818b0916922bec2628d5b17cb171cbce8d44961314b44a78b0907be1874a9596bf2d961e0c5f28847166d2f961e283030e6a1c4c3d1876f19b6287c35086af1346252c3ae83df09da347496d8d9a96132ce41ef894e947b1b846c7494f908e0f049068a3d196114b6296894290df0f543bbd29d24ee48741c990c88a5b5b2cb5f894f0a5a2c24692452d908e2cdca9596cb0e6a18743c886ab1612310c688852d132a257c4a5967f2cde10c46cd84ed05b61b7a296c73b0f5232e41ea85830a5a1ddc4378d1e96131e3c2e3979d16592bee67d85c72f3a33da4a7d6cb0f8a5afc1e08afb07be2d2435593e312be26544a78711100218dc5844afb908e0f041ef8b4c878318743a68a6d2da25ce44258be502f20f042e38b9087831d34b688a6d17ca2f9c9fa8791109605e495b96bf0cae2bec2e38ae1165a0f045c64be78e9a5b444258179109229b4bb9420b97de082a5f2c849176e1d3430e93f50f224adcb5f86572e722bec59c8bb117760f0457548ef99da06ac4774bd58ea2454a046c47526a501ae046806a979f21546c64bcd8c1a36a25e5c179158d0cce19983688acb04142b28144823b318408e4bc788be371a5e2c46b02be21d226ec4dd24a52a360bc8a8c975f304ca748b950bd62d925d6c35d28292e7e9c192f297370de40a792f497330824a9f477181021dc25c5c15d08de18cca1f46f589ae132a187c2cb19ce1bd418745658aca156431143e581a60f943454b8989063052056c27301592d6608681c924f113d627a96ad0239133e2679252962f293c5764b098e6a1aac1cd93e2960b1d248bd84b122f2373a57bc2af2f352bce29a858c95e3040c1be813095cb06bc16f969a95ab1d443a5913e946309dc51844c5898a4f8a084c10926ba19f255bc48126492ace07d853902392a268cc92290622025c62b4a83878e14aa540d1ad12d2173492746f18fbe1bc24d4d2e11351296e5d78b330dc22dba4c0c98116e1250e4a18b09271e2bca4a1c84712862c12520caf310964e3c5844a31a65a2aca41fc83f13bd287e38c882892db1ccc4b64a118912062a4fac2d9170e1f2c5de49e9a1a2479c3d247858e621e123b5c7c90ed51156b5f952b08a908a61af8228801b035c25f800c938b09e4b0f49c385922c246198b5085930e447008b24858f0b1c164411f8a46094c08f4985a82e0da24c0c6e1166925f60b28d6b076d105659384151679250e57b8af30dc22bc2478cb8316562d9c3708b4091db03ac90a400380062d623a0c0030e81139600184e491b7000c642489780064eaa44ac00314611fe600187f88673000c19c48418006335a11fc003047d203e00197128fff000c67447c3800637523dbc00327151c6e001871a812b000c04a42ed80060bb23cfc003186d1e6e00195488f33000c540479380062a0a3c6c00315111e1e00188408ecf000caa0470b800627a2381c0031b29132e00184ca8e03000c50846f9800627d21f9c00307e50ba600182e88de3000c4c041ed800607b236ec0032e411a9600196de8d2f000c52d466d80065652333c0032db11996001957e8cc7000c9c24661800657c2179c00305e518fe00187c2811b000c04642d580060b521a9c00306a5188e00195008bcf000c3b345c1800650722cfc003270d161e001938c8aa3000c3ff450d800625f2084c00302111356001912a8963000c385448b80061e7a22cc7112ee910ce3e4892a883755cc5bb4409881211021fbc50d106d0e461f18c0e871b2b2c2f68b8c861b1f1c3e98b3686130c341848ad286d72594ab14363892e59821b0c3cb13ad0c261848ac30bca2b121afcd4f15b20f0c56a4357a7d2287a19fc7c90d56131431f40a7814e3d2a186c309170e) (ReplayFast.packedGroup 6 0x7b44d08949159e04b45618ac10b022aec15d8c11129a4a4c55c412d91622b4c1b18acd07a62b440f6899b217e2b3cb8c85cd0f8e0dc456587310bf22ad438c89a1129223a44d1894b0fca103c4a18abb1822202414d8ab927620ca4af2838504821a841bf92bd025a4c04a74440f86e22b2c3f285cd07a62b444588ad306c62b342fc8ab503da268c4a58a910d424af455f94e90bba4fbc46f8ac686e30d8c56683d315a207b44d08371159e1e8cb988aba86e314141b8859507a622c45698ad103da266c85f91ad081e2b1c2ee90cf157d0dc628287df11622b4c1e98ad106c62b340f6899b217e46b42e685f9156a268c4af91ed134220641b88abd104a202455c87af13322b243dc8abb2536145c2b88575155210c436e81650eea5a42282c8b115a60f4c56881ed133642fc8d68ac30bb2247a1b8c8b118d90d8e4588ad3046a17e455a83d315a207b44588ad306c62b2c55d83e3157a14144d088e506324a4c9a48ab91592216c1e38371159d14161e98ad10a0a2b14287895a8a0b2aec1e98ad111622b4c2828363159607b44cd90bf0fa60f8c41b8abd0e7a0a6c55f8769160514161b18acb116217342828c110a2623b466a450591622b4c427850515861764563436391622b4c39b87cf0e8a0f4c56881ed133642fc4d1895f0632217c56391ad0bba17342078abf092e1f141b18a8108621a843468c69048237a23e2c8b115a60f4c56881ed133642fc42f8ac7235a103c2ee8abf092e208c420829b182117e655d88b115a617e41f18abc8bf320944588ad3079a2aec1f68943095b4a4c18883bd0b3e0c3a1e9c8b115a608d41e988b118210f4e2568ab507a60a6c18890df1bda0ef2256c4ad157221446508acf15922aec4d28855159912b645882e1182107b65e1976f095a1c4456087ad03da20a22a6ca9f043108d62a6894283db2b042e48ac527fe499408a878f0f3a57cc41183bf0f8a2b240f685f9157907b61df83c3078a2ae455a823503d91f1656085c9158a12441df86690f8a2af454383c522261cac55a47c58b922b142fcc7c5076912b62e688b115a6253c56688e7178617e45619791135a25244978929135e252c388872312ce2b043d68829095a217456744ad8a3217ec55f849111622b4c31487310b9a26c44d98581254258a45e9898302a209cc23186a10c8625bc4ba84ed09e212b443c841911322ac429e49758c8e192c4f0496fa98e35243ae45f98bf2259e56285c91581256e2e38ac691cf2b244738acd129f2b042e5885f158d239e2e688e7159e2b042e5891f90ba2b1a473c8b115a62f5c56048b190862b444258bc285e31674470401b80360bc2404c01b10110d5e00d83568477006c11d416f803605ba451c01b160d096600d82588d8f006c36346c980361b22401c01b100505ee00d817a911b006c6bb488580365d3a1ccc01b0731006600d8018904f006c6fe481d803636c2405c01b14951fce00d8a7a8fcf006c679471b80361c6a281c01b0a051e6600d87988627006c189478d80361e323e2c01b11611ec600d8a0c8f2b006ca7247898036247a2d8c01b0b611e0e00d88e68edf006c53a4753803629ba3a6c01b14d11b6e00d8a608d13006c52f461d803629522edc01b14a1156600d95988a5b006c52441998036066228dc01b1489140600d8a4289f7006c51f44eb803628ea262c01b1b05125600d8a36890f006c5194457803628ba228c01b14590f0600d8a2a8737006c51443218036289a17fc01b06410bbe00d8a248407006c50e41bd8036286a016c01b005901ee00d807a832718e431b8f7280cb0bbc446406388ae123a030d3ad267d017e0e08fdc80971f9c31f40498e623782023d7190f8e26a200ec7232d6d006e00d89ff003a210c451401d809226d4025818d13c60074b0c81ff13d617144ec401d803627fc00e885513e5007602489b50096073400d89ff10a227dc4218047079e0f4400e870f08a1012e00d89ff079e0f448cc83911399012602489f3003621544ff4049833e006c4ff806100be012442b82028093006c4ff851b13721c4c1e8885113ee0f3c42b89eb0bc2114400ed3e113d9006e00d82ff1369006e0258a05003627cc00e8177009227440c689e30b8e27ac0ff96190c06181c4ee8a1113a5012602588851409011e50285cd2c3207fc4f585d313c61df4451401d8096281400d89f30e621c44030805f00c601944e687d3003a32748709403138226e42e687af18a5006e42f89eb00360f0400e877d0735007602588a28037012c502885f0782018402f801d0036011c02489b5040606f40c985131c150f0642f82ff136a27341e0860f13c617244ec43c19aaa012c502861f07da26f43d883e313a10e6e2e389e285ff012c50283ef1399012e025884913e5012e42389f71a7227c439788270096011c1cd89bd14ba1d3c17a82ff13720c0414d8c550edd0e6e42389f70f4634e44f880630eaa019436d89cd0d56012c02482452c860ddc7f9435f89ca2f62196c7332eed0c9628f88230fbe2aa2178c1131ba2064a161c2c3257a12148bd827b0fca1d24b4482f12ebe059c03d832509c657f405d8966864b0bc4baf8167257a1f943a49689090a45ec13d850100f50bc695e86f30ab2498c8fd92bd0eda1e543c492bd22f61d24b2d848d0e4613ac25882f116090b0e3a492108527)) (q (ReplayFast.packedGroup 6 0x14471b893715e5068e0448e8b1dea0a1477c863d01c2014432f865d282e38dc01883571c3600fc2a880f9021a39c404181a3050d15461ab8e1b007e505c71b803101123a2c77a82851df218f423580e108023b640288149033e506c0288de32b5621dc780826b04ca3a941768eb886af505c71b80891d163bd41428ef90c7a11ac07084011db215440a2814900ee1c3c0ed8ef10caa1034929845506ae1a8a2a8c031004e04346068e711d72069402182651ae104e67458139021a39c4262c1a302590f0632f865d028a051c07c819f050f218c45981f0850b022474584011db23bd46f1816708fa0a1c78082851b3a131470d80ef1bf60f040a285510b450f0632e853f0abe158c77e8ef11a2a2244a94428782ce0384028865f0cba09cc23683c11d4a09f403d8c1f01de386c6fd803f005e4d8c03f8151050e218a1e0c273006605446ba94171ce238dc0aac4232632536a044c4011db2196c32c80891df211f43c483c102aa3c0457f827d1d723a9423f9285282e073c71b8e1b06920b8c99b447f8066196c32c814d02a202a448b408981e6058c2008ed91dea014432f865b08d611fc68d807b1d72097c142827d00863c04752815d0066258449e890500ba21f435e80d7049237ec70d82d70112073c062447f88d6058c32e865b08fe11cc7808ef102ba258448784412b8614fc35a8efc8e1f3be477a863d01c207a40cf81db1dfa19542a18056807311ec07b80388df723048e78659094e1b346fd456588ce056a211c65f0cb20d241104267850a13120aec65b0cb21fac139846f0d75056e32e86590a6e10820abc0e10df5055613b83c082a3158c778804500a20534231954a829f038406f8ef51d9609dc3d8414d8cba196c29f85631de2118c220414b84c6099c76587891e01016632e8659084501460288e8b029e394c0aa8e3702b63b640ae8ef90296378c2b2405180a22d64729814d2bbe38da028c05100b2197473884031db2057c0ab81511df238dc7298aa3253e505c77e819f039e14fc2b18e1b1de2130c5cf44af90a214ea1ebc6eb07ae1c3c59784af2b3a12448c0925d03da0fbc5d0470f979624b416246e387de07b236fc3370e35131e39e85dd098d15de28f93ef0aee183c3c346af96c61f545d8450d8e461432346c72f2735198e29a93308b27164c5ca44e791e2139c4238b868bf3178cb1b83088b5306141ab4597a5260e421fbcb2b0b5226bc58983f7170a165c1c843f7965616a44d5886d07ee0f8c8688b4115be171c8788b788b532cac1fb88310c52461c1f185cd05ce1df45a045978bf2252c4af881f07ee2dfc2cb89690862198c56f868d0b52279c5aa466392be2dfc4b8824112962474398866316aa13bc2ee97850dbe1b8c18084c701560bd22cbc59716fd1a3638997850b2f1aac2cb45f98e4e207c3a585a9092212c414d84e68b53021427343f78b520fdc4d689490c522cac4288b8304165cec4a68b128b532e142e58b668b2f21445c143f783da178439883f68433181c10c45938b2616a42cb45938b262dda2d4c5a90109179640d848912d9170e4288b1e8b2f2ddc2c9859590a236d22c9c5a913f5004e00994a08aeb0f3454445178c020dc49f345138c3247f20c9c1931f1e18ec7ba450f8ffe127c2e1450d891a1c2a042c85707a202145b48851058a14342878d5d0ba61c3c3988aad0d5e5ec44d7894b0c6e1d62287c3cf010a4f845b6408590a2215c16285c50109143642a8b7110a2215c16288551a1d14160e7865489d714742f28814857325543f887a91621082e162820b057111366708b1e881f13b42e6804886f7118454e4363a322149424884eb0a59060e2ec873b25c246b2043c36310ae021c42593d313f5021e42f93d306f6165442b840f0f8e0d8c3d38183104a165c2c9857d171e141404387f10fda0e043558b8d0fca0fcc1b08b15129a2cb2043cb5717262e3c38888310f8e26544c7898d12be252c43690bf17d25c641df892b175e4fa40c28b8d06ae1f945968025089a0e443a984570536496404388be8a0b2e4c38887c706c61e9c2be860105862e3435587ed1a6226544c684fd091a257c4a590bf1502435c3a882db14810dee42b840f0f8e0d8c3d3857d0a0a2edc286860105862ec435587ed1a62263cb28837b167114361b1840f0f8e1e9c42b8183104a15f45b18529135a25243f887ed07021aac5d887e507e60d84590894d167114162e48362881f165442b836327a621ca1e9c5c906ff5e9c5c843718c020b0a15fc10d0059060e1b1859503064f4c5c8885710a5060e15f818306c61b8442b8b38857f0d8c15f83630dc217249e98b2c86c70d8c4258b7686c716545b987c70b2e164c2be957b165255cc1c8961708ae45549498b6916a62c4429492e1129904de0a791d1026d0b0e22782c286871bfc37b80eb0a1908d60b387b083db22c45698235007b04b42be8371159622c456983d315a217e455a81ed133626844a488e5134647b455d83e3157a4a4c55c83c7129a2b3c01e8342825b22c4569823506e22b2c09685f9156a0f4c56881ed134223944588ad315760f8c55e929315720ca41b18381150600f456443638bf22ad41e98ad103da266c4588ad306e22b2c55d83e3157a4a4c55c83c7025a268447289a323da1d0c1a1cac90cb2086c8658343158104b61e98ad11162) (q (ReplayFast.packedGroup 6 0x3be423588c512ca248c00a8005253e38dc01c8ecb01c6378c01b853f24a6283c8a793e509723b6427b826f02ba108c3aa8f011d4a1fe499540379df238dca688e70802b001494f8e37006200e476580011dea038c0288b5924724d1c8c48e8b1db23be429f863d04de11ac143893b1272231c482835b10f2108c0ae8ef100863a947808b991d71001601c8ecb00023bd40718051033e001400a8b5903aa075c7458e1b1dfa256416f967b016900560028ef9033e00e476580011dea038c0288e71002a3bf40e881db1d16386c31e967b13c9005673880011dea001477c846b033e18c400a81cf1c3613043d540159ce2005477880011dea001477c86310b9a00e47458655081a11cc77a846b033e3b2c07180510fe607dc45b91d9000e14fc929970d08aa2fca00ac0011dea001477c86310b9a11ac0cf80391d96038c028865d2b8612f42a1890f173e24cc70d8505000d001600a8e71000a022200ac19f00023bd401c8ecb0cba53ac0868d7503aa3bf4993853f1c363bc416f9529112200da002c031002a3a2c23e8167033e00e476580011dea038c0288045000a020c0408e1b1bf6339412f919f08be10f4778404581fa0054745803108fa059c0cf80011dea014432f865d01aa386c0ed8efd02ae22cc431804500863bc475c8d33087a02e468240d580723b2c0288ae4802b067c0008ef500723b2c32f865d0cb62d640e881cf1ce23bf470d8a2305be00fc0418ef1016a4c9c44480f9020a21940188e36800300e4765847b00023be400a8e8b149a2d6412f8e71025a067c0e78e1b05be035404180b1111623fc46188cd03de3ae413c827504f63b647528f0108460534a0b8e36825b193c23d927f149900560008ef9002a015e9a388ab1ce23bf40d381ec802b000477c816708f6378c00a862900ae051416a8c9280af000477c855f0c5e3bf200ac089033e015c778804500723b2c06f80011df2059c028803103e222cc487887d29fa3bf400a951b078239c425380a1810237ea00ac1670cba196c29f814d08821114780805b098607bc70d8eb904f6005202bc0011df2059c2b18920807b09bc06f804508c2007c43c8bd10a7e22642bf814901f25752000c0391d9611ec2be8057014204ec000816102ca3b641378e8b01be01446f1812d1c3600f4778804508c2007c5e885430c521bd477e403d825a386c02b8e8b08f6028409d8001081a4c7424c84d31dfa02448f58e71034e00f2096c0391d9611ec2be8057014204ec000816102ca3b641378e8b01be014401f8139029214fc00f8ef1081a4c7477e81b10259007e32e865b08c2007a0b0ce8b00f635ac0758e71098a386a09dc031005e38dc6fd816101e201ea000c0011e0211bc01c8ecb04e2067c05080571d16037c23d82351de2103498e8efd0c6604ec09e807b01d6386c01f8b8a82770144aa68e1b007e50fa000c0571d1600e47658de30276000475c81f91de2083c11a826f04d23b6475282090cea2a643cf4235808a067c06f80510cba196c43c88691172243c220853f282e361c71b420f805e0d5a0fcc40d09a212940fc400184c6000209dc19f00723b2c02b8e8b01be01446f1805b08c23bc4206931d09a2129477e863303f23ae409d81ee83f354fc34a820f082612c20f7c65f0cb608d2050c0391d96015c74580df00a2197c32d807100ea097c050819f03de3c045c48eb900021184778840d263a07e211ac2db049107be0cf825f01be014423780011d7209e476c815d122622dc0f74001833e037c028865f0cb6000470d81db03f33bf431982db049204ee46781f68003010c32f865b05ba092443e88cd10d2222c00080b08143097c03a807100ae3a2c23d80391d96197c32e8d6b0282051c94f8e71004203e429f8e37014200c476c831314323c0475c846f008604ec2a98e1b02ab020c431405788f600e476580510cbe19740b18a4d16b203d412f8e7100ae4b4c93c929f0a7e008407c8e370062028476c831314323c0475c846f008604ec70d80d50106262209dc65f0932234c77840a19c6e008432d865901423c041408b891d4a3ae41a4933705ae0b740628e1a814338dc738815d12c62204976405796b239c412f816300723b2c32f865b039e386c06a82df084a222c466891304923ae413c85b71db2057478040398cbe196c02b847b01ee00e476c80a11d16058c52685011a36097c7808eb902763be40ae896110fa0dd4125413b82c6378c0fc814505aa5452050c05700723b6409d94171c6e028477c82351aea097c13e8e7102aa3a92050c0570276505c71b80510c7214d42538dfb01b20e1c0508e71033e462209dc05700723b6423d81f91df218e409d41f981ee059c11a85011a36097c13e8f011d7211fc7524039850600e209dc05708f60a1471b853f03f20a1c2378f010a0204f409d823e850f0144579423f870238dc02b80511bc6016c2308ef1195610342688efd094a08fc7528423118222d4345849f05d2386a11fc40d09a219dc24f823e83f315f402b847b050a14fc02891d9116e0a1c02a81f8850f07a402b828701b20d5e2538dfa850b14fc07b805102c22214280807b1a363b64780825f04fa3ae4752847f1df2068e3f5846f06d60572044d4911c6d015e0448285034614fc7458ef51df218f423580e1050e4a7c0cf805717be1952143cef91d16) (ReplayFast.packedGroup 6 0x4729804100a201740228ecb04de098c13882691db23ae47808ea51026285c1ae9758808b0004729804100a2243401a805d04be002477c80531c6e05b448087b11dea011470d8c1f090a3c0447b826d1d723a94175932c808b002477c80531c6e05b448388831206243c01a80571de201140778dfb00fe54c202bc65d0cb612fc21f4053921a22740008e5300a22aca013c26f04e23b64a9c8f00802b00040d58e5280130014745890d113a000472980091c6e03ec29b95d48013196c0008e531206243c0298ef1006a24340028e8b002a39c444f888712162414463804100a2009c037816b1db20574780803d00ba09ac132826f1d4a3ae4765820904ae0b5c1758e1b03560eb400480b080a7151c415403d8cbe196402980df01b23b2c6fd93b712120a9410f8ea4804f00d4481890d000a3a2c00a93231ce1005644f80011ca60104028865f0cba02cc0d08103154214fc2a388631dfa3bc403e80830102386c6fd84df01ca03245788eb905d644c47658f0101be09c402e4005806a009c0028ef90a6e38dc0b4932328f2005473840059216234401f89071106243448180350002394c02080510cbe197401e8ef5000a033c07980e701da01747658e1b1bf6052c137826929da01fc75c8ed91d4a0a944318bad01f638da002c03d1dea05c448588d1007e240c48780350002394c32e865b008a3bc4ab3882b087e3bf429f84b9000a19146978624808b243448580011ca60104028865b0cb211dc53b825f00ba035c0718e1b1d96367468d819904fa3c0475c8ed901523a9201ec1711216234401f8903121e24140008e530cb6196407a84810c9e01ec2d38c1704be1fa429f86bb10563c04778816f182a00f201fc0011ca6196c233846508d2117477c8ef51e023bc40b880f5171205bc01ecd35006f3ae476c82611d49009e486889d0002394c01393311c6d009e481889f006a0004729804100a2378c32f865d02d24dc407c810710c639c404180811c3637ec073859f033e001409981311dfa152c1bb837d0a8a3bc476c8eb91df209e453b40158676240c44f890b118e0004729804100a2378c32f865d0cb2040c43180830102386c6fd94e70b3e0a940cf822302623a941bb835d1db100160008e530082197c32e81cd03a639c470d810302a9000600280011c6e04149b84001800a2d6473880011dda00d432f865d01fa00540e78e1b007e020c43189030a72016200ac005002a3bf40b180011dda014432d92d30a7e009c488893510563bc42b18ef908ce14dc2c686290c6247a477a402780023bb432e86591202159477c85631de2117420f4015800a058c0008eed0cb607445f0929f25a622ac7788e370a7e3be4230840929c6056a002c0011dda00d432f865d1d1600140cf80271c6e005477e81db03ae386c738803f01a6020c07e88631be9009e002819f1d1600047768de30cb60414a0b853f002a3bf42af81db03ae15b42b3856b1df2386c7388ef108ce034c041840911fe222ca5e89e529f20b5c7658eb921de188c5184015802a18bc7454015807a39c40138e37282e00dc29f80151de1009e002803d1ce2075c77e81d51c36000477680271df2119c745805102b6240445a868a807b000477680271df2119c745803d1c6e14dc0ad934b011d00f60008eed004e3be4233865d0cb61964a0b853f006e3bc42048911120200e62998420806f505c745803701be03847658ef508ea0a1201bd4170ad215bc002819f1d1601446f1865f0cb243bc19d81eb11b6170475283551db209ac45d81f6804f001474580011dda00d40288167004e546c73880371dfa076c70d803f01a6020c1e0403782ce009ca8d8e711d16505c71b814501f200a4002819f00023bb402880371de234cc25c83e51c36553477a80e1227500de02886590a720472013c0011dda197432d86590a7e158c778845d08122444480841e802b0004776845d0cb6102447f80051d1601440ea93551c350016745800500ae3be2002c005253e38dc0008eed00a2119c29b815b1202243449a889d0b1a023c29f91891ce1001694f8e3700023bb432d80051df2119c319853702b63bf4481890d121e227404795d51ce203e48c48cab0a7e10247784005804e3bd43148de302ce12048ee82d50b4d00060008ef5000a00dc00a8e8b004f18f431a8ef911563bf200ac0151ce2001494f8e3700723b2c6f1816325a649e401480270042043c01e8f01008a02d476c881d118a564444c8088807b0014969853f02c600dc94f8e37006200e476580011dea038c32e865b0cb209c4236875702a21ae477c89610c62243c77e844117c23bc201bc005253e000477a80391d96196c32c803702c64b4c93c810f007a259446280b51e0209c423687570d7102d60108027005238dc6f180451db2207413784232b223a9201ec005006e49e40878021004e00a49698163002a39c494f8e371bc6226401e8f01008a3b6440e95910113536c75240458a4613941af80c106a61f94aa1403d9132001401b92d3002a39c494f8e37006200e476580011dea038c138815125da3be201bc0391d960144745803711720e2a01bc00500023bd432e8915006e4a14455853f0ac63bf4a948ef0806f2454002929f1c6e3a2c01880011dea00e476580510cba196c77c846b006e3bc401e84410d4e3b6201bc0011dea))))) (q (q (q (ReplayFast.packedGroup 6 0x3c04990953900b900ce00695e11df100be00a8e8b1dea00047298e71020606840178e1b0106023a017c0151d1600047298e7103423bd407080051dda014401980811bf600bc456863b2a4e2884a69853f1166232401f8ef1297e494c77e84b90b5617dc1f1817e807f3bd400a8e8b00a22884459890f01c20014776800d1df211f40008e530082197432d845f178e10fc12f802709723394765947d02e60bac57c40338002394c08180410cbe1974432802f916a005474580011ca6068477a80e10ab9005677a80011ca6010432f865d002a39c408180331bf600bc06e808110c621fca974033801a3be40b880051dda11f46f180ed0f2a00cc71b812b045e08cc1f98313274900d625c84451de100ce0028eed001a3be423e8795002a39c40b884ab006a00cc3228c170b4e124c5554033800a3bb40068ef908fa3bd40008e5300a23bf40dc85ab12d600ccbbc88a91de2386c47e840d2842556425c952128fa44fc2ab856115aa1b0412885ae806b0014776847d0a7e194460b4015800a3bb40068ef908fa00047298de3002a14fc60b86451dfa152c778942124a61c8c8968767209500560008e53000a3bb4aef8e3701f600c477a80410cbe197400a896b1142229443280331de250843918035007e37ec825807f152a386a01fc0051dda003477c95df1c6e00c423e8ef50002394c02080511bc61e543b3825f1c36035c43c4035800a3bb40008e531dea003477c95df1c6e00540198ef1081a25ac45091cf114e231c32f865900b611b4780878926423b2c752821f0d9a0a949fe8dfa8067197432d80be802b067c0028eed001a3be4aef8e37006205c423e8ef50002394c02080510cb6196400a86450872169c6fd87e901ba204437980531db100560008e53038a3bf2006c0011ca60054745800d01f6040c02b8e36801b00340008e5300663bd400a8e8b001a00d40448e71007e38dc0288de30ece2a546fd84b901ba11ac31b853509e9022600081b71ca500fe01f819f08d6000472980510c6e577c73881b9036a3bf470d80891266192c00340898002394c0208de30cbe1974431859f014100fe0cf80011ca6378c018802f1c6e37ec2cf8e1b036a015a01ac00d0002394c01f80338382386a006c0151d163bd401a8e370002394c006810300ad003677a80151d1600d471b846b000a3bb40008e531bc6003470d80e7007e01b401988a5122a577c01c8e711de20204a108dfb27c20d042cf403f8002394c2a2803f1df900ce0b480051dda000472980410cbe197403688a1114a219448a8033005e00e475280b11bf5003677a8637002a3a2c01a8e3702d211ac0028eed0002394c044808f006600bc7528dfb01da02a403688a5001a02c611784731de102a600a8e8b005e37ec0008e530a7e1514546864b1df9023e06b80051dda0004729804100a2197c32e886500b2228425c84bf02663bc429f9252811300d471b808300af577c7384035800a3bb40008e53008200c407d80351dfa015c29f8547007e3bc470d847324a6137426d80d70972016403f80831bf639c49fe81cd0c6e1f0c2fd8ac680b3197c32e8d0680af0004729846b12d622a44928637050d00d60008e5301f611ac2a286310a6a477a00acef501c218f401a8e37002a14d4000951d1ca500d600a8034807f001477680011ca614fc2a394bf1de100d677a81e90afa00d432a80350c7a038423580051dda0004729805103e222cc48780391de222f425c92530c0607b201cc65d0cb6151c22040358c7a03842358b6b17de2e7453f857d000a3bb40008e531bc614fc2a38ef108e610344c5942121824c54a8387432ab619e408440058cba196400280351df2119c01c4035800a197432c80351c6e551c02b8ef509020164745817101ea01ec12f80351c6e11a422e803f1e023bc4465816f1a6a230402eced908463a9202cc0571dea000472980351c6e03ec002865d0cb2002c02c86290a7244ec02a8420801700040058e5280b3015c77a848100b23b640b98a7280b300d471b80050002394c32e86590a72108436c94a9194611a477883790a7e3c048988eb880af00d471b80050cba196429c8d0a80a73c04139945a806b001432e8659006a3c04234841e807b1aec3f48ab6806b196432e8005083e12140b6865f0cb2016c02a846508ba3bd477885011d960024745803f01ea232c03d8d3511823a94110821f06760a94156841d1bf500260008e530012002e0d081a9035a39c470d95b11df9002624280510012386c07584d3008a21f445981f70c5230ea004c16d0a023b2c24280011ca600242d88c151db2002c75c40098cbe196c0788dfb00123ae416e883f0491002634a80090a1220343354009ab5a00aca9f4005806a0004729890b120624044688887116a0014745800908b6016c02a846708ca11a422e8ef91dea3c04778803d1d96014c71b804501d603c470d8dfb0352277ca9182d705ba12e412d8eb880a7000472980410cbe197407d8d8710c6067c0d4807d0932386a022c0011ca6197c32d816d0b62305476c8cf11d7100f600484691e02119477a84671df2243444e80011ca60144280816d156638da004c0051d16240c44f890b118e000472980091df200540298e3702da011406780df01c2053c01e8ecb1dea3ae4738823b17363b62022c0531c6e00d448680091df2) (ReplayFast.packedGroup 6 0x6fc0e28fd6801b0fbc585400b8282051c291810f0e0100262428c14800f039c0b48c9d024e008419b92c1018900160b983990b4900060028eed001a0d5c0048ef9000e38dc29a800d003e002c74580f5004e00bc0008e5301f6005402080510cbe197432d86630026224c03e807f121e386c24c8035018d009e0048ef9005e000472980071c6e03ec0cf806d11422204331401f8002394c0038e3701f6002477c802f00da22840008e53000e38dc44080090cc63be2004c009000e38dc00680311d1600cc6fd80d9004e00a477880011ca60144314864103e23bf4459854b18f900260038e37001a00c4745801f0012386c0148ef10002394c02082a306de18bc77e95b10eda1dcc7388f011d96118c138804e8063007c0048e1b00523bc40198dfb000a3bb4006847b0002394c0288de30c9e2a542658e7103a61dc477e4027803e002470d80051dda003423d8de3033e002c265864f1d15007e00680091c3600a477880011ca6001c71b865d0cb612e426b8efd0a96111448c88a9038a25aa004c0291de200cc6fd80011ca6001c71b80fb002a00340028eed0082197c32e865b01a201fc435886511a2244400f84b900b21114004843f001604bc780805b1d16092c0b880f50b6e3ae200fc65d0cbe000472980071c6e03ec00a8041006637ec03f88651142222443180291de200340288031003e25aca5589df0a7e10d416b868704863ae49968ea5004e09ac765823b1db1007e00680011ca600540038e3701f600cc6fd80291de2007c77e8641033e002c2218e8a8063197432f80011ca6001c71b80fb002a01040198dfb00fe219448880d100523bc400680051dda196c02c84450012002c29f8f011d161564a8a86d11af5007e06884c3003d00a60198dfb0002394c0038e3701f6005400680051dda010432f865d081a156c77e80292a4214fc0188e1b00fe070c8e44031806e0014776840d006637ec006855b1dfa00a4a90853f0002394c018819f037223b47384037806637ec00680051dda10342ad8efd0052378c06c80db01a23a2c7658e1b093e35eca6085e68063001c71b80011ca601444b585d51142028c8e78e8b2a5e2a54738401f8082007a014c0011ca6001c71b80fb002a003402084b909a6386c068801f80fe070c02c40098cba196c231843e800f0014776800d06ae0014776800702da003423d80011ca6014432c802900123b2c11d80f70a021ec468d827d00623b647808eb91d4a232c468846306f223044538ef12996248419d853f024e03e409a4009805200147768007001a378c0048f0108c63bc498f83f28013007c003816d000a3bb4006847b0cbe196401b888f001201ec022828111963a944608a92806f007c0028eed000e05b400a800d08f6000472980410cbe1974468804501d6386c03f80091116219c07c81248013001c0148055003e003407a8e8b00123bc400580eb1c3605b4a9184c31dfa19043794029803e001c00a80051dda003423d80011ca60104028865d0cb600a4487888710fa00c476580db10ea241401b8f01008a03d40758e8b1c36002c00495231de2130c2208efd0a7e19045524037803e001c0b6800d0cb6196401e4031800e05b40028eed001a11ec0008e530cb608ec07b87b11a3609f401b4029803e001c00a800d000a3bb40008e530082014432d865912c221a406c80db1d163b2c327878919663c043f486ba803f0014776800702da003412f87b11d9609bc13882691db23c0475286770d59001e77c80331bf6001c752801f000e3a9401880051dda00047298de30cbe196c76c8029007e3c0499086770056104420683590cea3bc4245846100722a6448b8eb911a233c201fc02f00a2068c31c93711d1500a600a80051dda000472980410cbe197401480f9020e4c847388f0101025dec0ae4031800a3bb46f1801f1db209cc13782651e023b2c75c932100520bb200fc35d2899001e0028eed001a11ec003826904d63b2c76c80f71109001e0178015000a3bb4006847b0002394c02080511bc6197c32e80070c5218e43158e8b1dfa577c7388103010200c443185850b8a1a1c9858e1b033e1bd2003c02f001a00047298051003e3c0423781a31db200fc45c8939000e194c3238e8b01463bf201fc015000a3bb4006847b0002394c020805110f22abc06788851d95007e00a800d000a3bb40008e530082197c32e865b007e3b6400f8e8b01ea05a4aef85b71ce23ae408180812cea098200fc02f002a00340028eed0002394c02080511bc6002c06c801f026e3bc41bc81f91d7100fe0028eed001a11ec028816b02de16c42808e8b019e3b2c00581f10df622d2018c02f002a0014776800d08f6000472980411bc6197c32e8103006202047458865114201b40cf81b9036a3bf470d86490de900ce0028eed094e0032017c53f005d00c631c952700aa1642017c00d000a3bb40008e530a8a151c77e84cf1de100560028eed041e00360028eed1bc6196c0068ef908fa005401889ef1c6e05b41f987dd0fca168a00acef5002a3a2c070800d1df2001477680011ca6014432e805700a63bf431a802f1c6e03ec0f888b3116a22e4487889f1182248c622946f1de214fc01f402f806600ba02bc0151d16000472981ad1dfa014e00a8e8b1dea18ec0068ef90c860f5a01fc40d24a612e445e969700b6)) (q (ReplayFast.packedGroup 6 0x36d42e2957281d7218449385a9138502560fe840503fe0ff402780952ba2369a04ac943012a270c07594cd0b5102564e180950b524fa40c28861004a097412a8aa70fca1b12077c30d0fad036e36d8084809f210c1a04041ae760d02011c27504b100261fe804f0046073c202800905ea07240e881ff03f60f5c0208c7701dd01064e1877d0082369a04ac84313861df4042404f839e101400481d101d60bd44a1402b9a4e40641718f688047073c202800905ea074401180eb1285008e0fd814503fe05e40e7840500120bd44a181c903a207ec1fe818501e2270a004c3fd0011003e7c48f5106923df2004c1c903a210140fe800f265a002401188e32502097460c8a71127e00348778843059608a437240238012003c0e481d1080a07ec0fe802304ba270c1dc81850dfe0a84531814480474cb4538893f0596322a004c00f039e07240e881ff03f607f4015802300125c6c34a86931712305427195bd27de369a015c6eb01e2250a011c00f265a07240e881ff080a07ec0fe8023059629c4015825c8047003c0e781c903a207fc20281fb03fa12bc011402b8056051417381110b7900ae95e81811b4d008e996804f04f24d9c12a802b00465244405404fa65a52441b2800d12860d1416f804f04ba02546d3877d059236d204ad6e7028a0b9c0889306809f4cb4538893f1425003e0e781c903a207fc20281fb03fa003c03d8c151432093c13a804f027e5b0404a80f904a209d41de9199162e369c07b809b01b503de00690ef01ed03e609f87510fce0bec2b1856f053a125207bc345233230ac3728715075208a41558ae3169621448ac87f720f902563d09162809f073c1de81c9233207440ff840503f605e4a0b8145009e0084088800d2a6a0254423809f1092210c2d287fb0452267204ac4e702f22c5c38a82e70bb2175c07c400f839e0ef42029429039246640e881ff03f607f403c8d430806025400690ef07ae03dc00782e709ce05142ec85d7022203e69838b64801f01e46a1800f0a0e48b4abc8da6801f22fc383800e81ef505461586e5075208a410e90cc812b01e46a1804f01ee03e4430881f1b56003ea14874b02161f942238095001e121c2b840f9809e07ac03c859929225e6c3638cca81ef01e43618b7c809f013c4c240efad8203bc4a140f59b6a174c60440f1a35e03be04f80ef01e2265c37f83b901e6174459383df167903ce5a183df165903c60a2818509cd03be2eb85cf16ad03b63b78bdd112d037e300844f06e25b9c271857326fa195201ac03508064a64aef89d6806b217c424803501be0062072c395072601ea01ad1370ee600d441380e5006a01c42ef934081cb217c37f8825052a0ce4150829f090e1c242d48e052532037c0728b59039a03d42b98449081a5312075c6cb1f020b6c7c340e585420a7c24387090b52381401a82ff2682209a01ac39500690386150802c806b01d419789d706ce04843b48765104a00d43b6877301fe4fa411c92a90c3a0a8428740df865e037c1b4817306da09fc41340df82da216c55b40db84f209d41b340d982da006206bc213049903569e985fb092e208c39193ff24ca468c46e84fd096657cc0458115085a161c3a6912d0532527a04ac29d012a0bcc17d40d3838a071c0df8f5281a34fa45bd40cf85ea571c17b40c780e22712060c0c110a2217429d40c1852a0ee405f80ed052a544c06382270182324429d40c1817e022c14a81ff018245ac00d83b48183124406040c7817e03b414a951301164fa4935926f265e1e2c3ce833707364524016842b091e54ec347876312ed030687295f30a5902fe14a82d081731fdc5d28bb4816b11344db40a79e9632f47a481ad014d02ce9f48c20816313ec31f40ad854e078c0f640a99522250a051c5f905cd020e35095e5167502068d68b3280db113c16195b6801b00340368b0d010202145904081801a2c542e48b1080db020c602400d81522c440368083001a2c8a036cb2110ae02040418b2307ae02a48678b130bb2028c2c197b116321c843de93e1079e2c341f1808316460f5c2ec9719135a252449785832f622c643e38b1105721684023969904e601b2051cb1f0146214459040a381462c7a054c0a9164202b442b83d6815b02a459085c301522c8458780ad10aa020c5918833135e252c58e965519422c62056c083115e2c8a054c23d10be020c5918b0f0e7a26fc58e8711047a4f4c58987d10bde45844d68929125e25240518b1f0f4642cc58881290a5e14644c1858125422f4cb148b1923761c8c054853d023603ec44c889b015a23e427880490b5a0c1c1f183c88153106429c8a970c9a191c7e740a390ba08f2041cb111086212c0418b208143171c1eb400d8b922c5400681ed128a22ba047c5cb011321741eb40838b960f5a040c855163901fe42583d680fb36ccb418b6880db03ec9bb406b8a4a105a02ec8230aed016e3ce836280b328544074057a532181202ac7a90699014e336806a80a31c1c1a1404f8f2e1d02007c073001d011624683a480831864574403f879a29aa01ec1bd0f1900e60108696806f20943db40358f360ce2019cb2516720f1456b4031964a2c2c1e18b38805f5dfc5de402796b2009a014d26f21c24e7400d4027876e0cdc93c401fa53e0ccc93c4015980637fcb084013802640040db90208027) (q (ReplayFast.packedGroup 6 0x1c340db89952bca05120dbc95f129659fc86b8241060201a2054c1ed0f8e1cc40a685ed106e26bc4af894b2cfe090405481b59286060e1f6814481531d442ba806902de1eea030c03302721aac3e38731015204ec36d814d028a01841f6800d12860e143f793c92c1e17342f4843104821aa409940a9806604e4355873112e6060c09983d7128a181c0a688f309d626bc193895f12964adc3fa80a90295057e3d4800d00c320c40a2859702f500ce1f1814480230e8c38887310f8e0f8c3f48755138e272c59986ab036a004466d83bf006200cc04d886f128e2cc2008c7a3129259e41c087c70d5620040af873112ba59bc230967f04ca0f9c1f187e910621d5418080112456038c03083e9077e101c0f681ff009d06d638887310f460f8c1f389430d56196c40c897b134226b486b845910525c6418084ed07d20e9c2e681ed0dda5c3425d8b2680230c1418381b508b21e8c3e387310e2625744a4967f2cde2004b3c846102be2f1454e886911a20f1c487824721661dac0089528836b1e8c3e3873112f625e44ae894910da59bc400967921a20dea0d8c62917e204c20d7cae10296172456e41ad8efe1dec86241ab87d607b20d3c1a703535a345de41a790962e740a785cb16e503b63a5847122a602f407641a3832e465a0d0c197254906660d79032812b0254805809503763db20cbc84b0f1e20e4932815a800b0bf46dc91ff000906560669223230901c603883152cf905fe245942524ae1a02085c85d02b9037e08580de809b184c02640cd8536033202ec1971782041c1b04047872e0fe402e4015808e0052019c047006505f602386ae80fb011c03e4031808e00c20bdc047180505e6023822882e7011c1604171808e1a720b7c047094505ae02383fe82d3011c4224163808e21320b0c04719dd0576023947a82b7011cace4157808e4bf20aac0471ad1054602389f8829f011c5dd414d808e2e4a0a5c04715d505160238b388277011c5c24139808e2d3a09bc04716e904d60238bb08267011c5b14131808e2eda097c04713f904b60238bbe8253011c1ee4121808e2ea2087d03720f218f483d40f7864224fc0bd918509361274067c3370059017641188071022100c423885d073e04a436e805d01ee006202ec8070252048442e88470ffa1894378805d021e2f8c378801b0925017640888070ffa1004423885d024204a4312851f00ba1bc41ce93e92e8e4e7417783b3148e295c86180cf096e56c442c82ba819f033c15d41298242217442384031022183c00c412190ba211c20188110242574400c4121873e2174423840310461ff440388110dba4c0400c410f904614944ab40e982420a9c163819f021e03a40f5811700161f8ca95806f1b9220f2090c129036606fc806410f808e10dc153819f0b3e0b1c096810f108e282c61880cb024208a2087c437054e067c2cf810f025b011c8cc822906220c3a087c19f057503a6153819f021e03a4095c67101ad043e0cf82c7080e48dc08783b701ad04a681081a520a10486a95811702924f94438802107b6101a08fcd0325aa101a08ec3d70c7607b40d5899281b305a406c411b808e0842036c06d06e245ec95e813d0caa09ec2814111832a01dc6dd410b8a2e45ec2278601023d04260238c7b16f10416023853a80b3125c2fd8058820713cc358875882034aec59840ff84fa4cba07dcb65176610ec5c340f9a4ba0bc207bc60b2d4101662df85bb0a4e0162070c93f01c2461207ac7cf133247e48ce40f38c2a17d2078c10126c103be3e486ab0d1903b6bad93bf04a6295a075c3cd07790186388806080bf13fc02f8f6a81b71d3c8a94095835e06947b44085810a071c0d98f6c810b3e1c0d7904280a719849e1871a809f011c430404d8e92125c44b89e700a6112c4014047809e011c4a1804d079e0214417818d17e9013642a80471286013402787c710a2215c1eb8095043a2d2cae483d907fa0fec56c83030e26036c367840f02f9036e102859c812b0f9c0274047ae9a013cab9804f106221546c680db07b2293c1df8727009a5cec006885707ae2fbc04a97a70922011c2e685d91ac6139a023d719008e26b44d586ab129223d44a68b2516660cac147874b075e05dc34440db809e20c45e7804f2ae60134b9d800d10ae0254bd3973f2b924f842e6821d2f4a13e204ac5c507ad01065d780410bc5013e42183d10b2901364288843177a214459b86e3009e5744026404f90a20c3459b881910aa2ed442b8b9d17065e5c4d6973b163e2dcc28c8017174e328417c404d90a22e444288857173a17145b9404183fe00ae043865480471a7c011860f009e07fc1eb802b01b603b2015c1ff009e21843aa802303a6073430c860f0082003420183fd080a07ec0fe8095104a16a49f4818509d24b5c49883b7077236bc01285212812250c3c587910dfe01eca828a6304be08348ab83451a9a273c026802a812b0f5c4bf8c030f5e270c60183bd162e08a438c80ef1951008e02781ff00820f5c00683fd001210140fd81fd012a03ac078886109d21c744bf8c030f5e008c58b82290e3203bc6da4023abce5d845ed822b004503c60ff83fd009e0f5c06d940501db36d4ab985c506fd03ae1eb806d22aa03b428397632dca09d40f38b1701ea1c5204ac1ff07fa013c1eb8943012a574407580db01e6) (ReplayFast.packedGroup 6 0x23447041a98f3a148c28f926f2cc9058e42587e32a56058c41e4169890e0c6c18e845114ee47fc15f857a82c7133467340c5818a058c4cb86fd0dde212404f81e32d8251f4425883482c705ac052c1972461018e3ce926b017e101c05283a1007e018c00d40a3814600940abca6d2f0d0496b5a8b9681470094532816a804b10040d4802502d604944eb800d111a16a40f8831124521e2c193816302b606bc0b4885d2c6e028ca8287d90b26089441b89ab10da4344098814f02ae272409041a9804a05ac44689430b26066e1f681639652162c0a24125830a07c4b8f81252bfe49ac3da4025880a07d41eb80870c0619549e98025292207242b981e50f7e519c08384d3298244dc0cd402583ea0f5c0438603080a195461285db03e207d41eb8087080a180c32a8c250a024f4c42e830104ee09f418d831519fa270c00681a927d216a40c280250a4206bca0981632b82123c2c980b903720f1c6b74163837a00944a18431081a295c25a81630e1a0cfc2c98391166907d631481f3aba2056a0f8c85b10920fec0f88319128607cc0fa813d05fe276c2d4803107ce36d20fac85f03e207cc202831906460c7c28996dd0c1e056a0f9c85f07f6212442d8405114507c642483190575029e67c8f59068e029a0b6c16d14ed00561d1801483df0cbc1b341e79c0a50b2074c02302d5031607481ec8013002407392790043008406241c383aa070a0edc1ed14060fbc4e540c9941603220ebd0b3166d003e0078c1b206a557489c81f2839b101406081cd21c103de0c680f683a70fbc0a241d18d9236920e7c3c5199d02ee18b80bb17a9072630181e0838702448c541b187de2b5a0b5c04d09cd0586423807f80fe00c41f481ec811f21741eb885b036101fe68c810b17790136026807f1b6a013403f810a809b0134027c161028901360b0804d011e2ca2026c03116b605ac02781c307ae0134148807f0b8e2254605404f838601fc02741c3809a00c41f481ed2ec60f8c3e8807f10be08946c6817b05f22c9c38881c30f461d6a0dcc13100c301840a7404d80fe05ec0dc80312ade01fc0e48b17006201fc0dc804d07ce5bd41f18943133642fc0e797911b19073e8b085f103da58dc59341c990be01320dcc04d10ba01fc6da41838f461eb45b9404d809a05aa0b0c3e3006101360b080310272013403f815d078a287c4cd90bf07ae0f8cbcb8b3482c305840b5c03100fe00ce019812c82c300c43d6956f00fe057209cc3d7013701640a5404d8062013403f809b10b62ef204dc3e310b62cda026c3d700fe00c40bd8b17002a1e8c38c8a1f133605745ad8319217e1e8c3e585d907c6171c3eb83e9235a2cb459381ed1666208c5ee804c80ff01fc04d81390289057e31481048273319404dc09b03da0f84018409b9092212c1eb809b013e04e45af88470e222d843d187cb0b06057c41489a112921fb43558b5d16a61d1c0fa4139908e00c409c8981176904e604d813902c2212c1eb85cb2ad62dca0b0c84b07ae172c5b7413991c6185442583d70136172c5b4884b07ae171c04dc09f109604cc4238849013604d4471861502b5026e098843b0e720f5c2eb814f0b061de202cc5cb15b900c60b083d710ba0584018807f16a100c60b5816107ae06e459e860709fa07245a38723006207fc32a8087043233fc8254031969a060c3048b4b0062003404d81c9168e2cfc0dc8b3d077e05841eb813900b21dda0e4c669167e05ac0b083d703722cf427e86070272172410c8b4303fe57ccb19865483732d343e38183027205841eb81c92df1060e0b5816107ae060c59e9637013e270a0c1c16107ae5be409c8b4d0f4605841eb8be91336212c85f8b5122c206e4273416b82722d343d1816107ae18245a5816b167a070c5f4899b217e060c27391610755060e09c860916962d343d1816107ae05ac0e18be9133642fc59e81ed27a62d0c2f58d47075505ae09c816b09ce060c0b093d307ad05ae3048b4b18b62d443988b4d0f8e04e438881ed0f4605841eb97a10be2269c1df8031001a026c2508b47167e0354ba241618c5205aa0afc1c307ae0fd41e28161039e057c248958303860f5c0e7841502be199c24888210f4600c400687e909ce082c2e5854924962db452d92770e8e1f84929828b24a1073e05081c383862cf459287cd07560726018800d01361c440f583bf191a2d0c9e984e722c226b42508949168e1c8c59f962915365a620e1c3c502c2212c0e187e91b6a106c00897a7222a270a0e1c5c90835058656b86e115b9057ebd38b6880630cec0bc815f078600c45a48161167a2cfc0b580598e921cac2e48b430f3201620b0c33b02f21cac0af83c318b6058410e83f507ae06e427391610bde26b41858949168e2cfcb1483472d3106e69e98183991a2d0a0afc13901df051437081368153171409b40318676057c19d8685015201840b081790f52583c1208a5d1286091401840a98d561ea41e180a910960f5c0c19679132a252c6758b3d0b8e46dc5a140a987861c4419d81790f5205840af960f01de0b6c1808943052202a20c1c33b02bf0e1401840a98d56583cb3c92f70482265417b895f12961d442198b3c80c304d4355815f006604e403081ed0306250c94980a9001a04cc2f992f7070a0512054c0330272018405484970d564a4c3a8870b001a)))) (q (q (ReplayFast.packedGroup 6 0x239432a96a7014600c4074817b080e0e0433f8217059612a40b580e902f61ebc05180310656101c1c0867f042e029c09f80b103c60b2c5ed947c816b00c414785e5181502c60bd803102ee59940e782cb162d029e0f0829305a6045457a409f809a05ac30183d7014600ca026c179001a00c41e1816b02f6013403140338c5202c4019806301d2211c04f8407014e0e84bac8064806700c4019803101720f8c05a8a7c817305acae88ca8816b57440b540b182d6186c3078077806200cc65485c70f81016e9e9816a806b00d4052929300ee012c60c805b045a0852057c10115ad002e3aa800a809b1d540624035806a0132052c1f10099000e001804c81331d5434840978eaa4d4a04ac75517f102364ea804c81171c0c02640858eaa368a03cc69b009901de9a4804c80e31a94026406b8eaa5042034c7630099019e38f804c80cb1d5428a40639092013202ec85f0099014e424800b80a6002c4a1405380a6466494981a1108e5e1c0c88063231a0172031ca0b01e50176949805327d2055c08f829b0e9e46640cb97872dd201c411b9229032200a4b75914f03422f3419b8099109607b41eb879d01b6504c0f3813900ca37ac0c988ef056218dc0cc40538342212c42392930e9e055c02683fb07fa2c041fc83cd058a036c034800d282a014c04b95b100ba070c964811d020e359431b8afd14fa0ddc7f4405d834256c400681972dd25bac0c780f300de050c093811d1aca18dc2778afd1fd20ddc59340539096211c0ab81ed009a2c041fe978718ee02d4105820680530cd4067400b8016212c16b819707f6211c202840127d2028c02e802900a6569c03391b70322063c101802d0a4a079c035883d11c61bfc1da80ff0da600341eb806301724a7c8ee8373021d01ae00583fb27d2014c0338203031e06440168525236e212c0f380a305ae569c2028bcd03da0f5c0c983eb015e2c9a029c00b07f6028c20282d721c20edc1dc87b5066e1bfc0a0805303d9019e014800b07f61004051805d27d245ac0338295256e006c045930480cf002c1fd80a305ae569c01493e9080a211c3da8bf92b9a019c54281412c9e018a033c00b07f6028c16b95a700524fa42028847032e0cdc08683b50dfe2a1434c806383da02e426c402980160fec42580292e8e056a014c00b07f61004051805d080a211c42582d7032e019c5fc92b721c21e2c014806329c202345478da9014900a695b878b0e4a438414a807900ee4fa44238825236e0644101802909aa02c421487472a76320c035406780160fec42384010146017404293e91096019c8db819104060a5c0168095229220ec6e0409580160fec9f48191005a1004051805d2b5202541da878b2a0902c625886830cfa1d1c3358266812b1bdcb5b4085a7d243841db83b900ae573c3c586f7132219f2033c00b07f64fa420080a300ba1014423819722d64c6c1da878b00c6538441e88e308a61bbc4c886d70cfa36a494895cf08a25c7c0ba4063a6360ed43c593e9107600f202ec19703463274058805c80a720941dc85ff0dee1992005c04d00c6014c0058303109604e2029c3fd256e054c87080c1066e20ec02940638016018c0428067012a013418181ab15ad029647082c4812b4adc1e6808d229d02160ab804d0016018c181884b104a021420387870f1625f2042c3cd0271019e026800b03460c0c42580c90271018e0ce804d0016019c2ff819f0606021403183eb15ad018e0cb883d0dde238ca708847256e0f340468062810b212c41d8139256e0cd436f4067833e0134005830310960b5c0cb8067010a438409c4085a44618449648113256e06ba033c19f058e5384911400b90960b5c0ce819f00160214033858f168a488c30b8da90195019e0cf884b05ae0ff4201806701ce30c2033c19f24fe0b5c9f48255105a273c04a80672bbe275c006406786760d1cb698066812b3fd40e08f82810b06740cf884b010a0ff493f840303464fa406080a5046e5b4c1a2800c810b002c0ce819f05ae065c69587612752488a005c19d033e0b5c0138095033e002c0424095833a067c013884b05ae22ac0058095231235aca9586eb0ce61b3a065c3d716361b3a013c3fd004d002e010952b032a032c3c5806f001500860a3814900de0082064c84710961bac04f82d7256e0f348708153066a03140c4840710e236a4064840b0742145415e419d82ae07b2054c0a9029905a618181ae818f0a0c06340d1a4d60342033ccaf00cd059e07b8a58823f209408f41638c52056a0a9c3cd039901ae24d806a82635b044a140c580460312026c04d16e103e60f580230c1e208cb85876f13ce0cc42e0407d866e1f7c28f860b140243945238152809b01f40268bb907de2cd206ac0d50a9901f642580f8809b03e409885c900fa07b4b0b804d2d09047e1e684ac81f32e8c09840c58c36023205ad14f23124b02053c84b0dd6029c31d862d20a1029e826862f21590236062816301161f8ca958cc5108e20f43a786fd0dfe238c4258821011a047c9459275016a4fa489b83b503a21e2c2038793121205a49b5971502ce029c0f640b5908e212c04692752a56374c16280f9018a058c3f181a90116238c05a819d1aa6043438240b5908e212c04692752a56374c3f18554814f330c05380b4811b212c062952b02c6211c16281a92d72) (q (ReplayFast.packedGroup 6 0x5cc0ad95d117e900ce000815b21e20134177402b80360004015815b21a643c4026402b80360f5c000800b02360efc00681730e6200ac0a58033029a174c01b8135257a1a8435f8121028a1ecc4dd89af230d00de1eb80010016046c019814d0ba61f3c8d689ad028a196c0a6800d0652281c09b4033801a0004ae8884f03da04d42f080f5024201f4192402b803600a600683c70271006e000800d10ba006c9e9803f078e06ba010c00d078e0efc00080210002002c42e8139004b00a40128153080e204400c4029809a01ac1778620804300fc56e85c915c222340d881ec80370004005885d007e05cc3988819001a053c030814b0f8e1ea4010813b0036048432c8a0904361e944d78953102e254441b833d0a8221ea010c001001605cc0a583bf001a0084013c121134a0512010c0010022250c9f4805707e207b40c281890ea5006e000885d007e002c0b98061029e0efc006800127d2015c0bb801b029a001c0c8818f0c8e1d3200dc7a90f8e206428e86e703165c5c4c686e9135a261c09b833d2c510046000922923321d2c9f4878b022600f2007c85d02d6006c1fd8bd51096001c2f1816b03c6079414d803f033e18a436a941700de05949db801124524a4c1fd800d05f60bd48a2800e80230ec400d40098012181c008400982d60a6c0f68011001246148a785fe80230084008805c804305ac14d8021230a0ee40ee878b0f2200dc03a83fb15dd00862e6816b109627d414d803f0c8e0174949816f001a006c1df83fb05f622fc17a872d269e58d426e8241282a025c9db809f00de026441b8123177a04b407d808520ee1e047e6401b8536028c9f482fb05ea299c203401382de2e540a68b910f0a2b82008c5cd02d6002c31381670b720644323864302d64a4c14d9467002602cc0088401018e2162009c16b252600340f6800b13ea0a6c01f83bf07f60bec45f82f50e5a4d3c1208097276e027c0378099106e4afc04284d8802348a4203801b23120c540928317084e05d403d400982d600fc323848d001202ec1a593b72c9500260b5803f1286007c0f6805d0c8e0044004810d29be0a24088401180ba191cad48095008900260b4858e800f016cb0b805b000e06440c780092be600a2004c00907fa146c1da4009a7a6007c00480112612001c476921500e6499400e842f096d004600993fe801300840f6801100110086008801303bd00460089189000d007e2fd80d52ce6004e0c6805a8023585c0b54009806601da003c00703da06fc010806b0ca6212c0098405253e004400381ed0376100c0048f871f22038c7c48f5104de03f429a81db29e5002600481ec802707b400f808d0025007e01081ed00be039c00383bf0ce20ea40184011804201ac0f686510cde01ac0108651000e07b442581bb1f26002600480d6800f00840f6801f00be0044003807f005601aa008c011003e01fc035884b00421944032840306122ebc9728a8b0ae6112401c80e117920002008c1ed003e017c035884b004208040f480110255007e010801f004e000200fc021011a100c00f408d87fa0082004c0090536023203fc02107fa3354035800127a6008410081ed022e37c402f40659042209403f402180420a9c0f6402180424a7c032402b90ba024a010c021005601ac42e93d30127212c034c17b00a30f4c20d402b80ca00ac010806b030207b4425885d007e014419b832f0dae050491b800d09a601d45d79257206a0694615405180d6217401f80690ad215bc24c863f012605c41dd402b804200ac035402180ca008403592850ca9008601080010b6a01449638064804301940b592930041029e0b0811a80d74ffc0ad40698dae4614028c6ff0e12033414d805109c1017e069805e809b01a40538071007e20940359023009a01a4053809100e200fc95b84070052011c8b5406b80d2029c95b832f2da601aa053c3112b4d01ae038803f080e011c1ce8c4b01a101a602980eb00160aea029c08f007f01a403893e9256e4384029926b052a054c012803f0b5221c420380bf2a2609fc035408d96b25b3493c406b866e1e743c8878b00e249ac14a88250e561c6c166932f091e10ac0bf868f08f201ac02e406980a6047c15d403f80a601c4935882502a600942d48185256e4fa4203878b0f221e7408d8067011a00fc118842b02fe01a438d409f935e26ac4af886d1ac205f204bcb83027630a45c3407187aa01c203bc8eb1b7d01c61e6800080cb0b1c0f081ec809b072c3b3830e806707140d981c71ea900461fe901280030044425800100fd00460ad800103da035c92e816a800305ac01880330002183c301807707ad00060b58031000204a40748033009a250c0388011055e21741eb8065012e11d424190eb07f24e5204bc8e107ad019642e83112ec6238404b8065016e0b3a008c16b000203a400683bf025200c40198071009a250c14883112ec605ec4bf873302364f4c04386550a1613b428880a71ada04f403d8729010a004417c4071809a250c02e817b006202840388b2d07c62e52026c2d7138500ce425813107ae497401983df18c500ce1ef81448003027c026800100620034195816b014603a401983d727a6212c42e805d02f61ebc6b087111336101c1d080b1162e073c05a81771386581c4bf40b182d6212c07493d3010e05ec02e8d611342) (ReplayFast.packedGroup 6 0x5e24b8001001600540f6816b000e0fc40458942802b00040b58009007e003c1eb801515be005c1e3800d1a5a042200bc00102d6002401f801515be1c645c187a3000e029400582d9001e0f5c41887d716aa25148aa82e72e0e250a00ac00102d6001c0528009007e002c00783d7002a00ec8b0873f12864a4c8aa800d0bfa2d8456d90d113422c9c4a48716802b26ac436800102d6003c1eb801121a2003469681628023003c000816b001200fc09c40018022005c00086db000e01740ad4001802e002c41880070002023c01887c1003a4f4c00a8b1707ae2d6c38c80f912fe1cf42ee83e303ad00763078001000e0294033807124ce1e0a00bc007002e006e02e83d6802f3194371800a8027001c029400b800e018c0054011800e0174050400f800e0172005c00700ba0572004c08f000f001c005816b00121834bc34009800e5e1c003800b1ac605aa003c009000e003c170816a8013001c007816b1a5a056c007801102d6001c949894324d62bb41818735193a06241e5818527d2028c004871110ba07fc5de89f5080e4d043d18381072a4e6c2ed874d005d0046007816b000e4a4c4a18d2d0335003e008885d001e4f4c0288008801f003c00880070c06008c04386550796202405191370b521e3c20387091c0a1444072401183e6003e00381eb001e0044053832f0de2056a008c85d001f001c00782e10061003e1d1811b27a601a2004c0090062003c096884701de053a007c04f0013002c09681b52526001e0008007001218a41e68032801300040038089007d001e0048943001e0fb456b80010016004c08d8629001e00244a18735001a006c0088d61134225244d1894b11b223543d7816f056a0c0c1468a9105660adc0d3875d04da03743e390b30d6e13b41f885cd000e07b425c81ff0caa15f43f88389123633d402182e4802700244a1800d003600446b0899b217e003c1f6885d07ae5e5c1f883f703da5744631400f8012250c39a800d003600446b089a3129605bc000800b15da0c0c3ae84ed11aa0adc04e88d7175600742c940078b9a001c020400980220004005800f002e046c004961718e90026000800b001e00345768011002e2ef44f48bab0236006c6b089a11292268c0b78021003e1c8c009800727a6059c248864b133e0022009c0010016004c006401f82de00346b089a313422524000800b177a008400f8013802617245bb40218002002c00685cd000e2ebc1848751036e2ecc04192bc802f0004005810b001f1cc4006801b002235844d089491346252c3d7816f0002002c00b87e90f8e42cc08d85cd000e003c0108baf03fe5d0c355838e8043002c3f4811b0b9a001c3a88657036e0e32007c5cd000e35844d089491346252c3d7800b0042009418481ff0186003a012d2bd0fb6037a010c5cd000e002c2f18baf0046021cba186550d4213b42bc80ec802f0004398829b001a006c0088d61133642fc4d1894b123a47b40b78017004207b4bd083ef16562cdc42e83d70bc2009459384ef19d60cb4350830111f6132445f4025a57a061c35080ae8043004400b800d003635844cd90bf000200841eb979707ee1b6c0ad402190ba07fcb0b830d17224674b8b85290b9a2e0c0368b60802f003400d8d61133642fc000801710ba2cdc53c83ef03da585c32b8b910a522d8200bc00100160f5cbcb83f7002e07b436d86571b4e46b48c38b32802f17841f78080802300340a58017029e009c0068017029e0004005812d00c205bc01086a1004a0a6c00883fb117e4e040a295e5132a0fbc4a581ed2eea11c405e84ed0e990086000800b025a06d40068017029e1ea4000800b023618a4096806102961cc40a8812f02de006c14d801107fa0fec1fc8145117e4dfc194838529ce505401089af135a252c472894900aa0d3c4a695e504da04640ac83ef08de25bc402858880435c641f785cd03da001c8aa80ed02a9005e000800b025a21741eb8021002e05148c383ef0ba607b436d814c802f0004005812d004221741eb87311032052c097816f003600344d789ad23da252c472802b02421ecc10d92bb0206266486586b30d4204d495e814502660ca43e98017065a14ac1a88307070614c4078402b935e252c012800110ba0f5c0b7802b0d425e14286813280571ee400080250042217401593e9006e19ecb47403787ae5e6c2cd859908ae057c203402b87f22bda012c001001606d409640218002002c096885d07ae052c00d800d02765e5c4d788d5129600844a1854f05662a4409082170d425a3a010c001001604b442e81d30276002c0f6802107f60ff48aa80f707ae04cc277812d02765e5c4d7891d029a187c244818b098e05dc05580ac80430a6c005812d2332028cb4e81770055006e000800b077e006c0128173004204ec0da9199028a05dc1f781ed01460634015d155029a28440994025800200fc42e8001007e006c1df800b0049006e1df80010016209400d811b0fbe00ac01b8943053646649f4803901d6047c188830f152a02440ec81d5016e544c2038a3504fe1b2201cc3bf000200dc4a1919902ee00ac00d83d7001600340b98039078e016201cc731103205bc1eb83bf029604cc0a285dd09de1f4c8c3804913560c0415489410072053424481ad0b6500e6005811b008e041420340378036000400583bf0066))) (q (ReplayFast.packedGroup 3 0x32002c007014a0004001812d106600ec099873f22aa250a001c00700c50006007815b000e006c00483bf002a00040b5800b1062001c31480a5000a0044033829500060302008c007011e0054314800524fe00040038009077e05ac00588310806004401a81ef27d208e2008c6290051001600380090022023c0058629077e00040b58831000a026c1e3800d006a0d840f7912f003203643af82fd1b421be40b68079009500160038009011e0efc000816b27d24e74ba3802d093614940058629000220c4002801880230004009816a801300040058011001e0f5c00482d90e32005c0c1800b002a07b43eb83ef164d) (q (ReplayFast.packedGroup 1 0x74c0f64005800600040bd800700ba001c0008005011e053a002c00107ae001409d86db015100160008003025a05141eb8583000a26b44a4894d0b2e) (ReplayFast.packedGroup 0 0x4001812d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36482 : (runProg 6 (evenMask 217) (s36482,get4 s36482 0) p36482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h31 h46 h64 h78 h91 h96 h102 h106 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36482 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3087,Z7254,(R u1 Z4 1)⟩,⟨(R u96 Z804 96),(R (R Z4046 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z4976,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2432,Z6002,Z2432,Z2432⟩⟩,⟨⟨(R u1 Z180 1),Z3373,Z7568,(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),(R Z4562 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R Z5220 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2610,Z6286,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z396 1),Z3621,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R (R Z4779 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u102 Z2060 102),(R Z5462 u91 91),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u117 Z2747 117),Z6561,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z623 u14 14),Z3831,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1394,(R (R Z4872 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2245,(R Z5767 u106 106),Z2245,Z2245⟩,⟨(R u57 Z2929 57),Z6968,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u117 Z3142 117) 121),Z7359,(R u65 Z28 65)⟩,⟨Z888,(R Z4193 u91 91),Z888,Z888⟩,⟨Z1736,Z5042,Z1736,Z1736⟩,⟨Z2450,Z6074,Z2450,Z2450⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3424,Z7692,(R (R Z250 u14 14) u38 38)⟩,⟨(R u117 Z1069 117),Z4678,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1954 102),Z5292,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2666,Z6354,Z2666,Z2666⟩⟩,⟨⟨Z469,Z3691,Z469,Z469⟩,⟨(R u96 Z1226 96),(R (R Z4797 u14 14) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2123 121),(R Z5498 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2784 117),Z6702,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z706,Z3876,Z706,Z706⟩,⟨(R Z1444 u91 91),(R (R Z4888 u14 14) u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2291 u106 106),Z5812,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z2946,Z7068,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u128 Z3292 128),Z7429,(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,Z4259,Z917,Z917⟩,⟨Z1789,(R Z5088 u91 91),Z1789,Z1789⟩,⟨Z2485,Z6150,Z2485,Z2485⟩⟩,⟨⟨Z323,Z3489,Z323,Z323⟩,⟨Z1114,(R (R (R Z4741 u14 14) u78 78) u106 106),Z1114,Z1114⟩,⟨Z1986,Z5333,Z1986,Z1986⟩,⟨Z2696,Z6426,Z2696,Z2696⟩⟩,⟨⟨(R Z540 u91 91),Z3735,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1291,(R (R Z4817 u14 14) u78 78),Z1291,Z1291⟩,⟨Z2190,Z5558,Z2190,Z2190⟩,⟨(R u117 Z2833 117),Z6843,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u31 Z722 31),(R (R Z3986 u14 14) u78 78),(R u31 Z722 31),(R u31 Z722 31)⟩,⟨Z1505,Z4905,Z1505,Z1505⟩,⟨(R Z2346 u110 110),Z5845,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z2981 121),Z7126,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u128 Z3311 128),Z7502,(R u68 Z161 68)⟩,⟨(R u4 Z973 4),(R Z4338 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z5182,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6215,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3548,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u31 Z1138 31),(R (R Z4760 u14 14) u78 78),(R u31 Z1138 31),(R u31 Z1138 31)⟩,⟨Z2024,Z5403,Z2024,Z2024⟩,⟨(R u53 Z2722 53),Z6506,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3793,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1330,(R (R Z4856 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2223,(R Z5708 u106 106),Z2223,Z2223⟩,⟨(R Z2885 u64 64),Z6914,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4019 u14 14) u78 78),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u31 Z1565 31),Z4950,(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨Z2411,Z5907,Z2411,Z2411⟩,⟨(R u121 Z3036 121),Z7190,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3092,Z7290,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4058,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5009,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2437,Z6022,Z2437,Z2437⟩⟩,⟨⟨(R u65 Z202 65),Z3384,Z7586,(R u65 Z202 65)⟩,⟨Z1018,(R Z4581 u106 106),Z1018,Z1018⟩,⟨(R u53 Z1885 53),Z5234,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2634,Z6306,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z421 65),Z3637,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R (R Z4783 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2066,(R (R Z5466 u91 91) u106 106),Z2066,Z2066⟩,⟨(R u117 Z2751 117),Z6610,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z639,Z3839,Z639,Z639⟩,⟨Z1410,(R (R Z4876 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2256,(R Z5774 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2933 121),Z6989,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3180 u64 64),Z7395,(R u65 Z32 65)⟩,⟨Z895,Z4234,Z895,Z895⟩,⟨Z1741,Z5047,Z1741,Z1741⟩,⟨Z2454,Z6094,Z2454,Z2454⟩⟩,⟨⟨(R Z275 u78 78),Z3430,Z7730,(R Z275 u78 78)⟩,⟨Z1078,Z4706,Z1078,Z1078⟩,⟨(R u102 Z1966 102),Z5306,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2670,Z6370,Z2670,Z2670⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3710,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2137 46),(R Z5504 u91 91),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u117 Z2788 117),Z6745,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z710,Z3881,Z710,Z710⟩,⟨(R u31 Z1450 31),(R (R Z4892 u14 14) u78 78),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2295,Z5818,Z2295,Z2295⟩,⟨(R u57 Z2950 57),Z7076,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u128 (R u96 Z3299 96) 128),Z7439,(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,Z4286,Z940,Z940⟩,⟨Z1802,Z5108,Z1802,Z1802⟩,⟨Z2489,Z6174,Z2489,Z2489⟩⟩,⟨⟨Z330,Z3498,Z330,Z330⟩,⟨Z1121,(R (R Z4745 u14 14) u78 78),Z1121,Z1121⟩,⟨Z2002,Z5338,Z2002,Z2002⟩,⟨Z2701,Z6450,Z2701,Z2701⟩⟩,⟨⟨(R Z545 u91 91),Z3756,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1302,(R (R Z4821 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2200,Z5565,Z2200,Z2200⟩,⟨(R u117 Z2844 117),Z6884,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z732,(R (R (R Z3990 u14 14) u78 78) u91 91),Z732,Z732⟩,⟨(R (R Z1521 u14 14) u32 32),Z4919,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u46 Z2354 46),Z5856,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z3001 57),Z7134,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3323,Z7516,(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R Z4354 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z5192,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2560,Z6236,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z366 68),Z3575,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1158,(R (R Z4765 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2028,Z5411,Z2028,Z2028⟩,⟨(R u53 Z2731 53),Z6522,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3799,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1337,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1337,Z1337⟩,⟨Z2230,Z5723,Z2230,Z2230⟩,⟨(R u128 Z2899 128),Z6920,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z758,(R (R Z4023 u14 14) u78 78),Z758,Z758⟩,⟨(R u31 Z1569 31),(R (R Z4956 u91 91) u106 106),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2415,Z5954,Z2415,Z2415⟩,⟨Z3052,Z7197,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3097 128),Z7302,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4114,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5021,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,Z6042,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z212 65),Z3390,Z7637,(R u65 Z212 65)⟩,⟨(R u117 Z1053 117),Z4592,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5266,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2646,Z6322,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z428 65),Z3644,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1210 96),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u102 Z2071 102),(R Z5479 u91 91),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2755 53),Z6634,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z645,Z3860,Z645,Z645⟩,⟨(R Z1420 u32 32),(R (R Z4880 u14 14) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2268,(R Z5784 u106 106),Z2268,Z2268⟩,⟨(R u121 Z2938 121),Z7024,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3211,Z7405,(R u4 (R u1 Z37 1) 4)⟩,⟨Z903,Z4248,Z903,Z903⟩,⟨Z1765,Z5054,Z1765,Z1765⟩,⟨Z2459,Z6118,Z2459,Z2459⟩⟩,⟨⟨Z302,Z3446,Z7809,Z302⟩,⟨Z1093,Z4726,Z1093,Z1093⟩,⟨(R u102 Z1973 102),Z5310,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2678,Z6390,Z2678,Z2678⟩⟩,⟨⟨Z514,Z3721,Z514,Z514⟩,⟨(R u121 Z1270 121),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,(R Z5508 u91 91),Z2145,Z2145⟩,⟨(R u53 Z2808 53),Z6787,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z714,(R (R Z3973 u14 14) u78 78),Z714,Z714⟩,⟨Z1479,(R (R Z4896 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2310,Z5830,Z2310,Z2310⟩,⟨(R u57 Z2954 57),Z7090,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u128 (R u96 Z3303 96) 128),Z7450,(R u4 Z152 4)⟩,⟨Z950,Z4306,Z950,Z950⟩,⟨Z1813,Z5146,Z1813,Z1813⟩,⟨(R u128 Z2499 128),Z6190,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3505,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1126,(R (R Z4749 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2009,(R Z5376 u106 106),Z2009,Z2009⟩,⟨Z2710,Z6470,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z554 4),Z3775,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,(R (R Z4825 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2214,Z5575,Z2214,Z2214⟩,⟨(R u117 Z2848 117),Z6898,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z738,(R (R Z3996 u14 14) u78 78),Z738,Z738⟩,⟨Z1533,Z4926,Z1533,Z1533⟩,⟨Z2403,Z5861,Z2403,Z2403⟩,⟨(R u57 Z3011 57),Z7170,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3341,Z7526,(R u68 Z169 68)⟩,⟨(R u4 Z989 4),(R Z4366 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1839,Z5207,Z1839,Z1839⟩,⟨Z2582,Z6253,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z373 68),Z3586,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1167,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1167,Z1167⟩,⟨Z2040,(R Z5420 u91 91),Z2040,Z2040⟩,⟨(R u117 Z2738 117),Z6541,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3805,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u31 Z1342 31),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨Z2236,Z5739,Z2236,Z2236⟩,⟨Z2904,Z6936,Z2904,Z2904⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4032 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u31 Z1573 31),(R Z4964 u91 91),(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨Z2420,Z5970,Z2420,Z2420⟩,⟨(R Z3075 u64 64),Z7217,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 (R u53 Z3116 53) 57),Z7320,(R u65 Z22 65)⟩,⟨Z871,Z4158,Z871,Z871⟩,⟨Z1712,Z5029,Z1712,Z1712⟩,⟨Z2445,Z6058,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z219 65),Z3417,Z7649,(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),Z4643,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),(R Z5275 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2661,Z6338,Z2661,Z2661⟩⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,⟨(R u96 Z1217 96),(R (R Z4793 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2086 57),(R Z5488 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2762 53),Z6662,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z649 u78 78),Z3868,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1435,(R (R Z4884 u14 14) u78 78),Z1435,Z1435⟩,⟨Z2276,Z5789,Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7042,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 Z3243 128),Z7417,(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,Z4252,Z913,Z913⟩,⟨Z1773,Z5066,Z1773,Z1773⟩,⟨(R u46 Z2467 46),Z6130,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z316,Z3472,Z316,Z316⟩,⟨Z1103,(R (R Z4735 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1977,(R Z5325 u91 91),Z1977,Z1977⟩,⟨Z2689,Z6409,Z2689,Z2689⟩⟩,⟨⟨Z520,Z3729,Z520,Z520⟩,⟨(R Z1282 u91 91),(R (R (R Z4811 u14 14) u78 78) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u46 Z2154 46),(R Z5544 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u53 Z2818 53),Z6823,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z718,(R (R Z3980 u14 14) u78 78),Z718,Z718⟩,⟨(R Z1497 u95 95),(R (R Z4900 u14 14) u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2336,Z5836,Z2336,Z2336⟩,⟨(R u121 Z2974 121),Z7112,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u128 Z3307 128),Z7480,(R u4 Z156 4)⟩,⟨(R Z967 u91 91),(R Z4326 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1817,Z5170,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6206,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3540,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u31 Z1131 31),(R (R Z4754 u14 14) u78 78),(R u31 Z1131 31),(R u31 Z1131 31)⟩,⟨Z2013,Z5389,Z2013,Z2013⟩,⟨Z2716,Z6493,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z561 4),Z3784,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1322,(R (R Z4852 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2219,Z5583,Z2219,Z2219⟩,⟨(R Z2880 u64 64),Z6906,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z746,(R (R (R Z4012 u14 14) u78 78) u106 106),Z746,Z746⟩,⟨(R u96 Z1541 96),Z4935,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2407,Z5866,Z2407,Z2407⟩,⟨(R u57 Z3015 57),Z7182,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3355,Z7555,(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),Z4406,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R Z5214 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2605,Z6270,Z2605,Z2605⟩⟩,⟨⟨Z387,Z3603,Z387,Z387⟩,⟨Z1178,(R (R Z4775 u14 14) u78 78),Z1178,Z1178⟩,⟨(R Z2056 u38 38),(R Z5424 u91 91),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2742 117),Z6549,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z619,Z3827,Z619,Z619⟩,⟨Z1349,(R (R Z4868 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2240,(R Z5761 u106 106),Z2240,Z2240⟩,⟨(R u57 Z2917 57),Z6944,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4041 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z4970,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2428,Z5986,Z2428,Z2428⟩,⟨(R u128 Z3083 128),Z7235,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3089 128),Z7278,(R u1 Z6 1)⟩,⟨(R Z806 u78 78),(R (R Z4047 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z4977,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2434,Z6006,Z2434,Z2434⟩⟩,⟨⟨(R u1 Z186 1),Z3375,Z7575,(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R Z4564 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),(R Z5221 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2611,Z6294,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z398 1),Z3632,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1186,(R (R Z4780 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2061,(R Z5463 u91 91),Z2061,Z2061⟩,⟨(R u117 Z2748 117),Z6562,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z625,Z3833,Z625,Z625⟩,⟨Z1397,(R (R Z4873 u14 14) u78 78),Z1397,Z1397⟩,⟨Z2248,(R Z5769 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2930 121),Z6971,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u117 Z3148 117) 121),Z7383,(R u65 Z29 65)⟩,⟨Z889,(R Z4194 u91 91),Z889,Z889⟩,⟨(R Z1737 u38 38),Z5044,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2451,Z6078,Z2451,Z2451⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3425,Z7694,(R (R Z254 u14 14) u38 38)⟩,⟨Z1070,Z4682,Z1070,Z1070⟩,⟨(R u102 Z1957 102),Z5297,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2667,Z6358,Z2667,Z2667⟩⟩,⟨⟨(R Z487 u78 78),Z3692,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1228 96),(R (R Z4798 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2125 121),(R Z5500 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6717,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z707,Z3877,Z707,Z707⟩,⟨Z1447,(R (R Z4889 u14 14) u78 78),Z1447,Z1447⟩,⟨(R Z2292 u106 106),Z5814,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2947 57),Z7070,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u128 (R u96 Z3294 96) 128),Z7431,(R u4 (R u1 Z91 1) 4)⟩,⟨Z922,(R Z4274 u106 106),Z922,Z922⟩,⟨Z1790,(R Z5100 u91 91),Z1790,Z1790⟩,⟨(R u128 Z2486 128),Z6158,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z327,Z3491,Z327,Z327⟩,⟨Z1115,(R (R Z4742 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1995,Z5334,Z1995,Z1995⟩,⟨Z2698,Z6430,Z2698,Z2698⟩⟩,⟨⟨Z541,Z3737,Z541,Z541⟩,⟨Z1294,(R (R Z4818 u14 14) u78 78),Z1294,Z1294⟩,⟨Z2194,Z5562,Z2194,Z2194⟩,⟨(R u117 Z2835 117),Z6845,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z723,(R (R Z3987 u14 14) u78 78),Z723,Z723⟩,⟨Z1507,Z4907,Z1507,Z1507⟩,⟨Z2347,Z5851,Z2347,Z2347⟩,⟨(R Z2998 u106 106),Z7129,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3317,Z7507,(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R Z4342 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z5186,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6222,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3550,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u31 Z1146 31),(R (R Z4761 u14 14) u78 78),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2025,Z5404,Z2025,Z2025⟩,⟨(R u53 Z2724 53),Z6510,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3794,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1331,(R (R Z4857 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2224,(R Z5715 u106 106),Z2224,Z2224⟩,⟨(R u128 Z2890 128),Z6915,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z755 u95 95),(R (R Z4020 u14 14) u78 78),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u31 Z1566 31),Z4951,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2412,Z5914,Z2412,Z2412⟩,⟨(R u121 Z3037 121),Z7191,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3093,Z7295,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4062 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1680,(R Z5012 u106 106),Z1680,Z1680⟩,⟨Z2438,Z6030,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z206 65),Z3385,Z7595,(R u65 Z206 65)⟩,⟨Z1023,(R Z4582 u106 106),Z1023,Z1023⟩,⟨(R u53 Z1888 53),Z5262,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2635,Z6309,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z422 65),Z3639,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1205,Z1205⟩,⟨(R u102 Z2067 102),(R (R Z5471 u91 91) u106 106),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2752 117),Z6618,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z640,Z3854,Z640,Z640⟩,⟨(R Z1415 u32 32),(R (R Z4877 u14 14) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2258,(R Z5777 u106 106),Z2258,Z2258⟩,⟨(R u121 Z2934 121),Z6998,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3197 128),Z7399,(R u65 Z33 65)⟩,⟨Z897,Z4238,Z897,Z897⟩,⟨(R u102 Z1744 102),Z5048,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u46 Z2455 46),Z6102,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z281,Z3441,Z7754,Z281⟩,⟨Z1087,Z4708,Z1087,Z1087⟩,⟨(R u102 Z1969 102),Z5307,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2671,Z6374,Z2671,Z2671⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3716,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1242 57),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,(R Z5505 u91 91),Z2138,Z2138⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6758,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u31 Z711 31),Z3882,(R u31 Z711 31),(R u31 Z711 31)⟩,⟨(R u31 Z1459 31),(R (R Z4893 u14 14) u78 78),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u46 Z2299 46),Z5823,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z2951 57),Z7079,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u128 (R u96 Z3300 96) 128),Z7441,(R u68 (R u65 Z117 65) 68)⟩,⟨Z941,Z4290,Z941,Z941⟩,⟨Z1803,Z5109,Z1803,Z1803⟩,⟨(R u128 Z2490 128),Z6178,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z332,Z3500,Z332,Z332⟩,⟨Z1123,(R (R Z4746 u14 14) u78 78),Z1123,Z1123⟩,⟨Z2004,Z5339,Z2004,Z2004⟩,⟨Z2706,Z6453,Z2706,Z2706⟩⟩,⟨⟨Z546,Z3757,Z546,Z546⟩,⟨Z1305,(R (R Z4822 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2207,Z5570,Z2207,Z2207⟩,⟨(R u117 Z2845 117),Z6886,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z733,(R (R (R Z3991 u14 14) u78 78) u91 91),Z733,Z733⟩,⟨(R u96 Z1527 96),Z4920,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2360 46),Z5858,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 Z3002 57),Z7135,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3325,Z7517,(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R Z4361 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R Z5193 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,Z6238,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z367 68),Z3581,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1161,(R (R Z4766 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2029,Z5414,Z2029,Z2029⟩,⟨(R u53 Z2732 53),Z6526,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3800,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1338,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1338,Z1338⟩,⟨Z2233,Z5724,Z2233,Z2233⟩,⟨Z2901,Z6929,Z2901,Z2901⟩⟩,⟨⟨Z765,(R (R Z4024 u14 14) u78 78),Z765,Z765⟩,⟨(R u31 Z1570 31),(R Z4957 u91 91),(R u31 Z1570 31),(R u31 Z1570 31)⟩,⟨Z2416,Z5958,Z2416,Z2416⟩,⟨Z3072,Z7199,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3098,Z7304,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4130 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5023,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2442,Z6046,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z213 65),Z3412,Z7640,(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),Z4638,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5267,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2648,Z6326,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z430 65),Z3645,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R (R Z4790 u14 14) u78 78),Z1212,Z1212⟩,⟨(R u102 Z2072 102),(R Z5480 u91 91),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2757 53),Z6642,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z646 u78 78),Z3861,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1431 96),(R (R Z4881 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2273,(R Z5785 u106 106),Z2273,Z2273⟩,⟨(R u121 Z2939 121),Z7028,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u31 Z3230 31),Z7406,(R u4 (R u1 Z38 1) 4)⟩,⟨Z905,Z4249,Z905,Z905⟩,⟨Z1768,Z5055,Z1768,Z1768⟩,⟨Z2461,Z6122,Z2461,Z2461⟩⟩,⟨⟨Z303,Z3469,Z7824,Z303⟩,⟨Z1098,Z4728,Z1098,Z1098⟩,⟨(R (R u102 Z1974 102) u110 110),Z5311,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2679,Z6394,Z2679,Z2679⟩⟩,⟨⟨Z515,Z3725,Z515,Z515⟩,⟨(R u121 Z1271 121),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2147 46),(R Z5532 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u53 Z2809 53),Z6788,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u31 Z715 31),(R (R Z3975 u14 14) u78 78),(R u31 Z715 31),(R u31 Z715 31)⟩,⟨Z1490,(R (R Z4897 u14 14) u78 78),Z1490,Z1490⟩,⟨Z2321,Z5833,Z2321,Z2321⟩,⟨(R u57 Z2955 57),Z7095,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u128 Z3304 128),Z7474,(R u4 Z153 4)⟩,⟨Z956,Z4310,Z956,Z956⟩,⟨Z1814,(R Z5155 u106 106),Z1814,Z1814⟩,⟨(R u128 Z2500 128),Z6193,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3506,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1127,(R (R Z4750 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2010,(R Z5377 u106 106),Z2010,Z2010⟩,⟨Z2713,Z6474,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z555 4),Z3776,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1316,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1316,Z1316⟩,⟨Z2215,Z5576,Z2215,Z2215⟩,⟨Z2857,Z6901,Z2857,Z2857⟩⟩,⟨⟨Z740,(R (R Z4008 u14 14) u78 78),Z740,Z740⟩,⟨Z1535,Z4928,Z1535,Z1535⟩,⟨Z2404,Z5862,Z2404,Z2404⟩,⟨(R u57 Z3012 57),Z7173,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3351,Z7528,(R u68 Z170 68)⟩,⟨(R u4 Z990 4),(R Z4368 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z5208 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2585,Z6254,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z377 68),Z3589,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1174,(R (R Z4770 u14 14) u78 78),Z1174,Z1174⟩,⟨Z2047,(R (R Z5421 u91 91) u106 106),Z2047,Z2047⟩,⟨(R u117 Z2739 117),Z6542,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3806,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1343,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1343,Z1343⟩,⟨Z2237,Z5746,Z2237,Z2237⟩,⟨(R u128 Z2905 128),Z6940,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z4036 u14 14) u78 78),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R (R u31 Z1574 31) u32 32),(R Z4965 u91 91),(R (R u31 Z1574 31) u32 32),(R (R u31 Z1574 31) u32 32)⟩,⟨Z2421,Z5974,Z2421,Z2421⟩,⟨Z3076,Z7225,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 (R u53 Z3122 53) 57),Z7337,(R u65 Z24 65)⟩,⟨Z882,Z4178,Z882,Z882⟩,⟨Z1726,Z5030,Z1726,Z1726⟩,⟨Z2446,Z6061,Z2446,Z2446⟩⟩,⟨⟨Z225,Z3418,Z7673,Z225⟩,⟨(R u117 Z1064 117),Z4662,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),Z5282,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,Z6340,Z2662,Z2662⟩⟩,⟨⟨(R Z461 u14 14),Z3652,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1219 96),(R (R Z4794 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2089 57),(R Z5493 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2780 117),Z6666,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3873,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1436,(R (R Z4885 u14 14) u78 78),Z1436,Z1436⟩,⟨Z2278,Z5794,Z2278,Z2278⟩,⟨(R u121 Z2943 121),Z7048,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u128 Z3245 128),Z7418,(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,(R Z4254 u91 91),Z914,Z914⟩,⟨Z1782,Z5072,Z1782,Z1782⟩,⟨(R u46 Z2469 46),Z6138,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z317,Z3473,Z317,Z317⟩,⟨Z1105,(R (R (R Z4736 u14 14) u78 78) u91 91),Z1105,Z1105⟩,⟨Z1979,(R Z5326 u91 91),Z1979,Z1979⟩,⟨Z2690,Z6410,Z2690,Z2690⟩⟩,⟨⟨Z523,Z3730,Z523,Z523⟩,⟨Z1288,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1288,Z1288⟩,⟨(R u46 Z2155 46),(R Z5549 u106 106),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u53 Z2819 53),Z6824,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u31 Z719 31),(R (R Z3982 u14 14) u78 78),(R u31 Z719 31),(R u31 Z719 31)⟩,⟨Z1498,(R (R Z4901 u14 14) u78 78),Z1498,Z1498⟩,⟨(R Z2342 u110 110),Z5838,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z2976 121),Z7120,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u128 (R u96 Z3308 96) 128),Z7481,(R u4 Z157 4)⟩,⟨(R Z968 u91 91),(R (R Z4330 u91 91) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1818,Z5171,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6210,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z3545,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u31 Z1134 31),(R (R Z4757 u14 14) u78 78),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2014,Z5398,Z2014,Z2014⟩,⟨Z2717,Z6494,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z563 4),Z3786,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1326,(R (R Z4853 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2220,Z5584,Z2220,Z2220⟩,⟨(R Z2881 u64 64),Z6907,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z749,(R (R Z4013 u14 14) u78 78),Z749,Z749⟩,⟨Z1544,Z4936,Z1544,Z1544⟩,⟨Z2408,Z5867,Z2408,Z2408⟩,⟨(R u121 Z3026 121),Z7183,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3357,Z7559,(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),Z4414,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),(R Z5215 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2607,Z6274,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z389 1),Z3611,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1179 u95 95),(R (R Z4776 u14 14) u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u102 Z2057 102),(R Z5429 u91 91),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u117 Z2743 117),Z6550,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z620 u14 14),Z3828,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u31 Z1352 31),(R (R Z4869 u14 14) u78 78),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2241,(R Z5762 u106 106),Z2241,Z2241⟩,⟨(R u57 Z2921 57),Z6949,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4042 u14 14) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z4971,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2429,Z5989,Z2429,Z2429⟩,⟨(R u128 Z3084 128),Z7238,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3090 128),Z7280,(R u1 Z8 1)⟩,⟨(R u1 Z814 1),(R (R Z4048 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z4978,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2435,Z6010,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z192 1),Z3376,Z7576,(R u1 Z192 1)⟩,⟨(R u68 Z1015 68),(R Z4566 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z5228,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2613,Z6298,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z415 65),Z3633,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1195,(R (R Z4781 u14 14) u78 78),Z1195,Z1195⟩,⟨Z2064,(R (R Z5464 u91 91) u106 106),Z2064,Z2064⟩,⟨(R u117 Z2749 117),Z6602,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z637,Z3835,Z637,Z637⟩,⟨Z1398,(R (R Z4874 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2253,(R Z5772 u106 106),Z2253,Z2253⟩,⟨(R u121 Z2931 121),Z6972,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 (R u117 Z3149 117) 121),Z7385,(R u65 Z30 65)⟩,⟨Z890,Z4226,Z890,Z890⟩,⟨(R Z1738 u38 38),Z5045,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2452,Z6082,Z2452,Z2452⟩⟩,⟨⟨(R u102 Z264 102),Z3427,Z7695,(R u102 Z264 102)⟩,⟨Z1076,Z4702,Z1076,Z1076⟩,⟨(R u102 Z1962 102),Z5302,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2668,Z6361,Z2668,Z2668⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3696,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1231,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1231,Z1231⟩,⟨(R u121 Z2126 121),(R Z5501 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2786 117),Z6718,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u31 Z708 31),Z3879,(R u31 Z708 31),(R u31 Z708 31)⟩,⟨(R u31 Z1448 31),(R (R Z4890 u14 14) u78 78),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨Z2293,Z5815,Z2293,Z2293⟩,⟨(R u57 Z2948 57),Z7071,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u128 Z3295 128),Z7434,(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,Z4278,Z935,Z935⟩,⟨Z1791,(R Z5101 u91 91),Z1791,Z1791⟩,⟨Z2487,Z6162,Z2487,Z2487⟩⟩,⟨⟨Z328,Z3493,Z328,Z328⟩,⟨Z1116,(R (R Z4743 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1998,Z5336,Z1998,Z1998⟩,⟨Z2699,Z6438,Z2699,Z2699⟩⟩,⟨⟨(R Z543 u91 91),Z3741,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1299,(R (R Z4819 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2196,Z5563,Z2196,Z2196⟩,⟨(R u117 Z2836 117),Z6846,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u31 Z724 31),(R (R Z3988 u14 14) u78 78),(R u31 Z724 31),(R u31 Z724 31)⟩,⟨Z1509,Z4915,Z1509,Z1509⟩,⟨(R u46 Z2349 46),Z5854,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z2999,Z7131,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3319,Z7509,(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R Z4346 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z5189,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6226,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3566,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1152,(R (R Z4762 u14 14) u78 78),Z1152,Z1152⟩,⟨Z2026,Z5407,Z2026,Z2026⟩,⟨(R u53 Z2726 53),Z6513,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3795,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1335,(R (R Z4858 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2225,Z5718,Z2225,Z2225⟩,⟨(R u128 Z2893 128),Z6917,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z756 u95 95),(R (R Z4021 u14 14) u78 78),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u31 Z1567 31),(R Z4952 u91 91),(R u31 Z1567 31),(R u31 Z1567 31)⟩,⟨Z2413,Z5923,Z2413,Z2413⟩,⟨(R u121 Z3039 121),Z7192,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 Z3095 128),Z7297,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4090,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5014 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z6034,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z207 65),Z3386,Z7618,(R u65 Z207 65)⟩,⟨(R u53 Z1027 53),(R Z4583 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5263,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2639,Z6310,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z424 65),Z3641,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u32 32),(R (R Z4785 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u102 Z2068 102),(R (R Z5472 u91 91) u106 106),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2753,Z6622,Z2753,Z2753⟩⟩,⟨⟨Z641,Z3858,Z641,Z641⟩,⟨Z1418,(R (R Z4878 u14 14) u78 78),Z1418,Z1418⟩,⟨Z2264,(R Z5778 u106 106),Z2264,Z2264⟩,⟨(R u121 Z2936 121),Z6999,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3199 128),Z7400,(R u65 Z34 65)⟩,⟨Z899,Z4242,Z899,Z899⟩,⟨(R u102 Z1750 102),Z5050,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u46 Z2456 46),Z6110,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨Z289,Z3443,Z7756,Z289⟩,⟨Z1088,Z4714,Z1088,Z1088⟩,⟨(R (R u102 Z1971 102) u110 110),Z5308,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2674,Z6378,Z2674,Z2674⟩⟩,⟨⟨Z493,Z3718,Z493,Z493⟩,⟨(R u57 Z1248 57),(R (R (R Z4805 u14 14) u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,(R Z5506 u91 91),Z2140,Z2140⟩,⟨Z2806,Z6781,Z2806,Z2806⟩⟩,⟨⟨Z712,Z3883,Z712,Z712⟩,⟨(R u31 Z1461 31),(R (R Z4894 u14 14) u78 78),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u46 Z2302 46),Z5826,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 Z2952 57),Z7083,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u128 Z3301 128),Z7447,(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,Z4294,Z942,Z942⟩,⟨Z1805,Z5113,Z1805,Z1805⟩,⟨(R u128 Z2497 128),Z6182,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z333,Z3501,Z333,Z333⟩,⟨Z1124,(R (R Z4747 u14 14) u78 78),Z1124,Z1124⟩,⟨Z2007,Z5372,Z2007,Z2007⟩,⟨Z2707,Z6462,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z548 4),Z3758,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1310,(R (R Z4823 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2210,Z5571,Z2210,Z2210⟩,⟨(R u117 Z2846 117),Z6888,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z735,(R (R (R Z3992 u14 14) u78 78) u91 91),Z735,Z735⟩,⟨(R u96 Z1528 96),Z4921,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2401,Z5859,Z2401,Z2401⟩,⟨(R u57 Z3003 57),Z7156,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3331,Z7520,(R u68 Z167 68)⟩,⟨(R u4 Z986 4),(R Z4362 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z5194,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2580,Z6242,Z2580,Z2580⟩⟩,⟨⟨(R u68 Z371 68),Z3583,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1162,(R (R Z4767 u14 14) u78 78),Z1162,Z1162⟩,⟨Z2030,Z5416,Z2030,Z2030⟩,⟨(R u53 Z2736 53),Z6537,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3801,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1339,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1339,Z1339⟩,⟨Z2234,Z5730,Z2234,Z2234⟩,⟨(R u128 Z2902 128),Z6934,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z767,(R (R Z4028 u14 14) u78 78),Z767,Z767⟩,⟨(R u31 Z1571 31),(R Z4958 u91 91),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2417,Z5962,Z2417,Z2417⟩,⟨(R Z3073 u64 64),Z7200,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3102,Z7305,(R u65 Z20 65)⟩,⟨Z859,Z4134,Z859,Z859⟩,⟨(R u65 Z1700 65),Z5024,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2443,Z6050,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z214 65),Z3413,Z7641,(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),Z4641,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R Z5268 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2649,Z6329,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z431 65),Z3647,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1213 96),(R (R Z4791 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2081,(R Z5486 u91 91),Z2081,Z2081⟩,⟨(R u53 Z2758 53),Z6646,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z647 u78 78),Z3862,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 Z1432 96),(R (R Z4882 u14 14) u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2274,(R Z5786 u106 106),Z2274,Z2274⟩,⟨(R u121 Z2940 121),Z7034,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u31 Z3231 31),Z7408,(R u4 (R u1 Z39 1) 4)⟩,⟨Z908,Z4250,Z908,Z908⟩,⟨Z1770,(R Z5058 u91 91),Z1770,Z1770⟩,⟨Z2463,Z6126,Z2463,Z2463⟩⟩,⟨⟨Z306,Z3470,Z7834,Z306⟩,⟨Z1099,(R (R Z4733 u14 14) u78 78),Z1099,Z1099⟩,⟨(R (R u102 Z1975 102) u110 110),Z5312,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2680,Z6402,Z2680,Z2680⟩⟩,⟨⟨Z517,Z3726,Z517,Z517⟩,⟨(R u121 Z1279 121),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2149 46),Z5540,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u53 Z2810 53),Z6801,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z716,(R (R Z3976 u14 14) u78 78),Z716,Z716⟩,⟨(R Z1495 u95 95),(R (R Z4898 u14 14) u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2332,Z5834,Z2332,Z2332⟩,⟨(R u57 Z2956 57),Z7107,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u128 (R u96 Z3305 96) 128),Z7476,(R u4 Z154 4)⟩,⟨(R Z964 u91 91),Z4312,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1815,(R Z5156 u106 106),Z1815,Z1815⟩,⟨(R Z2502 u110 110),Z6194,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u4 Z340 4),Z3531,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1128,(R (R Z4752 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2011,(R Z5379 u106 106),Z2011,Z2011⟩,⟨Z2714,Z6482,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z557 4),Z3778,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1317,(R (R Z4850 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2216,Z5579,Z2216,Z2216⟩,⟨Z2859,Z6902,Z2859,Z2859⟩⟩,⟨⟨Z742,(R (R (R Z4009 u14 14) u78 78) u106 106),Z742,Z742⟩,⟨(R u96 Z1537 96),Z4929,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2405,Z5864,Z2405,Z2405⟩,⟨(R u57 Z3013 57),Z7176,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3352,Z7529,(R u68 Z171 68)⟩,⟨(R u68 Z999 68),(R Z4382 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),(R Z5211 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2601,Z6262,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z378 68),Z3591,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1176 u95 95),(R (R Z4773 u14 14) u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2052 u38 38),(R Z5422 u91 91),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2740 117),Z6545,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z595,Z3823,Z595,Z595⟩,⟨(R u31 Z1346 31),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨Z2238,(R Z5759 u106 106),Z2238,Z2238⟩,⟨Z2908,Z6941,Z2908,Z2908⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4038 u14 14) u78 78),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u96 Z1643 96),Z4968,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2423,Z5978,Z2423,Z2423⟩,⟨(R Z3077 u64 64),Z7227,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 (R u53 Z3123 53) 57),Z7340,(R u65 Z25 65)⟩,⟨Z885,Z4182,Z885,Z885⟩,⟨(R Z1734 u38 38),Z5036,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2447,Z6062,Z2447,Z2447⟩⟩,⟨⟨Z228,Z3420,Z7679,Z228⟩,⟨(R u117 Z1065 117),Z4674,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z5283,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,Z6342,Z2663,Z2663⟩⟩,⟨⟨(R Z462 u14 14),Z3684,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1222 96),(R (R Z4795 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),(R Z5494 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6678,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨Z651,Z3874,Z651,Z651⟩,⟨(R u96 Z1438 96),(R (R Z4886 u14 14) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2289 u106 106),Z5801,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2944 121),Z7050,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3263 u95 95),Z7423,(R u68 (R u65 Z65 65) 68)⟩,⟨Z915,Z4257,Z915,Z915⟩,⟨Z1787,Z5081,Z1787,Z1787⟩,⟨Z2472,Z6142,Z2472,Z2472⟩⟩,⟨⟨Z321,Z3475,Z321,Z321⟩,⟨Z1108,(R (R Z4737 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1982,Z5329,Z1982,Z1982⟩,⟨Z2693,Z6418,Z2693,Z2693⟩⟩,⟨⟨Z526,Z3732,Z526,Z526⟩,⟨Z1289,(R (R Z4815 u14 14) u78 78),Z1289,Z1289⟩,⟨Z2160,(R Z5550 u106 106),Z2160,Z2160⟩,⟨(R u53 Z2820 53),Z6826,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z720,(R (R Z3984 u14 14) u78 78),Z720,Z720⟩,⟨(R Z1499 u95 95),(R (R Z4902 u14 14) u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2344 u110 110),Z5839,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z2977 121),Z7122,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u128 (R u96 Z3309 96) 128),Z7486,(R u4 Z158 4)⟩,⟨(R Z969 u91 91),(R (R Z4332 u91 91) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1822 4),Z5176,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6213,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3546,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1135,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1135,Z1135⟩,⟨Z2020,Z5399,Z2020,Z2020⟩,⟨Z2718,Z6501,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z564 4),Z3787,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1328,(R (R Z4854 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2221,Z5585,Z2221,Z2221⟩,⟨(R Z2883 u64 64),Z6911,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4016 u14 14) u78 78),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R Z1551 u78 78),(R Z4937 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2409,Z5869,Z2409,Z2409⟩,⟨(R u121 Z3027 121),Z7185,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨Z175,Z3359,Z7564,Z175⟩,⟨(R u68 Z1008 68),Z4418,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R Z5217 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2608,Z6282,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z392 1),Z3613,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1180 u95 95),(R (R Z4777 u14 14) u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u102 Z2058 102),(R Z5430 u91 91),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u117 Z2744 117),Z6557,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3829,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u31 Z1358 31),(R (R Z4870 u14 14) u78 78),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2242,(R Z5763 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2922 57),Z6956,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4043 u14 14) u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z4973,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2430,Z5990,Z2430,Z2430⟩,⟨(R u128 Z3085 128),Z7243,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3091 128),Z7284,(R u1 Z9 1)⟩,⟨(R u1 Z817 1),Z4051,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5006,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2436,Z6018,Z2436,Z2436⟩⟩,⟨⟨(R u1 Z193 1),Z3382,Z7578,(R u1 Z193 1)⟩,⟨(R u68 Z1016 68),(R Z4574 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z5233,Z1871,Z1871⟩,⟨Z2623,Z6302,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z418 65),Z3635,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,(R (R Z4782 u14 14) u78 78),Z1198,Z1198⟩,⟨Z2065,(R (R Z5465 u91 91) u106 106),Z2065,Z2065⟩,⟨(R u117 Z2750 117),Z6606,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z638,Z3837,Z638,Z638⟩,⟨Z1404,(R (R Z4875 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2254,(R Z5773 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2932 121),Z6979,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3158,Z7389,(R u65 Z31 65)⟩,⟨Z891,Z4230,Z891,Z891⟩,⟨(R u102 Z1739 102),Z5046,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2453,Z6090,Z2453,Z2453⟩⟩,⟨⟨(R u102 Z270 102),Z3428,Z7720,(R u102 Z270 102)⟩,⟨Z1077,Z4704,Z1077,Z1077⟩,⟨(R u102 Z1963 102),Z5305,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2669,Z6362,Z2669,Z2669⟩⟩,⟨⟨(R Z490 u106 106),Z3708,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1235,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z5502 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6721,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z709,Z3880,Z709,Z709⟩,⟨(R u31 Z1449 31),(R (R Z4891 u14 14) u78 78),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R Z2294 u106 106),Z5817,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2949 57),Z7072,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u128 (R u96 Z3297 96) 128),Z7438,(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,Z4282,Z938,Z938⟩,⟨Z1799,(R Z5105 u106 106),Z1799,Z1799⟩,⟨(R u128 Z2488 128),Z6170,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z329,Z3495,Z329,Z329⟩,⟨Z1119,(R (R Z4744 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2001,Z5337,Z2001,Z2001⟩,⟨Z2700,Z6442,Z2700,Z2700⟩⟩,⟨⟨(R Z544 u91 91),Z3750,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1300,(R (R Z4820 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2198,Z5564,Z2198,Z2198⟩,⟨(R u117 Z2843 117),Z6869,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u31 Z725 31),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u31 Z725 31),(R u31 Z725 31)⟩,⟨Z1518,Z4916,Z1518,Z1518⟩,⟨(R u46 Z2351 46),Z5855,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3000 57),Z7132,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3321,Z7510,(R u68 Z164 68)⟩,⟨(R u4 Z980 4),(R Z4350 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z5191,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6234,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z3568,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1156,(R (R Z4764 u14 14) u78 78),Z1156,Z1156⟩,⟨Z2027,Z5408,Z2027,Z2027⟩,⟨(R u53 Z2728 53),Z6514,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3797,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1336,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1336,Z1336⟩,⟨Z2228,Z5719,Z2228,Z2228⟩,⟨Z2895,Z6919,Z2895,Z2895⟩⟩,⟨⟨(R Z757 u95 95),(R (R Z4022 u14 14) u78 78),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u31 Z1568 31),(R Z4955 u91 91),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2414,Z5947,Z2414,Z2414⟩,⟨(R Z3050 u91 91),Z7196,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3096 128),Z7301,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4094,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5018 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,Z6038,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z208 65),Z3388,Z7633,(R u65 Z208 65)⟩,⟨(R u53 Z1032 53),(R Z4586 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5264,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2645,Z6318,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z427 65),Z3642,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1208 u32 32),(R (R Z4788 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u102 Z2070 102),(R Z5476 u91 91),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2754 53),Z6630,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z644,Z3859,Z644,Z644⟩,⟨(R Z1419 u32 32),(R (R Z4879 u14 14) u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,(R Z5781 u106 106),Z2267,Z2267⟩,⟨(R u121 Z2937 121),Z7022,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3209 u110 110),Z7401,(R u4 (R u1 Z36 1) 4)⟩,⟨Z901,Z4246,Z901,Z901⟩,⟨(R Z1762 u106 106),Z5053,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u46 Z2458 46),Z6114,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨Z301,Z3445,Z7760,Z301⟩,⟨Z1090,Z4722,Z1090,Z1090⟩,⟨(R (R u102 Z1972 102) u110 110),Z5309,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2677,Z6382,Z2677,Z2677⟩⟩,⟨⟨Z512,Z3719,Z512,Z512⟩,⟨(R u121 Z1268 121),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2141 46),(R Z5507 u91 91),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u53 Z2807 53),Z6782,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u31 Z713 31),Z3884,(R u31 Z713 31),(R u31 Z713 31)⟩,⟨Z1472,(R (R Z4895 u14 14) u78 78),Z1472,Z1472⟩,⟨(R u46 Z2304 46),Z5827,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u57 Z2953 57),Z7089,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u128 Z3302 128),Z7448,(R u4 Z144 4)⟩,⟨Z944,Z4298,Z944,Z944⟩,⟨Z1808,Z5114,Z1808,Z1808⟩,⟨Z2498,Z6186,Z2498,Z2498⟩⟩,⟨⟨Z334,Z3503,Z334,Z334⟩,⟨Z1125,(R (R Z4748 u14 14) u78 78),Z1125,Z1125⟩,⟨Z2008,(R Z5375 u106 106),Z2008,Z2008⟩,⟨Z2709,Z6466,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z551 4),Z3762,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1311,(R (R Z4824 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2212,Z5572,Z2212,Z2212⟩,⟨(R u117 Z2847 117),Z6889,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z736,(R (R Z3994 u14 14) u78 78),Z736,Z736⟩,⟨(R u96 Z1530 96),Z4923,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2402,Z5860,Z2402,Z2402⟩,⟨(R u57 Z3010 57),Z7164,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3337,Z7525,(R u68 Z168 68)⟩,⟨(R u4 Z987 4),(R Z4363 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z5201,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,Z6246,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z372 68),Z3585,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1165,(R (R Z4768 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2038,Z5417,Z2038,Z2038⟩,⟨(R u117 Z2737 117),Z6538,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3803,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1340,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1340,Z1340⟩,⟨Z2235,Z5737,Z2235,Z2235⟩,⟨(R u128 Z2903 128),Z6935,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4029 u14 14) u78 78),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u31 Z1572 31),(R Z4961 u91 91),(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨Z2418,Z5966,Z2418,Z2418⟩,⟨(R Z3074 u64 64),Z7209,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u53 Z3110 53) 57),Z7317,(R u65 Z21 65)⟩,⟨Z864,(R Z4150 u106 106),Z864,Z864⟩,⟨Z1706,Z5026,Z1706,Z1706⟩,⟨Z2444,Z6054,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z218 65),Z3415,Z7647,(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),Z4642,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1911 117),(R Z5274 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2660,Z6330,Z2660,Z2660⟩⟩,⟨⟨Z436,Z3649,Z436,Z436⟩,⟨(R u96 Z1216 96),(R (R Z4792 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2083,(R Z5487 u91 91),Z2083,Z2083⟩,⟨(R u53 Z2760 53),Z6654,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z648 u78 78),Z3866,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u96 Z1433 96),(R (R Z4883 u14 14) u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2275,(R Z5787 u106 106),Z2275,Z2275⟩,⟨(R u121 Z2941 121),Z7038,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3232 u64 64),Z7409,(R u68 (R u65 Z62 65) 68)⟩,⟨Z911,Z4251,Z911,Z911⟩,⟨Z1771,Z5059,Z1771,Z1771⟩,⟨(R u46 Z2465 46),Z6129,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z315,Z3471,Z7835,Z315⟩,⟨Z1100,(R (R Z4734 u14 14) u78 78),Z1100,Z1100⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5322 u91 91),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2683,Z6406,Z2683,Z2683⟩⟩,⟨⟨Z518,Z3727,Z518,Z518⟩,⟨(R u121 Z1280 121),(R (R (R Z4810 u14 14) u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z5543 u106 106),Z2151,Z2151⟩,⟨(R u53 Z2817 53),Z6803,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u31 Z717 31),(R (R Z3978 u14 14) u78 78),(R u31 Z717 31),(R u31 Z717 31)⟩,⟨(R Z1496 u95 95),(R (R Z4899 u14 14) u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2334,Z5835,Z2334,Z2334⟩,⟨(R u121 Z2973 121),Z7108,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u128 (R u96 Z3306 96) 128),Z7477,(R u4 Z155 4)⟩,⟨Z966,(R Z4314 u91 91),Z966,Z966⟩,⟨Z1816,Z5163,Z1816,Z1816⟩,⟨Z2507,Z6202,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z341 4),Z3534,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1129,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1129,Z1129⟩,⟨Z2012,(R Z5380 u106 106),Z2012,Z2012⟩,⟨Z2715,Z6486,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z560 4),Z3780,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1319,(R (R Z4851 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2217,Z5582,Z2217,Z2217⟩,⟨Z2878,Z6905,Z2878,Z2878⟩⟩,⟨⟨Z744,(R (R (R Z4010 u14 14) u78 78) u106 106),Z744,Z744⟩,⟨(R u96 Z1539 96),Z4932,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2406,Z5865,Z2406,Z2406⟩,⟨(R u57 Z3014 57),Z7178,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3353,Z7550,(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),Z4398,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R Z5213 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2602,Z6266,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z379 68),Z3596,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1177 u95 95),(R (R (R Z4774 u14 14) u78 78) u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2055,(R Z5423 u91 91),Z2055,Z2055⟩,⟨(R u117 Z2741 117),Z6546,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z599,Z3826,Z599,Z599⟩,⟨(R u31 Z1347 31),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2239,(R Z5760 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2914 57),Z6943,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4040 u14 14) u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1644 96),(R Z4969 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2425,Z5982,Z2425,Z2425⟩,⟨(R Z3078 u64 64),Z7232,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 (R u117 Z3136 117) 121),Z7350,(R u65 Z26 65)⟩,⟨Z887,Z4184,Z887,Z887⟩,⟨(R Z1735 u38 38),Z5037,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2448,Z6070,Z2448,Z2448⟩⟩,⟨⟨(R Z249 u14 14),Z3422,Z7691,(R Z249 u14 14)⟩,⟨(R u117 Z1067 117),Z4676,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1951 102),Z5290,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2665,Z6350,Z2665,Z2665⟩⟩,⟨⟨(R Z466 u14 14),Z3689,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1223 96),(R (R Z4796 u14 14) u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2121 121),(R Z5497 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2783 117),Z6682,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z705,Z3875,Z705,Z705⟩,⟨(R u96 Z1439 96),(R (R Z4887 u14 14) u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2290 u106 106),Z5802,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2945 121),Z7065,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u128 Z3291 128),Z7428,(R u4 (R u1 Z89 1) 4)⟩,⟨Z916,Z4258,Z916,Z916⟩,⟨Z1788,Z5087,Z1788,Z1788⟩,⟨(R Z2479 u64 64),Z6146,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z322,Z3488,Z322,Z322⟩,⟨Z1113,(R (R Z4740 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1984,(R Z5330 u106 106),Z1984,Z1984⟩,⟨Z2694,Z6422,Z2694,Z2694⟩⟩,⟨⟨Z532,Z3733,Z532,Z532⟩,⟨Z1290,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1290,Z1290⟩,⟨Z2189,Z5557,Z2189,Z2189⟩,⟨(R u53 Z2821 53),Z6836,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u31 Z721 31),(R (R Z3985 u14 14) u78 78),(R u31 Z721 31),(R u31 Z721 31)⟩,⟨Z1500,(R (R Z4903 u14 14) u78 78),Z1500,Z1500⟩,⟨(R Z2345 u110 110),Z5843,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 Z2979 121),Z7123,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u128 (R u96 Z3310 96) 128),Z7501,(R u68 Z160 68)⟩,⟨Z970,(R Z4334 u91 91),Z970,Z970⟩,⟨(R u4 Z1825 4),Z5179,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6214,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3547,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u31 Z1137 31),(R (R Z4759 u14 14) u78 78),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2021,Z5401,Z2021,Z2021⟩,⟨(R u53 Z2721 53),Z6502,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3789,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1329,(R (R Z4855 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2222,Z5586,Z2222,Z2222⟩,⟨(R Z2884 u64 64),Z6912,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z753,(R (R Z4017 u14 14) u78 78),Z753,Z753⟩,⟨(R u31 Z1564 31),Z4938,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2410,Z5903,Z2410,Z2410⟩,⟨(R u121 Z3028 121),Z7186,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3372,Z7567,(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),(R Z4558 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R Z5219 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2609,Z6284,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z395 1),Z3620,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1181 u95 95),(R (R Z4778 u14 14) u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u102 Z2059 102),(R (R Z5454 u91 91) u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u117 Z2745 117),Z6558,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z622 u14 14),Z3830,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1365,(R (R Z4871 u14 14) u78 78),Z1365,Z1365⟩,⟨Z2243,(R Z5766 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2926 57),Z6961,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4044 u14 14) u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1649 96),Z4975,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2431,Z5998,Z2431,Z2431⟩,⟨Z3086,Z7245,Z3086,Z3086⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36482 ok36482)
