import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s32132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 8560262104693537964044) (lf 90117)) (node (lf 1026913085091496068) (lf 112159112134714) (lf 6789194543922755797030) (lf 1026913085091496068)) (node (lf 8707854109071898132676) (lf 1144039658134208556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 1117024664016584816) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1384593) (lf 3195229) (lf 891797393312530452) (lf 1384593)) (node (lf 91276186993368266130636814) (lf 1144034161046044762) (lf 1153035867104346182) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 9372026949020989390894) (lf 1761367) (lf 1761367)) (node (lf 1958063) (lf 124809065988116) (lf 1958063) (lf 1958063))) (node (node (lf 1204243) (lf 136348368306183) (lf 8560009908611962896406) (lf 1204243)) (node (lf 94300641405253634983526424) (lf 1116988375703683118) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956933029675162) (lf 1117004865827602486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121147447) (lf 140752723410980) (lf 8121147447) (lf 8121147447))) (node (node (lf 1810573) (lf 95666437570606) (lf 7231862355198526914592) (lf 1810573)) (node (lf 56630687899719) (lf 125354929782884) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445746396616225063072) (lf 1080990361923141690) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 141304358969585) (lf 1044959923018727518) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1597573) (lf 3522869) (lf 7674521152677973508110) (lf 1597573)) (node (lf 1035923583082487942) (lf 8321974277) (lf 8560118009296671146032) (lf 1035923583082487942)) (node (lf 1071971074081079438) (lf 918829986595913774) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 811051) (lf 1117024657305698416) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 3228009) (lf 828752495148040212) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1035953267547095140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 131948912001076) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419117745) (lf 1044959918186889238) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10256632912558071889926) (lf 117658348077063) (lf 8560081966206000955414) (lf 10256632912558071889926)) (node (lf 69823216672815) (lf 119857371365430) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843421) (lf 131956428636214) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466164280) (lf 1022424879364341808) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606218076303) (lf 1116988374025961518) (lf 8560081971703559094304) (lf 122606218076303)) (node (lf 5973286983) (lf 1026916379263352876) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132933) (lf 1080987069562355788) (lf 130307766132933) (lf 130307766132933)) (node (lf 3416479) (lf 5903633720499123699724) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3522875) (lf 1153011674090078222) (lf 1155205)) (node (lf 15637749927) (lf 1035940071326973957) (lf 1153035865627951152) (lf 15637749927)) (node (lf 15101206729) (lf 1116988373153038382) (lf 15101206729) (lf 15101206729)) (node (lf 9224444023323630321834) (lf 1022425976460066828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 3391859) (lf 1044936275599491092) (lf 1171471)) (node (lf 11879702697) (lf 1144046255204073477) (lf 11879702697) (lf 11879702697)) (node (lf 1549304248486395928) (lf 136354475212852) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 679987) (lf 1044959918455324698) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 10604290172) (lf 1153035863883120662) (lf 2214797333)) (node (lf 17248542897) (lf 139648580960314) (lf 17248542897) (lf 17248542897)) (node (lf 140202833862815) (lf 1144050653250650166) (lf 140202833862815) (lf 140202833862815)) (node (lf 1024123) (lf 1022424880303865918) (lf 1024123) (lf 1024123))) (node (node (lf 19327623184) (lf 125351036878855) (lf 1153030366995988512) (lf 19327623184)) (node (lf 15638077641) (lf 117653515976748) (lf 15638077641) (lf 15638077641)) (node (lf 135805189808295) (lf 1144037465016746070) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162383) (lf 7010483400919983849484) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3211601) (lf 1153035863346249742) (lf 204817)) (node (lf 95668988559498) (lf 1080981567373705302) (lf 1153043562746331192) (lf 95668988559498)) (node (lf 1728707) (lf 1035951071275302958) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1022431474152505358) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 3473789) (lf 140752387293204) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 117658348077100) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9150593986187843141784) (lf 112155286782006) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1728691) (lf 1022439171941974048) (lf 1728691) (lf 1728691))) (node (node (lf 1270064574753816586) (lf 15033475116) (lf 7674674281662374150170) (lf 1270064574753816586)) (node (lf 13624713411) (lf 1144031963700510806) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 123159932780602) (lf 141302345490641) (lf 141302345490641)) (node (lf 14093884496544902398014) (lf 1022439174492110918) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2886000675) (lf 15033475126) (lf 8560118002699601379364) (lf 2886000675)) (node (lf 51132727140421) (lf 123158993141804) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500738601) (lf 9371981937213971415130) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293463) (lf 7674638245168773726220) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155655) (lf 3440941) (lf 720654007852498958) (lf 155655)) (node (lf 1368103) (lf 119855693643834) (lf 8560118003799113007142) (lf 1368103)) (node (lf 8707854107422429315212) (lf 1117024657037197356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855486620552901755048) (lf 1144050659827368056) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1646761) (lf 3342687) (lf 738678302235164692) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 125359359058020) (lf 1153043564356943952) (lf 91277957943850287122137102)) (node (lf 48934106488855) (lf 112155286749236) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 17181925396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812127763) (lf 95668115193863) (lf 7674584207470803320854) (lf 1812127763)) (node (lf 16711622809) (lf 10603675700) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 1026938369496236086) (lf 1810525) (lf 1810525)) (node (lf 7986798679) (lf 1022421580158320678) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014166282395) (lf 963865986695086126) (lf 6494001599448057430048) (lf 105014166282395)) (node (lf 12027736550504451858438) (lf 126454441410662) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811075) (lf 1117024657037197370) (lf 811075) (lf 811075)) (node (lf 17249067249) (lf 6493893502061884063756) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1204363) (lf 3473719) (lf 6051252710184853962766) (lf 1204363)) (node (lf 3288670247) (lf 139646903238714) (lf 7305793455477668479024) (lf 3288670247)) (node (lf 1712209) (lf 1026916379263418414) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 127558583541864) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 3441003) (lf 792724797103849492) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1117018060974129252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 963882476215304244) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445818464107209818288) (lf 1022407285701640218) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118208171548823) (lf 119857371734106) (lf 8117396137233185439766) (lf 118208171548823)) (node (lf 17114325167) (lf 131951999451190) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451415) (lf 1035953265466703926) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238745) (lf 1044959919931719728) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122608365592727) (lf 95666572329006) (lf 8560118000500578123808) (lf 122608365592727)) (node (lf 7047028805) (lf 1144009971319816236) (lf 7047028805) (lf 7047028805)) (node (lf 130307497435301) (lf 9371972922318135263308) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 7674521151578461880332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 122887) (lf 3178821) (lf 7231916388498450808846) (lf 122887)) (node (lf 12416589993) (lf 1117004866834595916) (lf 1153049059767681072) (lf 12416589993)) (node (lf 123709085556937) (lf 9371864819434403758126) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194637) (lf 1044959917515800588) (lf 7584194637) (lf 7584194637))) (node (node (lf 10671497359) (lf 3252619) (lf 1044939574134423572) (lf 10671497359)) (node (lf 132503030849681) (lf 136348368339064) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384921) (lf 1080989262411497524) (lf 14564384921) (lf 14564384921)) (node (lf 2007267) (lf 1022407286104293408) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 139648580960263) (lf 1153049058022850582) (lf 5972959257)) (node (lf 2105529) (lf 1026932875830526028) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 123158993141818) (lf 17114587355) (lf 17114587355)) (node (lf 2089211) (lf 140752723623998) (lf 2089211) (lf 2089211))) (node (node (lf 15100813471) (lf 136347495333895) (lf 1153042461624074272) (lf 15100813471)) (node (lf 1679563) (lf 126450682740780) (lf 1679563) (lf 1679563)) (node (lf 9076843046387410583718) (lf 1117010363654537302) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293455) (lf 8191075021639542636556) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598057) (lf 3359063) (lf 1153043559927758862) (lf 598057)) (node (lf 11068532859376786292748) (lf 1144031962157006934) (lf 8560226103384309628990) (lf 11068532859376786292748)) (node (lf 14430134419) (lf 1144037462332391470) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 140754333843470) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219409) (lf 3383707) (lf 6789095455934860443670) (lf 5436219409)) (node (lf 31339772698647) (lf 10604216364) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 125351036928054) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121131109) (lf 140754333990944) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579275) (lf 126452763508780) (lf 7674728324857902694426) (lf 10671579275)) (node (lf 55530505183301) (lf 1117012564959494234) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345474265) (lf 1117012562409111610) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358953183) (lf 1022435876628267088) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11476983971) (lf 126452763508790) (lf 1153025969217847332) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 123159932780588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487591464) (lf 1117012562677792858) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244315) (lf 7674674273965792755724) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286731) (lf 3522863) (lf 1044913185855012878) (lf 286731)) (node (lf 88859811084653856798556166) (lf 125353251864634) (lf 7674728331454972461094) (lf 88859811084653856798556166)) (node (lf 14027382927) (lf 1144050653250650156) (lf 14027382927) (lf 14027382927)) (node (lf 909421) (lf 9371981942711529554020) (lf 909421) (lf 909421))) (node (node (lf 1812045835) (lf 3457381) (lf 855771894291628052) (lf 1812045835)) (node (lf 97318524477583) (lf 131956428808304) (lf 1153049062854688862) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 126450682740788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312604388730732592) (lf 1022408384944848918) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 10603642885) (lf 7305658333195195957270) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 15033679924) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 191323345494092) (lf 1144031961552699446) (lf 191323345494092) (lf 191323345494092)) (node (lf 16712130791) (lf 1022435873809694758) (lf 16712130791) (lf 16712130791))) (node (node (lf 122606352326807) (lf 123156980342830) (lf 7674593220167616217120) (lf 122606352326807)) (node (lf 14430036163) (lf 1144046257351671920) (lf 14430036163) (lf 14430036163)) (node (lf 1859779) (lf 1144050653250650170) (lf 1859779) (lf 1859779)) (node (lf 17249018081) (lf 720652908340871180) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3227961) (lf 7010483402019495477262) (lf 1597587)) (node (lf 3825541157) (lf 963882479503720524) (lf 8560172052492199690288) (lf 3825541157)) (node (lf 1513254010118275088) (lf 1144009971319881774) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2056431) (lf 1022401787203895308) (lf 2056431) (lf 2056431))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 140748628738068) (lf 9887652990688889487364)) (node (lf 62125695688745) (lf 1080990361923141637) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 1144026463994478644) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958563) (lf 1022418280818081818) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 15033680007) (lf 8560145016600784257046) (lf 963853893275631750)) (node (lf 1564857) (lf 117658348077114) (lf 1564857) (lf 1564857)) (node (lf 15101321435) (lf 1144039658134208566) (lf 15101321435) (lf 15101321435)) (node (lf 141303956054201) (lf 1022424879901212728) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8191210140627843104918) (lf 8925954100) (lf 8560145022098342395936) (lf 8191210140627843104918)) (node (lf 13490512069) (lf 15032811564) (lf 13490512069) (lf 13490512069)) (node (lf 9003056068993060733092) (lf 1117004866096398412) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293449) (lf 6493947545257412608012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1171591) (lf 3342661) (lf 1153018271159943182) (lf 1171591)) (node (lf 1400875) (lf 1144026463994478599) (lf 8191237175415384080440) (lf 1400875)) (node (lf 132506252353681) (lf 9371909855430677545006) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315693613) (lf 1022399588314824718) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745353871) (lf 3449251) (lf 999906875724562452) (lf 11745353871)) (node (lf 1466419) (lf 139646433460229) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 1117019159478976564) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023651) (lf 1022421579755667488) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 3490021383) (lf 8560009910810986151962) (lf 14563877015)) (node (lf 12416589985) (lf 1144026466142371916) (lf 12416589985) (lf 12416589985)) (node (lf 140202699579551) (lf 1117004865827602490) (lf 140202699579551) (lf 140202699579551)) (node (lf 1711436586065756252) (lf 1022435875822960708) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1319065) (lf 139647037456436) (lf 1153012775078117412) (lf 1319065)) (node (lf 1663171) (lf 139646432886828) (lf 1663171) (lf 1663171)) (node (lf 66527500755045) (lf 1035951074228093018) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227925) (lf 7231862344203410636812) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253511) (lf 3227993) (lf 792716001010696212) (lf 1253511)) (node (lf 26941189349391) (lf 1035947767908483077) (lf 1153042463637340222) (lf 26941189349391)) (node (lf 16443482329) (lf 1026916380874407982) (lf 16443482329) (lf 16443482329)) (node (lf 17114734831) (lf 124805575901204) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 3539327) (lf 6051252714582900473878) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 95668115292206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 8321974326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564533) (lf 1022418281489170468) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797005) (lf 136348502523948) (lf 8560226083593100328986) (lf 10805797005)) (node (lf 11953940561512800755716) (lf 126458870874214) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123709622460577) (lf 126458870415418) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304358756543) (lf 140752723771472) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 8321941509) (lf 8560181053094384680996) (lf 1351717)) (node (lf 112713566560397) (lf 131956428636204) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 1080989269927788644) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244321) (lf 1153025967607234572) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 6124994650483552600078) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 131950321729594) (lf 1153042462026727462) (lf 127005338427555)) (node (lf 14966939791) (lf 123156979679278) (lf 14966939791) (lf 14966939791)) (node (lf 909411) (lf 1080990362728530022) (lf 909411) (lf 909411))) (node (node (lf 5033385995) (lf 3424615) (lf 1044923081459761172) (lf 5033385995)) (node (lf 96218744414351) (lf 139653010202750) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881991) (lf 112155286782004) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057660081) (lf 1022425977131155478) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182836929063844724740) (lf 10604290106) (lf 7010555464011580047382) (lf 10182836929063844724740)) (node (lf 1564735) (lf 139648580960308) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 119855089664054) (lf 14832853197) (lf 14832853197)) (node (lf 16577781975) (lf 140752723427366) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421577519247) (lf 1035923580733145134) (lf 7010555469509138186272) (lf 87421577519247)) (node (lf 8486466154191170060422) (lf 95661135872044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 64328208785445) (lf 963882478765523020) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195139) (lf 936825693675880460) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3391803) (lf 6493992582353198022670) (lf 106501)) (node (lf 7046897705) (lf 123158993625164) (lf 1153030368069730352) (lf 7046897705)) (node (lf 14027432137) (lf 123156979728430) (lf 14027432137) (lf 14027432137)) (node (lf 1859755) (lf 1022413881831981068) (lf 1859755) (lf 1859755))) (node (node (lf 9887797121270329483268) (lf 3457393) (lf 936845484885409812) (lf 9887797121270329483268)) (node (lf 11215841098488869093392) (lf 1144040758115811430) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882121) (lf 1144034160575987764) (lf 66526426882121) (lf 66526426882121)) (node (lf 974931) (lf 1022431474957811738) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 131951999623280) (lf 1153029266813255702) (lf 1677910037)) (node (lf 12819308721) (lf 126454441230394) (lf 12819308721) (lf 12819308721)) (node (lf 140202833862871) (lf 1117024657037197366) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445854497302812229816) (lf 1044959920468590648) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1318945) (lf 15033475124) (lf 8560172043696106668064) (lf 1318945)) (node (lf 14027399365) (lf 136347495333932) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 1035951073959657558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244301) (lf 6051252709085342334988) (lf 3244301) (lf 3244301)))) (node (node (node (lf 139271) (lf 3260743) (lf 7674701296663068655630) (lf 139271)) (node (lf 3154468875) (lf 123159664697430) (lf 1153035866164822072) (lf 3154468875)) (node (lf 5839151171) (lf 9150566940944269787182) (lf 5839151171) (lf 5839151171)) (node (lf 16175177957) (lf 1022413881966198798) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 3375485) (lf 140750776483860) (lf 2214731791)) (node (lf 12013813906) (lf 95668115193900) (lf 12013813906) (lf 12013813906)) (node (lf 16711885001) (lf 1144046255204073524) (lf 16711885001) (lf 16711885001)) (node (lf 2056403) (lf 1022435873407041568) (lf 2056403) (lf 2056403))) (node (node (lf 972878685320454294) (lf 8925954092) (lf 1153012774407028762) (lf 972878685320454294)) (node (lf 1153025970560958624) (lf 1035945572643422294) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 141302345490653) (lf 1035945568885194810) (lf 141302345490653) (lf 141302345490653)) (node (lf 69826975096895) (lf 140752723673156) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1843361) (lf 117656670355510) (lf 1153018272636338212) (lf 1843361)) (node (lf 44535388921869) (lf 131948912001068) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500754985) (lf 1144037465285181530) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162391) (lf 6789149493632830849036) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253509) (lf 3391835) (lf 936831191234035732) (lf 1253509)) (node (lf 61027123601455) (lf 1117012563281772634) (lf 8560226106682844512324) (lf 61027123601455)) (node (lf 134155184308434) (lf 1035923580129165358) (lf 134155184308434) (lf 134155184308434)) (node (lf 1958119) (lf 124807320944660) (lf 1958119) (lf 1958119))) (node (node (lf 11879587985) (lf 117656804573189) (lf 7010483406417541988374) (lf 11879587985)) (node (lf 31339772813353) (lf 123156980547630) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610379350171) (lf 123158993141814) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023543) (lf 1022431475628900388) (lf 2023543) (lf 2023543))) (node (node (lf 14832328845) (lf 95666437521454) (lf 6125057710773940551712) (lf 14832328845)) (node (lf 15369576645) (lf 139653010407550) (lf 15369576645) (lf 15369576645)) (node (lf 8302034753247350751392) (lf 139653010145338) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9445881521099734106302) (lf 140752723837016) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274378863047984037892) (lf 139646432886789) (lf 8560280132286187012132) (lf 88255274378863047984037892)) (node (lf 121510062301325) (lf 1035953265466703916) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388489) (lf 1080990369439416422) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227941) (lf 8560181039900245147660) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 1153042460281896972) (lf 155653)) (node (lf 1026913085091496068) (lf 112159246352442) (lf 8560081975002093977638) (lf 1026913085091496068)) (node (lf 8117504253868195217548) (lf 1080990361923141676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803241) (lf 131956428734576) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1646737) (lf 3342685) (lf 936833390257324052) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 1144034161180262490) (lf 1153042464174211142) (lf 91277957943850287122169894)) (node (lf 48934106587159) (lf 1116988373421981742) (lf 48934106587159) (lf 48934106587159)) (node (lf 1974385) (lf 124809468690452) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 10603560965) (lf 1153009475603660822) (lf 1543675923)) (node (lf 11511308765289750265880) (lf 95668115832878) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029609626) (lf 112158508154934) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800679) (lf 140754334023716) (lf 8523800679) (lf 8523800679))) (node (node (lf 120957017735308) (lf 95666571788334) (lf 7674584212968361459744) (lf 120957017735308)) (node (lf 12027664485213765386246) (lf 1144039660281905252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859683) (lf 1117019159478976570) (lf 1859683) (lf 1859683)) (node (lf 141304358969569) (lf 140752723886174) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1138823) (lf 3359031) (lf 8559964868217642598414) (lf 1138823)) (node (lf 1035923583015338118) (lf 8926494778) (lf 1153022671488221232) (lf 1035923583015338118)) (node (lf 1071978771065159822) (lf 963865983540707374) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 109412288176133264657432618) (lf 9372063014101892137072) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 3260777) (lf 882795691481792532) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 1035953267681312868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 136347495383092) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818464107210014928) (lf 140752723296278) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10256777027746147745798) (lf 117658348478550) (lf 1153018271696814102) (lf 10256777027746147745798)) (node (lf 1432213954964701238) (lf 15033679926) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15101305037) (lf 136354475212854) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466033208) (lf 1022425978875985968) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 122608365592731) (lf 95665833492485) (lf 1153018272367902752) (lf 122608365592731)) (node (lf 7047028807) (lf 1035923578652311596) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132901) (lf 1117015866581385292) (lf 130307766132901) (lf 130307766132901)) (node (lf 3514795) (lf 6051207673089068548108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3162431) (lf 6789149494732342476814) (lf 1351813)) (node (lf 11879653541) (lf 1035940073407561804) (lf 1153040263674527792) (lf 11879653541)) (node (lf 16175079633) (lf 95665833590830) (lf 16175079633) (lf 16175079633)) (node (lf 1941613) (lf 1022431474018287628) (lf 1941613) (lf 1941613))) (node (node (lf 1215980696489771014) (lf 3424627) (lf 140749836845076) (lf 1215980696489771014)) (node (lf 132503030849705) (lf 1144046255673950320) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101272279) (lf 15033401396) (lf 15101272279) (lf 15101272279)) (node (lf 111830139851395718072385586) (lf 140747823931418) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 10604306556) (lf 1153042460952985622) (lf 3825410069)) (node (lf 17248542881) (lf 963882481047224396) (lf 17248542881) (lf 17248542881)) (node (lf 14967070935) (lf 139646433460278) (lf 14967070935) (lf 14967070935)) (node (lf 1040507) (lf 1022431477373730878) (lf 1040507) (lf 1040507))) (node (node (lf 158331889188880) (lf 126452763508788) (lf 8117504229121800667168) (lf 158331889188880)) (node (lf 15638143177) (lf 119852807667756) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394310) (lf 8486529212276024311894) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211535) (lf 7231844329804901122060) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3244369) (lf 8560262105793049591822) (lf 335889)) (node (lf 26941055131661) (lf 1117010364258517078) (lf 1153049060304551992) (lf 26941055131661)) (node (lf 1728659) (lf 1080987067549089838) (lf 1728659) (lf 1728659)) (node (lf 7584211047) (lf 1022435872199081998) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 3506557) (lf 140753058463764) (lf 5435957261)) (node (lf 31339772796951) (lf 119857371365420) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 117653516009526) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 1044959918857977888) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1270064576834265106) (lf 15033491500) (lf 8560117997202043240474) (lf 1270064576834265106)) (node (lf 14161600707) (lf 123159933337690) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 1026940568519524410) (lf 123710025113761) (lf 123710025113761)) (node (lf 14093884496544365527102) (lf 1044959921408114758) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11208532131) (lf 15032827911) (lf 1153022670682914852) (lf 11208532131)) (node (lf 44535388872717) (lf 112158508154924) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 9150666044325327929434) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326231) (lf 8117360102938608271372) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286727) (lf 3457325) (lf 882783596853755918) (lf 286727)) (node (lf 30239724216359) (lf 119855827861562) (lf 1153022670817132582) (lf 30239724216359)) (node (lf 8707854109071898083468) (lf 131949717749804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150634525732254580904) (lf 139653010145404) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793767374980) (lf 3375461) (lf 747685501624123412) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 126458870415365) (lf 1153049061915164752) (lf 91277957943849737030778894)) (node (lf 52232641470535) (lf 119852807667764) (lf 52232641470535) (lf 52232641470535)) (node (lf 13577312605488510992432) (lf 1022401787874983958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 95668115922990) (lf 8117306065240637866006) (lf 10403111059)) (node (lf 136351858360472) (lf 112160789856308) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725718605901) (lf 1080981565829988406) (lf 68725718605901) (lf 68725718605901)) (node (lf 7986798647) (lf 1022424878693253158) (lf 7986798647) (lf 7986798647))) (node (node (lf 122606352326811) (lf 963865986829303854) (lf 6789149504627947126816) (lf 122606352326811)) (node (lf 14430052551) (lf 1144040759793533030) (lf 14430052551) (lf 14430052551)) (node (lf 811043) (lf 131949717749818) (lf 811043) (lf 811043)) (node (lf 17249067233) (lf 7674485122781442850828) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335435) (lf 3522871) (lf 6125039686479826386958) (lf 1335435)) (node (lf 3825541159) (lf 139646432919559) (lf 7674728336952530599984) (lf 3825541159)) (node (lf 62127843418185) (lf 1035923578652377134) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941707) (lf 1022395190134030348) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 3457387) (lf 936839987327189012) (lf 13624369291)) (node (lf 1450033) (lf 125353252061284) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 123158993141812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445818464106941382832) (lf 1022408385213284378) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118208171532435) (lf 15033679877) (lf 8560117995003019984918) (lf 118208171532435)) (node (lf 17114325151) (lf 136350046027830) (lf 17114325151) (lf 17114325151)) (node (lf 192420910940246) (lf 1080989262411497526) (lf 192420910940246) (lf 192420910940246)) (node (lf 136905641107641) (lf 140752723509296) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122608365592719) (lf 1144009971790233646) (lf 1153022670414479392) (lf 122608365592719)) (node (lf 5973352521) (lf 3624304684) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229124) (lf 9371981929517390020684) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211529) (lf 8559964867118130970636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3195205) (lf 7674638246268285353998) (lf 188423)) (node (lf 15637815465) (lf 112159112527948) (lf 7674701319752812838968) (lf 15637815465)) (node (lf 132506252353741) (lf 1008923975952810030) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194605) (lf 140752723214348) (lf 7584194605) (lf 7584194605))) (node (node (lf 11745239183) (lf 3375481) (lf 140750239547412) (lf 11745239183)) (node (lf 16174686377) (lf 136348502556792) (lf 16174686377) (lf 16174686377)) (node (lf 123709622509769) (lf 1117018059967332404) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007251) (lf 1022408385615937568) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 139648581034110) (lf 6789122479731647971354) (lf 5973155865)) (node (lf 1450145) (lf 1080976071359070284) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 1026932871938015290) (lf 14967070879) (lf 14967070879)) (node (lf 2056411) (lf 140754334236734) (lf 2056411) (lf 2056411))) (node (node (lf 123705863954585) (lf 8926494772) (lf 1153049058693939232) (lf 123705863954585)) (node (lf 13758980291) (lf 131948911968300) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 9372062999808240975958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326223) (lf 8560009903114404757516) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605869320014184452) (lf 3424599) (lf 1153049057485979662) (lf 79791760605869320014184452)) (node (lf 11068532857727317475340) (lf 123159933132890) (lf 1153035866567475262) (lf 11068532857727317475340)) (node (lf 14832836819) (lf 8486529190285791756334) (lf 14832836819) (lf 14832836819)) (node (lf 7449927727) (lf 124804636262420) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 3408255) (lf 7674539171474529533974) (lf 9731956877)) (node (lf 34638307680279) (lf 139648580960300) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 126450682773558) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121131061) (lf 1022408385884373028) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698143899) (lf 131950321729580) (lf 8560172040397571784730) (lf 14698143899)) (node (lf 11953832472922519257092) (lf 119857371643994) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345474257) (lf 119855089664058) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358953151) (lf 1022438075651555408) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013854883) (lf 126452897726518) (lf 7674728330355460833316) (lf 12013854883)) (node (lf 100344827939109294114947084) (lf 119855089664044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205353373736) (lf 9372063002007264231514) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277083) (lf 8560117989505461846028) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 140747017977870) (lf 548875)) (node (lf 88859811120682653817520134) (lf 125353386082362) (lf 1153030367398641702) (lf 88859811120682653817520134)) (node (lf 14966988943) (lf 139646433460268) (lf 14966988943) (lf 14966988943)) (node (lf 893027) (lf 9372026978707803340900) (lf 893027) (lf 893027))) (node (node (lf 1812062219) (lf 3539301) (lf 882793492458504212) (lf 1812062219)) (node (lf 105015240155279) (lf 131956428824688) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151126) (lf 136347495350324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 1022413882503069718) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 10604290102) (lf 7674593214670058078230) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 125354929586228) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305051) (lf 123159932780598) (lf 15101305051) (lf 15101305051)) (node (lf 16712130775) (lf 1022439172344627238) (lf 16712130775) (lf 16712130775))) (node (node (lf 105014166282383) (lf 123156980359214) (lf 8560036935707285307424) (lf 105014166282383)) (node (lf 15503777987) (lf 136350046060664) (lf 15503777987) (lf 15503777987)) (node (lf 1859747) (lf 139646433460282) (lf 1859747) (lf 1859747)) (node (lf 17248952545) (lf 738667307118788620) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597603) (lf 3277113) (lf 7674566188674247294990) (lf 1597603)) (node (lf 7046766629) (lf 981896877879017548) (lf 1153029268558086192) (lf 7046766629)) (node (lf 1513271052884082704) (lf 918829986595946542) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1958091) (lf 1022405085738827788) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 828759092217905172) (lf 9887797105876965343236)) (node (lf 62125695688721) (lf 1117019160351539302) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061472918) (lf 123159932780596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958547) (lf 1022421579353014298) (lf 958547) (lf 958547))) (node (node (lf 963857191877664902) (lf 125354929856612) (lf 1153025968278323222) (lf 963857191877664902)) (node (lf 1564849) (lf 119857371365434) (lf 1564849) (lf 1564849)) (node (lf 140202833862875) (lf 1117019159478976566) (lf 140202833862875) (lf 140202833862875)) (node (lf 136904835801273) (lf 1022425979412856888) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140627843104910) (lf 112159112134708) (lf 1153025968949411872) (lf 8191210140627843104910)) (node (lf 14027399367) (lf 125351036878892) (lf 14027399367) (lf 14027399367)) (node (lf 9003074083391570215076) (lf 9372062994310682837068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326217) (lf 7674539165976971395084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3162439) (lf 7674674275065304383502) (lf 1237127)) (node (lf 3154485291) (lf 1144026464598868044) (lf 8560181064089500958776) (lf 3154485291)) (node (lf 8855446076609772716176) (lf 1008926174976098350) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389501005) (lf 1022405085873045518) (lf 8389501005) (lf 8389501005))) (node (node (lf 6420178585566483398790) (lf 3473785) (lf 1044942872669356052) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 139646903238780) (lf 3691421747) (lf 3691421747)) (node (lf 15101272265) (lf 126452159529012) (lf 15101272265) (lf 15101272265)) (node (lf 2023635) (lf 1022424878290599968) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 3624239109) (lf 1153009475872096282) (lf 12416458905)) (node (lf 17248493745) (lf 981902377114878038) (lf 17248493745) (lf 17248493745)) (node (lf 17114587295) (lf 112158508154938) (lf 17114587295) (lf 17114587295)) (node (lf 1711436586065690716) (lf 1022438074846249028) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 15100813465) (lf 8925954102) (lf 6789194542823244169252) (lf 15100813465)) (node (lf 1794251) (lf 112155286781996) (lf 1794251) (lf 1794251)) (node (lf 66528037642343) (lf 1080987070501879898) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 7674584201973245181964) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384583) (lf 3277145) (lf 828744798566531092) (lf 1384583)) (node (lf 34637904994343) (lf 1035947769988956250) (lf 1153049060707205182) (lf 34637904994343)) (node (lf 16443449541) (lf 9371972905825460846638) (lf 16443449541) (lf 16443449541)) (node (lf 1974511) (lf 124805710135316) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 95666437472263) (lf 6125039690877872898070) (lf 10805715085)) (node (lf 93696104703966975552176150) (lf 918829992099020846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608357357895706) (lf 139646432919606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114405) (lf 1022421580024102948) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319067) (lf 8926494764) (lf 1153035864151556122) (lf 1319067)) (node (lf 13758931139) (lf 131956429013104) (lf 13758931139) (lf 13758931139)) (node (lf 141302345441441) (lf 131956428636218) (lf 141302345441441) (lf 141302345441441)) (node (lf 140204310257855) (lf 140754334384208) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 29140078370853) (lf 8926494774) (lf 8560226089090658467876) (lf 29140078370853)) (node (lf 121510062301381) (lf 136354475212844) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915977) (lf 1117018066946818148) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277089) (lf 7674728317161321299980) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 6493929531958414721038) (lf 1138821)) (node (lf 783718705347707014) (lf 131950455947322) (lf 1153049059096592422) (lf 783718705347707014)) (node (lf 14966907023) (lf 1116988373152989230) (lf 14966907023) (lf 14966907023)) (node (lf 909387) (lf 9372026979807314968678) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 3457383) (lf 140748226035732) (lf 9597722763)) (node (lf 105015105904783) (lf 139653010145287) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804653084887) (lf 119852807700532) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303419314385) (lf 1022431474689376278) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243022085866012676) (lf 10604306490) (lf 7231916392896497319958) (lf 1243022085866012676)) (node (lf 34638576148527) (lf 10603675702) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810651) (lf 1144034160575987766) (lf 1810651) (lf 1810651)) (node (lf 2039929) (lf 140754334040102) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031895) (lf 1035923580867362862) (lf 7231916398394055458848) (lf 105014032031895)) (node (lf 1646665) (lf 95661404307500) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 9371909871923351961676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227907) (lf 972854491231715340) (lf 3227907) (lf 3227907)))) (node (node (node (lf 172037) (lf 3440955) (lf 7674584203072756809742) (lf 172037)) (node (lf 11342766245) (lf 1026932871938015237) (lf 8117504237917893689392) (lf 11342766245)) (node (lf 15101206733) (lf 1026916379263451182) (lf 15101206733) (lf 15101206733)) (node (lf 2056395) (lf 1022418279878557708) (lf 2056395) (lf 2056395))) (node (node (lf 13758472331) (lf 3482023) (lf 1044931877552914452) (lf 13758472331)) (node (lf 91882494582086001678942224) (lf 1144040758250029158) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882073) (lf 125359358771252) (lf 66526426882073) (lf 66526426882073)) (node (lf 974899) (lf 1022435873004388378) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 131951999639664) (lf 7674737329858134196246) (lf 2214797335)) (node (lf 12819308705) (lf 131951999451194) (lf 12819308705) (lf 12819308705)) (node (lf 123710025162911) (lf 131949717749814) (lf 123710025162911) (lf 123710025162911)) (node (lf 9187586568371679461560) (lf 140749837197368) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 158331889188880) (lf 15032811527) (lf 1153029267484344352) (lf 158331889188880)) (node (lf 14564270277) (lf 8321925164) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 1080987070233444438) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 6125039685380314759180) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204807) (lf 3293511) (lf 1153025967741452302) (lf 204807)) (node (lf 3959775243) (lf 123159664713814) (lf 8560280143281303289912) (lf 3959775243)) (node (lf 6107586579) (lf 981880384600621102) (lf 6107586579) (lf 6107586579)) (node (lf 16175177933) (lf 1022418280012775438) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473615) (lf 3391869) (lf 1044949469739221012) (lf 3288473615)) (node (lf 31339638464533) (lf 10603626540) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711884953) (lf 136347764326452) (lf 16711884953) (lf 16711884953)) (node (lf 2056371) (lf 990879885596262432) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 112159112134700) (lf 6789194537325686030362) (lf 1269787)) (node (lf 4765294659) (lf 1080981568917209174) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 1080981565829988410) (lf 123710025179345) (lf 123710025179345)) (node (lf 69826438225983) (lf 140754334285892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15100813465) (lf 117656804573238) (lf 7010591500505180471332) (lf 15100813465)) (node (lf 51132458688581) (lf 136347495383084) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642341) (lf 8486529214475047567450) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211543) (lf 6789194529629104635916) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384581) (lf 3440987) (lf 990874387567788052) (lf 1384581)) (node (lf 25841409253391) (lf 1117012563415990362) (lf 1153043563551637572) (lf 25841409253391)) (node (lf 134154915823812) (lf 9371981913024715604014) (lf 134154915823812) (lf 134154915823812)) (node (lf 16040911023) (lf 124807723646996) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 119855693643783) (lf 7231844335302459260950) (lf 14027071633)) (node (lf 66524279136309) (lf 1026916383156109358) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 1026932871938015286) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523817079) (lf 1022435873675477028) (lf 8523817079) (lf 8523817079))) (node (node (lf 1810587) (lf 95666437537838) (lf 6493992592248802672672) (lf 1810587)) (node (lf 15369609413) (lf 1035953269224816740) (lf 15369609413) (lf 15369609413)) (node (lf 9445746397716005191840) (lf 1035953265466703930) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445881521099733975230) (lf 140754334449752) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274414891845003001860) (lf 139646903238710) (lf 1153042461892509732) (lf 88255274414891845003001860)) (node (lf 130306155323533) (lf 1080989262411497516) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 1117019166458445926) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260709) (lf 1153030365653811212) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 1153049057351761932) (lf 548869)) (node (lf 125355399856260) (lf 117656670355514) (lf 1153018272770555942) (lf 125355399856260)) (node (lf 8707800064226900869260) (lf 126452159529004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063176) (lf 1144046261780856944) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1384601) (lf 3162463) (lf 1044919782924828692) (lf 1384601)) (node (lf 91277957880799342247591950) (lf 125359358771205) (lf 1153049061244076102) (lf 91277957880799342247591950)) (node (lf 52232775721031) (lf 9372062977818008420398) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129722499121) (lf 127558583386132) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 10604306476) (lf 6125057705276382412822) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 1144009973467955246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224362949183415074970) (lf 1144026463994478646) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800663) (lf 1022413883576811558) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521357615255) (lf 918829990421299246) (lf 8560027928508030550048) (lf 88521357615255)) (node (lf 12027736542807803314182) (lf 1080990365010231398) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 827491) (lf 126452159529018) (lf 827491) (lf 827491)) (node (lf 17249067257) (lf 140753059471464) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1204359) (lf 3408183) (lf 1153003977508569102) (lf 1204359)) (node (lf 1384489) (lf 8321974279) (lf 7674701315354766327856) (lf 1384489)) (node (lf 1071978771065127054) (lf 981880382318624814) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958125) (lf 1144046255204171888) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 3359083) (lf 936838887815544852) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1080989263820882020) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211661586583) (lf 8321974324) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445818464107210014896) (lf 140754333909014) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84023517546404981246148614) (lf 119857371365381) (lf 7231952421693516349462) (lf 84023517546404981246148614)) (node (lf 1432213954964668462) (lf 125354929586230) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1810637) (lf 15033401398) (lf 1810637) (lf 1810637)) (node (lf 136905775456473) (lf 1022431476434206768) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 105014031999119) (lf 95666438111278) (lf 7231952427191074488352) (lf 105014031999119)) (node (lf 5436416069) (lf 1080959575597105196) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644037) (lf 123158993535052) (lf 134705812644037) (lf 134705812644037)) (node (lf 3547567) (lf 6493929530858903093260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3350935) (lf 7305658328797149446158) (lf 1613957)) (node (lf 12416524453) (lf 1080976069681348684) (lf 1153042462697816112) (lf 12416524453)) (node (lf 15101206673) (lf 1144009971319914542) (lf 15101206673) (lf 15101206673)) (node (lf 7584194661) (lf 1022435872064864268) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961448974183116652550) (lf 3473779) (lf 936853181466918932) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 1144046255204073479) (lf 11879702673) (lf 11879702673)) (node (lf 14564384969) (lf 139653010145332) (lf 14564384969) (lf 14564384969)) (node (lf 2023669) (lf 140752723329050) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 139648580960261) (lf 8560289131788860375062) (lf 5972893717)) (node (lf 1515697) (lf 981896879556739148) (lf 1515697) (lf 1515697)) (node (lf 140202699612375) (lf 963882476215304250) (lf 140202699612375) (lf 140202699612375)) (node (lf 1007707) (lf 1044959920871243838) (lf 1007707) (lf 1007707))) (node (node (lf 158331889188880) (lf 131950321729588) (lf 8560226086891635212320) (lf 158331889188880)) (node (lf 1663051) (lf 15032827948) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 1080981566635507798) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244303) (lf 7305631306099873546252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3260753) (lf 1153040261392826382) (lf 598033)) (node (lf 26941055082509) (lf 117656670666838) (lf 1153029269497610302) (lf 26941055082509)) (node (lf 14698602707) (lf 1117015864568119342) (lf 14698602707) (lf 14698602707)) (node (lf 8523751535) (lf 1044959917650018318) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 3539325) (lf 5903651740395191353366) (lf 3288604689)) (node (lf 34638441930791) (lf 15033679916) (lf 34638441930791) (lf 34638441930791)) (node (lf 52233044189211) (lf 119852807700534) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007157) (lf 140748226584608) (lf 2007157) (lf 2007157))) (node (node (lf 1270064576834265098) (lf 125353251864620) (lf 7305766421785276301338) (lf 1270064576834265098)) (node (lf 8338874188302428700867) (lf 1026940572411920474) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490593) (lf 1035947767908483130) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457101795695841518534718) (lf 140752723689542) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11476967587) (lf 15033491510) (lf 7674701308757696561188) (lf 11476967587)) (node (lf 51132727140365) (lf 1144026463994478636) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642281) (lf 1080983765658763354) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162395) (lf 8560081960708442816524) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548871) (lf 3522861) (lf 891790796242714638) (lf 548871)) (node (lf 56628540203047) (lf 15033475130) (lf 7674701309857208188966) (lf 56628540203047)) (node (lf 14966989003) (lf 1144046255204073516) (lf 14966989003) (lf 14966989003)) (node (lf 9150666052579047833768) (lf 8855473108646722584676) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 3391845) (lf 792721498568917012) (lf 1138699)) (node (lf 97318524510351) (lf 126458870669414) (lf 1153043565162250332) (lf 97318524510351)) (node (lf 52232641470487) (lf 15032827956) (lf 52232641470487) (lf 52232641470487)) (node (lf 13577312605488510795824) (lf 1022405086409916438) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 10604290100) (lf 8191093041535610290198) (lf 12013723795)) (node (lf 34638576115739) (lf 117658348077108) (lf 34638576115739) (lf 34638576115739)) (node (lf 191321265094732) (lf 1117010363385823286) (lf 191321265094732) (lf 191321265094732)) (node (lf 7986667575) (lf 1022425978204897318) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521357582479) (lf 981880385204600878) (lf 7231871362397781671968) (lf 88521357582479)) (node (lf 15503794375) (lf 1117024659587399792) (lf 15503794375) (lf 15503794375)) (node (lf 1876195) (lf 1144046255204073530) (lf 1876195) (lf 1876195)) (node (lf 141303956250849) (lf 1152999579327774732) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1597579) (lf 3178809) (lf 6493974567954688507918) (lf 1597579)) (node (lf 7046766631) (lf 139647037456442) (lf 8117450194722365145136) (lf 7046766631)) (node (lf 62127843418129) (lf 1116988373153005614) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941675) (lf 124803965157388) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 3506539) (lf 990883183660941332) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 1144039658604183652) (lf 26941189365777) (lf 26941189365777)) (node (lf 8191327264458147414166) (lf 1117004865827602484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445818463007429755056) (lf 1022413882771505178) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 711652314142883974) (lf 15033680005) (lf 1153022669743390742) (lf 711652314142883974)) (node (lf 140200551768223) (lf 10604216374) (lf 140200551768223) (lf 140200551768223)) (node (lf 192422991355994) (lf 1117018059967332406) (lf 192422991355994) (lf 192422991355994)) (node (lf 141303956185305) (lf 140754334122032) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7010483411371519295630) (lf 1144009971924451374) (lf 7231979448788838760480) (lf 7010483411371519295630)) (node (lf 7047094345) (lf 117653515960364) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229092) (lf 9150666036628746534988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227913) (lf 1153003977374351372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3227973) (lf 8117360104038119899150) (lf 319495)) (node (lf 15637881001) (lf 112159246745676) (lf 1153025970560024632) (lf 15637881001)) (node (lf 123709085556881) (lf 8486466139891008454702) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389501029) (lf 140754333827084) (lf 8389501029) (lf 8389501029))) (node (node (lf 96217938911371) (lf 3408249) (lf 891820483057057812) (lf 96217938911371)) (node (lf 16174686353) (lf 1144050653720461432) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930391) (lf 1144039658134208564) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007219) (lf 1022413883174158368) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 95666437472300) (lf 7231844337501482516506) (lf 10805780631)) (node (lf 2105521) (lf 1117004868378099788) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 1035940071326974010) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347548) (lf 1022425980218163268) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123705863954577) (lf 9060712500) (lf 7010510435711887654948) (lf 123705863954577)) (node (lf 14698520779) (lf 136347495350316) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 1144031961553010774) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 1153009474932572172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1106053) (lf 3178841) (lf 693636807732150292) (lf 1106053)) (node (lf 1433647) (lf 123159933149274) (lf 1153040264614051902) (lf 1433647)) (node (lf 14564352197) (lf 8855464071760653877294) (lf 14564352197) (lf 14564352197)) (node (lf 8523735087) (lf 124804904730644) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 3441023) (lf 8559982887014198624278) (lf 10805715087)) (node (lf 34638307581975) (lf 95668115243054) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 131948912001078) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389566565) (lf 747687706351681572) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 131948911886343) (lf 1153029267081691162) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 1144034162723766362) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474209) (lf 1144034160575987770) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358887647) (lf 1022439175163199568) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12013887651) (lf 131950321729590) (lf 8191237164420267802660) (lf 12013887651)) (node (lf 100344827939107644646129676) (lf 125359358771244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404901) (lf 1144034160576266330) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178785) (lf 1153022669072302092) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3260721) (lf 5903633721598635327502) (lf 286739)) (node (lf 88859811120685952419553286) (lf 126452763508794) (lf 8560226090190170095654) (lf 88859811120685952419553286)) (node (lf 16040730767) (lf 95661135921198) (lf 16040730767) (lf 16040730767)) (node (lf 893003) (lf 9372063007504822370404) (lf 893003) (lf 893003))) (node (node (lf 5033287691) (lf 3359079) (lf 936836688792256532) (lf 5033287691)) (node (lf 131403519221903) (lf 15033475196) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110882003) (lf 8321941556) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507191877809) (lf 1022418280549646358) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 945853788618670227) (lf 10603642887) (lf 1153012774138593302) (lf 945853788618670227)) (node (lf 11585104749883086422042) (lf 136350046027828) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890977997) (lf 1026940568519524406) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114783975) (lf 1044959919260631078) (lf 17114783975) (lf 17114783975))) (node (node (lf 122606352326799) (lf 1026916381478387758) (lf 1153012774809681952) (lf 122606352326799)) (node (lf 127008023044291) (lf 1144050655398183032) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 1008923977966075980) (lf 1876069) (lf 1876069)) (node (lf 1157564758855909600) (lf 792710503452540940) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 8560009904213916385294) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 981896878013235276) (lf 7674737344151785357360) (lf 3825606697)) (node (lf 1513271052884049936) (lf 963865983540740142) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1958059) (lf 1022407284762116108) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 855780690384781332) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 126452159528965) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 1117012562409111604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958515) (lf 1022424877887946778) (lf 958515) (lf 958515))) (node (node (lf 963857191810515078) (lf 126454441230341) (lf 8191237156723686408214) (lf 963857191810515078)) (node (lf 1564833) (lf 15033679930) (lf 1564833) (lf 1564833)) (node (lf 123710025195679) (lf 126452159529014) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445854497302812360920) (lf 1022431476971077688) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191210140627843072142) (lf 117656670355508) (lf 7305793446681575456800) (lf 8191210140627843072142)) (node (lf 14564270279) (lf 126450682724396) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 1144026463994871884) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 8559982881516640485388) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3211591) (lf 8560117990604973473806) (lf 1368199)) (node (lf 3959791659) (lf 981902375437156438) (lf 1153030368606601272) (lf 3959791659)) (node (lf 1728595) (lf 8412697177994545545262) (lf 1728595) (lf 1728595)) (node (lf 8389500973) (lf 1022407284896333838) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 3187075) (lf 140750642249748) (lf 1187857)) (node (lf 3959857203) (lf 139646433460231) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 1144040757645852724) (lf 16711950553) (lf 16711950553)) (node (lf 2023603) (lf 1022425977802244128) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 8925921324) (lf 7674584209669826576410) (lf 14563942553)) (node (lf 17248493729) (lf 123159664902230) (lf 17248493729) (lf 17248493729)) (node (lf 9371954918371161194654) (lf 1144026463994478650) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14020088513050675347548) (lf 1022439174357893188) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1319057) (lf 112159112134710) (lf 7674638258362913259556) (lf 1319057)) (node (lf 1663115) (lf 15032860716) (lf 1663115) (lf 1663115)) (node (lf 62129454243913) (lf 1117015867520909402) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293461) (lf 8191093036038052151308) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646727) (lf 3342681) (lf 855766396733407252) (lf 1646727)) (node (lf 26941189316623) (lf 1080983766262743130) (lf 8560181070686570725444) (lf 26941189316623)) (node (lf 1098999269854691524) (lf 8855473078959908634670) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16175194287) (lf 124806381305876) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456909) (lf 9060139013) (lf 6493974572352735019030) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 963865988372807726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 963882476215304246) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2040053) (lf 1022424878559035428) (lf 2040053) (lf 2040053))) (node (node (lf 14832378011) (lf 9060712492) (lf 1153042461221421082) (lf 14832378011)) (node (lf 15369543875) (lf 136354475524216) (lf 15369543875) (lf 15369543875)) (node (lf 141302345375905) (lf 136354475212858) (lf 141302345375905) (lf 141302345375905)) (node (lf 140203773386943) (lf 1022439175700070488) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528894341157) (lf 8321941511) (lf 1153035864822644772) (lf 55528894341157)) (node (lf 130306155323589) (lf 15033401388) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915945) (lf 125359358967908) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326241) (lf 8191237151226128269324) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 6789077437138304417806) (lf 1204357)) (node (lf 8486285992611741450374) (lf 136348368306234) (lf 7231952435987167510576) (lf 8486285992611741450374)) (node (lf 1071978771065159878) (lf 95665833541678) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 909355) (lf 9372063008604333998182) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 3539303) (lf 747687700647411732) (lf 10403029131)) (node (lf 105015105872015) (lf 139653010219134) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881943) (lf 15032860724) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419314353) (lf 1022435872735952918) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1243022086067363844) (lf 112160790339660) (lf 7674638250666331865110) (lf 1243022086067363844)) (node (lf 69823216705591) (lf 112160789856310) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853197) (lf 125359358771254) (lf 14832853197) (lf 14832853197)) (node (lf 66527500640313) (lf 1022418282294476848) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122606218076311) (lf 1080959577006932014) (lf 7674638256163890004000) (lf 122606218076311)) (node (lf 4899528773) (lf 981880382318559276) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 9371927886321861476428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260675) (lf 1044912086343385100) (lf 3260675) (lf 3260675)))) (node (node (node (lf 303109) (lf 3473723) (lf 8191093037137563779086) (lf 303109)) (node (lf 11879653543) (lf 1026932874152804428) (lf 8191291214212866113584) (lf 11879653543)) (node (lf 16174948557) (lf 1035923578652409902) (lf 16174948557) (lf 16174948557)) (node (lf 2056363) (lf 1022421578413490188) (lf 2056363) (lf 2056363))) (node (node (lf 13758505101) (lf 3539313) (lf 140749299908628) (lf 13758505101)) (node (lf 11216124826914795094032) (lf 131950321827952) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1549287205854838808) (lf 126458870415412) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 811091) (lf 990876587061379098) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 136350046134392) (lf 1153030366324899862) (lf 3825410071)) (node (lf 17248542905) (lf 136350046027834) (lf 17248542905) (lf 17248542905)) (node (lf 17114603743) (lf 1144046255204073526) (lf 17114603743) (lf 17114603743)) (node (lf 9445854497302006923448) (lf 140752723574840) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 158331889188880) (lf 15033491508) (lf 7674737335355692335136) (lf 158331889188880)) (node (lf 15638012101) (lf 3892756524) (lf 15638012101) (lf 15638012101)) (node (lf 108203214755541699262988326) (lf 1117015867252473942) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293453) (lf 6493974566855176880140) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335879) (lf 3342663) (lf 1153029266276384782) (lf 335879)) (node (lf 11745452195) (lf 1026938371710943318) (lf 1153042463234687032) (lf 11745452195)) (node (lf 1761491) (lf 9371927869829187059758) (lf 1761491) (lf 1761491)) (node (lf 15906676941) (lf 1022424877082640398) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 3416479) (lf 140751447654420) (lf 5435957263)) (node (lf 11363716797751741530148) (lf 10603642924) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136904298930377) (lf 1144050653250650164) (lf 136904298930377) (lf 136904298930377)) (node (lf 1859795) (lf 1022438072430329888) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 117656670355500) (lf 8560081968405024210970) (lf 50031738707987)) (node (lf 5033746499) (lf 1117010365936238678) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490649) (lf 1117010363385823290) (lf 141302345490649) (lf 141302345490649)) (node (lf 14093884496544902529118) (lf 1022431477910601798) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15100813457) (lf 119855693643830) (lf 7674674287159932289060) (lf 15100813457)) (node (lf 42336231399437) (lf 8321974316) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 9150612001129799385178) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227927) (lf 7010555458514021908492) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646725) (lf 3490139) (lf 1044917583901540372) (lf 1646725)) (node (lf 34637770711055) (lf 119855693922394) (lf 1153049061109858372) (lf 34637770711055)) (node (lf 134155184259268) (lf 9150666020136072118318) (lf 134155184259268) (lf 134155184259268)) (node (lf 2089199) (lf 124807857881108) (lf 2089199) (lf 2089199))) (node (node (lf 14027202705) (lf 125353386082309) (lf 7674566193072293806102) (lf 14027202705)) (node (lf 66524279119913) (lf 1035923582410866734) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245001371) (lf 1035940071326974006) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147495) (lf 1022439172210409508) (lf 8121147495) (lf 8121147495))) (node (node (lf 1319053) (lf 95666571755566) (lf 6789140497428692369440) (lf 1319053)) (node (lf 8412634141899923931268) (lf 1080989265498603620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005126304) (lf 1080989262411497530) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445881521099197104318) (lf 140752723869788) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274414894044227608580) (lf 139646432886791) (lf 1153043561404153892) (lf 88255274414894044227608580)) (node (lf 121509793800333) (lf 1117018059967332396) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899593) (lf 126458870595686) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309861) (lf 8560226075896518934540) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3375405) (lf 675618010907705358) (lf 90119)) (node (lf 125355601207428) (lf 117656804573242) (lf 7674674288259443916838) (lf 125355601207428)) (node (lf 8707854109071898132620) (lf 1144040757645852716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063144) (lf 136354475245688) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1646745) (lf 3318163) (lf 140747823333396) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 125359359041636) (lf 1153042464845299792) (lf 91277957943850287122169870)) (node (lf 52232775720983) (lf 1144009971320455214) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129454063665) (lf 17181728788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 95668115906606) (lf 6789140491931134230550) (lf 5570207763)) (node (lf 16711622825) (lf 10603642932) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 123159664312374) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800631) (lf 1022418281623388198) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521357615247) (lf 918829990555516974) (lf 1153011675298037792) (lf 88521357615247)) (node (lf 98531217821732469624815622) (lf 1117019162029260902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 1144040757645852730) (lf 843875) (lf 843875)) (node (lf 141304358904033) (lf 5903597691702104670220) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1335431) (lf 3424567) (lf 1153006176531857422) (lf 1335431)) (node (lf 2751782949) (lf 9060712506) (lf 1153025970023153712) (lf 2751782949)) (node (lf 1071978770662473870) (lf 123156979695662) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941731) (lf 1144050653250683000) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3391851) (lf 1044925280483049492) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 1117018060839911524) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 139646432919604) (lf 122609976533143) (lf 122609976533143)) (node (lf 8892402629997261095088) (lf 1022405086678351898) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777044238889312262) (lf 119857371365383) (lf 7674674279463350894614) (lf 10256777044238889312262)) (node (lf 12819226783) (lf 126454441230390) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 139653010145334) (lf 1826911) (lf 1826911)) (node (lf 136905775325369) (lf 1022439173015715888) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 122606218043535) (lf 95665833492487) (lf 7674674284960909033504) (lf 122606218043535)) (node (lf 5973286981) (lf 95665833492524) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 1144037464345657420) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 6789077436038792790028) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1153012773601722382) (lf 1105927)) (node (lf 15637749925) (lf 1117004866700378188) (lf 1153043562209460272) (lf 15637749925)) (node (lf 16174948497) (lf 1008918478394589230) (lf 16174948497) (lf 16174948497)) (node (lf 8389533805) (lf 1022439170599796748) (lf 8389533805) (lf 8389533805))) (node (node (lf 1215997189231337478) (lf 3539315) (lf 990896377800671252) (lf 1215997189231337478)) (node (lf 16174686383) (lf 1144046255808168048) (lf 16174686383) (lf 16174686383)) (node (lf 16711885015) (lf 1035953265466703924) (lf 16711885015) (lf 16711885015)) (node (lf 2056437) (lf 140754333941786) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 139648581017726) (lf 1153043560464629782) (lf 3825475609)) (node (lf 1515681) (lf 123158993813580) (lf 1515681) (lf 1515681)) (node (lf 122610245099679) (lf 981896874993221690) (lf 122610245099679) (lf 122610245099679)) (node (lf 1007675) (lf 140750239850558) (lf 1007675) (lf 1007675))) (node (node (lf 1319071) (lf 136348368306228) (lf 1153035864554209312) (lf 1319071)) (node (lf 6107537483) (lf 125351036895276) (lf 6107537483) (lf 6107537483)) (node (lf 8781695141208057757862) (lf 9372026971011221946454) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260687) (lf 7674566187574735667212) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598041) (lf 3342673) (lf 1153042460416114702) (lf 598041)) (node (lf 11068532859376786292772) (lf 117656804884566) (lf 1153030369009254462) (lf 11068532859376786292772)) (node (lf 14430134467) (lf 123156980269102) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 140752723230734) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 3359103) (lf 6051225692985136201750) (lf 5436088337)) (node (lf 34638441930775) (lf 125354929586220) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133398278171) (lf 15032860726) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389599349) (lf 140752723378208) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671579283) (lf 126450682658821) (lf 8560145018799807512602) (lf 10671579283)) (node (lf 1613893) (lf 1080983767940464730) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 1080983764853276730) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304358953199) (lf 140754334302278) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12013838499) (lf 125353251864630) (lf 8560145024297365651492) (lf 12013838499)) (node (lf 51132458639373) (lf 1144031961552699436) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751456828358694338600) (lf 9372026973210245202010) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195163) (lf 1153018271025725452) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 936826793187508238) (lf 155659)) (node (lf 88858040197222780681601030) (lf 15033491514) (lf 1153025969352065062) (lf 88858040197222780681601030)) (node (lf 14966988999) (lf 136347764326444) (lf 14966988999) (lf 14966988999)) (node (lf 9150666052578913616040) (lf 9150621013826612281444) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1006739467) (lf 3424613) (lf 828750296124751892) (lf 1006739467)) (node (lf 105015240155303) (lf 126458870685798) (lf 1153049062720471132) (lf 105015240155303)) (node (lf 52232641372183) (lf 125351036895284) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488242360368) (lf 1022407285433204758) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161207443) (lf 10604306484) (lf 8560027923010472411158) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 119857371365428) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 191323345494106) (lf 117656066375734) (lf 191323345494106) (lf 191323345494106)) (node (lf 17114800375) (lf 1022431475763118118) (lf 17114800375) (lf 17114800375))) (node (node (lf 105014166282391) (lf 981880385338818606) (lf 7305658338692754096160) (lf 105014166282391)) (node (lf 127008023060679) (lf 131951999549552) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892579) (lf 136347764326458) (lf 1892579) (lf 1892579)) (node (lf 17249018097) (lf 693631310173995020) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3211577) (lf 6789122473134578204686) (lf 1335443)) (node (lf 3288670245) (lf 963882479369502796) (lf 8191237171017337569328) (lf 3288670245)) (node (lf 1513271052884082760) (lf 95665833558062) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1958115) (lf 1022399588180606988) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 3539307) (lf 1044926379994693652) (lf 1155085)) (node (lf 62125695688749) (lf 1144039658738401380) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 112158508154932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974965) (lf 828747000475746330) (lf 974965) (lf 974965))) (node (node (lf 7895918115861830975622) (lf 15033679879) (lf 7674701301061115166742) (lf 7895918115861830975622)) (node (lf 139650795946142) (lf 112160789856314) (lf 139650795946142) (lf 139650795946142)) (node (lf 192422991355990) (lf 125352647884854) (lf 192422991355990) (lf 192422991355990)) (node (lf 141303956185273) (lf 1022421581366280248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191075032088930599054) (lf 8925921332) (lf 7674701306558673305632) (lf 8191075032088930599054)) (node (lf 7047159881) (lf 119852807651372) (lf 7047159881) (lf 7047159881)) (node (lf 8707908163813707907236) (lf 9372026965513663807564) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260681) (lf 5903651734897633214476) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3260741) (lf 8560081961807954444302) (lf 581639)) (node (lf 8560118009301034123428) (lf 1144026464464650316) (lf 7674728341350577111096) (lf 8560118009301034123428)) (node (lf 132506252353737) (lf 963865986091106350) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315693645) (lf 124804099375118) (lf 7315693645) (lf 7315693645))) (node (node (lf 10671480971) (lf 3424633) (lf 936856480001851412) (lf 10671480971)) (node (lf 1080961229026295952) (lf 1144050653854679160) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709622509721) (lf 1080990361923141684) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056439) (lf 1022418281220735008) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 8925904940) (lf 7674566195271317061658) (lf 12416393367)) (node (lf 2105505) (lf 112160790249548) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 1080976068271767610) (lf 14967038111) (lf 14967038111)) (node (lf 1711436586065756268) (lf 1022431477776384068) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15100813471) (lf 139646903238708) (lf 7305658340891777351716) (lf 15100813471)) (node (lf 13758980235) (lf 8321941548) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243941) (lf 1026943874973335642) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195157) (lf 6125057699778824273932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187975) (lf 3211609) (lf 720658405899026452) (lf 1187975)) (node (lf 26941189349415) (lf 1026940570734198874) (lf 8191345265104976052286) (lf 26941189349415)) (node (lf 14832836805) (lf 9150611976940543574062) (lf 14832836805) (lf 14832836805)) (node (lf 16175194343) (lf 124805307432980) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 3473791) (lf 1153006177068728342) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 95668115259438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 136347495383094) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389566517) (lf 1022413883442593828) (lf 8389566517) (lf 8389566517))) (node (node (lf 981871590588432522) (lf 136348368306220) (lf 1153030366593335322) (lf 981871590588432522)) (node (lf 11953940559313576148996) (lf 125359359246436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141302345441489) (lf 125359358771258) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358887615) (lf 1044959922079203408) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8338730055520019054755) (lf 136348368306230) (lf 8560172045895129923620) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 126458870415404) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835916005) (lf 1035953273654001764) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211553) (lf 7674701295563557027852) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 6051207674188580175886) (lf 548883)) (node (lf 96218610196643) (lf 126452897726522) (lf 1153035864956862502) (lf 96218610196643)) (node (lf 13624729743) (lf 981880382318608430) (lf 13624729743) (lf 13624729743)) (node (lf 892971) (lf 1144039658134405220) (lf 892971) (lf 892971))) (node (node (lf 2885902347) (lf 3408231) (lf 999887084514967572) (lf 2885902347)) (node (lf 105015105904807) (lf 15033491580) (lf 105015105904807) (lf 105015105904807)) (node (lf 119311441748119) (lf 139646432886836) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856689) (lf 1022424877619511318) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243006692703223812) (lf 10604306486) (lf 6789194535126662774806) (lf 1243006692703223812)) (node (lf 94905178124557991190806554) (lf 10604216372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305051) (lf 1080983764853276726) (lf 15101305051) (lf 15101305051)) (node (lf 17114783959) (lf 140748629237798) (lf 17114783959) (lf 17114783959))) (node (node (lf 122608365609119) (lf 1026916381612605486) (lf 6789194540624220913696) (lf 122608365609119)) (node (lf 15503909063) (lf 139648580960380) (lf 15503909063) (lf 15503909063)) (node (lf 57731139018789) (lf 8486466156383682871372) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162371) (lf 882782497342128140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1153009475066789902) (lf 1089541)) (node (lf 7046832169) (lf 123158993608780) (lf 8560181059691454447664) (lf 7046832169)) (node (lf 12396716465226405969936) (lf 981880382318657582) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859787) (lf 1022408384273760268) (lf 1859787) (lf 1859787))) (node (node (lf 9887797121270128132100) (lf 3441009) (lf 882802288551657492) (lf 9887797121270128132100)) (node (lf 62125695672337) (lf 126452763689062) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 119855089664052) (lf 1777753) (lf 1777753)) (node (lf 974947) (lf 1022425977399590938) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 126454441500774) (lf 8560172038198548529174) (lf 1253401)) (node (lf 2105535) (lf 125354929586234) (lf 2105535) (lf 2105535)) (node (lf 15101321431) (lf 1144040757645852726) (lf 15101321431) (lf 15101321431)) (node (lf 9445854497302812360888) (lf 1022435875017654328) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191210140077751713934) (lf 119855693643828) (lf 7674728328156437577760) (lf 8191210140077751713934)) (node (lf 15638012103) (lf 131948911951916) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 1026943874704900182) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 1153006176397639692) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3227975) (lf 1153022669206519822) (lf 1630343)) (node (lf 3959808043) (lf 981902375571374166) (lf 8560226100085774745656) (lf 3959808043)) (node (lf 6107619411) (lf 8855419035764380090414) (lf 6107619411) (lf 6107619411)) (node (lf 7315497005) (lf 1022408384407977998) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 3219847) (lf 1044943972181000212) (lf 1140973581)) (node (lf 3959873587) (lf 139647037456508) (lf 3959873587) (lf 3959873587)) (node (lf 15101272217) (lf 1117024657037197364) (lf 15101272217) (lf 15101272217)) (node (lf 2056419) (lf 1022431475360464928) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 3624239111) (lf 6789149501329412243482) (lf 14564139161)) (node (lf 17248428193) (lf 1026938373388664918) (lf 17248428193) (lf 17248428193)) (node (lf 123710025212121) (lf 123159664312378) (lf 123710025212121) (lf 123710025212121)) (node (lf 2089087) (lf 1044959921273897028) (lf 2089087) (lf 2089087))) (node (node (lf 15100813457) (lf 112159246352438) (lf 8560081973902582349860) (lf 15100813457)) (node (lf 1679437) (lf 125351036928044) (lf 1679437) (lf 1679437)) (node (lf 62129454243881) (lf 123159933059162) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326229) (lf 8560027917512914272268) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187973) (lf 3359067) (lf 891795194289242132) (lf 1187973)) (node (lf 34637904994319) (lf 1080983766396960858) (lf 1153030369411907652) (lf 34637904994319)) (node (lf 120960776290500) (lf 9150620984139798331438) (lf 120960776290500) (lf 120960776290500)) (node (lf 17114718439) (lf 124806918242324) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 8925921287) (lf 6789122477532624715798) (lf 14026940557)) (node (lf 1515577) (lf 981880386882322478) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 981896874993221686) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007269) (lf 1022425978070679588) (lf 2007269) (lf 2007269))) (node (node (lf 1269901) (lf 139646903238700) (lf 1153049058291286042) (lf 1269901)) (node (lf 13758963909) (lf 15033679996) (lf 13758963909) (lf 13758963909)) (node (lf 9445746397716005191888) (lf 15033401402) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445881521099734106334) (lf 1044959922616074328) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88253503491431971867082756) (lf 9060712502) (lf 8191345250811324891172) (lf 88253503491431971867082756)) (node (lf 114912724033677) (lf 139653010145324) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803301) (lf 1144039664711090276) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 1153029266142167052) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 7305586271203111387150) (lf 1335429)) (node (lf 1035920284480454790) (lf 136348502523962) (lf 7674674293757002055728) (lf 1035920284480454790)) (node (lf 999913480043151502) (lf 1144009971319865390) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 811083) (lf 1144040757646032998) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 3211625) (lf 792723697592205332) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1035953265466703877) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804250415303) (lf 126450682773556) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506789224625) (lf 1022439171270885398) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 117658348077061) (lf 8117360108436166410262) (lf 1237015)) (node (lf 69823216705583) (lf 117658348077110) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 126458870415414) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164312) (lf 1022421580829409328) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014032031887) (lf 1080959577141149742) (lf 8117360113933724549152) (lf 105014032031887)) (node (lf 5436416071) (lf 123156979630124) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 1035951073288568908) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326211) (lf 140746883760140) (lf 3326211) (lf 3326211)))) (node (node (node (lf 565253) (lf 3506491) (lf 8560027918612425900046) (lf 565253)) (node (lf 12416524455) (lf 1026932871938015239) (lf 8560226095687728234544) (lf 12416524455)) (node (lf 14027432081) (lf 1080959575597203502) (lf 14027432081) (lf 14027432081)) (node (lf 1663147) (lf 1022424876948422668) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 3359091) (lf 936849882931986452) (lf 918813498284261508)) (node (lf 11216124826914660876304) (lf 131950456045680) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691900403601495359512) (lf 131956428636212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 811059) (lf 1022439171539320858) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 136350046150776) (lf 8560226081394077073430) (lf 5972893719)) (node (lf 12819243169) (lf 10604216378) (lf 12819243169) (lf 12819243169)) (node (lf 15101321375) (lf 136347764326454) (lf 15101321375) (lf 15101321375)) (node (lf 9445854496202495295672) (lf 140754334187576) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 19327623192) (lf 125353251864628) (lf 8560181050895361425440) (lf 19327623192)) (node (lf 14564335817) (lf 112155286749228) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 123159664623702) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326221) (lf 6789122472035066576908) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598023) (lf 3457357) (lf 1153030365788028942) (lf 598023)) (node (lf 11745452171) (lf 1080981567239487574) (lf 8560289150480558047288) (lf 11745452171)) (node (lf 1794259) (lf 1026943872020545582) (lf 1794259) (lf 1794259)) (node (lf 131957302001868) (lf 1022425976594284558) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 2214731789) (lf 3441021) (lf 140752253059092) (lf 2214731789)) (node (lf 11363716797751741530132) (lf 112160789856300) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136904298930329) (lf 139646433460276) (lf 136904298930329) (lf 136904298930329)) (node (lf 1859763) (lf 999887084851019808) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707979) (lf 119855693643820) (lf 1153018271965249562) (lf 50031738707979)) (node (lf 13356277955) (lf 117658348388438) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 117656066375738) (lf 123710025179297) (lf 123710025179297)) (node (lf 14093884496544902529086) (lf 1022435875957178438) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2617548835) (lf 119855827861558) (lf 8117396144929766834212) (lf 2617548835)) (node (lf 51132458688525) (lf 139646432919596) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129454227497) (lf 9371972930014716657754) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277079) (lf 7231916387398939181068) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253521) (lf 3539291) (lf 140747554865172) (lf 1253521)) (node (lf 61026049777679) (lf 119855828140122) (lf 8560226107782356140102) (lf 61026049777679)) (node (lf 134155184308420) (lf 1080959576402952238) (lf 134155184308420) (lf 134155184308420)) (node (lf 17114718383) (lf 124808529051668) (lf 17114718383) (lf 17114718383))) (node (node (lf 7674638256168252850316) (lf 126452897726469) (lf 7969714098252183502870) (lf 7674638256168252850316)) (node (lf 11511025036863824265240) (lf 1080959578684653614) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 1080976068271767606) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147479) (lf 1044959919126413348) (lf 8121147479) (lf 8121147479))) (node (node (lf 1810593) (lf 95661404307461) (lf 7010501426313609642016) (lf 1810593)) (node (lf 1630279) (lf 1117018062517633124) (lf 1630279) (lf 1630279)) (node (lf 9445746397715736690848) (lf 1144039658134208570) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9408965512754617893054) (lf 140754334482524) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 92370051022980) (lf 139647037456438) (lf 1153049058962374692) (lf 92370051022980)) (node (lf 130305886822541) (lf 125352647884844) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899561) (lf 1144040764222718054) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162407) (lf 1153035863212032012) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p32132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dee7b986c70d9e03e477480e70e363dec1d58149086a218c438c8c910e213029ddc14f01150a3e147821ca773126425081b481f34e1407c87388fb323543ec44df89be022a07cc15301f14ed646e88c10d854ea69ba9377088e1b3c36393a90e721a7c9da92d28f5f1ebc03553b7837a4e3e9c787dca76b3dec79686d90d9e18f4318805300a2015402b8ea51cd23c6c1518f67096209d4244898aa76721bc3e7c8d70f9d4ec62858da6a75f4e1c3d553ad90e223249d5c7f103894ea622387330d3e180c26d808b0c62014431e80550546014c79f8f2d1d4a39a478d82e904ea25f29d3c10302454e9613682bca60b054409647b7a60a1eda9d1c399084d4e86228808aa73f0c84621537f99e24dfc6a1539d85aa0b5c64a482791a2209a9cdc6f1273323449cbc8c30d85206e46e881aa72b232443853938fda4e4646a87c0a71f23243f8532d8e0619a425884af0a4e0dfc3b2932d0b714e3698c883ca7170c6c6a153898c7618c49bd538791ae1eda9c2c15501f303e40455383863a4dfe18f8c2ea6f7014402b8420a6eb18c435286c70d9e4dd29bbc6cf0c621b1c30086a3077e1cd296fc0fb0115265e36386cf132e1cdc39c93770c624b7c9bd86a926fe1b1c36787370c02180c31d8631059a022c975805108414df63db88d70fb54dee300860309aa111c7a552df8d8e1b3c4cb84db0e713d2e5438a890115284e3fb87aa932f4df42f88601049a4ddc31e863106620d141848f4b0d523cb422392df132e3c6c15082731329265e3a4830926f24b4c9bd8a13063e265a3d7c7af022e22c43e9530b80d64c2c439538190e22324431537f9ee618ec0228041080a3d6c72683e314794df631883450d494dee31e863125e2022c02882a88ff323243fc5379955a2abc04553778d9e18c436385f70d4a4dd61a28736a6e703c4045537182ae022a23fc2cd0596022a23bc4770d9611fa420c841108e21fa9b7c7490e2a19dc3bc536d8e8e0c7496b486b91a221aa9b5c15704924da607e808aa6cf211c420536590524c6645d889aa52b150494a48e78e8e0c7498c475f91ce20dc3a1875f0d760c3a9b1d2c511b14d8638186690eb921e61e9864089e721e4279535f887a10829aec3c908014d6e1de808aa6b30f3422f85190a091f9646a87e4a6af1fcc9aad30b00d520c63f888c910614d4e123860c906b221c41a449388ae124a9a8c4c30af54d3e32d86a2a69b19943ae534b8cea1aa2455c8ab0c454d26338877691b71c5c3bb47a18f42236a990c745078e194c99047a78f4e23643a7534781a2108a9a2c37b08014d0e21d8578a6571b34370847890ef23a443b44f38e8a13cc278861b26551d8e3a18762a68319c43be52d78e0e1d8243cc74111ce23ac3d387a111b221e496b533f821604d2259c46108c600d2256c4b30da612b299ec66d0e861c1c190875ea6770f541e880348e9b1d0c3a6933990224cde3a187030cd21d7a99ac58f0cf20e5c38c85caa667130c2bc5331848208ec2d648a58b1e164c10e487d8f4e229431147a38f4621f2997c8dd10f10f2e1e783cb00694b069608878a65b2264476532b8d721d72994c5910b2600d2993c8e110bf22ec42f532591b6237445a53238c0e22ca990c8eb0f4221e447387a711b2142c3a686b309dd4c562c79314a63f199498ec7430ebd4c563159314a63703042104811a61e239a3d2c7a5102122664688898914f229c311531985ae0c3a98bc25705ae0c5a98ac6f70b591d763a1875ca62710a4344531190ee4c3e47488d8a61b22ec4074833860601ac419930b91621eba984c04501420fc405f4201808608ec10053078f9e4c1646b87ee82cb1194280416382ca003c0b1530381be06ea980c6d50dc212aa97fc49509361b8a97ed2fd232e08e48d052fd846a08dc8d452fb8b7e0edc976420183c6080297bd2f723720e948e252f99daa0e7c76b51b5a36a46fc1ce91b8a36b0e8c1d491b4a5ef0eb41d491b6a5eb19e41e48640a5e7004c000836aa5db015497652f180aa08fc04552ef846a0bfa976c21f00660e62975c057076e022a974d1cb0d0e471a84bd09b0ee2425a973c58f0e921c5437152e587821cbc34d860c8fef235c3fb52dd80aa4b72970c23b25c14b8e008800103ee19440fd52e180aa078c10f52df80aa08fc96ec21f003e022a96dc055047a0882429c8d510a54b663a4870f25a91126224808aa5af13c427986b30c2a1d5296ac67f06521de2969c3070612022a968c3c101154b3e967875511b21e9c41b88bf061e188436152cf8c26185c361830f259b230c468883aa59713542bd52c988be4ab6289874b0a624ab2963c681084d4b164748836a5871d0c16b8707062e4a8c3af52c18f4223aa95fc39100694af606882a4a53f16143788651253d4ae63a5851b25714aee3a5851d257305ac2a583d30a054ade2c685aaa56b1f7446487c4a56703440d952b187761cd2957c74b08ca150c956c3d309fd4aae3a584650a860f4c28352a98b1a0dec2d952a78dde19543a752a58e861d843b186af0c221d3a94ec3110d6a4a72951c8eb1073237441c52a185aa0c3a94fc1f50b3d4a7618986170e9d4a6e1de860ca5331d0c43b88790f4e1e8446c88eb0e9a18443ae48a791ba229a94bc6e70ca61d3a94ac7490f160cac3be529385ae0c52303c8e911cd181630280890c0d) (ReplayFast.packedGroup 6 0x4ce029813281a7014406940bf808202fa096c053025916b62c685ac8b6316342d845c98b1e17222e3c58f0b8d17162c785c48b87163c2e141ff808607fa103c043040d080e0218202840b010c102437d808a0df2953c741254d16be2c685ae8b6716342d953d18e824f429bac74126e94d663a593589e37196478d48a580aa229296cc78525b11e5e3cb8018a7cf1c3c053c6f50e6d029606980a5014e190290dc20d0ba6486a9f2d24924861c7491153e3873216441b186e2a7c31b8c08a93daa7bb119c2348034a7b718e431b80ad26514f5633485ba90471b2436887349033014402a82a2891b0b4c3a186f103ea0b744108819108e23a447888c710461d94361848d05e14f463a287471ad54f3e37985f70e694e8e32881f504cd4dd63a287431bd94ce602b84aca563416c13a920e8b571bcc95885aaa5bb1c4c25786cb0e7147a638986f523a3131c39c4f3f8cda19a463c4ab9805a0f549d1473f8dea3cfa39ec73d0d8a1cfa26fc4dd09bd25a60a8814f0e71230e33983c90845230637a845f0dc520de339843d0d511e9e37a84d90e69139e3a087a680db03e403692650be24b6446080451e3625a432a84e7142226fc4f38aa1155a0954377831d23d1139e03b807b00f249942f8807d25ba0b1c33a85cd25b24ce415382a104a218fc9ba8ab909ce26bc18e88c289cf1bb42c286550e8207d416a91d10b3a4f4418e888f11d227a44688837117e1c0c46f83150d861d540ad84e708aa142428289dc95731bb42c286550e8227ec4e78ab905a61c2c0fa859d27a2223c47488d1106e22fc46f92930d861d540ad84e708aa14242828a80a6eb034448c53398dda195493285f10cea4b643a08319064e4ce448c48c38caa1d0437688c3267309548e889cf138647a6334875ea3a309540fa82d526ea4f42461c043118626c24b4c06d24ca17c496c88c1129e25a44ac89770dde255418e9339008a3c6c9ea896491ef0c7c18d89fa913725544a6831b12b10ab62c3866b0e1623da036c0f91182011478d806d27a60ab44bc89bf1362273c32686ed101f095c40342ad81f201b49e988c1008a3c6c377880f0caa0ab44ca8a11155a094c403c31f100d0ab646080f900da203c9e981f5055a226c4c089ab063a4f6a44dc89b23a10ab607c88c100da203c4bd80f927a6474415689d2a3a3010c461c1f523d1203e9e9880f129a4f8444dc31b064228a2407c94d27a64f844ac82ad863e27ea036c8c10e82011478d806d003e01ec18c82ad043619bc44d8979137e26c44e1858504ae0b5c407830e913701b403d801f11820ab410d866f06321d040228f1b27c6230c4ca8a111542094c9508587101f0834385866b107a22ec407889b0ce60a0c9e785ba9187230415693e30caa0b4c377806d00f6007c10d866f06321d04022858523a226044cc8255061e1c2c41b883b11d2234446c88c327b9474646082ad27c607d400f86550dde01b403d821b06321d0412991d1254220dc474867327a147460fa866f0086474450a48f7841a16ea156d3e5055a26ba403c66d0ebf1d043af42ad8caa0c643a080451e3600dc38d86ef13a6279c47b897b04ae0b54950858503ea20dc474888b100e20642ce859f04ce0b74170823707520ab40a18832a79b01149e653e5929e4f8e18c93e18dde1d040228f1b129a25644b292a10c9a1e9a9efc6cb092e1ce29eec7550d86142422a86f508f94f6e02191e8a7b3161444588190b3a0b742e682f70e6d4f5e37693d58c9a1d3e3a0874e8cdf163c33753d38e1e4dda9e8c5851116201c2ce8267279f173415586a4901722ec40551e383ea478a9e6c4d508ed4f2e02080450896102a9e4c673088610923a8c7410ea14a8612b92a08cdf17c4388866ea61f19cc22186a889e3115c29484f08ebf1d3c987875ea78b14a43ae47a78f4e20da7bdc2d90dc53bb63a3825706360c3a460cf7b0b9a011478d8aab0b0a23044b9865125b22b4c4e586f103ea167444588e9106e27cc511889184aa239a40fc2dd112222ec40f48c19ef617c4036801f00f6269410e93c513963dec2f88ab70cd617340228f1b1556161402186f113e61c2c10682d31dda16ec44a889711d2237444588c10b3a1b0c327845514961bd4292847ca3a308348e853c7911e234440453c59396011478d8aab03ea25ca9e1c6350d514f06986883ca72f234422a9396a59b4b3436153bf8a6e15fa9d7c2271e294ea69d7806aa71301ac9d780b8a6ef19c43bc537591d220dc187466f8cde17127bdc6731ef61a8a96dc45f0a3611f2932c675058e1a9278dc58d0de617dc2d54f03a4e649942cb91e881f303e49ba8f1b0d3e3c0a7bdc44315293d9e26384aa9e07011436c86c71e7e258402080431e053d6e45d88909e073cb478182651c993c6e07c8041008a1b6431d86c7080a3cfc51b8041008a3c6a79fc4d508f53c6e7b98f5b07c639323e0c04911aa1f0406149978cd216e23d6c86511621fca367c8c90f5a01aa268c867037a21143fa40f98d8e1b3c9bb93750c0618c49d486a9132e4e2407c85f10b2a1b6c36b863d0d061c6c7b98ee901ce3dec39982cd011613440a88e8900763cfc7b3839f058e081c78d92db03dd284e0358a1303ed4ef644788d111bd3cfe744803b01ce0e64019835f1eb60e941638f1b9d4a012c79f8147043a3c6c174822b1065)) (q (ReplayFast.packedGroup 6 0x1f143ee8122a6b701149ad54c5813602faa61c8890e4151462949450a98314a46e748d58e1a0b5c46a54bfa77a166a35dc6bb061d52f606d80d9233952ee04980c2a973039c06e902ca1471f740904433807600fc01e90a2885f10bc0328432a96f0eac7b754b5908a1f8aa59d3dd095d2ae61d88ab8a963222447654af83be07daa56c52508f152ae0a68132a9530464a53c7cf0fb552963368764a947207416f54a185a651daa4fc2fb05bd52763dd87d2a937194c3a95499821604baa4bc2d305e1204637d8810a92b19e438c83970b85524e1e1860ea92307d4378859ca91f0b4c9cc548d83ea0b72a45c4d50e6952262148420a90f19f43be48118eaa20443b05485a6421d82a1dc6f32875520e377947aa903194c6d0547f8f0a51f6387877aa8ab19fca2a547b8caa1d52a3cc7110b954fb632993eca5334a6427953658e160834156936505dd51de2c3870b273151d62e685c4a8e7228c46c42e385c61c8aa38c6bd11554d5e9ab81baa8df1c3ca36c67d0ef151ae0a88132a8d311e423b94678dee0df2a32c4c328c7117423c54618cfa1dfaa2fc07f08a5517638b877ea8b70d34150545987a613faa2bc14d02595156194877ea8a7095416a8314a8a31bec3739444a89f19343768754a89b1c641cb845d098612aaa25c5f50e6d50ee388943aa89317bc96754478e2a19dc3bb5445a53213bc30a861b0eaa20443ae54438c0e13bc30d875ca87717bc2e185c90c4a19ec998943b0435510625b871ea87f20443a7543d83ce07faa1dc1e30b5950e61bd847ca86f19dc38a83b50786170aa1ac6770e2a172c2e194338482183a0ebc1d70b0150c622e8474a85f04b4258542d90aa212c1b6542b8482086aa14c1eb0435509e99784eea84b0dac428806aa8471ba42cd5421912a232aa0fc525080116ae2fe85aaa83b07642c0541b8146034aa0cc7a11199505ea078734a82b053c0965413888a15faa08c1dd25a5503e1268608a81b1ba42e88720a81709343065409854a0a9c12e821ea59f197496754078f56205c15e54058a461602a01c3d308be146c27f54018dee4ada9a2c43b0792197428f9344a7ff19749a253fd88760f2420e53fb89aa1cf29fcc2c50582022a28cc51908be13fa9fbc32927eb19fc3be53f38ca61d5296bc65d25ad4fc638b92d4a7df1b9c9f4c6530a164fa49f6d3110ea94fae24c84e0a7d3115c28593df878e13ba9ecc67d0a7a1dda9eac51709fd4e9e38b854d132d4e261218206a65b092c3045317821604b296bc6f7259f0dec95b42bf8f56205c15f52c3895a12ac234812ca543095c18b529d84961832949c70f132d107e319841e95730d7c1cc49978cfa1dda246c705091923a637893d891bb1d0c99648d780724e2246ac741259d029602880a491a3008c55c48cf8e824a722d5c58d0b55232618e92c2918f161c9ea48c58da64f7a460c74b118122fe3a392a09177012c9d348b98b0e265a147c055051d13c63a184f091630c6c98b48af8e864b5a2dec5870b790c4e3a383128b3716142cd45b98b0e16e20fcc03d03f107ee01e81fa83ef00f40fb436d807e0db21b5c03f06d50dbe01f836e816b00e405a40b7807202da058c039016102ce01c80b2817300e405c412580960492091c04b0245049e02581268243012c090411980760462062c0490189030e02480c2818f01240634211809a0842109c04d0425083e026820e823b00ec08e4371807e0dc20fec03d03f908560268214823700ec08d41178076045a454c74725250e160278384870f013c1c34383809e0e0a1c4c04f07111d863a187608b77161c2dd488d91ba2232451c8e911512256474889490d323a4434479d91621e72427c8b1109d200e45888028ff722c43fd47bb91621eea450c8b11145205645888148f8f22c43e348659162219242cc8b110b11e6e464879a90af2324450484d91922132400c8c910011f7646487dc8fa323243e848479192215a415c847105520864238820901b211c40648ab917622aa447c8bb1171222646888ce903b234440e488791a2223a422c8451111220e422888290a321144284875908a21d2433c84510cd2176422885c902f221c40b4805910e20123fec8870ff91e6646b87989103235c440484b91ae212a3f3c8d70fcd1e5e46a8796910b2354442484391aa210a3ffc8d50ffd1b0e46386c2915b231436148a9917e1b0a311c8af0c451ece45686228f6322a4311406b8f6601aa3d5c7b100d51ea63d5806a8f3f1ea403540198f3e00623cec79d00311e6e3cd80188f331e6400c430f8e8e0c3a18bc747062d0c463a38310862b1d1c18a47558e821d523a9c7410ea54a5e3a092968ecb1d0c3b244f78e8a13da277c74509dd13d63a284f48b3b16142ce459f8b0a167a982c05326094f4e3a493d2a6ef1d249bb48c3887a230a41bc65b106d4f2e32d93caa6831d249a053498e924d2246dc74911b54cc62c69330a67f014c99f41658e96059297dc24125f54b9612692e4a5ab1d2496a421b80aa086a10ec0550439087e02a821e84470154111439980ae0e623bdc7490ef51de63a487788efb1d243be47778e921dda3bfc7490efd088602a82208a071d2c28145018e961402283c74b0a0d13fe3a584fe8a0b1d2c28241ef8b2607ba1b2c59106c9172e2c785ca825f014c097413180a604c209ac0530269) (ReplayFast.packedGroup 6 0x45a968c0fd25a1578601f83a726a9577e04980c4abbb122475055db81464ca2a63c0d9298d398606c8e60abb31a1c76b55d7828a3b62aeac3e301c602e2665c1391993040c0904cc78b1a163c6638ccb0ba63322ae3c11526515716ae28f57074a3dba9d7d5c7275e3bfaae9c69d0c0957460a481411d01573e07595cd8136034aae5c0df2b93024405855b98b1a164ca654cd1ab723342ae3c233045a3baaae2c3ad07523d3a509c1df14255706ae087a8ab87037c0738e42a9df1f3ca7755c18f9e0472adfd5bd1e5208a478a55bd846e08b47825517876a545aaddc69f281d20ae322882aab73173c66b55b78ba2333a3dbc7b7037956d62c68593299156cead98def0bb637e2ad9c5d10ba637c2ad8ceb11d520b6c73655af8b2e3b4aad6c13b024556ae027804b1d3156a636886dd0962103c25755a78192108aad1c58d0b26567e1238202aa2f163c2c8849907314c2e9c380b09eeb0fcc74fc3b906f939a677f8e8505b63ce24e4c3b901ee0fdc22949c181ee545a450cecf1d920b6c73747279ec23dd42448e9e8b8316342c78087010a1822254c6650df64c72252c5291aad0176025805d20490ede98584bc80bf189431682a480bb39a4733804f009a417c82383b70b7e1704252805d0e6a1cdc250872680bb399c734804d208e013c82f83b70b821294086805d2b4a419202ec9c10b2a0134823952920ae399c734804f20be0edc2e084a5021a16fc83585b500be017438e85e7114221cc254959f0261270602690472a52415c027905f076e16fc8358201208227044e49064ab3707ac16c49c1809a411c7338e69009e417c1db85c1094a0434ad244a5809e417c0269047076e16fc83585c11cd2399c36686f50dee54a410090572082569c83294fb20ba165cad089c0876f0134823804f20be39a473395a3043e00bc0f583b7094a566c09843b7809e417c02690472b46087c01795a520ca4b8482086f50dee54a482b95a720d60edc30555a78dea272638e89c8ab4b05442508130ab47013482392e12082013c82f8089010a568c83284a1073200c409855a3809a411c11f9057048241ac25b871d0e7a27264e495a185b6404aacfc05b00be054426090648953013c82f805b00be120425084bf20c9129625284a90dc556760e187ef0f9e0462acdc087010a4bb2accc23f043d565e0f181feab2b08f412585c8a857172ca1585c2ab2716cc12392b6aa8f1ba4aa355918d321a543204515879a1454281558f88ae13daac6c6ab06a21cf2ac5d2d30116180c39e55898e0e4c72ac3c3cd09fd561623d83fd08f11fae3e387eaab0750fc3ae46ad88fe1aae35686250d55560632d844b0d454c4698884f4aaff1e143bc557d8eaa506438f557b872e5254ab784b50b964c14120802f043555e6ab08688aaef0dfc214841caaeb053c0995573912a2362ab8c8e1111e1a22aa7c37b0cba553aab7c3970e3212aa9e2c705278955b6214956b8b9a1a22ab4c5db0e3d4bd62c792f4aacf4d9c478931ca5531bdc9545545aa8a1c7a40dc81b1199559698e861d061d558e3909561911222daaafc7190b85133e0e584cf0afd557633888daaab722ac45655598a7a511aaabc1cd2825555616988a2aaa71e8c4718752aaa30954187482b8cca1bec2ed882b2639553e21d935c911b223445a554da98623b2aa5d5450e414b3e292837b259e11dc23e83c32a93117427055478bb6166aaa2c88d1199550e32e840108124adc07b85ff0bfa022aaa0c6ef0e9d4c8e991875c90574c8c34442f5855a083444e882b05e954fe22980f1084d1c9639487250dc554f60338069060254bc08c553b84fa083aa9cc2db03ed1cae97a83988e4f053c395872702620436087810d0dc554de42e87caa8af00bc0c69456aa4f549c3cf553582060462205c60928f2183a201c40b0c56100aa99c0e709a210c2a98c11905fe54be41a87d4aa170e741ad81172a160daaa96c5b7042154ae0738863086154a60a7823f0615549e3ec8120aa4b037c01c804b02061eba9d6d3ad0979548e39983c30c1616cc39995050cb2182a212c85d0fc5107e20f8424aa4319dc3bf47bf86d621443df551f8c1a547604284e0aa3703f4229551980fe1382a8bc3f908a55456a7f8452aa27048400a820eaa23117c28d816b0a0114661e68518aa1f1b143698478aa1b18943198406aa1721443eb550982aa1382a83c68725210db62e7836caa0b1ccc306550381261f02a80c3a30d9d53fe1f783fb0c8153f6118803d009604f49aa47fd828a040c24481248427077c0308063100a20d43fe8213060217440fd54fb88da11cc37154f78272040c08b94f7018553e61e48406a98b03aca6254f78fa21f12a7ac1110dc553ce0818116a9c7040ca7154f183ce080a3dac0b10f821ed22d3c5a70c1d1ef6033806500d207dc3fe87d50f7a53be08c800f016153a6033806500220054a7454ed8102111c30454eb8f7202c2a74c0b129cf527408b54e5820a045aa71c8bb29c31f6ca6fc7cf022d537600780b2a9b71ff43ea54d985d2077c10954d3811e534aa6bd3870f85529e08c94a70245535604780c4a9a7030ca6987c28fd304240b081230fba1fa2a69d3870165534635b86bf299f4c74a66d2a3061d52ce1e9854b0a0d4afe9ee94b3095604ac95f54cb8486080aa64c2450405531e09d94bb0212))) (q (q (ReplayFast.packedGroup 6 0x51d6986888f05061a2c1049474adff19dc38a85c4adfb19f4b77552b8d9e54aab7dc53d28c15bbe1e496eeadf3097410c81ee87b30f6434654f9887653e2b7bc03102dd5bd6089816ea91f1c04a4756f381ea02faa10c20d28415bc62e9868aaddf10ec21143ff8da6141a1f8c3f107fe1902b76c6450bb6551c446868aadd70f249a356e98c4a18cc20056e78cce1a2ab2fd65f00d55b962e681f10b590e5602b83950069225644a88b2adc7174c70856e180a601440da5301a6024c1425a56df8c1a16b2b6ed5930c1a4adab6dd6d301120ef40ff85aca8431bf433185d30b76508439056d98c9609a2998d3312daf16b494d85b2adab14fc95956d38b66564c0ff53478d024d1aa13d3c508ae14a4a1388ea825f053c09756d18b9a1a2ab67c0c9083d113632686ed0b3911262268448ad6f236430e96b6ad9b1bc42ed96c4aac7558c34556cb84a60abc95393a32d932034472543fa87e4c729d0c44f27415b1eaa09363117d554616a9550ad8b0bec3808720891b1614246561982825862ac5c78f2b15545607b9514aa871bccaa152bf8a9e4afa46ec58711b902ae31d80aaad73191cb5c55f5846257d29d6c149275912fe0a284be83f30e740fc55e7809e579ab61c1412bc554c60a19530a59f1bdc96753e380ae4f8aab3c7072acd5aa60a596a8a9a7035ca69567d8df659f2b60c13b037912962528d60aa4b04eca925523849a548aa8fc3c32a3d0bd638582f4a9a31864a6855898cca5622426c3af10995a4e0a19692a5bf014c96f55fb828657eab5fc0dd2975583e1d4960eabfb04fcafe56bd8282045aa96c22d2a5954e61189538aa0b0934a8244cf8a76133aaabc53f2aad503637e940cad5f0544b57562b82aa58aa2d3c2470b4d595612696548b7f09042df429587a60a52a57c227295d551e3229546a9ab035ca6a54bd81ba52f2a5cc0e9297151263799448918f1c0c46348bb827222ea45cc70311710a3e11e828e91631d1c45855cd81d6573202ec04900b9548638a952081f318a407c56bb8d0203441545567863a559c47340ab822602ac0b756b9a87e5622b44c70f2d115ade962830ea5834b043b256b5a63216ea9b8c6110c2e533a124c24926e15ace1be802d017d5ac612181fead5f128c09856ad875603a43cf56ab8dee16c2b54c71d0605172638c85c8ad4f00bc09856a58de616b2b51c54f09595a8633986a72d3f18ac211569d899a12b2b4dc68108415a660828145022d21360a5871d09810dae01f884d0d9e00341b556978c6a18fc213569584ea023cb3694d7018953a6a7487bcad270b6c08e54d387ce534a034d4350c09019e033806500d15a4640a87f2a5a3092c96840a9815602a4320568f887a1812b3ac6f72ce95a3607e824b0d3e0b3ab45c0fb08a51f063e081bc87d3194c1e3850b07d14b7e0a692dea6ef1c5c9bb56898f024d22b43d3250d195a1636586d30e7123162568713118a12aa437d4bb021221baa8cd3910fb2030c0078120854f020ca8c429f854e18d414f56838b0e198c43e568191c23d6c2cf535b8cb6092c34f935b080159fe3239540acfb1b9cac1567b84ae2322664c103199159e609c94f2acef1e249bb56758cb216b2b39c101022d53d6b0f83988227044ca7a567187ca59b6047966cacdf1814954c65d255159b606b80b2acd713942955669807e0e949aa5667837a540c3f656658f6e02cab31c3b50115589609d9624acc3013c9ab565f90ce10c2b2ec3a926ad596e04880e327525942a7bc08f29ed596641a8304acaf0dbc4248853070510962128386a9bf1f7c42c838290df4ad409044bf897e537c437565582ae1ccc18545bf8b7e087ab29c35b0705594607183e30165593e0c88132ac9b0614096564b812202cab24c1412c61591e38b854d28c159162728b62ac87093404554e18a36117c28247e1860620d43f04cc982725384664564181ae534aa4cc185293158fe04780d7018558f62fb963b8cb21a92b1cc10d025d20c60dd8831060558de3e79632ac6b055c97853d38f024f4ab19c7ef038958c608195e2ac5f0664b05562d848e4baa3e0c7c10fd91f2e3e5939110ce1fb421880670379251e4a58947011558ae1df857109c158a60279500804b0074012808a8047079c16c401b8036008c045561b873e10c2a97c19d2c3553be9c394ee8f7f54bc08e4017802e003c1f387bf0165589e03f80832a915896025935686c30d841be47f98e261c441cc41f9809e0d6ca12406980d20994a7481f90ff21fec3dc87d30162003c08b5623849a182ab10cab92c3f19e42e2561d82825392050c09f01421902b0dc49d2c15586601d81c50fde1fc43e796178d9e002408b561584fa031211dc23b2b2d584e04281328f5f00ec3d75611807605141d587aeac1f0d6c2db8384ac1b067ca0d560b82a25262b04c45d0969581e1df856f08a558161ce835b07060dac4258854ac07107c1e4841d2a1a573634095ccac031b9c3a742958a9613fa146c28d052a1902a85c1052a1557fe0ce9498abfb122409155fb820a0b6c08c55f9810a021c2df860c8b4f0ef42d355f7809a1eae3d595f5906a0bfaaf9c13b02124edc09055f1820a4ece0a28117276612f2af7c10b260907ee11381df03f557b622e84c72bd71bd423d55e98272538aaf3c85926aa00141c155e581ca4d5aaf1c1bd260e) (ReplayFast.packedGroup 6 0xeec022805101de0922bf7c3c9087a1002bc6d48303ea5e3446f534f887a19cc9a757eda752572aab5c88f2ad55fae983811cafc7196cbf157e982061ebabb4c3c711555d463289750ae731634bb456a98a7a5ce2a26c2392d5114d629b944c8a2f145c29a477b8e2e1deab9bc65b2e6d5c1e2a59706a9231944a48550587865412a93c04d2a4d57de01e95f6903f1944a4881f5103d5f9e32d86a4afcb1744709578385ae5e0c77647b1a8ee1ec2b97c7152e5d5f8e22586a8960b0c6c582487b90f621fc9cc93670c420c52bf0c67d2529184e3099540afbf10ec2be54598a925162beec789268155763c4955c8bdb17b42d757db81a24b1abecc31b183d5f5e086812c8a731e1c29c57d58f164e9abe9c32b2c8d5f4638b832b0ef53bb616b8eecaf9f07649a1c53726855f360b581ae8a7314e4aae54a78206529abe5c257061d379638c8de4af934ef43aa57c786be0df2be2c7d12cf15f0e3398420a8731bdca1c52b3838e0c9c2a792b2af83199434457bf8c922f8abded49516ad5eee1e48408af734abc2705691ad2206eaa20c6f725ae0dec2e6944108e95ede1e9850690f31d2c43c457f87464d5a282c7930afd05b63a583d310f214140b693289e7f076479f57b38dd20b5c17d81f52aa25eb6bc6883aaf43153cab756c58dd65b12276c6bd09da1d1c12a864b115555a63749568aef7110c29f857caacf0eec23e53518a424d4279fc4432f59386626185370aed3716293876499a71a04bd8483f8a4e500a241c83f2f66120c6614beb875e1b3a41fd7b309061c0416b94cf17d620fc0ad8c1d15d232de0e797a0907f120cbd992c9196e1c0416b94cf063a0c449b3861b11e212a498e936d266e19842938dc5107e1174261956f19a52fae96497b309060954448956726ce19a4478936d17d632dc6e2c5270a522e24a268b5e97d722449b388f126da149c12a95670cd2199433092c92f661c0416b94cf17d614a441f845d098655bc79f8e1901a20c9c3c982c700be5dea41fcc4f107e37125f5c2552ace1984bd9870105ae533c62d8beb107f03441938793058e110c02f86a88c374d9c478883f0f46115c29487650c3613da2bfc44b0afd5ed631f82a2af671c04373979689071bac24157ad8a2e5eb2bcfc45d09865e7abd8c0d105455346261956e89071c0418e82d70d8653444448827103a0becb6282df0e460bc408183af09064eca6f2c39709692fae5f58de50cf7095433d57af839e15f2bd6c5310af95e5e16b831d26e21d3cbcb97988cf71994ab345c58e3219ec2e257ab810201fc185457f8cb64d2a1c7c719071e12aa267c53b099e15fc265847eaf53148c225857ca96b145ca5a567b8cda59eabd3c15b2da95e960b480cd03655e8e0b3812b03615c7e38f8689096e5c7abd0c3272da95e7e38c84aeaf3b174c45c579b8a2e4abaa4bc2fb292d5e669b8943eaf2f236430e92c511cd5e5612b864d2f21557e33d955eaf27174c5b8573b8fda06fa1ffc54907a60ffcb9d5791861e4d8c3aa578f8f124e9a772c1c11dc95c0e2ed9702ad731994b5c578d903a0b72bc5c6470ea95e2603f82ce87230e441b2578780a601440d654a3a946237a0e0c15d02be07028edc1f523b55e1612a9566af07083441d882705dd1e762e9870111322224b8882e50e4107063ce87f3037f06fc03081c0a96705aca5952ab82d64aaabc0c10d02695dfe2e988b1271a0ab2bbec6752ef74994bbcc29f04825022badc1c72eb55ddeb8088deaeeb176caa29546aee71c641cb956f2bde12d2bb8c20d2e215dbe2e985b8aedb1bec9a6576b8cca4f12bb4c58f0c0a3e129e3d3c727455d9e155976585ee0d62bb1c31f09514d2e163934aaec30b5437d94cf863e19b412b94ceaebf034434093470c7e0a92baed2c511155d6e0b597598a964acababc2c7053d4e3e9c781268a3b147495757558cb24ada281c16b0a055d4e2e888c6aea31744a48480784aa1954403574f8bb637bab6fc2d528e65502b6dc1ff2db65b7aa5ac16b0a8d14aea5a852aae9b1c5c371450387a6152c28145478a8e0592a15c3970e3219e4a15574b8bda5252ba4c0d1053d5d1e21e86a68d871d0c36157218e8e20e4b905745a722031aba1c66d26395d063328647287d5cfe06881b4a9a320ecb9f46c3a9a21b0c9cc93672e7f23b4ab254d18c425342145c0c1051502d604780d701695cf632d804500825cdab9dc549132d1dee2a8877aae435c849da57398aa615345aa5737887a5cd61e48404ae6706b43b881aeae1b040c09c970c865b0cb4b98c55328c1300e5fd85d1180555563809554ae5f19dc2e157298e2e19fcb94572d8aa65482b94c5512e515cae02280430b655ca6196877eae4f01bc01a43cd879a101a410c82111c95c9631b86e2ae4705ac28b9708add714fcb7557218c421afc187571f885215e2b8ec3ad26ad5c6e37996d2ae331a0421156eb88765baab8bc7110b855a9632e96a4ae2b015402b85ca9007083c40187deade3198cb7843eb8ca60f1c1f5571395721072b88c6630ba61bf42dd570fa72606f2b32c09101be5992b86d4a90241567608281412b395c2e2e986fd0e415c062c39700ae130f4c29885029ef700c40198f7aae0f0f4c9a3453582d614d428048798d0221e2b82c68108395c0eaa3888d911a1a2228ac53502d61452b80c7092731)) (q (ReplayFast.packedGroup 6 0xca429e93f49c0317c4b8b4dfb808658b26f9c05300ae12d26f1c6d5260136b621d84029b13121424491469a73023c3e04cd780ae598a1c8c3c906e60e42660c15b2565302616984572e012e366048b8c851314f46604281851218741404c0989d63024bf08e2298fb19ac9e04c0989d637cc63e8c092dd636b2604cd8918120c7469c4c0989d64b246f18e210a16302432a8d8904aa2dd466b4df39c42302432a8d891bab095418f8dbd8cda1ad230dc7050c35368e28593f29aeb19f42134d2391d618743b24cc18f16521a632c3c92e312fce1d9839896eb0b54377979091ab146c3a5c45f28b113ae70386b309d6375446a851b28b1141e3a597250a0d23c6381876491cf1b4c27d877691ab13ac22f8dd489d713ac70344ff8b1e1c641cb86791bca1b8c2e5810d2b35033e1ea80cf084d13ae4788d751a460b5c5f986b311aa368c12a852509d60c549b388e529063302275c8f11aea2fcc4738e010d66195412a8b7506565fdc6fd8c6509d6154c27f926e98cb35d43a3968311b21d4a478cbf311ce380435986551aea095463284e916ea0cac478972d1bf523c66ba87472d0623644784c659aea348c16b8bf30caa095418a936711ca23c2273c4e70629239e6ba8d2305ae239c6ba8255061e4d9c472865511e3550466048e78d66348c3c48d750636608463248d596ea142c47388d52fa636f246ac45711a9239e3778cc091ab35d427f88d51a451d7e2c7858d0c151ace359865517e51ace7048d75304e1aca361cf5b29211acec148e011c1235d43af861d0cd21acc6fd8d2305ae1c1c47386c326ce1bb447288f11be61d4c952974b0a1236f429497ad1ba91d7e7048d750d6a5e646ba46b58ebe60ac35a94ccb0574c74357875eb053382469186651aea0c74383931d11d61e84b3f8cc0ab130c74ac45827863a348ac12c6470e9d608e3839564b03f193c376850b0ea95eb622f829516e913fe18c867d0aa61df4a9087891c020c646fd84ff19814f0618d8eed041a4f0414144ff9c0e191c6ba8d232c8e36f437784ff2f3309545f948bf85aa22fc37797acad6f0dd423e544588ae14a43829444a6e3027401a46b38d821acc30e861109ce0c3a6e2d3712f325adc3a744ff8e12161c16b982308aa115c6ea83d3303e382418e88e70cd25e449b3850911e2371427f581f87a61524a2c85070a12056cc0f8754b0470b5c3a088a311b21d3ac10d3f70aa62dd2ad3c43f2b4d607e9b183148f374d8cbe5405b8fa21e6c02d8118b03b4d8c9eb581b8802103c1b24d658a463592c0cc63f0801605e919859723b16056a0c9600afef154cbfb5813839e06c2ba9c37f0ba222e2989d313268d503647088df26322224ba982e5281934666b584831a316046339841cb01f09ac0708266a88721dca21580d9a76120c6c557798f260b1cbbc580b8a6e12aaa58c6fb2eda52c4ab45809a92a0b0a454c25511511d8e616831d18811aee3b187610c3a1aea20bc63f082e0aa2c03c2ab054950162259404a953040c09c94a8b00b14fc20f52cd8e860b5c96688e6b007173c9394b878b9e2e1ac00c6650ec55ffe2a98996affb1c1cbcb57fb86565cc2bfcc78b25a95fde1959520aaf719e4abd46978d2e1902bbcc4430d555bd698c85b8acef0cacb3b56a18c561072ab9c6fd0c8e174cabe52c18c8e5c44ab9875489e314a496084f0aa9b1becaa6976cac87135437a87388b571bcc338870f0b55557633e841caa9f10749eac3b507314f3e389873aa6d7501c11a82370e4116ae32c85f72c7a4f3c2d586a326d61cda6c3c0a92de93616a4e96789b07042c6c0c0a302dd35c6225840296730f04b2142c385862ce26b2c1d92fbd35661e997da9a9b154c9494ceb8e0a4d32161cd85058635c264fc14726ad145e19593d28a2b117c9ea42c385865f846c342c38a2e353416185151ac930f626a858085870b0c6ac8705193e35ec37685290a2e353432696eb187a19b4ac145178a2e327c6bd86ed05863564669c52927d1327e29082c31ab21c1429f92c91aca14a4aa78d4d2642142c9a6928d1b021e349f78d828a2f5c8c6b242c38586145c6b842c38a9e0b0caae8d86942f1e244cb42c399d61c1c339854f0586285c475931d267a0c6461e80d1058e5de466996a0942f36140e38a170a1235c43c9977a942f1e84a278d7b11b6353464f93f291b719641e4837b087a507a28bcd811b0a191c29d97d31b0e36046c288db187a33ac99e8707039e4d4428b87911b05236e1938d8511b630f450b92c91aca142cb758d4c942f285c64fc6ef193d285ebe98d870a761d0c1618a15142e1d5446c8877039e4b246b280d10d025bac65b81b51a9a056c09483c709ea1af443e8251054a4fe422094098716107a46dd7d31b0e361429d81cf2812360c3c884cd0af6327c28486ef0eaa236430388daa813073c6c097d31b0e1bec28b88dba67a33aa28bc6e70a760b0c47788ed11d6223c44487a10eaa1424b8f85cd0bb635ec22e92d71a9a142c28b8d648cc3117426384ae85870b0c6c086650cce361cb948c3c858719841618c3d0cda361c2a8878911b50b0e16180d10cc20c9c16394088587153c33082c319a7110c6b842c38586034421196a10c7e09046694555883a1084068855499c7525467157f5a9624f12bf9c70f0efd284e1138a12aa271f744009512afe3) (q (ReplayFast.packedGroup 6 0x4c64444936b0b7a0e8438f45bb9a860a042c78d370b1a34c4add86d10d92173c70885bb0dfa1c246a08d11098e1cea708c2811e520afc18c862f0c720a8478a8273186116ee2c78d370cc6163469885cf041216ecc2288968503350c2c68d310dda193431782bf063218e4bd882a118621734666834f27ae23847ad930d111e11342cd8e8f0b1e34dc33597b10b9a27e44fe82bf2b76163469e86050d161a2438d822f04e60e9478382811d95333615f83190b1e164c666822330b230c2666d5bb057e0c64368862f0c72189c36482a12f621cdc3528322857f333415f8e110f22349a708c58d199a0afc2c78d411c221814747c7931a4d38462c78ccd1a6e163469885d130620afe66682bf0da256ecbf68d26857f163c6668d370b1a34c46a085d12e723d2419a858d199a34c46a0858f1a6e1744708862f0c4e1a0cc1986a92f62533411282471d1e163469886e90b1e34dc2e889f913fa56ec7958f3d1e023c647738f7901ca051c6a1864d27ae23847ad859b074e57dc0fa82be9d1f163c6668d370dfa163469886e90ba212dc38f88cd0f424f5c6a14e1186663d22191c58f1a6e163469883231a8133366668333069a3d22181c6d10b1a163c36483030e6d33562c78593047a087a666cccd0c5e18e466a83272579335658c8ccd19aa56ec368858d0b261b246bf820517be07d47788ef305f60cdcc3083271b22384439c97b11dd60ba4747815123d204cac30c3371c35335666695bb0b1a164c1028cd51c360cdc7974cd5999a33547a283371c2133562c68ccd2f623354c304e158b1a189c2c7807b00da1822708d5bb1c223852c30caeb2eba2e0a70dd5bb0da2189c36485cd24ca1cdc70d585584aa5e42666d827199a2ea42c68c730c5e189c6228c1f2f965d7477985cd30c20cdc35258278b1a164c10257e5834a0452be5d85518e55ec62c785930482087a70ad5bb0da2163431386c90e6e49946c88e151822386cbae4e1dae1e0312708c2fb1e71335631786392f61333666a8ccd0b1e164c13682232fca3c6266ac58f0b2609b41118cd5041a619a66acccd0b1e0b0a666cccd05ae163c2c697cb107a4d9c98c88e5055a38449eb8e1e999b163c2c9826d0446335478c86d10d9256ec2e68cd50e6e609c136858d0b1e083470e8e112f66333266ac58f0b2609b41118cd530cf0cdc7844cd58b1a163c1068e111c3e1934b638cd4ab770d24add586586365f96161820d188956eeadd8f852b325f9419883452b76610cc3098599e3261647a458618b1a163c63d8c810b9e31ca70ece1d1a82083464257e58c5e18e41a2833105415a7ec308ed49c375a7c2c6858f171a5f9470d54b7a96e0ebc1d68f68a96f52dc7bb4f758b1a16447ba58639ede16dc78758619d9616dc7715857b0ae3e12b40c64d0dda5a04a27585f87520ebc7a8585d9dea07ec78555998b1e164cacc585b9e9a165c77b58579e3216dc7b258539f0a3d642cb8f00b08f56bc77155bbb0a61cbc399858d0b1e56eca0783c130ae0d1cc2857d9afb2329aaddd85b2b76611a9bdc62f0c6e4deac2dd85330ae1cbc313930eb0af0cc431798570c72163c2c9824d043e0d1415055bb8b1a163c1e095bab0af163c2c9824d043e0cc4c2b585984e63caac2bc58f1bfe31a4693820d1e120c6c6bc585583ea2ea2c29c58f049a16343058087061561462908580b09f2034135575da9225d74aa8584d849a5332c25c24b0ebd609e2c6858f304e3002c24ce3f07ca3d3ac23c62f0c4e0d141a486a8b08b1e849eb58438c5e189c1a283490d4960fe2c6858f049a60fac20d58506f960fe1de860a9bf737ec705583d9c663b341328ec8ae4f164c2c880772e4d6056c0a8720b0773aa475682651c6160e646f92a6b06f08c411a8eeeb06b163c2c982cb058e0872797cef31e5e0b6c73c58338c5e189c3529831866e3d12c17c3f706f960b62c7859109420e62c15ceeb0b2e3c2ac14c6dd0d9211eac13cc110ba2301aad7d5af1d910bfe3df82feb0430384afb57f785b654c2bf6c7912c854ec61cc841c9bf74ec46ec440b848e37ec1e1840aaf935f242cd57ad9eba3d341f18e40af330b5416e574b9e023cac1328e4aae4b3c0479e82db1d0d5c6612088a4adc716342c7808301021822b4fc58f2d3e176c2e78e1cad3f16342c796e31c29598e3438f2aabb33b8caec8eccac5b0eec23c55db9da638fc75a80df02825fb2416c00f2d790c8e2e8973886071ce41e1932c850b042caed4281828e20cc18180d901ca20b414082851086095c19155878da216342c786c90c0a090439c957387861822a76c58d0b1e53b2a66c3c10ebd333666e8ccd0ba23352a61c0df28a305040dd5373877e4dca9e0d4c311bd4a368c38fcd04ca468a711c6252d3d35d62638734943f115ca2846038ca61b9c2e9957127e5180630086030115286e5078e2300ae014450d843b083d286e5138a0f1c46015c0288a03143628b420f856f0ace287c946850b12364ae45054a1f941e4b2450585290986281a50dca2724de0b0c9e08a1b1406283c711805700a212dc20f8d750ade282c949850b143e4fd63739572a783014402b8e232792283a232c4652b0d35d61e98d74a6bf19f41e484269c47388c50753018ce6015c02883c926bd49be33b87152e29388e29f891a9c430ed41df841c9c134d1c5f997da9c0f) (ReplayFast.packedGroup 6 0x20d43e987fb12a2163c1828e1b19aa3d647ab985d0d42176cadb43439ef20d0c77a83551d6a04140c78f3102863d2408c87d30f763c840be8e3f04ca4b921a1c3551d6a04140c78f3102863d2408c87d5106a1634adc82011e423c2c97782e51e820d0c7ac52e5812203840584f49831e3cc42c6859305b61ff61028ef486ab0d543fe8ed286ab0d5406f940686ab063c798814306aa06ea4a8c58d0b1e089411c82351eae3c8434f83c10c111ef601d8265016253bc4a880110f7a1ea21aac18f1e620aecc138ef485771fbc3e79692831f163c15d83451e42063c7698141057e1fc41aa8f5725ca3d621aac3451e4208dc0c78ed301ca0504a64803b0fba1b3c7a48354a8b708dcb14418f831e1ff636e86c90ff9501e0bb8e3ea6970a4cb06418fa6963b4c0c793871d6a501c71f945b06a23c82a2dc0e128b65722a03c17d280d532602695991e15501e769934b9d6a063c3e7961c857700ec36e86df0b2616447a782bb2b323c2c0268f55068a3c84114934b1da60504ac38f41280e09b413a8e5d00a25324ad4804101d6026c01a97e501a556a6a64934b2b323c2c1a28f210452013415d803b1c7e516caed54c9868a3c84acc8f0b007601340c78f5504524d2c76981411e9e0aecac38f41280e09d472e805104da1f3c2c985912c1a028c03b803502025af2a03cf4f29920aeca03558784520134139940729935d447ac545b8b1a164c13294c91de9100631b862703021004a624f5382f63d4a9a5c17d1c7e063c7aa938702e605fc75a8f533092592a7aacf4f1c2b038c0738e3f02fa3b4a15dc39b0575063eacc818e8ffb05d423e418f8fb600ec785804d031e3a5c09c934b06aa1ea43fe8f551e9d1ff6785818f1d2e04e49a5803b009a1f6c1aa87a928b61ff471f80e101be3852a2dc855077e0ecc1e08f511e9a3d5c24485b707113d5607480e71c2b3c841a88ed28ffb0104785818f1d2e04e49a5803b009a1f6c1aa87a90da21b7436f86d70b1e1b2470a8f512b524f8c7a687fd05da3d0419c8f2101ca036c7698e5d00a2026c0b895c69c2b3c2c0c78e9702724d2c01d804d0fb60d543d4889f0da21b7436f86d70b1e1b240ab88131eae3854240958727c63d547a6855b0b6e138438d847d0bd21a0c4e04e15820604e409282ed1e820ce4a2d8f2086ab3a5c2c7859107360aec1aa88131eae0e8c7a68399090222ea409c24d0e6653321aac39b0da21b7c36b858f0d923d441d095a91c290aee2c6858f2d223d3a0c7c3551e82063c19c8f20831f18bc31c82ab031e0a8c06583551e82516c78582292bee0134409803b0b1a163cbec8ed302821ea41cd8f4905765f2abecc35506763d02a2dc0e52fb1063e1aa8f4128b6035407080e501b638fc7698e5d0136063c069545b9e1608a4afb83551e820134409803b28b660cc15d98310f510aee155814f00a616342c7839b1e923d5c126940f0e5e022c341804300825d2c15d583386aa3d04785804d007616342c798310f520e6c7a497cbac463d5aa2dc3551e823c2c01d858d0b1e020cbe5962328b55f2e78583551e8200ecbe5945b9eae3d24a2d983182825f6619d8ed2af971cbc7ac55f786aa3d040a78f0b009a00ec2c6858f04da57dc790822904ea39740d2812d0052034c04180d501da03c47698f4f02821ea4b48c3ab2b8a3d443999622abef0d5419c8f4086ab3c2cafb8f0b10265a44790822906aa3d3c0748f59057a5d462c6858f0d061a1c7ab872f0c090d567ac8f0b2d223c84114804d0076163c9728f571e925d443d480e506a95d460a0835586aa3b4ab48c3531eb157de7ac827306a63c82ae9c199283556ee07381bca69708a41168f2126963d5aac3c4810b1e1644243848f1ea24f547a6545b809a08b43d4534b8b1a163c7ac872f2ba53de61ab8f589e930e6cc2f83a31d1f60b47a64e1b8e3616342c795d31eb11a76125869d0c1138569f18f4c9c2308ac174820e999b05a49944b05828e0ae607296910571202606c80e51cb11a963178627306a2024b8c86a490132024313926526960904a6648098da21b243c795992f621cda2ddc6d10d92561c39b444d8ba2173c5c643238b1a163c03e86090c161e3c70a42bf81ca06ea140c80905020afc18c95bb0c5e18e4191820905420d342dd8e1b08990c8e15f831910120c8c3178639160a335495e4b0590120afc18c95bb0c5e18e4150834d0b76386c78a48098b2616341028281057e163c1118b051dd6202418d97cb2fb12c162c9858d040a0a0415f95bb05ca3bc4666858f0502619415f48098b1e164c111858d040a0a0415f8eeb2fb220240fa8bde901335fc18d8c728647163415f828117060c64add858f16322e2c5a08b0510122bac0fa8ef106460bec2e78e1b172a1e3c5c84ccdaf96307a2ddc62f0c725ec4a2d85ba901318bc31c858f25c256e415047098d1616f699298248b7718bc31c858d0b1e5ec415082c706061812226cf3905ca3c52191cef11dfe0b94bd88eea8503325c1918c310502350c2dd8bd104a60aac2c78d370b1a34c4add86d10d9207d49d18809110e1134ba885cd0e6e35022ddc34d05010c8e14082c7069a0a04add830306450a061408ccd0b1e34dc4fc89fd0b1a34c4add85931a861bb42dd8d3d0f1e35042e886fd1e723ca47088209044609b41a793d71dc6238446f814701ca))))) (q (q (q (ReplayFast.packedGroup 6 0x229476581df0f7a09b4411835302321f343ff952d1daa0ec4c16958529890d4e1a988a090471b7436f817702291ef602885910b26011404d803501d61b7436f80d30f7a1f0c08a47bd8c5e18dc2c781a702565c4a2f4cee3304e3b241198ed7075a17a402885910b26011404d803502021ebc73745e98dba16342c886c9009e012c76a8e8d076260b4c2045bb8dba1b2423c416d857a05b477340b79cde16342c8837d07ae38cc02285bb0fa61eec3fd80b9016e03840088ecd2a725fc476745bb9cde0144b3c8e8d050a060a2aace7b07723bd411f8e331d9a03842c6859106fa0f5c4098e6f1d9e050c05c87b90fa20474ad188a0847f16342c9959f3079046e1eb8ed71dc60eb42c6858f01d208dc21b88630fa2215c08d81172cf204dc0a18e8d01163b3cc16823f048a5a7c7648e0d0bd207d4601451dacc63e120b6c015008a208c1dd816d0aaa03ec28e86d10d921cdc96980511ccd14762aa8e7b08de3a5c02286d10dba16342c9962b1cce104428e841300a212d4142834b068e08147c18f7d2e965c9476284e5175d15560b683bb08de3a5c022862f0c6e189c2c784070aaa16ec2af84c32e2516ee31786370dba1b7c2c985912a12399c028809b006a05c408a982d093a10722aac62708de3a5c31b840701e60eec02286d10c5e163c36484c70e6e2ae4210805125a505b62378e970776011431786370dba18e4313858f0b763b4c20384d5098e03cc55c8421083a014404d819501a605b496c85548b7711bc74b858d0b1e5a3c409846f1d2e0eec77a8e7b0b1a163c38d84c7157210f430485bb044a091c3de8413175a0634a554bad9d463c6479e8e831eca5d2cb92848f17593a0e174813d1d06391c7938efd05b6040ca9e98209047005441183bd1e15208e784882299a3163c6688cc69e171b742c685910d9252b41be482383b2189c31786a310461ff47c24f09802a1b743648f7508f11ef67278e2b1cb6396472a81432d260b6c070949d0f793b4e317858d0c4e163c302984b0d5133363229702902f0c7414046a585d23322253c139294d0af600a858d0b220af43528ed507620df41eb84a71cf6590471944a78b1a16441d8837d0b1e2ae4060862f0c6e1b7436484232a2e129c746958507ae38ccb3687b92f8a39ba352c0150b1a164435283b91cf60df41eb88172c82390240bc3b91cf63dd4060804502e6015c36886dd0dbe1b5c3648479305a4f823e1c16719991a9600a80c10c5e18dc210862f0c6e1b742c685910d920ec4211837d2a2e52b215ec0151da63c2c15e86a50c6e0dfc317931a8d4b16342c883b906fa0f5cb208e7b009239241d186a51c72036c11b87c3102e3c160a6810b2c99205e73d8e2f1c5a1f2609c97e88f87036c1dc8e7b008a38c43e48e2f29761f143e887c28f9338c4049823701b60e8c07d80490182014c96f814d27b6040471687af028638ec97882451c6e38d413a81df018a54b440287c88fd3139424787e88d4b39ec1ab8e4a857b0dfc1de82bd01ae036c40b8e7b1dea38e215ec58d0b220ef41be83d706fe0af43dc87c52cda205c73d8ef51c723c1406280930d493c1613682752e3238da40bc0c11e3d1f0eb3c8e2c857b0dfc06082bd011e024c78f8e7b0d4b05cc71842bd81820dfc7848f050b1a16441de837d07ae03143e487c3102e4e1c0598f1f1cf638e4790869b0d060af435282291c6d3c863e8858d077a163c304940f048e38ec71a96931c593c7e317863708413c261de862f0c6e3bd42104f0584da5c647828f0f04ea09f4792833f1e853c161de8f051deb16342c78ef49e0b3c7c13697190fa23c1413b8f0906763c1c73996932b463baa78fc7d104ea09f4790869f1e3e3cc419d8f1c9e631f442c685931cea5a4cacf8eee9e4316341de858f0c12503c99682471e3a3bbcb498e749e1716342c88ed7077239ec1be8e3307ae590277ac69f26593b4e1bf80c10c5e18dca444eb58b1a16441de8e9d8a4a0df274bc6dd0b1a1644364962d06f93a3e7c296631ee139ee2c68591077260ba72ec6ed0c9a5f22393c7271cba12142438e989cbb3d7c2478e9c9c7f0534a4c4e1b80a6042c0964e158e5a18125f9c6dd0b1a164436483bd308126ee1da982c92a31f64b9d4015802a39ea3fec34309d51fde350951a86ab0efc27043438b1a163cad941f78d3618120c7c58f0b222fca00ac015031e3cc411a82311e4256e477a40158686063c7988143002a3a5c0818f4902323d54081804b1e9e063c79881430076163c2c887cd0fa61f649aa839b2b8a0e7c7a683990902049417497b11e1500561a18f4f031e3cc40a1803b00a60d544a887d31c2a005472e80490f524e1cc138ef505b657ec08c8eb5020204b471f966d30923d4a096c5930b2201049b840158b1a164c3fe89510fa604b479083431e9e38541aa8053031e3cc40a1803b05b657ec08c8eb50012005414287a900821fdc71f826503ed04b6029818f1e62050cadc8ef505b657ec08c8eb502020a140cc8079025925461a18f5512a1229611e82911149254601d83431e9e0d540c78f3102864d540268f0b031e3cc40a1858d04023bd416d82bb137607140ec8ed286ab0e6c1d5839f1d1e3d421a1c3551d6a04140c78f3102863d2408c87cf0fde0d0c7698951057e3c824a8c18f2b720d5475a81051e62050c7a481190faa) (ReplayFast.packedGroup 6 0x142378e970c6e089c203858f147623f40b68e4111432ae421e843b098e1ff20b6ca3b11fa228405b8141002a00141dd862708de3a5c31b8227080e3bd41eb804510e659b4059808d000e003c3d7964902da014cc16932902163ada0b6c16d0822394251dc015000a0eec313846f1d2e18dc11384071dea0f5c05b80451c9221ccb368ec11cca014414288ffac923a8247ec04f016e050401d8627002a00142378e970c6e089c20380fd07ae0eec02283a311421f243d487af0f9e003c0598e2f2b72014c71a82492d2638ea450c627002a00142378e970c6e089c20380fd0776011411c8233045a228471d96351c6d228600a80050776189c2378e970c6e089c2038ef507ae59b4adc93af114a39523dbc1410f6d21ce06f882dac3a1f2ea4e964a86a75904727422782ee005473d800508de3a5c1eb80b7008a1b7436f822701ce15547b58e7f1d72014404d961d26521f5c08a888302a214342728f6d093a069c099422782ee005473d800508de3a5c1eb80b7105a39fc73682271c9e1f2ca5d42278b261634a658015000a20b47388e7b1cfe05dc1a9846f1d2e0f5c1dd80b7008a1b7436f805101362294bf893291ce639dc08a804d044e051cc168e7d073e54aa416c015016e0114416805101364ca408096c2905b05dc05b882d10da3a2c00a8005077639ec3178637305a1082436c1052d8520b6b2480b690470e7c9aa473b87464d5234ec7cf0fde06fa2ddd637023900162dd80151d6a00122ecc58d0b2656fca6593ae847f56d47774005800a08fc34e44c181de4d2a11fc23f0b1a164ca6595992b7d08feacc93ae800b001411f8f5f016e00542dd8f751ed2039c7bb95d11d0200ecb1485d8857b20b405940058d3a00542dd8f75296e08fc1c480b7029200141eb82bd0e7613049ab473b830216ea15ec0151eea02dc2aa94c52b8500162dd80151eea52dc34e82bd047e00122ecc7f1038a02da260c03b007238b21c4d5990e5d001605b8149002a3dd4022858d07121cec411843110c6219c3e89395098217640028e7d007658740358eb7009256ac1428e5e800b211cb148005070a1744542851f1475208e24080b7029200547ba8f5d009e12142448f6d1d36053caff8eb9142639fa39dc0151eea02dc0c095c28713052425e886d10a61cec07380e50aaa3d747928389114a618a39dc4bd10e6208caf38f5c847f08fc00a42bd816e052400a85bb1eea16342c785911ede039c15e83b115720df424083d710450af605b8149002a16ec7ba82bd1c923dbc07394b71ec6013c01c9356857b3d8c02780b7002a16ec7ba8f6f01ce0524a5b8e8500760af234ec0150b763dd4a5b80b70b1a164434e88fd11421cec7bb8f6f1c92039c1fe8e8506fa00ec1d88f63009e0af61db87a9057a1f3c70d961d1d811cee00a85bb11fa228405b869d1eea52dc2c685910e763cdc79a8e3b1cee039c1fe803b06fa0ec4799804f076e1ea424487cf1d2a587470d8eb08e7716ec00a88fd11421b44364873b016e1a747ba94b70a4223fc5d68f691d02391407381790f5e041475d4bad8e3a13aa47fc0150b1a164436e86c90b7652b41be83b10da21cec02788ff1ebd284e08287ae91fb23f411b823904663c74adc8ef091fb3ce411a82311e5256e477f48a1816e037c00a85bb1eea52dc45096191d09228600a85bb1eea228405b80df00721a74a5b88fd2cc23cca450c6d10d921cec2dd88a111fe3a024b6c04f1cf9228605b86d10d921cec34e80150b763dd4a5b88fd114223fe38e852109d522864508f5e91fb16342c883b11d39228611c80b701be00e42c68593009e1ea43e79693040a3bea2f0c48909791766023858d0bc217442ec88fd00d51786023858d0b1e2a8c47f85e100d5208e1d58431270212f23dec0e501be38e2397c04f009a3c3234ec149028e3cda2f4d70f2bbd15560738e6086a700ec01e8e70857b3ddcaee8f62847f0ec4785416d9d420e8c74c41458b1e331c668844d0bb6333a05bc0b7069e05b208dc2e7199102de0b682bd002a1b743648e53016e0ef40a2823f02363dd42aa8478847f1cbcc1f41458b1a163c34e411b802a05b415e8e531cde3b3c05b83bd0b9a1b74364811b0ebe1cb45f98479047e14240a295a31d9105162c682db177639745d9411b9d9e3b3411a8ed701d239bc0a1803b0b2216341de837d00a2011431b86270b2609041238ecb1d922284026811b1db211bc203809b006a040408c87d30faa4d54afa92f905d260b4746411b809a3b340748e6f007612dc1d58bf3047e284a05bd827023602dc452858f08225a7c7ba86dd0d9211e42b797f1114232f205bc3b91cf63dd4c138ec90dba1b24c1e80b708f1046e7718ed7075a39bc08d8e3301c60d4c2f48143028a3b3cbf88ed88bd3609c76488a51d9601347718233007a01143d487cf0bd2539475345e9914a3b2c07780510b2616440518285006a3a34080952705da4d2c76843539dae046c71980e31cde3b8c1d698271d9208cc01e8051008a18bc31395d90d4e60f44b68353050a1f24746435392da38cc7378ea72b921ee40c186cf08de575a08dce6f00a20114317858d0c4e164c2c880eb013600d40808353028605147678ed907765fc41be8ecd2bb21a9c08d435380a216442c98045013600d40808e6f1dae3b8cc138ec90dba1b242f480e91d9a)) (q (ReplayFast.packedGroup 6 0x104994841308221b44452806301aa00141b3862f0b1e141c149877f086e0a04069826d0a3a60ac2cb985b2c1e3bcc2db885b0586201418e82148a3b16345b7843b29890a4e0d2829301a5141e36e86df022910de068859302da1634a6583530136014402093290202104c208842f0dbe1b2436886dd0a0e229400283670c5e1dfc14084371cfa3c3477b985b0a561fec3e995fb0a3914ae0fd82db0a3b0d14799443780a2010404d9329020205b445285930b1a532c02c8065000a0d9c1ad84371ce660ac78c851d0f9a214c1c18485298215bc788451d914a164c2c694cb1dd657ec1a28f06886f00141ad858f0b6e583c1618855086e3bcc18f831d185510de002803f0b1a163c0ef85970f32057c6ed442f8dbe1b2436886dd0a0e05b44528059000a00fc2c6858f1e263bf475f8f611f02077c1ad85970b6e583c6ed88550f32057c6bd435387823bd21a1c09b00a2010499486dd0dbe047c08a423fa9be048a0fbc8030241070e272848f0a56048a0b6c0e50f7a20240738f2502da0144020809b265204040e184131e4d070e0df87ed0fb256b4240848f031e3c8a0b6ce751d26386c756869d2c39030611b8239046608fc78e40b78b1a163c28e40158b1a163c0fb4005816e03040a0803b02da0054002846f1d2e0f5c0e18e7b0f7a0d0c21783530fde1fc41138e3928b639021a9c0b7002a070c73d816d0f7a0d4a217c34303860054002846f1d2e163c4504343816e00540e18e7b02da1ef40608141085e0d0c21b96328a3b1a6c70a4437816e0054002846f02da1ef406081411d2e0f5c3e78227023a38ec16d95a31c690d0e05b8015000a11bc0e18e7b02da1ef406081411d2e0f5c1a1442f816e0054002846f038639ec0b687bd0182050474b83d710260d0e72482bdac66089e9c387cf0579070e0b68015000a11bc74b86370c4e101c1a181c3086e089c7b78f290a3a08d479c4227886e05b4113857f047208dc78e4227875a0e8c2178f5d0fe2015c113457f86860304b0c80b6886f189c0e18343002a00142378e970c6e101c2bf85d9086e1476304804f073e14722ecc16d0b1e164c112821f2b7d147605b80c10282284c3e48ec11c363a8221bc57f0a3a0e7c027800502ae189c0b681c3068600542378e970c6e101c05b80c102820f5c1dd8045017a4bc42ec8a130f9210dc7568e1b1d2514762bf851d000a055c317862702da070c3538343002a11bc74b8637080e02dc060814107ae0eec022858f0c1202f497887fd2b7a10dc2618ab91e4518260608015000a0eec05b8f63305a23fa21bc03b075a1a1c21b88630fa2585a2bfc51d000a055c317862702da070c353801508de3a5c31b8407077601142c78f251ede08dc05e92f11e1e01342bf83a31eba2ae426187fc8aff02dc00a800508de0d0c3138e970c6e101c060814114261f2475c8e1b1d35147600287311ee2163c00a8005098e2ae4313846f0e6213540ab862f02da070c3538e970c6e101c1dd80450a3a37e405e92f130ad070e002801503861cccc1f41c38686005400283bb0b1a163c0e186050c12131c112824715721eb405b80c102820714b0c87ef073e1f3c2bf47ad81823cd477c82bb085d070e0b68015000a0eec317858d0c4e163c34186a90e5a182c03981c28aff030477b96931e6510be1a180b706a75144060434382da02dc07380e51e49070e05b80c1028205b400a800508de3a5c1eb81c30fe2218c21782bf1e49070e3138015000a11bc74b8637080e02dc0608141008a18bc3e8822703861082113c7d10c4e0054002846f1d2e18dc20380b701820504022862f2a2e108c0e1c09b2ce64ca2060c16d002a00142378e9707ae0eec05b858d0b1e39d407280c1157260b42638e6b0276089c3028683087a39fc0e187ad085d089e00a80050b1e030455c84c7098611bc275816d1d2e18bc3138e852e8e0d0a060c015000a11bc74b83d7016e05b473a80e51cfa030473f839f044e10dc43387f5037d089e0b680051cea16342c786830d0e3a1c70a8e84818302dc0b68015000a39d4072846f1d2e0f5c2c685931cf638b40608e85102639dc0a381c50fde4e1c05c82652b3e39c2060c015000a39ec71680b708de05b473a80e51d2e0f5c1138e772b32030473980f12d2a393a113c3a302da005473a82371cf638b401c80b7009e039464f40c1874605b400a80051cea08dc73d8e2d016e11bc02780e51d2e0f5c0dc804502ae0304727805126e60914738826511ae060c09d82851cd5030600a80050776055c02292f11ce616dc716846f02da39d474b83d70c5e18e42c780c12cda09d415187b913362004045952d048a077c738416d802a00142378e970776011431b8627044e101c07e8ef502da3a141a98e7d0afe08e41168e772c6a39ca1a9c227002a00140b68e2d0c4e11bc74b8637080e0f5c20883528aff02dc0b68015000a1edc73b8147044e38b406f80390776189c2378e970c6e101c77a8e85009e15fa3dbc0b7044e0054002816d1c5a037c01c83bb0c4e11bc74b8637080e3bd474280fd07ae0114bf882491c9e014c02380572cda39ac73e87b9027654020b6c015000a0eec313846f1d2e18dc11384071dea02dc2c7816d01be03647248e2b08222294bf88e411c6e56e471d85b71c6a0b6c65e844b09aa05120b6c16d0f6e02da0b6c627002a) (ReplayFast.packedGroup 6 0xe5cbd0942e8f3313ac34d832d00ee010c022807d150e1bdc2d986a1152a1d643158a9108a61b9c284896128f62364303976d0a4e4d1c496469b865a1d5c02080450d365cdc3ca469b8d3613ac2e6804325522a1c2ed8a910cb649923a8ca750bb629ba34dc041008a5cdc275804300f601f4954860f23fe438c19686fb0d362af4552864d0bb2271234dc04323fe438c3a883b30d351d4619686fb0c8e17644dc469b80f201ec18592628bb31b9c16d9814865b010c03d807d065a1764566875115861eb434d8a4f25522ab430786e90f322b4c4e787bd0f2a438c8ff82db27824f5a3dec041008a1ede28f8dac8eb301e4022807d0eb11e6619685d90f322b3234dc32d0d36273a3ccc70113f51a6e1968751158617645668ad30dce1eb434d8a811b46237c44487988f5b01e403b8043008a01ec03e85cd0bb65aac9bc4799865a176456696c513f51d6e9648a988ea30cb44e78ad30ea21d6c527869b0a162a023adc50927962a623acc4772a9211f23a8c32d0bb22b343508aad0dd225dc4fd82d305f65e32350c043008a1bdc32c85b28d374b242ec86098a3601e4022807d2f7211da2ecc32d06ae2a622bfc58527350cb62bf92d90ae60cb4496457380f2011403e86c50ae5166602292da8b07191c3a9457f808a1e2cbfc93f70d8a1b4c28e855708f515ce369871709c211ea2aac3e32cd914ae370847c8a3b0114283c6c50da611f2245c233075254921f5d3d91419098e32a8741078e0fac1319682886f15240b7442f8e2a5152212c0d12d2e5aea200c9dd136e0bec53c43b393e6272c17d8ac887631954c2a436f8f2215ea1abc52127990d4652e852914dd0d0e517852914650a4e9e39490851f03440108043008a0e6470493c90c565cac2d786f30c190a162908281808a130c23b423f8dce4a5c3a89825146614249e58a74834f0154028863f0c660aa20c7c3b12f8d05b6148823d01de0b3a08cd53929b657ea04bc6650c9a59f2030c0610302018e00283670dba1b2423e4061800a0d9c36e86c908f6018407180631ee2038c00c8ed701c20d5c7924063800a018c03080e101ae39642088f2306b63a4c03284131e4e123c1c188550f9e59e473a4063812e018c03080d701aa046420883571ccd04661a8811906a633540b68e651cbe16dc72b411986a60efc66a8351023205b61a983bf0da21b74364816d0e6e542420984b482db00141b386370c4e1a84b03852508110466002858d0b1e39447328e571cb60ba44f58d2913d2165c9c282431ca9025e03080e101ae00647298ecd0826104400c8353114a5a7c7718ed51d1a00141b386d10dba16342c78ee1096a123c6e195b92b5d018e03080e101ae038c00c800506ce18dc313858f042a025c0318571031e159c2ad8e8d1ca63b3476a8edd1dc20d4c452848f07ce5a7c2048d9680c7038c00c8062812f018c36886dd0ae2156c72984110969018e76b85731ee101860318e411c5e018404b848129c638b204bc00506ce1b4436e86df0dae163c36493e3076a11ea031ce2f1c5a040c031848f000a0d6c096406380c6390c0748e3900320d2c71940639c8e018c2098e2a80c738b4002835b1c5e019406e80db1c8638e41a98e4900c6165cadc8e3480c700141b788510fae59e202cc1090259006603280df01b205b403195c31c560d4c4528e491c6e104472085b7003238bc00284111c820d6c2098e2d1c8e123c21288ba8033037c031816d2b860d4c72480d91c56229471b84111c8216dc02c8051050a006202cc0050b1a163c0218aa10b2e38d200cc0df00c638c40b680d91c56229471b95c306a639242088e410b6e035400286d10c5e16342c795b91c6a165c00c82931c7a0b0c5bd81a70efe205c694401980c6037c0b680d91c56229471b8e3503be0014ae183531c9238b408284111c820d6c02c803f011a006442e960e80c700141b3806308021552031c00501b2025c08c8e5f06b605b41a98e650b261634a658e550b2e010403280d500c6014c10a83bf02a2022c1b7823d1092395c429960e842b00141b3982880c7036472f800502da0d4c732859703721b4436e858d0b1e164c728806300ea0efc73184b10912370c2db8e5716ae0a3c3e181ac80c70364728800506b605b41a98e650b2e01940318e630912595a031c0d91ca200142cb816d00c603542c6858f19aa395cb0785b710b62a8c402824929b2396a096c06100ca08fa08cc00502da0d4c06c80971cca164c2c694cb1caa165c06a86d10dba063c1d9840f023204b4257856713821a84733412d800a0ecc1b386dd0d9260b423d411980ae00141b386dd0d920464c168474823301040dc86d10dba163472884af0492396c66a8e5705d22c940d781670259025e04b86c902f2026600283670dba11f204bc34300a2010404d9329020205b445283530b261634a65805900c2019403180d5000a00fc368862f0b06104c208842f042a3d8c7508f151d823bfc714835b0526077c742877f1e8a0a043ac875b086e04643e687d310a61f943cb87fb0706026404b92e303f6122c29488ab0b32058c18688ac886f164c2c694cb068a39a210ac59302da1634a65809b0686104c20880d5042a229400286d10c5e163c7558ea91d163adcb0781df052616dc42d877f1d660b0c4028281063e54b210ac59302da1634a65809b00a2))) (q (q (ReplayFast.packedGroup 6 0x1b432d8985136628f452195ed064219b40fa820d026228bc1cc8fcf220a473484e848d239e0cd417c83812a4a45e216ec23f00860114305861909224a9c16982fb11be236440e88890c0e0b74b62933d03ea1734b5589948c3301040229737148d16fe2df89ed0c1608fcb9e8985100e2802248c041008a1242305c6e70dde271a2f6c6a1137d16fe4f6878f00da196c4ea42ad8086011432c85af0b7e17341568ab28b7f010c02285ec89235cdc4d9432d85a615fa191c80b27450bbe332868a851f1bb49f4423f85de0a3c11f86f5008a57b4196804313ce27cc4ec92a91e3627544f686650f6e182a147c045047e0bbc196828f15563c6c55e89730cf6288a147c2ef051e0c8c4b2832d0cca08fc37a80452bda010c954895d12b61edc4af851312c10c8e11f804512ca3c6c4b5428f847e1bd402295ed05de0cb432a83230f9223ac147889126da4d9c47287530a124f3423e845f0c110a3e196828f0c321c1c022823f2bda1d0c02185bf254e0b4c37788df2732115439f8491142217bcb55428f865a1c1c98e831d14220cb4383875d0a4e011411f95ed008601ec03e96ab1e3617bc49c828f092116fe11f80450b7d1f2611f832d008a20e43d08891254e16fe50c8f1b137d0c8e17783230b7d1ef602587c88b7f0cb4332978513610c8e19686650caa1c1c022823f2bda010c95386ef11c2560cbcb96b9111e0c643de83232d562842191c32d0cca01ec2e683230d121a2c21482ab0b7d1ef611f801f008a18b4b8d8a108b7f08fc196801f008a16fcb8d887906a116fe293801f0c4a18ac15085bf08390bbe17787bd047e0cb402295ed0dea4f3439f85130a12147c369944f14fa299452583c7284e19943348abd156e17c43e847bd85de4f5c54a42ef85de200c17b88d90c0e08fc1968077008a01f4af686f50f7a124438888050e6e17c440485270c121464229970712592026196870711b2181c3ae86651521201611f88d90c0e1ef41968707100a149c3ae86650f1e2a42402c23f11b2181c02295ed0f7a124403c801d02622024496832d008a08fcaf6880490130cb43838045047e23643038043115e1d741738665152244d488685f10b2e4512402d2b90c11200e1ab823e85df08fc1ab832d0f7a1c1c11f86f5008a57b446c860709220bbc54886650eba4b6c3044491865a008403e83990922149c3048d59125918264018a5889230cb49b6936114290bbe3de8609047e1bd438885f105de12dc3c7873485df0bbc11f80452bda2364962832d11222812177c23f0cea38041bf866f04121c442c7832d0e0e236430388df10d60bbc401936d0922115c50448038a5229aa177c32d0e0e08fc46f882711820b44177831d14191ef611f86f5008a57b446c8607065a27643de89ed0f8619a44f487110be227843e8c6f509aa1e3439a47c3a78a277496489e08c1318244aa47bd8cca4f14305c9e10a262772304c8d9258a181c196870712b20c7416b956488031994323958285d71c1c966423f865a1ef43e186090a42182c1758657047e1b9419687bd0e9e237c44486fb0c12011423b8281096e1f4439192c908011f4611f86e5065a1ef41758da311c23d6c2858a1f0dee182c30489b514ba200ca48423f8f7a08fc4e586eb047e1ef44e586090a2629f43fa8a6508ae0cb429487d10df61d0c03c807b13e60ecc18596c505a655344668abd276a1e4c79d47c39446120c4f9423f8fa2182428987bd05d61b9c3e1823f0fa21824289832d0f7a1bec46f888908021c823e1c32d0dce1bec0228da311be22243e1871e8fa318243fa851305d61ef402180450b9a5aac3e888032ef21d42401c5cd065a142c50f8a5d0bb65de452f47d1808a010c2e696ab0c121ef4bbc87d08feb011422e84c308f51f4655585db1579182e30487f5065a1ef43e88973058e18243c986a105d601ec03e850b143e110c4ae86ab0a6a182a3e8c2eb0c120cb4021804500f601f43e896ab0dee18344b589730cca144c4af87b70a6a2572289c04508be144c23e47d18c121f443fad2c912bd1f4603d807d0c1e25ac4b28609008a0cb417587bd0c9e1f0e25b852108ed193e2ed86650c9e1ba437d8041296255a4bba852911a6233444787a10d12368c1f18a65098640023dec6090a420bac304832d008a0a0453187bd154e1bdc3508ac908fa2e3422f86650f6e29e23decac905d618241408a63065a1bb49648cd314f11ede1e3850b284d0bae3048041008a0bac3db8a4685d718241968043008a01ec03e82eb0f7a28f4b5586f70d42292c2e6860d148a1b9c33287610a12144c5198a1f0a6a28ba3b0c6fb008a11dc140847d096e28bc22f871f2fea28ca175c609008201143db86e90b0a0cb437d869b096e130c17588d912b6292c95389b285d728bc19687430c0e21a49648a330686115c249876111460bac4ea469b8dd2011423b85090a2628cc5258a1f0c9a1d5451788e108ba4c6423d85350a6e1b1452197530955182634d860909d60cb44ea848314011eb617d82d305b91e660208045200a49f41f1928a8c131e64275832d0c1227742418a088f3301e403e879909d61eb427084b70dd20cb437d87c30e3e23343d08da315291f0e2e685d1292a2a323d6c6e9065a011423b8509152a4fcc50f88d914b2181c22e847b0d8a1eb45469337281a27823d6c079003a) (ReplayFast.packedGroup 6 0x8fc483864712260c8c48c40798e3619f4195807886470c6cb6342ad802e19f4156929515210ab600b893880f34a5403c401f802e0c8c00f832b1271007e15680770646007c03d864704370c64b63870f0f0a0faa03dc23f00f5007e1568647064601dc11f8357003e01ee1958906803f191c18c86ef2d8e199c11f801f00f6086c4e982fb0e025084ab182c30b9a5bfa1abc319047e2684b638a1c864719f4191853d0f161df2191c3230e1e15ca191d7312df624b216ed4f508410ab610e894084f31c3cabf421d802e2af411f89a500ee0cac2a9947f2a4227cc56483b3156e1baca10407d8e1e1e0c9ec4077921a00744e780770f161e1419580798ae65cc203bc01d139e01dcbfd890c80ef005c4e2823f12f200744e7801f00f601f438a870f043a270c4e3860d243626ba036c45709e90116a0c96c4808755440fa92c511d1005e00b83db0dea1e3c03683570b322a5403d823f003e086c337865b0c86011478d896113224f44129804313ce27a419189d4808728dc12993d100ee0da433582c3008629ca03bca1114de010e18d850b16e9005e00b83db008601dc11f89a1143a2a9c776938d055901de00e823f00f201dc03d807d05f61c04350899514220c6cbc18aa126f21c54b3b893280871a844f34017802e010c33889132cee4a542b94043802e010c1ed801d145225dc13c875b150109e612b801d15a619343a0973d149e142cc0f836904f22dd2021c23f12f5005e1ed86f1047e007c03d82d30436005c4d082fb0086207c4a64043803a08fc4d585cd0ba25bfc4cc401780f601e418583db05a61bc42ca804312022b2450e864d04ae3bb418d8b7512de20f441d82dd03ea3d6c405881d0b3e0b8445f826b301e0ea40a182f9002e1eba021c01d00862b4c514864d11ee5b1a021c04314460c6cbd9897280871e2417d804323c6193411f889b2d8e25621edc94f07b6272c30589c7135e08fc4bc865504a60f744d8870113961d0411f8979008a3bb416b831b10765e442f685090b0a4e5c23e43db803a273c38783da864719ac1b4427991c209e419143dd8d8a00744e783dbacee24321a8c25718f90d0e378948c85bb2a9c50e975d12dd0a16157897285031bdc02180452e5616c432196d0806f0f94915401d806e00744e5828515921bec1408a22850b00741ab8a9485030b54a67404185b642f201bc01d047e2692010c31f0041007611f8037003a23643038041130a4cf44ea40418a4a010200ec0370082142400e978b0dde14944d94037806e00743328757008a0a0435986f52bda29643db859914d50a0601b823f13220104284801d0dce5e2c46c8607267a2782020c037003a1a0c3ab807900ee01ec03e804107ae114c14087950eb21bdc30783430f310a060208045006e007437a95ed08fa117c3048285264229aa020c037146e00dc00e866500f201dc0208043008a01ec03e92a9080610a414085270a321824af687590dca0b741a1c4eb0bb63d2a16ec6470b7a1a22159c7a130490a060228477096e0a0437a8043255200dc00e807900ee01ec03e84eb29623d2a140c0450082100c2148037003a191c3ac95ed05665f042e68280856700744598607050b33ac52c4281808a00dc3ac801d0082100c1e484090c4a010c954851d08ee0a0454385cf151a170c20784111faa47dc8f694d320790a061408a87003a010402285cf0b2e2a347fa840f0b850a0600e8683008a2a1c2e78597151a170c20790d100ee08fc03d82cf008a49ec917873104ca494416d894e806f010402285211b5a01142908477096e00dc14085130fea0acc9e6801d0cca010c52386e70ec252c42e696ab14790a0601b86f50dee0a0428f8471148e1a6c51e4281a5921bdc37a86e5003a011423b8281096e0a14c1242b3808201146d68342850b007446f88d91112181c14286fb2ad20d44bb64285803a199453193c514f100de00e8037050a1b94c124285806e007432386650a260a143db98250dce0d5c53c42858a261fd452a850b0ea500de00e88d90c0e00dc37286af0fea144c98f8285063e281400e933d0cca1f0a142c01d0cca08fc4c487b7131900de1ab82dd0dee0f6c96488df11122384447801d0c8e1994341823f006e263453c88fb050a1d4437d84810d161a2438f872105620acc215814b076d0f6e1ab82dd0dee148400e86650f6e01ec341807d0c1e011423b8281096e298c3278a5c85bb2364303801d0cca08fc3fa8513050a1edc4c4933d13b10a1646c8607003a199411f898d14aa4cf43e1401d85ba2a4416e801d050a297a00ec23f05ba2674336801d0f6e4b2453a43698ca616140fa83dd253e0f6ca4188e110160da445543db87b60f9cc27862287bb194c4458893110e21f440688df04d60f7ca4142dd8d42123400e865305ba203c4ac8a110b0a19b4329874304a61d3c40388e113623d6c40588ab03ea4a7c1b4c3dd04d50b7600e8653047e00dc4798979129a26544c082dd254e07d412a97fd05aa238446f8f5b10162074444929f2922099cc07979905c20da411c814326d620ca246c6ed0dde17b216ec23f008a1bec38289a12bda262200ec01d05ba5cf44ad42dd803a25aa010c2571b79007632a823f0b7e1c1c00e899d138a0c8433686ef287d007603d823f003e086c03c8041003a0084021804500fa0b743378f1b0f1e)) (q (ReplayFast.packedGroup 6 0xc6c5cf498d81de022a4c4d0c32136421c858881720fd261607680ef06b126061e48679084125ee0f68261005300a416c42818a6e0a024bcc2d319cd25de02a8241011502ce0a380b292e7079c102496f85aa010a4b5c255062d259e38983970716505a4b2c4450882022a041c08301120b3a330c7130cc125868af91730d0e45da4afc0d100bd257668f831d1bfd24d65cd8321177924ce499893492b700fc01e80391fa125664ac8d791a4e0c6c634495992b230e41908ce692b30c7c18e8c2692ab08ec10382c10541253e2e7975c929b46c42cb91ac928300c401982d8927b326c1698ce4927333cc1698ca6926b2f4418d8ba892670c7c18e8b98921b2f5c5ff890d18022f1c5d989138dde5ff241ec4c3268513760ee81db107a180426e85710d5920f60ee81db107a1804227958c921b244c486855315cd2436a238bf9121a2f5a496c23526ad0c4e12b831f062513de1e384f692331a0495e490d921a244e3c58bec921b4fdc5d0890d06562b9a486c5b5268251f45e38bfb0c0a2ff418d85d324e5241e26197ce9203173ca4848ff85f61c0439148fd8886160247dc08728bd0b2622382c9019623de30c86a891e714a46eb48f189063492474c4831a252376ab3847880b7131c26184ea801b0994ae5400b820a5fda003c00d00160024003805b29d517b62f693aa8bc300e40709354827f04fc1d085e087b3192444783d9115507de071964a818b04240b040118452544c3e280c5001e00440fb48d785ce049a18ac31f29490bc63838713098e47a422e831505ee1734178811f11b9232e38885ef0de61cda3d3c7110be61e9a45fc66911e122861e38da30a164c42064c0c90115226e0938893a56a58fa050c0a1017d221e1e0845290fb2ae42104879855e5b9a434c7452ed1205e17495f283a307540e886008bfb17dc35143ed8ca60fb20ebc45103ad13c6bda969a85031bcc3c884cd0e261cd439c85fd0bfe0c241408057102e13c2140c713099a5a7496195570501148e291857c902f205ca0942b3856623aa1f6c039007e0f1c28583ec88930c241838791102e11242c04295852a2ad22cfc4d528390a5601c803f052a2904329889310d229c214ac89b0b3e29c4284845f052a24d22cfc87d156210f41e489670caa226c28493ff153e167c44388df10f1226e43e889b1561167e01e803f0dda167a44dc03d007e236cb408a9e90fb21f45388893a5922a2a43ec68305862ac43238039007a259c12a826b1016238443cd3d70ea62a7c2858a8b268a2902434c50b078e1d4c99383ec90cf0ba4b864017802e4dca300c0170c01216e00b8cd68b57005c2d546ad802e1ab2267c017099d0e5600b83948893005c2244855802e4e82428c01725bd212600b92d0907b005cac54833802e550a411c017257d207e00b93f8902f005ca084813802e4f8226fc01709bd11fe00b847e901f005c99d43cb802e0f2a259c0170965202600b92f089e3005c9754035802e00d2045c01701150f8633684f0806f0f8401b923b07c648b201bc3e7006d0f867f18fe107c23f7a403c229046a410a3b1c76306420c7c677469bad8a1a6c465474d8c9a1ba4a27940d0e9920163a4974c900704a40da47f7854e581a3fac6dd0da61b6436597808fa3005c1df93688f9304f4090405b8076016a337c04f0cdd17b617685ec844f037c11343698e820da23e1c0df2d811b863708de289e31c1427847998dde5e32067c54f019d0a4e12a82928f071bbcbcc477d8792569a20bc681082d1d8637392c08eb704e4a9a4759873a594a11fc3b5047d1d4606c95de8e7f020ca7644678f16381a1c8c46707211b0e38c957a8d671bc440f46a18dd25dd234dc6eb2aa90dae375948e815718dc05541f9807e07e210dc0170786092c9c240b3846a5792009c3e306d61ee405980070026086a337c0e710450f6e1f183da8c2f1e8441c82d52a82185c187464f8d8623ba311c45d098e0f7a258c05700a61c4c263845d09611866312862b0841182e0a481470e45182621d93fd083e5734a86411983be04622f6c2730452544a2f4d5030f99174624e946a8b7f05240e245bd802e4b4a2ccc017167115ce06c886c8a3b03642f4451982860aec98143838f8e216406180130705144e32286471a5d12d61d2803f01ce051c3d444918072035c3cf448d81be039c7ff43eb88ba1c4c7b3412b8106020430640cf802e1a0438c83970b965f6c067821926764f7409584b487bf1bd423c43dd877e1fda1edc0df2c950ece1d283ad24e90d5e01d80391f210c5638986f51ae90b8612a82d503ea1bc432888e111be23647ad880b103a4b1494f8267301e5e641708315075208d40a18a12855b0b4c17d8342850b2de4591831d1669092600b80fd25a2092439b4281802e014c9dd40c781ba031a11fc4a12b4a00c41cc421d85ce332a10dc03f07c60e94a12407b8f16556203cd81d061d01de7769363252d007e81a827523250076377978a802f01dc00b801d003e2b4c561967f003a007c03b8017158608fc4d58977055e28a412b866711c2202c44793a305022ab200fc23f00f2007c4d0867d00f609e200fc21d00f20ab400f8077055e25cc323893d0cfa086c13c421d843a154c03c82ad0cfa01dc323832b047e5fcc4d089ef0646287203cc2ad003e08fc03c8285134901e6156807900ee) (q (ReplayFast.packedGroup 6 0x42cc34390c09aeb34e40738bc71ab21a1cb24912a9ab3039c88b91d32442456c0258233075a284a69cd1970d0e46a2182c231060933be97e909523060c1616d83048917449c85f9257249e47742458fe899ab051c66a4cd7805205ba66ad109214a3f4c8f591f30096040c06f83a904721eba0fec23105b65a4c3e987fb03fa52bc2cb921095572adc555900e90cf0b6c43347518ea21242668d2f70f7a43f2109d621139246f487e9095234e47148c19191074659e43de82db05d2084c3ea4ccf809e01348884ccb809a012480c4cc7a3be08cc92d4c9f9f42004c87d4c7d846208e48c24bf980962fe24a6c94d22fd08f602a823d0115309621492f7075a0e7cb1091be85f30be41d68c2505b63fac69c9054984b3f5c69c903e85f3300c17c9631225608cc88342f9846208e417c8cc9221d300e01d87bd18060b6c894901d1f4e59c402493a898071ef401d8fa3202e442c1f28049044e1ea2600c4870912491c5ffc41b24712ff6b1f94bb1f612feeaff915e97f3012480a4bf38cfa5cc46c34bed8cfa1e525ddc03b2b812e6e3e687d917762e6c7d08fbf043a3f025ebd08d231246841168ab08147028c0cf816e975b039c4f391a094fb0f0c3968a7d0f292ce6b2384e09533426c8819195167246ca4f3ca9909d5213e0d3969a8f572adc1ab89ed109e41bc84a908f2126422c09e82e9074a08ac3d5484f978e04743e989e7109e464487e8867234d279e87d91a510ce4632427c84f0f760e94b348bad13cd2a860738aa0978f050c0a0813921ed2eee8189015043a40ba5d9cf2d1e561b8a517d0b9247e48ac90f8a2f2239177e09e80128baf17942ef85d71c1d2ebe7fe8ff3145e3ea24c6c05113192eb61f192f32ca10dc67ed921d074a0f8c1b84ba1803602fa5bad0b921763e548598b75216d2e7e0a38012945f08e45174b9b8f9a1d469c894d48aab077c70843db8aaa1d44830905d07b63e322aad1731f6e409c2aa916c96eb051c11c83a900252b2684a92f7211e41bc7c89099212604f45644b3985da332239dd1670e764592573d0830cde4202569d247090e448a180c2e906012b36566928b07464a02566c3ad073e4a12564c23900252b0e82896411fcd2af655e80df01ce3f8255ecfbd01c6467254aca95205a035c7de4ab7956e2af407180dd1f0d2af67e380d720652ade06f80e701b23e2a55ac4e50a19273e259847d022a273a559d0ef22825afc8124ab1a33a468487a83ad0f792ab68299021043a4162555cf99011e3872553c147027641ca552c48f2c092a8e02880eb01152a8606c9060953f52f4a5c904a9533174cba74a9581be03647c44a3ba34242ec51d8fe48d230f0c270468f8d2218443474a919fba42d48cc9119244a038cb2447098c8e1b9c3844a8da34642f42b9915e9517191c3258974950f5eec2294a85a7ae1bb4a5f49d9a3ba3fa413290bf1fd2414c4ec91268f7f08d4182c1430f7e0c12540c0db206529f6306926f011529e67cc9079219e00e4025813b2cb929d683e8f9d21a604ec1f18a6525c2297a538ca7121b529ce86d9649227d29c651d8ffc94df06846c04a6b81ca03a48e24a65a1b6426483e90af219203a42f640b984ca02e2531c13b0bd9297e072907d214e434c86b813b045e07e252ed0851f3a429c808800d29ae52ea52cc049203d292e7e580e11495295606d80e11f0d290eba287ec8f6b03947ce90a72022290c13287b48a3b401c28e906c824b040c0924a4fa0f6431c2f690ac949746148808fcb045e0994a7487bc948f0e8c3de436386c611f2522c54d09c1276604789d8948740440478f9c948340d406d8a14947b438c504914894770504bf594c28e77013c39d4a3781ca03847df4a339f423f0c517c3a90f7928a6085813094473e7c7cc856f1f35287608e87bd0faa178cb2c4a1981ee114a2ddc1410b7512d63e784b485ff050c17f4a15a1321ef48804a118cb65fba506d265058e017a504c4e1090257a2502c3b5094228060a884e093f7024c0b049f3863a0c7c61249ef874a596a202c6270c6e10124f6c04d009240aa4f5c04f009a463a4f4c9e913d608dc114920893d727a4900822d244127a61158239046a480a4f3cfbb04563efa4f0d4ff017d13f632084fd1b0d27762c385d30d350a4e16a82932ece1aca008c275002127666c280b093ab050c3d749d3874a004a4e7c37300690dd61ba85b087970144a62809b07960d9401a4781899a4efa2d5c7810b5516662bd857702a7054c07d85988d6b095435a49cba58a181c16b831d30450c3e46c92c5061e22446fb430f84aa236496288df0e8e0c3c776831916de317cb9492d91b6e13ac22b8df50dce5c04b968dee85c323847ad82e12921271e9eb890d254e32ea4e2c6551ba9005e0288016938707940ff49bf9f8609948c049b98096546406180010f3d26de078805102ae1662097c10b025d1f0e07383e50f861fb43f787d9270e5374ad649b5820656b24d9c7412dbd1dee3c5877a93632ca417d8b8c935f0214bc4493592f61902014c02b005124ce499893493572c4459a8ae52eba2dba4a0d3e312820e624d2d14505ce497a4d0c2d505ae325a4c8c99117a9267692591e5218a48947f7920d1337099408c447bad0a11ea4cccc8905ae32624bcc2d512f1265618d831f1a0924d649a8bde86a30abc1a84991978a) (ReplayFast.packedGroup 6 0x1dc4a6281810eda1e2c72c82a10d06531411d92a90136106ca1a409b89d653149ac823b25521a0c307830f0bb60f5c97684d11b6e019497b89c713ce0afc52f87ed05761f64887821d23cd02667248771069a1a0c3a4878504261e2c3b6818106ca5314075852b16724b3c72c89550542026436581150136216c551839b14fa1e2cb9784d1a98a0f5c4f384d11aea39c45358e388137022410b84e109320f2a04cc34d1c921db43b8821303021d243c2878b06ca531459c8e5905424b3c4aa83d701d6026c028852b0132273c97f821704321384348885b07362872738d095236e453c8de8bc72a1535d68ce8e45145d28764f384d1247e49fc86d9171238a039470d804f178e284a268cbad1aea2874218814709a10c3e65d8979061d0d96295829f00be0a9402a86390c7e027c12e84b3022a00d41b28499054e606c0504e6f88ae27726e7ce6f249644bc174920c861f24346fa8cbb1b9e34746b7830f254d39be737912705ca444a737c2e705da481a736c2e705da462a735c90d17022c4c57d8b25166e192c1914e6985ce57ca731cb471cc62d8a5c3c5532b9d1b362ed8b868a571b342954e65805e05ba731c50b16ed2ce61df8b389cc3055c18580891671396e5a38b11166a2be45bb86492d8d3966316981898fb1a0c3028c7d0bae46a272bc13b028e449a72ac2350452462a729c42b168d39462c88f7a9c9f020c4d784e09c93084c0c083371c8f141ca304e39920638e46db4e4593ce2ac2721c3b50c3139062ee8e3994be3876a2887ef0f9e59e4b0e90ec9b6f48c491b90bb2a1645724f6d61d2cf243aa28ec3c3077e27b428e4dad8866240c0de87ef0fe61f3c3378dad009659e4b3490cc9b5b240c0de87ef0f9e387483b4059891e01626cbd1a5211e33461d287bc999f04f4b3494fd2301332e85b90b3215208acb3446a5a32e43d48c486a52119147628e8bd6984b012c66549c79aea36dc85f4973a2d61a1c8b4473b83d600d22aac7af0f7a0414872451da5ee4bf4211cd9719a10fc633e83d18846107c1e883988533039cb8e42978096333a109c78507760a5c2ae821302ae2912109c73b01760d9c0028749052e1db41f8847308da1da437181ed08de0984136837b12e60b443b8855d04260dcc1fb83d70f0a240c1a681770a3a014414c80350202240c27581bf0fda1fbc3ff87cf1102045c2aa80e5149e14444e386e711c2237c7ad881d2a8e32eca4f8d1c8aab42a4859909f0aaa41c228ec26d0ee2157425b829f153e0154b998035037604043f687ef0fb21f3c08b851d024612041a04ab181ca039c91f4a9f81ca2a7a3b7c78b09c10a5e39d83f708e611b423782970ede548455c80bd156125ee55c935e8edf0d9c00287490ede1dac19483f1100b25ec371429786ce00143a4880484270d2439d80bb0e920d9c002847308da0a5c3b486e30eda0fc40f6826106f625cc3b8855d06e60fdc1dd8785148a07b42ae83bb0d06021403884c90c1e00d4088834d25fa28744f682990836172c5d68212943b4bf450e4bad81d22eb25ebcdad21290a5e3c5873b06ce0014239846d0e920a5c402c8052c8e1dbc1f8832912f50a5e39d837b08e60eec236846f0f0a1a0c270808502ae183c1bd8085040e04dc038837301760fdc05e82972a422ae4558c1770362580a50eca1d156242324f6ca81153d0d062758b550dfe13ac3508b6e852f0d0414b429b942a2f5a14bd2fd06ce00143a486830ede1dac1f886e303da098414b80350536084c4f681011b5a3094a5c87ae8e771e2c39d4e1dac3a16ec87482db21cd2ab6b3c81030f9a5b0c3ec80e7117648d4247923c954f53f484f4a47acf21f343e787d90fde06ec07380d915591cee3c28a47154d003e4818e411c7203940dd87ef0f9e003c39d82b11c39003e0078093022e41b2720ce410206042484286872105390648180e51c5f4edcad64aa7a98a0d9c0028473077611b43c28749017e4c24b59802b066e38bc3b480290dc5240e0a08aa68e7703940dd8e1d0fde1fcc15782770f9e240c39d961d20e938f609d938f037538e68108687204538beb23952107761a0c2708ab9010a5b6c312842680ef13ac5bb8af9168e2cd403b8b2285ff43dc83790f921e243cc17282db05fd291e15383372c8d285650a91bd21fa425452391c49c57189469cc3370efd287669c90fd212a47148d39183027a0b6c50e4d3985561a1c6d68d39220246148a891b11c530b9c0054a158d0e2852540c0e91501386e11b822f046a376c8f04e15a6064e4cb1f41e383fe00cc0f194f4954b023c9818e1d0fde0abc98540b1a5fa1ef40588751827a423a058c7bd00961a0c00990952c0e03c4804808f00721b3c3a887b9055e02c206dc0d501ca03a406d80e11f0e3f0c7d08fc72c0e0f5c20984111f922a947e24e119f4a447c88d94d32035177e7de919b21ea4bdc2ef919c9c133824918839d246d38261d483a3245137562148dd516ea1ef47048fa49c1b03542298abc9b87376c6e14e098f7a004c88d4a15942a0e7c8df4d859b0a35ea703c42901c62ac2700c973040a37be2c986e29bc747bc89b803d2c49376e112959713d137561d283ad2461370e118823923ad36f601f93569b6f493c8939257075208dc3de4dada11a1a1c84c4d97885228543438ab09b0b039cb2491169aeb35ec0bb8d749af7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e1c3e789ed02422b9c7cc800d21490be684a91af234e460c87e914f03d708d471440138d06004c0f582bf2bf20a842a9807683d707ac6d68235045e441a0f5c90303761fbc3e796791b5a048611a822f2141004e00983a5085626fc5f040138426004c0f58109024245f41178d968243012c11a8ccf0aaa1f7c84882e70241084e5e3875120dd07ae87b8235193d019e55e8067233a42e48ea921f01630b6c2dd4067957a1a0c52586f70b6618b495485950786019c04281370c1a02c40dd87ed0fde1fcc9c887d910960dc40f585cb0542106c2a98c2517fa396c665821d203507ae0dd87ef0f9e1fcc0f585531ca60b640808117154e41c2058d19722f643d48cd908d04623342033c54d0d21004e7d7914b229a08d400940378d061e14110855d000e292c95486f70b1a16541a6876d0ed21dc403f87490306044c05885b30a5611f4315821308be04dc537805f156e00dc03382f905ff0bfc52385bb224e0b6c88442ffa01e2aac13b90c485f304dc3418553084257e461282ff05f2201c11a8229154a3f6217fce63149d0be652382f9074a10ac2758cab19f20bec89242f998062eea033cab705f23f1c8d3918321fa425403382350f790be655b81370d061084afc87ab1caa0bfc6cb82f91f22274c84942f98f7a0b6c1d29180806f2adc3b8803705f206ec3f787cf10960c141b885531c22396c1738b1c860b42e4432921e85f3465c8cc90f502364232058ca4b0dee16845224007869a088403f834105f214940bd80b10baa271c0038a1514be386c182841b1c3a2972003c9c7000e28bc5ba8dd504723562182c95b01d6378c00996251f550be61a6807f04420d0420180b1138e175434196ab0cbe1db43b8874900c6060c05487b5000e297c46a855302de0404182841b05f10c160038a5f2e5e578c53a4007846e1a1c2458a7919aa2ebc18282db04ca001c2f18bba8f6b271c2ea8a2f142a375411c8d8489a328dc3f7434189a208841b3855d0f0a12dc2a68553068113461a6807f09a2271c2ea846f030608843b484730e920d9c00281130aba4aa446a855314de05bc0468a6b13b2297c17cc7b505f216ea4ecc68713b21f047c5903b0a32403a535c7c11cc6413252fd0db14e2495c16d91f294970f0c3078069010a0afa522c8d50e92018c5f9818284431e141108a450f163982522c33d0441108e28e92f708462f5a110c78b0441290634186051c36175c51d9220938f271c72b4a3b9c36370a4e3c13b028e445c343912a90cb59e4b4991088bdb044c05145d581ca2af228ecabd01d203847e344d18a3a4bf45eb89550d0e3f1c8d390fd01c233bc2f187bc86af175c04d86ce8443134419b89c702f60cdc72384d1066e1a0c3c2807f10ca0d341df95210c0a12dc1b3964715721fdc270935f07ae021409b94610df20d5c2ef80d10442279c50a80e50baa06ec3f78a3720fa17b48574a378f9e089cb3c8faa942b28ec91091d705b642ea352c03b007a00e47c945df86ca2dbc32286a1150a2e4a1abc6830c0a0d5c97e8955013628540688221052e1a9417f85df0d9e1ef43dc8f910172422250ac6830c0a0d944aad1852352468484c82db1495177e0708a37056e3ee47c88fc105ce0b6c5d540b1a5ee25542ef8687236e3f1c87e80e10161219626883370f0a01fc1a68e470d06548430283bb2c8e2ae4270813714820f5c50a8e4503761fcc4328a4513ce29ca522c6830c0a279cb0d91f124a6435c28c8ff8942b1a0c30292fd0a3a28540708bad1f8d2906a908ab906c255724e7c02d2ded271e03f87850d06273c292846f069a271c50ed6470fed271e0d886832a4218144e386830c0a0d945588e1d219242148608e6920f9273e03f81828bbf4bf455e85df232d271e1b28955a5ee46848dc8fcb220229ac05843f1883e0ed41f8494db08e60f448644d18f1613422cbc597152113463418785066e1b3423784d08d9b548437b96ab0b66547c312945c89a31a0c3c283372a421bdc26886cd2d5611f422e951e8d9b1a0ca9092a90dee16343a494fb2c8e1d9c3fb8ab92a3e5a842d645dd8fde1f3c3f8803b2cf258a489d45978b2e03942ea8687218a592489745d5a19259248984597a3621a1c8d7451da5fa2f5c8ce8e071f791346a9086f70daa591c715951f0b5910ce122830a8767297c85d43658d9a2dfc2e98b7a857f0ed49f542138b1a1bdcb5592ff0d2101fe03f8e490f161e140f1c54d02ae1384044830a80ff05dc03f40eb873e0eca04dc5dd0bc617547074099998e08c411c91f880ff39243b687690ee21e2c10987850e921a0c1a6818101322e1cb99809b010e021403f813700c603acb03840f2a2a0f5c05d8261138607a421992a9184a172c735860f13d2078c15d93571c82382215dc0e501b240e482785972091078e4f486a5236a253452082ff0bb6173c7368d3281d7078c0758e6a83c7132403f8085010e1a0c2c686f703c6547c15d85a313864bd405042bba55201da0f1d2b70b62078c30c409b8f0a1e2c724877116720264109834d03021db43a4809b057602241cd83c3286e14741038221153e240c2198c2513d24d5a15dc7850f16291472440eb95f22c445bb96cb15c9026e295858d0dee4b3c23e92ff2c4e138472180a0813339243b8834d03021db43c582130f0a1d241b28099010e021409b84c90826) (ReplayFast.packedGroup 6 0xb948964557af2613aa219c43329721472219d1c722e64374550886c87b7398c2aa429d8a0e51b2136c4eb0ba6367a116ca39152e142c53641a986520b3a08bcfe7200a1a1c7ff409f8a92398a03bc09f0aae01dc0bf843308de11ac23882950d0617740038553022e060433e841b0352547c199834502da51ac0f1829703fa2a64566848d13124d5c70e886d045a08e48ab41178aa6027c2ab807702fe10cc23786830bba001c0c0946b053a2adc003868306660d140fe8e4f04da045c0dd87ed0fde4e449c383da822f07f455b8ac922a604145cd81168ba301d403884e0853b547c199936e80ef001c219809f0aae0a5434185dd08d611c40bf818100ee19f420d81a92a3e019c28e41a9a6de1c5497385cb053a50a203bc09f02fe1a0c21985dd0302019c2ab8007035214741e185d5065201da28ec96103ce21b4185c5d1217906a604f817f0866155c00382950a3a05440d4830b06b1147604f817f065606b204fc53d0d06001c219851d06960a540c196f3298a393c015809f066619fc154936f043d11b62fa83bb0a0e11b228ec53d0866147436286d311ba17d43b9800709c2055c1ac45f58abe54222eec3bf0ab6175e47d84e08a3b14f428e45d5a6de502c1ac45d1a1c61a1c86e45b3a206425c8d5919510ce461a28ec5b3000e14722d9c0072ffd165e09d9003154a419a2aad287248a1a1c9474545b02e4922295c3bf08a510ce219800709aa1c3c28ed46d25aa122a268d027154a3eda090c1bb0fda4e4443694bb02424034805839d26ad122e18c8e5a88c311848e3446d866a1de2230d14122e6485c40b92588867001c6a644058bea022a0f3d2e923450296052847108d611bc20286e2814b018c0f3407f8cfa1d241f880a501a618ac0168e2127aa01fa211c3c927fd0f3e04e80be87670f3c056437192ee0a7407f4357a5c20aa217fc04b05fd0d060a88a28864b28ec70d91d304664882182c15706150a56044951c84cb2ae428342218496263203fc67d00fd084e59385cf164902e625980b883fb240c10941e7a9f6100a05cc6f72d6e00d2012c025003605ba003c34f000d026e2368e5106f9001e1a48006806f05049ab4007806e001c2a985d0806f0cdc00380370f0a1e2cb23815109c20224b5381fe806f0cdc01b407faa7e557201bc09b0f0a1a0ca9080370c0a1bdc36685b30a421894283877e806f1e1434182950a42149450e82950a421e1404d96ab000e2814a90815128c2591c20f96af09c258bc01781010112087c01b807f13ce495c93491f321b6485411882e52a6101fe05c81fd03020d342eb806703ce099403f899d10da088201bd6ab006e14840c0834d1482019c4f3830484cb019c05c81e700fe21b485290bf1f3209945824305942a0c14192886d21a635ec5cf8f9c864b2f5c4f589d523510c168a889731f6a2e7c8b142bfa60e587203fc07f22aa09947d942958136391a0fed25723e60b6c86d40b98172425204dc0070136591c0038785077605443b741e7a172487c16d91d481b7191c32597be8173469c16d918281370d9c00284730e921dac086832b260901fe8b0908322aa07f48b840298282284a011c14710610036027804d00924112003c785000e00340ab8432801f56e4121943d0dc5003604d855d0d061e1405c8525001a11ac238874900fe001c3b8876900461db40bd834d04763804033858d0dc6079ca1e80292da602240408085044a091c31682bf09c2108c15084810aa2240c069800f01b502e63a4878500fe001c04d87710ed2008c0c1823b01721bdc14a85a3148902e62ae80b9040a15442a2829b8056399214ac52b00c61db43b487490d061bdc95b92d708fa044c97f862b001a118422f8a6f08420ed4a7a402386ce11bc2368473000a060c01186e281371e2c04d40db9baa28ba04dc337000e1e1404d9647017302e4044820681371a0c3c2809b000e0cdca9081e525ae036a0f2c3c326a5036e34195210dee4adc312862b0efe1c5c06d8e2109c202140ff80332761078e01d803f00723e5a075c1ff29e237ba04dc0070f0a0eec19b964701361e2c05cc4e1010a081a04dc78b00fe001c34187850b4e11bc1a683372a42591c55c818301364b844f4837b01b602e448180670b2e1d9c1dd8757054e138404280eb03fe0794150941b02d606ec9e887ed1086078c5398dcf0bba0c9485c822184e642aa0f1c90303761fb44428843052e27a4275899103c6088453282af0b76318419289a50a5e39bc2964221a1762ab489041e38532174c14a40eb8f0a0cdcb2386832a422ae41bd841f01b715bc3fb40b980ce0a6a04dc367000a11cc3a494fb0047044c01140078f0a08842ae81e3000d019e2ea851c806f026c075927f073a49e2003c0370d061e14110855d000e154c00692a91496103cb9783d7069a1da43b8807f0826019c05c80db12060be217fc04f14b10be61b281bb09a20eca05cc6a518fa25541098bf914aa0d5c3dc82f9017259b481442f994663e42033c52508e60fd452240378d061e14110855d000e154c00692a91496103cb97834d00fe0d9450a401388262a52006c55d0a9a1fda003c34d04421db43b487710aba01fc3c287490d06001c525858d0dee4aa401b846b08de05ec37185b30c5a019c06d801305f2395c006841b05fd003617c8e570376395c35287ef0fe6)) (q (ReplayFast.packedGroup 6 0x1a64c0806881db35842858d7681b7015cb0f83930e7502fe991868c814b1914325890c81472c6456d8b1716122714576409981460abc04c40698792543443e8402804b0f0cb6e860480270f0c94e4011814a09b400880070026511c34180250a4a0a341f893f72b9d0096052806904da00440038013288e00944cb80bf01b60fdc28340db84ca580a05fc013000e19f400880a500d20094136944701b60efc9fb95cf11a202fa06dc013000e511ca6283f0813703740749050811b03944364025854e03dc2be401180221494012407f81364d5a012c0070026004403497df000e01a403f80a500264fdc13682a7004901fe00380130022511c33e877712f6141a034c00700264fdc13680a5288e03b2008c26d28d6001c00994870666004c0039447014a09b49fb80ed0d0601fc146829b088a0044012d41b030500460098007288e029413693f701da080c03f83bf0cfa2344341829b088a265c369828d28b210a4a4383190daa1b1425b84d70a0e2ae421396970c560d8401285cd0c1a0794a82824100d208943528101022a036c0ad81fd05fe1dc4008821f2d864d5c1618b3107024362012c5ad25c2060c012816f0662089408081fd05fe080c00882dd2d860234871407f8026001ca2380a504da4fdc07689970da21a0c03f81c58a4215f203fc2a700fd03b633e962b07e203b4069802d07aa553a046c1c50fe6023451190d907461782046c1c50fe200ec046961885bb448c14ed64921790236b1485e324aa0234595429b877e175a148c0e101c64902146c3bf0ace175a136c00700260caca43408d811a484a10fc689116a20e43d08311119e4e72101c767152907b61838be08353165c8a14175828204ec83f413787520e8c93b41118282051c86140a58026001c9494099921a173c5f7407785862ed45d196c71809006e3489148802701dc0bb801b00ee1a0c04c80130222149420981a10149044604c85250a7a01dc00984130132100c1b380050e9211cc2a481110ee617b2088c00700ee004c0d0801b0132104ca86840325ae106cb978367096e1de437c85de8027026400d80770d06154c2928013086619dc38a80a50ab6103c52585cb04764aa2052c4330e2a19dc2c78749014a14f452540a5880619742d283cd1b0d004e00d80990a4a154c1eb80772a5e149c0038749096e1a0c0ba80a5077e156cb15840f054e0a54270972f00c604dc0ab867d0a9204443b9829b043e080c0f681a900265cbc17c85b283db0fd42398d8682231de437c850706ce177a052c53d0132100c1b3800500ee0eeca868749079211cc1b981110ee60294089959b05b904460ba801b0132100c1dd84e102ae001c03b952f26de04420bad2d7013104464f392732292438c08d9262813314f404c40ab938616a432040998aa60264194848a8133154c00d8295054e1a0c2ee80772a5e001c3a4936f2a3e044433e85490ef2273c36286d30da24f54182835902f6141c46e82cf06fa05d420c828d052216a4352829703fa2b34055848d1cc602649ab41758842186431f83572dad044600d800700ee17d40ba83bb053902ae8e580ab04d901a61e1860d00d20794039824103de02e2055cfcd23920f948e3401b8a7a006a04ec2e92431006e03b81770035026e06c80df1f19006e2a4868300ee1c3c04d86f5000e02ac2a983bf28da1dd496c968d0b9a104ca978749013a044403181131b0e05bc00d831913550236174913c8037023439984db0bfe19742d1801b066a03540f64307988e35246cf835119f107b60fe8ae503da4a3216ccc6718a6142c62341ed9cc60ed2088c46b0a4a1c9439f888681571bd438780070e6e0cc42db40a398c2173c62f409b813605dc03b409b8aa61c3c03b8749013602942a4809d8222335a04dc5b70eea154c04e870f00ee1d2434187290786028c27d84f900c611f4089872501360b642d081ed09f9028e39480a302f6018c32f8d8681471ca42c685ef0226028c4e78d8727aa1862008d1a3206e11b4881801123290276003870f0dea1cdc0558077013a154c3a4946f06723a3c089843681571bd43b585530a92001c3878737060e01dc3a4946d0cfa0ce40558e8f0bda03fa055c7370156055c42d84210982028c74781128ed716dc003870f0dea0cec39b45b78e1e001ca3640778a7a01da236d1ab22060ba48ca443387861834123966e876b1f0483342bb8272050c89641e98b6e492203bc0770a4e001c3a486830aa619f41e4852508da02ec05e876b052a51ac18283b52c56103c20989c907f6018c283864128da4b5413089c3035207a495485cb149616cc5b783650576387487143b58d061dac03b85530a4a108c5258295000e0c14a3583b50e2a1dcc1b2927324c645241738b22876b001c03b876b0d0614942118a4b052a11b405e83c90cfa51b496a81a9170e10841da85f508651dae03b846d017a154c1e4867d000e1d2438786f509b2136ca3692d9170e1dac3b784208ee3198c3338afc8edf1a0c4e483190dea02ec292833100c61cdca8a85cd04c2009c41989aa8ed7015c42d89410b7a512a236c0770a4a19f4003876b08da060a3b5c077000e1c3ca368525066a060a3b4c6c90dbe1b74409401380261d9e0728a548ea304ec0a3912c8d9b452489186918d0e45022dbd2050b6e48e233fc2ed05d249322ead133222a) (ReplayFast.packedGroup 6 0x350c64a8bcf19e234d418f894e819331e46218c87174e198cbc2408d8db624d200dc01b08360234263858d0b1e1a0c1b29738803703240b98683011a131c00d80c90226106c0aa817d068e06a40ea8507099e0f0c4bb816508ba1a0c37b847d0b4e398c922900321be45d48fd925d133648620d4c683011a106c263801b078603240aa817d068e0cd424e849b0932075408982ff1262022c95782471cc607aa089c3c308ba044cb4540c9819205dc1ed81a90192006c263841b011a1a0c2608a0509ba531420f44dd940a128c26483c3017a4b3c4bb86050b9618c4b7484732fad130624081650d06141ca628e6309f50f6e064801b0786131c34180f7139228641fd84cf052f0f0c26486f709b906a6064801b098e106c0468683090212740bb81a90a0e531429784fa8353032424a801b0786131c3418a19022750e426740c9811a13240c193170d06023420d84c7003603241ed81830a0e4abc34184cf0352360424084c108ba019c1e186830dee11f42d385a10d4a379494d940b266208940fe8113093e0a5c7318b4723924a1c215c42b26ad06a673181a889833dfc7268ee91d4a1f0c7b943db899e11742648183259e14acbb9812a81934abc34184c700360f0c24d84990192023420d84c903060bfc24e84cf0dee398c7bf84c085ff5434967860f0c0a09042e540c9893a006c263841b011a1a0c267841303521324967852e8037032422e84c5098e106c046801b093a28140bb850107b6155428e82fe87b7117428086830902165c50c401b8192132422e84c5098e106c046868302ee006c280949509fa4b5c50c83da8037132426284c70836006c06484c9098a131c20d808d0d06151c50c40c9898e0324502849d08ba106c046855102e60754280859d0aaa580c731459d898a117424e8501140a1a0c240968b0b2f52541eb92d716de0d94948928522ee4a3cb0284e508662daa2a8c0c90992023498b818281c708141b290052396498c871851923fd032626484c5098e106c06483470aa215540b980e28aa3032426484c5098e106c04686830a8e5a2a064c41b0192079c03386cd027658c418540c9898e106c04692af09921314a4a84fd25ae398c0644547a5ae525427e452fa55e398a28ed64512c1141e21184ce89ff24bc9ab44fd86ca28f227dd1c9228645d4a63906689bb00944bb9334899f1814a498241266913060898d810351124606c81bc8917050470a44338c9a2a12213c9a112710fc63c784dc859319d416443ef8276235a1eec64b10f10f560248490879b06646c141398a7a5bf2092c13902490e060728a8086eb1bdc1ba431186561dea182c56f07b90be6333947484c7142c1314249877e092211bc54f09fd089e3c984ce822f198c30140c9a006472486f9245251e037c11b914303521ef420883a3250501068ec84330082488a04cc6370c5e109c3b4408d811a0d1c17c8051011a055c2628099049a032204cc08d05f20d24be88331013215540f3811702ee06fc98383048133117434189b701e214ac06894950131006e1858a090a4e127400d9122822f0c2c0f38067022e21b4a2889610fde066411383e507a90be60468347011a0be4198841885f302341a497d106625954263868307e24ee422e854f2c1254a4bd5829f0b9214ac04cd43901310b660da96e1021600d20d4c203035102361e6817d0119006e18582ff1412127400d408d85b2130417c84c708ba0f34341838106220234074851d06b206ac0d294c508463794302438185b2122c17cc3cd02fa1a0c1e684c10a9e272428382f9082258241abc1a506b10be634183cd098a286426082d908ba27249d3854f28720f5c1f784290a8e06bc1dd84a106325f6c1c0811105f20d5a1c0d1ab2136050c1c040b1a1ba496405891f489831a0c2638bed0981109e250842689f318c431d842685f3016c187882b05f113063ca87170aa234e2253c54f035d0f360e383cc81c70c2c0718a09228112368d18fe7217a21cc8af448b8a9e107c25081ae879b0b640c143bb835a12740d942d985b2061c20d819f06b10b660b5817705b10aee87082bb24c10b660b984c7083611ac101854f08ba056c24081b51bca07f424583bb03761fb43f788850f9e22041e684eb05b214ba189c6e730490b6618c84a911d61e8441c8327091a0b640f6831301d912361eb94390a220294b00448ba006437c8339143112622ea235c19b06b106a68e481a924890ae60dd82b90fda08d49c88fed29aa415a21bd22722460b9c9114433a246129c85e441b898e1a0c0038794864b376c1924419a7720fd62a7841e87e3126c25181b4816b02d415794d487ab4374b249140818b024c06243cda1c259e48a343bba13640dc7e694f722050ed6b20906a8703426c8a991c12a1646ea1abd15f217a48e4a85923286a340dcb208fcc862349048af91a3217a0414183c0e72d850c164b0961d061502368e390dd011a45ca15dc2db23f907ae86f925d248a450c938917503d647ea071c30b12c2045c15d94e507ca038c3e542ffa512541c923409992b2489c04c927285f32fdc1578c6882374374935925902364502153c7f906be141a14dc3ad0bcd0a36446859c84db015c01a84b306be11f2132c76304ca364418d8d4084cb1d8c642421f86c2063c96341e5890634520b7c6250c5a0a82080c80513c1))) (q (q (ReplayFast.packedGroup 6 0x207c03594c5008201dc0f68959023649c41f28ff080ef531400d834b0332060a020c00f2556006c1a683330d0605b49d384c7266a004c26280510992207c4c6824308de5aac020406b898e14942119335274e25644f39272801f006c1a6833306960d140068481083201ac26284c70992003c24e85431cc601dc8a1906723924974943927105ce037471e407782f606040fe80ff156e06ec05a87ec801f006c1a684c709921174262834b06661064341841f2806128424f83971cc6004c0078557251d003e341801306960d340bd818108de11c427e82b1001e16c2035c00d00360d2c1998419069a1a0c1e4830b010626bc26385250a0e108ca4a806b093a13f2035d495098e107c25084fc80832564781830e804b191cb438582801b1324006804100360d3434183bf01fa08f499a951b098e1174a1c8013077e279c51e400d804a0104341801b077e546c24e846502a2014c3e88243044a03f411e8849094205dc1a5834d068a0f5c1e686a5001a0ed41a88111070e0e8c03f404182f60096020802500360ccc1a5834d09921a0c1df951b01fa08f499a8077092a153c263806a80ef1a0c1df80fd047a4cd4a8d81b1098e1174035d439002613f2020c01b02a2014c1df881f004a0d34199834b02a2014c3e8824309461284aca8849077e03f411e8683274e546c1e484290556060c05d83fb139216bc052804101461dc45bb868d264a59fa020c5af014a02bc250849d0946125c9d3842907765e8c20a83cb011a07bc128863d02021b9402096d912662434c01807680830294405880d11c222f4c12868d0226199c06440258d06006c1df85252a35006e020809900d60d3c34186c90b1e189c00d846f004a576400c95c5066e0d24002803f0da218bc056849d093256ac4e3832526ad00963968024815b1dfc26387948133006c0bd809900821b7c34183bf0036270436e81150a4a02b204cc04100d60cdc05b8683077e006c4e0842906921b44317858d0b1e1424029849d02a21dfc04c80b1256606a2058c58f0b26088a04cc58d0b26081436886d7049e005c04c40ad877e18dc31c845301e202b4b93406b803601040bf806b02f601842408ec51dce084c751406b808202c4747801b02fe1a0c1df8005007e11bc3178637090212744dd953f07ae3cac7c28ee71d0e3d9407280c1026e050403540b1803605ec05840d588221da2058c683003601042c785c107865b8c4bb858d0c5e102ca8281811e7a3c647808ec51d0e5d2c08c4041803605fc0204067a56209cc13b90468083006c0bd804080bb120c61340418836006c0c081e72caa0ae402084c90162079c263805d01aa019c1e18683025618344bb822508c207f403383c301fe394c0ea40d586b2010426480b103ce0f0c9d3837126690176020801b08de131c0f3868303d6133a020c2970d06131c0f3801b08de13241e184810a4a114c07880d502560e5c99a823b2caa07f402e81e301fe010409084d0852f1a0c26381e70992006c23880b109461274502829701e213e4beb42978d06133c237865d087e0a5a15cc4a3003611c405884c7140a127422e84c1056339347638ee91d12080e06f886c83d71974b9a40b18036060405840b582ea4e443ec8ab3024622ec08490868163079c1e184c70162132405a80ffa136282488140b583ce59540f384c7016202d4341801b08de13241e183590356080c07f40b58786006c2378683099206c419880b501ca03fe1ed82ff03fa12040f581bb08fa1fb43ec84a707c644e450490d48163079c00d84c7140a11bcb2a80b12346454c8e0909b23563f348dd8105009e050c11a80e1073a1eba058c1e7098e595405840b58d060ac48af90bd1c1a21b2058c3c300360544237868308e2281424e849700a60d640d28203016a0ae407f8977011600341128247016102d61eb80b4857314ac09584f9046d0ac61eb848c81e303c429540b182221a9410180b1085602d60888ac3016a0ad415882b8816b078c02e81bb26ae1fbc9c384dd073a417405a8ff689bb45bcb258ffa816b1fb43f79391270e02d21edc3d703d707f424083db23463f3407081ea87b70f6c8918fe722be037c10943db81ca13741ed81ba89bb039483f90ef105a3eb21edc7ed0fb222ec09183db02123e3a253cf9f11763eb224dc80f2e0911f60339141238e084c8b9437186e20cba0f5d09b1f9a454c0f5910286175a6c24c8c6483cf006c0bf868303ce0c2ca4a852b01e20354253801b08de11c420d84c7077e2704240817b05fe126c50289e708f9130608686e10dc5129e34181e70616525420d852b01e2035400d846f099211c426383bf1382120424d84a7140a0d9423e44a7877e13f224dc52b010211741df94012d561894314862b287a4bfc371849f2a7d0c2e292801a83cf006c0c0841b00360c2c0bd817f12c2079c033886c870758fc828436d91760e0c3ef406b809e1ea4035884b10ba0db223ed005250a49f48358759011e030ea9b80c2876b0ed480243879ff6590482f436d86b60db41c343db8fda1fbc3ec938729ba048a17fc52b01e2129a109c13b021238ba0f5c8bb26fa592a0eac92b09fd06a605281eb0ea6238446c8f5b111e06a40ea89cb2f820b0c2e78b3683d72cb45cb8b3f0cf62ba20eacb8b17062c644808aea83532c94583821329222b72089cd2f185e) (ReplayFast.packedGroup 6 0x12d2014c02903020064002803f0b1a3b9c7c28e8707120ea406082011e32013401b40298a4200a4024984d299a091c0c097252e962ec2014c62f0c4e1aa402480ec801f05fc007834d0052003cadc818101333b9c79e8f011d0e14647254029868a003e0bf858d0b2608140078521042a00a41a48181003205eca8b8049000a0d9c368862f0dba1b7c36b858d0c4e1b24117894d064a1a9c04c841310250c960248795099e05ec0358cbf049356c4070c24910da25b2014c181003205eca8b806b0b1a0e2410095bf0e5e00a2007c52100920854a8b8005007e1b4436e86df0dae16342c786c9078618143af962301320894123824100c21374280818102f6204c20980e10f524e1c00793573079003e283800e8093018c0bf80488493001401f851c81c300141ce83a51eb9012603186d10d920924070804906a614aa024c6370092163c2c8821501c2159c26393d509fa0efc317878f0a4a54fa075c6d10dba1b5c2c686c901d5012627e82150e5a03842638249030200642c7859127aa01ac002803f06ce16342c9841300920c94102894d0a3b14749ab44fd84921b4436487372b4613f2070c2490a461b4436480e10a570d3439b4523800a0d9c31b8627283e060407480e10b1e164410a8249098e4f542c68593064a08144a68523009e3d8cbd6985b147d148e28e800506ce57146de451d8282051c73b40e1842a1cb428e817b01c11476317858d0c4e163cadc82470d5255ca25ac9591da239e4797959d1d65038612482150e5a14742c78591098e4f5407080051dce3dc47808e871d8a3cf411884b52bf5147612482150e5a13f638d86d10dba1b7c3648bb31d0e3cf4b9287be849305ec1244389800a0d9c2c684fc8493085439995b502ae1cc4368858f0b221b2428e9599098e4ebc9ea838900d60604291824900a60184014c0291dcd148e9d7800506ce163400c894d00533a1c0148ec48a3b085439995b50e62163c2c884c727aa0e240c09599275e001401f8ee71ee23a1c7628e4b028227ba070c049114a1cba00cc0191d9a03847194507800a5724aea8eb881d3006476b80e91d9908be2839837045e3bc2024c04f0092397a215d37f08564e7a283d8371e391406026804b1d2113c634084f089ff01d4037845289fb614cba5890c813318bc313809889f701d4039875e89bb1374767813d1d19137609d81471d29017e02f977c894f1a4c34b42e78baa0b9c253449d828e137204cc49d013113de259847889bb04f40a590fe8133026450044d1a41e19fc8994119823236d2267c00d002113065a88b4d165e120c58e44af971a2ca45c88483167512563808494894f0bb490542878cda0a1a24fc4c725b9126631693c2891b1234a3143e3990e0f8c621449784464b5a24ac6fd1a6d123636286cb095d10162f9840488fb13ac6628c8d0906327223ac5d30bb631aa1dbc3ab076d09ae0fa865104d50a4e149975c88e31bac47f44659396324a211d2d72ada108a230c6590bf90a36322828c88bf02bc13444598dea522a203c44b0cb6101a21fc4d50a3e15e221ec6e719ba1bbc713429386320a4a134c64b055e094c13443b38d620eca215d38301c50e3633c838d0be65c5a212c1b5145206ca20dc5292961106637d87051ab9105637e837e881710ec291437f8cc6174cb8885b904120dfc21241e583ca37721d9c6bd0d6e1afc1d984f487f732542418cda87c730bc2418c8287b7120c5e743cd86565f721ddc65d07750f2e2c4845927310ef644a868887770dec37b96d2876b176ca4843b38e8e21ea1c3c0d112be5df21b8c675058e0d8e3c7963c86a3174c384434f8c8e1b9c33298252b06238446f93191112174c45c84850e3d0c5637789b2861f0d9c219430b8dde1bb465d4303864e5cfa17fc70d05ae4e6215cc25506d10ac63d188e30b0504ae18a92a302550a961908d20852f136c26c881e84ef18ac31986a284bf4f5455c8362849f035c43742238bf617e4045421784be0eca109c43d0ce658ec74f41fd877a25da0f7c6472901031606b80c50fd652ea0f6c2e70f9100ae015893c83d7115c27b41e78bb6193a0f1c6ef05aa139a001d51913721e7c3e28003214507560009356835308ec4e196ba828b097434082a4826f1b4c23a412b863e4a82090cb9116520c7459d411b81b21f0200dc655003504666a98db10906340a08ac6e7102101de12e8076822731cc6148c3b090631ba078c0f11725044622f847882030364b3340ff81ee0282064c0c91aed03f631586330d5103c659f8483165903b63fe973881c7321c9c58d9281a737dc6b784831a3903264788e0a816f38146b984831a4102d659a80b189062c8a056c0ed1a91023632a808c81330f0c1df86a6811b09542734083a04a09d488a407f9bd234646f64077842e0a8a035c00507520e747b1404180a2015c20f402b85ae0b54645401b8c9a2432009c65112dd003e71d8e311c5a38d408c8e36801b006c006834d0d060d1418195b92e725c940a2400d80360d34199834b068a0034341800f00a226140b69335098a131c2648013103e01aca6280412836060c00d834d001a003c26280510992207c1a28333130a0104069802b06961a0c0b684c7266a004c03594c5131a090c23796ab01c50106007800d00360d3419983450d0605b49d384c7266a004c26280510992)) (q (ReplayFast.packedGroup 6 0x21343e787ef11061f4c3fd850707ce019406f80d7097a468c82885630822491c242923887cf49241e08521248a137489181bd234605342b180fb10a205cc4bb9247048e457c90284e523b22ad428782db03f60f9c21945078fae21d43e987bb096e148492284dd224649042c0857707560f940a684bd03ee14062408bfa89ff037c06c8fe709fb531482844dd83b2137227dc1711fcd13768d190bd02761a74a7944cf8496492225ad6792179126e2089050837342f40dc838382ee3f9a0dcc13f248a490c0dc857b0292037c15e83d72806398a09fc177248605247f380df037a1fb49c8849b07061fc49ca8199224604fc253c4112471126e9218149248a037c0de87ef270e49041d59671275a41440d0819915a512663f787cf2cf112561cf8bfe88f7039c06c9241082641421dcc3a1081e48e20a0c1412179028679680f707ee0ee405086592d65092e1eb824b049a488c0a3824723b242f4b4987cf0fde53149818fe688eb06e4125815b151911a637d929885f3094c15782f8877b199c2e983bd2ee1113626393ce887f0f94b32441da08e0ba4812441b89ae134c23f440b8cfa0ffc4739458821b043498244078c8e2bbc201d6c7160d0f8e9d3853d00220e921dbc4430a7a15f21d2c5210af50a864b482a084cf195400d96c904cd0e264a5890b120a271448d435180a64ce2121c66306a106a60d4823b04865d2209cc1391b310d9637386fb2e8104e609c8b4283cf14842bc41399b2a5f846cd8cf51a8a244c65441138dde528c953401b8caa1d3a007c3651721001e00393450a3e10ec1e480f50036100c00781e7022608c43c892c9027230da118c51f120d044e1e4843b0a3e006c20181e7001e03d400393451aca149c28f859f0225079e29e955d0f1655649d38ab8801f10ec28f801b08060d9c07a934507ae31c463f8ba703ce003c58141e7934e268c3c8878b1906321c37486fb0bb61a84aa386651eb63334b7688d307560ad415b87210296597a00dc51f03b220f400d878b0f2203d49a292c9046231c462d8c7f190e2e9c6278c832ed6079c60e423180361e4407a9345259208c462a8b9d18ae316460b8373a54e4ef41da423180361e2c3c880f5000e4d1409ccc45186a14a4089cc3b187e311404b8c40815f1b1c36c8478803703d49a292c90a3e10ec00795cf0272006c31286310c6a5ba433c837706e6044c293853703b2160425b84d50c0a02bc1db90e32516472c835857301ce45dcb24960b2291044e28f843b0c1215dc26182308037003cae7813903b24b249ba843b001e573cb7785370a4e03d49a2851f0b0212dc26a80af0226006c1c48b0129622bfa1c4c5851902321462885db08ae30c434d8c1e8037006c6398c6d18de09ae332967c822731c463f8c832962321a057cc5518ae3164a588c5c801f14fc0e7840a800f147c21d83890a7e001c0e7800e800f02bc1c4853f0a3e10ec08981c9174a15f40038578822702bc5cc80af174e02bc9a2890d0dda5ff45d440af87125f841d280af04aa10ec1c4853f268a072421f811307c64f5c470880b04d6307c60d848318290d3e37e834e876f0edc2268c7b18ea31dc20d8c4c876f31bc23a8c6c874b09541c4853f268a147c21d83c929f2100ca8686431c460ddc1b9877d083a0e940e4843f0306056c08983e30dda139c0f182d718290e961d2960d0326060a1d2d72d2c8e0e621c4c389160503d628f83c9080e1e4c28f83c90cb619cc980930f2b0203d49ad84d703b650121c4d34515b2242457d93d705c22bb21b4c6e72af90a8e24c82a286cb2d6c2948b66822b0c7c08a409988d2086404c435384a60da21a4c5870f610c963809496860b1734bde836486031e0429b844508820e5c2de88c485b317342e9980883cb07946b14005800a129a07fc00501fd0a8600296388157001405540a1800a0282054c005015109260029590821b00140864231800a1caa117c00529fd08a600288c0844f00143714215ad8a5584be0421386ce0fa2102c60b26ad03b60768b8c84032d7c2948b6a830333fc2418d4e81db379c68b84831acd03ae06084a881b71b9cbc588df11122384447864727ea1d8408b96f12e160134114842d01b503a61e386470e825e2c450947111c1038637e80d481b7052c1db40d58cc65dba060d5890f3a0b0a051c2130d550266020849a803304f400c406b81ca298a031c6fb092901862859321269a1abc1e386b927da13ba021c6510085012616c81b2807f073c11340378daa036a014c6550d6900661158300802b1bd423d400b8462002a002c00500c5003e3c9857c800b05fc0078521002a01d4024821500e2138429280190052153402a84fb060a56fc31c862f1032153c27f805700d6014c0308073000a0d9c2c6818102f603acc21894d0492028a014d37b001d0066240804909f6015c035805300c201447518e671eca0db474340158092015c02986d10dba37cc2e8872714b5003e0bf800f2b7200540c0834d013100561a2800f802a00a40078521000a0d9c317858d0c4e00dc353818102f6006401f9827129a08bc10a80c100d609245d880e13075030636886d71376035201fc349005100de02486d10c5e34e43ca4015809200a400a80e90b1e1634302800f0a4200141b386d10c5e18e4364817b2b4608541e195230ebe090450b83370542) (q (ReplayFast.packedGroup 6 0x42f2096c0df2246123c093819f20a258fc3e287dd136a42f2093c03b22460bdc21b8e3c81e7002c01d82f708d500f601d82f7007a002c051846b22bd028e00591a300760bdc02c809390da42f202cc00b234603641ab9050807b00f492292390076448c09e80590046457c08480930386491a049c03b05ee468c011915f012641440d583588127036489185e90969008e8d1912300760bdc11280850112002409f8093248e06840d19051086e03640118e3d0e3612042704093a34600ec09e848f012641440cf922712a20fba049c491093242f202cc03b224604f491c82f700b24144049915f0312062c21b9247091e049c3ef87c72c7e13ea049c05920a2448c01e924507ae48e401d81090126065c91381ed0fb64e1cb36809b82fa3f9a049d051012600ec891813d0285016601d9123027a00f4922923905ee06540c98187248e10dc8af848f024e1f8c422966a809b457c0488160807b48e4027803b044a01347f3803900b2468c0059123027a00f49208291073e4d543cf808f0fbe4e448af96bf021241440f68193244d00f601d80592346002c891813d009a3f9c1eb923907e648cc1ce835b011e457c084803d01ae41440ca9247091e04b2047c03b0016448c09e82f7044a061c0c49051086e035ca8c83d480b301347f3803907ae48e4027803b044a051c06f805924820fcc919839d01e5016606f80392472013c1cf965e809b0f5c91c803b07f20ff4920923300b201348d14059a4720d6c01d800b224604f401e809b032a061c923805922bd01360a380e7007b08940fc403ba446071c8d180a32482039c126803b011e09148ec803d010202240428809240a0134112814126aa1fccadd40a3a4460914126803b01421514919808f038e468c92480810112021440492050012028c22983d7029248e41ad942d2c1d0526911824d007609140448081038e468c04791d9007a02144049205009a0894208905101b203ce0a093568147091412685452466023c8ec803d010202240428809240a0134924822500121a0c41b83cf09fe53148af905129761f1442388570d9e583c2f5813b029248e438d9123140a490a050c009139219cc050408fa49200241d683a907464904919923913920d7c051403ba446071c8d18fe701be09148ec803d010202240428809240a01341269249044a0534921803b075248cc047846f0305023e04781c723463f9c06f819b05b900ee1129223010202240428809240a013412291d9007a071c8d18fe701be00ec9ab408f838e468c7f3824523b200f40408089010a202490281df049a49241129227011e41440798141029d03ce1d683a301e5053e06f9205009a4d5a0a6c149075e4d5a047c0df240a0134924808f04fa58543e288012a76084417685b503d2448c11f924302922faa0a1c7e9248d03ee0059123020642f2005c14d038e4c5c85e800b028603ea005c00b01f70d1c911400ba17a457c08281c7029e490417b800b07360efc1e0924327ca12fc24094aa8017457c0b187cd10a6071c0a7924101f60534029808b030a48cc0059613090212840c8c7592471002e0c29233029a014c0a7924101f6022c8af81630faa20d417b90bd020a071c92183a7001652ac24084bf27ca25dc0c89204830b05340e381850265002e005944d23b2091c9244185830a457c0b187d7110606940bf924708ba4914a87946309ca12ac37b850d07ae063a0d2d15f030a1204921814d00a6053c92080fb01160bdc85e8105077212fc9f2824712ee4764902800b03230b9419a9226830b0534029814f248203ec04581c72c26128c0e38f2d08e604320b0d15f248e13940b04163a9ca42f20a7d0bd1e0a457c08283472446050c0be817f1fce49141f294e703ed04760bf924481e7129c92040098012076401dc1412345002626e91230076457c0ec91a30012490c079905109221fb49c8963f070503ce261962e807714840ec91a309ba448c0049243248a056c01d855b248e1394080905101e60694913970901a204740de87ed0fca22140b189f30a5904768d1843b09fd03ce004924309ba448c0a8803b03b2468c290855b248e04048288017044a4914272815b2e1210ec2088925124e2d1491c824b24920e8c27f9356807714840ec91a3248a4904add87ed272210fc7f380e70afa52ec82884952a660f5ca624009a17a12dc29084dd224600240a7803b234615ec2c0847b07725b0c9d681050a0100ee0048521096e137489180530076491c2cc9249075e03cc24095f122be042c0c2941481e7148492284dd224638fc8af9699020a13943e687e52aea0634219403b89ba448c004814f0ac6064492083ab0076457c28795f0801303ccb4c915f02e6002201dc4dd224614dc71f400981e6488c290803b096e468c2bd85812d7a11ec1dc811d001206f49ab87f105fa21c2079c4b70a421f3c3f780f3234615ec23d81bc81e7488c1f38fe70fae21d442692490fa61fec26e9123029a03cc28384bd078221444bb8225048e48148ec804d05b607ecaf0859524660fdcb5944bd89ba448c0a685210fae21d425b92410aee0eac0c884bd0a1f12040994507a4460f9c7f384dd2246053429087d710ea220c3e687e5096e019425e84811c7e457c08285072c9e15da283c521248a158c92384e5156a0f5ca62843393f641421f3c7d710ea) (ReplayFast.packedGroup 6 0x1e2c3c98cdd171a191c58a802118360194b758cac80cb016465a850b2936119446c4059a5722c52027c4d708ed010e11a82390d1500f608684a328d500ee3cd874e80472cd401d8b7900462be45bb803d0041008e02c8b77009e2d1c01d8b7900462cd402180b109d5010e5b78b790dea010c5b8866916222dbc59a82b915c9010e3c78b350e222c8c14282d715ca010c5884059804600ec5bc80b506e213aa027c023009e236c5b7404f80762de45bb8b350dda5ff4591404b85c2550201dcb11164623545bb8023166a00ec01ec65515c900ee5bb86ef007a1e245b182c727ee4fc42938b5527d220dc5a340238046146c5bb8b730e962de401d92af16a900ee58886472a822364303883f19d5008e5888b7700462ddc59a8b73164600ec14296b916f100ee5b18b7716e6191c01d803d86462be201dcb7716e6191c96c832909d60becaa088df103a22243c196cd2e1607c45b78b71255254845a3852727d25aa201cc0bb042d008e3778b108007012c06e800280331b1409b400b8016415c1a390370016415c02a904700a64094198834520b601ac004400b80aa014c812841d0032008c00590128047009c03995a1004500668098019004e01cc16d802383fe410200cc053204a006401c87d3004500e602b905f20c20154029841d11ea4094247906909124194823822b027a19bc81b855f13c9006602a8053204a015c82f848f20d212248328481208e01c42ad83550e36006441787cf00471d6c809400ba9520492004c00b00120d1c8d1400b8012468c0059123066a04fa004c03922be42f4004924100763f9c06f814102f649141f282bc801342f401d8fe701be050401e90510826104492392390012448c081848f1c5d0026011803922be0024af79242807b00ec7f381411c2900ee01c817722bd00e60a0809301ce037c06c92411fce41440508411246642f4a62923907ae542a004d0bd007a0024275804f1fce037c01c9649224500e60278fe701be00e401d80230282002449796c3057a16ec082915f02f649141f2924107724eb49ab848105fa04bc911404f807611ec0bb804e807b00ec23d803d009f024c8af403d896e008c796817b217a5924891950f0c461bd4150403b896e00ec7f3803d22be05ec0dc403ba48e050401d84852472013c0de87ef0f9e42f425b808902f206e2027c0e701b2126c920403b896e00240118b550076013c0bd915e809f42f4082809300ca4eca01ec203217900ee9238023001249140dc81652c8a457a011c03d20a2020492084110046490c02c9123007a4144042915f0342491c24381c72346013c7f380df007648e2042c03d20a2020492081c72346013c7f380df0046490c02c9123027604242089239276e57f2027c08f038e468c02c91230276013c3ec87ed010a00f4828804f0fbe21640508411032248ca027c059009e448a047c0592246008c921803d18024142042d5bb2481008e02c9123007a414401180812482005c0ab90bd2446021410e9227082222ec0d59239091e491a042d0bd038e468c3ed87d90f9e1fb404280df1fce05dc044d61d22bd021602c9123038e5b048d1408180b2448c85e8103038e0c1c8d14059a17a071c8d181bf038e468c01e905103320afc8af403d807a457c0e391a3217a05dc2458fe6809f22ec85e404d8276040201ed0bd038e15cc8d1403b87424eb2011c05900465d9401d4023a17a00ec0119243029600f48af81890336068c0cf91a32246491c828848701b24edc4da4023807a457c1c1802300760134250912300b204f40274059807a05cc8af404f804601342508481007a457c8d180df024e067c70a9050809b013c0269122809f00f48af81672b4a008a026c009052a1c6c01e915f0076089408f804d031203ec027404d8286468a01ec04d007a008c01d80a322460bdc042808100e6022400490bd1412149437a84c7054e097c20280a6809b00ec17b9243009a448c02c808f0fdd016600591a300b216fa026c03b248601348d189510076042417b80090f920ba4902824127ca1cf4275404d8212052c04787db024607b4243804c811f1f3cb4c90bc809f448c09e82f7244e10dc3f081ec809b013c913403d807600f48d18147009a3f9c06f81bd0fde1f3cb0e90bc809b00ec01e91a3028e040427e403d8076002c07d9123007a41440ca8193244e07b43ed87e7013603ec0ad804d023900f601d800b224604f417b817d1fce00f49238197086e093a01ec00b2246047427280c4804700f48d1809b007648e401e91a30046457c0059123027a023c923809101e64912048c0910fd1023e01d9239007a468c011915f0016448c084808f0fbe1f1c0ca905101ae52ea079c03d02fe468a047c00b224604f40f68123244e123c027c197248d00f601e8fe701be00e4011803b028e457c91c8225009e4144a5d87c52c5211d4924404f807a3f9c06f8039004600ec0a3915f2472013c11293572cca0e8c267403d807a13f401d81470046457c91c80d901e649040509233073a023a079d5bb27265afa047c03b028e013c1128dbc8047023c01d82f7247203cc891813d025a008a0a1c0df053904b68918171030e06240c58fe720a210dc923848f1135023e079923902f23f9c09691a3011e0e841ce924308de48ca096cfe7224600ec17b812d248e068c09fc4371992))))) (q (q (q (ReplayFast.packedGroup 6 0x3c5c33383190e86600447788eb261a4c64001800904e21a1c34288c7114e0d7404a80c30709000e18c82ab067e0a0c8ca825901450006041801f00a2002c02b805500a609d4004833f067200048e091c708da46ac1cf822b027a000a000c01f00a2002c02b8047154204ec0dd811b0fda0004a8c820b05d24d5c92a839f24b1020e00f80510016015c02a804700a6450488a913d010603741cf8009067e0ce4881912d0ea208ac0ea811a80cf035c04d801f01420144034806f00aa01cc03389ac81af026c028801f00d201bc02a807301ae019e03382cf0011035e332809b003e014400580531216071c4c1978702b625f418e88c9226646cc12d80a38276046a050c0a10a7a0102050c0230aa6010204dc05700a2213a034c01f0136035c06c80df07ae02849bb93d32682149c2a4855300d2248a050c05100ae5f0c0d383d30146028451689830cda246c1fa87b7140d028602880572f86069c020852700e201bc039807501e602844a38acf07ea4fbc53440f3863e0c744be40df81b2026c06f805700a24c04be18a53034e261c18f8a0281bf026c00f93412602154c48e40a180a2015cbe183d315064c0452980410a4e19cc23080a081b3026c00f926b2196015c933839f00a2002c06e868301b2218c21a40d980a65f1489940d78136007c028805700825f0c0d389a901ae02d456b85531285035e02880572f860f4c53f8745034e26a41e29301149a0104293800b00e201bc02a805300e601d4899926b1e8e483c93380dd04fe09ec1cf89751742195c7f887b307ca1e8c277845706da432a05ac31f144d02c62908c3c81432abc25886ed27d229a204dc05100ae007c339833311ed01a649f891d27de24a200fc041016a007c3c28553127d007e02080690162152c034801f0136035c5498a2d0f2a1d0454184b114d2274422b86ef2cfe0b54bbb80a080d3007c498801f0136035c3ca80411526036402b8051038e0cdcbc38525096205dc03440d981b2152c49840d98a4e12c406c88eb19d6296a06cc22d0f4200744de40d7816a007c3c784ea816b026c00f8041016a1c6c3ca876d0a4e015c02885490a9a10841e48a3914da4fbc52d40b58136007c0208337260202d2062ca0b13be59ec4c740b5818a1e2405a80c50f120e22062c05500a25d5a05ac6e70a4e014402981c7035a056c0b5822d018a02d45168469141503163738a5308d228d205ac05300a2071c0d6816b045a056c37385270ca64fcc46c8877258a02d408a80bb916227fa05ac9ad09e6263a058c07100de01cc03a894681472a0c505831f131d026e54b801f803e026c3c98abe81371e4400f8acb008214dc29f853100e6026c2da80a30f2201d4341860d003e149c9b088ef111e4c64334855d2f3a5c442e980b52de21a3c30a864914ce0e7c05880dd086221844408511284e24a205ac05700aa014415584f114ce02c413a89a88163014402990230912418a00fc0410136028c3c8852726c223b444488ef111e4c6438185b50aca15742ac805700aa011c028805300e601d405886830c8e18342988537016a1b9cbce970b0ba65bc424e871f05560e04278834f0742262c47c892d003d02d6323936111de223c7ad866914f60184524842312e22aa448080648163010404d80a30a4e4d8405885270a6214dc5308a5726024c8451840b18082026c051866901621edc298879314ed02c6058893b26022472058c05700a26012051c7910082028c29e8ad681471e2c02080a30a6e29a2051c09b159e1bf43c98ac70c8e161c038806f00e601d44e889472e462a0c22b83151459026e3c987910135028602b8055157619e4a3c409b8082149c02b8051013649bc0508acf0a6214dc4c08a8314d2294c9f78ad6814301040508acb157e149c02b80550cf2171c2e6976d11da22244fb96c51399028602080a30df60282051c52700ae01445c68531130229ec0308a4881430104293805700aa0144298853f130219e42e385cd014623b444480a1121d028ebb6893a81431b9c39096c51362277c03089d6813714fc49b4093835e248a048c05100a60724be6408f89860d4201ed50f28c611dc25586f7031d005ea4a83c3266a090438c86792e2a11746f281510116005c20f96cf01961b0a00bc45d1bca0544a4a84c70e3219e4b8a83c3266a09040458447002e524c27c86f7046e00f2042c8e52cfd02062a9867d079a0cac94a97d304f25cc4b9686d30df213ac0e394b327a2024404280811aae0b0c64e8ce71cde3582042cdbf1a4a37f46618e6f1bad020632380811a0e344c6468d1f08ae161c18a40818c8e02046e88cbd1b72115c191831518c2188406881e302b606ca040c64709d6021404780811832237cb3f4091a7a235cc7018dd31bf236ec69082d70dce115c2c393b528ee233446f8da31b421494a2093d71be1023e1bf8899116e034404796f104a2601a047c5870cc6174c1bf88971132229c45b83c526250226aa0941908e1021616b831b04ae199cbbf85d32ee208340ad82f5113a047c3d2828b036d02063a084eb189630646308c53184e1b9c604406599b601660328059196901ae16b8707025501960328cdd09d65f8458a406589d6328c032852100d6306c649831d010232b42859271064e2c52040cca30a0a2ee45c68665005101ae65189c5177101966518cdb09d6) (ReplayFast.packedGroup 6 0x2cfc599978f166e0a3c598409f81861c3c3c793490a2e142404f878f09aa23f2071c5270e1e2cb45778b1d16362c9412b80e30a162c84299802281c71bb4329944f2f22236436082d110ee4f7c1148b2081871e3c41b8005800a149409240058f1e0b341658345000a030c093873c802b10ac0714005810e1e3c16682cb068a0b1c07c8127002a1cf42fb837d06c200b40198261000904d63a382fe803f020400f40978dee025a099c6eb0f5901060408040825f1e1c1db412d8c3e0eca095c0172add02ae0558206824b0b341658125024f136426d8046824b1e3c1a2968507bd025e1bc80972ea9048e17384d080eb071c011406980ea01a42bb411da49a49b438e927282370f6c5ee41158f0a4f9a086c55f0ae2553a084c71323a1041eb3a8e9e81ef197437b837b2b264b5c1e4852511b610249ae80f70782183402384db08ed040e9c3889e807b117401e40118622004408141058bb607d414641038f1615040e783a48203041c08284f481e714dca6840cb80e6111c06582c925f60a8a02cc6ef0dce016206dc50b01b5037ea35813502661fd423c84770062021ca3340dd987203cc61a80dd259230dc29480df188903766218af12e4630dc06e8007186503760798c3527de0372079cc4318722bc407994b5186d03ce06e80f3187e12044bf80071866142c06d8535058503ee290933281e730e429b8c3903b203863c9935081bf020457840dd98722bc429f8c41039e03663c880d78a424b2a06ac4cd03cd033e2a49688818f095413340c58a6e005e1cb801681870b3403940bf8ab215ac2b6856903cd022e3c884d50e221e9c04597ec8177579414c868c8003000420d40b980020c0205ac00102a5028e00084f68143000424b409b80020a5a04bc0010445025600080b8812700044b2409180020fc2047c00103a1022e00084488107000406740758002086a039c0010c0101c600086ac80df00042d5403f800200fa035c00110a901a6000884880cf000441140578002207a02ac00109bd014e000847e80a30004407404d800212ca01ac0010069011e000808a808700042de4041965a007e00f8b1f2c8e0c64194804c803f008c3c58041004614f428484810022007c2bb8b210876142c58e404180822cac37386470e82244448a867d0eaa2384023802700862c9c57795210e2a0c6417c8adc809b101c58d40478a7a008a021c04116561d0448889150cfa009c2178b2680834b6457786470cfa09e458d83190805009e37386470eaa237c44488e1111e4c642c386630ba61d849fa86fd2de25c2c01380430d12052c1e296ad11561ffc13781e1041d009e33185d301aa55dc344401f8c8e15249d3929307fe102ca238b1f267e2cac2848b270dce4fd43aa8d8911c24c640704003aae25802000c027000601043828057000210a402a8051003e011c193829f05562a2c33280be808f007c00180410e0a015c4a1934d11d61e84026401f804e007c0ec8047064e14fcb704047803e0004221893a804f009c0298047003e000421d844300ae000c49d80611239009e02980271251014e00f81d900060144029853f012206bc0ad80c5003e076429f96e10632014402981af02b6000421d80410006186c0338987140622c44eb4067803e076429f96e10632014402981af02b6011c00084430082015c00180610a160f844cf4047803e000421d800300821c1402b81d900a2014c4d48a4d0cda02d43b288eb265e250c29f8091035e29fc0ad81ea8083011c491801f0a7e011c5038057003e076400180412dc2056c19389db00d6262a02bc01f03b2011c001852700ae14a4020892302b65b84503832713b659ec4c540578a4e007c0ec800300a2014c0138929035e5b840ad83270189009e964801f941e27940238a5b0006015c5368529004e007c547831d117e23ac41c889112c5015e011805100a6071c0b5854b035d0136b3f890e804f011c52d8003152e13ac0268a6d0a52287c1168a970006009c9808a93012e0eec544404da806152c0114047808e023c02b8053008e12b400180510046071c0d796e1143627940ad83272cf6264a023c54f0a6e008a020c05100a6024a00fc67900ae0154a3c4003800201c4037805700a2014c03980750082011c00f85610aea15bc2568a6900ce294c026894701225b840d78a8302b60f1c22b84f5145a21fc9b380bb0005019e00f843b000101360238a53009a2a0c2858ad6809b4b2400f404780821e2c0054041803e010403e926f000210a4221808108ce250c49b893f122e242c49d86470779010600f807100de01cc03a80410a7e251a020c041003e148456b800100e201bc028805300e601d49a8857b14d213544a38acf012206bc3738a8302b6115c450843b14a5010600f807100de01cc03a81c9128d007e54e800b8102008a000c06900ae0144000800b300a24ea005c0691526000600f805100a6002c03380010082011c88191411542031c9c887ed02ea06ea023c0670002010400f80510016015c023804d300a0c9c4c9404d80ae01540288053121613c419c846d122d011e5508a432d81010602b805500a2071c19f84f11215000e038806f00e601d44a3832713590006033801f014201042938051001601c4037805700aa01cc03a80830002484c90b8003128e071c0d19195009a4562001c0dd073e)) (q (ReplayFast.packedGroup 6 0x19940088d4b0e0e015416185cf0106120429b84c300be142401e405fa89e397447096052de9015601f86830022020c29b8397292a031499a805f078212b412094330a4211144288054810704e40b081171aaa354c01f80111a961c1c3a084572ed623b41968c9880bf02640a9403f965e00fc95c8d46807f00fc09c8b2f022e35546a98d4f0022352c37694451a9214242218793013d00fe6a78d490f262cbc0e380c11aa2353c0088d4b022e35546a9803f292a0b0c3a685092ef6352201fcb2f022e35546a98d4f0022352c32686ed00be1a7c01f8d4880bf1c1c02f80dd0cda0c84a1f405f864e0344041805e8183353c08b8d5501824cf406e8b2f000a1e3c19380d1070e17c450640c18022352c6a988eb0f42513c0928d48802303046a880111a9e19cc0c6c00506c500460608d511a92354c14080110272115c0b0d2c91a8d03065e98d491932354c95388df11b22074444860702665b140f885cd018259d46a740c18b9a045c6aa8d530dce1c1cb5c934d01820b64293931502721454bb58d46829714ecbcf411781022cba008c1171aaa0044597411789aa1bd43418791022e04e422e91e90e260a044b3980a822f1c149648d472ed623b467084d50f221d0429081d9193216041d286ef065a52842078d4b28760b0a088c0a326565be2066d7a32f4a033206acd911b1a035467941018a42060a07ac79330a1035665380d50a4235e206ac2fb05a603546c980f5096e11c446687a12cfd03d66c986470e020bec377847706ce03d46aa837b029635fa07acd930dde6094410847706ce364c32387010dde28acc12813311c2237c46c85d90466217c44488770bb611c46bf86f7022235b41e3850b07d204042169610816b1ce405a873481ab364c5ef8113194d009e16a874111da23ac9cc87a10c25005e00b80c5266a525409481e70482024a00ecbcf178a00743c98bcb0c8e1e2c5e880270f2209ac5e6401d978a035408b8bcb003a2f145e7850b01ea2efa08bc117003e2f045e88bcf004e33ac47587a10c8e55045d5411782c22f12013c01f17822f1429480d4803f2f3c00e8bc52f362f0c2858bbf09861424be7401d804e007400f8bd103222f2c5e28bc12ed603565e1972315b9009e5e2802708762efc214819117962f3c29b8add039e058c5e681171792020c062818f0749009e5e781911796065c00f8bd1031a2f04382802701a906360c6801d91d61e8400e418d803e2f440138bc502a62f2438180d5973224ccba14027979e007c5e8819117962f143a0895312ae06545e08681013214dc5e48027179a035400e88d90c0e4cdc18c8add01a25d7c9a381cd0396063420f823d082d00765e78191003a2f2a0cacbcf03222f2c0ca819791d61e8400e4195803e2f440c88bcb2ed62f0cb838adc813303cc99a83970a6e02620c8c191178606540ec8bc4832b2f142218793003e2f445e785210afa14dc5e08a1f01622f3200fcbc503b2007c5e58521025d064e3c583e283234ae456e401d803a2eaa0c7cbcf178a1e445e686e70566007c5e88bc50f222f345cc97631779007e00f8bce831b132c1c59409031a12b20c5c5cd0bde1a2c3318dfe8313094c40583d904d105ae0b594e082ab0c7444892a3115d03f63759545292101a62be857701fa09dc0aa8068819b1714aaf8219072900e60b480cd0071001eb7580068293222440e96c52dca04ca039c4d5088605240eb80b103a601ca0c3c189030e2db20c4c187030a2c842418b32830f4b240114037806e170a0c2c4eb00ca05945ca8b93167a244c595417f91622104ac7417db01a38920bcc2d50dd64e620a5c5db029503e612a80f88007191c0014175807a037a02ac05506dd05ce41382f282e32fdc0abc4eb178a120c5ea405d81ba017463440e182ae34240208d2b164a071c68e853b01c1055e68e8b250a7e347459281572e4634520abcd1d008234ac3c98b25039e0e940ab84d51a59055e68e8b25008234ac1e68d310a52073c3c98d2f27de5ea467d404182ae010469841658f1605860ec83e282af323c697967f11b2181c59281c71a3a055c68a976b1a1214ec0b08d2d02c713340a141619a5e33a42898b251a3a323cb3f88d90c0e055c68a976b1a1214ec0108c29064e238498c8083082a34a20abd7231a39054e29b8397018a50ac20f84ad28ae079a0a7c57d004505362a783ea8297552ca1141498f1a024439e41478dea1cd20a1c7910749050665c8d1b05f637aa09fc1b30045014e26484c500a504f619997dc827700143c78358826f08045cb4127827214a45a2409181221e340939850824b024409284d50a121e342c0812788a2113c021412589aa14243c6950f2c8504565758ae30a522b8207cc65503c5038e12a81e2819f1c1422b944311b21d4c3088615284d030ea2480f6802f0e5c00b96a2813f14fcbd7408f8b02008a037c06f011e01bc9e9833b022901be061870f0f1e4d2429393d30632145c03792d901c6027c06780f905ae04ec09b8125169e2bcc0938b4882771c3c2a69348826f2d5c5af8af5024f1bb4bca412580de145c387878f2692149c061809f019e03e496c93d30632038c0928b0316d63bb422b884127bd049696c806f0a2e1c3c3c7934927a60c6406180e30a4e027c06780f905ae049437786ed16250496329979127d2095c57b40f9965e) (ReplayFast.packedGroup 6 0x103405482490156041c130408f80160d2c00080f50d2a1a642258521020202bc07f405f99be0fec65240538a7e050a00fc6830f29003634180be8017023c00580531c16014c0058bf7003e13ac029800b1af2002c011805300be1b9cc12800d0a96153c29382ab018e07c454d8dc11bb2331417093ef1bee4aa46d3405f80163812029c01f00a62e3400580b680a7003400f800b0cca149c02086472cfa13aa020c0c909d5007e011800d0a4e0d341a2834b0556014c04b86650132017c26381090e7a1bcc2e680a505de22cc303875d0e0e010400f8cf10526325202fc00d00460d141a6800b00a6025c04c86650a4e026c3ae88eb10722fd46618d7700be554204dc7070e0a343a04cc0992cfe160cc12854b02c2030c18540998c8e149c15588e111b2223c30382ef269a173437c80a6812f014c0068527012e0d341a282ab1a421c1c04c8bd91942195495386ef11c2560c405861d0cd24e8c6fc88cb1af902660aa8913176d025e69d8c0b02aa362a029c00b069a0d147028bf7198a35e470586470556014cb3f8df711c2236444792c50316554439e809b12b1014e37681f5018d01465ea8d77193a0d4c6b7400d869a0ccca4380230226014c006834d068a008c04b809900a204c4017810f2d6202840658cc5193a2ec433d8cbe81970aec0658d792f6e1292065c0cb17ea244c5fb40cb8196382c33d8e0281971954489832301a231a2050cce71a4a2f1469389c501a2309a04bc023069a0d14199834b036a06c40b6815b0246339c6928c8d01f22f12029c02300a6054404783330696025c0da408f8226008a029c34d068a0ccc0478053058e054c08b405386660d2c029409781a226ba047c34506660d2c09d8053804626bc02980d1027d017e6bb8e0b063a3492029c345069602640ac400d86660d2c047800d004604a40d8400d801a0ccc1a2834b011e04fc077834d055647a422e84eb0192017c1c7847d12f2025c05b824300a5025e23e817109d60b1c04b8959023a4e2406982fb23b5017e1a5805f04420432029c0c90dce0b0c0318dff12ba3712006c34b06660d341a284c7001a13ac02984c50992380c702805f0dce1bec6318bf10cda1954152943e811f023c16382cd02f6014c246803d2ba6230a047c08f004602660cc8050811f0d341a2849f09d605ec246800d016d01461a58333027e05dc0bd808f00a2044c4d78a2880a30d2c199813f021605a40bb817b011e0b1c16082c5084a021c0288425010e114c34083c92fb60264154862d04ba2a1c1af80488133109404392ed04320e4c02440518d024d1c20f83d100a2086420b408f833a023c262847706ee00f2047c34d066604a402b8199033a0d2c047895920b63fc4865848b2365023ebe8813d135e1092016c02d172d01a65ca8e2700ca0b5421e81cf064e3044bd3808c800b001403886e7000a01a428593f311b221dc0ec91c9088615f4943852701ce4f7c22d96c321bd01be04881d900de2d4437d8443261e1aac04786590b9a12dc56f8b4901fa2c2a048c1d9025d01be002812f00e100163c681250d0601bc29081d9000a47240df87f3102a026426a80908133472400480e506b2497411a93a5065d01c63c98b9500e2020c03485210a52033c2858b4d269e028450885cd061e2dfa038c79300e101a603492c91666110c04c8b6d051214f419a81c48133120c59040718886148470c40699e7e2da2018c02309aa00b45cb8031165a0c7459f40318062008c22081d930a100c65968b1700d247a40168b9700622e24b42809900e222fa04cc02d02c604da034c02d172e00c45c482f706122c5c16980690b9a4d945818099019623b441382f0819700b45cb803117121c0c98f8b8f01222dda04cc057005a2e5c0188b890e0601c498f8b8f0ce6032a034cb17005a2e5c0188b890e0601a45c7931f00e323ac41c8ae92aa22cfa034c0430612111c03840318e22051c58b8b3f05aa17bc5c086f10be22e3c32285cd005a2e5c3a18b2d0e0e0c7498f88ef11da3d6c2bf859b08aa0d9caf5402d804600b40b28b8e805b008c3c585390ce2148429e93d9088602643628069005a00c4019826d302105d62908537098605d43304189898650c4bcd836716da0fa49938da2830b191cb3e408b8a3e022a0b9cb0d254e2b8205ec457078e0d22050c52106f635c402780bd014102d62ba80b482c74ab401141619956142c659411386960b2c163811302c214fc00081e682c30d140408005058e045c1a6833302a7047427582fb12b2493208ec4eb00ba03240b88ce7138a349a08bccc31832327466289c51761044e1668081059e001422184eb0d3e0aac23e805d019205c4129811303e207d4b3a80d282271bac13341078066041a086c9590239040e21c8c64818b073c0b140c18c2e23ac35d93632549027e04f8265018a199403281030052030406e41039a7e5e146c740c5813e09943258e27190a3644b638064817f02fc3ca40c18e86094c33382af0c964a9c37796cb11c250fc133880b261a223c35b870303e609a414383dd0d1a0624b3681030535027e341808100d9020e0418dcb1aba372403289131a19026629e807b088604bc2bb80690219020e0408b5c80db06145c6405f80ae0d6202ac2d3254e044c46f95e902e500fe1e3850b056201b2008cce11a92045c6aa8d53007e))) (q (q (ReplayFast.packedGroup 6 0x57427287970fda06fc29f8ede809b162c2c48ee51d85009e2c585891d7a070476d4011804e00440168db48023001404080271b4e001400885210392023c05b4011800a009cbf0801125923674026807b0272115c0138cb105aa1bbc3c88a510e8259fc46f970117ca36ac388845905c217bc6d4404d800a5f840138db30dce191c00881c91a0a1484658967f01120bec19188df096e312440e8889064e04ccb66970b03e236a46d580af2656543c37b82272df20134021c1692da900f605080c6804f004401380431226120c032803d012e001201ec0270022010c4898caa804f009c0088c8919f200f49648cf6807b010c3778757000a00f418c8995184201be0ec807d2da900f60ec80430dde03046e285290df61c0c09c8d01007a33f2036d2b90009010e3ab811900de340c0368caf0e0e4c7c475883900860042037cda50a4201ca036c31d002101aea598004808755445f140378c0e272c99e80dc806723a46ec402f806600bc1cc80372df100b60408004804f004416a89988047118ca344019813e303a007d7851a49001601181d9001e00140c98022801f008c00280cf01210016002800f00de008a007c00f0046001457581d9005a2c649a2843b1706010c0354005804614840ec800f005a2d4458c80050dde2e5437a80d90086149c214818925922d849f48b6c800b003c5a88005163200b4011852103b225144a486e700324b245b08b6d0dfe02ac5a0400580461484016808f00090066240800f16a22514011802d259214d45b680db1715003e0118019001e08c4013400f8046006421d93452592003c0168b6503b2010c5878ae300d70dcc0354027804e14a401180190876003c332802d03b2010c0c2806a80871e440584027805a05cc0118019268a2d5c007802d11c23d6c5868ae112020dcc5ac808b00d500660118521005a00640218139001e008c964812719d62d1422b87051616009c00840438032008c0ba84c08033008c00780190f22061c01180190f2201ac37d802d0dce4b2400786650c8e1d042858cd300c20f1c6d1852711c2237c42f888f11120fb405f971f0bca178c2ed83050dee010c490806d03ce12dc26984d70e46024c2168687013a3b6c8cf88ab00ae2bd41298114813b00b437382048127470c059868c80db00b4011879100d61b9c6d188e110be10a42b783e906ce11da021c4c3286200c40f3401980464b24007802d012601ac37a84d502ea037c06a8b53163e142c03091430a4e03642bb81db03ba1104036804300324fec92e81fd01390356011800f005a0764332864701b202c4293842908821114675804311de55ac9fd40938df600b43738023001e199432381d901aa149c9a8857b029e12dc26b8093044a035c2858cd31b4647241b4891f1242238446f85e3111e2224072c60b0175035e38d8187001d0356007802d0e3601840c3400f804600b4000808f00de033c002800e819f148401140bf83b2008a03ec15b011a0072018c429042500b60168b2d0e0e01f40188b3f063a4c7c4758839162e55445744031814e00c2037c0010142023c05f400f80de003a048c091001d0016002800e8003000400740cb8d060352039c073001d032609d800e818f063400740c5afce003a05fd7e3001d02e646d800e816f5dec00740b5906e003a053c78f001d029633a800e814319cc007409b8cb2003a047c793001d009e3778026806f1b5401b40738f1a01ca01ec791007901b62b880b480d701ac036407d81e200b2027c521009d01ee29d80c480e3142c074403d899a02e2007c0a100e2003c29d84c3039e148441e803c80e3023c03e8b8d0dce0284007807b039201c43a080a51b1a356c20c853f08ae14a46698011013610ec003858503ce19b425b93c511da21ac444939919da0b8c24940a5811e01f45c686e700f601c40538dc708ae1bfc05b83d7014a30342c2801b11be04d469e40b780e201ec5628ac10142148400781c9011e36bc66c80ab8a16194c22b874105aa1d5446f83cb2732162c76d81c10259029e03e8b8d0906342c03e808f171a120c05386e700e2334c0c040a7801e02840478007138a007203ec0a10f22003c0e4853f01ad01ee00797e10141003e0508071011e1d04055800f0eae1e2c14497d527b201ec03e831916b62cec59486f9170a2e3422b82d70b0e1b9c0539701115a095c335883b11be22ac18b84e90ea902ae050808f0ca619345a5934516f9003e05080ab001e10ec0ec80b1095d003e5c880a100e2138c0478b4b095e2ca409081750e0e003ca4240ab81421e4425740a781422bfc2338b908143008c05397d3014102a62a7812a814f38140478cbf1ae6244c690409b9afa026c00840a18142008a052cdaf0136384a050c071011e36ec0508457014a368428580811c0a14a4aa993de814b02046dd8e050e0a023c04d8df10b0a01c422b80a11ae60c5465f4071814a235403840a5814e029425740a7a57201c603880ed014b029c96480a4814f008c95c80a596ce025c6e940a1811e19340f78df101374aa496b824706f619741e4852501ee4ffc20494390cf2270c36c822e813314fcc09408f9c06023c0be8b8d171e025e0e4805389aa014a047c081171d01c60408b6680d701c45c94001858e0b2c1a5800b069a000407a844b0a421a7c34c869500d615ec047804f015e) (ReplayFast.packedGroup 6 0x1b9c0e3831d01d600dc64d97a508e204cc25b81f102210086009801711b2181cbb6852711be2224470888f0df6199400086e70c8e00140e385212e3d005e1898013802e000402b809f0025005e3238005002e000402c806500420b544898c2d064e01ba00bc001000a005c0088bdb2dd6027a00bc665000a0164c1288d90c0e005c6b495112556149c013401780b26094470885f11b22f6c3328005038e334c03080830a4e000400b80fb058610a4131802480af01a402b402d805a032a006c02d0019017e016805e80d300b4034407b805a050203cc02d00fd018e016806280ef00b42134075805a385a036c02d192d01ae0168c3080cf00b469b405d805a27f202dc02d13f1015e0168d9080ab00b460f4051805a3442025c02d197101260168c5c808f00b46f04041805a346a01ec02d1a8500e60168e26806b00b46e64033805a364a017c02d1c3d00a60168c12803f00b46f6401b805a337a009c02d1821003e0168be6801700b46034009805a377a000c02d003e003c00485951af2000406e866d00160144008400b8026002a000c013003e003c64e8979014e01d4002801b000201b400480a5064e03245ea82f70d661e642e680c50159007e0078c9d09d6006c007800917aa4a9c46f881d055a339a00dc00f1aed004e016800f193a35e43328d7700da00245ea92a706e6238446f88d909d6339c4bc8f5b103a181c37a8707068652443ae82f70b9a1134252400f805a01b400d800f1bae37644898cb2801f00b40078bf7005a003c00d800900261c343858dc11bfe1174a4a80a9198a1734142975c802700b40078e0b04aa002400d82d700f200b4036800f002637ec70580090dda006c16b93750b0a0c64142895900ea007c6e0845700f5007e01c868101a24acc2a7839102ce1df44018103006a011c02b8076802700b40078e0b00121bb400d82d700da4dd42c2947b0762237c46c800512b24e649628457115233046e0400f801e002437697fd0035003e00d848309d6004c00780a68027006c24184eb19861bd418e806d001216545fa80130e2601f200dcd25191a00744f180090c9a012a005c001014e02d2004c02d005213ac0698041005200b400d8cc51af213ac69382fb0e02002424086f70dce05c432a8005003e6094191805511be002c634820902920c9c0b7401f805a349c37b809b003e4a9a00dc02d08fa00b427586fb00121b9c00d82d52ec2371402e828502e23304046401b805a002437b84eb19ce006c008865d029260e40b8401b99ce1bdc94b88df11120524b6282d901350026016847d12f2002404d86f709d61b9c017803319ce052446f801b02ad00ce01686fb0dce120c6e28d07050a02e495c801119a600ca017c02d09d611f46938d790012026c37b86e7000a4ae401980b90022368c00fc14911bd0026016802f198a37040168d2705a613ac17d8a9b003e191c3738d79011259fc25c84bb11be2364005881d258a05c400482df28a60ad415b8a12805f191c275866506ca59f404585270a52500c0434029808202440168029198a2fdc01e8d79005e55449b38084805f00b40148d79198a2fdc017803d0c8e25641428cc101c500a60168029005e1c4c01e86470e361c1c33280490dde5ae4ac1831912b20a1429381c72f4a0344401814d00b60e2c0338057028901265d89785193900a6017801d005a3234377803d1a4e19944bc8ce7005202344ac8cc1050900be016803d005e349c00e8d07191a1c14377804908025d0416a808d0a520c644ac828500ea056cbac8d12805f00bc0358bb112262f52035c03d0cca1c1cbc28c9d009300b433286470dde5d04ac1831912b20a14bad84a4805f00b46628bf70dde0b4c03587110bde50ec1c6961f072619e411d96a5262a02040168d79002237046ec8dfb27d20ec400280750a4e0c644ac80d12f4a00bc024406b805a35e4016803d1bfe2fdc061802d04aa198c66282d30dde37043238741002202f46ec806b294220ec46f955128f60a14284850280d711540354091805a03846fb8cbb0082244c6b7408b9aae0c74683408797d2344cbc28d60808337d40168e0b0082003e332802d1c16003c6bb4041805a02840638040810305ac002407d9bae3494661939d1bea36fc03e87070b0a1bc422b97211a460baa03ecdbf0a4e500c479407ba8e64f5a039c1c9016d003e0078bf4809f35ac9e28d5e804b10a421d80250a160042013c64719d659f40414015805a382c0138667190e005465b8004802b00b470580270cc6387c29a80150009009e0168e0b000a009c0168011012e389c66f86eb1a860bec0e486490a7e005400b80fb1c3e10a42e995792e15005629f802d0022056c04b8cdf0a42389c0b48d43259237b41e381c91b261d1c6e6845713ba387c00a832701a20c0c21281a90682021c027932b043e5be437b80a2802b364c6a182d7002a321c0bf92a11076209c4448325090e11c2013c02d1c16001404b802d1b2600146a18e0b00f6047c66f8521259237b40e48ad115aa00443248e27196e0054643832504ae20a441288691072009c03988b080f7382c00880971c4e337c37582fb0e02382c29082d7259237b41e381c90e8e2b4456a8649196e026464382572842387c0a58dcd08ae556c026802700e60cf475740738b16162470592c91bda07245688ad502be)) (q (ReplayFast.packedGroup 5 0x1c00180090c96046a004c0030002017c3758005000e19940e385210016120c00e8009001a343c07d8429020a038437b9464801b002400180070016120c4fa89f10002148402f86eb000a4b2403c86fb0cca1d0c0e385292ed6115c47788ed111e22240bc971f1dbe178c2f280e480170004002853f0006000402f8cf105f6289451086eb000a4b2403c80070cca1d0c0e3800b1abe013c294845711de23b4aa6888f11120dac2f185e508e23b7c25d80ba801700040018cf1000e017c00281c701f610a416c82148013000429f8004800f000c0048035007a006c01c8015000e4b5c95485cd03e25b1440d813280130014955845d00060024054802e8013000c019801f27a200e400d803d05f61bac33189dd2e16234c4668839005213b445440078006001400a803900661d1c00d82d500ea4aec00f85850dd61bfc22b88a311160ed4014400380260c4c00b800100ee00b40028003064e004c373806f11b24b144709319000e005c000802d000a000c19380130dce14fcb758cb7082a00440ad88a1007e22a422a800f01e6002a003c017000214840028003064e4b2400986e70c8e071c020804b00f6550404488df096e207444481332d9a5b14b8581f10012173402392a92d560dd4995837900465be402180948007005c0098647000e1734001806b00aa0114aa04003802e000403b8021000e1734002853f00261b9c32381c70cce095c012803b0006139c006842901f500960138021802e00b2003c017005a0004002853f002e4b240098647038e008401280490a42001c02a80112a82022447084b710be079c0188476804b004c01082d70dce191c01240278c8e0b5c00986e7004b0c6c01d4021802e004c323806b00425254033806300da5b1c2e9866706261c2447082732d69008600b806b04ae191c03681e32d8e00360ad801700a2004c1868313002e001400092c90082115c00986ff00ba016c3738741038e238446f880b27320134006801d08be060a00bc013002e236430384a9004217342e980252ed6009c01b80dd090600ac6114037863e4cf467182c28057174c2e682d9292a120cbb18c2a804f005c46c8607002600842e6976d0a4e12a418c8005038e00ac066802680570094009801711b2181cbb6852709520c6433280010dce00140e396eb196e0c0c008815b068201c41d28251069a2462013c01711b2181c00980210ba612a418c88df00021b9c00282c301d6324416a806e804b0004290800500024b2400980210bb6079400b88d90c0e12a418c86e700560094672806f13e5009637b8013002e2364303976d0a4e12a418c88df1112207400080052592) (q (ReplayFast.packedGroup 1 0x1cc00240078006023c0004003800a00040e380530006002469f80050002000c0048d8f000e071c18e958905ae23ac41c8019181e0c9cbd3896a8013) (ReplayFast.packedGroup 0 0x40018521000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32132 : (runProg 6 (evenMask 217) (s32132,get4 s32132 0) p32132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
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
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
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
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h74 h78 h91 h94 h96 h103 h106
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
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
  have good : Claims4 f s32132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z6876,(R u1 Z4 1)⟩,⟨(R Z913 u86 86),(R Z4374 u93 93),Z7567,(R Z913 u86 86)⟩,⟨Z1971,(R Z5182 u86 86),Z1971,Z1971⟩,⟨Z2709,(R Z5847 u48 48),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z169 68),Z3743,(R Z7061 u74 74),(R u68 Z169 68)⟩,⟨Z1150,Z4646,(R Z7822 u64 64),Z1150⟩,⟨Z2189,Z5309,Z2189,Z2189⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6150 u74 74),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z387,Z3963,Z7200,Z387⟩,⟨Z1418,(R Z4934 u15 15),Z1418,Z1418⟩,⟨Z2344,(R Z5451 u91 91),Z2344,Z2344⟩,⟨(R u57 Z3003 57),(R Z6398 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4198 u93 93),Z7403,(R u94 (R u78 Z698 78) 94)⟩,⟨Z1773,(R (R Z5045 u15 15) u126 126),Z1773,Z1773⟩,⟨Z2506,(R Z5577 u93 93),Z2506,Z2506⟩,⟨Z3295,Z6702,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3570,Z6911,(R u65 Z23 65)⟩,⟨(R Z968 u91 91),(R (R Z4413 u93 93) u126 126),Z7641,(R Z968 u91 91)⟩,⟨(R u103 Z2026 103),(R Z5210 u91 91),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2732 53),(R Z5869 u126 126),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3795,(R Z7084 u74 74),(R u65 Z208 65)⟩,⟨Z1177,Z4674,Z1177,Z1177⟩,⟨Z2224,(R (R Z5336 u90 90) u93 93),Z2224,Z2224⟩,⟨Z2905,Z6226,Z2905,Z2905⟩⟩,⟨⟨(R Z514 u15 15),(R Z4087 u15 15),Z7236,(R Z514 u15 15)⟩,⟨Z1571,(R (R Z4958 u15 15) u91 91),Z1571,Z1571⟩,⟨(R u106 (R u78 Z2387 78) 106),(R (R Z5490 u48 48) u91 91),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R Z3074 u64 64),Z6462,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z746,Z4242,Z7432,Z746⟩,⟨(R u4 Z1827 4),(R Z5067 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2598,(R Z5689 u48 48),Z2598,Z2598⟩,⟨Z3331,Z6749,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R Z6958 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z4493,(R Z7677 u64 64),(R u68 Z1006 68)⟩,⟨(R u103 Z2061 103),(R Z5232 u93 93),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2752 117),Z6002,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z3835,(R Z7126 u74 74),Z281⟩,⟨(R u96 Z1213 96),Z4717,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z5400 u48 48) u90 90),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z2928 57),Z6286,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4114 u15 15) u126 126),(R Z7282 u64 64),(R u4 Z557 4)⟩,⟨(R u96 Z1641 96),(R (R Z4978 u15 15) u93 93),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2437,(R Z5507 u91 91),Z2437,Z2437⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6570,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4291 u90 90),(R Z7473 u64 64),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1863 68),(R (R Z5093 u86 86) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2659,(R Z5801 u48 48),Z2659,Z2659⟩,⟨Z3382,Z6784,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3690,(R Z7026 u64 64),(R u4 Z152 4)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4608,(R Z7731 u64 64),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5293 u48 48),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2806,Z6078,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z3877,(R (R Z7171 u64 64) u74 74),(R u4 Z346 4)⟩,⟨(R Z1313 u30 30),(R (R Z4912 u15 15) u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2293,(R (R Z5419 u91 91) u93 93),Z2293,Z2293⟩,⟨(R u121 Z2944 121),Z6338,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4162 u48 48) u86 86),Z7347,(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),(R Z5028 u15 15),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,(R (R Z5559 u48 48) u93 93),Z2488,Z2488⟩,⟨(R Z3234 u64 64),Z6642,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4342 u48 48) u91 91),Z7520,(R u1 Z823 1)⟩,⟨Z1935,(R (R Z5131 u48 48) u86 86),Z1935,Z1935⟩,⟨Z2681,Z5831,Z2681,Z2681⟩,⟨Z3428,Z6823,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3530,(R Z6886 u74 74),(R u1 Z9 1)⟩,⟨Z917,(R Z4390 u93 93),Z7586,Z917⟩,⟨Z1975,(R Z5187 u86 86),Z1975,Z1975⟩,⟨Z2715,(R Z5851 u48 48),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z173 68),Z3757,(R Z7068 u74 74),(R u68 Z173 68)⟩,⟨Z1154,(R Z4652 u48 48),(R Z7841 u64 64),Z1154⟩,⟨Z2198,(R (R Z5315 u90 90) u91 91),Z2198,Z2198⟩,⟨(R Z2880 u64 64),(R (R Z6168 u64 64) u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4055 u15 15),Z7209,(R u1 Z398 1)⟩,⟨(R u96 Z1439 96),(R (R (R Z4938 u15 15) u90 90) u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2348,(R Z5475 u91 91),Z2348,Z2348⟩,⟨(R u57 Z3013 57),Z6414,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z734,Z4218,Z7411,Z734⟩,⟨(R Z1790 u39 39),(R (R Z5049 u15 15) u126 126),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5581 u93 93),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u96 Z3299 96),Z6719,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,Z6932,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4418 u93 93),Z7660,(R u4 Z976 4)⟩,⟨Z2030,(R Z5216 u91 91),Z2030,Z2030⟩,⟨(R u117 Z2739 117),Z5947,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3805,(R Z7095 u74 74),(R u65 Z218 65)⟩,⟨Z1181,Z4684,Z1181,Z1181⟩,⟨Z2235,(R Z5354 u90 90),Z2235,Z2235⟩,⟨Z2909,Z6238,Z2909,Z2909⟩⟩,⟨⟨Z526,(R Z4092 u15 15),Z7244,Z526⟩,⟨(R u96 Z1588 96),(R (R Z4962 u15 15) u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2413,(R Z5494 u91 91),Z2413,Z2413⟩,⟨Z3092,Z6486,Z3092,Z3092⟩⟩,⟨⟨Z750,(R Z4248 u126 126),Z7442,Z750⟩,⟨(R u4 Z1834 4),(R Z5072 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2605,Z5697,Z2605,Z2605⟩,⟨Z3351,Z6758,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3632,Z6974,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z4504,(R Z7687 u64 64),(R u68 Z1013 68)⟩,⟨Z2067,Z5257,Z2067,Z2067⟩,⟨(R u53 Z2756 53),Z6022,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u103 Z316 103),Z3854,(R Z7143 u74 74),(R u103 Z316 103)⟩,⟨Z1218,(R Z4722 u126 126),Z1218,Z1218⟩,⟨(R u106 Z2272 106),(R Z5404 u90 90),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2932 121),Z6294,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4119 u15 15),(R Z7292 u64 64),(R u4 Z564 4)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z4996 u15 15),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u103 Z2441 103),(R (R Z5525 u48 48) u93 93),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6598 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z788 78),(R Z4303 u90 90),(R Z7485 u64 64),(R u78 Z788 78)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5097 u86 86) u91 91),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2663,(R Z5814 u126 126),Z2663,Z2663⟩,⟨Z3388,Z6790,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3716,(R Z7035 u64 64),(R u4 Z157 4)⟩,⟨(R Z1100 u30 30),Z4620,Z7785,(R Z1100 u30 30)⟩,⟨(R u121 Z2125 121),(R Z5297 u48 48),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2817 53),(R Z6100 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3881,Z7177,(R u4 Z353 4)⟩,⟨Z1349,(R (R (R Z4919 u15 15) u86 86) u126 126),Z1349,Z1349⟩,⟨Z2304,(R (R Z5425 u91 91) u93 93),Z2304,Z2304⟩,⟨(R u57 Z2948 57),(R Z6348 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4170 u86 86),Z7371,(R u78 Z627 78)⟩,⟨Z1724,(R Z5033 u15 15),Z1724,Z1724⟩,⟨Z2492,(R Z5563 u93 93),Z2492,Z2492⟩,⟨Z3243,Z6654,Z3243,Z3243⟩⟩,⟨⟨(R u65 Z849 65),(R Z4350 u91 91),(R Z7538 u64 64),(R u65 Z849 65)⟩,⟨Z1945,(R (R Z5165 u48 48) u86 86),Z1945,Z1945⟩,⟨Z2691,(R Z5835 u126 126),Z2691,Z2691⟩,⟨Z3445,Z6833,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3543,(R Z6899 u74 74),(R u1 Z13 1)⟩,⟨Z940,(R Z4398 u93 93),Z7606,Z940⟩,⟨(R u103 Z2010 103),(R Z5191 u86 86),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2721 53),Z5856,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3780,(R Z7073 u74 74),(R u1 Z180 1)⟩,⟨Z1161,(R Z4658 u48 48),(R Z7852 u64 64),Z1161⟩,⟨Z2210,(R (R Z5322 u90 90) u91 91),Z2210,Z2210⟩,⟨(R Z2885 u64 64),Z6182,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4061 u15 15) u91 91),Z7220,(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z4945 u15 15) u48 48) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z5480 u91 91),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R u121 Z3027 121),Z6430,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z738,(R Z4226 u48 48),Z7417,Z738⟩,⟨(R u103 Z1802 103),(R Z5053 u15 15),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5585 u93 93),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u96 Z3309 96),(R Z6733 u74 74),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,Z6937,(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z4480,Z7665,(R u4 Z984 4)⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z5221 u91 91),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u117 Z2743 117),Z5966,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3823,(R (R Z7106 u64 64) u74 74),(R Z249 u14 14)⟩,⟨Z1189,Z4693,Z1189,Z1189⟩,⟨Z2239,(R Z5362 u90 90),Z2239,Z2239⟩,⟨(R u57 Z2916 57),Z6250,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4096 u15 15) u48 48),Z7263,(R Z543 u91 91)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z4970 u15 15) u93 93),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u103 Z2429 103),(R Z5498 u91 91),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3097,Z6502,Z3097,Z3097⟩⟩,⟨⟨Z754,(R (R Z4258 u90 90) u93 93),Z7459,Z754⟩,⟨(R u68 Z1848 68),(R (R (R Z5081 u48 48) u86 86) u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2610,(R Z5705 u126 126),Z2610,Z2610⟩,⟨Z3357,Z6767,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,(R Z6981 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4511,Z7709,Z1023⟩,⟨Z2076,Z5284,Z2076,Z2076⟩,⟨(R u53 Z2760 53),Z6034,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u103 Z327 103),Z3861,(R Z7149 u74 74),(R u103 Z327 103)⟩,⟨Z1235,(R Z4729 u126 126),Z1235,Z1235⟩,⟨Z2278,(R Z5409 u90 90),Z2278,Z2278⟩,⟨(R u121 Z2936 121),Z6314,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4127 u86 86) u90 90),Z7305,(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),(R Z5001 u15 15),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2446,(R Z5529 u93 93),Z2446,Z2446⟩,⟨(R (R Z3181 u30 30) u64 64),Z6610,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4312 u90 90),(R Z7500 u64 64),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5101 u86 86) u91 91),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2668,(R Z5818 u48 48),Z2668,Z2668⟩,⟨Z3415,Z6798,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R Z7041 u74 74),(R u68 Z161 68)⟩,⟨Z1132,Z4629,(R Z7793 u64 64),Z1132⟩,⟨(R u106 Z2174 106),(R Z5301 u126 126),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2834 117),(R Z6114 u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,Z7188,(R u68 Z367 68)⟩,⟨Z1364,(R (R Z4923 u15 15) u93 93),Z1364,Z1364⟩,⟨Z2318,(R (R (R Z5429 u91 91) u93 93) u126 126),Z2318,Z2318⟩,⟨(R u57 Z2955 57),Z6358,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4180 u86 86),Z7386,(R u78 Z680 78)⟩,⟨(R Z1738 u42 42),(R (R Z5037 u15 15) u48 48),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2498,(R (R Z5567 u48 48) u93 93),Z2498,Z2498⟩,⟨Z3247,(R Z6670 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z864,(R (R Z4361 u91 91) u126 126),Z7550,Z864⟩,⟨Z1957,(R (R Z5174 u48 48) u86 86),Z1957,Z1957⟩,⟨Z2697,(R Z5839 u48 48),Z2697,Z2697⟩,⟨Z3471,(R Z6855 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z6904,(R u1 Z18 1)⟩,⟨Z956,(R Z4406 u93 93),(R Z7629 u64 64),Z956⟩,⟨(R u103 Z2018 103),(R (R Z5201 u48 48) u90 90),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2726 53),(R Z5864 u126 126),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3787,(R Z7080 u74 74),(R u1 Z193 1)⟩,⟨Z1167,(R Z4670 u48 48),Z1167,Z1167⟩,⟨Z2220,(R (R Z5328 u90 90) u93 93),Z2220,Z2220⟩,⟨Z2901,Z6206,Z2901,Z2901⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4066 u15 15) u93 93),Z7229,(R Z464 u42 42)⟩,⟨Z1553,(R (R Z4951 u15 15) u90 90),Z1553,Z1553⟩,⟨(R u106 Z2379 106),(R (R Z5486 u91 91) u126 126),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u121 Z3039 121),(R Z6446 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z742,Z4234,Z7425,Z742⟩,⟨Z1815,(R (R Z5058 u86 86) u91 91),Z1815,Z1815⟩,⟨Z2580,(R Z5678 u126 126),Z2580,Z2580⟩,⟨Z3319,(R Z6742 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,Z6947,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z4488 u48 48),(R Z7672 u64 64),(R u4 Z990 4)⟩,⟨(R u103 Z2057 103),(R (R Z5228 u48 48) u93 93),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2748 117),Z5982,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3829,(R Z7112 u74 74),(R Z254 u14 14)⟩,⟨(R Z1203 u32 32),Z4706,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2250,(R Z5396 u90 90),Z2250,Z2250⟩,⟨(R u57 Z2921 57),Z6270,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4106 u15 15),(R Z7271 u64 64),(R u4 Z548 4)⟩,⟨(R u96 Z1637 96),(R (R Z4974 u15 15) u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2433,(R Z5503 u91 91),Z2433,Z2433⟩,⟨Z3101,Z6526,Z3101,Z3101⟩⟩,⟨⟨Z758,(R (R Z4286 u48 48) u90 90),Z7466,Z758⟩,⟨(R u68 Z1857 68),(R (R Z5085 u86 86) u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,(R Z5797 u48 48),Z2634,Z2634⟩,⟨Z3375,Z6779,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3647,Z7003,(R u4 Z144 4)⟩,⟨(R u53 Z1039 53),(R Z4594 u48 48),(R Z7722 u64 64),(R u53 Z1039 53)⟩,⟨(R u57 Z2097 57),Z5289,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2780 117),Z6054,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3873,(R (R Z7157 u64 64) u74 74),(R u4 Z339 4)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z4904 u15 15) u86 86),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R u106 Z2282 106),(R Z5414 u90 90),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2940 121),Z6330,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z595 u74 74),(R (R Z4134 u86 86) u93 93),(R Z7331 u64 64),(R Z595 u74 74)⟩,⟨(R u96 Z1657 96),(R Z5024 u15 15),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2483,(R Z5554 u93 93),Z2483,Z2483⟩,⟨Z3230,(R Z6626 u64 64),Z3230,Z3230⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4334 u91 91),(R Z7511 u64 64),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1928,(R (R Z5111 u86 86) u93 93),Z1928,Z1928⟩,⟨Z2675,(R Z5822 u48 48),Z2675,Z2675⟩,⟨Z3422,Z6807,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,(R Z7047 u74 74),(R u68 Z165 68)⟩,⟨Z1138,Z4638,Z7806,Z1138⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z5305 u126 126),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6134 u74 74),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3938,Z7193,(R u68 Z377 68)⟩,⟨Z1396,(R (R Z4930 u15 15) u48 48),Z1396,Z1396⟩,⟨Z2325,(R (R Z5447 u48 48) u91 91),Z2325,Z2325⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z687 78),(R Z4190 u90 90),Z7398,(R u78 Z687 78)⟩,⟨(R u106 Z1752 106),(R (R Z5041 u15 15) u48 48),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2502,(R (R Z5571 u48 48) u93 93),Z2502,Z2502⟩,⟨Z3259,(R Z6686 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z887,(R Z4365 u91 91),Z7562,Z887⟩,⟨Z1965,(R Z5178 u86 86),Z1965,Z1965⟩,⟨Z2704,(R Z5843 u48 48),Z2704,Z2704⟩,⟨Z3491,Z6867,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z6880 u64 64),(R u1 Z5 1)⟩,⟨(R Z914 u90 90),(R Z4376 u93 93),Z7576,(R Z914 u90 90)⟩,⟨Z1972,(R Z5183 u86 86),Z1972,Z1972⟩,⟨Z2710,(R (R Z5848 u48 48) u126 126),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z170 68),Z3749,(R Z7062 u74 74),(R u68 Z170 68)⟩,⟨Z1151,Z4648,(R Z7829 u64 64),Z1151⟩,⟨Z2193,(R Z5310 u126 126),Z2193,Z2193⟩,⟨Z2859,(R Z6158 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4049 u15 15) u86 86),(R Z7201 u64 64),(R u1 Z389 1)⟩,⟨(R Z1419 u32 32),(R (R Z4935 u15 15) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2345,(R (R Z5452 u91 91) u126 126),Z2345,Z2345⟩,⟨(R u57 Z3010 57),(R Z6400 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R Z4200 u93 93),Z7405,(R u78 (R Z700 u74 74) 78)⟩,⟨(R Z1787 u39 39),(R Z5046 u15 15),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2507,(R Z5578 u93 93),Z2507,Z2507⟩,⟨Z3296,(R Z6706 u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3572,Z6915,(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R (R Z4414 u93 93) u126 126),(R Z7642 u64 64),(R Z969 u91 91)⟩,⟨(R u103 Z2027 103),(R Z5213 u91 91),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2736 53),Z5870,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3797,(R Z7087 u74 74),(R u65 Z212 65)⟩,⟨Z1178,Z4676,Z1178,Z1178⟩,⟨Z2225,(R (R Z5337 u90 90) u93 93),Z2225,Z2225⟩,⟨Z2906,(R Z6230 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R Z515 u15 15),(R Z4088 u15 15),(R Z7237 u64 64),(R Z515 u15 15)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R (R Z4959 u15 15) u48 48) u91 91),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u78 Z2389 78),(R (R Z5491 u48 48) u91 91),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3075 u64 64),Z6466,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z747,(R Z4245 u126 126),(R Z7433 u64 64),Z747⟩,⟨(R u4 Z1828 4),(R Z5068 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2599,(R Z5690 u48 48),Z2599,Z2599⟩,⟨Z3337,Z6750,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3606,Z6960,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z4494,(R Z7681 u64 64),(R u68 Z1008 68)⟩,⟨(R u103 Z2064 103),(R (R Z5233 u93 93) u126 126),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2753,Z6006,Z2753,Z2753⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3837,(R (R Z7127 u64 64) u74 74),(R (R Z303 u15 15) u39 39)⟩,⟨Z1215,Z4718,Z1215,Z1215⟩,⟨(R u106 Z2269 106),(R (R (R Z5401 u48 48) u90 90) u126 126),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2929 57),(R Z6289 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4116 u15 15) u126 126),(R Z7289 u64 64),(R u4 Z560 4)⟩,⟨(R u96 Z1642 96),(R Z4993 u15 15),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u103 Z2438 103),(R (R Z5508 u91 91) u126 126),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6578,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4294 u90 90),Z7475,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1864 68),(R (R Z5094 u86 86) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2660,Z5802,Z2660,Z2660⟩,⟨Z3384,Z6785,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3691,Z7029,(R u4 Z153 4)⟩,⟨Z1079,Z4610,(R Z7732 u64 64),Z1079⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5294 u48 48),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2807 53),Z6082,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3878,(R (R Z7172 u64 64) u74 74),(R u4 Z347 4)⟩,⟨Z1344,(R (R Z4913 u15 15) u86 86),Z1344,Z1344⟩,⟨Z2295,(R (R Z5422 u91 91) u93 93),Z2295,Z2295⟩,⟨(R u121 Z2945 121),Z6342,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4164 u48 48) u86 86),Z7351,(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),(R (R Z5029 u15 15) u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R Z5560 u93 93),Z2489,Z2489⟩,⟨(R Z3235 u64 64),Z6646,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4343 u48 48) u91 91),(R Z7521 u64 64),(R u65 Z840 65)⟩,⟨Z1937,(R (R Z5136 u86 86) u126 126),Z1937,Z1937⟩,⟨Z2683,Z5832,Z2683,Z2683⟩,⟨Z3430,Z6825,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3531,(R Z6893 u74 74),(R u1 Z10 1)⟩,⟨Z922,(R Z4392 u93 93),(R Z7587 u64 64),Z922⟩,⟨Z1976,(R (R Z5188 u86 86) u126 126),Z1976,Z1976⟩,⟨Z2716,(R (R Z5852 u48 48) u126 126),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z174 68),Z3775,(R Z7069 u74 74),(R u68 Z174 68)⟩,⟨Z1155,(R Z4653 u48 48),(R Z7842 u64 64),Z1155⟩,⟨Z2200,(R (R Z5319 u90 90) u91 91),Z2200,Z2200⟩,⟨(R Z2881 u64 64),Z6170,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4056 u15 15),Z7211,(R u65 Z424 65)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z4940 u15 15) u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2356,(R Z5477 u91 91),Z2356,Z2356⟩,⟨(R u57 Z3014 57),Z6418,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z735,Z4220,Z7412,Z735⟩,⟨(R u103 Z1796 103),(R Z5050 u15 15),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5582 u93 93) u126 126),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u96 Z3300 96),Z6725,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z6933,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z4419 u93 93),Z7661,(R u4 Z978 4)⟩,⟨Z2042,(R Z5217 u91 91),Z2042,Z2042⟩,⟨(R u117 Z2740 117),Z5954,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R Z7101 u74 74),(R u65 Z219 65)⟩,⟨Z1182,(R Z4686 u126 126),Z1182,Z1182⟩,⟨Z2236,(R (R Z5356 u48 48) u90 90),Z2236,Z2236⟩,⟨Z2910,Z6242,Z2910,Z2910⟩⟩,⟨⟨Z532,(R (R Z4093 u15 15) u48 48),Z7246,Z532⟩,⟨(R u96 Z1589 96),(R (R Z4963 u15 15) u91 91),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),(R Z5495 u91 91),(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,⟨Z3094,(R Z6490 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z751,Z4250,(R Z7443 u64 64),Z751⟩,⟨(R u4 Z1836 4),(R (R (R Z5073 u86 86) u90 90) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2607,Z5701,Z2607,Z2607⟩,⟨Z3352,Z6762,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3633,Z6976,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4506 u126 126),Z7699,(R u68 Z1015 68)⟩,⟨Z2070,(R Z5278 u48 48),Z2070,Z2070⟩,⟨(R u53 Z2757 53),(R Z6026 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3858,(R (R Z7144 u64 64) u74 74),(R u103 Z317 103)⟩,⟨(R u96 Z1226 96),(R Z4724 u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2273,(R Z5405 u90 90),Z2273,Z2273⟩,⟨(R u121 Z2933 121),Z6298,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4120 u15 15),Z7296,(R u4 Z566 4)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z4998 u15 15),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u103 Z2442 103),(R Z5526 u93 93),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6600 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z791,(R (R Z4306 u90 90) u126 126),(R Z7488 u64 64),Z791⟩,⟨(R u117 Z1903 117),(R (R Z5098 u86 86) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,Z5815,Z2665,Z2665⟩,⟨Z3390,Z6791,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3719,(R Z7036 u64 64),(R u4 Z158 4)⟩,⟨(R Z1101 u30 30),(R Z4622 u48 48),(R Z7786 u64 64),(R Z1101 u30 30)⟩,⟨(R u106 Z2163 106),Z5298,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2819 53),(R Z6102 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3882,Z7182,(R u68 Z361 68)⟩,⟨Z1353,(R (R Z4920 u15 15) u86 86),Z1353,Z1353⟩,⟨Z2310,(R (R Z5426 u91 91) u93 93),Z2310,Z2310⟩,⟨(R u57 Z2950 57),Z6350,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4174 u86 86),Z7375,(R u78 Z629 78)⟩,⟨(R Z1734 u42 42),(R (R Z5034 u15 15) u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2494,(R (R Z5564 u93 93) u126 126),Z2494,Z2494⟩,⟨Z3244,Z6658,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z851 65),(R Z4352 u91 91),Z7540,(R u65 Z851 65)⟩,⟨Z1948,(R (R Z5170 u86 86) u126 126),Z1948,Z1948⟩,⟨Z2692,Z5836,Z2692,Z2692⟩,⟨Z3446,Z6837,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R (R Z6900 u64 64) u74 74),(R u1 Z14 1)⟩,⟨Z941,(R Z4400 u93 93),(R Z7617 u64 64),Z941⟩,⟨(R u103 Z2012 103),(R (R Z5192 u86 86) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2722 53),Z5859,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3783,(R Z7074 u74 74),(R u1 Z186 1)⟩,⟨Z1163,(R Z4660 u48 48),Z1163,Z1163⟩,⟨Z2212,(R (R Z5324 u90 90) u91 91),Z2212,Z2212⟩,⟨Z2892,Z6186,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4062 u15 15) u91 91),Z7221,(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R (R Z4946 u15 15) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2375 106),(R (R Z5481 u48 48) u91 91),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 Z3028 121),Z6438,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z739,(R Z4228 u48 48),Z7421,Z739⟩,⟨(R u103 Z1803 103),(R (R Z5054 u15 15) u126 126),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5586 u93 93) u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u96 Z3310 96),(R Z6734 u74 74),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,Z6940,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),Z4482,(R Z7666 u64 64),(R u4 Z986 4)⟩,⟨(R (R Z2054 u39 39) u48 48),(R Z5223 u93 93),(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u117 Z2744 117),Z5970,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3826,(R Z7107 u74 74),(R Z250 u14 14)⟩,⟨Z1192,Z4698,Z1192,Z1192⟩,⟨Z2240,(R (R Z5390 u48 48) u90 90),Z2240,Z2240⟩,⟨(R u57 Z2917 57),Z6258,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4098 u15 15),(R Z7264 u64 64),(R Z544 u91 91)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z4971 u15 15) u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2430,(R Z5500 u91 91),Z2430,Z2430⟩,⟨Z3098,Z6506,Z3098,Z3098⟩⟩,⟨⟨Z755,(R Z4266 u90 90),(R Z7460 u64 64),Z755⟩,⟨(R u68 Z1851 68),(R (R Z5082 u86 86) u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2611,Z5706,Z2611,Z2611⟩,⟨Z3359,Z6773,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,Z6986,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),Z4512,Z7716,(R u53 Z1027 53)⟩,⟨Z2082,(R Z5285 u48 48),Z2082,Z2082⟩,⟨(R u53 Z2761 53),Z6042,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z328,Z3862,(R Z7150 u74 74),Z328⟩,⟨(R u57 Z1239 57),(R Z4730 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2279 106),(R (R Z5410 u90 90) u126 126),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2937 121),Z6318,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4129 u86 86) u91 91),(R Z7306 u64 64),(R u68 Z589 68)⟩,⟨(R u96 Z1650 96),(R Z5021 u15 15),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u103 Z2447 103),(R (R Z5530 u93 93) u126 126),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6614,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4314 u91 91) u93 93),Z7501,(R u78 Z797 78)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5103 u86 86) u93 93),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2671,(R Z5819 u48 48),Z2671,Z2671⟩,⟨Z3417,Z6800,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R Z7042 u74 74),(R u68 Z162 68)⟩,⟨Z1134,Z4630,(R Z7796 u64 64),Z1134⟩,⟨(R u106 Z2176 106),Z5302,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6118 u74 74),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3907,Z7189,(R u68 Z371 68)⟩,⟨Z1365,(R Z4925 u15 15),Z1365,Z1365⟩,⟨Z2319,(R (R Z5430 u91 91) u93 93),Z2319,Z2319⟩,⟨(R u121 Z2974 121),Z6366,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z4182 u86 86) u126 126),(R Z7387 u64 64),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u106 Z1743 106),(R (R Z5038 u15 15) u48 48),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2499,(R (R Z5568 u48 48) u93 93),Z2499,Z2499⟩,⟨Z3256,(R Z6672 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z875,(R (R Z4362 u91 91) u126 126),Z7555,Z875⟩,⟨Z1961,(R (R Z5175 u48 48) u86 86),Z1961,Z1961⟩,⟨Z2700,(R Z5840 u48 48),Z2700,Z2700⟩,⟨Z3472,Z6857,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,Z6905,(R u65 Z20 65)⟩,⟨(R Z964 u91 91),(R Z4408 u93 93),(R Z7632 u64 64),(R Z964 u91 91)⟩,⟨(R u103 Z2021 103),(R Z5205 u90 90),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2728 53),Z5865,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3789,(R (R Z7081 u64 64) u74 74),(R u65 Z202 65)⟩,⟨Z1169,(R Z4671 u48 48),Z1169,Z1169⟩,⟨Z2221,(R (R Z5332 u90 90) u93 93),Z2221,Z2221⟩,⟨Z2902,Z6210,Z2902,Z2902⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4068 u15 15) u93 93),Z7230,(R (R Z465 u14 14) u42 42)⟩,⟨Z1564,(R (R (R Z4952 u15 15) u91 91) u93 93),Z1564,Z1564⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5487 u91 91),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3052,(R Z6448 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z743,Z4236,Z7426,Z743⟩,⟨Z1818,(R (R Z5059 u86 86) u93 93),Z1818,Z1818⟩,⟨Z2581,Z5679,Z2581,Z2581⟩,⟨Z3321,(R Z6743 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,Z6953,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z4489,Z7674,(R u68 Z999 68)⟩,⟨(R u103 Z2058 103),(R Z5229 u93 93),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2749 117),Z5986,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3830,(R Z7116 u74 74),(R u78 Z263 78)⟩,⟨Z1205,Z4708,Z1205,Z1205⟩,⟨Z2252,(R (R Z5397 u48 48) u90 90),Z2252,Z2252⟩,⟨(R u57 Z2922 57),Z6274,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4108 u15 15),Z7272,(R u4 Z551 4)⟩,⟨(R u96 Z1638 96),(R (R Z4975 u15 15) u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2434,(R (R Z5504 u91 91) u126 126),Z2434,Z2434⟩,⟨Z3102,(R Z6529 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4287 u48 48) u90 90),(R Z7467 u64 64),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1859 68),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,(R Z5798 u48 48),Z2635,Z2635⟩,⟨Z3376,Z6780,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3649,(R Z7008 u64 64),(R u4 Z145 4)⟩,⟨(R u53 Z1043 53),(R Z4596 u48 48),Z7728,(R u53 Z1043 53)⟩,⟨(R u57 Z2102 57),(R Z5290 u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2782 117),Z6058,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3874,(R Z7161 u74 74),(R u4 Z340 4)⟩,⟨Z1302,(R (R (R Z4905 u15 15) u86 86) u90 90),Z1302,Z1302⟩,⟨(R u106 Z2284 106),(R (R Z5415 u90 90) u126 126),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2941 121),Z6333,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,(R Z4142 u86 86),Z7332,Z599⟩,⟨(R u1 Z1663 1),(R Z5025 u15 15),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R Z5555 u93 93),Z2485,Z2485⟩,⟨Z3231,(R Z6628 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u96 Z803 96),(R Z4336 u91 91),Z7513,(R u96 Z803 96)⟩,⟨Z1929,(R (R Z5112 u86 86) u93 93),Z1929,Z1929⟩,⟨Z2677,Z5823,Z2677,Z2677⟩,⟨Z3424,Z6818,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,(R Z7049 u74 74),(R u68 Z166 68)⟩,⟨Z1141,Z4640,(R Z7816 u64 64),Z1141⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5306,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u117 Z2845 117),(R Z6138 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3943,Z7194,(R u68 Z378 68)⟩,⟨Z1398,(R Z4931 u15 15),Z1398,Z1398⟩,⟨Z2334,(R Z5448 u91 91),Z2334,Z2334⟩,⟨(R u57 Z3000 57),Z6382,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4194 u91 91),Z7399,(R u94 (R u78 Z688 78) 94)⟩,⟨(R u106 Z1755 106),(R Z5042 u15 15),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2503,(R Z5572 u93 93),Z2503,Z2503⟩,⟨Z3260,(R Z6688 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z888,(R Z4366 u91 91),(R Z7563 u64 64),Z888⟩,⟨Z1966,(R Z5179 u86 86),Z1966,Z1966⟩,⟨Z2705,(R Z5844 u48 48),Z2705,Z2705⟩,⟨Z3493,(R Z6868 u64 64),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R Z6883 u64 64),(R u1 Z7 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4386 u93 93),(R Z7577 u64 64),(R (R Z915 u86 86) u90 90)⟩,⟨Z1973,(R (R Z5185 u86 86) u126 126),Z1973,Z1973⟩,⟨Z2713,(R Z5849 u48 48),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z171 68),Z3750,(R Z7066 u74 74),(R u68 Z171 68)⟩,⟨Z1152,(R Z4649 u48 48),(R Z7832 u64 64),Z1152⟩,⟨Z2194,Z5311,Z2194,Z2194⟩,⟨Z2875,(R Z6162 u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4052 u15 15) u86 86),Z7202,(R u1 Z392 1)⟩,⟨(R Z1420 u32 32),(R Z4936 u15 15),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2346,(R Z5453 u91 91),Z2346,Z2346⟩,⟨(R u57 Z3011 57),Z6402,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z732,Z4206,Z7409,Z732⟩,⟨(R Z1788 u39 39),(R Z5047 u15 15),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5579 u93 93) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u96 Z3297 96),(R Z6710 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,(R Z6916 u64 64),(R u65 Z25 65)⟩,⟨Z970,(R (R Z4415 u93 93) u126 126),Z7654,Z970⟩,⟨(R u103 Z2028 103),(R Z5214 u91 91),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2737 117),(R Z5871 u126 126),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3801,(R Z7089 u74 74),(R u65 Z213 65)⟩,⟨Z1179,Z4678,Z1179,Z1179⟩,⟨Z2230,(R (R (R Z5338 u90 90) u93 93) u126 126),Z2230,Z2230⟩,⟨Z2907,(R Z6232 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z517,(R Z4089 u15 15),Z7240,Z517⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z4960 u15 15) u91 91),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R (R Z5492 u48 48) u91 91) u126 126),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3086,Z6470,Z3086,Z3086⟩⟩,⟨⟨Z748,(R Z4246 u126 126),Z7436,Z748⟩,⟨(R u4 Z1831 4),(R Z5069 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2600,(R (R Z5691 u48 48) u126 126),Z2600,Z2600⟩,⟨Z3339,Z6752,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,Z6964,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z4498,(R Z7684 u64 64),(R u68 Z1010 68)⟩,⟨(R u103 Z2065 103),(R Z5234 u93 93),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2754 53),Z6010,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3839,(R Z7139 u74 74),(R Z304 u39 39)⟩,⟨(R u96 Z1216 96),Z4719,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2270 106),(R (R Z5402 u48 48) u90 90),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2930 121),(R Z6290 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4117 u15 15),Z7290,(R u4 Z561 4)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z4994 u15 15),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2439,(R Z5523 u93 93),Z2439,Z2439⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6594,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4298 u90 90),Z7477,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1871,(R (R (R Z5095 u48 48) u86 86) u91 91),Z1871,Z1871⟩,⟨Z2661,(R Z5812 u126 126),Z2661,Z2661⟩,⟨Z3385,Z6786,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3692,(R Z7030 u64 64),(R u4 Z154 4)⟩,⟨Z1088,(R Z4614 u126 126),(R Z7775 u64 64),Z1088⟩,⟨(R u121 Z2121 121),(R Z5295 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2808 53),Z6094,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3879,Z7173,(R u4 Z351 4)⟩,⟨Z1346,(R (R (R Z4914 u15 15) u48 48) u86 86),Z1346,Z1346⟩,⟨Z2299,(R (R Z5423 u91 91) u93 93),Z2299,Z2299⟩,⟨Z2946,(R Z6345 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4166 u86 86),Z7363,(R (R Z623 u14 14) u15 15)⟩,⟨Z1706,(R Z5030 u15 15),Z1706,Z1706⟩,⟨Z2490,(R Z5561 u93 93),Z2490,Z2490⟩,⟨Z3237,(R Z6650 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4344 u48 48) u91 91),Z7533,(R u65 Z843 65)⟩,⟨Z1939,(R Z5137 u86 86),Z1939,Z1939⟩,⟨Z2684,(R Z5833 u126 126),Z2684,Z2684⟩,⟨Z3441,Z6827,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3534,(R Z6894 u74 74),(R u1 Z11 1)⟩,⟨Z935,(R (R Z4394 u48 48) u93 93),Z7599,Z935⟩,⟨(R u103 Z2005 103),(R Z5189 u86 86),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2717,Z5853,Z2717,Z2717⟩⟩,⟨⟨Z175,Z3776,(R Z7070 u74 74),Z175⟩,⟨Z1158,(R Z4654 u48 48),(R Z7850 u64 64),Z1158⟩,⟨Z2202,(R (R (R Z5320 u48 48) u90 90) u91 91),Z2202,Z2202⟩,⟨(R Z2883 u64 64),Z6174,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4058 u15 15) u90 90),Z7212,(R u65 Z427 65)⟩,⟨Z1459,(R (R Z4943 u15 15) u90 90),Z1459,Z1459⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z5478 u91 91),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R u57 Z3015 57),Z6422,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z736,Z4222,Z7415,Z736⟩,⟨(R u103 Z1797 103),(R Z5051 u15 15),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5583 u93 93),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3307,(R Z6730 u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z6934,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z4420 u93 93),Z7663,(R u4 Z980 4)⟩,⟨Z2046,(R Z5219 u91 91),Z2046,Z2046⟩,⟨(R u117 Z2741 117),(R Z5958 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,Z3808,(R Z7103 u74 74),Z225⟩,⟨Z1185,Z4690,Z1185,Z1185⟩,⟨Z2237,(R Z5360 u90 90),Z2237,Z2237⟩,⟨Z2911,Z6246,Z2911,Z2911⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4094 u15 15) u48 48),(R Z7247 u64 64),(R Z540 u91 91)⟩,⟨Z1599,(R (R (R Z4964 u15 15) u91 91) u126 126),Z1599,Z1599⟩,⟨(R (R (R Z2425 u15 15) u39 39) u48 48),(R Z5496 u91 91),(R (R (R Z2425 u15 15) u39 39) u48 48),(R (R (R Z2425 u15 15) u39 39) u48 48)⟩,⟨Z3095,(R Z6492 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z752,Z4252,Z7453,Z752⟩,⟨(R u4 Z1837 4),(R (R Z5079 u86 86) u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2608,Z5702,Z2608,Z2608⟩,⟨Z3353,(R Z6763 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3635,Z6978,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4508 u126 126),(R Z7704 u64 64),(R u68 Z1016 68)⟩,⟨Z2071,Z5280,Z2071,Z2071⟩,⟨(R u53 Z2758 53),(R Z6028 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z321,Z3859,(R Z7145 u74 74),Z321⟩,⟨(R u96 Z1228 96),Z4726,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2274,(R Z5407 u90 90),Z2274,Z2274⟩,⟨(R u121 Z2934 121),Z6302,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4122 u86 86),Z7299,(R u68 Z577 68)⟩,⟨(R u96 (R u94 Z1647 94) 96),(R Z4999 u15 15),(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,⟨(R u103 Z2444 103),(R Z5527 u93 93),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3179 u64 64),Z6602,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z793,(R (R Z4308 u90 90) u126 126),Z7492,Z793⟩,⟨(R u117 Z1905 117),(R (R Z5099 u86 86) u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,(R Z5816 u126 126),Z2666,Z2666⟩,⟨Z3412,(R Z6792 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3725,(R Z7037 u74 74),(R u68 Z159 68)⟩,⟨Z1129,(R Z4624 u48 48),(R Z7790 u64 64),Z1129⟩,⟨(R u106 Z2164 106),Z5299,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2821 53),(R Z6106 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3883,Z7186,(R u68 Z365 68)⟩,⟨Z1358,(R (R Z4921 u15 15) u90 90),Z1358,Z1358⟩,⟨Z2313,(R (R Z5427 u91 91) u93 93),Z2313,Z2313⟩,⟨(R u57 Z2951 57),Z6351,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4175 u86 86),(R Z7376 u64 64),(R u78 Z632 78)⟩,⟨Z1735,(R Z5035 u15 15),Z1735,Z1735⟩,⟨Z2496,(R Z5565 u93 93),Z2496,Z2496⟩,⟨Z3245,Z6662,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z854 65),(R Z4354 u91 91),Z7543,(R u65 Z854 65)⟩,⟨Z1949,(R (R Z5172 u48 48) u86 86),Z1949,Z1949⟩,⟨Z2693,(R Z5837 u126 126),Z2693,Z2693⟩,⟨Z3469,(R Z6838 u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,Z6902,(R u1 Z15 1)⟩,⟨Z942,(R Z4402 u93 93),Z7621,Z942⟩,⟨(R u103 Z2013 103),(R (R Z5193 u90 90) u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2724 53),Z5861,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3784,(R Z7076 u74 74),(R u1 Z188 1)⟩,⟨Z1165,(R (R Z4666 u48 48) u126 126),Z1165,Z1165⟩,⟨Z2216,(R (R (R Z5325 u90 90) u91 91) u126 126),Z2216,Z2216⟩,⟨Z2895,Z6190,Z2895,Z2895⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4063 u15 15) u91 91),(R Z7226 u64 64),(R Z436 u74 74)⟩,⟨(R Z1472 u30 30),(R (R Z4949 u15 15) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2376,(R Z5482 u91 91),Z2376,Z2376⟩,⟨(R u121 Z3036 121),Z6442,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z740,Z4230,(R Z7422 u64 64),Z740⟩,⟨Z1805,(R Z5055 u15 15),Z1805,Z1805⟩,⟨Z2560,(R Z5673 u48 48),Z2560,Z2560⟩,⟨(R Z3311 u126 126),(R Z6736 u74 74),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,Z6944,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),Z4484,Z7667,(R u4 Z987 4)⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z5226 u93 93),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u117 Z2745 117),Z5974,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z251,Z3827,(R Z7109 u74 74),Z251⟩,⟨Z1195,(R Z4701 u126 126),Z1195,Z1195⟩,⟨Z2241,(R Z5394 u90 90),Z2241,Z2241⟩,⟨(R u57 Z2918 57),Z6262,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4101 u15 15),Z7269,(R Z545 u91 91)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R (R Z4972 u15 15) u48 48) u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2431,(R (R Z5501 u91 91) u126 126),Z2431,Z2431⟩,⟨Z3099,Z6510,Z3099,Z3099⟩⟩,⟨⟨Z756,(R Z4278 u90 90),Z7461,Z756⟩,⟨(R u68 Z1853 68),(R (R Z5083 u86 86) u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,(R Z5707 u126 126),Z2613,Z2613⟩,⟨Z3372,Z6777,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,Z6990,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z4590,(R Z7717 u64 64),(R u53 Z1032 53)⟩,⟨Z2083,Z5286,Z2083,Z2083⟩,⟨(R u53 Z2762 53),Z6046,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,Z3866,(R (R Z7151 u64 64) u74 74),Z334⟩,⟨(R u57 Z1242 57),(R Z4731 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2280 106),(R Z5411 u90 90),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z2938 121),Z6322,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4130 u86 86) u91 91),Z7314,(R u68 Z590 68)⟩,⟨(R u96 Z1651 96),(R (R Z5022 u15 15) u48 48),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2450,(R Z5531 u93 93),Z2450,Z2450⟩,⟨(R Z3183 u30 30),Z6618,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4322 u91 91),Z7506,(R u96 (R u78 Z798 78) 96)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R (R Z5108 u48 48) u86 86) u93 93),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2672,(R Z5820 u48 48),Z2672,Z2672⟩,⟨Z3418,Z6803,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,(R Z7044 u74 74),(R u68 Z163 68)⟩,⟨Z1135,Z4634,Z7801,Z1135⟩,⟨(R u106 Z2183 106),Z5303,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u117 Z2836 117),(R Z6122 u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3914 u91 91),Z7190,(R u68 Z372 68)⟩,⟨Z1367,(R Z4928 u15 15),Z1367,Z1367⟩,⟨Z2320,(R Z5445 u91 91),Z2320,Z2320⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6370,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4184 u86 86) u126 126),(R Z7394 u64 64),(R u78 Z682 78)⟩,⟨(R u106 Z1746 106),(R (R Z5039 u15 15) u48 48),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2500,(R (R Z5569 u48 48) u93 93),Z2500,Z2500⟩,⟨Z3257,Z6678,Z3257,Z3257⟩⟩,⟨⟨Z882,(R (R Z4363 u91 91) u126 126),(R Z7556 u64 64),Z882⟩,⟨Z1962,(R (R (R Z5176 u48 48) u86 86) u126 126),Z1962,Z1962⟩,⟨Z2701,(R (R Z5841 u48 48) u126 126),Z2701,Z2701⟩,⟨Z3475,Z6860,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z6906,(R u65 Z21 65)⟩,⟨Z966,(R Z4410 u93 93),Z7635,Z966⟩,⟨(R u103 Z2024 103),(R (R Z5206 u90 90) u126 126),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2729 53),Z5867,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3792,(R Z7082 u74 74),(R u65 Z206 65)⟩,⟨Z1172,(R Z4672 u48 48),Z1172,Z1172⟩,⟨Z2222,(R (R (R Z5333 u48 48) u90 90) u93 93),Z2222,Z2222⟩,⟨Z2903,Z6214,Z2903,Z2903⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4076 u15 15),Z7232,(R (R Z466 u14 14) u42 42)⟩,⟨Z1566,(R (R Z4954 u15 15) u91 91),Z1566,Z1566⟩,⟨(R u78 Z2383 78),(R (R Z5488 u48 48) u91 91),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3072,Z6450,Z3072,Z3072⟩⟩,⟨⟨Z744,Z4238,Z7428,Z744⟩,⟨(R u4 Z1822 4),(R Z5065 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,Z5686,Z2582,Z2582⟩,⟨Z3323,(R Z6746 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,Z6956,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z4490,Z7675,(R u68 Z1002 68)⟩,⟨(R u103 Z2059 103),(R Z5230 u93 93),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2750 117),Z5994,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3832,(R (R Z7117 u64 64) u74 74),(R u78 Z269 78)⟩,⟨(R Z1207 u32 32),(R Z4714 u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z5398 u48 48) u90 90),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z2926 57),Z6277,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4110 u15 15),(R Z7277 u64 64),(R u4 Z554 4)⟩,⟨(R u96 Z1639 96),(R (R Z4976 u15 15) u93 93),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u103 Z2435 103),(R Z5505 u91 91),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3103,(R Z6530 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4288 u48 48) u90 90),Z7468,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u68 Z1860 68),(R (R (R Z5088 u86 86) u91 91) u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2637,(R Z5799 u48 48),Z2637,Z2637⟩,⟨Z3378,Z6781,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3651,(R Z7015 u64 64),(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),Z4598,(R Z7729 u64 64),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5291,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2785 117),Z6070,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3875,(R (R Z7162 u64 64) u74 74),(R u4 Z341 4)⟩,⟨(R Z1310 u30 30),(R (R (R Z4906 u15 15) u86 86) u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2285,(R Z5416 u90 90),Z2285,Z2285⟩,⟨(R u121 Z2942 121),Z6334,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z618,(R Z4154 u86 86),Z7341,Z618⟩,⟨(R u1 Z1672 1),(R Z5026 u15 15),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2486,(R Z5556 u93 93),Z2486,Z2486⟩,⟨(R Z3232 u64 64),Z6630,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4338 u91 91),Z7516,(R u96 Z804 96)⟩,⟨Z1931,(R (R (R Z5113 u86 86) u93 93) u126 126),Z1931,Z1931⟩,⟨Z2678,Z5825,Z2678,Z2678⟩,⟨Z3425,Z6820,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,(R Z7051 u74 74),(R u68 Z167 68)⟩,⟨Z1146,(R Z4642 u126 126),(R Z7817 u64 64),Z1146⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5307,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6142 u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3950,Z7196,(R u68 Z379 68)⟩,⟨Z1409,(R Z4932 u15 15),Z1409,Z1409⟩,⟨Z2336,(R Z5449 u91 91),Z2336,Z2336⟩,⟨(R u57 Z3001 57),Z6390,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4196 u91 91),Z7400,(R u94 (R u78 Z692 78) 94)⟩,⟨Z1761,(R Z5043 u15 15),Z1761,Z1761⟩,⟨Z2504,(R Z5573 u93 93),Z2504,Z2504⟩,⟨Z3261,(R Z6698 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z890,(R Z4367 u91 91),(R Z7565 u64 64),Z890⟩,⟨Z1968,(R Z5180 u86 86),Z1968,Z1968⟩,⟨Z2706,(R (R Z5845 u48 48) u126 126),Z2706,Z2706⟩,⟨Z3495,Z6872,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3527,(R Z6884 u74 74),(R u1 Z8 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4388 u93 93),Z7582,(R (R Z916 u86 86) u90 90)⟩,⟨Z1974,(R Z5186 u86 86),Z1974,Z1974⟩,⟨Z2714,(R (R Z5850 u48 48) u126 126),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z172 68),Z3756,(R (R Z7067 u64 64) u74 74),(R u68 Z172 68)⟩,⟨Z1153,(R Z4650 u48 48),(R Z7839 u64 64),Z1153⟩,⟨Z2196,(R Z5312 u126 126),Z2196,Z2196⟩,⟨Z2878,(R (R Z6166 u64 64) u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z396 1),(R Z4054 u15 15),Z7204,(R u1 Z396 1)⟩,⟨(R u96 Z1438 96),(R (R (R Z4937 u15 15) u90 90) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2347,(R (R Z5474 u48 48) u91 91),Z2347,Z2347⟩,⟨(R u57 Z3012 57),Z6406,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z733,Z4208,(R Z7410 u64 64),Z733⟩,⟨Z1789,(R Z5048 u15 15),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5580 u93 93),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3298,Z6716,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R Z6931 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R (R Z4416 u93 93) u126 126),(R Z7659 u64 64),(R u4 Z973 4)⟩,⟨(R u103 Z2029 103),(R (R Z5215 u48 48) u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2738 117),(R Z5872 u126 126),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3803,(R Z7093 u74 74),(R u65 Z214 65)⟩,⟨Z1180,Z4682,Z1180,Z1180⟩,⟨Z2233,(R (R Z5339 u90 90) u93 93),Z2233,Z2233⟩,⟨Z2908,Z6234,Z2908,Z2908⟩⟩,⟨⟨(R Z518 u15 15),(R Z4091 u15 15),Z7242,(R Z518 u15 15)⟩,⟨(R u96 Z1587 96),(R (R Z4961 u15 15) u91 91),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2401,(R (R Z5493 u48 48) u91 91),Z2401,Z2401⟩,⟨Z3088,Z6482,Z3088,Z3088⟩⟩,⟨⟨Z749,(R Z4247 u126 126),Z7438,Z749⟩,⟨(R u4 Z1833 4),(R (R Z5071 u86 86) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,(R Z5692 u48 48),Z2602,Z2602⟩,⟨Z3341,Z6753,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z6970 u64 64),Z88⟩,⟨(R u68 Z1012 68),Z4502,(R Z7686 u64 64),(R u68 Z1012 68)⟩,⟨(R u103 Z2066 103),(R Z5251 u48 48),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2755 53),Z6018,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3841,(R Z7141 u74 74),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1217 96),Z4720,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2271 106),(R Z5403 u90 90),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2931 121),(R Z6292 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4118 u15 15),(R Z7291 u64 64),(R u4 Z563 4)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z4995 u15 15) u48 48),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2440,(R Z5524 u93 93),Z2440,Z2440⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6597 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z4302 u90 90),(R Z7478 u64 64),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u53 Z1879 53),(R (R Z5096 u86 86) u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2662,Z5813,Z2662,Z2662⟩,⟨Z3386,Z6787,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3696,(R Z7033 u64 64),(R u4 Z156 4)⟩,⟨(R Z1098 u30 30),(R Z4616 u126 126),(R Z7781 u64 64),(R Z1098 u30 30)⟩,⟨(R u121 Z2123 121),(R (R Z5296 u48 48) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2810 53),(R Z6098 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3880,Z7174,(R u4 Z352 4)⟩,⟨Z1347,(R (R Z4915 u15 15) u86 86),Z1347,Z1347⟩,⟨Z2302,(R (R (R Z5424 u48 48) u91 91) u93 93),Z2302,Z2302⟩,⟨(R u57 Z2947 57),(R Z6346 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4169 u86 86),Z7368,(R u78 Z626 78)⟩,⟨Z1712,(R Z5032 u15 15),Z1712,Z1712⟩,⟨Z2491,(R Z5562 u93 93),Z2491,Z2491⟩,⟨Z3242,(R Z6652 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z845 65),(R Z4346 u91 91),Z7537,(R u65 Z845 65)⟩,⟨Z1942,(R Z5164 u86 86),Z1942,Z1942⟩,⟨Z2690,Z5834,Z2690,Z2690⟩,⟨Z3443,(R Z6828 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R Z6895 u74 74),(R u1 Z12 1)⟩,⟨Z938,(R (R Z4396 u48 48) u93 93),(R Z7604 u64 64),Z938⟩,⟨(R u103 Z2008 103),(R (R Z5190 u86 86) u126 126),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2718,Z5854,Z2718,Z2718⟩⟩,⟨⟨(R u1 Z176 1),Z3778,(R Z7071 u74 74),(R u1 Z176 1)⟩,⟨Z1160,(R Z4656 u48 48),(R Z7851 u64 64),Z1160⟩,⟨Z2207,(R (R Z5321 u90 90) u91 91),Z2207,Z2207⟩,⟨(R Z2884 u64 64),Z6178,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4060 u15 15) u90 90),Z7213,(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R (R Z4944 u15 15) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R Z5479 u91 91) u126 126),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R u121 Z3026 121),Z6426,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z737,Z4224,Z7416,Z737⟩,⟨Z1799,(R (R Z5052 u15 15) u126 126),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5584 u93 93) u126 126),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u96 Z3308 96),(R Z6732 u74 74),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,Z6935,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z4478,Z7664,(R u4 Z982 4)⟩,⟨(R (R Z2051 u39 39) u48 48),(R (R Z5220 u91 91) u126 126),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u117 Z2742 117),Z5962,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z3809,(R Z7105 u74 74),Z228⟩,⟨Z1186,Z4692,Z1186,Z1186⟩,⟨Z2238,(R (R Z5361 u90 90) u126 126),Z2238,Z2238⟩,⟨(R u57 Z2914 57),Z6249,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z541,(R (R Z4095 u15 15) u48 48),Z7259,Z541⟩,⟨(R (R Z1605 u91 91) u93 93),(R (R Z4967 u15 15) u93 93),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u48 48),(R (R Z5497 u91 91) u126 126),(R (R (R Z2426 u15 15) u39 39) u48 48),(R (R (R Z2426 u15 15) u39 39) u48 48)⟩,⟨Z3096,Z6498,Z3096,Z3096⟩⟩,⟨⟨Z753,(R (R Z4254 u90 90) u91 91),Z7455,Z753⟩,⟨(R u4 Z1838 4),(R (R Z5080 u86 86) u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2609,Z5704,Z2609,Z2609⟩,⟨Z3355,Z6764,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3637,Z6980,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,Z4510,Z7706,Z1018⟩,⟨Z2073,(R Z5283 u126 126),Z2073,Z2073⟩,⟨(R u53 Z2759 53),(R Z6030 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u103 Z322 103),Z3860,(R Z7146 u74 74),(R u103 Z322 103)⟩,⟨(R Z1231 u86 86),Z4728,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2275,(R Z5408 u90 90),Z2275,Z2275⟩,⟨(R u121 Z2935 121),Z6306,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4126 u86 86) u90 90),Z7301,(R u68 Z580 68)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R (R Z5000 u15 15) u126 126),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u103 Z2445 103),(R Z5528 u93 93),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6606,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u96 Z794 96),(R Z4310 u90 90),Z7494,(R u96 Z794 96)⟩,⟨(R u117 Z1907 117),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2667,(R Z5817 u48 48),Z2667,Z2667⟩,⟨Z3413,Z6793,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3726,(R Z7038 u74 74),(R u68 Z160 68)⟩,⟨Z1130,Z4626,Z7791,Z1130⟩,⟨(R u106 Z2173 106),Z5300,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2833 117),(R Z6110 u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3884,(R Z7187 u64 64),(R u68 Z366 68)⟩,⟨Z1363,(R (R Z4922 u15 15) u91 91),Z1363,Z1363⟩,⟨Z2316,(R (R Z5428 u91 91) u93 93),Z2316,Z2316⟩,⟨(R u57 Z2953 57),Z6354,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4178 u86 86),(R Z7382 u64 64),(R Z651 u93 93)⟩,⟨(R Z1736 u42 42),(R (R Z5036 u15 15) u48 48),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2497,(R (R Z5566 u48 48) u93 93),Z2497,Z2497⟩,⟨Z3246,Z6666,Z3246,Z3246⟩⟩,⟨⟨Z859,(R Z4358 u91 91),Z7544,Z859⟩,⟨Z1954,(R (R Z5173 u48 48) u86 86),Z1954,Z1954⟩,⟨Z2694,(R Z5838 u48 48),Z2694,Z2694⟩,⟨Z3470,Z6850,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,Z6903,(R u1 Z16 1)⟩,⟨Z944,(R Z4404 u93 93),(R Z7622 u64 64),Z944⟩,⟨(R u103 Z2016 103),(R Z5200 u90 90),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2725 53),(R Z5862 u126 126),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3786,(R Z7079 u74 74),(R u1 Z192 1)⟩,⟨Z1166,(R (R Z4668 u48 48) u126 126),Z1166,Z1166⟩,⟨Z2219,(R (R Z5326 u90 90) u91 91),Z2219,Z2219⟩,⟨Z2898,Z6202,Z2898,Z2898⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4064 u15 15) u91 91),Z7227,(R (R Z462 u14 14) u42 42)⟩,⟨Z1473,(R (R (R Z4950 u15 15) u90 90) u126 126),Z1473,Z1473⟩,⟨(R u78 Z2378 78),(R Z5484 u91 91),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3037 121),(R Z6445 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z741,Z4232,Z7423,Z741⟩,⟨(R u103 Z1808 103),(R (R Z5056 u15 15) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2576,Z5675,Z2576,Z2576⟩,⟨Z3317,(R Z6740 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z6945 u64 64),Z35⟩,⟨(R u4 Z989 4),(R Z4486 u48 48),Z7671,(R u4 Z989 4)⟩,⟨(R Z2056 u48 48),(R Z5227 u93 93),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2747 117),Z5978,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3828,(R Z7110 u74 74),(R Z253 u14 14)⟩,⟨Z1198,(R Z4702 u126 126),Z1198,Z1198⟩,⟨Z2242,(R (R Z5395 u90 90) u126 126),Z2242,Z2242⟩,⟨(R u57 Z2920 57),Z6266,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R Z4104 u15 15),Z7270,Z546⟩,⟨(R u96 (R u94 Z1636 94) 96),(R (R Z4973 u15 15) u93 93),(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,⟨(R u103 Z2432 103),(R Z5502 u91 91),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3100,Z6514,Z3100,Z3100⟩⟩,⟨⟨Z757,(R Z4282 u90 90),Z7462,Z757⟩,⟨(R u68 Z1854 68),(R (R Z5084 u86 86) u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,(R Z5796 u48 48),Z2623,Z2623⟩,⟨Z3373,(R Z6778 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3645,(R Z6991 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),Z4592,Z7721,(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),Z5288,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2763 53),Z6050,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3868,(R Z7156 u74 74),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R Z4732 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2281 106),(R Z5412 u90 90),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2939 121),Z6326,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4131 u86 86) u91 91),Z7321,(R u68 Z592 68)⟩,⟨(R u96 Z1652 96),(R Z5023 u15 15),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2481,(R (R Z5552 u48 48) u93 93),Z2481,Z2481⟩,⟨Z3211,Z6622,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z799 78),(R Z4324 u91 91),Z7510,(R u78 Z799 78)⟩,⟨Z1924,(R (R Z5109 u86 86) u93 93),Z1924,Z1924⟩,⟨Z2673,(R (R Z5821 u48 48) u126 126),Z2673,Z2673⟩,⟨Z3420,Z6804,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,(R Z7046 u74 74),(R u68 Z164 68)⟩,⟨Z1137,Z4636,(R Z7802 u64 64),Z1137⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5304,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u117 Z2843 117),(R Z6126 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3915 u91 91),Z7191,(R u68 Z373 68)⟩,⟨Z1394,(R Z4929 u15 15),Z1394,Z1394⟩,⟨Z2321,(R Z5446 u91 91),Z2321,Z2321⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6374,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4186 u86 86),(R Z7397 u64 64),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u106 Z1749 106),(R (R (R Z5040 u15 15) u48 48) u126 126),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2501,(R (R (R Z5570 u48 48) u93 93) u126 126),Z2501,Z2501⟩,⟨Z3258,Z6682,Z3258,Z3258⟩⟩,⟨⟨Z885,(R (R Z4364 u91 91) u126 126),Z7561,Z885⟩,⟨Z1963,(R (R Z5177 u48 48) u86 86),Z1963,Z1963⟩,⟨Z2703,(R Z5842 u48 48),Z2703,Z2703⟩,⟨Z3489,(R Z6862 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,Z6910,(R u65 Z22 65)⟩,⟨(R Z967 u91 91),(R Z4412 u93 93),Z7637,(R Z967 u91 91)⟩,⟨(R u103 Z2025 103),(R Z5207 u90 90),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2731 53),(R Z5868 u126 126),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3794,(R Z7083 u74 74),(R u65 Z207 65)⟩,⟨Z1176,Z4673,Z1176,Z1176⟩,⟨Z2223,(R (R Z5335 u90 90) u93 93),Z2223,Z2223⟩,⟨Z2904,Z6222,Z2904,Z2904⟩⟩,⟨⟨Z493,(R Z4085 u15 15),Z7234,Z493⟩,⟨Z1568,(R (R Z4957 u15 15) u91 91),Z1568,Z1568⟩,⟨(R u106 Z2385 106),(R (R Z5489 u48 48) u91 91),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3073 u64 64),Z6458,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z745,Z4240,Z7430,Z745⟩,⟨(R u4 Z1825 4),(R (R Z5066 u48 48) u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2585,(R Z5688 u48 48),Z2585,Z2585⟩,⟨Z3327,(R (R Z6747 u64 64) u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,Z6957,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z4491,Z7676,(R u68 Z1004 68)⟩,⟨(R u103 Z2060 103),(R Z5231 u93 93),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2751 117),Z5998,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3833,(R Z7122 u74 74),(R Z277 u86 86)⟩,⟨(R Z1208 u32 32),(R Z4716 u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2266 u42 42),(R (R Z5399 u48 48) u90 90),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2927 57),Z6282,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4112 u15 15),Z7281,(R u4 Z555 4)⟩,⟨(R u96 Z1640 96),(R (R (R Z4977 u15 15) u93 93) u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u103 Z2436 103),(R (R Z5506 u91 91) u126 126),(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨Z3104,(R Z6532 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4290 u90 90),Z7472,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1862 68),(R (R Z5090 u86 86) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,(R (R Z5800 u48 48) u126 126),Z2649,Z2649⟩,⟨Z3380,Z6782,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3675,(R Z7021 u64 64),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),Z4606,Z7730,(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5292 u48 48),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z2805 u86 86) u126 126),Z6074,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u4 Z345 4),Z3876,(R (R Z7169 u64 64) u74 74),(R u4 Z345 4)⟩,⟨(R Z1311 u30 30),(R (R Z4909 u15 15) u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2287,(R (R Z5417 u90 90) u126 126),Z2287,Z2287⟩,⟨(R u121 Z2943 121),Z6337,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z619,(R Z4158 u86 86),(R Z7342 u64 64),Z619⟩,⟨(R u65 Z1689 65),(R (R Z5027 u15 15) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R (R Z5557 u93 93) u126 126),Z2487,Z2487⟩,⟨(R Z3233 u64 64),Z6634,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4340 u91 91),Z7518,(R u1 Z814 1)⟩,⟨Z1933,(R (R Z5114 u86 86) u93 93),Z1933,Z1933⟩,⟨Z2679,Z5827,Z2679,Z2679⟩,⟨Z3427,Z6821,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3741,(R (R Z7052 u64 64) u74 74),(R u68 Z168 68)⟩,⟨Z1148,(R Z4644 u126 126),Z7821,Z1148⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z5308 u126 126),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u117 Z2847 117),(R Z6146 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z384,Z3954,Z7197,Z384⟩,⟨(R Z1415 u32 32),(R Z4933 u15 15),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2342,(R Z5450 u91 91),Z2342,Z2342⟩,⟨(R u57 Z3002 57),Z6394,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4197 u93 93),Z7402,(R u94 (R u78 Z694 78) 94)⟩,⟨Z1765,(R Z5044 u15 15),Z1765,Z1765⟩,⟨Z2505,(R Z5576 u93 93),Z2505,Z2505⟩,⟨Z3263,(R Z6700 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4368 u91 91),(R Z7566 u64 64),(R (R Z911 u86 86) u90 90)⟩,⟨Z1969,(R (R Z5181 u86 86) u126 126),Z1969,Z1969⟩,⟨Z2707,(R Z5846 u48 48),Z2707,Z2707⟩,⟨Z3498,(R Z6873 u64 64),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32132 ok32132)
