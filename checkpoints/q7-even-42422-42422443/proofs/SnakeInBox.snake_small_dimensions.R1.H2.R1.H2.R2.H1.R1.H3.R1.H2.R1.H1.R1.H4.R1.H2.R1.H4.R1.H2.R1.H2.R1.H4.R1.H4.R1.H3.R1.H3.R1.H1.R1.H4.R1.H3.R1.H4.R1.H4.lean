import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s23088 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95663551791109) (lf 90117) (lf 90117)) (node (lf 855771900802187414) (lf 6862999539014284247086) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1459205866317692932) (lf 5903624714399380570126) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 7449927727)) (node (node (lf 1138699) (lf 126451354222597) (lf 1138699) (lf 1138699)) (node (lf 15637881001) (lf 918836584605384762) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114897932) (lf 7305757412386998288406) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3514795)) (node (node (lf 14027202705) (lf 113258019799068) (lf 14027202705) (lf 14027202705)) (node (lf 11879686313) (lf 1035945570361720918) (lf 11879686313) (lf 11879686313)) (node (lf 120960373522580) (lf 7674728343549600366652) (lf 120960373522580) (lf 120960373522580)) (lf 3522875)) (node (node (lf 50031738707987) (lf 927828392979054622) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399583387) (lf 846767996055027750) (lf 103916399583387) (lf 103916399583387)) (lf 843875) (lf 3408249))) (node (node (node (lf 1597579) (lf 1035930177802911802) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 927837189206294574) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 7010483402019495477262) (lf 127007486173379) (lf 127007486173379)) (lf 974931)) (node (node (lf 42333143932939) (lf 837756396002066460) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417261) (lf 102263037837370) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 8117315074638915878938) (lf 5302214727) (lf 5302214727)) (lf 3195157)) (node (node (lf 1220629) (lf 8456634396) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 8456699994) (lf 31339638579237) (lf 31339638579237)) (lf 1108004270019068102) (lf 3293511)) (node (node (lf 33537051025429) (lf 1035914784170360862) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 1130524465500487742) (lf 68723570745373) (lf 68723570745373)) (lf 1108016365787996358) (lf 3441023))) (node (node (node (lf 581639) (lf 963883579015348302) (lf 581639) (lf 581639)) (node (lf 10846892702916925472774) (lf 95665834098734) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 8117261028144852451348) (lf 7047159881) (lf 7047159881)) (lf 8523817079)) (node (node (lf 81604190059559036492267526) (lf 1035922479140667420) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707655931444491223180) (lf 1035940071327088716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540187664) (lf 8117459189826991996954) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195173)) (node (node (lf 14429659287) (lf 783713202621235230) (lf 14429659287) (lf 14429659287)) (node (lf 12416508055) (lf 1130524462279262222) (lf 12416508055) (lf 12416508055)) (lf 6107586635) (lf 3359067)) (node (node (lf 85837127663781805736280076) (lf 810742496966901804) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 5682272791614206427148) (lf 12819325087) (lf 12819325087)) (lf 909355) (lf 8455946247))) (node (node (node (lf 79791760605869320014184452) (lf 117656670666838) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046766631) (lf 8486466143189543338036) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 7674692292762348781588) (lf 6107521035) (lf 6107521035)) (lf 1007675)) (node (node (lf 5435957263) (lf 963872580610506780) (lf 5435957263) (lf 5435957263)) (node (lf 105015105872015) (lf 1035941170838716494) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 7674692299359418548256) (lf 1728659) (lf 1728659)) (lf 3178801)) (node (node (lf 10268893333) (lf 837756398149779486) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119897) (lf 1130506870898262042) (lf 66524279119897) (lf 66524279119897)) (lf 8523538511) (lf 3342697)) (node (node (lf 34636696870927) (lf 8486466138791496826924) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 7010483400919983849484) (lf 1548465) (lf 1548465)) (lf 1941613) (lf 86869740339205)))) (node (node (node (node (lf 155659) (lf 95666438111278) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 810743598760230958) (lf 1318945) (lf 1318945)) (node (lf 13758963909) (lf 5682272792713718054926) (lf 13758963909) (lf 13758963909)) (lf 16040911055)) (node (node (lf 9597722763) (lf 8456634373) (lf 9597722763) (lf 9597722763)) (node (lf 3959791659) (lf 8486430117691059191866) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 8117423158830949711894) (lf 121509793800333) (lf 121509793800333)) (lf 3227913)) (node (node (lf 1812111379) (lf 117655261069340) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 117656200806486) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 8117540273311982485564) (lf 48934106587207) (lf 48934106587207)) (lf 3277119)) (node (node (lf 102815008776331) (lf 963857189192777758) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 846777891659677752) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15637979301) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 102263507894330) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 963865985822670894) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 8117414147233648443406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 679987)) (node (node (lf 42334217805837) (lf 86867458637852) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 102263038083130) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 6936804518712649908250) (lf 131405666967695) (lf 131405666967695)) (lf 3162391)) (node (node (lf 10182836931263069331460) (lf 6641602572536254922782) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103915996995733) (lf 126452293927014) (lf 103915996995733) (lf 103915996995733)) (lf 1108003719927611542) (lf 3539277)) (node (node (lf 51131384569883) (lf 86869741076510) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685058221) (lf 8117206980551277395980) (lf 12685058221) (lf 12685058221)) (lf 66528037642343) (lf 86870478536732))) (node (node (node (lf 1630343) (lf 113258154016773) (lf 1630343) (lf 1630343)) (node (lf 11342766243) (lf 7896044232040197341236) (lf 11342766243) (lf 11342766243)) (node (lf 15638012103) (lf 6936696429023057936404) (lf 15638012103) (lf 15638012103)) (lf 8523800663)) (node (node (lf 113810124955787) (lf 963865983540641820) (lf 113810124955787) (lf 113810124955787)) (node (lf 1433647) (lf 112158642487372) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 6493992592248802672672) (lf 14027448521) (lf 14027448521)) (lf 3162407)) (node (node (lf 7895918115861830975622) (lf 783713204902936606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12013854871) (lf 1130517865612050452) (lf 12013854871) (lf 12013854871)) (lf 68725718605901) (lf 3490139)) (node (node (lf 18144022454287) (lf 837764094731173932) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325103) (lf 5903651734897633214476) (lf 12819325103) (lf 12819325103)) (lf 109412288176133264657432618) (lf 927828393717252126))) (node (node (node (lf 1646727) (lf 117656200593415) (lf 1646727) (lf 1646727)) (node (lf 3825606697) (lf 963869284760207412) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 8117423157731438084116) (lf 13893198019) (lf 13893198019)) (lf 14020088513050675216444)) (node (node (lf 3288604689) (lf 102263037575196) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 113258154115150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564352197) (lf 8117423164328507850784) (lf 14564352197) (lf 14564352197)) (lf 3424565)) (node (node (lf 10805780629) (lf 837756400431480862) (lf 10805780629) (lf 10805780629)) (node (lf 1515689) (lf 1130524463084568602) (lf 1515689) (lf 1515689)) (lf 1576329144584224798) (lf 3539307)) (node (node (lf 2080563215) (lf 963864886713696300) (lf 2080563215) (lf 2080563215)) (node (lf 1515681) (lf 8560009903114404757516) (lf 1515681) (lf 1515681)) (lf 8389501005) (lf 86870345105438)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964972716084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297054836638056464) (lf 7896044228741662457902) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 56630687899719) (lf 8117243010447808053262) (lf 56630687899719) (lf 56630687899719)) (lf 13577312605488510992464)) (node (node (lf 10403045515) (lf 8926494840) (lf 10403045515) (lf 10403045515)) (node (lf 3959775243) (lf 963872582355566650) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898132620) (lf 6936696432321592819738) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3195149)) (node (node (lf 12013707411) (lf 126450683035676) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 126451354222682) (lf 12550840499) (lf 12550840499)) (lf 48934106488855) (lf 3195205)) (node (node (lf 102265185853578) (lf 1035914782559649822) (lf 102265185853578) (lf 102265185853578)) (node (lf 33539064504349) (lf 882808887701962812) (lf 33539064504349) (lf 33539064504349)) (lf 15839297700) (lf 3416479))) (node (node (node (lf 565253) (lf 1035940071326973957) (lf 565253) (lf 565253)) (node (lf 10773132750418941878276) (lf 95665028546606) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 5436416071) (lf 8117243013746342936596) (lf 5436416071) (lf 5436416071)) (lf 2023603)) (node (node (lf 112711552868493) (lf 86869740339228) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 927853681746493516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071971074416623758) (lf 7674692296060883664922) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3293463)) (node (node (lf 1237015) (lf 774706004842872862) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 138001326563388) (lf 103915996881045) (lf 103915996881045)) (lf 1549287205854838808) (lf 3260753)) (node (node (lf 33537319477261) (lf 6862972516317008347180) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216705583) (lf 6493920523659648335884) (lf 69823216705583) (lf 69823216705583)) (lf 13282196222757367775272) (lf 117656670355484))) (node (node (node (lf 335877) (lf 117653784674309) (lf 335877) (lf 335877)) (node (lf 127005338427555) (lf 837768495193604148) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 8117288049742616723476) (lf 14564335817) (lf 14564335817)) (lf 2023639)) (node (node (lf 7600770206283894702214) (lf 837768490630152220) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 112158642733132) (lf 34637904994319) (lf 34637904994319)) (node (lf 941365585509941392) (lf 6936768493214165762080) (lf 941365585509941392) (lf 941365585509941392)) (lf 3309863)) (node (node (lf 3825410071) (lf 7896017198347805163550) (lf 3825410071) (lf 3825410071)) (node (lf 855785096216887446) (lf 846759199962005526) (lf 855785096216887446) (lf 855785096216887446)) (lf 1567303803656044572) (lf 3318163)) (node (node (lf 34636831121431) (lf 918828890037256236) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564861) (lf 7010456379322219577356) (lf 1564861) (lf 1564861)) (lf 1941675) (lf 963857190736281630))) (node (node (node (lf 1646725) (lf 8926396506) (lf 1646725) (lf 1646725)) (node (lf 11879653543) (lf 98964368736308) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 7010456384819777716246) (lf 44535388921869) (lf 44535388921869)) (lf 14093884496544902529086)) (node (node (lf 10805715087) (lf 112158239719452) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688749) (lf 113258154393678) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 8117540257918819696672) (lf 14161584277) (lf 14161584277)) (lf 3277113)) (node (node (lf 14563942553) (lf 918821192918990878) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399019) (lf 1130506871300915232) (lf 34638710399019) (lf 34638710399019)) (lf 1810641) (lf 3441009)) (node (node (lf 88521357615247) (lf 94566322225196) (lf 88521357615247) (lf 88521357615247)) (node (lf 4765294659) (lf 8117360102938608271372) (lf 4765294659) (lf 4765294659)) (lf 1941677) (lf 94566926204972)))) (node (node (node (node (lf 1138823) (lf 98964973010996) (lf 1138823) (lf 1138823)) (node (lf 1319071) (lf 837765196524503086) (lf 1319071) (lf 1319071)) (node (lf 98531217821732469624815622) (lf 7010456380421731205134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 958563)) (node (node (lf 13624369291) (lf 8926511228) (lf 13624369291) (lf 13624369291)) (node (lf 12550791339) (lf 1035930175722438714) (lf 12550791339) (lf 12550791339)) (node (lf 44535523139655) (lf 7969714100451206758426) (lf 44535523139655) (lf 44535523139655)) (lf 3211535)) (node (node (lf 14161207443) (lf 8456454172) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 8053981274) (lf 12550824099) (lf 12550824099)) (lf 135804250415303) (lf 3342661)) (node (node (lf 18143888236557) (lf 86869875048478) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 990895278759051324) (lf 68723570860061) (lf 68723570860061)) (lf 108203214782563297027211302) (lf 3539325))) (node (node (node (lf 1613957) (lf 112158642372615) (lf 1613957) (lf 1613957)) (node (lf 11611218085) (lf 1035923579323858990) (lf 11611218085) (lf 11611218085)) (node (lf 5973286981) (lf 6936669407425293664276) (lf 5973286981) (lf 5973286981)) (lf 137455463973042)) (node (node (lf 918828891447050372) (lf 918828887084204060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460010125) (lf 963882477960216652) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434513) (lf 7231979445490303877146) (lf 62127843434513) (lf 62127843434513)) (lf 3211553)) (node (node (lf 10256777027746147745798) (lf 6641611579735509680158) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 846777897163456660) (lf 1130524462145044492) (lf 846777897163456660) (lf 846777897163456660)) (lf 14564384921) (lf 3227993)) (node (node (lf 51129237020685) (lf 783720901484331052) (lf 51129237020685) (lf 51129237020685)) (node (lf 1432213954964701230) (lf 7674512144379207122956) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 893027) (lf 8321728517))) (node (node (node (lf 598033) (lf 117655797940229) (lf 598033) (lf 598033)) (node (lf 1384489) (lf 927840487338524724) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 8117360107336654782484) (lf 5302231115) (lf 5302231115)) (lf 13872496543863466033208)) (node (node (lf 1187857) (lf 98964099989532) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 963883577471844430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586627) (lf 6936804522011184791584) (lf 6107586627) (lf 6107586627)) (lf 3457325)) (node (node (lf 5972893717) (lf 810734802667208734) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287171734) (lf 1130494776270176282) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 6107619359) (lf 3424615)) (node (node (lf 4228128799) (lf 927836087278747692) (lf 4228128799) (lf 4228128799)) (node (lf 1564849) (lf 8559982881516640485388) (lf 1564849) (lf 1564849)) (lf 2056395) (lf 86870479028254))) (node (node (node (lf 1384601) (lf 8456454149) (lf 1384601) (lf 1384601)) (node (lf 12416524453) (lf 98964503134260) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 7010483406417541988374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3260675)) (node (node (lf 11879456909) (lf 113255738097692) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 117656066408534) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832672917) (lf 7231970450385677025328) (lf 14832672917) (lf 14832672917)) (lf 3391803)) (node (node (lf 32437539397651) (lf 7896134291938117009438) (lf 32437539397651) (lf 32437539397651)) (node (lf 94905178124558541550600218) (lf 990879885596262432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14564335777) (lf 3359091)) (node (node (lf 87421577519247) (lf 94566456623148) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161600707) (lf 8117423153333391573004) (lf 14161600707) (lf 14161600707)) (lf 7584211023) (lf 837765192095219717))))) (node (node (node (node (node (lf 155653) (lf 95666437832750) (lf 155653) (lf 155653)) (node (lf 855771900802187406) (lf 7896017207143898185774) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13758931139) (lf 6936642382528994508814) (lf 13758931139) (lf 13758931139)) (lf 8523735119)) (node (node (lf 1006739467) (lf 126452159528965) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 918836587021303866) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7969840199041750106134) (lf 112713566560397) (lf 112713566560397)) (lf 3383707)) (node (node (lf 7674638256168252850316) (lf 113258154016796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686289) (lf 1035945570495938646) (lf 11879686289) (lf 11879686289)) (node (lf 120960776175764) (lf 7969885255928744820796) (lf 120960776175764) (lf 120960776175764)) (lf 3162431)) (node (node (lf 50031738707979) (lf 927828393113272350) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 846773493613166640) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 811075) (lf 3424633))) (node (node (node (lf 1335443) (lf 1035930177937129530) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 963865983809404974) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 8117288046444081840142) (lf 127008023044291) (lf 127008023044291)) (lf 974899)) (node (node (lf 42334217674763) (lf 918821190502694940) (lf 42334217674763) (lf 42334217674763)) (node (lf 24741897609229) (lf 1035930177333149754) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364581849158054887438) (lf 6936768489915630878746) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 3277077)) (node (node (lf 83417800140907063963435012) (lf 8322482204) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 8456732762) (lf 31339638464533) (lf 31339638464533)) (lf 972895731106496662) (lf 3342663)) (node (node (lf 51129237069845) (lf 86869472575518) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107381) (lf 5460875833932270125068) (lf 12685107381) (lf 12685107381)) (lf 1108016365787996326) (lf 3473791))) (node (node (node (lf 1171591) (lf 113258623877198) (lf 1171591) (lf 1171591)) (node (lf 88859811084653856798556166) (lf 95665968316462) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 8559982885914686996500) (lf 13490512069) (lf 13490512069)) (lf 8121147495)) (node (node (lf 81605370651179753903570950) (lf 94566053412892) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709976289488486540) (lf 112157702963276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226405969936) (lf 8117504225823265783834) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3260709)) (node (node (lf 10671546515) (lf 8486285987109820284958) (lf 10671546515) (lf 10671546515)) (node (lf 16577405095) (lf 720657310883774484) (lf 16577405095) (lf 16577405095)) (lf 6107521051) (lf 3391835)) (node (node (lf 85837127663780156267462668) (lf 810742498443296812) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 5903633720499123699724) (lf 1564847) (lf 1564847)) (lf 811083) (lf 9060728860))) (node (node (node (lf 1187975) (lf 117656066375687) (lf 1187975) (lf 1187975)) (node (lf 3288670245) (lf 963869283820683316) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 7969840197942238478356) (lf 13893214411) (lf 13893214411)) (lf 2056379)) (node (node (lf 2214731789) (lf 102260621656092) (lf 2214731789) (lf 2214731789)) (node (lf 131403384938639) (lf 113257214591054) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 7969840204539308245024) (lf 14430134467) (lf 14430134467)) (lf 3244337)) (node (node (lf 10805780631) (lf 8486340030305348829214) (lf 10805780631) (lf 10805780631)) (node (lf 1405154423310975000) (lf 1130507970409906202) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 5839118367) (lf 3359083)) (node (node (lf 2080595983) (lf 963864885774172204) (lf 2080595983) (lf 2080595983)) (node (lf 1548449) (lf 7674566187574735667212) (lf 1548449) (lf 1548449)) (lf 8389533805) (lf 86869740339207)))) (node (node (node (node (lf 286731) (lf 95665967710213) (lf 286731) (lf 286731)) (node (lf 10625473221738958618640) (lf 810743598894448686) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1679557) (lf 5903633721598635327502) (lf 1679557) (lf 1679557)) (lf 16040911023)) (node (node (lf 10403029131) (lf 8926511216) (lf 10403029131) (lf 10403029131)) (node (lf 3020251147) (lf 927843786276061242) (lf 3020251147) (lf 3020251147)) (node (lf 8707854109071898132676) (lf 6051252716781923729434) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3260681)) (node (node (lf 1812127763) (lf 117655797940252) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 117656066654294) (lf 3557187619) (lf 3557187619)) (node (lf 48934106587159) (lf 8560280145480326545468) (lf 48934106587159) (lf 48934106587159)) (lf 3350935)) (node (node (lf 837756402512576650) (lf 963857189729648670) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 1130507972423172152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15839592644) (lf 3219847))) (node (node (node (lf 106501) (lf 102263037575175) (lf 106501) (lf 106501)) (node (lf 88253503491431971867082756) (lf 963865986091106350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 8117423154432903200782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 111830139851395718072385586)) (node (node (lf 81000833945388945089052676) (lf 1035914782559158300) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 102263038115898) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071971074416656582) (lf 8117396139432208695322) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3211543)) (node (node (lf 12147925139) (lf 6862963501421172195358) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 8456700016) (lf 99517816152213) (lf 99517816152213)) (lf 1777753) (lf 3457359)) (node (node (lf 18143888187405) (lf 86869875294238) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916332548268) (lf 5682263784414951669772) (lf 103916332548268) (lf 103916332548268)) (lf 66528037642313) (lf 94560953008133))) (node (node (node (lf 204807) (lf 113258624172110) (lf 204807) (lf 204807)) (node (lf 11745435815) (lf 837768492777685044) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 7010483405318030360596) (lf 14027399365) (lf 14027399365)) (lf 7986798679)) (node (node (lf 113811198697611) (lf 95663551791132) (lf 113811198697611) (lf 113811198697611)) (node (lf 26941189349415) (lf 1035940072937799756) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448465) (lf 6789140497428692369440) (lf 14027448465) (lf 14027448465)) (lf 3211559)) (node (node (lf 1253401) (lf 783713205037154334) (lf 1253401) (lf 1253401)) (node (lf 12819161239) (lf 1130524462681915412) (lf 12819161239) (lf 12819161239)) (lf 51133398229021) (lf 3539291)) (node (node (lf 34636831121435) (lf 837764096744439852) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819325087) (lf 6493947545257412608012) (lf 12819325087) (lf 12819325087)) (lf 1958125) (lf 963857187447488517))) (node (node (node (lf 1187973) (lf 117656804900950) (lf 1187973) (lf 1187973)) (node (lf 7046832169) (lf 1035926877187555380) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 5903651740395191353366) (lf 13893197963) (lf 13893197963)) (lf 14020088513050138345532)) (node (node (lf 5436088337) (lf 963882476215304220) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 1035941172449427534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352149) (lf 8117450185926272122912) (lf 14564352149) (lf 14564352149)) (lf 3178809)) (node (node (lf 12416393365) (lf 837756400565698590) (lf 12416393365) (lf 12416393365)) (node (lf 1515673) (lf 1130531060154433562) (lf 1515673) (lf 1515673)) (lf 14832836817) (lf 3285391)) (node (node (lf 4228112407) (lf 1035922479141044268) (lf 4228112407) (lf 4228112407)) (node (lf 1450145) (lf 8117306059743079727116) (lf 1450145) (lf 1450145)) (lf 8389500973) (lf 86869874556935)))) (node (node (node (node (lf 1138821) (lf 1035926877187244037) (lf 1138821) (lf 1138821)) (node (lf 1297054836638023696) (lf 837765194242801710) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 56630687948871) (lf 5903651735997144842254) (lf 56630687948871) (lf 56630687948871)) (lf 13577312605488510992432)) (node (node (lf 11476787339) (lf 8456699909) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 963872582892437562) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 7010483408616565243930) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3244301)) (node (node (lf 14161191059) (lf 7516930076) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 126451891093594) (lf 1532083) (lf 1532083)) (lf 5839151175) (lf 3227973)) (node (node (lf 102264984453258) (lf 86868935524382) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 891816086956720188) (lf 68723570860085) (lf 68723570860085)) (lf 1892455) (lf 3441021))) (node (node (node (lf 1155205) (lf 112158239719429) (lf 1155205) (lf 1155205)) (node (lf 99517145063587) (lf 95665565417518) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286983) (lf 5903651739295679725588) (lf 5973286983) (lf 5973286983)) (lf 2056403)) (node (node (lf 774698310208405636) (lf 86869874556956) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059301) (lf 927853681880711244) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071970524325265550) (lf 7969840201240773361690) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3277083)) (node (node (lf 47830836371475) (lf 774706005379743774) (lf 47830836371475) (lf 47830836371475)) (node (lf 846777897163571364) (lf 1130488178260787212) (lf 846777897163571364) (lf 846777897163571364)) (lf 12691900403601495359512) (lf 3342673)) (node (node (lf 51129505521677) (lf 7527055302971760164908) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823216705567) (lf 6789068428839538032652) (lf 69823216705567) (lf 69823216705567)) (lf 15638257833) (lf 8926216220))) (node (node (node (lf 598021) (lf 117656670388310) (lf 598021) (lf 598021)) (node (lf 15503515811) (lf 918833288486420532) (lf 15503515811) (lf 15503515811)) (node (lf 15638077641) (lf 8560009907512451268628) (lf 15638077641) (lf 15638077641)) (lf 66527500640313)) (node (node (lf 7600842263877932630150) (lf 927840484519739420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 112158642765900) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 7010555469509138186272) (lf 1728595) (lf 1728595)) (lf 3326247)) (node (node (lf 5972893719) (lf 810734800385507358) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287270054) (lf 1130507970141470742) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1810637) (lf 3514795)) (node (node (lf 2214846487) (lf 918828890305691692) (lf 2214846487) (lf 2214846487)) (node (lf 12819308721) (lf 7674539165976971395084) (lf 12819308721) (lf 12819308721)) (lf 2056431) (lf 86867458637829))) (node (node (node (lf 1253521) (lf 8053800965) (lf 1253521) (lf 1253521)) (node (lf 12416524455) (lf 98964502954036) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 8117261029244364079126) (lf 42336231399437) (lf 42336231399437)) (lf 3162371)) (node (node (lf 11879456911) (lf 112158508154908) (lf 11879456911) (lf 11879456911)) (node (lf 62125695672361) (lf 1035945568885227606) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832836805) (lf 6936804524210208047140) (lf 14832836805) (lf 14832836805)) (lf 3309881)) (node (node (lf 1269787) (lf 918821193455861790) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 1130507970812559392) (lf 34638710399003) (lf 34638710399003)) (lf 14832771233) (lf 3457393)) (node (node (lf 105014166282395) (lf 94566456442924) (lf 105014166282395) (lf 105014166282395)) (node (lf 5570617411) (lf 8117396131735627300876) (lf 5570617411) (lf 5570617411)) (lf 15906480301) (lf 1035922479140667397)))) (node (node (node (node (lf 1204359) (lf 963872583764852794) (lf 1204359) (lf 1204359)) (node (lf 1319065) (lf 837765196658720814) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 8117261024846317568014) (lf 118211393167559) (lf 118211393167559)) (lf 958547)) (node (node (lf 7453250302387237781643) (lf 8456732679) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 102262098313274) (lf 11745452171) (lf 11745452171)) (node (lf 5436465223) (lf 8117288053041151606810) (lf 5436465223) (lf 5436465223)) (lf 3244303)) (node (node (lf 12013756563) (lf 126452159528988) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8322416730) (lf 12550824083) (lf 12550824083)) (lf 119311441649815) (lf 3162439)) (node (node (lf 33537319477275) (lf 1035914783230836766) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661785629) (lf 1130524465366270012) (lf 33538661785629) (lf 33538661785629)) (lf 131407277777095) (lf 3359103))) (node (node (node (lf 122887) (lf 963883575726948357) (lf 122887) (lf 122887)) (node (lf 12148121765) (lf 1035923580129165358) (lf 12148121765) (lf 12148121765)) (node (lf 7047028805) (lf 7010456383720266088468) (lf 7047028805) (lf 7047028805)) (lf 8389599349)) (node (node (lf 918828891648401540) (lf 927836086473162780) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812884133) (lf 963882478497087564) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843418185) (lf 7674701303260138422298) (lf 62127843418185) (lf 62127843418185)) (lf 3244321)) (node (node (lf 10256777031044749778950) (lf 6862972508620426952734) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416606359) (lf 1130488178395004942) (lf 12416606359) (lf 12416606359)) (lf 1777865) (lf 3277145)) (node (node (lf 51131384569877) (lf 6862999537914772619308) (lf 51131384569877) (lf 51131384569877)) (node (lf 1432213954964701214) (lf 7969660049559096819724) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 893003) (lf 8321728519))) (node (node (node (lf 335897) (lf 117656670634070) (lf 335897) (lf 335897)) (node (lf 2751782949) (lf 927840487606960180) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 6936804515414115024916) (lf 6107537483) (lf 6107537483)) (lf 1024123)) (node (node (lf 1140973581) (lf 98964368424988) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 963883578008715342) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 7969822190140798730272) (lf 6107586579) (lf 6107586579)) (lf 3522861)) (node (node (lf 3825475609) (lf 810734802801426462) (lf 3825475609) (lf 3825475609)) (node (lf 1107989973884518550) (lf 1130500273828397082) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 8523571279) (lf 3457383)) (node (node (lf 17044242358287) (lf 927836089560449068) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 6493974566855176880140) (lf 1564833) (lf 1564833)) (lf 2056363) (lf 1035914782559158277))) (node (node (node (lf 1646745) (lf 8926511194) (lf 1646745) (lf 1646745)) (node (lf 15637749925) (lf 98964368982068) (lf 15637749925) (lf 15637749925)) (node (lf 100344237589254090412032012) (lf 8117288050842128351254) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3293443)) (node (node (lf 14026940557) (lf 1035941170838618140) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 117656200626262) (lf 11879702701) (lf 11879702701)) (node (lf 120960776290500) (lf 8117414165925346115632) (lf 120960776290500) (lf 120960776290500)) (lf 3440955)) (node (node (lf 32437539397643) (lf 927828390697353246) (lf 32437539397643) (lf 32437539397643)) (node (lf 94905178115550791936065562) (lf 1130524463487221792) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1777825) (lf 3424627)) (node (node (lf 105014032031895) (lf 94566322470956) (lf 105014032031895) (lf 105014032031895)) (node (lf 945866985711370435) (lf 8117504218126684389388) (lf 945866985711370435) (lf 945866985711370435)) (lf 7584210991) (lf 963865983540641797))))) (node (node (node (node (node (lf 548869) (lf 95663551791111) (lf 548869) (lf 548869)) (node (lf 855771900802154638) (lf 810743596478529582) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13758931139) (lf 7010429358823966933006) (lf 13758931139) (lf 13758931139)) (lf 8523735087)) (node (node (lf 1812045835) (lf 126452293746693) (lf 1812045835) (lf 1812045835)) (node (lf 3154485291) (lf 7896134307331279798330) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 8117414151631694954518) (lf 114912724033677) (lf 114912724033677)) (lf 3178761)) (node (node (lf 1204243) (lf 117653784674332) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 117655798153302) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 8117459208518689669180) (lf 1761367) (lf 1761367)) (lf 3211583)) (node (node (lf 85231410240267290920763402) (lf 963857187716382750) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029082) (lf 990888681689284656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 811043) (lf 3449251))) (node (node (node (lf 1597587) (lf 102262634921989) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 8486466139891008454702) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 7010555459613533536270) (lf 127008023109831) (lf 127008023109831)) (lf 811091)) (node (node (lf 24740957921293) (lf 927828389891653660) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 102263038017594) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 7969786158045244817434) (lf 114912858300559) (lf 114912858300559)) (lf 3293461)) (node (node (lf 10182728842672787832836) (lf 8456699932) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93091568025198314593337380) (lf 126452293828710) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1108004270019068054) (lf 3375437)) (node (node (lf 33537051025421) (lf 86869741010974) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107373) (lf 5903597691702104670220) (lf 12685107373) (lf 12685107373)) (lf 1108016365720617126) (lf 86863432089605))) (node (node (node (lf 1237127) (lf 113258758094926) (lf 1237127) (lf 1237127)) (node (lf 10847144904496058220550) (lf 95665968349230) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 6493974571253223391252) (lf 14027399367) (lf 14027399367)) (lf 8121147479)) (node (node (lf 113810124972175) (lf 94566321848348) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 112158239834188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448525) (lf 8117540254620284813338) (lf 14027448525) (lf 14027448525)) (lf 3309861)) (node (node (lf 14429642899) (lf 783713204097630238) (lf 14429642899) (lf 14429642899)) (node (lf 16577405079) (lf 1130500273425743892) (lf 16577405079) (lf 16577405079)) (lf 104576584816600607743361050) (lf 3440987)) (node (node (lf 1302559) (lf 810742499248603180) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 7010438364923710062604) (lf 1564831) (lf 1564831)) (lf 811051) (lf 774706006386376734))) (node (node (node (lf 1253511) (lf 117656200593413) (lf 1253511) (lf 1253511)) (node (lf 3825541157) (lf 963869284357554228) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 8117414150532183326740) (lf 13758980291) (lf 13758980291)) (lf 14020088513050675347548)) (node (node (lf 3288473613) (lf 102262634922012) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 113257751461966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 8117414157129253093408) (lf 14430134419) (lf 14430134419)) (lf 3260721)) (node (node (lf 12416393367) (lf 837756399626174494) (lf 12416393367) (lf 12416393367)) (node (lf 1405189058262794264) (lf 1130517866014703642) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 8523538463) (lf 3391851)) (node (node (lf 4228112411) (lf 963864886311043116) (lf 4228112411) (lf 4228112411)) (node (lf 12416589985) (lf 7969714092754625363980) (lf 12416589985) (lf 12416589985)) (lf 7584194637) (lf 86870479306782)))) (node (node (node (node (lf 286739) (lf 95666438127662) (lf 286739) (lf 286739)) (node (lf 10625473221738958618640) (lf 7527109347266800336942) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630279) (lf 6936651389728249266190) (lf 1630279) (lf 1630279)) (lf 16040714415)) (node (node (lf 11476770955) (lf 8456634375) (lf 11476770955) (lf 11476770955)) (node (lf 3959808043) (lf 963872580879171642) (lf 3959808043) (lf 3959808043)) (node (lf 8117504253868195217548) (lf 6493974574551758274586) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3293449)) (node (node (lf 10134659219) (lf 117656066375708) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 117656200872022) (lf 3557187603) (lf 3557187603)) (lf 5973401671) (lf 3547567)) (node (node (lf 86871821664394) (lf 963857189998084126) (lf 86871821664394) (lf 86871821664394)) (node (lf 1548349) (lf 855787289937690684) (lf 1548349) (lf 1548349)) (lf 15839592612) (lf 3375485))) (node (node (node (lf 172037) (lf 963882479369502796) (lf 172037) (lf 172037)) (node (lf 10773096719422698307588) (lf 963865986225324078) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 5903633724897170210836) (lf 1646665) (lf 1646665)) (lf 2056439)) (node (node (lf 81000834017446539126980612) (lf 86868935032860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421184014633310388236) (lf 7896134317226884448332) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 936862535504150670) (lf 7010609509406131847194) (lf 936862535504150670) (lf 936862535504150670)) (lf 3227927)) (node (node (lf 12147957909) (lf 7895981169550786134046) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447573) (lf 8456732784) (lf 103916265447573) (lf 103916265447573)) (lf 66526426882121) (lf 3178833)) (node (node (lf 33537319477269) (lf 86869875327006) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564735) (lf 5903624713299868942348) (lf 1564735) (lf 1564735)) (lf 66528037642281) (lf 102258473926661))) (node (node (node (lf 139269) (lf 113258154016775) (lf 139269) (lf 139269)) (node (lf 15503532199) (lf 837768494790950964) (lf 15503532199) (lf 15503532199)) (node (lf 14564270277) (lf 7674566191972782178324) (lf 14564270277) (lf 14564270277)) (lf 16577781975)) (node (node (lf 113811198828687) (lf 95665565057052) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 112158642667596) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432137) (lf 8117306070738196004896) (lf 14027432137) (lf 14027432137)) (lf 3227943)) (node (node (lf 1677910037) (lf 6862999530218191224862) (lf 1677910037) (lf 1677910037)) (node (lf 16577454231) (lf 1130531059751780372) (lf 16577454231) (lf 16577454231)) (lf 68725718605853) (lf 3342685)) (node (node (lf 2214846491) (lf 837764097012875308) (lf 2214846491) (lf 2214846491)) (node (lf 105015911243935) (lf 6789095450437302304780) (lf 105015911243935) (lf 105015911243935)) (lf 2056429) (lf 963857190602063902))) (node (node (node (lf 1253509) (lf 126450683035653) (lf 1253509) (lf 1253509)) (node (lf 7046897705) (lf 98963563429940) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 6493947550754970746902) (lf 1679437) (lf 1679437)) (lf 114852565098911132447113276)) (node (node (lf 5436219409) (lf 112156226453532) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 113258154295374) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832787653) (lf 8117459193125526880288) (lf 14832787653) (lf 14832787653)) (lf 3211577)) (node (node (lf 14563877013) (lf 7896125284738862252062) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 1130500274231050272) (lf 1531963) (lf 1531963)) (lf 1810649) (lf 3375473)) (node (node (lf 4228112399) (lf 94565516918828) (lf 4228112399) (lf 4228112399)) (node (lf 855787295642878112) (lf 6936768482219049484300) (lf 855787295642878112) (lf 855787295642878112)) (lf 7315497005) (lf 86870479323166)))) (node (node (node (node (lf 1204357) (lf 98964099989509) (lf 1204357) (lf 1204357)) (node (lf 10805829785) (lf 837765195719196718) (lf 10805829785) (lf 10805829785)) (node (lf 98530627489893313900199942) (lf 6493947546356924235790) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13577312605488510795824)) (node (node (lf 13624270987) (lf 8456699911) (lf 13624270987) (lf 13624270987)) (node (lf 12550774955) (lf 963872583160873018) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 7231844337501482516506) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3260685)) (node (node (lf 10403111059) (lf 8053800988) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 126452159529050) (lf 1466531) (lf 1466531)) (lf 5839052823) (lf 3260741)) (node (node (lf 837756402512576650) (lf 86869472395294) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064438813) (lf 936852083230507068) (lf 33539064438813) (lf 33539064438813)) (lf 108203214782563847118798918) (lf 3473789))) (node (node (node (lf 1220741) (lf 112158642372613) (lf 1220741) (lf 1220741)) (node (lf 11611185315) (lf 95665833852974) (lf 11611185315) (lf 11611185315)) (node (lf 7047028807) (lf 6493947549655459119124) (lf 7047028807) (lf 7047028807)) (lf 2056371)) (node (node (lf 918813498284261508) (lf 810742494416699420) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511141) (lf 963882476483821644) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 8117414153830718210074) (lf 1712209) (lf 1712209)) (lf 3490077)) (node (node (lf 10256524826167014998022) (lf 774706005648179230) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 846777897163571348) (lf 1130491476795719692) (lf 846777897163571348) (lf 846777897163571348)) (lf 1777879) (lf 3178841)) (node (node (lf 51131384602653) (lf 783720899202629676) (lf 51131384602653) (lf 51131384602653)) (node (lf 69823216607263) (lf 6936642381429482881036) (lf 69823216607263) (lf 69823216607263)) (lf 128108541313192) (lf 9060433948))) (node (node (node (lf 204817) (lf 117656804606038) (lf 204817) (lf 204817)) (node (lf 15503581351) (lf 7896134304032744914996) (lf 15503581351) (lf 15503581351)) (node (lf 15638143177) (lf 6936714443421567451156) (lf 15638143177) (lf 15638143177)) (lf 13872496543863466164312)) (node (node (lf 7600842271574581174406) (lf 963869282075574300) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943850287122169894) (lf 963883575995449422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 7674638256163890004000) (lf 6107619411) (lf 6107619411)) (lf 3375405)) (node (node (lf 2214797333) (lf 810734801861902366) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974287270038) (lf 1130524462816133142) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 6107619407) (lf 3359079)) (node (node (lf 34636831121423) (lf 918828890439909420) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564857) (lf 7969687071156861091852) (lf 1564857) (lf 1564857)) (lf 1958091) (lf 86870344810526))) (node (node (node (lf 1384593) (lf 8926462042) (lf 1384593) (lf 1384593)) (node (lf 15637749927) (lf 1035926878798266420) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 6493974572352735019030) (lf 44535388872717) (lf 44535388872717)) (lf 3195139)) (node (node (lf 14026940559) (lf 112158642372636) (lf 14026940559) (lf 14026940559)) (node (lf 62125695672337) (lf 117655261102166) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832836757) (lf 8117414159328276348964) (lf 14832836757) (lf 14832836757)) (lf 3326265)) (node (node (lf 32437673631771) (lf 918821193724297246) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 1130517866417356832) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1810593) (lf 3482023)) (node (node (lf 88521357582479) (lf 1035922480751755308) (lf 88521357582479) (lf 88521357582479)) (node (lf 13356277955) (lf 7010609501709550452748) (lf 13356277955) (lf 13356277955)) (lf 7584211047) (lf 94566926483500)))) (node (node (node (node (lf 1204363) (lf 102263507599418) (lf 1204363) (lf 1204363)) (node (lf 1319057) (lf 7896134300734210031662) (lf 1319057) (lf 1319057)) (node (lf 127007486189767) (lf 6493974567954688507918) (lf 127007486189767) (lf 127007486189767)) (lf 958515)) (node (node (lf 1155085) (lf 774706000279355420) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 102262635184186) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 8560009910810986151962) (lf 44535523106831) (lf 44535523106831)) (lf 3293455)) (node (node (lf 14161240211) (lf 126452293746716) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 8456634458) (lf 1482805) (lf 1482805)) (lf 118211661586583) (lf 3211591)) (node (node (lf 51129505521691) (lf 1035914783767707678) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810925) (lf 1044938474623098940) (lf 68723570810925) (lf 68723570810925)) (lf 135805324288199) (lf 3383707))) (node (node (node (lf 188423) (lf 963883578881130574) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 1035923580263383086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 7674539170375017906196) (lf 5973352521) (lf 5973352521)) (lf 8121131061)) (node (node (lf 1171471) (lf 963864884028997660) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 963882478765523020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 8117423161029972967450) (lf 62127843418129) (lf 62127843418129)) (lf 3277089)) (node (node (lf 10256777031044682629126) (lf 7600842271570151194654) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819308711) (lf 1130491476929937422) (lf 12819308711) (lf 12819308711)) (lf 1777817) (lf 3293529)) (node (node (lf 51131384569869) (lf 7600869300864496861228) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 8117234002149041668108) (lf 1564859) (lf 1564859)) (lf 892971) (lf 8455946245))) (node (node (node (lf 598041) (lf 117655797940231) (lf 598041) (lf 598041)) (node (lf 3288670247) (lf 927840487741177908) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 7969822183543728963604) (lf 6107553867) (lf 6107553867)) (lf 1040507)) (node (node (lf 2214731791) (lf 98964502642716) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155279) (lf 963883578277150798) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761491) (lf 8117396142730743578656) (lf 1761491) (lf 1761491)) (lf 3359023)) (node (node (lf 5972959257) (lf 7600896314765679738910) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 1130504671874973722) (lf 1515577) (lf 1515577)) (lf 6107553823) (lf 3211625)) (node (node (lf 34636696870935) (lf 927836089694666796) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548473) (lf 6789122472035066576908) (lf 1548473) (lf 1548473)) (lf 1663147) (lf 86869471903749))) (node (node (node (lf 1646761) (lf 8456454151) (lf 1646761) (lf 1646761)) (node (lf 12416589993) (lf 98964503199796) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947084) (lf 7010591492808599076886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3326211)) (node (node (lf 11879587985) (lf 113257214492700) (lf 11879587985) (lf 11879587985)) (node (lf 11879702697) (lf 1035945569556414550) (lf 11879702697) (lf 11879702697)) (node (lf 120960776290452) (lf 8117414170323392626744) (lf 120960776290452) (lf 120960776290452)) (lf 3473723)) (node (node (lf 50031738724379) (lf 927828392173748254) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124557991190806554) (lf 1130531060557086752) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1712289) (lf 3252619)) (node (node (lf 105014032031887) (lf 94566456688684) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 8117540246923703418892) (lf 1613893) (lf 1613893)) (lf 8523735143) (lf 963865986695086126))))) (node (node (node (node (node (lf 155655) (lf 1035923578652311557) (lf 155655) (lf 155655)) (node (lf 855771350710796430) (lf 810743598491795502) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 8117234003248553295886) (lf 1614019) (lf 1614019)) (lf 7449731119)) (node (node (lf 1812062219) (lf 8926494832) (lf 1812062219) (lf 1812062219)) (node (lf 3020251171) (lf 927843783860142138) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301325) (lf 7969849206241004863510) (lf 121510062301325) (lf 121510062301325)) (lf 3211529)) (node (node (lf 1543675923) (lf 1035945568885194780) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 117656066588758) (lf 1466419) (lf 1466419)) (node (lf 5973401683) (lf 8117504244514963456060) (lf 5973401683) (lf 5973401683)) (lf 3244351)) (node (node (lf 102815008776339) (lf 8486466131094915432478) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150619963546) (lf 1130524464560963632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906709701) (lf 3473785))) (node (node (node (lf 1597603) (lf 102263507877946) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 963865985285799982) (lf 29140078338083) (lf 29140078338083)) (node (lf 7896134315035445444742) (lf 7010609502809062080526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 811059)) (node (node (lf 42333143965709) (lf 963857187447488540) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538393350157) (lf 102262903865402) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 8117360110635189665818) (lf 114912858267791) (lf 114912858267791)) (lf 3326229)) (node (node (lf 10182836929063844724740) (lf 8456732700) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 126452293894246) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1108004270018969750) (lf 3457357)) (node (node (lf 51129237069837) (lf 86869875228702) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399665325) (lf 7010402336126691033100) (lf 103916399665325) (lf 103916399665325)) (lf 1908841) (lf 86863432089607))) (node (node (node (lf 1368199) (lf 1035941170838618117) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 7600896326860307644468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270279) (lf 6789122476433113088020) (lf 14564270279) (lf 14564270279)) (lf 8523800679)) (node (node (lf 113811198713999) (lf 94566456066076) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488437388) (lf 112158508269644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858316945) (lf 8560280126788628873242) (lf 114912858316945) (lf 114912858316945)) (lf 3326245)) (node (node (lf 14429708439) (lf 783713204634501150) (lf 14429708439) (lf 14429708439)) (node (lf 12819259543) (lf 846758100450377748) (lf 12819259543) (lf 12819259543)) (lf 1810525) (lf 3473755)) (node (node (lf 18144022454295) (lf 810742499382820908) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819226783) (lf 8117243009348296425484) (lf 12819226783) (lf 12819226783)) (lf 614443) (lf 837756401169678366))) (node (node (node (lf 1384583) (lf 117656670683222) (lf 1384583) (lf 1384583)) (node (lf 7046766629) (lf 963869284625989684) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 8560136008302017871892) (lf 13758980235) (lf 13758980235)) (lf 14020088513050675347516)) (node (node (lf 5435957261) (lf 102262903357468) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 113258019897422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836819) (lf 8560136014899087638560) (lf 14832836819) (lf 14832836819)) (lf 3309873)) (node (node (lf 14563877015) (lf 837756400163045406) (lf 14563877015) (lf 14563877015)) (node (lf 1515701) (lf 1130522264061280282) (lf 1515701) (lf 1515701)) (lf 8523472927) (lf 3457387)) (node (node (lf 34636696838159) (lf 963864886579478572) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515697) (lf 8117288045344570212364) (lf 1515697) (lf 1515697)) (lf 7584194605) (lf 86869874556933)))) (node (node (node (node (lf 548883) (lf 95665967710215) (lf 548883) (lf 548883)) (node (lf 1297054836638056472) (lf 7600896323561772761134) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 56630151028807) (lf 7010438366023221690382) (lf 56630151028807) (lf 56630151028807)) (lf 62129454063665)) (node (node (lf 13624254603) (lf 8322482181) (lf 13624254603) (lf 13624254603)) (node (lf 3959775267) (lf 8486466146488078221370) (lf 3959775267) (lf 3959775267)) (node (lf 8707800064226900869260) (lf 6789122479731647971354) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3326217)) (node (node (lf 10403094675) (lf 117656200593436) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 117656200904790) (lf 1482931) (lf 1482931)) (lf 5973401623) (lf 3178821)) (node (node (lf 102265185853586) (lf 963857190132301854) (lf 102265185853586) (lf 102265185853586)) (node (lf 33539064504365) (lf 1130507972691607612) (lf 33539064504365) (lf 33539064504365)) (lf 15570862244) (lf 3391869))) (node (node (node (lf 303109) (lf 112159112249420) (lf 303109) (lf 303109)) (node (lf 10773132748219717271556) (lf 1035923578652672046) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899528773) (lf 7010438369321756573716) (lf 4899528773) (lf 4899528773)) (lf 2023635)) (node (node (lf 112711552835723) (lf 86869471903772) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 927853679464792140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071971074416656526) (lf 7231970438291049119770) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3277079)) (node (node (lf 810731505810817156) (lf 774706003366477854) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 8456732792) (lf 101716973625493) (lf 101716973625493)) (lf 66526426882073) (lf 3244369)) (node (node (lf 51129505521685) (lf 6641611587432091074604) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576082975) (lf 6051198665889813790732) (lf 34638576082975) (lf 34638576082975)) (lf 13282160193960348811304) (lf 102258473926663))) (node (node (node (lf 204805) (lf 113258758389838) (lf 204805) (lf 204805)) (node (lf 11745419427) (lf 837768495059386420) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 7969714097152671875092) (lf 15638012101) (lf 15638012101)) (lf 2023655)) (node (node (lf 6420178585566483398790) (lf 95665967710236) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 112158508515404) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 6789194540624220913696) (lf 14027432081) (lf 14027432081)) (lf 3260711)) (node (node (lf 2214797335) (lf 7527082316872943042590) (lf 2214797335) (lf 2214797335)) (node (lf 16577257623) (lf 1130488178931875862) (lf 16577257623) (lf 16577257623)) (lf 68725718491165) (lf 3277151)) (node (node (lf 18144022421519) (lf 918828889500385324) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819226783) (lf 6936669403027247153164) (lf 12819226783) (lf 12819226783)) (lf 1941707) (lf 963857187447488519))) (node (node (node (lf 1384581) (lf 126452763508826) (lf 1384581) (lf 1384581)) (node (lf 11342766245) (lf 98964100300852) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140427) (lf 6936669408524805292054) (lf 51132727140427) (lf 51132727140427)) (lf 8523800639)) (node (node (lf 9731956877) (lf 1035940071326973980) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 113258154360910) (lf 1450033) (lf 1450033)) (node (lf 14832787605) (lf 8117504229121800667168) (lf 14832787605) (lf 14832787605)) (lf 3227961)) (node (node (lf 12416458905) (lf 918821191442595870) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399027) (lf 846764697520144416) (lf 34638710399027) (lf 34638710399027)) (lf 14832836769) (lf 3408241)) (node (node (lf 88521357615255) (lf 94566053789740) (lf 88521357615255) (lf 88521357615255)) (node (lf 1597507) (lf 7674638245168773726220) (lf 1597507) (lf 1597507)) (lf 1941709) (lf 963864887183458348)))) (node (node (node (node (lf 1597573) (lf 98964972994612) (lf 1597573) (lf 1597573)) (node (lf 10805829777) (lf 837765196256067630) (lf 10805829777) (lf 10805829777)) (node (lf 98531217785703672605851654) (lf 6936669404126758780942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974965)) (node (node (lf 11476885643) (lf 8456732677) (lf 11476885643) (lf 11476885643)) (node (lf 11745452195) (lf 963872583295090746) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 7674566195271317061658) (lf 1695823) (lf 1695823)) (lf 3162383)) (node (node (lf 12013723795) (lf 8322236444) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 126452293746778) (lf 1466515) (lf 1466515)) (lf 119311441748119) (lf 3293509)) (node (node (lf 18143888236565) (lf 86869740830750) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860077) (lf 972880880249536572) (lf 68723570860077) (lf 68723570860077)) (lf 108203214782563847118798886) (lf 3506557))) (node (node (node (lf 1351813) (lf 112159112544332) (lf 1351813) (lf 1351813)) (node (lf 12148056227) (lf 95665968070702) (lf 12148056227) (lf 12148056227)) (node (lf 5436416069) (lf 6789095454835348815892) (lf 5436416069) (lf 5436416069)) (lf 1728691)) (node (node (lf 7527046280383705464964) (lf 837764092583575580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 8486466156383682871372) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 8560136011600552755226) (lf 62127843434573) (lf 62127843434573)) (lf 3178785)) (node (node (lf 84023517438318590189256710) (lf 774706005782396958) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 828761849185206420) (lf 846753702403866636) (lf 828761849185206420) (lf 828761849185206420)) (lf 14564384921) (lf 3211609)) (node (node (lf 33537050976269) (lf 783720901215895596) (lf 33537050976269) (lf 33537050976269)) (node (lf 1432179320012783646) (lf 7010429357724455305228) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 909421) (lf 126450682527749))) (node (node (node (lf 335889) (lf 117656670568534) (lf 335889) (lf 335889)) (node (lf 8486285992611741450374) (lf 927840485325258804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 6936768486617095995412) (lf 1663051) (lf 1663051)) (lf 13872496543863466164280)) (node (node (lf 7600842271574514024582) (lf 98962086723612) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957880799342247591950) (lf 8486466157483194499150) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5839151171) (lf 8117360113933724549152) (lf 5839151171) (lf 5839151171)) (lf 3391789)) (node (node (lf 3825410069) (lf 810734802398773278) (lf 3825410069) (lf 3825410069)) (node (lf 1107986675349635222) (lf 1130491477735243802) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 8523571287) (lf 3408231)) (node (node (lf 2214846479) (lf 7896134299634698403884) (lf 2214846479) (lf 2214846479)) (node (lf 12819243169) (lf 8117261023746805940236) (lf 12819243169) (lf 12819243169)) (lf 1958059) (lf 86867458637831))) (node (node (node (lf 1646737) (lf 8926494810) (lf 1646737) (lf 1646737)) (node (lf 11879653541) (lf 98964368916532) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 6936696430122569564182) (lf 51132727140365) (lf 51132727140365)) (lf 3227907)) (node (node (lf 10805715085) (lf 963883575726948380) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 117655797973078) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564237461) (lf 8117414160427787976742) (lf 14564237461) (lf 14564237461)) (lf 3359035)) (node (node (lf 50029859676187) (lf 918821193858514974) (lf 50029859676187) (lf 50029859676187)) (node (lf 94905178124558541550665754) (lf 972865487086747680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1777873) (lf 3539313)) (node (node (lf 105014166282391) (lf 94566322405420) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624729795) (lf 8117414146134136815628) (lf 13624729795) (lf 13624729795)) (lf 8523751535) (lf 94566926499884)))) (node (node (node (node (lf 1335435) (lf 102260621656071) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 927837186790375470) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 6936696425724523053070) (lf 118211393151171) (lf 118211393151171)) (lf 974947)) (node (node (lf 24740957888523) (lf 783713199668314140) (lf 24740957888523) (lf 24740957888523)) (node (lf 12550758539) (lf 102262903619642) (lf 12550758539) (lf 12550758539)) (node (lf 5436465167) (lf 8117306067439661121562) (lf 5436465167) (lf 5436465167)) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 8322416668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286643) (lf 8322482266) (lf 33538930286643) (lf 33538930286643)) (lf 135804116066455) (lf 3260743)) (node (node (lf 15944730714125) (lf 1035914784036143134) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 1130522266477199422) (lf 68723570810909) (lf 68723570810909)) (lf 128108608413863) (lf 3408255))) (node (node (node (lf 319495) (lf 963883575726948359) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 95665968250926) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 7969687075554907602964) (lf 7047094345) (lf 7047094345)) (lf 8389566517)) (node (node (lf 43433863667727) (lf 94564040146972) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488486564) (lf 963882478899740748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396576851988690042896) (lf 8117450182627737239578) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3178789)) (node (node (lf 10671562903) (lf 7895990176750040891422) (lf 10671562903) (lf 10671562903)) (node (lf 12819308695) (lf 846754801915494414) (lf 12819308695) (lf 12819308695)) (lf 6241869851) (lf 3342681)) (node (node (lf 85837127663781805736280084) (lf 7896017206044386557996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325103) (lf 8559955859918876213260) (lf 12819325103) (lf 12819325103)) (lf 909387) (lf 8926511132))) (node (node (node (lf 598057) (lf 117656066375685) (lf 598057) (lf 598057)) (node (lf 3825541159) (lf 963869282344288308) (lf 3825541159) (lf 3825541159)) (node (lf 6107521091) (lf 7010609506107596963860) (lf 6107521091) (lf 6107521091)) (lf 1007707)) (node (node (lf 3288473615) (lf 927843783054671900) (lf 3288473615) (lf 3288473615)) (node (lf 96218744414351) (lf 963883578411368526) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 7010609512704666730528) (lf 1728707) (lf 1728707)) (lf 3457327)) (node (node (lf 5973155865) (lf 7896044219945569435678) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119913) (lf 846761398985261082) (lf 66524279119913) (lf 66524279119913)) (lf 8523571231) (lf 3309929)) (node (node (lf 2080595991) (lf 963864884297777196) (lf 2080595991) (lf 2080595991)) (node (lf 12685025441) (lf 6936696424625011425292) (lf 12685025441) (lf 12685025441)) (lf 1126030764565676202) (lf 86869471903751))) (node (node (node (lf 7379454317793767374980) (lf 9060728922) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637815465) (lf 98964503232564) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939107644646129676) (lf 7010609507207108591638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3416479)) (node (node (lf 14027071633) (lf 113257751363612) (lf 14027071633) (lf 14027071633)) (node (lf 11879702673) (lf 1035945570093285462) (lf 11879702673) (lf 11879702673)) (node (lf 118761350267028) (lf 8117423179721670639676) (lf 118761350267028) (lf 118761350267028)) (lf 3506491)) (node (node (lf 50031738740763) (lf 927828392710619166) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559963) (lf 846766896543399972) (lf 105016045559963) (lf 105016045559963)) (lf 120960776274080) (lf 3375481)) (node (node (lf 720663361889681550) (lf 94566456721452) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11953832472922519257092) (lf 5682263785514463297550) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7449927759) (lf 963865983540641799))))))
set_option maxRecDepth 524288 in
private def p23088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc117422b805e08aa1ffc03107fd10060188400815b00ac05640ab805602aa09cc03d027104de01e8136827b00f409e413b807a04ea09ac03d0269049e0168126818300ec06040c38076030a121c03f0485091601f8244848300fc1204247807e091a094c02d025108c60178230824b00b409244178082105a20cc0410831105602084148b2f16042cb46d78f221b5a315c79d0c551cc63ce87548cf31dac33c47158ed61c52367c76b0d9d1b0e3b586c28d2b1dac34a46e58ed61b9238fc76b0e611c4e3b5871e8cef1df433b470d8efa1c4a366c77d0d991ab63be86ac8db71c3436d46b58ea61ad23afc7750ecd1d463ba87728e9b1e143c146e98f0a1ba2385c70b0e991c6638587188e7f1c2c3b047338e161cfa391c70b0e651c4638587228e071d443af46e78ea21b9a368c7510da11b163a886c48ceb1e2c33a46c98f161c42339c7890ce51a3e3c487028d1b1e24364462b8ef218aa2e4c7690b91018634780608d0f1a3403046858d0e018233ec68500c1004633e80108cf319e4008467b8cf6004233bc677002119d633a801086eb19841ba437d8cc20df21bbc66106ed0dee330837a8ccb196c332466d8cb619b2335c65b0cd5344632d8d108a8b197c2a24db9808636e26acc0451ab1357e0248d5e9ae318346b84d5b8cc6356a6a6c0351a99351e0b58d4684af011c12b442b809210aa214c0490851109e02484268717198c1c540b9806602e205ac033016904be01a812e81a7010c06940d78086035a0a4c0450291035602180d4819f010c06740d18086034205bc033016d02ee01980ba847b00dc11e43838cc60e0a1c2c66307090e1e33183868713198c1c44d218cb634826f6c65b1bd919ce33980109bef033c04980950bbd37d621583f90c7137ce27184e5005137c62fe85969bdf0a641e482e89bdb197c32e8b229bd7191c3248b00947718142fe8a3a9bd3137427f4c6997f231a40d58ce89bcf065c0d58bd69bcb2f8462581b919d1378e64d8c7b03b6308a341c65b0d0519c632d86708ccf196c33346d98eea1b626b0cc8d188a067c5ed46698cb619a268cc28d1a3119c63338d610ce11cae3ba872a9bc31bdc5ef819f19211bde0cb81ab179d1a0e34186f69bbf08fc1734dc58bfa1652344c77d0d120182260c4c11b8a01826eec16500fd376e39a86a98f121aa26e4c16f1b9137661068dcf9b9e1ab26ebc7370d431e2c3504dd5820e04da6e9c045008e0d6a3bdc7850ef618aa6e8c6b70d2f1e2434b4dcf8efa1aea6e1cdcf1b862be26e7c5571b9b158457346918f161a426e5c1711b9303f403f4dc781fe01fa345c0610d161cea6e2cdc50d111ce639c8dc58efa1cba0c8c0f500fd063e0c8801d031d370e2ad8adc9b830d6c1a9811502ca05226dfc3f907ea13ea6a0c10100fd1e6e330817d0a963502380c70d0e011d6e3ba875a8ce31e6c37b865d0ce2188c1ba4dbd9a721e326ddc61305de0b9a6dcc0f301a136de14c8d868827104c2ca4db58632349c27d4d65862635926d9c463091536c6227807e9b5f1a2c03046ef8efa1bba6d2c27b0b691bce3a886f28f1f14d46d247678ece172233fc67f0f1d36b625b86148d071a0c3c686669b57198c14c83bf070d36a606684ae9b4f102c2454da589ba14926d1c63709f91d063ce87409b4310946864d178cc6345a6cfc29f03120f2e1e58d849b3b0d7417783ec9b370f04689c6631a25366626f84e10051365e328814706b5365629a85228a4f051c291c5270c5e148a6c9c46b08d200a26c8c65d0cca35b46c7c65d0c8e17f433845998b0216626c6c609084a19342d2476384ea09bc2c647498d061d8c2e446818d021d223a1c7910e8534a614a84678cc60c4c694446588ce11940144d8b804a06326c4c7590f41361e1de8d858cc60c4c1c54d839afe36063ca87278eea1c9a6bfc5e7096e1164054847c9afb184c6bdc78f0f221dba6bccd0f0ed91b762f38d690c261b743ce876c9aa317cc6a84d778bee35d632e86709ae7173c2c64d71819a0a641e682e89adf19440a383549adb35843cd4d6b8c6e14a23acc7850eb135a614282f105a91d963b285c89acf17243a387750ecd35962eb85d31a51358e3a08d618f3a1e3236fc7750dbd0d961b280610de21a2e3b5868a9abf0fd42144d5d8d421e2c35c41138226044431c4d5b86220e0a6acc6510291355e18783549aab00d41878317025d34363278d0c9aa700d40b5807e9aa3198c14a85de9a9f011c139807e9a9b043c0974d4b84d20d8a6a4c049089201fa6a3c0331a85351608e818c9a87043c197812e816700cc05946c18f161b0238dc7890e351336266807e9a830dec31485448df7114c03f45b98b7219b43c686830dee1de41ba85c50c5516e62dc85bd0c560dd43bd87850df534fe1e08d329a7b346c2e3847e9a7718342594d398f3a1bda69bc31506d209241a94215842a04fc1024d35828e081a699c663052a0e941c34d1b8bda346a698c1470a4934be32886389a5b19741d98175072a0a241bc4d2b862618e2694c3bd0705349e20280289a4b08ec691c40b0b21348631f85eb073a199a68fc66306260e0a68ec79f0df31e4437c4d1b81520ac268cc30906e9345e18982990705345622785b487a70afc1e983329a270c4c1c247658f221d92688c63b0bd2199a687c79d0f35343630582550b49) (q (ReplayFast.packedGroup 6 0x77c0d18ea68e2739bc09240058e2636bc00284149e3703a43444f19835e35761068d5d02491bee08086fa9e2f00c421c8dae9e2b021c06046f78dee2eac0cd8bb4913f22cc45083b1113d3c4e0a68f11820e04d2115c00d04553c3e6d786a38d460492786c0ef0112033a377c6ef1a953c2e00c806301693c2604480d28e5f1cbc25f4f07826e376e6ed85309def058477b4f058d2e0302781c01d025d3c0606284ae9de71e7c37c83768d131a247794dff9bfe0bda77fc5f70c8235d2345c68b0a613bf634386f31a953bee389873a9df317c42c54ef7821a04ba6cdc3a31b351c5638a873a9deb147428f863882471ae435081229de71aec1094ef1844208f2777c0f901653bb618c829d07053bae5af8b37033e06645a38b6f02d204ba774c59104f6162a773c16d1a993b960788e049dc7011402182069dc313746974edf89ba18e2008c7190021104e2c084129dbb058c0a44d639ac61512701c6651c06195276dc5950caa103429585208eeb1dd446747318e621e3276cc7950ea218423bac8cb0eea155c464477589ba14d43ba4425884a193429047758aae23242af8775113d34ae3318d2a9daf1e843a686549dab0a541d284669da708ec1d483329da319441aa4ecf9aea17041ba4ecd8cae1d343b84ecb8c9a168236ac7490da938fe26e87749b670a241ba4d298b4e0bbc3094d258b4e350a500c64f0c710c0e15f82c5060602d24dbc4c51b6526ce2f98d249363100c1fd43d387a6178c4d983a1073e0e6450089b1047617c42c8840b141a153c332863b142d26d631883329367178c33586670a9a26ca1e9c5e307a60e3433586670a9a18fc1d18a0487a7178c4db854d07a6199c4d9c63b14650f4e2a7854d07420e7c50289b5062226cc7658e23052a17c41e949b5881617bc71f89b4936f178c335866505b20e8431d89b71a51392e11d85f1057d26de18889b7052a17c47254e8f9d1e1e82694cd29135d1dde36d87769d9708ec4d94ec98c7e0e4c3334ec788161402723c5f11c8d045e08c81170c71393e04480ef016602d474a80cf08c618347274ec582c235646aa86389d870944760c60b05cd3afe00f80f103ea093c067449582ce146c0a4448d892a173c2464ebd86320a741c44ebb82461a961b186f30d493ae62f8858c9d6f00ac073867c8b3b167428c842a896304240cb8124895b12b42584eb5826a00341204eb38b9617542484e4f8be6393a6bec5e31af935ae32881471ad6365a758c64f0c1609542d143598b9e177415f435186b218c41a84eaf8a6a0fd2756c11b0c713aae304864f0b453aa608381249d4f049473787689d4b0c3c31c432b865604ba751c345067618e234ac69502493a86084819f02493a7e04580b49d3b025c0c64e9b8d1a1afa74cc083018602ac34886989d2f0c5c0144e95811203bc0684e939aea3a4668e83749afb35f43324db1807236c2007cdaf00c21abc3888139001e1052747c74d0cad3a366cc84fe9d17042c09a4e8981be037466a4e878d5a04d2742c64f0b493a0e10f82449d0337cc2924e7f8c8e363c6c487669cfb18dc292478b88861e2a73dc3a11cf317ac3354d2f8cc60c4c6974e77852a0e1a73ac0f7017539ce07880d49ce3182412985a49cdf1a843554e6d81160632735c091031939a631d86689ccf0c4c1de83848d2b1a543514e6585320e2a731c45b08fd398612a835a9cbf17a43354e5d822a052205fc285017d396e304864d084a168272cc3671cad1dae1c9876a9caf0c3c19a4e23874a388a72ac6430ef5394e14982c29ca30a4c1744e4f8526177a726c17f06f5273e2f489ce9c8b18fc2f58e449473181451c4e3d877e38f2705c63f1c15392e11d83d3070539262f583a10555391e11d858c939f17ac4e74e45873a19b2721c29f070d39062d385a29c7f08ec2c84e3d8532385a16cc39f0c7e19a205fc0bf0c0e0b6271dc62b0f1929de312875e93ef177416149c393860e7c1cd89f6938729dc1d089c29c73137427e4e37880613ea71ac421005138ce0ba83769c630c4419a4e2f88ea0702716c23b1c5717c42c84e2986120dea713c28906f1389630685de9c470a541c14e21862218e270fc09301ad387614e829f1b31386e04680b29c331e5c35a81c09c2f0e8c6ad4e15877e37ea709c52b0ca935b66b686668447088c11e43f587ea109a708c6671b7a0dda707c4dd09f5383608a8d589c170e7c3364e098e621dfa703c29905d9381604880ce9c0719fc3c04e01850216d26ffc6e70d0d37f60b5812e9bf70a641c14df9822604ba17cc6870dce0be26fbc23b066537c6136825f0ef1379e33a86989bab1aa433e4dd38aa6102c26e853509f5369e26284630bde154c6d34dc98bde369a6e2c09101a137062628463095536d617f82fd00fd0df6184837c9ad317a43324d438bde102c2c54d319b7a0de268cc0f501a90d96134836486030c0c180807e8f3b0a341be479b84fe16d23c8c0f301a912b62ea84ac8f170fd42154789863636d22dcc65b0b711e160218df68f07116c3cd477d9ba6370236ec2f10db9104e32584128ef316046f847758ca234c23b9c1af1bcd1bde0d686f68ed7198468c4769807a37523b3c5811b8909f613e8dc88ec317ec6b4475582d6350a3a9c08b1a8908561e2821486f319841bc4123805a048a2cac5810b2908b6017822c845f) (ReplayFast.packedGroup 6 0x3a5e18a8e9698c7065c6314fab82c23eaa812c0b91f620a7c1e54d35879e34d2811c6051ae940866878efea03f09bc12b501d8bee178c6b640d3840a080404880d2a037020c06d80aca03330ac64481cf19d1047611f8ffa8133026408e5017836e2f2280ac039006e1642272c0f10f09048e0cb8122823f0514272811ea027193c1a94e558b023952299c4410a654046262857ea01f28dc12a8b16a01b18242d0500b896a15fa804c17f02ea2462694c2511a51123e2f7848ea00f067c5f3438785320f341c35005879a3ed2303c6070ebd400e24d8594a003169c7584fff808e01242d246cf84821b3c3574fd38bea3f4a7fec45b08f93fee2fa85a90c86165a2dfc4bd01c618542df847c9ba337441064123821205540914ff98b52190c32b46dd847e1b727f4c5811fd13e1625b8f849fef0f3c7304ff58c861652202c027080a3eca2e3c5450b8e0de27f7c5f91fdd3fce12a83529fe31ddc30a411d823a064a7f7c4b70c213fb62a285c30ef53fae0be89989fd3192c3bd4fe78dbe1d4416a86131c8308fc720467b8d8a19ea7e8c4631fa13f9601b803305793f8e0ba817f122d11c623886149fc3075c6124fdf898a118c2484fdd815217b41574fdb98ca2fdc0d58ce498eb32340ef8c749fb306dc0dc8ce49faf06846474fd5852a0c441d383889b5b17e46d64fd38b52184a7e8c4c5095d3f3e14c838699bb32ac66e819917e50c0e22d8544858b0c0c04582c49f9b03e405d448b8b9617542454fcb8bf6184a7e4cc2919ca073c6424d278bde162c693858c9bcb0f2468b4d8b8042362a391c0610e4612fa634cc691bca06bc0d98bb69f8f012421180289acf359c2a24fc582ce0522760c2551d8139863278e609f87011402182049f832c84577855516193efe2aa8b089b730b9c6dc82ec9f7b0c647d2838a9f77093c1724fb99dd216d42c54e098c8617d42d485971c12195a7dbc58d1a2a16427dac0cd0405349e11b8d269f671644774823c9b5318346d4474785320f341c545c988b617243af87010e8e1e0a7d8c08b01713ebe12a864f1d620d4c2d3835d0cad34a630582e71a52168a7d6c5a70c253eae0868148899b133c2664ebd9f4a3af2747ce8f1dfd36ee3058eb104aa169c6dd4f9f8f1a17047cf4d1f852a347a7d4cd0d1d623e9e22484269f4b007c011818c8dab0bc414286d5055d3b3676686129f331b6c3cc4d6d9ada35d26decec91b7a1daa719c309072238ca6d9c309071e36ca002c03d00091e2631b8788801f10cc00743ff88720ffa7c9c2651e4d35760aa8d5c9e33055478c4ebb82ae3aea6fac0491be93d4e0858f529e43053c7904ec5821a3b12757c44b1d5d1b762fd86dc8273054c09c4715808a1c52798c0e51e613a6606d8e988bff11247c9401582560052209c5ff0825167622a859c9ce3193c7384e8981c23a226f8c6471be1273e2f189ce8ef3191c3bc4769829a1da23b3c6470ecd1d5601a87549e7703bc7cc408981123cea784c0ef1e110fd622183f49abf110c6af4fa38c1a03341764fa1847e0d4a7cfcd3906e916de2db85bd1d253b4e18783671da53e7621e80ed0cf93e6e07d80ba89e313c431c41398a22042c09c4f9981123a5430680ce9f2f07e46e2860d1c0937160fc8dc49ed714347b58efb9df614c27b5c50d09361052007c0410a220016007800500063daa7cac21f04593e4e2cf84289f23173c2574f8f834604927c6c0f91ee53e2e0798e048967175c2ee84b29f1303ec2438e9e9e2b072478a4f6d8b96175c15f46e58dca1af26e3c0fb1ed91bee13f86fa8133026404b85de816b03ec05a44798bd2116c2a484788e2b058c6e343ff8e2a0ffa710c6631c413e1e07987849f0b116423c4f839af618527bfcf7f131e260c7c0c55513313dfe7bf8adf0aba2bea7bfc5630ab22ba2175c6970d52030c004813485cb0bac2eb82e49efb16042fa87489ef703c46e24f7986ce355a7bbc39106ed3dd607b8f73811602ca7b8c5e31d911c4e08387129e9710dc1f8849b1e953dbe0a68ea88a6736bc39d85329edb121405b4ead884e3d14215411d823a3ab2055c4770372020c0554d238bde348a055c0db01553dae35781389ed3087c1204f67888e01fa7b2c445094e109a746c71100c102d624280b4858f0c8c79042bd857a17441634015803a006c00a80231d193d8e0b88f369ec3008c12b8a01862e28027afc1f11c9d1c5638a85308247048c1064dcf9b9e084a7aec48901693d6e07b80b49eb303dc0594f5781ce11d40554f4f82aa074c7a74f55886210527a9c14f038e376409b4f11850201fa379c6f30d611c4e0a687131e2139760f78e5c9ea3020c06d80c2869b045c0a44347868e0d3431c4f4f820e3c627a6c08901de02d27a5c51508293d2613d8d488fdb13ac75147e98fda1fa403f4f47802a006c03f40138026006403f4f458c12168a258c15509613d0e16980c09de309bc7784f0f805a3c3a7a0c1f51c9d07f60fe8e049e7f229479ec8a90ab622ca79dc0ef01653ce626e85289e6f00cc07b807e894b129425485de9e6b1b2438e4f338c76199a798c2a501593cbe013842104ad3cb603c807b0b3e16d2795c03f1e531a1c793c6f306c53c9636882449e47053c08581c71bb204d26ebc159024a375c2984f2184ca0d8a78fc257003e033a78ec25b043e08ba753c14d020e))) (q (ReplayFast.packedGroup 6 0x144434550cd82163c1a6a9c2811aa5432e0fa8faa8d3b1b4434e4ab1a1962ac42a68aaea197152c2a78ae69cbb058c72e46ef81960ba216ec2130dde1aea163c157058d07f616e81fc9c0b07e4702420d81d60832804c6eb06c535ee3098d7b214d3fae8048feb116543268638a7f14a20e6446e50c7a18e0e7c1c88aaaa18f249c1c988e8a18b231c8628aab074223a2862c397072a249a12bc27504ad3aee1918ebaa187192c2cb50c18bea17e457550bf9dee13fa85ec3d106a942ee71f8b08a173247449285a91241082e07181550356082a0c8c451032142de6668cd7054a2f9a7c8c5cb1f2142d62f4863b0b523b646b44d978c76365a7bbc65109ba3dda859c44708a212aa7a4c39f214d049e01b8f48801b049c006822e9eef011402485289ecf13142464e9981522b326f3cde70185127e24f8e989c4f01247b34da9862236a2595c3091eed2c661ca8e26960b0e8c72c8e6708ce043c74e49a396562c144d1855f163142c61cb8289076242be3028670960b2cac58c8e3f0aae2c12856c5491ad10d5e2f583a10cd904fe1e2813e83f70d4c0fd83569e6b3cd420c50ab83562fd2854c0cf1c0a390a847c78d0e820c0a7f8c5e50bf60bc47f88fdc9b13363c6c4877888f712d423d46fd87321bf43ca90990c3a199a714c39102fa38a27fec2f11b591a0e341837a89030a34847447b890216ec23d4e918bd215247fe46718ce242a430e8e90a15335d430b8670a14f178c3334ecf86123b3a1fbc5a50b460fdc7d34e4586320a741c54e199c323912852c5ef2147102c7d950a1880e140284fc54f0bd2382a84ecd0f1aed3e7e1e182e71b6a05041b583508b6f16dc82b8f9f0ccd3c0610080910409390601b8035066d131e2638f0095470c3c55147618bf6178c33287950dbe0bc43b08e411af9426e03a80cea13305d41bd4edb8c863b6a7bdc1f11ef5425e1d889489adb0ecc1cb8d6ca09b1814826509585620394155509381da039c1574f27826a3c9c3584efd81da3bf2848c6491215423e1d783788de30a3430346c38d861bc2846c39902ea35b43118e10a007400c3084e358c12094c25784ab019238d2821c3c51ef13e8614c8ec09e73010401f8f2a9e231d6c2ca4da987460e126cbc6430bc616a47014d358bc63fec398866495470d9c8234a998b5239fa547c94905e224d2544c5f90bf628824b1cfa11ff5208e223842a832b0454048819484932a8c12489630abe2a62410c40b091a3ba4266452788a63c42124c249154504fe09f836b06a909ce0668da91a7613242154249953209242ab8a8e84932a8c124855b1531092654483c5028e208441182491ad6365c20f8317062a34d2124c1470ca22084411852704e609246b78637062e14a420f8d358052032410c82048a4f208c410827d028e194412b801f00460c5479c8651028e0d5441188210836149c10280c506d601fa293c651028e0d540b7807f01e2064c103427d828e194430680cd079e34d41029043211a093c125908f1d02149c2928097083618dc174827d06a9423e0b8807f088e1144256508d879e35ac6cb8fa3083e0a6c74b5043819a183407f80fd208538fe29a8e3e9d6b007c01181928d5b1ab43668eb4a117020c06042b5856a3bc223ec45b0bda02a423e84371cc542260b48d4ca10f02e47d8829f07113dae00e8073025d1ace2198f6a830b19e435981849c4b0a647125085844a163a731c54b1cc5420e78380030d1540de22d875e9fb306ac7ec44058bde10127dec29d1f7908461d48210a05b0f0c8164f2b8c8e40da3a5c02f1e550afe17d82be8e8b1d143a5877b0e0217141bd508180f642022dfc0e90b7d029e2fc80a6a10301cc268507f933e16a44d24dad8bca36b2081c0c5020541f62fb8610a0f717944e94e139a86102c2d38e1309f53c1e0a98f06a0df13ec27e840920dd3dde0be8f76a0f3175424950778cc21814146875ea0eb198414485e70ebd41ce25d84bd0d1541c60ba89928cf719ec116506f825a01fa15fc293057d41b606683c705f639463068e50a0d7159457c445984321162834ca71075227c2833c5250c9a357a832c4dd0a6a148c292864d1abe13fa831c5a90825418626e905f8a6a1092805c6250a893fb60be83038a960c0a782c17d1fd93b2e326860b0b4526c632a86110a56402a370cdf308ca26c401440bf85e202fa22cc3c71f69029e22c84b71afe36b4308847d04d6169c05380a11d960bdc20686e11e0a128a6cec5f51b3941762d48766a0b70e6c82cc28505e23f7282bc5b71ad9415614282f105593b2e3058eca9f8f3f1c2d250538bc61992828c0730609392e20f83fa84230bec725420f841e01541084d29852e34a2725c2931c950aa62d4859485470a8c154875ea01b193c8064f5b81163d6a193c309064d413e1d88efea09b0ed46ba4db3876636ca749c3b10c0a0a347494ef382ea0ecc7798d74a0970bc430950498e3e12fa823c3c51add4116066860d208736a42ee82e8a0830c3c1b383528c0f1174303503f819a081235ec6790d7940f62eb82c2a077093c1a949b19f8e26c281cc78d1a1e34e476750378bfa1662698c3b1204519a66988668a06b1a347ce5033861240c6146837aa05f0a0c6dd4d9d8b523fe46ce86129c770c2471d8ec8a05b0a4c17d8ec0a0570ebc6de502981e20342813c2710609) (q (ReplayFast.packedGroup 6 0x15246d388308fb722142af906d0fb536562f187ef11091bce1d087b6832307740a888710de6352a00bc0170321364e00b8e269adb005c7cf4821802e20826a7c0171c69352600b906e8dc3005c3704d41802e3f1a69ac0171d2d349e00b8d26899b005c2664715802e1c5237dc0170df533e600b8e1c97db005c7404acf802e37ca544c0171b690c0600b83008f13005c3c448f1802e364a232c01708c9226600b8d989123005c6a7488b802e3522014c017005101fe00b807e910f198c0c7487b8ac23dfa43bc153219d062e1de818a84fb005c13e4875802e11446a0487182a204d240ece5d09ba2072437c39f1c3116fe2f285be8dab17ec36a46f18cbe1bc22eac6631c490fde2ea83f690cf18fc7a444c788c6131a23ec54b08f9218631d8d348dff03d437f406f88d601ba42dc2db204d1df61e4877c90af096c7b4485381ba3c52271c4e31c95212e2fb8a88862f036c845411f862e047a41ec1f11dc91b562f386d48e97098c3a546078cbe181a41bc6411d1d003e0a9800e905b17947c24829802e115413f8dca856b0cc415a482784d23c6a40ec1ef1d89206e2cf8df4856f0adc7c6481187420e7446e4669873219a2406c67f0df20c2476485bd06e902be00b840b09c2366423280af092512060ba84808ffb355486c47f7839230423fac54f1ad11efe0ae815b0cb113162628dc1095a3cec75947b3861e1eca293c0170a4d1ece3288ede806f00dc4918b1f0a962b3a01bc0370a9e152448a479987e210bc20047018056039c34346ff894e0342340c07700ea16d21e6c0cd0c1a0f3470345e18c82191c58945bb8ac2159c4c244b384ba10f40af848f81da1a2a239c5e7050a0bc4155409b804200940c9407182a604da037c29b0196026a036c6ff0e021a043cc85450b7619aa035c29905cd00e600b80451bb900de478854d1589005e259801680671b643ca866a802f178400b884b0bc201b4035806f00e221ec2aa855d10ce38fc3f440178bc2005c406803310520a3444c881107260c2444585e30f7e1fd476440338bc2222c01985e1002e203417782f1006e1fda019c5e1006600e42398837098a118c24744738bc2222c40887b31daa178444588990bc6196c00b880d0bf620440358033007201bc18287f7073a0a146908b8319f22fb423987948f67178444c8017101a0e943fb87fd0f7d00de01980370f6520662f1902a9023178440c480989aa15123fac78d1a720dec0be887a8f6306ac0cb8bca8b93197c2e445e1802e01ac03785e11b2a0c122f0c7b1110e20242f082f10fea3f941d28827102222422f0c7b1110e202444885e10eda343c77f83b1103621822f0c7b1110e20243028037007240542c785e11f59206e2ab8876902f0c2474948118c820e3440487b11d260c241d488169013005c3d8880890070e4c3f747fd9a421fc67cc905a8fdf0ec482b47b3874a0af23d8c7b310de1ec42a9882c8f671ec46b68033007220b47b3883c8f631ec442b87ef0aae1fc4829854f0f651fc631d88748fdf21bc42990ad0c76216a3d8c7950ea2215c2f185f7006e00e43d8858f202a169c43785f10c261fc417887ef0aae12cc40847f1802e1ff42ab88028f631e3469c87950db2215c00b886f0fe2155c3fe900710363b543d8905b0fdd1fc63c68d390f2a1b6442b80171006401c40e8ed50f66416c3f8485790de215c2ab8870a0af0a348574671872e19c2803c3b10ed511ce239875e9e8f051c1a84e418bee184a430c8611dc2209a715c29907923b026cac037007238aa3bec2991b6e0c4c6d082550c9e3e8c3be401780da01ac0378071002d2f966278be5033e32626c8c5e30cd531760ef8c0a908718bc280482f8c6e13fa1f2cc51200e326a172cbb51892066461c403582b6317200bc2e500fe36441f28035079e00dc01c80170b2209542e88fa2905b20b42ab882e806b0f94172807f006a210c0a3906490873654172807f107b20f44214d9585ca01fc6c8883d10f5364671f83e49087214c2b08842907b20f42ab8555109520f641e8866802f005c13985cf202920f62ad883c8f9b15ec66243e585ca01fc7a3801307ca21bc3e64d6d806a00e429a850290df00d401c85351bd11f562f18d908f9b1f342af855910cd0f9643d87d50aca159c42983e5108512ce18783671c810f9643d8da110de17f432387d5007221dc43a863b07ca20746b6835b0fe238b440843e5831a36da1adc3b306120e4c82b42e5808a010c024835b05ca213c69d83e510fe0f3c3f485591b2a21aa172c35b008e010c02290dd05ca1fa21f2c047008617742ea82ec86b7011c021804509660d6c87082e5879e0b941a883e50409438687087d10ac21f22870c5650ace21021adc049008e011432885290c6e0d6c1e790e10abe159c42250e18f92437e2ad87d8896701240238043008a183425982ed079e365486f85650abe215286fc7d10aae1f6286ec55d10fd1f363f487d50aae1f32813c0f3204d111607a84448dcb1b9410950db830e0c6c3a34445888a129c26842f98c1e10fc17c4f0380ea01e478180b29adb17ac6b650d989d618e286ac8e921aa435e470855711c5435671f88a10abe238a869c7350a610ffe28883fe9e4b087c02b8f248d9f1b3c09a41fd81e607f2868c2811b611ce621e84bf0e7214c2372c6e505ed43360e390cca19f) (ReplayFast.packedGroup 6 0x37e2e590788017037c0054bb19762153c5d8854b132d1fde62c8fb319c91bde0cd819718cd088e13d822287cb1bdc1f241319bc204c43fb8de2a05717742555027835e06d40ce8c38a02f108469a4df99c4237e27f2cc7b03ce308a231c4631b91002e0a8800a87ef348c1fb8dc89fb30c448434c5998b23f645fb819919693f1e0d481bd179131660cd81b51f8d2ec64ba854d12dd0cae1958c59036606bc5d84bd987c639621fbcef107ed2efe5df8bd918851ec67f287b103322ec25ecc1ab17b140560cb81ab17a53e367c68c0698b32fc40d58c589c873bb41c28e42a00f064467d4fff8342326a7fbc359095d3fc677680289bc304c46394c6d83a631b237bc773188206645de42e58dee0b946f0901718653f963d88c349fb72f340d58c36977f065c0cc8bbe9fb306cc0ce8bce9f9743641948df89acf09fc6b34fc783622f5a7d9cbe7034a326a618cbc7035630c27d6c92311ca0e4c46c4f6998f633a40ee8c9a8657335c7b48c44822705b4089832b21b131866308197196127de2e789f69f47172c81e4f4991323d227cfcfad1f3e3e8c5d681bd18a13eb67d681b1035a06d45de4fad9fb606bc0d98bb49f4706ec7ec8be69f3f2f7c7ec8c4897d3314c5f4819f19392f8e0cf8be29bf305b46fc4f8d835606bc5d44f85861e0cda7b4c1b917b53d9e2fb90c09e9342840144d0b8c1e342a379c6f300513c862f185e720f53c6e2f18ed91e0318fc8534da588aa36925f7cbef1e013c5647884aa97df03a45f74f0197de03b40728be2975f00b4017802b175d3b9677c8ef09dc7075c6044c6d839a31b2665c26304d2332a764c04704e201fa762c237005100d66e580349d7b10dc2004d678086359a66ac04700fd2fbe66a80e301d62fba66acbdb01ce335269dc8f11a75154629f85509d77010c077807e8027112c0094d7b8bc618ec6bd401381f6004a752c60b1ffd3a5e31d88249b8f0124221807e90ef0fe428046a5807a21da009c0131b8d064608581908253055c35281289cdf0f7485e47698ed239bc7b74e938c6a18b41aa4e8f8d523c4a740c3691b2508ae1328f210dd61bb435486c1045604d2721ce430051392e2d487da9c7722bc05489328def0b940d886f69c6b02a47314e279dda0f0475e4e259a1a3ea41fa80271f6537860d081a517590b966f082e480170b3c0054e1d839a317670e81e318b9387660981e918d5381e7038e709c3316a476d4e07883a094c03f85a305020d4a293c64f1d4905be0b780ff0a4d37d61498ddc9be716a42844ddd8be2177a338c2890ce137562f590b09ba3043c73640178086005a6e5c15902ba057c62340c3803a050c06740978122025c174400d82ae0c8c0064001807a0bac06180010cf920ce4198faa9b73121407d844b02d23e6c785823900fd12262448e9e9b6b045c76e4d998cb638ea03cc07920a130ee61d8c9303562f42098c1311bc6071c0e78c1a9b2b05f44b24cbb9fd625aa65cccb9197611d45e84c4b833e06646254d6781e601fa6b1c045008e0d42103cee3040e0804078807e84eb011c13a807e904f056c4134b198996132403f4a399e7e157c2b388f8860b155c2ad88f680fb01f45f08cdf036e312a03ecb19035a28e203bc07700fa0c126a8c395051217b42e44d3d8722205a58cd0ab18bd2bfe14683b106f1142632287590e9a39542ca85090ca90e1618d8187070928e662581b1176d26ce32f8d6687930a147f8401180221002176c60b05320f2412a8db70efa36e404882ec911f10e4200488584e60f3c2ee88f1049e3e8a429c25510a5220e2fe85f714712206328864f0f1521ce0848eba90db00ac0728dae827300f409c84331ba920ce3d98ef688e317943a884710ebd20361c9880c8d9f057c13490728d5b1904324864710650cce187833285f309ac17c400b84ba1ab434d80c10012002c36740db81b6374418b48538c123a1421080cd079e0bb414d82971a6a00a40a18ff6908f05f458c43778c520dda419cee115fd20c60af8f288cd305f42a68668904b116c85685491ac5085e06282170409205609f8215019234d2409cf011a6900ce2f483a10a9e00cc68d480790a61a7412047f38bda1b6439380a91a791f6e1788fca8f6f197c81b4729825e008c11e46f391320fea36dc5ef0cc6177c6a8829f080a00a2162c63f058917562f3872889a3152472f43a78bd20e9a1b8c44b09a10ab615686db1126216444785810bfa374c41985e90baa1c943938d0f0f2a363c43983ad0e8217a432d845b0a9242b43a4866b0c3618fc1b88545102a20940b98da88db721cc2ab88928bab21cc1d3c02b0062116c2a4847e864f0e6424042c5805e00b41c98326855b0ab444142958be20a541d38fd5047626cc16242ad910a21b4156855b108d0ab644085d510620ab443645d58baa09243db886c8bab1f6c6ca87950baa1bcc85345d588c6178c31f88130bde26cc2ea87f3100e1b6c3bb87289b2b1b6423185e30bde175440387290fb73b543f94729805600bc82a46db8bf6178c31f88131a8626cc2d3904b0fe50ab63db82490bc600ac01780310a92116c23f87250e521c9c3a086db0f2a3664856838d0c3618fc2a2881302e60c447ea83890fe60a0c14c82ad05e2201a3dbc7db07321eda3edc8810bc600ac0178d95100e1f6c3f9828905621b643ca8d998cd6)))) (q (q (ReplayFast.packedGroup 6 0x12dc416879909450f3e6e183cf21ff2bd4712c55b15b10f3e1e78a85951a156c54243cf8bc60e643f78a1d0bee193c75883cf04aa169c87f855b1c4a2bda87fc5e307321fbc50e8eb10b4e09541e7864f0bee2b6c712cd7b05de41048168fdb1c49287650e855b14450fe61e283f8a1f729f478089a2a0d3169c77c4f058f1a1d043c9865b09aa1534782500f90ce292a6f9d06907d90fe61fc8dc3109f2bc42aa8b22815f17cc05743f9909e0fe2019c2890065213e6f98a8b1be6213c43fcaed0aaa2c72427c3990b26178c427855510fe2c84327830f2086410431d813f0286094c807824d0cce1e54393875121fe151c2a790fb159143f63ed90fca1ff3b4c4f98d7f0fb6349456450fd875227ca427c84f15de2ba4327830f2086410431d84d502fa209409f814304a60934559855321f713342328dc89be73ea46f990f98aae40ce2b08ae29e133b4c4f64df38732178c3f785570ac237cc50f45c78ae22ee21fcc5c707f22a2e545855515410fe62e3821907f20e64819839914e62c7451b863f0612178c146868302e62ba458e820104063bdc78483e50aa615c456484b7177140ce26a854d02fa15540368a5d206628822e3c5c71f53155c2b08a868b8f08642ab864921ee418c1fccfa91a1a40b4010802501360fe420283ab1c4a02e42e685c705c943de1cc8d3d0fde178c53650638ac2287a7ffc39f0732292a398d0630e623cca4d9c45b1365171e7ff8dfd20f10dde1bb85c6a1eb16a41d090f385e235ea878ce1719f23882877c6750e09135e2c184d70ef543ae8758860a1db3fec875c2cd1fa52bfe1d88afe9a4f169c69350e99afe1c9c3ca8d90a1cf37941f08d70a1cb34946bd50e390a622127c1c2251a453bf6184863d0e8b19843a24df989aa3fb26f9c64f04aa41026ccc5a91af5104632a825d02be0c242088efc9a3b18ec85387950f261d6c3a68ce6891f057c219848e99cf16a43b3850d0ca932de1848df2993b18fc6cc4bb397663472629c63b189713544124c439886066c0d08c529887310c0d68c9c8def32dc37b8ce697f733bc661819917f530ee3318df8976f30ec6258be1032e2eda68ecc4717ba067c6474affa046347457f48139f86204a2e7c4af0b9e3e0a870ccad18be067c5fa46f391e21bca43bc8230f1621da86ec38b0755433e64881df18ed43067f28c9303d631aa85ecc1f03c63242854c31321513cb62248f2d04e942a667c838a9d5b3f3c854489191223ab285ac44f04e9406637f80211ec93f960ef81e518f132965ea8cb3054e329271bc8991c6e00a2608cc111fca40625efcbdf034e32422c8c5f10b2142c603c83ec9d0f0e643f742eb8c7e0c24341400185d6000433e869b00063a1a857ce9d08cd0d661ac822111e1236e31784fa8f3b0ec43ce438f91ce236c1c788c4a157178c2f388c4a143375445e5097924e2044463508da18e29441cc8a7e9d3f03ec74f507984aa0d42839d07920e5422e1b383ec9d1f3a3c35b489f913e0ed43ba436ba18e23721b4c36b06d201fa4ddc3a1137523461cb839d11a13e6e7cd8969076a28627cdc3b3212d33263d88cc904d22eca047c08901723e6c04784aea0f72dec0cc8b38986330c463d4f8d9f1a308a83cd07b076641e27b4c3c1040130ae2f582890d05072e0e58f68982330440e881cf1855304664481d51821072e0e581d1038e32f20e5cc7303963222843d08719ae03945f3508781d2038c5f8508380860124256507f84a600a283dc96507622512409c81306a941e61da8a14a0e72a944d383af147d3e0e2ec80989dc7178c7c18d909c3b078c6104c5d9c3a31740e98ee2967b41bc5ab81e3167941be0e681d7167540f683f89a896e740f45ab81e516e539b608a8e6ca0cb34d41aa4e838c7635f243dc49710f500d60aa80349c3b05cc70e47db8bce1f6a2ddc55b0b75096e12d8e82832b07e40ca505789be42827cac25b1f29138e23484e2814f17940534fe78bf63f9a82ac153210541461d9908c85f303b417c435b8c7e0d6a825c5f5216935063268d40a07b07340ec8b6298932dec0e68b6896972d2c6248b7aa06f075c0ec8c2a9fc3075c60d4cd39fc2334a813c2051f8604540144c2d978606e46165015974a06e46004ccf8c6a3f2a665c43f0b6133266658cc904ca333a182d015060a23e42b08904a02b243c48c855512053f067e090150ab6155c56d501595ca158457b4d799aee35e472050138b661e2a7ffc5271ded1dce3b98cc29fb7172c2e882e69f6734d48094c5182aa0492624c1af032e2da25a6cb451692183c5a642c18b120b025d5cc4917563ecc628819b18813ece81381a918652eae6248bab035a3ffa624cfb31892409c6324fb3975633940cb8cb4836b3ecc0cd81b516d13ece5cd819d16c12eb60878ee70622064a3b9cca70c1e331a1f2c3e50ee62eb45e481b918652eb60d381a317592df66958cf907952dd65ba8b6d0c1e2df211cc2391d71378e0de81a9179537861c28da9025d35866038ba9033e306a5e7c1a3179d31d663a81cd03a631ca63acc9b03be31ea5f1cbc903be2f0a2c8c2350b212ece7ed8199032e2eca5dccbb9187a405464b4bb997c640540cc8bb897c72f8c6264c6d98da31d25d5c1bb204e068c64847b18f6235823b9c77307ca06740d98baa979f06e40dd8bce98cf067c0d181a117ed) (q (ReplayFast.packedGroup 6 0x131c19243d3965e2ca42d48b2c86f30e441ca89c485730ae410c8273878e116481f8fc31d6a026c08a88f110a609ca15ccda705710c9620e83690a0d0ae6235828d0822086415c83c5064a05f41bc8b2d161e2ca456985fb0bca13542c0854b13650de651d8deb076205f414683d31aea0d9c3cf87430df2211c3ce83790c520e347f683330476274a192cb2316362c542f08ac7064a0ec42f285a9063a0d9c6bc82ef05e237ca208c41108d7291451585571469104615c837b064a0f4c0be8b0f15a629fc32284d51bf2431c77e43d38c8234f41acc55714cd0c965918af914e2192469e42b996162cbc2ab8b1e82f318ec32a40998c821924549406d80da0f3c04c8aa5155218ec2f18aa10a9a19943ca875b152e13543228179049217d42d48d970a1a16520bcc3c5043218ec2f18aa10a9a19943c687410c9e213c1bd8a1b14a217ec1cf8da715060c0c0b9820304023d3477b82e507ba0c9204cc09902f1085e327884e82f32a442ab8a9a813317dc04c82490b8a05e45088a93151a18ec2d4854d0faa10446be417982f20e8410b8557201e3b4c4e442178c8e1e543c9875b0e9a155c54e863b19cd05e63238d1d0aae2a7204cc37b02f22a4c5248641073e3c043ca87930ea21d3404c864f109e18241e282191f86169c7a285a1049a3cbc20e881500fe2c6406285cf040505e61bd86490aae2a747ff8a4b02f21e543c986d90ea21d3404c837b1496193c4278a13042e27246d3905b1501026631d86090c9e17dc2f183c5043241f432b84b506ba11ac192863304063e4404c42178c9e213c30483c504323f0c2d38f450b420934797841d1d72205403f83011632031410b8103095e050c15c835882f336442a6854f1b4e2a02036c3cf02f20f1410c83990b8a0f4c0368b0d16122c0c5168afb0c7617d42d4828d0a9a35ec3348411859a2182036c06d13462c7431d84d502fa20946d38acc80db0e640368a3d148628dc2fa864b0b5218ec2a690a71b2e1e542868f1080db178c1cc828d0822123c31d90a70f2a1e4c3c6875b0ea21d343a08d39100a01b43c190ed1027369c5654805962e16a487e8d9c891f17ec14685e307322c8459385810b92369c56844118bf60a342f183990cb6104431d8645214e1e543c9878d0ea21d343a08d39091e3c143c1830914a629d42a985a91361123e58b8cb714e510461cc90fb14fa2c843c6830902fa34e481843d3910620141e98a2715ea10444d143d38732178c3f78a290ff61ffc5128a2307a618ec2d4854d0f2a1e4c6bd88611b2e1d6c3a8874d04ba123c3b34805873219242ab88051462375478490f6900b178c3f784d68b8b0f1410c8fc308b240fc04d81151109135e3248a2f1a3a28ca0bcc17906f6193c42783990b8a2c2451684d714d117161bd85c513462c7453c88018c7619142a683091e0a0b622e2c37b0c9e213c1cc85c51486282c51b863b0c8a0c247828f008b8b0dec1cc84d714fa29cc31d84d502fa20946d38a5289af17ec14685e30c120f1410c8fc30c7e0c24341817304060804062832506d20d0420e8e84864b03241e282191f8611ac2838e71113105e61bd864f109e05e41928a271346298c3208d3c864b0dec327884f0732178c2fb87ef14521fec1e987ff1406288c31d86410f260c240be86e90e9a1a0c2e2828905220a3c64e84d309b2136c33986bf08d60d7432b83250b5a08b2235c64f078a08647e184d708d211ac4098fb30286094c47844d7878a08647e186e30a0e135a371c609201a12ac2d384b51e35141e06280c90c9e0f14210841d102a3ecc126807e89af0dec30483c50432085410184af1a9a15dc2b884fc86f7193c1e282191f860c3c8209043027e094c126837a82f31924327884f02f2155c87b8a3082f31924327884f0c120f1410c8fc30732196c2f187ef0aae28141e98a330c7e0c243c9878d09ae1d3469c81790a0e196432a835d0b4e3d142d08253049a108440a881306f72c640a1817b91e2353a0bcca050612201440083c504320e6464e85c50b0a0dec6d3817302f605e410182010cee3d340a18ef70dc60f94775857107c20f741d587b117de2ecc150826905ed213e752885280db0e642a684d502fa01b41bc47458c4a187c31387450a89104631d828d076219a2207cd231c2608d405743cf879e10444278b09161e2a5c432886915be2c0c7b38399081e2c3225cc82d0c220ff4834440f8b02196c2f1863b0b52190c8538d7b0f2a1e4c3ad87510e9a3fec2ca86111ff2195412e840f097212640af86870ebe1b44146828f0481213e6e18411079e2a1437890ff07322134424c5fd0ab6212457b484d8bc6191c2fe8adb107e20ec56a863b0b5215348538d7b1b2e21843ca879304ba1d6c3a8874d0b2a123e83e848f1ff121262f1863b0b52429c24dc7950ea21d6c3238595093641f2378caf30ab62b5a208c6f1109e1bc41e7887f15160e6420888490e63178c2aa8731164121262aa8b168823178c7b3865b15d621344248aef0c9618ec2d48d7b0cce1e543c9875b0ea21d342848ffb0b2a18442088ff88f33340c2878c808de3370c1e790f91f520e642ab83f98ac219245728d1d15c10f3e1fc8ded079e2c245878a9715be2bec2f185f9073215340be845d161a39a43ca878d0ea21d0469c854506ee18941d686f10ebe40bc51644a38bf2) (ReplayFast.packedGroup 6 0x3b541dd863b0c8a040c2a6866504a71e4c3a68207878208647e186090626193c09f817b0b4e195c1ae835306aa0934129859f02862c6478a4103898e178c31d86670f261d343ca87510c8a0f0410c8fc30c120c4c327813f02f6169c32b810306ba28dc1a9835520fa094c2cf8143096a3c52081c3c104323f0c189864f027e05ec2d385e30c76199c3ca87510bf61f6c08189f282f7193c6cf900d1e8a104420e824d030e050c1034103878208647e189c10206361c10185dd018a0c9437141038626193c09f8d9f0bc618ec33387930e9a1e543a88645078208647e18609030e10442d38d7b20fa195c4d882ef096a0d742a98fb102060d4c703817a8823193c8068f45084241fa1ddc609092e10441dd845c891719dc397445d8aae290a1ddc54d06da07142ab85fb0c9e178c53e850713fa0e7c4338761050a0bc47718795077635f436c8709087e416c849904888230f0410c8fc30c1228cc53788670f2a1b6476a89ef20b6104456243ef8bf216a480143c98c76429c6bd87950b521b6456089eb20b228ba1c3c39f074226fa1c0cd211e0227b218cce791cd2397c4e840a1814219ca0b5c5c707c9034e036821907823b5406983190746366c1c28173070205ac1c383a10792156c2aa89e887930e841e486f082d7385c141816b070f0e1c2aa86bc870f0fbc56e416b82d60e1c2ad8fbe870f2b642ab8aec82d7153471e8ded1096178c6c8878d0e8205ac22e900b0e9105ae2a68d910f261d343ca87510db2178c71e884b070e3f0431d816a870f178c4ee8a2105e23e0c1554381870e0e042df83a113e615844ef43879c2e0a7c71e848b070e16fe6e18b228a97169c3ed448b8b9e2bd21c3c84b0916152c2b089df10aa2bdc1c38a228a972c844f98a3705e24392245cae5108a276450f838785e2349c6bd431980da034c76a83c104320e1c18c848b0a96155440245a194fe0e6c4ff454b94b60e6c4ed448b87420e7c4e3855b13790c66036821907823b54069838706321af441d854d00da0f0410c854b0ab636443ca8a6913d217e42f185530b4228b414c8d431a46102c85285a71de2389c78d83e1096a122c17345a1850a0bc43038595970a0f845cc454b8a9a36443c9874d0f2a1d442f18a5515be2b6c31f85f702d719040b543f99b221e5436c82f1055e11cc77180a504521c8a18cc3c10c960c642ab83f8863315346c885550f261d342ab8a5d15de18fc32285530bde348c8518e131de2389c18c862f07ba0d4a1c3c387098e27c41cd8a70898f0e841cf89c0870f0e1c52f8af915aa2bec4ef8af51e0221242f185f90f2a2bcc3a884c70a962872263cf010f2a1d4469287da870f173c1c38b2315d229cc4f987310bc617e478084c70f2a1d4469287db0a9628da1c3c561070d152e14c8dba870f17dc3248ae715ca295c4ec85eb0c763c043ca87930ea21d340b5c5531a4a26c2069c06d1daa034c71e8d9b02e605ac2d0883b108e1bc42ad8b0f074227a20b5c38702d50fbe2ab8af08793155c4ee43878aae1554578874515dd05ae0b583810ac22c8c1d089f287032b9c1d089d882d7173c1e485c520c615847908ab1155e27643358f9920b1034e0368ed507820864069902507020e1c1728de102d642c21c0ced5204a0e341c085a107de2c3c56f8b0914d22afc4f4854d1b063c021f7c5a11c4a36dc423438187c20e341e083810aae0fbc1fcc55515d90fbe2aa8f2104322bc45588a5d1566277433580a90f2a1c9c36c8f691cc6416c77b83fd14420f943a3856d105d0e062e783f90a963e843f840d380da3b541e081c502e6061c0c480d31dda0e042d0859500520fbc2df86f1100a0e842ad89e8900b299c1cd89e68de32b741d089d68b432be44ef83a110290e060b985a11daa0e043788b23102227ca378cdc30ac20e7c52b43819daa173c1c0854b96462ba4564880513e50e066f287f081a701b41c083e1071a3b540b983c1038a034c41f88150b7e152c26c884d1c4a211c76186f0909b2c3c74b8abe8de3370c2ad884d0de120fe2d085cf07f23b0c3f883c9946e2ba456483c913e51fc62e290630ac23c845588aaf14ae27643f8866a81a701b41e082191f860e3476a8189030e05cc0e2802907de034c2dfc8150a9616fc41dce25161116fe79085bf0d7b370c58745bf8a9a19ac3ca87270b7e2b7c55f8d7f13d116fe2a6866b0f261d343ca87510e4e18ec2fb855b0c822954556883f1076275c41280a90c4a136c43787b70b7e1efc109828705161af2423cf21108e2b745158abd0792279a423c54d0cd61e5436c8847145a2afc82c89e8908f156c50e8aad20b2275a40acaf915aa277c55a8af5100b153c87440d387820f84069880502e6168632585550b421d1431f8a58900b173c1c0838d1d820fe626383f91b9a2c8a1fcc3f90e622ba23a2c63b0b4119a631d85068c97155c2aa8af08b4313542aa8557104a2aca069c2190782034c0c48fc3030e16822e7d033163917164f88a3515ce0f2456345a1913200a42d0840709fd034e77b8d4d00e6034a2d0c56d1dce3d222cac8410ab621aa2a5cb0d0ab62b6a283ca7d0c7e2cba263cae10ac22c5a247c0e70e4511ae3a08d390f050abe2f382f1050a0aba1e4c4b707910ae630c874480db01b415c8aab152a155c54f43cf834e32b215cc3cf00da0ae2208cfd11b82))) (q (ReplayFast.packedGroup 6 0x2016134826319e51fde3fb89668fff38ec4b947fb80f61ca23fbc17d13291fc61e18f0c8ec31d844d147679a16341a3b0c601131226944aa89651002264a3a3cdf51de11d1630089a7128a255469e89648e63153465a43f99c860624014438787f20e1a397c65120c91c2677b86510f1d10ae2158be48def2efc5f446f183322ff21e4c4dd07911b967f881928dc71b8c0d8819b17811b8e5e181a518d5095e2cf82568daf06cc0d78ba28dab33f465581a517e51af61ed868187a21782335c0e90dc90fe61fc81ad1fad16fe2df8b6c8c970f4486e46138a4601245f6437997ee0de465a4607807a4152300ce3f00ed17863fb8c591f8e2f7a2e7cce903322fe2000c03b000114ce32985328b8f3cb42e2c59f0d0110ae2158bbb033230fa215c1ab032e2f520d0c1a119190f4e1e9842a8b7f2d6c0cb8b448a272d940cb8b48806b00d46e585128b433db47fb4415882a338a188c02d005e3152156c2ad053e0c4226bc43d09ad1176328845c8a973b8403b451399b6055c0ad8c4e89af10e4680446999be32b40cb8c5e88bb051c73e8d6e88573184670441598c632ca1fccc370336311a0d0c1a118890f4e1e9819b035a30f21e9cc97034231321e6cc430ded0f2677b84f50a490eee21e868a870f32a462d819719b10e066018197182d0dee7ff8a7086f3067c632435993be02a455a432585e23b8a188c39913750bf652682fd02fa29ba17eca4d14f6281c1cc8afe855b0a7c1bc8a4e853f0e6c1c8839f13990a762d08811073e271a129c50d0a2a320a128c197180d08566148c8519fa33ec0058cf6840f081c10a81b3033a2f2a10acca703322fc2103cc8d19ae069c5ed417b99ba05ec0d9819d179905ee64781a717b9034e1f2837f18d1027e3a1830280ef034c0368077013d0296054845b0da901de18882190782385c1d18e3d1c463f0c2e8829f053a0e14014836706f60fb403b84071f71027e069806d013e37b410a8ed521ce05ec51d820704a60d6451d8deb092e155c431885f161628ac40289e7160218f42f3828505e216042d48e411d9a1dc43b7835f06c21d643a686d70eca1d9c32a82af08be10cc20a80a51d19081e57c8b1b163e29c451a8b1513e218f42d4839b0fb6081c3b886290a1105ee128817b04a7155c583417b86b2439c76a8557161628ac4f3864102f509468738ed515f22c6c58f8a71146a27c4324817b8c7a05ea103c2f10bf6179c31e86451d9a184c3b8876f040e3fa210aca7f165e18f45878645164613546f68b2d21ce29142fd8ed50b4227fc2f382f102f60f4c59486131d9a16043b7876d0c56081e36b832108e505ee18983c104323f0c3278207027e1e1c0bd87510a95040e013842a813f01b406981c5013e3b5408189a3138618ec32083f90f261d34103821504a2155c22e8a6284a329b41c082ac820701b40698ed5013e071408183cd070e429c3ca87930ea21d341288253042a117453289bf140629842d487da84a73b541c383cd214e1e4c3a687950ea20f0410c8fc3042e0eec19242519daa0e1c1e68af714be190410382150702288a081c06d01a6027c76a86490206155c263821504a20f245374215878208647e1821484a30e0426b409f80da0f0406982191f860c4c76a809f042e193c09f817b0b4e09445168b09161a0e1c4f485fb21e509460368ed501a6040c4d189c30c76191412983f8813f01b41e082191f86027c10ad0db019a35c4306888505fa08542348b19095d040e069806d04a2040a283c5a70821122e847909e88bb1534441836d073e18fc16c85570f2a1e4c3c687510e9a343c76a86ad1aea11741db8a270ff628943ff8a290d1e178c4308d970b523fe47e9825d1e360d847ce445d8a9a0b643ca845d15fa278c2c085eb050a1edc6d38ab888bb153416c87950ea2178c22e90eb05b21e5436c89e120b6369c55b445d8a9a0b643ca86d913ca416c6d38aba879334745354381910617841c0878d1a1e35d43c987950ea21d6c36c863f0cb60f2422e848b13da2bd42838da71585141e142874d1fba346c1668f2b0a26143472a83210cb1122e2d48d1d0fb6277a22ec3810f2a1b644d189ef20b6369c56243c996222c4c4f582f11b4e0f22156ca3109ae288a04fc06d0782117476a809f141629f453a8a79138e180487a409f8a9a0b643ca8751013e2c245168b0d160627a42f18e4a813f153416c87950ea21d6c3c9863f073e196c26a809f148628fc4058a3d101e39542f18ffb1fa617d42d48d97061609741208f1b0a5e40d204fc4d50a9a0b643c987950db218fc32d84970a0e3fa4186830b013e369c3008581139e0ab456689f9050a1eda156c6010b021d443ad8ffb1fa60b2c17887b713a9027e300854d05b21e543a886d90f1a0e7c32d89a3055a22544fe85e3050a0bc482c82af0fb63df430a809f01ce10fc22f848a8a0f0e7c59289f520b2204a22ec65b15f62c745908b1714e628dc31d85f50b520e7c4338d7b0f260bc428489f3060e388a1fcc63b1cd2199c2a685eb13d90f3631d863f14c90eee12883c104323f0c189864f040e04fc320817b145a152c4f44325870e125c5868af71452299442c885d13ca17dc2a6863f10ce0bc46be8ee30f2a169c21f86d920b60fe40a5817a84a30f0410c8fc321b603341e6900504a2062481384211a75040e2f180d300da) (q (ReplayFast.packedGroup 6 0x3fe432a8269138d02962af8b2e813f26342af8559161d00462a385e30022027c26e80a5132a25bc4cc863b20a61e54393872b0eb61d44770896107321fbc4a086510a42103482e8991084a029c4bd40a58022027c26e85e30a8e029431d90530f2a1e4c3c6875b0e9a34e477081c30bee41442b38a87084a194470c82488387063c5508327146e19441e1878f16e620cc6f440a58bc62c842fb8ee1153a0e6482883b31b22185c30e9038813f178c2a3809f132a25bc4c289990c7619142fb846320a625ec3ca87930f1a1b643a8874d1a1e35dc1d680a512c20e643f78d1d128226446dd8d0d1f5e0a6c80b40a58c8a276c4a9839f1a3a264476a82ed125e41644a0409f8bc6151c04f863b20a61e343cb8d0f0d6a02942fb86410aca35dc82881d903ca0eb454689db1daa131c1ac81c0814b151c31d90530f1a34e456480a5031e2a847f58327146e0f0c43d8f4d197220bc7d5816b03b2135c64a40a59592151c31d90530f2a1b643938ed5077a2c1426389f31afe41645748a370efa183414c8de5162e0f846ef8860813f2bdc2b28b20802337b42a381c306960044052809e818316a43288eda814b151c31d90530f1a343c0608651014906863288521081a417412784250341093e4a183b1049103063208d77075a137432887b306ce0c3c29083530b9a171c2c540a5879237a204fc1c312ee027c77089d8813f116c3f387eb0c76414c3c68d390e821e5439587270a0a209431484db09b23b844b5839920621e0c4a58289051e0a4449b86790cea19cc17d874f0d321c3c2b484a31d120302008c4dd0bc625cc4d5855b0bee25fc2718425133a16040088967073205f43f78d510b92027c4a3893305060eb430682fb1ca2194417380cb0f1e093c0a28028802313744b9855b12fe10944ce8581002205cc1de89db1a66255c499839f014a36dc4a340118b0217dc3ee87df12e6178c04f83ad13b6255c433848b0f2a136c26c87270f6e004476a8932813f191c3ea8d770c36027c3cf434b838613740bb855f0c4a18ec82987950e4e1d6c2ae84b3074e20944e286210c52063c1a5887b1e9a32e40ec8c95192e135e23a8bc8869718ec28285e3075a0f541ec83d10c9a0d2c77b908d07a6066c20a8dcb070e384426b84bd04d220ac345434b863a37a4419834b16ca2d9c5ad8b5916ba12ec25e8269007e20c2326c78f0a4626cc326840d07320aa412444b38c76414c3c9874d0f2a1d4428285e3107220d45598425159617d42d48d9710c23f4c7fc84b30c21271e0af83ba938b3b840e149c18e7614c2312c17703862b44312818f15520e646c8878d0f2e1d0469c86b513c51896568845b112a224c0bb84dd0bc637b41de89db0cd2414c41287950f1a136c26c87270aba2bbc2128b271efa004423eced513f9004622d80a908fa0a2c143801108fd070e0e189e50c76414c3ca878d0db21d0468789c71182155c6bb896d075a189441289c502e6276c6998951125a416c6db893e8c4b155c31d90530ab625e41d685f70f2a1d4436c85e30c4a136c26c87b70506279c4af83990fde354449f892d0c1a36ec17d82e71382261a4f3c3ad0f9e1f2c1b689db12a23b54496905b05160a1c87783b6938f1d044f2863b131e25dc26a8df9104a25ac0b983bd13b634cc4ad893720b6271a4f2c9ab13c3155c4c541c382ee278431d90530f1a1e5c3a08d390d6a157c2ac8abf0386063c54b839913c70ddc0ec8c951c5e325a0e1c63b104a134c82987970d6a0ef44ed8a69073e3b544f480a90386048427f49e18abe1564586498d931a26b24eec9770aba2aca4edc015074621346d449d982ee32ea4ebce3f1211232613988c893ab274c48785591231274e2af85651209274648b85571219273645488a70aae22ca4e4c96f1fde25ea4e3cdb7129527164b6895f1fda26124e1c55f20d526364cb855713190aa62fa82a8938308fc4304033934a25c44b28033126126fe1d48e58937b290c1d78aa89377075c1c0493d927a1bde1728bb90dee0f844dd40998bc602624ddc60f0f6126ce86781cd03a631ba4aece6912e521ae43590c103a631c2417d0c103a6076441748cd91ca0ec4466484f83b207b4427495585ca24f67a6887a925325cc25b897e91fb1904848484f909e307a460c6410c92262a04cd05320a21e3404c909c910b190432b488392ee12dc4c1487f83b2430243dc87b03ca07640f68c1290f721ec70e8c9290f707340eb8c1890e73f547ec486f8bee180c47e472f9ac61cba175c39305d508ae0a7822a9043154c410486b839a3f92231c50510f5029e16480a687ef118c1fb48698c12381a432c0471a9d218e1e08de084570744115413982a604e240dc44910351a9621986a4904317bc41046718bd619c2006c2650019217e132887290bb09244608397123521664bc855b130906d60da8b7b16ae06a45b848539aae0ccc1a8864f203d213e60081b7174921360c78e9d1ab5212e1ca83a112d121261b38332908f0f0c68c483f831e0f9241dc39b12b118c63188cce905f31e45e2819918e1205618986511cdd204e1cf83a112511b5e7c686d7202920460be896687030e0460f40d781ae3dac06a46f18de233c23b3c76719f5203e1cf83991299202e5e78bb5034e30e20d0c95d076224f20cdc80b0342066c0d68c349017334462b81971945) (ReplayFast.packedGroup 6 0x5ae4bb89ad1332149c49b85e90152360473140a59106269a03ec84f00f902668268a22806b004404c83fd0a8e13e42768327014a0bf401a86410ca21484206855f16362b1c54f85f7076635d43d187270eb620b482e850715cd00d628281c5031e2cb444b889b1646157457884250e9e24f443d844f1a2a38043cd8f4d04b200d45f7842b077605aa193c4ed1a5e0bf64e1836a851f2c742ac8b088133004419384f9038a151c276828f0132157c1e48ac2813307140c780990a0a0a4449e887b12aa16247a683dd07c22ebc664842b02d62edc01a8bef0776157c1d9881e85230f441ea83d905ca0f4c1c3819b006a3d34076860f04d20f342c483390e5613fc2d082ac813317dc0e2818f0d321acc31a8b73075a0f4419f8099066a185c31d863f07860bf2147c1c5031e0ff437289a3163a22345668889154a18ec0bb88250bd20e64336862909aa136c26c87950f2e384434187270d6a0764147829108f206fc64c867902b210f44e046e5838a063c372474f87a20f541ec83d3070e066c01a826901da183c1e6858906724234395c381082a0c4401d83ba8dcb1a64359863516e60f4419f82e5066a3d34846906f16e11ace34c83471d4624f443d89550b123d341f08bb717661ec466481e503b22f246198c8b054a0c8c11886c3058d1a6662e8f4d05ca0f4441744b38732414430b861d1de50c9e193801088c70e8c71843278a8e13b41938463159234bc2b28ab488c713b40e2854708c612cc2b28d2f1a562bdc428864f098e2bca259c5e90d321e543ad8b211a5e34ac57d864f018a2c5a193c6b3064e07142af8ad113ba125c2598559157d1ace2ac86b30abe34bc58446b387fa15642f4855f0d6619a482987950e4e398c0548d2f1daa27a2359c1c516091a667058e5f0fea0e8431d89ef052a29ba326c1771fc62a7a26bc3a109ad0e061728f4d07011896476855f114518862ab88c88ad315a448a45c993a6229c2ab88a889df13bc47645b991a222dc1c988b48b3323841c988d48a4f39a472f8ad087f33bb41fc4507884a2c52052c0a5163d13fe1cc839f06f6156c52344d7873224aa251c3b3076a285a1fdc98f135a26ac4cc897709aa18ec4ec882486d72c3c2ac8b2283872b542b2897a827f2a9c1ca89fa802b264417689408023005400884d7122624842ab89d6802b005400884d7124e38fc4e840c59b2e1434053401589ae00442a380c5122a38fc48c863b20a61e346878eff120a0c1400a88e3076209cc46540158c76414c3c68d0f1dfe0eb43c9874d0f2a1d4432085e3002a235c6cf8ed5117e0e7468e89110c9e1df45be8775030e141c3ed4015802a43c470b83a3094618bc2ee8d9d07f6108448840c5802238fc2a384d70b3218ec277830520a61e3468780110386149c31080c50aae3bfc1d888c8818b149c310845b0c76414c3c687410f26196c48788dd06d613543228809061216e40b98fe9075a0804101891d1dee031406484ff0c6e18bc44c813f10d1149e31d90530f2a1c9c1d3845b0f1a1d043a886d90a4e155c26388d5120e1df476a8775117a0e743ed84730b4e4212293c3c1121e20240b98f69215242fa0e1c0150a8e13bc2e481c289df23d42ab88ea8387005431d85470386134c31b84df09de20940b983c506ce080c19b80c91d89070e31d90530f2a1c9c1d3801504e6149c0e18557098e241a0e1c90f119e070c48e4527878a193c29390410bb22192310c8e10aae23a22e4c63b20a61e4c3a687950ea2178c1e08e3d21e2366c70b83a3094636743ba862f02e60a0c2ee83fb084223bc2fd80328b3324942b4c55712150dde0be837689af180400844c78c76414c3c9874d0f2a1d442f18d9710c2412c7e98ff9007e097425e89c689470f046cd83a303121b92019c45b0bc6196c829882514ee1e52008c01100662c6c596855f134900ce00880330917244c456855f124100ce00880331586118e58e83c98bd2264c4d1863b0ace2b8c2b28af509ba109458885fd20a20aa67708a9a806700444d1863b055225c44d390ad0aae156c3ca8793131225f43ad874d09ba10944cd85fd0ca23b6c2d38ee11df2163c11280328553004415483278abe2b32154c177134618ec85688250f2a1e3426986210c5213543ad8d390abe15745848aed084a2c943288521081a106c7708aa507320c9c84c8a3f050617043068599047e35b2008c01105520d6648b89270697157c45842a98a8e0aa448c82cb922a18ec829878d1a1e22a477f89d307663b8447142a98a8e0aa4060c8af0c76414c3c9874d0f2a1d6c45989cd0bee156c26e88a5084a030445542a98a8e0aa42af88f485530aa44ea84dd013e05fc2af8ee111d1027e31d855f0aba2094481862109b2109404f891c8553157c49241c38bf61d443ad85e50b0216a48618fd305961eda053c6430551027e31d90530f261d343ca875b1b2e412c1548ff902be1aca008c011013e265c58f8b23014e2a7c1d98eff0f3e1be46968e3313e238b453840a79dc2270c4cb409f813e141426e81c3135226b43f189750fc217dc32085e5069640f44cf8ee112d219440be8521081a029c82e434b884a093e2ad8980838713742828177014a157c44b8ad3113617942ae8af1084a2ca42fa86430b521944290840d0552029e3ab87590eb61d0c3b8878706063f4c308861b097a))))) (q (q (q (ReplayFast.packedGroup 6 0x121a022c3d10d32018c00c80b3077a010c02285e109ea07fc10a86990f8e1f141ca82150092011429181870fa1121e34c82e51756121c78542158032071410a90830036010c022818d0afa317210ac049008a0854291872b0ab2158c422472b9082157442a4215838a006c00c8043008a06342bd8c5c808f011c021804504291bde0e98c208dcb1a642a687d88d7719042db46b39e3a3a6c42b46998d321ea43e1855f0f691a661e282191f851a562f587ef0ee91a0e2b3855d164519b63208ed71dfd070e1d081c28cd329bc53e855f12ae180446c448f88ea123a314c52309ba419c707462183ca077c63f461f99122f140dc8c2e8bdb18346f745c78eb61d3476d432598ba20cc19244239f7a429212ac6511b760954686860b1a520a6c2118d411a6a051473045bf833a3d4a2ddc43d1d6d16e651c8f3f1232157448145b38a1e04ea2d0cddb027514de0a78e8a8207112412b859f0205149e7d189f71be9144e0fa88328a0f297c2b28a7288a7114c13a44ff822a39aa055c1b90d2a02aa277c10f03e239aa26bc281111511ae0a086510a6e1492234c21d043601fa1bfc13106fe3f2219ac2ad0669113e2958178855717ac1e58f99055510ae1d18466884b17d46cc4411a01a012420843fb87f62afa20ac63b0c8240721fdc3fb12da157c55a43fb80ee23aa1f7c0110afd0f4e1d783b511d104fe1b38852811b023409f42218666088442943cd8d3a0c5a1e5c5eb0ccd0a3e160828f134d0f2647e890f0c8a24921c7ce3f00d90e1e3218d1c87031564516434b8a6a404219cc39902fa1cc219ac5b9071d0c961928c0103c630ca192c1d7039a2ffa18cc63b1c050c462ae855f15dd0b2e7f588e913b22a82151c55712a10a3e151828e85830a8c4c485650aae264a151c55f0aca2bd2148c87f10d5060e7bf81831efe16ec2ab855f12f109ce2d9888a84a70ec483b861f1aed047e0148613021a047a0e1c5fb064906860bb8d94833705dc408418784a61e620c2d0210ed9060e2dd81c282d7157c127412382ee05f44b440118ae2004205dc4c7134102961fe84788023154c008409f851a0df201dc64307dd00d60a28612802300d400883fd09da00ec04f85471c7e029204fc547124e23d44928123124100ee01d801109f200d42a3809f11fa052486b85f7060a17242b489d109de18ec6b4878d04e6343c6ba83b10c42232a04fc90f124e23d448c892511d202ec31d89d5060a02e40b98181030635a43ca89270bd224943e087bd1242116446785fb051a1edc2c185850cee19cc35d869f041e2ddc5a1852f024900ee00884ed006a151c01d8d2f013d048e31d8d690f2a1c9c3de8505098e20b448e84251205027e04f83050b920f2c5be88810bae40aa04fcded07fa249c47a8919124a02ec2f4845b0c76275418280b90cca40143ca87750e4e11fc04286d90f821ef41b689211b360f0469f85fb11ba425c1018e45118e032423984070546089c0148583020a061201dc011006a00ec04f40bb921e249c47a891918a6249201dc4ed0a8e0f0401d8e3f078205cc091814913a20c142b4863b20a61e543ad8d2b1102193c25680bb03f20f741a8823f1ff624442ab89068293244c2ab89088247243c49388f5123219a4625409f802213b401a8547013d0306455855f1221027e0b980b9014a248449388f5123222cc04f8924814b030424580a50abe0b2a060c34b122d02ee18983831aca40aa05cc9d5139900ee1d1803a814b22a406088b08077061c20383f8806b00d4008854709f213b418c8601007502361cc83a1139500ee01d808d135a26a44b48641131a1944290878f0282110c769830112b234f405d8948811b02341c68399073e39644a6408d8076063c1fe83870f2a1e343938d39011a02944df86510a421e3c22181410be20c0405c864102461d1405dc3c30175048e0c783870f2a1c9c3c68d390eb6343c04683fd014a26fc32885210be202e428282911dfe02ec0d0855b105a25ba05dc5f108860a4c8168d5f0c1a394417380c70ec6335205cc3fd134625cc4ab8967132a178c7148e630506027416086f6811b0e1c3c68d391a1e1d043ca875107f623044df87610792178c77f83ad011a26144b08d1d0fde26448168940811b178c2fb855712da1f2c4af84c70fde1e0c4c3902f127d00ee1fe803b132e25d449a8969015217b442582891cc611ac392403b89ae0e1c3ca87510eb61c9c1fe816b031e273c19c85f702460eac1728381082a0f4c05c80bb1f9a00ec21e801f003a023403a8073033608f43078311079a34540a48505084a0a446dd89c9125211a42ad81a08293273c26b83870f261d343ca872702d623041e48335029218ec32b850f104e31da091c3fd09ae0e1c3ca8727139e0ce43c68d0f0f261d340b5818f063a10ac28282910f66194472c852120820f842e385bf16ea2d3407485130246183c5b5442b939e0ce426b88c1066a35dc2ab83ad12c226541d8863b1a3a25044c8830f1f5d0c6676a8318879327844ca43879cbe2572052c505134e25dc3f38999135611e426380a5084a268218cc01109da00d41fe8547064e180418c836b86d620ec49a436b8c02204a18cc60102d634bc695864f131a273c18c87950e4e1d6c19a83390aae26540628990867325c44988e3513250cd64c2896d1c6a24b2193c6011609) (q (ReplayFast.packedGroup 6 0xd3c3fe4055809e0c745c4804b2011013e59887ec80972cc40258b6f02aa05740ad814f168e2e5c5c487ed16a1012e02d85850b02012c5cb815902a6057c5a38b5117120d045c082450d961b0477b831d065e0512025c04f0096016c59885850b06160402e8b51029a05445a38b8900aa04f45c082450d961b040a58b5f021619d40438085167e393c59b414b8b0a42243aa8156827b01745a88151171205345a3814b166204f202ac05d16a205445c4814d168e052c5988055170204f61a187fc80ab07140a88b89009e012c02d814b0b0a160c2c082450d961b3436886c10d361ac402a8b3f01e207c45af810b0cea04f404080850a2a2cdc5c98f591b260a8413c8f9516fd01563608151171205345a3805b0b0a0154043808316be2cdc8448d4702af0c740a2c22f16fd01560e28055009e012c2c285831e8619d45c6810b03e62d7a02ec05500b616142c0805d038a07bc0fb81f516be2e3459f8087028a2e04122869d1e8505160a58b3106820d3c5c481570ffa2d1a02ec04f0096016c2c285830b02051459f805d020a04540868b5f168e021c0ab867517121b2c1a084d7848a2e0202ec05d00b6052c59885850b06160476e84951ab214145c984190e421b4412284d6828b017402d814b1662160c2c080f1028a3b7424a8d590a0a2e4c20c87210da21d9426bcb8106820d245c490d902ae2d1a0a2c05d00b6052c2c285830b02009400e81450186043406882c9168e125c0ab8b8906820d145c082430da61c4420b8b93088e135c44847658b0a16041224763985e07a4602476198fe07a4613472b8e56074c0eb8bc51c9e303a395cc7917c207a47278c208dbb1b740f181df181d1b7660c81e918e117e641990d90a4912e62d386dc896f11cc3bb87da847712dc11d87610bf217943b18925123218ec2a490ad0f2a1d44308872b0eea3ff425c88c68ec708ec2b382531c7e0c123b0c9270eaf156c48b44b98c7617e42f290530f2a1c9c3a884b88477240447f89030c8218ec25b85e50e9e237c3b087750eae41f43b8876f0e9a19fc32b8f711a220d74469838d072e0ccc11d88ba8ec317946ea880311763b4c46947578b4e16a475888fa896f12dc48184b70eae23dc29a84b507de08642dc4757896e155c47c474f9dc20c123a2c23f1d551cc62fa8ecc8e57169c75890b88b4310f428785a08b3306e47b7444f921e0476484890d089e04743ba88e10bc616643f7444f823a1dd44708ed32142243208ec90b0bee190408e88e10e622354227825306b62432227c11d0e621cac10c890d11aa238432085f70b323dc478d8793096a1d3422783ee8e63047439588e10c8217dc769890d117a42ac31d8701072e094c33382190f2a1e4c3a8874d0ada26c208ec11d1daa22f208ece3d11aa0efc48686410bee0e7469087950f261d6c3a6872b0c7635ec78d81790cae0bbc25a852b06ba0fbc6db8e2b1cba241c08e835087f30e141fc472b8b4e16a475889068e030ecc33846a38c523bdc71c45738ae6004233cc45f08c219ca283c6790d45090612086d10e01119e6d3818285470a8c28389528547157c151418788ce193c0c38d2a8c47188c3ba806d127628442b28a1a8c4728645098a1b142e285428287f90c4628342ad8549141e131c83082488c47286c6d3855b141d17262d485810cba0a143ed85e70ee21dbc72a85410ec90af60f686d684ff391c11d8fb704fe0af22b8c36720820d443288faa8a870e5c14482aa8937053c6ec813a851b175c2e880f50f09094e45985c9116622b4458828d0f1a343c4578eff075a126c45585f704a622742f587950ea2150c00c87748a87126c45588b1115a094c44e828d0f2a1d443ed85a71cb63cfa24dc8b3115a22c4129889d0bd60a343c9874d0f2a1d443ad87a50f4e191c457863b1ff216a40538fd302f237c40af82f5086614343454253915a094c3ba88b1051a1e3468788b30936363c81688aa893722cc2fb88b10bc6094c3ba8293051a1e543a883ad1b7622ac24d85a9115d126e458828d0f2a1d4445985f704a61dd414985e3075a36ec45582fb0eb61de411f849b05ce183445242539daa2284458828d0f1a34e4687879511660ec445685e304a6408c311879d0a8622a22b6c5710aea15b41f7428d915e18ec4548f3d215a22946d388a284ab0a34175401980320952207c019081d11a600c846887df00641f7411f8032047a008c01900210fe600c83f882df00640b746f380321bca37dc0191c6d0da600c83688dcb00645be46e180323d2236dc01916311a6600c90d08ac7006487144cd80321b6a057c019015d12b600c8874890f00647b14465803220a21eac0191aa50e5600c882084fb006413e43018032352210ac0190dc107fe00c84cc8327006479b418b80321bea0c3c01919f101fe00c8db080d30064567406780322a22032c0190601018e00c878880930064478404780321192014c0190051010e03f80198086012400c84ad1eee085434c806500c6019c03480770f92437c3f440458cc61eca00cc019042a0194033806300d21fa43ec85571eee1f4200dced91e65006600c857d1f850066022801b0032011c1e08192808f006c0228019031501162be8065003601140978186808b0f141de82150f8e1a6402283a9090e1f941cc86e507aa0f6402384f91c590116022818787a2) (ReplayFast.packedGroup 6 0x2cda005c00716a2074c22a804b00162cfc07a805b0d1a1adc109400b82da062c5c18455000e2d4401883d504ea2e240058b80806316142c080fb166e17145c082cf079a090a013c031000e2d4438b870f0da21a5c0278b6f007210b402f8439086e10ec2178b97172a2e745c98057170601fc5a3805b01ea03ec59f8b37039e0c5c7a882c9059e125c5c085ff004e095a03fc6a9000e2d4401e85850b06041c0748673038a073c04086ff167d016e2c2858102da09d426b4057807210ec5ce8437172a10e45cb804f16de1c64353800716a2012c0c5816d168e00247544039809e2dbc38786a90e2e1b1438c8031000e2d4403f803901b2015c041403982022d1c018871900722e5c0038b51007a012c598806100b62e0c134825d04c62e245c08b7f0686044a02dc00716a200f402587190062018412c8039172e04045a3816d0e1e1c6c2568b9500b62cfc0798d931e962e4a041c53716bd016e01c8b9702022d1c0b6804f16de1c34349870f0e3600c406d8b9300b603e459b80831eae13d40d98b9881b7160c2c080da820300c438c804f16de01fc38786a901d3001c7898b5081b7127420b407f800e2d4401e804b038e073c0e88b5f167e2e340fe8b8301d20184134825d17120cf45c040578b0a015c07480e317062cdc7b982b7054208b45bf404f8e2e1b4402a804e80b71c6438b800716a200f40258581088e364c12c806101da2e0c764827717023c945bf40558b0210e421b843b085e2e5c5ca8b9d172605c407f8453024e2e0412d8b7e809f00e42bd8b9680731b2439b800716a2012c009c50f0a6100360428b36801306ac0cb81af166e2d7c7c48b98800f012c0048b81001a059419f8b8d009e2e4402a8b47000e0964130825d173a2e0c03f80fd01e603e45b78b3f166e06ac0ea82d301b5001e02a8b47005a013c5c8800d02ca00245c0803f000e2e5c02585850b06160412286d30d1a1b44388801304f2016c5c18039172a10f475b8687166e036407580e11b8e2dbc59f8b9303ea3a5424b84168073112c080803880b7003400982790b0a16040048b81048a1a3435b8055168e00b40278b91067e2e3401f8007172e012c7ce8b9508961c5401c8b6f01f603d459b8b3f03aa082a009c5850b0200245c082450d961b040278b91001a05940038b9716fe3e54150805b087a11045ca8b9d03160a045c18013054a2cda02dc5850b0200245c082450d961b045bf8f95001a0154369873f0da22d1c016804f1722059401f804b0d0e036434c8b9d0b5e0bd402d4055809e2e44006834506762cc4278404f801a0cfc5c6816500122e040038b970b0a160c2c0843900aa098412e8b9d1706100438b870f0da21c6c12382d3167e359c224804e801b00245c08007172e16142c08b8904be091436586c9021200345c84109971200245c0825f0b0a160412286cb000e2e5c369873f02122e740868b470d8204a42c48b7e82531614191822e821b001c5cb8b890b0a16040048b8104be0914369873f02122e74086816100aa2e440978589066501562c2858100122e0412286cb0d92001c5cb800d8b06223a004c007172e2cc42c1858106820d241a78b89001213c45c8843908021c5c38787030e3604245ce863909ba0152004c34117120d3c1a48007172e2d1c00486ed0eba00345c88109173a16241638b7e82131604329826d088216c2006c00706820d241a78e5700121c745a38b89172e2cc42c1858107fa10e420087170e321b14353800d16fe3b946f480559036013e5c9850d083100265a38b89172e2cc42c186a10d821b240068b7f0c7200244478b9080132e245cb840b09da16245cc8b9d0ca600da003c04f168e2cc402a8b6f000e13cc2748ea3068e2e645c48b8d035e0024094832316fe04240a68589173904260d7868d0d6e0764107400796622e440038ea317122e440038009009e2cc42c285810a02052c2c186cb0d923af42b58b9480132cc412f8144800f01545b781670096160c08c85171f8a071430080091712001c12c805f04d210045c186c9095a1ae41068b94800f145c08c8fc50012180427384df0c5e18dc02a8b6f009e2d1c01681670096160c08484010d921c6435384b118a22d7c00381f90d0a037459f41098b0a10dc21d842f172a2e745c9818b10ee3d945c1859f167e2e040fd82cf100e2d7a004c601038a01545b7804f168e16142c18581067e0d045c68b810212091436586cd0d421b2434d84b118a210045af800900b207e47a18b3e8213097402dc3e7170501560278b4700962cc42c2805b173a11945c181090e3201545c884e90b123a8c5bf880517120c8c11786c31a95042602d8b9d009e2d1c59886a70d8e04245af8e5d0a2e04f45c885891d462dfc0068b88827b04540f784951726397428285830b0201542178f3480b704f40278b47029a2e4402a870f0e321a9c084871b16be016c72e41098096042409281a30ade2e620a6cb310b0a16042748ea3171209b40a5c245028b2e041a4834f0c7104f60278b4700962cc436586d30d421b04364871100aa2e4427984e917323a8c5c4800d16fe16245ce805b1cba2d7c0848f8e80b7160c2c085050a362e4c21a841880ab160c75e85791729013e02a804f1712059c598825f00b5015602a8ef680bb0d3c86c405582ce2cc42c2858100aa1a34122805b9702))) (q (ReplayFast.packedGroup 6 0x1da016c00900a61784196817b0662013c132907b063a20cc0e5802d0099014e00480530bc23bdc1ee835080a7002477b860101e205a4006812f0afa15ec1f183eb003a012c01380cf02a63f6c72982ad00a333fc68381dd0b41013e666819917d501365e3819918f5012e5fe81a51a11009e0138bc68073115413a402d821605447934027834a3212009c123132d003607881691b5204bc00e831b1cca033a005cd551da100261f2800907c60de463381a5177900266208bd7036e0de41f183e4800f2f1c5f88bd717f206445f9400380122e5c03f800716a2009c5a38107001a000c0058b91007a16142c1801300e21aac33a802d010202d459b4013807200245cb807f0006001c5a8804b03d2077c59f8b5f0026024437f8b92805b00240038b51004e2d1c00186a1005900e60048b9700fe001c5a88027168e041c006800300162e4401e85850b06071403886ab0d4219d404080b5166e00b62cc857317310026004800b172213cc5cc8003004e2d1c0038b510af22dbc28a8f4f1726037475784a7167d00260138b470006001c5a8857916de015c0048768804f002c5c884f7172e01fc0058b91000e2d4427c8b99004e2cdc0168b6f00ae038c0d9849a805b002c5c88027166e00b45af807f0006112c02585850b0203fc0b4908900860c7412c803916fe08bc35f86c70d1a1ccc2988441173a42d412d8b808073096403f800d000e2d4401e804b04f609e413b8b9d17122e0c0728532805b01fc006800716a200f42c285830216021433a86ab03be01c2013c00b172213e45cc807f001a000c225800716a200f42c28583090a3a7c5af810b004e2dbc0b48db9032602d473a8b7f04b20204150867a804f16fc02c90cc802710cc77d8026801b000c0058b91000e2d44016802f00560144029804d168e2dfc59b8db916de015c27b8b970a1e181a001c00b1722000c5cb800d005a00e2006cb95001a2dbc075800716a2004c59b805b009e2d1c08381ab1ab9016e0038b51001a074c5b74013801a2dbc0038b5103a62e540068b6f0026002c5c8805b01de12245cc8003172e13dc5a381af000e2d440258e8f0419016e0278b4700be016c5cc405f80062e5c00584f31721016e0038b51020e00345b78b3f039e2e540758f18809f000c5cb800b09ee2e42009c00d16de2e540038b5116be042c0e38013167e021c02f4013801a2dbc0038b5116be2e54075804f0102021459b80ef1e46002c0098b90809f00345b7800716a2071c085803d0b0a160c33a86ab0a6d004e0ce8f5d173100360058b9100062e5c2268b95000e2d4401e804b0b0a160c0b8800d16be042c0098b3700560214339869f00b62cfc0788043009e3a845a3405b800e2d4408581db00bd013e2c18585000e2d440068b5f0216004c59b802b007a021433a86cb172a039c0058b9100062e5c226804b00ea0964342805b087e2e72009c003172e002c5c88013007313dc5a3401380162e440018b9709e62e64226848701ee001c5a8800d16be042c01e804b0b0a160c01681a3024a141c35380810e16004c28285150aa22e4c23680b7202608e2009c0071d4e2d42006c003172e004c59b85350019004e0018b9700162e442798b99000e2d4427b8b47020e05c42268b95007a012c2c2858101ce06e40558125167e1a7c078883d0d1a010c164825904863c3c5c0843f216a2e72006c003172e002c5c884f7168e00b42268b95000e2d4401e804b1662121c7af8f5b0906096459f80e1001a2e4c2188e8d01b500361fa878b0c1212ba001cb9500162e440038b510a5600e45b7800301060034083810b02662d1c5af84f901b22e62006c03916de000c0038b51009e2e5401c8b6f000601fc0098b5f009600345a38b311ebe2cdc7bd84970a56020c0038b51007a039c21e85850b0614c46eb873901421cd2009c00716a20774009400d80162e4400684f9173100362958083038a10f40038b51009603645af81db167e434c0038b51007a2cc42c285830ce6393c00640d982d210f40259089063a03642984083838a002c5c8800716a22cc4016802f00562d1c5bf8b3709f203dc7278b3f03b62d7c844810f1eb6022c3a9830104661bea027cb3f03ce004e1ed8b8c80072e540058b91009e2d1c27c803916de2e540278b4702d210f40038b5100962e64041800302162d7c844831d0026036621e800b1722001c5a8803d00961cd439b873b0e361a4438f80271726110c07481931b8e2cdc06c80fd01e211dc6d78b83167e130c179901a81d31cf43628733000e2d4401e804b0b0a0964030822f01da2dfc13b8b8281072e5421e800716a23c1c03fc0070a1e2d4202fc0e100162e440038b51007a012c2c285830cea01543558497093a04dc5c9850507e901562c285831bcd013e0038b51020e10f42878f068073082429583ee804f160c2c085110831002e2c180270016223c5cb400b804e160c2008039172a11440278b6f02e203fc021825900162d1c21d842f00aa2e745c986cb02de049c3608b8902522dfa027c04f00af001c0e98b50809f002c5a38039172a0024003871316a100e601385831d79002e013858300162e7421d840080631cfc369400b804e160c200845502da161402f8059086e10bc5ca8b9303162e0c0058b6f00aa03fc3658043024e1b045bf822f045a0c7415082a51e06) (q (ReplayFast.packedGroup 6 0x132426583c506d2117203ac8f30476247a038c5a51f4e168a036ccf518ca33f442f8cb480bf0a7484b405d81a63e7a02dc0051ac10166300836a80af170c15c405389d630ea028c5db0519013e26e846a809b011c266404b84fa158a020c6330c6e18bc26e8db506a900f625189bc8073202c1bc402f8ec21d8c0db8ba703d22f12015c7f7033605d454e40178c4232b40f58c6e802707ac0f68c0c801f154c2058dc90bde3ba40ff4009800a2da400481b5168200245bd81c90bb6174c33183d107c22e841748b8705a224ec0be89408013198c5a085db0ba60f6c1f583e317422e1c1748b9b03c20b441b9893a800b18040028e4f0012003c00983dd1d25004e00286011c9e022400783a907c63bdc5a5400f800a003c5b486011c9d003e0028089001239dc00786011c9e18b45d08b5517363de400681dd101d003e004800501123d342f986011c9e3c3479d8e950bb606d417d82bf02c60b9c1378ebb081226da006c64d0025002600283c50fe100163008004800f14d43144005800a0f6c0038009000a00340b4800f003a15c4097400f800e003c6538009000a00346508cbd059a2da44198c7304ba2f5c07280f12052033c30682e70bba0a5c0178cc3002e00a42bd8dbf0955005e5b4883318e6005c0a883e91955005e0888105004a00f40158b69002e0be421e8431198e3314660859d21b100be24b8579094e01346624017807a21b435781eb0269003e1f58004801b03c40b48b69106600341ef83d705b6033c00f801d027e04ba006cbd70f9a00ac5b4883318e603c40b48ca701ca15f4661803d02a610f40068275216a112465f8cc108ea0fc41ff400d9986329c663877304d60be426082c9092e39ca002c00700122da44198c7317ae326c2f08017063a0cc41968c9f1956003c002800d040e0a941158cbd05c23464661826501c6053c01e802b16d23ca421e8cc5005e3f2a006c2db0f21001600780070012178400b832d19560cc464f8265063a326c5b4883318e62f5c0028cc3001a33147e5802f194e03cc13882db0c9e3c7a017c26501c6053c01e802b054a3ca41158431087e32f46608cc705c214640814005801e001c00485e1002e0cb46558331193e09945b4883318e6129c660851501ea125c5eb8c9b01c6053c0068005198a10d40b68039198d003e00380090bc2005c1968cab0662327c18e8bd719362da44198c73029e00f4650802f198a3f2c00780411986129c63a8cc10a2a04ec7c986b08083010421b84f7197d010613280e300563ca2007c21f18e6099464d80e3029e00f42bb8cc3001e10c421b8cc1197e14641fa402f98e632841328bd71936038c0a7803d005600340178cc301ea346416488570d1a19f421680d11a32008404a8093009d00be10f8265087a003e120874b05921e44653400d97ae326c0718c73029e00f40158497001e33042538cc318ea00342d94017800e2f5c64d80e30bc200245b4883318e600ac00b8021003a02540498dfd025e32ac03d816d198a0104025802f16d220cc639814f007a035c0278cc307761a9428284271981013e01e8b690d4a33047b284290a0a3b2c2cd868b0bbe10e42c38cbe8097002400385e1002e00746fe8cab008204bc0b68cc500e602545eb8c9b01c62da44198c73029e00ac0258207009e035c16482e105c6072c3a38c9f054a19aa027cbd701c600ac017404d801e3302025c2db01aa00be24b802f001e330c2538cc08083097c13282691942327c15a8ca6802f001c5eb8c9b01c600245b4883318e600ac00b8dfd025e32ac039816d019e3314020825f04d2328416d8ca6808300bc66186ff0d4a3302017c14f007a10f4287868a802f0024082800717ae326c0718b69106631d40178007001213dc5b4883318e6326c0a7803d002e32fc5eb802b0a6a15dc661848d086e11d4247896f0aaa25b200bc5e10012001c27b8cbf02da2f5c12c80171986123423a8973129e0d7c02b402f98ea31cc64d814f198a143c6e78070800f001c34083db000d00b60d090711535001e00383e30012001c0268ef7065a0ca4198831d005a41ec025804f02f600bc02e86f100a2057c0298ef519da0f840208433210e42dc34386c50461014e419834f0dca01b2028c04d001241ec41981c5000e3bdc196817b063a0f840ad8207210e0b72026c00707c6072c026810b00a61bc40a983dd02f601444388be70d521adc10983e1210d012e025805787ba05ea029c02d000e0f8c00483dd02f6012c016800707c6002483d804d0b9e0f8484382070c6213ac0b6810b039605ec43881910d620c743738601025e014c16482df05ee0a843254053803a426c7b04051800e0f84016800707c6002483d804d007a05ec0a8810b039621c435786ab0d22012c04281990d5216ec5fd8051009e00ac10390871e6204e4236844519d9014607a8331056a3bc484382a105660aec78b80ad094a33ac236837080970994134804f056a081a006c43d0d5e1aa46d785bb01d62f9a003c0090bc203c40b480530daa0164289802700ae0544300812f001a00742be857b07d6033c02580070a4e0a7c0284059967206945cd4057863a014c016800705b60882029c3e90bc100b601683e90012014c016805706a1001e36a8007004d015e0fa8570800f001c0d2900719fd00b6016800900a6178419683291ade) (ReplayFast.packedGroup 6 0x4d652185f714820db4380867100ae18044664133921601dc4c580831619015e02b89a282632a6c1848a6c824b264c2a48970822f155c1fd410f9232045c08783d1021e0e8c550891916460ea44f982890bd6266437e86d9031e0e341f1812516e60c3c1b38833066e0894158809d025315b41f24125821e0f8c1d1818f05222662087c36716460ccc112810f077a2c1476a842b13e60a0c5908919043218ec1d083ed05de0aaa087c919021e045e5518076821f2a841b38e5706660894087830f10f22c8c43e899912320e640ba818f195e2d84654883318de054408b8df713e5045e1cc8175063a17ac14486fd0db2425472482b105de09a404e8f29087210dc65285771961043e48c8b23022e153c087411796462c8431d8b1d0bc60c7433287950db21d6c769840b13e62b241d0811720b21acc51b8ffb01d22c5a091c30f06ce411c08487b2822f2c8c1fe83570f2a1fcc087c40b159103ce0f486f681b30a6470f40cf831e21340878462812b2f8c0e680d880e70a440e28b731066025472c8072812b02540ec81e51921025666f81cd195901ce733833516e621ec0e28291022e02542e885d705261e147c3807307da0cec0914095866a2dcc43d81c51c9e0a4408b812501e60bec06780c3012a04a425483ef0a6a3f12094cddd0669049619a85f10585048e2e885d70bba0a4c0288f8709560fb477a83450699045e0e2887b1d2a2dcc148883305ca16e2086c535002102e66448117021a071405c818f0246422408783a31099048e6448c2f0c3e06ec7ba83a518fd045e05c81c5022e15ec64389d50a4638e431484dd20be1034091855f0182245473f83e90ca631f2091cc891232249c29f854918e223d46e884ef1d663f4208bc57d017307141488c7903ae303c0488d45022602e42bb84fc81732d4c0e2872b191231e40d9857f0a6a02e2089c0910223043c0c6410d96a607140508c711c9e069c5e24015821a178c2fb80150c4612cc49f8947127220044a04015821a3b54088893f128e01641c38557002904462b2855f1445043651585651291042e0858b57034e2cd2085c19d03662cca083c1091846042c0c7810718220dfc0d681b1180e37445d441079066041a085cc23021204c460d883304a104264438008820f39b436b4105822e3f1203fc07f1171040e7d2818d022a184a080ce9913f103fe6c684b91cb503f614286d908e20aba07cc5810bfa1eda038cd23080a01c207ac64301e903de2fb81850c2103d62d48730810707142b2855f010503be76684b706421722075c0eb0d062b9c0b58af081d7265c12789ac80af26a42b689ab0bee19742f1825300ae186c30b86190c7e19a44ca855b12fe369c4b9845b0aae262c29a84dd20c213ec1fe80eb1aee0eb40778e630e4a1d043a48fed0506385c4b340ef813a1ffc1d485f104fd03ae22d854d0bc61e8c3cf87270e8619fc23f8303034a364202bc0eb04a626ac582805681d7094c4d589670732429c3ca80570bc6259c4d5825307321fbc4a383c30eb61b64393856d0bee0d9c074899d0b02191c07583e3075224cc83a845701de3e142b8823f1e56165c20684a10b4e25fc2c7860d098a0ff425589730ffe2ec423d40ef92ce0a24129822506620ac404e883e81d726ac2f1825307321fbc4a380e9133a16041e1875b0db215b42fb8e59109215c4112823f1e5610341088933051241d468d84a112e613144bf405780ae2652074c367061e193c1e18ff281cb07ac61840e3861218f43bd401b8bc6006a070ccd303da076460e40db800a3f8464d403781b638fc01b8927122e03762ab844e81b70d6401bc0370a9223d431285571c7e113a01bc8ed0bd2238c01b89191226034c06d82531c7e113c06e88bf20da3b4c3ba880300f503761cb83870d2a085c48840db8bee19041ad870100f63b4c45f40d78b72035c18240d983a62f0206bc21901ab14d41f740d391da08ec48940d181a232f45fc81a519fd03460688bf503522f42068c1bd079d02de203858a816b024437f852280af180433480b512ce063c4d48057075615b419c40b59352015c2a6855b05b2155c499897f0f2a1e4c3c6898b0e82343c05a89470c0a41844ce86ad0b020a142a682d90f2a1d4436c85eb0f1a1e4c1cf863f0fba1f7c32f87b70e9215043bd89a306160c340e187db0cf210fc849872d097d02d62f5863f06da1f743ef865f059236dc3be8173133a1ab42c085fd1b1e0edc3838705016a1dec2a2830b061a118422f8674816b197c26d84d90a821d7c14582870ced015e76a89a90a9a0e7c16c878d0e8234e405a8d0f0c7e155c4c5855b12fe197c015896715fe0c2476780571c52251c31583ad0506183417d84d30ca20ba41738535009e1484063824b0836010a05ac66f1daa0ddc4b340ad8a9e094a055c3152075028636e81eb03da079460440998ca239f41aa400b9dee002a043c2fd131902162ec85d30db612aa01ac55712dd008e43d820304a5007600e80230ca200d2041c98505fa02e40c18afb130a119c1fd828f01062bcc2a78851098e2bda041c5e50bee2bdc320863b0fea41443c68a8d1a1e1df404c40818102020c2af856513bd020e4f9855913d1020649b892f0aae24b2038cef100e101fe6e98da7060901ee46e88d700f6156c469407b91ba235c2ab855f11aa094c10c853507de)))) (q (q (ReplayFast.packedGroup 6 0x1b62d382530ada048c6a18bb080d703dc45e406180ee155c45e405580ee000a024c5fb01f9000e001844e8047059c0fc8e0d022a38146e28f970156012485981950086092c035400b924a249c001844f0c763b4c46390c500aa0f2c3ba87950eb603a41878367078619444b1891c8007000c2b68ed30016248403d807f0b4e42e4030800b124e43547b887930e9a178c492863b0a0a0f2400188191b7a095412983ad02e60864011823b00d9008e01182010192050c208407f8016249c86a807b1ee21e4c3a690c9124a14141e481790a5601842fd88191e36094c25a821907dd01b620788f480c3002c864807b124e249431d800305421dd4816891d00fe1092005c0031da6192486a80610eea0ec43028d750f3e1be403d88170ed63eb4005891e80c3000c036902d00c101b6001806d20da03d2036c06d01ea0f0c00182fb0c92435410c886f1aea1e7c406807b0752422a036c00321aa0ecc129906d205a0184036808d0ac223fa030c91f0097018449140038096028c001406d8aae244a025c00301ee01b486a8dd50eea141424583c7009501b600190d51baa14142fb86710e020eb4129804b860a08643ba80cd08b2081404d81150095000e49090d5118e0a248628661124a01543ba80030a8e01b48008927124a18ec1e587930e9a14141e481790cae14ac1ae83c301d23ebc83c8ef71b4501b649389250c760f2c3c9874d0f2a1d6c3c68505079217ac3e087bd217224740bc8657082617d42128ffb1efa14bc296825f00360bd423787228007231c49390c5124a18ec1e587930e9a01543ba850507921f043de90d50cc2000c85c891d02f2195c2fa842510c214bc296825f0a120bd41848f288007231c49390c50c760f2c3c9874d21aa0a242f58661078603a47588faf00f60eac2d38223060e0bac2b6800302f2195c0b9877b0a160d740368ef7190903de2ab88be81eb159412940b18162010a06ec08d1239002e07a83930016092486380f711be238c83080dc81ef03d41c990c70ab6238a07ac8e70612002c48d831d066a249c8168775209e1e7c37c879d00823f8c71f825280832744493403b8816164405784fa8017164c0058061218d002e09c83930f5e1eb42f1831d066a18f486380f70016382407a82cd05de1dd4149803a801704e42f1831d071a0d7418f856d02761dc47e982ef07da086c10c80410af6094c27e800b13a904ee32d86430b5218f418e87590e9a39547fd817909a608fc29584fd1dee0d4207bc5e30cb6190c2d485f50c7a03da09cc3930f5e1eb42f1865b0c8616a42fa863d075a431c07bceff1b1235e407b88370cda1e8412e80ed06c20c7c28483ba807738247fc823f0f0e0b9c3ad87510c1a00ec46f407f8bc6190c2d485f50cce006c3ca879301da1d6c374874d1ff63fd40bc8ff9007e0974218815f1bfe0b143d64061923601fc03041358eb61d447fd8fd3047e0bbc035406180c2239c08ec0a31dc2243203fc63d00f601fc55189d08147155c48b407f8c7a01ec1298b0500fe0ecc473407f8c8235dc3cf86f9123616a46c4823f0c7a01ec30e8ed3160a2314473828900fe0dd43ba838d078615c472c40618b5216043dd87b90c8217dc32e811d0146094c1d98d791aee39fc41b80f70cda09a43d187a10f3e10cc076815f0df220c40308db306121c446ff8e550a1241dc1f984991ea9047632085bd21563b4c03d811d04a60ecc6bb879f0df23f8c1be411da1563b4c03d83090b520db42fb865d078a04d43ba904f07621e8441b8d890a120d7411f8f47023904d683687571201028e2d4836d0bee0f1410c80a30ee21e847e98611209e0bbc25a8775208a0fbc48085350ac2113a051c5a90c8217dc3ac874d1ff63fd432a823f081a35ac286844e811b0db432085e30c760234051901d0fde0ecc3ba8253026a23ec13e844f0aae244209ac55b1221028e1b6839310ba3b4c03d408d8bc618ec04687710f261e847e98f710cce3bfc177807b071a0eb41d982530432422a046c5a90bc617dc320863b0eb21d347fd8ff51e7205e47fc825f08660d7404680a3082a19c407b838d072603b403d8831061e37dc3d540a38c761d347fc835d0eb23fec11f85a906da17dc32e83ad07660d441298147089e14241b78386811b18ec3a68ff906ba1d647fd823f0b52178c1b686410bee19746bc8d7b075a0ecc1b7835104a614240a3811c80ff19042fb85e705920bc43ed8d790ee20eb444f83b10eb21d3447382491ff63fd40bc823f081a14346b5811c80ab0bc42f38285054217ec3de90c5124e1f04474865b0c7610946bd8543079624742d382250f2a1b6436f8751055e1854073864f1a46163447a85cb1b5a03f405185a31fce189c11f83d318560b5c48c818100a901ce45f88c50a9201fa018c2a10272180402b8031165e0e8409a82f10ada02340708cfb07d60f640398ce51f1640da070cb2f0a9a2c82046c56d0c02015c1e883e307c20384044820702260caa018c139026a0a842f38031011a04f43f786010276015a09ec1390062180402b855f153900c609a8139064e19a41cd860100ae0ed4018813b8abe2c7a018c2850bf60bc42f38d210c7e1e54155901d0dbe1d4411382290c8e0b543ed8615199600c41224139826a24944918dd511ca04de7708568826b1dd409a86231486152c02b855f1465) (q (ReplayFast.packedGroup 6 0x18ec85687950e4e0e9c3c9874d0ea2155c2a486410bc6390483e83190d9e2212021c9611daa24ba014c4b501490036075800d129200a476a8b05010e094c02c89ad008e26a43209061133e256431e8935132e003c2f3903d151e03ba006c029010e19444d68047135219040068d75075a36dc03b8fbd1b16010c065809700d2040c294872f0a723a02021c60d1bca0f846f74029810e26b402389a90c8200346ba83ad1f3614d407584dd003b183400e86510a42149420d841f0282019c021802905361bba021c0671f7634dc0638042801b00344b48ee1010d00363cf86f90f461d444d6836d001a265c007804f12923e6c04f89590ab601140298ed31269014e04387db01fe40f2027c00f001a1e843a687a30ea21d6c3cf8047010e19444d689a90c82197402783ad00a6267c81e85811ff608fc82089590c7a038c2698eda80a7011c043902d0032179c49a404f932e0db437c80870ca2094c0c78b2b12b20c3c76f83c316c5011e04389ad0c0a180c2fe8949008a36844cf400d86da003200acee1008e28dc0078775064e0052023c0470702252a023c5570abe24fa020c1f5013500ee0f580f2805b0714192401f809e1374084802d1c71003e02a803b038a007c0208663008e24840bb8559161214d4007820903ae00441f780db020e38e441980b4801f003c236805500c6014c01d801f124205dc02387970d6a01040e08ed50201003e02a800e808f01540234041803e00ec0e28071031e05dc020854d00c601540298aa50f1a1e5c3a08d390d6a15642ae837716122bb41d6907309ba14d4328852103b207b420f81bf0382048404e806f00b6047c00883e90155018e0208063073201c2031c06300e30154490406380c601041d080551daa27e2031caa500ab00ec2af801e8077015401d80630a962482031c0551dc2052402a854b0075015601d8e3f00aa00ee4d3801f0076155c4c4403b80763b844b2403b934e00ec022801f0082268c31d864100c625c409285e91ad2155c3ca878d13121d6c68784dd0a6a4184328804f1a6214844cd8945081a106c07c8f2b0c1a0f0c03382831bbd018e1b6856d0076011400f8041051e0d2c1f1818f0672094a029c01f008213440074047803e01042a689208077007c01d80470ab6269a023c01f0ab642ea01dc555003d003e0078acc805b19446aa85f8803f007c1548b1d00820db401d87b31546221c4c9891307660e640168b6307a22d8201dc36d163a010453681310c7e0e4c71f899307661aec4d1401f803e244c1938b1d071e0b0200fc01f163a0b042a58912803f01045368a9b072604c457a89a30c8a18fc58e88170b6e28c41d683b31326158410c8ae320da27b461581731f69003e00f800f0aa6348c11a80af1d8d003e00f800f1ba6348c6a1827b0816154c42185030a7a36940ff83f6803f369c6a1801f008e11542a9803a808f348c00f82351a8609ec2058553015e13ec0b680b10729007e6918d4304f6003c6e987fb0aa6348c6a1827b081616d400f88db02da1ca200fc5531a46350c13d823d003e102c03883f701be133c059400f8aa6348c11b8d4304f6102c2f7800f1d8e140c2708455008e372424980fb0a7a010a007cd23046e04ac0968047001d010602089a50c02247a020cb1b0abe2cb2019c0cd00660fac07083d907f20e14020810d0a6a0fbc20384df09c64204076404180423bbc1ec8eed0aa6011c20184930ba214d40318382806703841ec83f900423bbc07480330aa6100c2bb848c806703a41ec83f900420e1477680330eea3f3c6fd8bad0ada1b82019c0e1059201e41ec83f9008215b4019890f123223d401184d50c7603d441240338ada0384164807907b23bb41fc838501d200841f3806b0c0a0a140a4803301a6415c2038053025e1bcc6ad89b5084217446d280b680670384035856d00f20f641fc80410062045c31d8549006603d682b817310c503a61ec83f909be0e14070856d01d201e420380ed91b6140c710812e81d30f6468b40e187b2347c066ce3f0005009e72789b3004e0b92064c3d10521009e2b68027071a393c08985e0804f009c72780c90af613bc1f5838d0aea00146f181a917aa143c1f486bd0afa2f340688bd304d207ac21e80ed0c0d032627780cc804f20cc72780c909de009c066c1bd0aea0012013c38d178206a42ba80268193393c41981130dc5026e07880c31db9025e0fc84fe8047032404d856d124a0384590854b13560ef44d180cd0aba03a457785591bca183403b813307c20f7440a86511bde025c011810281d300c423e40c9813615b44d180c9135624945978aa9073203846c8878d1a72120452183c3031e0336002887a81931804492409b8ada24942bd857d01c2026c5978aa90732225444983eb07d20f8c67d8cfd1a0e3424076815f087a0d9204dc3e31daa268c4fe8de500610236054825280ef0bfc06385ec801b00341294007892e15b429a8e3904a62ec40848833000d01b602280771f0201b203fc8671b2239ec4ad8399126e0a544b5407780da1584022406d90b2263a022c983008a25e42ab897a808b26042b680090a6a1a8a004c0450f6600244c98253031e00b42a6856d16d1002603687b309ba015c31d80450ca217dc2f18253031e00244b08e870732250485380e90f2a1e4c2e389908013094c2a6856d0011) (ReplayFast.packedGroup 6 0x1e8c07f86df017e240200dc0071daa028c02f4017800e0efc70a8dab0c163bb431b811b009a01d482f89d0802b018445f400b831e002a008c18f000b003c00583db002a002c002800103ca077c00880170aea02e200bc043000d005600583eb043a001400081e503c600441de8d33002e006c05088331b0a301414c8e1b002a2e9c178819f118e157c45f4017877a002c10e83e31d590016008800b000215ec00e801f0142393c01d800706ce026400180a10ada0f8c0688005002e07ac0de8bc0803f007400f800700160f8c689401f802220cc72c83e300150046008801d87b6002a008c0110cc618cc316800b000200740f282cb02ee05d40418567150e15ec015852120be10341248a99001d00763318007063a18d4319862d001600045b181eb03da2d3c59d83eb0af62d6c5b383e916ba007c134815f06a60d8c75f86eb0d1e00740208521007a095c3298b6a803b18cc33182c90772020c2b3855f003a2a1a00fc00b00022d8c0f58b4f03da2cec07881630cc6001c31a862d0b9a2d7400f90cb1dba060c19b80c306a6092c04281271b8e162a00fcb630002002c0f68b3b07d62d6c1348663000e0c742bd8b6702be0d8c37a8733076618cc31685db0ba61414290801f1ce640a417380210bfe2dac08786530621007e2538b65087a14c2008c6330c5a198c0058001000643541f4857b07b6148420685b920be00445b183af003a1dd2008c66321aa00040f282cb02fe2e7c5c580c1122a194c73f400b8002002c2b68b3d16e6173400885d90fe23f7c4238490802315b459e8f4d0cc63124085803680170004005802d024221ec1e883bd1cb2001a005c00b1066007c0088ed507a200040058833003e0f646368e4f012a26cc013804e8023002c41980010022000c06480268023002c419801f0a6a0fbc29184a7108d002e7278025006a000429a800700220f9400790d5001617dc72c80230abe22fc3808916806b00940228035003e14d41df8523094e346201ac045004a0c4c76a80350a3a147c37f8e210126192c1c44035807200d41e88388808b0354012c045004a011a027c2a700e615b463a40478076001a012c047008a001c1f783bd1f8a36140128119006a28044114047808a001c80c80351b0d01162b68e4f07ca2c14001404390662f6201dc6630002361c1de8db70ba2175c00f84e5014100e6189838b006b175c2ee80d905320144255400d801a00a601d8c0f03ae31e2011c3a9074a001a00fc2910402000200cc019073e0e6c4dc4019935e0e84504401380261d82004c2bd18d1001e003818f0011003601d81d903da302a004c0070002007c011800907a22dcc727887a8013007c00c8007000200245b081cd16e1002600f8007000200644d98ef7004600240068e4f1375008e004801f0252001c00f8ef70032000406489b2803f0f8c00c80070002007c0f181ed07b632b200fc019003e305c0038b611c9e002400083db002e15b477b8038803f00640048007000207941ed8017184e2e3c77b8f4121c1006e61281e5182900668648009000e00042af837b073e0e4454f400d8012001c00089b3217a3bdc72782e48013003c00380010012245c2af8926801301ec86a83931e021e3468787950ea2001c00088190eea178c00183c300120ecc2fb8d8f00320302004c65107263c043c9878d1a721d343ca87510eb620643ba85e30c7e0c2401189191c9a0a0c2e084dd1b76386406e40078c020332000c00f000226ac129800d000200244bb854f00fe1e343a08007131e26646fc896b0f2a1d6c06289a11daa00341298001001225dc003898f0a9e01fc3c68741133237e44b5845b101205cc2b6801b12b60e7c002806d0c121e5436c8937011e02a482d8bf712960f842f64007801a094c000800912ee153c3f38505000e011483080bb00ad006e1298009074636a443986bc8013374c6d3806c80030004022806d000e00046e9806c8003369c2b68001001200d41fd40098a6a38e4004800c8003003400085351c72002600487088003003c006801f00ae18ec2fb85e3130a000401490a7070e006c3ca878d1322169c3a88d0f1d6218544a082f1209e010a014c00f001a015c31d85f70bc60e3401487950f1a1d4468786110b4e16a44c88eb1030e25048278960805300a40064001801a015c31d8641003e003c02389850bee12d425e84bb000205e4442852b0fa61f5c006863b0a1a0fbc1f5821b043a0f8c1298bb10fea3a0c3ca82690eb620c4053839f13221d9c1398d04808f00343c0867f00531fd41294001801e003402b863b0b4e16a42d6860f132240347588eab083a250400087810efe19fc68790a7209e0e340c38960800319043e9800f097a12ec3eb8053049a11a432784b5001a18ec24b83ef0a5614f432c80ad16f6335c082806510b631ec61181510001007e02b8641001a18ec00785f70bc6196c2a4855708b642b43ca87930e4e1d443a683a7003e26c42d385ad0b5600a43e7804707de14ac29d853d0cb2013c25e860f00a62de466b875f00ce019449f82850101014e006863b0f7e1a22027ccef104e1852023c00d00ae18ec85687950e4e12d423c8e9107fa3be40468080805314d4707802907dd007e00685490af60fac2be83e304a6007c007800d00ae155c2a487cf008e169c3b3839f07420a8c723892c808f))) (q (q (ReplayFast.packedGroup 4 0xeb400640158006180400083ad011239b4006400f838a000c006883300f9000e00780170036000c33180151c7a0e8c1e08d9b0066389c1b38e57027e20741f6401b802a2a8c00bc015002e2c1486a401786da004200ac0071daa005c003807b00363c043c68d0f003a1dd400f80211186190482680011dc20052010c56d003e00743ba85fb00f6005c00d8f010f1a343c3c9874d0f2a1d4436f86d90c7e196c85585d505e20a143ed8473055e00c430a826701ce19042d584b5209a035c000849704320fbc295865906c20084391849f007e0b5a010c6d9055e0bc402484770b29007e00e87750bf601ec00b801b1e021e543a890ab118e0bc430a84b50db211cc11287db0b4e0a1436f90b90eea035c3048d73095e02f43a282d6803b001c00e8007003e006c1df8017004208ec47a8423000d0086855807b1e021e5400383bf124a183409a82ed1239007e0038137000e37941f1829900f6005c00d8f010f2a1d441df90ab0bee36ec3c9874d0c7e19042b689b10b52030400ed0e70e9d006e003811d124d005e00e801f00be006c00b401f9daa001a00ecee1000d006e03d839d000e3b540354017800e3b5402f89230096005c00d890c802f017c320838d118a001c00b8775077a3bb4689801d00020e140c49061042a01d200ed04d076a) (ReplayFast.packedGroup 3 0x3c1f1800c801f071473686631066000c1de80090ada31a2006c1c5022a42ba004c0150012006c002883d000600041d683e307d23b54067831307063a7408a801300be0ed400c4009875a006c0028001002a15b40048017001900261d6801b000a000408a8b050012003c0c6401b8a96000a004c015000618040028001075a0f8c2b6801b001a39b477b80088037000c3008005002f3c3400e40159bca0f8c2b680031b6e3b5400d8001075a198c00a801d001220cc00b401d8006000404b801c801f198c0458091001d007600e811301c9007600083ad001a0244001811103b207ac616401b8c02000a00bc6010002)) (q (ReplayFast.packedGroup 1 0x714002800d038a0ef4004800f0ada00a400186631c9e044c02e400f8006071458290891daa3dd400683bd0012003c41e83e31bc9003e1f1802e801b) (ReplayFast.packedGroup 0 0x18001000a08640008b05002100163008b050015000600386010002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23088 : (runProg 6 (evenMask 217) (s23088,get4 s23088 0) p23088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  intro h47 h64 h78 h91 h96 h106 h109 h112 h114 h128
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s23088 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4221 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z754 u111 111),Z5194,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6886,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R u53 Z2819 53)⟩,⟨⟨Z175,(R Z4693 u120 120),Z175,Z175⟩,⟨(R u68 Z1016 68),(R Z5524 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1950,Z7250,Z1950,Z1950⟩,Z3337⟩,⟨⟨(R u68 Z379 68),(R (R Z4857 u78 78) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1219 96),(R Z5809 u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u106 Z2187 106) u122 122),Z7742,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3596⟩,⟨⟨Z618,(R Z5010 u126 126),Z618,Z618⟩,⟨Z1481,Z6409,Z1481,Z1481⟩,(R u57 (R u53 Z2518 53) 57),Z3859⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4402,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z5267 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z6937,Z1803,Z1803⟩,(R u57 Z2921 57)⟩,⟨⟨Z237,(R Z4737 u78 78),Z237,Z237⟩,⟨Z1076,(R (R Z5565 u109 109) u127 127),Z1076,Z1076⟩,⟨(R u47 Z1988 47),Z7328,(R u47 Z1988 47),(R u47 Z1988 47)⟩,Z3413⟩,⟨⟨Z440,(R (R (R Z4900 u78 78) u120 120) u127 127),Z440,Z440⟩,⟨Z1290,(R (R (R Z5836 u109 109) u124 124) u127 127),Z1290,Z1290⟩,(R Z2236 u111 111),Z3649⟩,⟨⟨Z658,(R Z5050 u127 127),Z658,Z658⟩,⟨Z1520,Z6588,Z1520,Z1520⟩,(R Z2660 u113 113),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4520,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z938 u27 27),(R (R Z5310 u124 124) u126 126),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),Z7064,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z3000 57)⟩,⟨⟨Z302,(R Z4763 u78 78),Z302,Z302⟩,⟨Z1125,(R Z5682 u109 109),Z1125,Z1125⟩,⟨(R Z2055 u48 48),Z7379,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3489⟩,⟨⟨(R u91 Z529 91),(R Z4929 u109 109),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1375 91),Z6088,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u47 Z2306 47),Z3733⟩,⟨⟨Z676,(R Z5080 u109 109),Z676,Z676⟩,⟨(R u96 Z1582 96),Z6748,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u53 Z2729 53),(R (R Z4047 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4614 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z980 4),Z5385,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),Z7131,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z341 4),(R Z4817 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1172,(R Z5727 u109 109),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7447,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3545⟩,⟨⟨(R u68 Z574 68),(R Z4971 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1410,Z6256,Z1410,Z1410⟩,(R u47 Z2418 47),Z3800⟩,⟨⟨Z719,Z5160,Z719,Z719⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6784,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,Z2753,(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4246 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z5206 u126 126),Z758,Z758⟩,⟨(R u106 Z1749 106),Z6901,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z202 65),(R (R Z4717 u120 120) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),Z5537,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,Z7261,Z1968,Z1968⟩,Z3353⟩,⟨⟨(R u1 Z392 1),(R (R Z4872 u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5813 u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,Z7759,Z2191,Z2191⟩,Z3610⟩,⟨⟨Z639,(R Z5025 u120 120),Z639,Z639⟩,⟨Z1498,Z6493,Z1498,Z1498⟩,(R u114 Z2602 114),Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4418 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z875,(R Z5282 u124 124),Z875,Z875⟩,⟨Z1814,Z6997,Z1814,Z1814⟩,(R u57 Z2928 57)⟩,⟨⟨Z248,(R (R Z4743 u78 78) u109 109),Z248,Z248⟩,⟨Z1095,(R (R Z5585 u124 124) u127 127),Z1095,Z1095⟩,⟨Z2013,Z7343,Z2013,Z2013⟩,Z3422⟩,⟨⟨(R Z466 u42 42),Z4905,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1320,(R (R Z5868 u126 126) u127 127),Z1320,Z1320⟩,(R Z2241 u111 111),Z3679⟩,⟨⟨Z662,(R (R Z5054 u124 124) u126 126),Z662,Z662⟩,⟨(R u96 Z1537 96),Z6727,(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2671,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4549 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z945 91),Z5331,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1854 68),Z7072,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z3011 57)⟩,⟨⟨Z322,(R Z4775 u78 78),Z322,Z322⟩,⟨Z1129,(R (R Z5686 u109 109) u127 127),Z1129,Z1129⟩,⟨(R u112 Z2061 112),Z7399,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3498⟩,⟨⟨Z541,(R Z4935 u126 126),Z541,Z541⟩,⟨(R u91 Z1381 91),Z6148,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2356,Z3739⟩,⟨⟨Z707,(R Z5107 u109 109),Z707,Z707⟩,⟨(R u91 Z1590 91),Z6764,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2736 53),Z4080⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4619 u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z987 4),(R Z5389 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),Z7141,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z351 4),(R (R Z4825 u78 78) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,(R (R Z5731 u109 109) u127 127),Z1179,Z1179⟩,⟨(R u106 Z2164 106),Z7457,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3566⟩,⟨⟨(R u68 Z583 68),(R Z4977 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6280,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,(R (R u47 Z2426 47) u48 48),Z3809⟩,⟨⟨(R u47 Z723 47),(R Z5164 u127 127),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6791,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u53 Z2761 53),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4282 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z782 u32 32) u48 48),Z5226,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1773,Z6913,Z1773,Z1773⟩,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z212 65),(R (R Z4722 u124 124) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1043 53),(R Z5555 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1974,Z7297,Z1974,Z1974⟩,Z3373⟩,⟨⟨(R u65 Z421 65),(R (R Z4878 u78 78) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R Z5828 u109 109) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2198,Z3633⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5031 u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1506,Z6537,Z1506,Z1506⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4493,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z890 u50 50),(R (R Z5288 u109 109) u120 120),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u4 Z1825 4),Z7049,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2938 121)⟩,⟨⟨Z270,(R (R Z4749 u78 78) u126 126),Z270,Z270⟩,⟨Z1101,(R Z5661 u126 126),Z1101,Z1101⟩,⟨(R Z2028 u111 111),Z7356,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3428⟩,⟨⟨Z493,(R Z4917 u120 120),Z493,Z493⟩,⟨Z1331,Z5914,Z1331,Z1331⟩,(R (R Z2264 u42 42) u48 48),Z3692⟩,⟨⟨Z666,Z5059,Z666,Z666⟩,⟨Z1568,Z6736,Z1568,Z1568⟩,(R Z2690 u50 50),(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4589 u109 109),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z956,(R Z5339 u127 127),Z956,Z956⟩,⟨(R u68 Z1862 68),Z7078,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z329,(R Z4785 u78 78),Z329,Z329⟩,⟨Z1137,(R (R Z5706 u124 124) u127 127),Z1137,Z1137⟩,⟨(R Z2079 u120 120),Z7424,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3505⟩,⟨⟨(R u4 Z554 4),Z4943,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1388 91),Z6193,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2370 u42 42) u48 48),Z3756⟩,⟨⟨Z711,(R Z5135 u124 124),Z711,Z711⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6770,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,(R u117 Z2741 117),Z4088⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4634 u109 109) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),(R (R Z5395 u109 109) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,Z7179,Z1928,Z1928⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z365 68),(R (R Z4846 u78 78) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1186,(R (R Z5752 u126 126) u127 127),Z1186,Z1186⟩,⟨(R u106 Z2171 106),Z7479,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3585⟩,⟨⟨(R u68 Z590 68),(R Z4998 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1449,Z6312,Z1449,Z1449⟩,(R u128 (R u112 Z2494 112) 128),Z3828⟩,⟨⟨Z733,(R (R Z5170 u109 109) u126 126),Z733,Z733⟩,⟨(R u1 Z1663 1),Z6825,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 (R u114 Z2786 114) 117),(R Z4158 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4310 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z794 96) 112),(R Z5233 u126 126),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1789,Z6923,Z1789,Z1789⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z219 65),(R (R Z4730 u126 126) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R Z5561 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1978,Z7302,Z1978,Z1978⟩,Z3384⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2223,Z3641⟩,⟨⟨Z654,(R (R Z5035 u109 109) u127 127),Z654,Z654⟩,⟨Z1510,Z6553,Z1510,Z1510⟩,Z2639,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4511 u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u114 Z903 114),(R Z5303 u120 120),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1833 4),Z7058,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R Z279 u78 78),(R Z4756 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1119,(R Z5676 u120 120),Z1119,Z1119⟩,⟨Z2040,Z7362,Z2040,Z2040⟩,Z3470⟩,⟨⟨(R Z517 u27 27),Z4921,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1340 u122 122),Z6016,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u112 Z2275 112),Z3727⟩,⟨⟨Z670,(R Z5071 u126 126),Z670,Z670⟩,⟨(R (R Z1575 u27 27) u32 32),Z6742,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,(R u53 Z2722 53),(R (R Z4041 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4609 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z970,(R Z5370 u124 124),Z970,Z970⟩,⟨(R u53 Z1874 53),Z7114,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z3075 u64 64)⟩,⟨⟨Z334,(R (R Z4796 u78 78) u124 124),Z334,Z334⟩,⟨Z1153,(R Z5721 u120 120),Z1153,Z1153⟩,⟨(R u57 Z2100 57),Z7434,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3531⟩,⟨⟨(R u4 Z561 4),(R Z4950 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1392 91),Z6244,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u47 Z2414 47),Z3787⟩,⟨⟨(R u47 Z715 47),(R Z5140 u109 109),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6777,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u117 Z2749 117),(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4645 u109 109) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),(R (R Z5414 u120 120) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,Z7193,Z1945,Z1945⟩,Z3323⟩,⟨⟨(R u68 Z372 68),(R (R Z4851 u78 78) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),(R (R Z5794 u109 109) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2180 106),Z7644,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3591⟩,⟨⟨Z605,Z5003,Z605,Z605⟩,⟨Z1471,Z6333,Z1471,Z1471⟩,(R u112 Z2498 112),Z3833⟩,⟨⟨Z742,(R (R Z5189 u120 120) u127 127),Z742,Z742⟩,⟨(R u65 Z1700 65),Z6852,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2809 53),Z4197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4222 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z755 u111 111),Z5199,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u106 Z1743 106),Z6891,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u1 Z176 1),(R Z4701 u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1023,(R Z5531 u127 127),Z1023,Z1023⟩,⟨Z1957,Z7252,Z1957,Z1957⟩,Z3341⟩,⟨⟨Z384,(R (R Z4858 u78 78) u127 127),Z384,Z384⟩,⟨(R u96 Z1222 96),(R Z5810 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R u106 Z2188 106) u122 122),Z7749,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3606⟩,⟨⟨Z619,(R Z5011 u127 127),Z619,Z619⟩,⟨Z1495,Z6453,Z1495,Z1495⟩,(R u57 (R u53 Z2524 53) 57),Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z5277 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z6942,Z1805,Z1805⟩,(R u57 Z2922 57)⟩,⟨⟨Z238,(R Z4739 u78 78),Z238,Z238⟩,⟨Z1082,(R Z5580 u127 127),Z1082,Z1082⟩,⟨Z2000,Z7333,Z2000,Z2000⟩,Z3417⟩,⟨⟨Z461,(R (R (R Z4901 u78 78) u124 124) u126 126),Z461,Z461⟩,⟨Z1302,(R (R (R Z5837 u109 109) u126 126) u127 127),Z1302,Z1302⟩,(R Z2237 u111 111),Z3651⟩,⟨⟨Z659,(R (R Z5051 u120 120) u124 124),Z659,Z659⟩,⟨(R u96 Z1527 96),Z6713,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R Z2661 u113 113),Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4522 u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z940,(R (R Z5311 u124 124) u127 127),Z940,Z940⟩,⟨(R u68 Z1848 68),Z7066,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z3001 57)⟩,⟨⟨Z303,(R (R Z4765 u78 78) u124 124),Z303,Z303⟩,⟨Z1126,(R (R Z5683 u109 109) u120 120),Z1126,Z1126⟩,⟨(R Z2056 u48 48),Z7384,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3493⟩,⟨⟨(R u91 Z531 91),Z4932,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1376 91),Z6109,(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u47 Z2310 47),Z3735⟩,⟨⟨Z677,(R Z5084 u120 120),Z677,Z677⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6749,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R u53 Z2731 53),(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4615 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z982 4),(R Z5386 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z7132,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z4818 u78 78) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1174,(R (R Z5728 u109 109) u120 120),Z1174,Z1174⟩,⟨(R u121 Z2123 121),Z7448,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3547⟩,⟨⟨(R u68 Z577 68),Z4974,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6260,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u47 Z2419 47),Z3801⟩,⟨⟨(R u47 Z720 47),(R Z5161 u120 120),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6787,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u53 Z2755 53),(R Z4115 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4249 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R Z5207 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6902,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z206 65),(R (R Z4718 u120 120) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1033 53),(R Z5541 u127 127),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1971,Z7293,Z1971,Z1971⟩,Z3355⟩,⟨⟨(R u1 Z398 1),(R (R Z4873 u78 78) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R (R Z5814 u124 124) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2193,Z7764,Z2193,Z2193⟩,Z3613⟩,⟨⟨(R Z646 u78 78),(R Z5026 u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1499,Z6500,Z1499,Z1499⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4419 u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,(R Z5283 u126 126),Z885,Z885⟩,⟨Z1815,Z7005,Z1815,Z1815⟩,(R u57 Z2929 57)⟩,⟨⟨Z250,(R Z4746 u78 78),Z250,Z250⟩,⟨Z1098,(R (R Z5586 u126 126) u127 127),Z1098,Z1098⟩,⟨(R Z2024 u111 111),Z7349,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3424⟩,⟨⟨(R u106 Z476 106),Z4907,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1322,(R (R (R Z5870 u120 120) u124 124) u127 127),Z1322,Z1322⟩,Z2242,Z3684⟩,⟨⟨Z663,(R (R Z5055 u124 124) u127 127),Z663,Z663⟩,⟨(R (R Z1551 u78 78) u126 126),Z6732,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,Z2683,(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4550 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u91 Z948 91),(R Z5332 u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1857 68),Z7073,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z3013 57)⟩,⟨⟨Z323,(R (R Z4776 u78 78) u109 109),Z323,Z323⟩,⟨Z1130,(R Z5701 u127 127),Z1130,Z1130⟩,⟨(R u112 Z2065 112),Z7400,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3500⟩,⟨⟨Z546,(R Z4936 u127 127),Z546,Z546⟩,⟨(R u91 Z1384 91),Z6156,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2357,Z3741⟩,⟨⟨Z708,(R Z5112 u124 124),Z708,Z708⟩,⟨(R u91 Z1591 91),Z6767,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u117 Z2737 117),Z4085⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4620 u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z989 4),(R Z5392 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z7173,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z352 4),(R Z4840 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,(R Z5746 u127 127),Z1180,Z1180⟩,⟨(R u106 Z2166 106),Z7464,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3581⟩,⟨⟨(R u68 Z586 68),(R Z4978 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6288,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,(R u112 Z2491 112),Z3823⟩,⟨⟨(R u47 Z724 47),(R Z5167 u109 109),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6802,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u53 Z2762 53),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4293,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z5227 u109 109),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1782,Z6917,Z1782,Z1782⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z213 65),(R (R Z4725 u124 124) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1053 117),(R Z5556 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,Z7298,Z1975,Z1975⟩,Z3375⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5829 u109 109) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u47 Z2200 47),Z3635⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5032 u109 109) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1507,Z6541,Z1507,Z1507⟩,Z2613,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4501 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z892,(R (R Z5289 u109 109) u124 124),Z892,Z892⟩,⟨(R u4 Z1827 4),Z7053,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z275 u78 78),(R (R Z4750 u78 78) u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1107,(R Z5662 u127 127),Z1107,Z1107⟩,⟨(R Z2029 u111 111),Z7357,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3446⟩,⟨⟨Z506,(R Z4918 u124 124),Z506,Z506⟩,⟨(R Z1336 u122 122),Z5968,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z2267 u48 48),Z3696⟩,⟨⟨Z667,Z5061,Z667,Z667⟩,⟨Z1569,Z6737,Z1569,Z1569⟩,(R u114 Z2696 114),(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4590 u109 109),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u91 Z958 91),(R Z5362 u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1863 68),Z7080,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3072⟩,⟨⟨Z330,(R Z4788 u78 78),Z330,Z330⟩,⟨Z1146,(R (R Z5707 u126 126) u127 127),Z1146,Z1146⟩,⟨Z2083,Z7425,Z2083,Z2083⟩,Z3506⟩,⟨⟨(R u4 Z555 4),(R Z4944 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1389 91),Z6200,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u112 (R u106 Z2385 106) 112),Z3763⟩,⟨⟨(R u47 Z712 47),(R Z5136 u126 126),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u96 Z1637 96),Z6773,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u117 Z2743 117),(R Z4089 u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4637 u109 109) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),(R (R Z5396 u109 109) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,Z7184,Z1931,Z1931⟩,Z3317⟩,⟨⟨(R u68 Z366 68),(R (R Z4847 u78 78) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1195,(R Z5791 u109 109),Z1195,Z1195⟩,⟨(R u106 Z2173 106),Z7512,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3586⟩,⟨⟨Z599,(R Z4999 u124 124),Z599,Z599⟩,⟨Z1450,Z6316,Z1450,Z1450⟩,(R u112 Z2495 112),Z3829⟩,⟨⟨Z734,(R (R Z5171 u109 109) u127 127),Z734,Z734⟩,⟨(R u1 Z1674 1),Z6835,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u117 Z2789 117),Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z803 96) 112),(R Z5234 u127 127),(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨Z1796,Z6928,Z1796,Z1796⟩,(R u57 Z2917 57)⟩,⟨⟨Z225,(R (R Z4731 u126 126) u127 127),Z225,Z225⟩,⟨(R u117 Z1065 117),(R (R Z5562 u109 109) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1982 47),Z7303,(R u47 Z1982 47),(R u47 Z1982 47)⟩,Z3385⟩,⟨⟨(R u65 Z430 65),(R (R Z4896 u78 78) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5833 u109 109) u120 120) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2224,Z3642⟩,⟨⟨Z655,(R Z5047 u120 120),Z655,Z655⟩,⟨Z1517,Z6556,Z1517,Z1517⟩,Z2645,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4517,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u114 Z908 114),(R Z5305 u126 126),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1834 4),Z7059,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z280 u78 78),(R Z4757 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1120,(R Z5677 u124 124),Z1120,Z1120⟩,⟨Z2042,Z7364,Z2042,Z2042⟩,Z3471⟩,⟨⟨(R Z518 u27 27),Z4923,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1370 91),Z6040,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u112 (R u106 Z2279 106) 112),Z3729⟩,⟨⟨Z671,Z5074,Z671,Z671⟩,⟨(R (R Z1576 u27 27) u32 32),Z6743,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,(R u53 Z2724 53),(R (R Z4043 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4610 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z973 4),(R Z5371 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z7118,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4797 u78 78) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,(R Z5722 u124 124),Z1161,Z1161⟩,⟨(R u57 Z2102 57),Z7439,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3534⟩,⟨⟨(R u4 Z563 4),(R Z4951 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1393 91),Z6248,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u47 Z2415 47),Z3789⟩,⟨⟨Z716,(R Z5146 u126 126),Z716,Z716⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6781,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u117 Z2750 117),Z4101⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4646 u109 109) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),(R (R Z5415 u124 124) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1946,Z7198,Z1946,Z1946⟩,Z3325⟩,⟨⟨(R u68 Z373 68),(R Z4854 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1210 96),(R (R Z5795 u109 109) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u106 Z2183 106) u122 122),Z7648,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3593⟩,⟨⟨Z607,(R Z5004 u109 109),Z607,Z607⟩,⟨Z1472,Z6336,Z1472,Z1472⟩,(R u128 (R u112 Z2499 112) 128),Z3837⟩,⟨⟨Z743,(R (R Z5190 u124 124) u126 126),Z743,Z743⟩,⟨(R Z1706 u113 113),Z6870,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2810 53),Z4217⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4223 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z756 u111 111),(R Z5200 u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u114 Z1744 114),Z6892,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u1 Z180 1),(R Z4705 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1027 53),Z5533,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,Z7253,Z1963,Z1963⟩,Z3351⟩,⟨⟨Z387,(R (R Z4868 u78 78) u109 109),Z387,Z387⟩,⟨(R Z1231 u120 120),(R (R Z5811 u120 120) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2189,Z7750,Z2189,Z2189⟩,Z3608⟩,⟨⟨Z620,(R Z5021 u109 109),Z620,Z620⟩,⟨Z1496,Z6477,Z1496,Z1496⟩,(R u57 (R u53 Z2525 53) 57),Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4409 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5280,Z864,Z864⟩,⟨Z1808,Z6973,Z1808,Z1808⟩,(R u57 Z2926 57)⟩,⟨⟨Z242,(R Z4740 u78 78),Z242,Z242⟩,⟨Z1088,(R (R Z5583 u120 120) u127 127),Z1088,Z1088⟩,⟨Z2007,Z7338,Z2007,Z2007⟩,Z3418⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4902 u78 78) u124 124) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1310,(R (R Z5865 u120 120) u127 127),Z1310,Z1310⟩,(R Z2238 u111 111),Z3671⟩,⟨⟨Z660,(R (R Z5052 u120 120) u126 126),Z660,Z660⟩,⟨(R u96 Z1528 96),Z6716,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R Z2665 u113 113),(R Z3973 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4524 u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z941 u27 27),(R (R Z5312 u126 126) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),Z7070,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z3002 57)⟩,⟨⟨Z316,(R (R Z4766 u78 78) u126 126),Z316,Z316⟩,⟨Z1127,(R (R Z5684 u109 109) u124 124),Z1127,Z1127⟩,⟨(R u112 Z2058 112),Z7388,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3495⟩,⟨⟨(R u91 Z535 91),(R Z4933 u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1377 91),Z6124,(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2320,Z3737⟩,⟨⟨Z705,(R Z5086 u126 126),Z705,Z705⟩,⟨(R u96 (R u91 Z1585 91) 96),Z6755,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,(R u53 Z2732 53),Z4052⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4617 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z984 4),(R Z5387 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z7133,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R Z4823 u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1176,(R (R Z5729 u109 109) u124 124),Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z7449,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3548⟩,⟨⟨(R u68 Z580 68),(R Z4975 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6272,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u47 Z2420 47),Z3803⟩,⟨⟨(R u47 Z721 47),(R Z5162 u124 124),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u96 Z1649 96),Z6788,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u53 Z2756 53),(R Z4116 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4250 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z780 u48 48),Z5223,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1765,Z6907,Z1765,Z1765⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z207 65),(R (R Z4719 u120 120) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),(R Z5551 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1972,Z7295,Z1972,Z1972⟩,Z3357⟩,⟨⟨(R u65 Z415 65),(R (R Z4874 u78 78) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R (R Z5815 u124 124) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u47 Z2194 47),Z3620⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5027 u126 126),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1500,Z6533,Z1500,Z1500⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4478,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z887 u50 50),(R Z5284 u127 127),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1818,Z7038,Z1818,Z1818⟩,(R u121 Z2935 121)⟩,⟨⟨Z251,(R (R Z4747 u78 78) u120 120),Z251,Z251⟩,⟨Z1099,Z5654,Z1099,Z1099⟩,⟨(R Z2025 u111 111),Z7353,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3425⟩,⟨⟨(R u106 Z482 106),Z4912,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1326,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1326,Z1326⟩,Z2250,Z3689⟩,⟨⟨Z664,(R (R Z5056 u126 126) u127 127),Z664,Z664⟩,⟨Z1553,Z6733,Z1553,Z1553⟩,Z2684,(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4551 u127 127),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u91 Z952 91),(R Z5337 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1859 68),Z7076,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z3039 121)⟩,⟨⟨Z327,(R (R Z4781 u78 78) u124 124),Z327,Z327⟩,⟨Z1134,(R (R Z5704 u120 120) u127 127),Z1134,Z1134⟩,⟨(R u112 Z2067 112),Z7407,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3501⟩,⟨⟨(R u4 Z548 4),Z4938,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1386 91),Z6164,(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2358,Z3749⟩,⟨⟨(R u47 Z709 47),(R Z5113 u126 126),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1593,Z6768,Z1593,Z1593⟩,(R u117 Z2739 117),Z4086⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4629 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z990 4),(R (R Z5393 u109 109) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z7176,Z1924,Z1924⟩,Z3183⟩,⟨⟨(R u4 Z353 4),(R (R Z4841 u78 78) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,(R (R Z5749 u120 120) u127 127),Z1181,Z1181⟩,⟨(R u106 Z2167 106),Z7470,(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3582⟩,⟨⟨(R u68 Z587 68),Z4993,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,Z6304,Z1447,Z1447⟩,(R u128 (R u112 Z2492 112) 128),Z3826⟩,⟨⟨(R u47 Z725 47),(R (R Z5168 u109 109) u120 120),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u96 Z1653 96),Z6819,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u53 Z2763 53),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4301 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z790 96),(R Z5231 u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1787,Z6920,Z1787,Z1787⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z214 65),(R (R Z4727 u124 124) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),(R Z5557 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,Z7299,Z1976,Z1976⟩,Z3376⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5830 u109 109) u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u47 Z2207 47),Z3637⟩,⟨⟨(R Z651 u109 109),(R (R Z5033 u109 109) u124 124),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1508,Z6545,Z1508,Z1508⟩,Z2634,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4509 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u114 Z897 114),(R (R Z5290 u109 109) u126 126),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1828 4),Z7056,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z276 u78 78),(R Z4752 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1113,(R Z5672 u109 109),Z1113,Z1113⟩,⟨Z2030,Z7358,Z2030,Z2030⟩,Z3456⟩,⟨⟨(R Z514 u27 27),(R Z4919 u126 126),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1337 u122 122),Z5972,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u112 (R u106 Z2269 106) 112),Z3725⟩,⟨⟨Z668,(R Z5065 u109 109),Z668,Z668⟩,⟨Z1573,Z6738,Z1573,Z1573⟩,(R (R Z2717 u120 120) u124 124),(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4592 u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u91 Z961 91),Z5364,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1864 68),Z7085,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z3073 u64 64)⟩,⟨⟨Z332,(R Z4790 u78 78),Z332,Z332⟩,⟨Z1151,(R Z5717 u109 109),Z1151,Z1151⟩,⟨(R u57 Z2095 57),Z7428,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3527⟩,⟨⟨(R u4 Z557 4),(R Z4948 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1390 91),Z6220,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u47 Z2412 47),Z3784⟩,⟨⟨Z713,(R Z5137 u127 127),Z713,Z713⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6774,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u117 Z2744 117),(R Z4090 u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4638 u109 109) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),(R Z5411 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z7190,Z1937,Z1937⟩,Z3319⟩,⟨⟨(R u68 Z367 68),(R (R Z4848 u78 78) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1198,(R (R Z5792 u109 109) u120 120),Z1198,Z1198⟩,⟨(R u106 Z2175 106),Z7527,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3587⟩,⟨⟨Z602,(R Z5000 u126 126),Z602,Z602⟩,⟨Z1469,Z6328,Z1469,Z1469⟩,(R u128 (R u112 Z2496 112) 128),Z3830⟩,⟨⟨Z736,(R Z5186 u127 127),Z736,Z736⟩,⟨(R u65 Z1689 65),Z6839,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2807 53),(R Z4182 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4390 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u112 (R u96 Z804 96) 112),Z5259,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1797,Z6934,Z1797,Z1797⟩,(R u57 Z2918 57)⟩,⟨⟨Z228,(R Z4733 u78 78),Z228,Z228⟩,⟨(R u117 Z1067 117),(R (R Z5563 u109 109) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z7305,Z1984,Z1984⟩,Z3388⟩,⟨⟨(R u65 Z431 65),(R (R Z4897 u78 78) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R (R (R Z5834 u109 109) u120 120) u127 127),Z1288,Z1288⟩,Z2230,Z3644⟩,⟨⟨Z656,(R Z5048 u124 124),Z656,Z656⟩,⟨Z1518,Z6561,Z1518,Z1518⟩,Z2647,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4518,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z911,(R Z5306 u127 127),Z911,Z911⟩,⟨(R u4 Z1836 4),Z7062,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2950 57)⟩,⟨⟨Z281,(R Z4759 u78 78),Z281,Z281⟩,⟨Z1123,(R Z5678 u126 126),Z1123,Z1123⟩,⟨Z2046,Z7366,Z2046,Z2046⟩,Z3472⟩,⟨⟨(R Z519 u27 27),Z4926,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1372 91),Z6044,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u112 (R u106 Z2281 106) 112),Z3730⟩,⟨⟨Z672,Z5077,Z672,Z672⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6744,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R u53 Z2725 53),(R (R Z4045 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4611 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z976 4),(R Z5372 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z7123,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z4798 u78 78) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1163,(R Z5723 u126 126),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7440,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3536⟩,⟨⟨(R u4 Z564 4),Z4968,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z6252,Z1394,Z1394⟩,(R u47 Z2416 47),Z3794⟩,⟨⟨Z717,(R Z5147 u127 127),Z717,Z717⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6782,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u117 Z2751 117),(R Z4109 u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4647 u109 109) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),(R (R Z5416 u124 124) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1948,Z7239,Z1948,Z1948⟩,Z3327⟩,⟨⟨(R u68 Z377 68),(R (R Z4855 u78 78) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1213 96),(R Z5807 u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u106 Z2185 106) u122 122),Z7693,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3594⟩,⟨⟨Z609,(R Z5008 u120 120),Z609,Z609⟩,⟨Z1473,Z6344,Z1473,Z1473⟩,(R u128 (R u112 Z2500 112) 128),Z3854⟩,⟨⟨Z745,(R (R Z5191 u124 124) u127 127),Z745,Z745⟩,⟨Z1712,Z6874,Z1712,Z1712⟩,(R u53 Z2817 53),Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4233,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z757 u111 111),(R Z5205 u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z6897,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u1 Z186 1),(R (R Z4714 u120 120) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1030 53),(R Z5534 u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1965,Z7260,Z1965,Z1965⟩,Z3352⟩,⟨⟨(R u1 Z389 1),(R Z4871 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5812 u120 120) u126 126),Z1235,Z1235⟩,⟨(R u47 Z2190 47),Z7755,(R u47 Z2190 47),(R u47 Z2190 47)⟩,Z3609⟩,⟨⟨Z637,Z5024,Z637,Z637⟩,⟨Z1497,Z6480,Z1497,Z1497⟩,(R u114 Z2598 114),Z3862⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4414 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,(R Z5281 u120 120),Z869,Z869⟩,⟨Z1813,Z6992,Z1813,Z1813⟩,(R u57 Z2927 57)⟩,⟨⟨Z243,(R Z4742 u78 78),Z243,Z243⟩,⟨Z1090,(R (R Z5584 u124 124) u126 126),Z1090,Z1090⟩,⟨Z2010,Z7339,Z2010,Z2010⟩,Z3420⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4903 u78 78) u126 126) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1313,(R (R Z5867 u124 124) u127 127),Z1313,Z1313⟩,(R Z2240 u111 111),Z3675⟩,⟨⟨Z661,(R (R Z5053 u120 120) u127 127),Z661,Z661⟩,⟨Z1531,Z6722,Z1531,Z1531⟩,Z2666,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4533,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z943 u27 27),Z5329,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1853 68),Z7071,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3010 57)⟩,⟨⟨Z317,(R (R Z4767 u78 78) u127 127),Z317,Z317⟩,⟨Z1128,(R (R Z5685 u109 109) u126 126),Z1128,Z1128⟩,⟨Z2060,Z7393,Z2060,Z2060⟩,Z3496⟩,⟨⟨(R u91 Z538 91),(R Z4934 u124 124),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1379 91),Z6129,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2348,Z3738⟩,⟨⟨Z706,(R Z5087 u127 127),Z706,Z706⟩,⟨(R u96 Z1587 96),Z6760,(R u96 Z1587 96),(R u96 Z1587 96)⟩,(R u53 Z2735 53),Z4068⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4618 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z986 4),(R Z5388 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z7135,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z4824 u78 78) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1177,(R (R Z5730 u109 109) u126 126),Z1177,Z1177⟩,⟨(R u106 Z2163 106),Z7451,(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3550⟩,⟨⟨(R u68 Z581 68),(R Z4976 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6276,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R u47 Z2421 47),Z3806⟩,⟨⟨Z722,(R Z5163 u126 126),Z722,Z722⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6789,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u53 Z2757 53),(R Z4117 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4251 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z781 u32 32) u48 48),Z5224,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1771,Z6908,Z1771,Z1771⟩,Z2878⟩,⟨⟨(R u65 Z208 65),(R (R Z4721 u124 124) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1041 53),Z5554,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1973,Z7296,Z1973,Z1973⟩,Z3359⟩,⟨⟨(R u65 Z418 65),(R (R Z4875 u78 78) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5816 u126 126) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u47 Z2196 47),Z3632⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5028 u127 127),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1505,Z6536,Z1505,Z1505⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4482 u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z888 u50 50),(R Z5287 u109 109),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u4 Z1822 4),Z7044,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2937 121)⟩,⟨⟨Z264,(R (R Z4748 u78 78) u124 124),Z264,Z264⟩,⟨Z1100,(R Z5655 u109 109),Z1100,Z1100⟩,⟨(R Z2027 u111 111),Z7354,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3427⟩,⟨⟨(R Z487 u78 78),(R Z4913 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1328,(R (R (R Z5872 u124 124) u126 126) u127 127),Z1328,Z1328⟩,Z2252,Z3691⟩,⟨⟨Z665,Z5057,Z665,Z665⟩,⟨Z1567,Z6734,Z1567,Z1567⟩,(R Z2689 u50 50),(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4552 u127 127),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u91 Z954 91),(R Z5338 u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1860 68),Z7077,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z328,(R (R Z4783 u78 78) u127 127),Z328,Z328⟩,⟨Z1135,(R (R Z5705 u124 124) u126 126),Z1135,Z1135⟩,⟨(R u112 Z2071 112),Z7423,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3503⟩,⟨⟨(R u4 Z551 4),Z4940,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1387 91),Z6172,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2368,Z3754⟩,⟨⟨Z710,(R Z5134 u120 120),Z710,Z710⟩,⟨(R u91 Z1596 91),Z6769,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u117 Z2740 117),Z4087⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4630 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z999 68),(R (R Z5394 u109 109) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1926,Z7178,Z1926,Z1926⟩,(R u47 Z3230 47)⟩,⟨⟨(R u68 Z361 68),(R Z4844 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,(R (R Z5751 u124 124) u127 127),Z1182,Z1182⟩,⟨(R u106 Z2169 106),Z7475,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3583⟩,⟨⟨(R u68 Z589 68),(R Z4994 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1448,Z6309,Z1448,Z1448⟩,(R u112 Z2493 112),Z3827⟩,⟨⟨Z732,(R (R Z5169 u109 109) u124 124),Z732,Z732⟩,⟨Z1659,Z6823,Z1659,Z1659⟩,(R u117 (R u114 Z2785 114) 117),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4306 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z792 96),(R Z5232 u124 124),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1788,Z6922,Z1788,Z1788⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z218 65),(R (R Z4729 u126 126) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),(R Z5558 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z7301,Z1977,Z1977⟩,Z3382⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5831 u109 109) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2219,Z3639⟩,⟨⟨Z653,(R (R Z5034 u109 109) u126 126),Z653,Z653⟩,⟨Z1509,Z6549,Z1509,Z1509⟩,Z2635,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4510 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u114 Z899 114),(R (R Z5291 u109 109) u127 127),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1831 4),Z7057,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2944 121)⟩,⟨⟨Z277,(R Z4754 u78 78),Z277,Z277⟩,⟨Z1114,Z5675,Z1114,Z1114⟩,⟨Z2033,Z7360,Z2033,Z2033⟩,Z3469⟩,⟨⟨Z515,(R Z4920 u127 127),Z515,Z515⟩,⟨(R Z1338 u122 122),Z5989,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u106 Z2272 106),Z3726⟩,⟨⟨Z669,(R Z5070 u124 124),Z669,Z669⟩,⟨(R (R Z1574 u27 27) u32 32),Z6739,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u53 Z2721 53),(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4606 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z966,(R Z5365 u109 109),Z966,Z966⟩,⟨Z1871,Z7108,Z1871,Z1871⟩,(R Z3074 u64 64)⟩,⟨⟨Z333,(R (R Z4791 u78 78) u109 109),Z333,Z333⟩,⟨Z1152,Z5720,Z1152,Z1152⟩,⟨(R u57 Z2097 57),Z7430,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3528⟩,⟨⟨(R u4 Z560 4),(R Z4949 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1391 91),Z6236,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u47 Z2413 47),Z3786⟩,⟨⟨(R u47 Z714 47),Z5139,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u96 Z1640 96),Z6775,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u117 Z2745 117),(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4642 u109 109) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),(R (R Z5413 u120 120) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,Z7192,Z1939,Z1939⟩,Z3321⟩,⟨⟨(R u68 Z371 68),(R Z4850 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R (R Z5793 u109 109) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2177 106),Z7593,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3589⟩,⟨⟨Z603,(R Z5001 u127 127),Z603,Z603⟩,⟨Z1470,Z6329,Z1470,Z1470⟩,(R u128 (R u112 Z2497 112) 128),Z3832⟩,⟨⟨Z737,(R (R Z5188 u120 120) u126 126),Z737,Z737⟩,⟨(R u65 Z1698 65),Z6844,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2808 53),(R Z4186 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4391 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z5260 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z6936,Z1802,Z1802⟩,(R u57 Z2920 57)⟩,⟨⟨Z236,(R Z4734 u78 78),Z236,Z236⟩,⟨(R u117 Z1069 117),(R (R Z5564 u109 109) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1986 47),Z7316,(R u47 Z1986 47),(R u47 Z1986 47)⟩,Z3412⟩,⟨⟨Z436,(R (R (R Z4899 u78 78) u120 120) u126 126),Z436,Z436⟩,⟨Z1289,(R (R (R Z5835 u109 109) u124 124) u126 126),Z1289,Z1289⟩,Z2235,Z3647⟩,⟨⟨Z657,(R Z5049 u126 126),Z657,Z657⟩,⟨Z1519,Z6584,Z1519,Z1519⟩,Z2649,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4519,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z917,(R (R Z5309 u120 120) u127 127),Z917,Z917⟩,⟨(R u4 Z1837 4),Z7063,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2953 57)⟩,⟨⟨Z301,(R (R Z4760 u78 78) u109 109),Z301,Z301⟩,⟨Z1124,(R Z5679 u127 127),Z1124,Z1124⟩,⟨(R Z2052 u48 48),Z7373,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3488⟩,⟨⟨(R u91 Z525 91),Z4928,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1373 91),Z6061,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u47 Z2299 47),Z3732⟩,⟨⟨Z675,Z5079,Z675,Z675⟩,⟨(R u96 Z1581 96),Z6746,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2728 53),(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4613 u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z978 4),(R Z5382 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1888 53),Z7128,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z340 4),(R Z4815 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1167,(R Z5724 u127 127),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7444,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3540⟩,⟨⟨(R u4 Z566 4),Z4970,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1409,Z6253,Z1409,Z1409⟩,(R u47 Z2417 47),Z3799⟩,⟨⟨(R u47 Z718 47),(R Z5157 u109 109),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u96 Z1646 96),Z6783,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u117 (R Z2752 u113 113) 117),(R Z4111 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4648 u109 109) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1015 68),(R (R Z5417 u126 126) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1949,Z7248,Z1949,Z1949⟩,Z3331⟩,⟨⟨(R u68 Z378 68),(R (R Z4856 u78 78) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1216 96),(R Z5808 u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7737,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3595⟩,⟨⟨Z615,(R Z5009 u124 124),Z615,Z615⟩,⟨Z1476,Z6361,Z1476,Z1476⟩,(R u112 (R Z2502 u111 111) 112),Z3858⟩,⟨⟨(R Z753 u111 111),(R (R Z5192 u126 126) u127 127),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1734 u42 42),Z6885,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2818 53),Z4219⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23088 ok23088)
