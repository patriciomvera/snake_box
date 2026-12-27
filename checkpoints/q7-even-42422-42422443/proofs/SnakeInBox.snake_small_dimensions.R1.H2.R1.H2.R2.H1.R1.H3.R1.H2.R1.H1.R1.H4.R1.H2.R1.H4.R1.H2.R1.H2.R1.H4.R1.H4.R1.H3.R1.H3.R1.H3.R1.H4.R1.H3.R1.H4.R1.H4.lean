import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s35803 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3277079) (lf 8191201126827155750932) (lf 548869)) (node (lf 7046766629) (lf 981883683739484212) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 9371729710346070769708) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 1022435872601735188) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 3342663) (lf 8191183119025716002848) (lf 7379454317793767374980)) (node (lf 11879702671) (lf 963882476215304197) (lf 11879702671) (lf 11879702671)) (node (lf 1071978771065127054) (lf 9371972905825460846638) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315693645) (lf 1022425979412856888) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182836929063844724740) (lf 3473789) (lf 7674728341350577111096) (lf 10182836929063844724740)) (node (lf 1499191) (lf 1117018059967332357) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 8486484160886587736122) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 7969714092754625363980) (lf 2023651) (lf 2023651))) (node (node (lf 33537050976269) (lf 139646432673799) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058221) (lf 1144009971319816220) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 9150621013826612281444) (lf 6376087639) (lf 6376087639)) (node (lf 1121531563521802424) (lf 6936696425724523053070) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1597575) (lf 3244331) (lf 8117288050842128351254) (lf 1597575)) (node (lf 3154485291) (lf 1144013270459334708) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 9297996777246626889772) (lf 1663115) (lf 1663115)) (node (lf 136905372803303) (lf 1022407286104293408) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017453136398098436) (lf 3277145) (lf 8560280130087163756576) (lf 81000834017453136398098436)) (node (lf 16174686383) (lf 1117004866700378188) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 9150548929844295155764) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 1022438074846249028) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 112159246352389) (lf 8191327249606954909756) (lf 1253401)) (node (lf 16577388711) (lf 1117019160485757030) (lf 16577388711) (lf 16577388711)) (node (lf 9076770979996205891734) (lf 8486466156383682871372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 6936768482219049484300) (lf 7852564533) (lf 7852564533))) (node (node (lf 1319065) (lf 1026915279751708679) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 1135007169977434140) (lf 1515681) (lf 1515681)) (node (lf 14966988961) (lf 9372081028500401651824) (lf 14966988961) (lf 14966988961)) (node (lf 1139548161054703836) (lf 8560081961807954444302) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1613957) (lf 3473717) (lf 7674638250666331865110) (lf 1613957)) (node (lf 33538124849165) (lf 1116992772072472630) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 9371927868729675431980) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579047833768) (lf 747687706351681572) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288473615) (lf 3506533) (lf 6789194543922755797030) (lf 3288473615)) (node (lf 12550840499) (lf 1080981567373705302) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 8855274924974350483510) (lf 14698569923) (lf 14698569923)) (node (lf 1958063) (lf 1130525567025397852) (lf 1958063) (lf 1958063))) (node (node (lf 12416393365) (lf 102258473926661) (lf 12416393365) (lf 12416393365)) (node (lf 12416639145) (lf 1135043454599921784) (lf 12416639145) (lf 12416639145)) (node (lf 2040025) (lf 9150621000632472748108) (lf 2040025) (lf 2040025)) (node (lf 8523800679) (lf 8191201122429109239820) (lf 8523800679) (lf 8523800679))) (node (node (lf 99517413531813) (lf 810743599364210734) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953832472922519257092) (lf 1117004865827602460) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892579) (lf 1022431474018287628) (lf 1892579) (lf 1892579)) (node (lf 211114555015280) (lf 7305586274501646270484) (lf 211114555015280) (lf 211114555015280)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 6493992592248802672672) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 1026922978548154426) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415695) (lf 7527109347266800336942) (lf 14027415695) (lf 14027415695)) (node (lf 1958115) (lf 1022435873809694758) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 3359091) (lf 7969840213335401267248) (lf 14027071633)) (node (lf 101716973740197) (lf 1080983766396960858) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443285653) (lf 9371972910223507357750) (lf 16443285653) (lf 16443285653)) (node (lf 1085498367650955440) (lf 8559955859918876213260) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214830101) (lf 126452763508764) (lf 2214830101) (lf 2214830101)) (node (lf 1548349) (lf 1035922479140667420) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 9372062999808240975958) (lf 68725718605901) (lf 68725718605901)) (node (lf 9372063017957162926262) (lf 5903633721598635327502) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127005875314855) (lf 1116988373152940037) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503794375) (lf 1117018059967332380) (lf 15503794375) (lf 15503794375)) (node (lf 8707908163813707907236) (lf 1022425976594284558) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178765) (lf 7231862348601457147924) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3211553) (lf 8117504222524730900500) (lf 155659)) (node (lf 11342766245) (lf 1080962874132037637) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 8412526040109193527340) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 1022407285433204758) (lf 1908841) (lf 1908841))) (node (node (lf 122891) (lf 3457357) (lf 8117414157129253093408) (lf 122891)) (node (lf 11745452175) (lf 981896877879017548) (lf 11745452175) (lf 11745452175)) (node (lf 1513254010118275088) (lf 9372062977818008420398) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7315497005) (lf 1044959920468590648) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 3383707) (lf 8191327247407931654200) (lf 810731505810817156)) (node (lf 11437512781245968597014) (lf 1135032458745249797) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 135804250415303) (lf 9371927876426256826426) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 6125057699778824273932) (lf 2056403) (lf 2056403))) (node (node (lf 270351) (lf 819749699107340332) (lf 270351) (lf 270351)) (node (lf 1135011022429913260) (lf 1026919677798285340) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1827035) (lf 9372026978707803340900) (lf 1827035) (lf 1827035)) (node (lf 1024123) (lf 7969714093854136991758) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3457325) (lf 6493992586751244533782) (lf 1335443)) (node (lf 11745468587) (lf 918834388602028086) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 8412634126500250615852) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835915945) (lf 1022420480244023328) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 7674593222366639472676) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 1135019265344110668) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 9150566944242804670516) (lf 16174948497) (lf 16174948497)) (node (lf 8523735143) (lf 1022435875957178438) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 138547525812229) (lf 8560289152679581302844) (lf 5972893719)) (node (lf 1515577) (lf 1144040757645852677) (lf 1515577) (lf 1515577)) (node (lf 1549287205854838808) (lf 9371909871923351961676) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16712114357) (lf 8191147079233580695564) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476967587) (lf 1035922481355735084) (lf 11476967587) (lf 11476967587)) (node (lf 12685025441) (lf 981886979388424220) (lf 12685025441) (lf 12685025441)) (node (lf 14564335777) (lf 675616916563476492) (lf 14564335777) (lf 14564335777)) (node (lf 9335178535360133824700) (lf 8117414147233648443406) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 581639) (lf 3424567) (lf 8191183113528157863958) (lf 581639)) (node (lf 90673421184014633310388236) (lf 1135007170716205110) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 9298185928430976794668) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 1022424878559035428) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 3424615) (lf 8560118003799113007142) (lf 5435957261)) (node (lf 12282388627) (lf 1135024762163740677) (lf 12282388627) (lf 12282388627)) (node (lf 14564352149) (lf 7896125297933001785398) (lf 14564352149) (lf 14564352149)) (node (lf 62129454063665) (lf 5903597691702104670220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14564139161) (lf 112159112134684) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297241) (lf 1144050653854679160) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711885001) (lf 9372062994310682837068) (lf 16711885001) (lf 16711885001)) (node (lf 7986798647) (lf 8117504218126684389388) (lf 7986798647) (lf 7986798647))) (node (node (lf 6641602578041397330052) (lf 918829990421299246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369543875) (lf 1035945568885194780) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 1022439170599796748) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260675) (lf 6493974571253223391252) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384583) (lf 3547567) (lf 6789149504627947126816) (lf 1384583)) (node (lf 8707655931444491223180) (lf 1080966172666970119) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966988943) (lf 9150422825756193669166) (lf 14966988943) (lf 14966988943)) (node (lf 1859787) (lf 1022420481317765168) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 3506547) (lf 7674728336952530599984) (lf 1543675923)) (node (lf 103916265447589) (lf 1135026961187028997) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098997070428668052) (lf 9298276005921082507318) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 958547) (lf 6493929530858903093260) (lf 958547) (lf 958547))) (node (node (lf 1946329101) (lf 131950321729564) (lf 1946329101) (lf 1946329101)) (node (lf 33539064438813) (lf 1144008871808172060) (lf 33539064438813) (lf 33539064438813)) (node (lf 1567303803656044572) (lf 9298185953719744233562) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 8120901689) (lf 6789077437138304417806) (lf 8120901689) (lf 8120901689))) (node (node (lf 6715398561535624495238) (lf 1135002772669693998) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 1117019159478976540) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 1022439170734014478) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293453) (lf 6789194534027151147028) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 6051252714582900473878) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1116991672560844852) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 6863008545114027376684) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 1022424877619511318) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476787339) (lf 3260753) (lf 8117450185926272122912) (lf 11476787339)) (node (lf 26941189365777) (lf 1026932871938015239) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712333) (lf 8043618184630142189620) (lf 1712333) (lf 1712333)) (node (lf 16175177901) (lf 1022435875286089788) (lf 16175177901) (lf 16175177901))) (node (node (lf 100615582834835) (lf 3506559) (lf 7674728343549600366652) (lf 100615582834835)) (node (lf 12416639143) (lf 1144039658604183652) (lf 12416639143) (lf 12416639143)) (node (lf 122609976631447) (lf 9371972912422530613306) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 7231862344203410636812) (lf 1728691) (lf 1728691))) (node (node (lf 6375612431) (lf 918828890909671468) (lf 6375612431) (lf 6375612431)) (node (lf 1499311) (lf 1135006070465789980) (lf 1499311) (lf 1499311)) (node (lf 2089183) (lf 9150666050922397696102) (lf 2089183) (lf 2089183)) (node (lf 2072827) (lf 6125057700878335901710) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1089541) (lf 3457327) (lf 6789149499130388987926) (lf 1089541)) (node (lf 12550791339) (lf 981884783385329718) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 8043744281021662281772) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835899593) (lf 1022431475360464928) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3154255887) (lf 3539291) (lf 8191147092427720228900) (lf 3154255887)) (node (lf 16174686353) (lf 981902372551442437) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 9371972909123995729972) (lf 6107586627) (lf 6107586627)) (node (lf 17114734831) (lf 1022435876628267088) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825475609) (lf 95666437472284) (lf 8191345275000580702288) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 1135039056553410672) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549304248486395928) (lf 9150566957436944203852) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2007269) (lf 7674674273965792755724) (lf 2007269) (lf 2007269))) (node (node (lf 55528894275619) (lf 1116987274514333740) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570601027) (lf 1116994970222805020) (lf 5570601027) (lf 5570601027)) (node (lf 122060556337312) (lf 1022407284762116108) (lf 122060556337312) (lf 122060556337312)) (node (lf 17114783967) (lf 8560226076996030562318) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1630343) (lf 3277113) (lf 8191237156723686408214) (lf 1630343)) (node (lf 97318390292621) (lf 918836583665713157) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 9372026947921477763116) (lf 130306960629901) (lf 130306960629901)) (node (lf 811051) (lf 1022438072698765348) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 3359083) (lf 8191345251910836518950) (lf 9731956877)) (node (lf 1482805) (lf 1144031962022789206) (lf 1482805) (lf 1482805)) (node (lf 14832836805) (lf 8486466144289054965814) (lf 14832836805) (lf 14832836805)) (node (lf 132507057856721) (lf 6493920523659648335884) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 745501) (lf 119852807454725) (lf 745501) (lf 745501)) (node (lf 136901614280873) (lf 783720896249823260) (lf 136901614280873) (lf 136901614280873)) (node (lf 6241869899) (lf 9298140915524447191126) (lf 6241869899) (lf 6241869899)) (node (lf 16712130775) (lf 8191327223218675843084) (lf 16712130775) (lf 16712130775))) (node (node (lf 8412526040113757855876) (lf 981880385338818606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 1144031961552699420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 1022405085873045518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3227973) (lf 6789194540624220913696) (lf 1384581)) (node (lf 1433647) (lf 1116994971229945914) (lf 1433647) (lf 1433647)) (node (lf 14966939791) (lf 8043699246124900122670) (lf 14966939791) (lf 14966939791)) (node (lf 1663147) (lf 1022431476434206768) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 3424633) (lf 8191327243009885143088) (lf 12013707411)) (node (lf 103915996881045) (lf 1144034161046044762) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 8043699252721969889338) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 7674521151578461880332) (lf 811059) (lf 811059))) (node (node (lf 6241361933) (lf 136348368306204) (lf 6241361933) (lf 6241361933)) (node (lf 68723570810925) (lf 918829986595848220) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853197) (lf 9298194960918998990938) (lf 14832853197) (lf 14832853197)) (node (lf 136905775456441) (lf 7674521152677973508110) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8486322024707295297670) (lf 819754097153851444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 1135039055815114780) (lf 5436416069) (lf 5436416069)) (node (lf 135805726957799) (lf 1022407285298987028) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178773) (lf 8191147083631627206676) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 7231844335302459260950) (lf 1597573)) (node (lf 15637815465) (lf 1135006071204577332) (lf 15637815465) (lf 15637815465)) (node (lf 1679563) (lf 7527109346167288709164) (lf 1679563) (lf 1679563)) (node (lf 66528037642313) (lf 1022438071759241238) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217805837) (lf 3490135) (lf 8117540257918819696672) (lf 42334217805837)) (node (lf 11879702701) (lf 1080976068271767557) (lf 11879702701) (lf 11879702701)) (node (lf 1974481) (lf 9371783757939645825076) (lf 1974481) (lf 1974481)) (node (lf 16980484301) (lf 1044959920737026108) (lf 16980484301) (lf 16980484301))) (node (node (lf 963853893275631750) (lf 95666571689989) (lf 8117504244514963456060) (lf 963853893275631750)) (node (lf 135802102669479) (lf 1080990363466727526) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 9298276008120105762874) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131109) (lf 6494001588452941152268) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375530511) (lf 981879282806915077) (lf 6375530511) (lf 6375530511)) (node (lf 1548473) (lf 981884780365135900) (lf 1548473) (lf 1548473)) (node (lf 14967087313) (lf 9372063008604333998182) (lf 14967087313) (lf 14967087313)) (node (lf 2072701) (lf 8191102044336818536462) (lf 2072701) (lf 2072701)))) (node (node (node (lf 565253) (lf 3309873) (lf 8117315072439892623382) (lf 565253)) (node (lf 24741897609229) (lf 1080963973643681797) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 8412697176895033917484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063176) (lf 1022439171941974048) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 783705509597364358) (lf 3375461) (lf 7674692301558441803812) (lf 783705509597364358)) (node (lf 3959857203) (lf 1035945570965700694) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 9298276004821570879540) (lf 1728659) (lf 1728659)) (node (lf 1958119) (lf 1022438076188426328) (lf 1958119) (lf 1958119))) (node (node (lf 10805780631) (lf 98959536390151) (lf 8560280160873489334360) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 1144046255808168048) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384969) (lf 8855464088253328293964) (lf 14564384969) (lf 14564384969)) (node (lf 8523817079) (lf 7231970430594467725324) (lf 8523817079) (lf 8523817079))) (node (node (lf 88255274414891845003001860) (lf 1135001672419213319) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 981896874993221660) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1022418279878557708) (lf 827491) (lf 827491)) (node (lf 8523817073) (lf 5903633724897170210836) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 335889) (lf 3391803) (lf 8191327228716233981974) (lf 335889)) (node (lf 97318390243469) (lf 981886979388424197) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 6862999539014284247086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941731) (lf 1022420480646676518) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 3539307) (lf 8560118009296671146032) (lf 10805715085)) (node (lf 33538661720085) (lf 1026940570868416602) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564237461) (lf 9150566945342316298294) (lf 14564237461) (lf 14564237461)) (node (lf 1085498367919587536) (lf 7674512144379207122956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 483339) (lf 125351036682245) (lf 483339) (lf 483339)) (node (lf 1531963) (lf 918828887084204060) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051466) (lf 9298194958719975735382) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 17114783927) (lf 5534689832924518449166) (lf 17114783927) (lf 17114783927))) (node (node (lf 56628540203047) (lf 1035923580867362862) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 1135026961187029020) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 134705812644005) (lf 1022413881966198798) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227913) (lf 6125057704176870785044) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646737) (lf 3162439) (lf 8191147090228696973344) (lf 1646737)) (node (lf 11142328842320922066958) (lf 1144016568389681157) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1071978771065159878) (lf 9150566940944269787182) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8389533805) (lf 1130525564072607792) (lf 8389533805) (lf 8389533805))) (node (node (lf 945853788350218387) (lf 3375485) (lf 7969840217733447778360) (lf 945853788350218387)) (node (lf 9002857885867424759956) (lf 1035953267681312868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641470487) (lf 8855401027962940342330) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007267) (lf 6493974566855176880140) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521685) (lf 138547391594524) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107381) (lf 1035923578652311580) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 9372026973210245202010) (lf 16980353229) (lf 16980353229)) (node (lf 136905641107641) (lf 8559964868217642598414) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825541159) (lf 918833285130780677) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 1144052852273938460) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 1022420479438716948) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293461) (lf 8560117993903508357140) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 8560136008302017871892) (lf 90119)) (node (lf 3825606697) (lf 1026919677798285317) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 6862999537914772619308) (lf 15638012103) (lf 15638012103)) (node (lf 8781695141208057757862) (lf 1022438071625023508) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1138699) (lf 3342667) (lf 7231970441589584003104) (lf 1138699)) (node (lf 16040468655) (lf 963882479369502796) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770662473870) (lf 9298194936729743179822) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7315693613) (lf 1022431476971077688) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836931263069331460) (lf 3506557) (lf 8117450199120411656248) (lf 10182836931263069331460)) (node (lf 31339772698647) (lf 1117018060839911524) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 8855419042361449857082) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 8117288045344570212364) (lf 2023635) (lf 2023635))) (node (node (lf 51129237020685) (lf 139647037456412) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091061) (lf 837768490630152220) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 9298194966416557129828) (lf 8523604059) (lf 8523604059)) (node (lf 9187586568371679461560) (lf 7231844330904412749838) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1204363) (lf 3375405) (lf 8191075027137100775446) (lf 1204363)) (node (lf 3959791659) (lf 837769595174993974) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 9371783753541599313964) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404873) (lf 1022408385615937568) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95117487743115) (lf 3293529) (lf 8560289137286418513952) (lf 95117487743115)) (node (lf 132503030849681) (lf 1117004866834595916) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027432081) (lf 9298122882434240004148) (lf 14027432081) (lf 14027432081)) (node (lf 7584211047) (lf 1022439174357893188) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910037) (lf 119855827861509) (lf 8560262131081817030716) (lf 1677910037)) (node (lf 16577388695) (lf 1135033558256893957) (lf 16577388695) (lf 16577388695)) (node (lf 9076798002144061472918) (lf 8855401037858544992332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980582645) (lf 7231916387398939181068) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319057) (lf 1026915282100977708) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 1144014369366392860) (lf 1450145) (lf 1450145)) (node (lf 14832836817) (lf 9372081032898448162936) (lf 14832836817) (lf 14832836817)) (node (lf 1139548161054703804) (lf 6936804512115580141582) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 122887) (lf 3522869) (lf 8191147084731138834454) (lf 122887)) (node (lf 59926403915789) (lf 1116992772206690358) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 8486529189186280128556) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052578913616040) (lf 1022413883442593828) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435957263) (lf 3539301) (lf 6936768496512700645414) (lf 5435957263)) (node (lf 12148170915) (lf 1117010363385823237) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 9150422830154240180278) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 1044959922884509788) (lf 1974385) (lf 1974385))) (node (node (lf 14563877013) (lf 102263507337244) (lf 14563877013) (lf 14563877013)) (node (lf 12416639129) (lf 1144050653250650117) (lf 12416639129) (lf 12416639129)) (node (lf 1777817) (lf 9298239989218691383372) (lf 1777817) (lf 1777817)) (node (lf 8523800663) (lf 8560136003903971360780) (lf 8523800663) (lf 8523800663))) (node (node (lf 125905692598437) (lf 819750798618968110) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940559313576148996) (lf 1135019264605519900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859779) (lf 1022435872064864268) (lf 1859779) (lf 1859779)) (node (lf 3162371) (lf 7969669061156398088212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1106053) (lf 3244349) (lf 6789140497428692369440) (lf 1106053)) (node (lf 130304812884109) (lf 1035930177802911802) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966988999) (lf 7896044228741662457902) (lf 14966988999) (lf 14966988999)) (node (lf 2056431) (lf 1044959919260631078) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 3391859) (lf 8117414165925346115632) (lf 14027202705)) (node (lf 101716973740181) (lf 1117012562409111557) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854691524) (lf 9371981917422762115126) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1085497268139327664) (lf 5903633720499123699724) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214830093) (lf 126450682527751) (lf 2214830093) (lf 2214830093)) (node (lf 33539064504365) (lf 1080958476085461020) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398229021) (lf 9372081014206750490710) (lf 51133398229021) (lf 51133398229021)) (node (lf 2039929) (lf 6051207674188580175886) (lf 2039929) (lf 2039929))) (node (node (lf 100617059360931) (lf 1116988374025961518) (lf 100617059360931) (lf 100617059360931)) (node (lf 15503909063) (lf 1135032458745249820) (lf 15503909063) (lf 15503909063)) (node (lf 9003056068993060733092) (lf 1022431474152505358) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195149) (lf 8117306064141126238228) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3244321) (lf 8560226080294565445652) (lf 286731)) (node (lf 11879653543) (lf 1080962875541815348) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 8855247897879028072492) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243941) (lf 1022408384944848918) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3490125) (lf 8191201133424225517600) (lf 9597722763)) (node (lf 11745419407) (lf 981896878013235276) (lf 11745419407) (lf 11745419407)) (node (lf 1513271052884082704) (lf 9372080992216517935150) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16175177957) (lf 1022424880169648188) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 3408255) (lf 8191345261806441168952) (lf 1237015)) (node (lf 11437512780695877238806) (lf 1135032459349426276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441649815) (lf 8855464078357723643962) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 6493992581253686394892) (lf 2056371) (lf 2056371))) (node (node (lf 778273) (lf 819749699241558060) (lf 778273) (lf 778273)) (node (lf 1532087) (lf 1035926877187244060) (lf 1532087) (lf 1532087)) (node (lf 17114587355) (lf 9298276031209849946212) (lf 17114587355) (lf 17114587355)) (node (lf 1040507) (lf 8117288046444081840142) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3522861) (lf 6936714444521079078934) (lf 1597587)) (node (lf 11611234467) (lf 963870384741597238) (lf 11611234467) (lf 11611234467)) (node (lf 51132458688581) (lf 9150503889449974857772) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803301) (lf 1130506871300915232) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918828891447050372) (lf 3440987) (lf 6789194542823244169252) (lf 918828891447050372)) (node (lf 16174686381) (lf 1144026463994478597) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 9298140896832749518900) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 1022438074980466758) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797333) (lf 94560953008133) (lf 8191291225207982391364) (lf 2214797333)) (node (lf 31339772813353) (lf 1144040758115811430) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248486510616) (lf 8412697194487219961932) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16980549861) (lf 8560081960708442816524) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013838499) (lf 1080958477495304236) (lf 12013838499) (lf 12013838499)) (node (lf 12416589985) (lf 1026922976333217820) (lf 12416589985) (lf 12416589985)) (node (lf 122060556402896) (lf 1022399588180606988) (lf 122060556402896) (lf 122060556402896)) (node (lf 2089087) (lf 8191201123528620867598) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3473719) (lf 7674692293861860409366) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 1144014369366392837) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 9371972904725949218860) (lf 121510062301325) (lf 121510062301325)) (node (lf 892971) (lf 1022425978070679588) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3457383) (lf 7231970444888118886438) (lf 3288604689)) (node (lf 12550824099) (lf 1135024762768031830) (lf 12550824099) (lf 12550824099)) (node (lf 14832787653) (lf 8043699250522946633782) (lf 14832787653) (lf 14832787653)) (node (lf 7583965233) (lf 6124958620587021942796) (lf 7583965233) (lf 7583965233))) (node (node (lf 237587) (lf 112159246352412) (lf 237587) (lf 237587)) (node (lf 12416622761) (lf 1144052852273938437) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 9372081008709192351820) (lf 16711884953) (lf 16711884953)) (node (lf 7986667575) (lf 8191291194421656813580) (lf 7986667575) (lf 7986667575))) (node (node (lf 8412490009117514285188) (lf 918829990555516974) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758963909) (lf 1080981565829988380) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076773038304280644) (lf 1044959917515800588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326211) (lf 6789122476433113088020) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646727) (lf 3424579) (lf 7969741125347505913888) (lf 1646727)) (node (lf 8707709976289488486540) (lf 1080966174210916410) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730767) (lf 9297996778346138517550) (lf 16040730767) (lf 16040730767)) (node (lf 1859755) (lf 1130506872374657072) (lf 1859755) (lf 1859755))) (node (node (lf 172051) (lf 3539315) (lf 8117450194722365145136) (lf 172051)) (node (lf 103916265447573) (lf 1135026961791287386) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269451923604) (lf 9372062982216054931510) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 958515) (lf 6789077436038792790028) (lf 958515) (lf 958515))) (node (node (lf 4093878293) (lf 131948911755271) (lf 4093878293) (lf 4093878293)) (node (lf 68723570860077) (lf 810743593928343580) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810651) (lf 9371972930014716657754) (lf 1810651) (lf 1810651)) (node (lf 66527500640313) (lf 6936651389728249266190) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8486285992611741450374) (lf 1144009971319816197) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1135033558256893980) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 1130525561790906382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326221) (lf 6936768486617095995412) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 6493974572352735019030) (lf 1138821)) (node (lf 12416524453) (lf 1116991672695062580) (lf 12416524453) (lf 12416524453)) (node (lf 5167996995) (lf 8043600165833586163756) (lf 5167996995) (lf 5167996995)) (node (lf 66528037642343) (lf 1022425977131155478) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3293521) (lf 8117459193125526880288) (lf 13624270987)) (node (lf 62125695688749) (lf 1035940071326973957) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948557) (lf 8855274923874838855732) (lf 16174948557) (lf 16174948557)) (node (lf 16980484325) (lf 1022438074309378108) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782161559) (lf 3539327) (lf 8191237177614407335996) (lf 118209782161559)) (node (lf 12416639127) (lf 1144039658738401380) (lf 12416639127) (lf 12416639127)) (node (lf 118211661586583) (lf 9150666026733141884986) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 7674584201973245181964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 188431) (lf 918828887084204039) (lf 188431) (lf 188431)) (node (lf 2089143) (lf 1144013269854748700) (lf 2089143) (lf 2089143)) (node (lf 14967070935) (lf 9298240003512342544486) (lf 14967070935) (lf 14967070935)) (node (lf 2089211) (lf 6936714440123032567822) (lf 2089211) (lf 2089211)))) (node (node (node (lf 106501) (lf 3522863) (lf 6936723451720333836310) (lf 106501)) (node (lf 12550758563) (lf 1026920777309929477) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 8412679162496524402732) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 1022435873407041568) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961448974183116652550) (lf 3342685) (lf 6936804524210208047140) (lf 9961448974183116652550)) (node (lf 8855234388183685070992) (lf 981902375571374166) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761491) (lf 9371981916323250487348) (lf 1761491) (lf 1761491)) (node (lf 1974511) (lf 1022438075651555408) (lf 1974511) (lf 1974511))) (node (node (lf 5972959257) (lf 95666571690012) (lf 8560280156475442823248) (lf 5972959257)) (node (lf 11511308765289750364184) (lf 1144046255204073477) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1777879) (lf 9298140910026889052236) (lf 1777879) (lf 1777879)) (node (lf 16443547829) (lf 8117396131735627300876) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894308389) (lf 1116987273641295879) (lf 55528894308389) (lf 55528894308389)) (node (lf 97322144410151951708749891) (lf 1135009369000722460) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122060287901856) (lf 1022408384273760268) (lf 122060287901856) (lf 122060287901856)) (node (lf 1148555360443678942) (lf 8191327224318187470862) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 335877) (lf 3309881) (lf 8191246163922941165590) (lf 335877)) (node (lf 95119232770189) (lf 918836587491065914) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9298276000423524368428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 614443) (lf 1044959919126413348) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 3391851) (lf 6936804530807277813808) (lf 10805715087)) (node (lf 33538930286629) (lf 1144031962157006934) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443482329) (lf 9150548930943806783542) (lf 16443482329) (lf 16443482329)) (node (lf 132507057856689) (lf 6789068428839538032652) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6107389981) (lf 119855693643804) (lf 6107389981) (lf 6107389981)) (node (lf 16711622825) (lf 810742494416699420) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961290) (lf 9371927891819419615318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130743) (lf 8560262104693537964044) (lf 16712130743) (lf 16712130743))) (node (node (lf 1368103) (lf 1026916379263352837) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1035947767908483100) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 1130491476929937422) (lf 130307766132933) (lf 130307766132933)) (node (lf 3383707) (lf 8117288049742616723476) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646725) (lf 3260741) (lf 6936768493214165762080) (lf 1646725)) (node (lf 26941189316623) (lf 1135009369000722437) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966907023) (lf 8043744282121173909550) (lf 14966907023) (lf 14966907023)) (node (lf 9224444023323630321834) (lf 1022435874480783408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161191059) (lf 3449251) (lf 8191345257408394657840) (lf 14161191059)) (node (lf 134702322458773) (lf 1144034161180262490) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775720983) (lf 8412634134196832010298) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 7969669056758351577100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241624093) (lf 136347495137287) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810909) (lf 963865983540641820) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353243) (lf 9371981937213971415130) (lf 16980353243) (lf 16980353243)) (node (lf 136905775325369) (lf 7969669057857863204878) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1384489) (lf 819754097288069172) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1144046255204073500) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777063) (lf 1022408384810631188) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195157) (lf 8560081965106489327636) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 7305631311597431685142) (lf 1138823)) (node (lf 15637881001) (lf 1144013269854748677) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 8043618180232095678508) (lf 14698520779) (lf 14698520779)) (node (lf 108807751456828358694338600) (lf 1022439171270885398) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 80999653353768227677749252) (lf 3178841) (lf 8191327234213792120864) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 1080976069681348684) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712273) (lf 7896125296833490157620) (lf 1712273) (lf 1712273)) (node (lf 16980484269) (lf 1022425980218163268) (lf 16980484269) (lf 16980484269))) (node (node (lf 7896026202252887867526) (lf 98965106622469) (lf 8191291220809935880252) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 1117019159478976517) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 9372062984415078187066) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131061) (lf 6936723446222775697420) (lf 8121131061) (lf 8121131061))) (node (node (lf 1288081172622131214) (lf 981879285827190828) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1548465) (lf 1026920777309929500) (lf 1548465) (lf 1548465)) (node (lf 14967087265) (lf 9372081023002843512934) (lf 14967087265) (lf 14967087265)) (node (lf 8389566525) (lf 6936768483318561112078) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1155205) (lf 3326257) (lf 8191102048734865047574) (lf 1155205)) (node (lf 33538393350181) (lf 1080963975053443126) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 8855419034664868462636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063144) (lf 1130525562998865952) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1187857) (lf 3391845) (lf 8117414159328276348964) (lf 1187857)) (node (lf 3959873587) (lf 1080981565829988357) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 9372062981116543303732) (lf 14698602707) (lf 14698602707)) (node (lf 16040911023) (lf 1022439175700070488) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 98965106622492) (lf 8560289168072744091736) (lf 12416393367)) (node (lf 12416639157) (lf 1135043453861691397) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 9150611993433217990732) (lf 16711885015) (lf 16711885015)) (node (lf 8121147495) (lf 7674692288364302270476) (lf 8121147495) (lf 8121147495))) (node (node (lf 88255274414894044227608580) (lf 1135001673158066220) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161600707) (lf 1026932871938015260) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 1022420478901846028) (lf 843875) (lf 843875)) (node (lf 8389599345) (lf 6051207677487115059220) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 598033) (lf 3440955) (lf 8191345243114743496726) (lf 598033)) (node (lf 103915728511117) (lf 981886982274367546) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854107422429315212) (lf 9371756733043346669614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056429) (lf 1022424878693253158) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 3285391) (lf 7231970450385677025328) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 1035947767908483077) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449493) (lf 9298140897932261146678) (lf 16443449493) (lf 16443449493)) (node (lf 1085498367919587504) (lf 7969660049559096819724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 745483) (lf 125351036682247) (lf 745483) (lf 745483)) (node (lf 11585104750433446281258) (lf 963864884028997660) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1126020867820241098) (lf 9150666042126304673878) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16577781975) (lf 5903624714399380570126) (lf 16577781975) (lf 16577781975))) (node (node (lf 88859811084653856798556166) (lf 1080959575597105157) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1144034160575987740) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 1022418280012775438) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260681) (lf 6493992585651732906004) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384601) (lf 3211591) (lf 8560081971703559094304) (lf 1384601)) (node (lf 97318524510351) (lf 1144016568860000314) (lf 97318524510351) (lf 97318524510351)) (node (lf 999913480043151502) (lf 9298140893534214635566) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584194637) (lf 1044959919931719728) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 3391869) (lf 8117414170323392626744) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1080989263820882020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 9150548933142830039098) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 6789122472035066576908) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477261) (lf 138547525812252) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107373) (lf 1080959575597105180) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 9298276025712291807322) (lf 16980353229) (lf 16980353229)) (node (lf 136904835801273) (lf 6125039686479826386958) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7046766631) (lf 918833288956182580) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 6862972516317008347180) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 1022424877485293588) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326229) (lf 7674692292762348781588) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 7305793440084505690132) (lf 155655)) (node (lf 7046832169) (lf 1026919680013271092) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 7896017206044386557996) (lf 14027399365) (lf 14027399365)) (node (lf 9076843046387410583718) (lf 1044959918052671508) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1006739467) (lf 3375437) (lf 7674692299359418548256) (lf 1006739467)) (node (lf 131403519221903) (lf 963882479503720524) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 9371981913024715604014) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 1022435875017654328) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147925139) (lf 3539325) (lf 8117504242315940200504) (lf 12147925139)) (node (lf 11437512781245968695334) (lf 1117018059967332359) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610110881991) (lf 9150566947541339553850) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 8191075021639542636556) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569869) (lf 783720902088310828) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091053) (lf 963869282075574300) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 9371981942711529554020) (lf 8523604055) (lf 8523604055)) (node (lf 1121531562716496056) (lf 7305631307199385174030) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1335435) (lf 3391789) (lf 8560009908611962896406) (lf 1335435)) (node (lf 3959808043) (lf 918834384642424837) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 7896125292435443646508) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404841) (lf 1022413883174158368) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 774698310208405636) (lf 3342681) (lf 6936723459416915230756) (lf 774698310208405636)) (node (lf 11879686313) (lf 1135019264605519877) (lf 11879686313) (lf 11879686313)) (node (lf 132505178579089) (lf 8412697181293080428596) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523751535) (lf 1044959921273897028) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797335) (lf 131950455947269) (lf 8191345264005464424508) (lf 2214797335)) (node (lf 135801968320663) (lf 1135033558861054054) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 9150548943038434689100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 7674638245168773726220) (lf 16712114405) (lf 16712114405))) (node (node (lf 2617548835) (lf 1035922479140667397) (lf 2617548835) (lf 2617548835)) (node (lf 12685090993) (lf 918836583665713180) (lf 12685090993) (lf 12685090993)) (node (lf 14832836769) (lf 1022395190134030348) (lf 14832836769) (lf 14832836769)) (node (lf 1139548161054572732) (lf 8191183109130111352846) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 188423) (lf 3359031) (lf 8560081966206000955414) (lf 188423)) (node (lf 90671650296583557193433100) (lf 1135007169977434117) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 8855464070661142249516) (lf 121510062301381) (lf 121510062301381)) (node (lf 909421) (lf 1022418281489170468) (lf 909421) (lf 909421))) (node (node (lf 2214731789) (lf 3359079) (lf 8191147093527231856678) (lf 2214731789)) (node (lf 12148170899) (lf 1117010364258517078) (lf 12148170899) (lf 12148170899)) (node (lf 14832836819) (lf 9297996782744185028662) (lf 14832836819) (lf 14832836819)) (node (lf 7584161873) (lf 1044959923018727518) (lf 7584161873) (lf 7584161873))) (node (node (lf 12416458905) (lf 102263641554972) (lf 12416458905) (lf 12416458905)) (node (lf 16711622839) (lf 1144050653720461432) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 9372026965513663807564) (lf 16711885001) (lf 16711885001)) (node (lf 8523800631) (lf 8191237151226128269324) (lf 8523800631) (lf 8523800631))) (node (node (lf 125906229469349) (lf 837765197128482862) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940561512800755716) (lf 1144026463994478620) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859747) (lf 1022438071088152588) (lf 1859747) (lf 1859747)) (node (lf 3195139) (lf 8191029990041315360788) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187975) (lf 3326269) (lf 6936714450018637217824) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1080966172666970117) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027382927) (lf 8043618181331607306286) (lf 14027382927) (lf 14027382927)) (node (lf 1958091) (lf 1022418282294476848) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 3424627) (lf 8191201142220318539824) (lf 7674638256168252850316)) (node (lf 103915996995733) (lf 1117012563281772634) (lf 103915996995733) (lf 103915996995733)) (node (lf 990910679371776148) (lf 9298239977124063477814) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 974965) (lf 6051207673089068548108) (lf 974965) (lf 974965))) (node (node (lf 4093911069) (lf 126452897726492) (lf 4093911069) (lf 4093911069)) (node (lf 33539064504349) (lf 1116987273641295900) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 8855464095949909688410) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121032793) (lf 6124994650483552600078) (lf 8121032793) (lf 8121032793))) (node (node (lf 127005338427555) (lf 1135002771930857477) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 1144039658134208540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 1022435872199081998) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244301) (lf 7231871355800711905300) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3277089) (lf 8191327227616722354196) (lf 548875)) (node (lf 12416524455) (lf 1080962875676033076) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 9297969755648862617644) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 1022418280549646358) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3211601) (lf 8560136014899087638560) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1026932871938015237) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513271052884049936) (lf 9371765743541136310324) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16980517101) (lf 1022425979681292348) (lf 16980517101) (lf 16980517101))) (node (node (lf 5838921751) (lf 3441023) (lf 8560280143281303289912) (lf 5838921751)) (node (lf 12416639155) (lf 1135032459483644004) (lf 12416639155) (lf 12416639155)) (node (lf 135804250415255) (lf 9150611983537613340730) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 6789140486433576091660) (lf 1859795) (lf 1859795))) (node (node (lf 2214780943) (lf 837764097616855084) (lf 2214780943) (lf 2214780943)) (node (lf 1532079) (lf 1080962874132037660) (lf 1532079) (lf 1532079)) (node (lf 1827031) (lf 9372063007504822370404) (lf 1827031) (lf 1827031)) (node (lf 1007707) (lf 8191075022739054264334) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597603) (lf 3408175) (lf 8191093041535610290198) (lf 1597603)) (node (lf 12550774955) (lf 981884780365135877) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 9298077842039919706156) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 1022424878290599968) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891648401540) (lf 3473755) (lf 6936768495413189017636) (lf 918828891648401540)) (node (lf 132503030833297) (lf 1144026464464650316) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 9371927873127721943092) (lf 6107619411) (lf 6107619411)) (node (lf 8523735087) (lf 1022439174492110918) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410069) (lf 94566925828124) (lf 8191345268403510935620) (lf 3825410069)) (node (lf 66524279136309) (lf 1135039055815114757) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495359512) (lf 8486484170782192386124) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072821) (lf 6936804511016068513804) (lf 2072821) (lf 2072821))) (node (node (lf 11476983971) (lf 1080958476085460999) (lf 11476983971) (lf 11476983971)) (node (lf 103366442483872) (lf 1035930175722176540) (lf 103366442483872) (lf 103366442483872)) (node (lf 999920078052524192) (lf 1022405085738827788) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 14093884496544902529118) (lf 8191237152325639897102) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1237127) (lf 3522871) (lf 8117414151631694954518) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1144014369836744758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 9371981911925203976236) (lf 130306155323533) (lf 130306155323533)) (node (lf 909411) (lf 1022431475628900388) (lf 909411) (lf 909411))) (node (node (lf 5436088337) (lf 3539303) (lf 8560136018197622521894) (lf 5436088337)) (node (lf 12550824083) (lf 1135024762902249558) (lf 12550824083) (lf 12550824083)) (node (lf 14832787605) (lf 9150503894947532996662) (lf 14832787605) (lf 14832787605)) (node (lf 111225344864161882050265136) (lf 5903624713299868942348) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 237579) (lf 117656670355484) (lf 237579) (lf 237579)) (node (lf 12416622745) (lf 1144052852743716988) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 8855419057754612645974) (lf 1794139) (lf 1794139)) (node (lf 17114800375) (lf 8560226075896518934540) (lf 17114800375) (lf 17114800375))) (node (node (lf 8412526037914533249156) (lf 963865986695086126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369576645) (lf 1117010363385823260) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076773038304280612) (lf 1022398488803180558) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3416479) (lf 6936696429023057936404) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187973) (lf 3178821) (lf 8117315077937450762272) (lf 1187973)) (node (lf 8707709974640019669132) (lf 1116994970222804997) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966939847) (lf 9371783754641110941742) (lf 14966939847) (lf 14966939847)) (node (lf 2056395) (lf 1022424879364341808) (lf 2056395) (lf 2056395))) (node (node (lf 188435) (lf 3252619) (lf 8117504237917893689392) (lf 188435)) (node (lf 101716973625493) (lf 1135026961925505114) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854576788) (lf 9372080996614564446262) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 974947) (lf 6936651388628737638412) (lf 974947) (lf 974947))) (node (node (lf 6241361941) (lf 131950455947292) (lf 6241361941) (lf 6241361941)) (node (lf 68723570860061) (lf 819750793317302300) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853197) (lf 8855473103149164445786) (lf 14832853197) (lf 14832853197)) (node (lf 113643491687329514818043960) (lf 7231799294908138962958) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8486322021408760414342) (lf 1144009971790233646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 1144040757645852700) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 1044959917650018318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162383) (lf 7674638249566820237332) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 6789122477532624715798) (lf 1204357)) (node (lf 15637749925) (lf 1135006070465789957) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 8412535047308448284716) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243913) (lf 1022431474689376278) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 909820592747806859) (lf 3342673) (lf 8117504229121800667168) (lf 909820592747806859)) (node (lf 11216124826914795094032) (lf 1035940073407561804) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712329) (lf 9150422829054728552500) (lf 1712329) (lf 1712329)) (node (lf 15906676941) (lf 1130524465366270012) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782145171) (lf 3244417) (lf 8560172059089269456956) (lf 118209782145171)) (node (lf 16577405111) (lf 1080990361923141637) (lf 16577405111) (lf 16577405111)) (node (lf 135804653068487) (lf 9298239979323086733370) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 8117306059743079727116) (lf 2007157) (lf 2007157))) (node (node (lf 778263) (lf 918828891043889196) (lf 778263) (lf 778263)) (node (lf 2089135) (lf 837769590141796380) (lf 2089135) (lf 2089135)) (node (lf 17114587355) (lf 9372026979807314968678) (lf 17114587355) (lf 17114587355)) (node (lf 2056411) (lf 8191093037137563779086) (lf 2056411) (lf 2056411)))) (node (node (node (lf 172037) (lf 3211569) (lf 7305658333195195957270) (lf 172037)) (node (lf 12550758539) (lf 1026920779524898870) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 9298122878036193493036) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803273) (lf 1022438072430329888) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745239183) (lf 3318163) (lf 8117396144929766834212) (lf 11745239183)) (node (lf 1466419) (lf 1026938369496236037) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 9298239976024551850036) (lf 1794259) (lf 1794259)) (node (lf 16175194287) (lf 1022439175163199568) (lf 16175194287) (lf 16175194287))) (node (node (lf 5973155865) (lf 98959536390149) (lf 8560289163674697580624) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 1144046255673950320) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384969) (lf 9371927886321861476428) (lf 14564384969) (lf 14564384969)) (node (lf 2007221) (lf 8191183108030599725068) (lf 2007221) (lf 2007221))) (node (node (lf 55528894341157) (lf 1116987274648551468) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 1144016568389681180) (lf 13356277955) (lf 13356277955)) (node (lf 120960776274080) (lf 792710506875322380) (lf 120960776274080) (lf 120960776274080)) (node (lf 8523849849) (lf 8191345238716696985614) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 598021) (lf 3326265) (lf 8191291199919214952470) (lf 598021)) (node (lf 103915460059277) (lf 918836587625283642) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 9372062976718496792620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 109412288176133264657432618) (lf 1022413883576811558) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3457387) (lf 8117396151526836600880) (lf 11879456911)) (node (lf 33538930286613) (lf 1026940568519524357) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832836757) (lf 9298122883533751631926) (lf 14832836757) (lf 14832836757)) (node (lf 132507057660081) (lf 6936642381429482881036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 483347) (lf 119852807454727) (lf 483347) (lf 483347)) (node (lf 16711622809) (lf 819749693805658140) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 9150611998930776129622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783975) (lf 8191345237617185357836) (lf 17114783975) (lf 17114783975))) (node (node (lf 30239724199971) (lf 1026916381478387758) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 1080983764853276700) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132901) (lf 1022407284896333838) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178761) (lf 8191075026037589147668) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253521) (lf 3293509) (lf 7674638256163890004000) (lf 1253521)) (node (lf 11142328842871013457958) (lf 1135009369605242938) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16040648847) (lf 8486484154289517969454) (lf 16040648847) (lf 16040648847)) (node (lf 1941613) (lf 1022438073504071728) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3187075) (lf 8560280138883256778800) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1035953265466703877) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 9371864826031473524794) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 8117243009348296425484) (lf 2023669) (lf 2023669))) (node (node (lf 18143888187405) (lf 136348502523932) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570745373) (lf 981880382318559260) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810637) (lf 9150666044325327929434) (lf 1810637) (lf 1810637)) (node (lf 136905641238745) (lf 8117243010447808053262) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2751782949) (lf 837768490630152197) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 1135043453861691420) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288199) (lf 1022413882368851988) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227925) (lf 6936804515414115024916) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 7674566193072293806102) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1144013270325116980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 8412553061706957799468) (lf 1663171) (lf 1663171)) (node (lf 132506789404901) (lf 1130525562327777302) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81000833945388945089052676) (lf 3211609) (lf 8560262115688654241824) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 1080976068271767559) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 8043699249423435006004) (lf 16174948497) (lf 16174948497)) (node (lf 15906480301) (lf 1022431477776384068) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870386017198214) (lf 100064618266629) (lf 8560226102284798001212) (lf 963870386017198214)) (node (lf 12282388631) (lf 1117019160351539302) (lf 12282388631) (lf 12282388631)) (node (lf 8191327264458147414166) (lf 9372080998813587701818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 7231871351402665394188) (lf 8389566565) (lf 8389566565))) (node (node (lf 1318945) (lf 1026915279751708677) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 1080963973643681820) (lf 1548449) (lf 1548449)) (node (lf 14967054545) (lf 9298276037806919712880) (lf 14967054545) (lf 14967054545)) (node (lf 8389369917) (lf 7674638246268285353998) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1220741) (lf 3375413) (lf 8560036930209727168534) (lf 1220741)) (node (lf 26941055082509) (lf 1080963975187660854) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 9150566939844758159404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855486620552901755048) (lf 1044959918857977888) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1140973581) (lf 3424613) (lf 8191201135623248773156) (lf 1140973581)) (node (lf 3691405347) (lf 1080981567239487574) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 9372080995515052818484) (lf 14430134467) (lf 14430134467)) (node (lf 2089199) (lf 1044959922616074328) (lf 2089199) (lf 2089199))) (node (node (lf 14563877015) (lf 100064484048924) (lf 14563877015) (lf 14563877015)) (node (lf 101717107974313) (lf 1135043454465704056) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564384921) (lf 9371972922318135263308) (lf 14564384921) (lf 14564384921)) (node (lf 8121147479) (lf 7969840193544191967244) (lf 8121147479) (lf 8121147479))) (node (node (lf 99517413499043) (lf 1144008871808172037) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1035940071326973980) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 1022424876948422668) (lf 811075) (lf 811075)) (node (lf 211114689265776) (lf 6789077440436839301140) (lf 211114689265776) (lf 211114689265776)))) (node (node (node (lf 335897) (lf 3473723) (lf 8560289131788860375062) (lf 335897)) (node (lf 130304007577741) (lf 981886982408585274) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 6863008546213539004462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941707) (lf 1022425978204897318) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 3482023) (lf 7305757426680649449520) (lf 14026940557)) (node (lf 93091568007182266614972436) (lf 1080983764853276677) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443482309) (lf 9371927874227233570870) (lf 16443482309) (lf 16443482309)) (node (lf 8892402629997261095088) (lf 8117234002149041668108) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 745531) (lf 125353386082332) (lf 745531) (lf 745531)) (node (lf 12685107379) (lf 981879282806915100) (lf 12685107379) (lf 12685107379)) (node (lf 1126021967331868874) (lf 9372026971011221946454) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16577781943) (lf 6936642382528994508814) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811120682653817520134) (lf 1080959577006932014) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858438) (lf 1035953265466703900) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9003074085041039229124) (lf 1022420479036063758) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293449) (lf 6789140490831622602772) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646745) (lf 3260743) (lf 6936804522011184791584) (lf 1646745)) (node (lf 11879702695) (lf 1144016568389681159) (lf 11879702695) (lf 11879702695)) (node (lf 1071971074081079438) (lf 9371927869829187059758) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584194605) (lf 1022420481854636088) (lf 7584194605) (lf 7584194605))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 8191201146618365050936) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 1080989262411497479) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 9298122885732774887482) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 6936696424625011425292) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521677) (lf 139646432673797) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980091067) (lf 1116988373152940060) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 9372063002007264231514) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933528) (lf 6493974567954688507918) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288670245) (lf 963869285229969460) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 8412499018511429255212) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 1022425976996937748) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162391) (lf 7969840197942238478356) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 548871) (lf 3490079) (lf 8560172037099036901396) (lf 548871)) (node (lf 7046897705) (lf 1035926879268028468) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 8043591158634331406380) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 1022405086409916438) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 3440973) (lf 7969840204539308245024) (lf 106507)) (node (lf 96218744414351) (lf 981896874993221637) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271052884082760) (lf 9372026949020989390894) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8389500973) (lf 1022438074040942648) (lf 8389500973) (lf 8389500973))) (node (node (lf 12147957909) (lf 3359103) (lf 8117540271112959230008) (lf 12147957909)) (node (lf 11437512781245968695318) (lf 1117018060974129252) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610110881943) (lf 9298140900131284402234) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 8560009903114404757516) (lf 2056419) (lf 2056419))) (node (node (lf 270359) (lf 810742499852582956) (lf 270359) (lf 270359)) (node (lf 139100905971885) (lf 981883680853491740) (lf 139100905971885) (lf 139100905971885)) (node (lf 14967070935) (lf 9298240002412830916708) (lf 14967070935) (lf 14967070935)) (node (lf 1121530463204868280) (lf 7674566188674247294990) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1597579) (lf 3440941) (lf 6125057705276382412822) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 918834388467810358) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 8043699245025388494892) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1022418281220735008) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918813498284261508) (lf 3359067) (lf 7305658340891777351716) (lf 918813498284261508)) (node (lf 132503030833321) (lf 1135019265209892940) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948553) (lf 8855419039062914973748) (lf 16174948553) (lf 16174948553)) (node (lf 7584210991) (lf 1022431477910601798) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410071) (lf 136348502523909) (lf 8560280145480326545468) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 1135033558995271782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 9298122895628379537484) (lf 1777753) (lf 1777753)) (node (lf 2040053) (lf 8117360102938608271372) (lf 2040053) (lf 2040053))) (node (node (lf 11208532131) (lf 1035922481221517356) (lf 11208532131) (lf 11208532131)) (node (lf 12685090977) (lf 963872580610506780) (lf 12685090977) (lf 12685090977)) (node (lf 14832771233) (lf 1022398488668962828) (lf 14832771233) (lf 14832771233)) (node (lf 1139548160517701820) (lf 7674692289463813898254) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 319495) (lf 3408183) (lf 6936804516513626652694) (lf 319495)) (node (lf 90673421238059478307651620) (lf 1135007170581987382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 9150611975841031946284) (lf 130306155323589) (lf 130306155323589)) (node (lf 893027) (lf 1022420480512458788) (lf 893027) (lf 893027))) (node (node (lf 3288473613) (lf 3408231) (lf 8560081975002093977638) (lf 3288473613)) (node (lf 12550856883) (lf 1117010364392734806) (lf 12550856883) (lf 12550856883)) (node (lf 14564352197) (lf 9371783759039157452854) (lf 14564352197) (lf 14564352197)) (node (lf 7584161841) (lf 5534662810227242549260) (lf 7584161841) (lf 7584161841))) (node (node (lf 14563942553) (lf 112155286536197) (lf 14563942553) (lf 14563942553)) (node (lf 136901614297257) (lf 1144050653250650119) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711884953) (lf 9298276018015710412876) (lf 16711884953) (lf 16711884953)) (node (lf 7986798679) (lf 8117459182130410602508) (lf 7986798679) (lf 7986798679))) (node (node (lf 125906229502117) (lf 918829986595848197) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931139) (lf 981902372551442460) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 1130524462145044492) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 6051252713483388846100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253511) (lf 3350935) (lf 8117306070738196004896) (lf 1253511)) (node (lf 8707709976289488486564) (lf 1080966174076698682) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845521) (lf 8855274920576303972398) (lf 16040845521) (lf 16040845521)) (node (lf 1958059) (lf 846773493613166640) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3473779) (lf 8560136023695180660784) (lf 1204243)) (node (lf 99517816152213) (lf 1117012563415990362) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854691476) (lf 9372026953419035902006) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 958563) (lf 6124994649384040972300) (lf 958563) (lf 958563))) (node (node (lf 6241394717) (lf 131948911755269) (lf 6241394717) (lf 6241394717)) (node (lf 68723570860085) (lf 1135001672419213340) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718491165) (lf 9150612001129799385178) (lf 68725718491165) (lf 68725718491165)) (node (lf 8121032761) (lf 6493929531958414721038) (lf 8121032761) (lf 8121032761))) (node (node (lf 127005875298467) (lf 1135002772535476270) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 1080990361923141660) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1130524462279262222) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 8560036929110215540756) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548899) (lf 3326241) (lf 8191345242015231868948) (lf 548899)) (node (lf 15637749927) (lf 1116991671687872517) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 9371756731943835041836) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498697) (lf 1022420479572934678) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624254603) (lf 3244369) (lf 7674728328156437577760) (lf 13624254603)) (node (lf 1450033) (lf 1026932874152804428) (lf 1450033) (lf 1450033)) (node (lf 12396716465226405969936) (lf 7527109350565335220276) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177933) (lf 1022431477239513148) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546404981246148614) (lf 3473791) (lf 8560289150480558047288) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 1144039658134208517) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 9298185936127558189114) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 6936714439023520940044) (lf 1859763) (lf 1859763))) (node (node (lf 6375612439) (lf 918828887084204037) (lf 6375612439) (lf 6375612439)) (node (lf 2089147) (lf 1116991671687872540) (lf 2089147) (lf 2089147)) (node (lf 17114587351) (lf 9372081021903331885156) (lf 17114587351) (lf 17114587351)) (node (lf 1007675) (lf 8560009904213916385294) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 6494001593950499291158) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 981884783251111990) (lf 11611234443) (lf 11611234443)) (node (lf 51132458688525) (lf 9371864818334892130348) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789388457) (lf 1022425977802244128) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 3490139) (lf 8117360116132747804708) (lf 1171471)) (node (lf 16174686377) (lf 1144026464598868044) (lf 16174686377) (lf 16174686377)) (node (lf 5839151171) (lf 9150611980239078457396) (lf 5839151171) (lf 5839151171)) (node (lf 16175194343) (lf 1044959921408114758) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893717) (lf 94567060045852) (lf 8191327260602071187536) (lf 5972893717)) (node (lf 66524279136281) (lf 1135039056419192944) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900403601495359512) (lf 8855419052257054507084) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549813) (lf 7231952416195958210572) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 1116987273641295877) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1080966172666970140) (lf 4765294659) (lf 4765294659)) (node (lf 122060556402848) (lf 1130491476795719692) (lf 122060556402848) (lf 122060556402848)) (node (lf 17114783983) (lf 8191291195521168441358) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1368199) (lf 3227961) (lf 8191201127926667378710) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 1144014369970962486) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 9298239971626505338924) (lf 121509793800333) (lf 121509793800333)) (node (lf 811083) (lf 1022435873675477028) (lf 811083) (lf 811083))) (node (node (lf 5436219409) (lf 3309929) (lf 8191327237512327004198) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 1144031961552699397) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14161584277) (lf 9298077847537477845046) (lf 14161584277) (lf 14161584277)) (node (lf 132507191877809) (lf 6051198665889813790732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 483357) (lf 117656804573212) (lf 483357) (lf 483357)) (node (lf 16711622837) (lf 1144052852877934716) (lf 16711622837) (lf 16711622837)) (node (lf 6376104027) (lf 9150566962934502342742) (lf 6376104027) (lf 6376104027)) (node (lf 16712130791) (lf 8117540246923703418892) (lf 16712130791) (lf 16712130791))) (node (node (lf 8412526040113556504708) (lf 981880385204600878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369609413) (lf 1135024762163740700) (lf 15369609413) (lf 15369609413)) (node (lf 107598382910851810972958756) (lf 1022399588314824718) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3514795) (lf 7674566191972782178324) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 3195205) (lf 8560036935707285307424) (lf 1253509)) (node (lf 8707709976289488437388) (lf 1116994971095728186) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13624729743) (lf 7896125293534955274286) (lf 13624729743) (lf 13624729743)) (node (lf 2056363) (lf 1022425978875985968) (lf 2056363) (lf 2056363))) (node (node (lf 10134659219) (lf 3408249) (lf 8191291214212866113584) (lf 10134659219)) (node (lf 134702591025317) (lf 1144034160575987717) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 7896125300132025040954) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 7231799293808627335180) (lf 811091) (lf 811091))) (node (node (lf 4093878285) (lf 136347495137285) (lf 4093878285) (lf 4093878285)) (node (lf 33538661785629) (lf 837765192095219740) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353243) (lf 9150621008329054142554) (lf 16980353243) (lf 16980353243)) (node (lf 136905775456473) (lf 7305586271203111387150) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8486322024707362447494) (lf 1144009971924451374) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028807) (lf 1117024657037197340) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 1022405086275698708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 8117360107336654782484) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 6936696430122569564182) (lf 1335429)) (node (lf 12416589993) (lf 1135006071070359604) (lf 12416589993) (lf 12416589993)) (node (lf 12175256454401242972170) (lf 9371765739143089799212) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 66528037642341) (lf 1022435872735952918) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24740957921293) (lf 3424599) (lf 8560226086891635212320) (lf 24740957921293)) (node (lf 11216124826914660876304) (lf 1035940073541779532) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948553) (lf 9297996781644673400884) (lf 16174948553) (lf 16174948553)) (node (lf 15906676909) (lf 1130525564877914172) (lf 15906676909) (lf 15906676909))) (node (node (lf 819738705199775878) (lf 3342721) (lf 8117459208518689669180) (lf 819738705199775878)) (node (lf 101717107859607) (lf 1080990363332509798) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 9372026955618059157562) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389599349) (lf 8191093036038052151308) (lf 8389599349) (lf 8389599349))) (node (node (lf 778255) (lf 963864887183458348) (lf 778255) (lf 778255)) (node (lf 139650460467374) (lf 963870381587218460) (lf 139650460467374) (lf 139650460467374)) (node (lf 14967087321) (lf 9298276032309361573990) (lf 14967087321) (lf 14967087321)) (node (lf 2056379) (lf 6789149494732342476814) (lf 2056379) (lf 2056379)))) (node (node (node (lf 303109) (lf 3244337) (lf 7969741119849947774998) (lf 303109)) (node (lf 1417261) (lf 1035927978779656246) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 9371909854331165917228) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803241) (lf 1130524463487221792) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745222795) (lf 3514795) (lf 7231970443788607258660) (lf 11745222795)) (node (lf 3691421747) (lf 1026938371710943318) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 9372026952319524274228) (lf 1728707) (lf 1728707)) (node (lf 17114718439) (lf 1044959922079203408) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 98964972404764) (lf 8191345279398627213400) (lf 10268893333)) (node (lf 11511308765289750265880) (lf 1144046255204073479) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711885015) (lf 8486529206778466173004) (lf 16711885015) (lf 16711885015)) (node (lf 2023543) (lf 8560117989505461846028) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 1135001673023848492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 963882476215304220) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1022413881831981068) (lf 1859683) (lf 1859683)) (node (lf 8523849841) (lf 8560289127390813863950) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 204817) (lf 3359035) (lf 8560226081394077073430) (lf 204817)) (node (lf 103915728511141) (lf 963872583899070522) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 9372080991117006307372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958125) (lf 1022418281623388198) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3506539) (lf 8191183127821809025072) (lf 14026940559)) (node (lf 31339638464533) (lf 1026940570734198874) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449541) (lf 8855419040162426601526) (lf 16443449541) (lf 16443449541)) (node (lf 132506789224625) (lf 7231790286609372577804) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 745491) (lf 119855827861532) (lf 745491) (lf 745491)) (node (lf 9150418326558640242840) (lf 837764092583575580) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1126021967399051474) (lf 9150621006130030886998) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 17114783959) (lf 8560280119092047478796) (lf 17114783959) (lf 17114783959))) (node (node (lf 56628540137507) (lf 1035923580733145134) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687883331) (lf 1117012562409111580) (lf 56630687883331) (lf 56630687883331)) (node (lf 134705812644037) (lf 1022408384407977998) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211529) (lf 8560009907512451268628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384593) (lf 3342661) (lf 8117360113933724549152) (lf 1384593)) (node (lf 11142328842871013425166) (lf 1135009369739460666) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16040845455) (lf 8855419035764380090414) (lf 16040845455) (lf 16040845455)) (node (lf 7584194661) (lf 1022439173015715888) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161207443) (lf 3219847) (lf 8560289146082511536176) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1035953267547095140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470535) (lf 8043744288718243676218) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056437) (lf 8191029985643268849676) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477269) (lf 138546786828293) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900734477227950124) (lf 1026916379263352860) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 2072797) (lf 9298239996915272777818) (lf 2072797) (lf 2072797)) (node (lf 136905641238713) (lf 8191029986742780477454) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3288670247) (lf 837768495663366196) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 1144050653250650140) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288167) (lf 1022418280415428628) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277077) (lf 8117396136133673811988) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 7969714098252183502870) (lf 1335431)) (node (lf 1400875) (lf 1144013269854748679) (lf 1400875) (lf 1400875)) (node (lf 1794251) (lf 8855274919476792344620) (lf 1794251) (lf 1794251)) (node (lf 136904835916005) (lf 1044959918186889238) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017453136196747268) (lf 3227993) (lf 8191345248612301635616) (lf 81000834017453136196747268)) (node (lf 11879702673) (lf 1117004865827602437) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 8043744285419708792884) (lf 14027432137) (lf 14027432137)) (node (lf 9298240007367613317292) (lf 1022435875822960708) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870385950048390) (lf 100064484048903) (lf 8117540273311982485564) (lf 963870385950048390)) (node (lf 12282290327) (lf 1117019159478976519) (lf 12282290327) (lf 12282290327)) (node (lf 9076798002144061571222) (lf 8412679180088710447180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 8117315066942334484492) (lf 8389566517) (lf 8389566517))) (node (node (lf 1297054836503805968) (lf 1026915281966759980) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1515697) (lf 1116992771199516700) (lf 1515697) (lf 1515697)) (node (lf 14967054497) (lf 9372063014101892137072) (lf 14967054497) (lf 14967054497)) (node (lf 114852565098911132447113276) (lf 8191147080333092323342) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1351813) (lf 3424565) (lf 6936768487716607623190) (lf 1351813)) (node (lf 33538393350157) (lf 1116992771199516677) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 9298140892434703007788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150634525732254580904) (lf 1022408385884373028) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214731791) (lf 3457381) (lf 8191327236412815376420) (lf 2214731791)) (node (lf 12282405043) (lf 1080981565829988359) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 7527109351664846848054) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 1022439175968505948) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780629) (lf 100064618266652) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297269) (lf 1135043453861691399) (lf 136901614297269) (lf 136901614297269)) (node (lf 1777865) (lf 8855473095452583051340) (lf 1777865) (lf 1777865)) (node (lf 8121147447) (lf 8117414146134136815628) (lf 8121147447) (lf 8121147447))) (node (node (lf 125906229436579) (lf 1144008872278605868) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 1080976068271767580) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 1022425976460066828) (lf 1876195) (lf 1876195)) (node (lf 211114689233008) (lf 6936651393026784149524) (lf 211114689233008) (lf 211114689233008)))) (node (node (node (lf 598057) (lf 3506491) (lf 6125057710773940551712) (lf 598057)) (node (lf 103915460010125) (lf 1026922976333217797) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989003) (lf 9297978763947629002798) (lf 14966989003) (lf 14966989003)) (node (lf 1941675) (lf 1022431475763118118) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 3539313) (lf 7674692308155511570480) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 1080983766262743130) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832672917) (lf 8486529194683838267446) (lf 14832672917) (lf 14832672917)) (node (lf 1085498367919390896) (lf 8191020978444014092300) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10404369013426366857226) (lf 126450682527749) (lf 10404369013426366857226) (lf 10404369013426366857226)) (node (lf 1126003273486450858) (lf 1026915279751708700) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1810525) (lf 9298276023513268551766) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 8191020979543525720078) (lf 16577650871) (lf 16577650871))) (node (node (lf 88859811120685952419553286) (lf 1080959575597105159) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430052551) (lf 1080989262411497500) (lf 14430052551) (lf 14430052551)) (node (lf 9003074085041039229092) (lf 1022424877082640398) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326217) (lf 6936714443421567451156) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646761) (lf 3293511) (lf 8117396142730743578656) (lf 1646761)) (node (lf 97318524477583) (lf 1144016568994218042) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159822) (lf 9150611976940543574062) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8389501029) (lf 1022424879901212728) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182728842672787832836) (lf 3441021) (lf 8560136028093227171896) (lf 10182728842672787832836)) (node (lf 9002857885867424645268) (lf 1080989263955099748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 9371909862027747311674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 7674566187574735667212) (lf 2056439) (lf 2056439))) (node (node (lf 51131384602653) (lf 139646903238684) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399665325) (lf 1135002771930857500) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 9372081016405773746266) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531563521933496) (lf 6789122473134578204686) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825541157) (lf 981883680853491717) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 9150368781461153497132) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 1022431474555158548) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211543) (lf 8117414150532183326740) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p35803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23cc2559254a4f716342d951d3807a00fc15f927a84ef1aac3a481d923a609da94ec1b51c8d4a6e0ba8978a4d307d47315007a4d20182802c06124d202827f2c03d00823f9480285e9200d4a6601d803f0db6199c1345297836a429294ac86106b53f9e16b8fe6a5271abc3005291873e1b6a947c6b309321b62946c78b0f594a2e3a892898a761df2943c6b505421b6a942c3450ea61dfa2eec5bf0bb94a0e01d803f04de0d841c08a1704d21e2c10f822d14ea1eb415c890b22960d6a2eec7250c561772940c34f05f549fe46e88bea4fb00f40209278a47348e401e80410e121bdc93c527b868a0bea93cc54109d148ae35485ea8fb323b43ec8060891b12349158060a49722f447988fea48304ec04052398932492c33186df24821bfc37b82b1243645d491c427d84fa07aa93bd2530a5d49d61a4808081bf491406f8780a4e7226c3fec8f50ff949c62a5808081bf051406f526f913a1fce47b87f2a317494c0cf47e38fc6462c14b526d981e0d9c611526b87e614c2934d2470fad499e405819ea4cb04f408b5263909e20da8d8d1b10fc549861f28482a4bf152c91e525d860e243492dc8f310914966390925791e6495647286f2913f23b444f47ed91ea1fb2929c89f11da202a927c7410d521484927851ea4a31d04354847f08fa493e2be83d30f5a476c2f5524da43a2172925c66d0cc64926025805108f92236446924791ee1f8a922c14701bf037c040524386d60d9c4c352418dfe198c37b86350db248fe205877ca47b12a4040523b81c2020291cc54b0f0148de2a0878095b32b6456b8080a46b452c42352338a621f6e03087db114148c6030848f245748ac3ec522f891e48b644f922b91da223a914c3a50db5204e476881296272c445898080a44f035c040522582920202911c53b0a3d486e15882af010113b60fe81b689cb139437d84eca4230eec1da84e2a38f1d2c90851c58f2a471a64ac7912389225e47988968ab3486c2ac8c94a443038c04051658ade4592430c86910c1487e425921d91ba232a8e5c6552396217290dc14f171d48668b488f8a42f0aec90ac78f06b5484e334870d0ab54846086830aa41f1a343d14559971e15640a88ca88ab316242ac520d892611f2905c41908a548262048080a40f106c25a85710ab5201647a8804a40b1f6c03052039016213e476884ea403085432051ff9146214e45a8852a3fb12b427f51f38a6647ca8fdc5330b5d47562fc863e8fa71f4c41145598ab2475465451f98d6a1b7a8fbc8d50ca9477635887b28ab3107c3cb856b0ab123ee3cb871105960b348ee855c8f9b1f3447d51f5879e114a8f5d1eb112d47ce259851ea3e31bf438884e6914f242445351ef8e5a139a291c4b7097200ba28ec5230e0614728f6c6b30ce547ae479890ca3d3108420e802ea3cf0d5c1d651e58b821ae41f1875b0c0d478e3ab87b2a3af1a348eb51e18b8217140f548d18fa6234432a51df8caa09d446988fd105922be32a88f91212234231dc8af0c7645ca3e7c7cf115d22a647e88a8a3bb108c0175163a2c622a28edc8c9121947662e185c5005d222646e8888a2af15e48ab51958d3a46528ebc7970e5a0df43d151d582a22e3a419c5bf0d2e46523e8c7d11065474e2f691d1905e232647988c8a39f089413a51cd84420a4c13a513fa27e19528dcc7ad237209d28e5c8dd11a947261558266a38f1cb42b987a0a38b15dc39687a0a387229c4848884a3831b2c36290f6a37f229c48488f8a37b237441851bb8f16089413c87ad237320c446e890e8d7707a435d81eca36f1d4c1a28782a36b0cdc03088510fb7236c3ed42ff807e08240d381cc85eb0bd437e82fea367013c105827d03d1029601d825b014946c647b8808a35f03cc0788712a35b045c3af8118a35700f415f82c9021146a62d086dea34f1b2c24651a5807a050404045158bf2100c28a51a3834e072a8d0c2f905ea1ca439982150c7d467e39a82f88457013c114822b03d546762df85c307a1466e105820904cd466634a868f0c79465e71783eb1c6111b6236919707ca118c1da8452a32f0ff41ff8452a32b1e5c1168672a3271ae420c86728a2b013c28a5191809e0834040518f8f2a4604053918d84521a7420d8672a31723dc41a451583da00b41f2450f8a2a143c3895189871a308a8c3c0510806020284bc6c70d96425a8c2c5c10f261d543895183a302029c34e8266a30300ec052481191ee20428bfc209009e069c0f6517d84fa45ee027820b03dd21e647a8878893f127c0405179845a0d7a8bbc7910d261cac3d1517586a60d5404051738f161d143d65171881a0202323c6470f3e23e43e9885711c20d6c32886f28c8f191c32586f306b62394479885aa2df12d42b591518f2a16248a8516d904e221c8b5d1490ca610f28b4c90910ad459e3ca9165896a15528b1c7cd12151306260855ca2931a248a451458b721c843419144a2c31e4434d872d070a1e8a8afc2c105f945762df85dca2b71d7c3895159835e0a3c12351578d321e9a8aac34f05f1454e0e080808b271e5425d859322a3107c2aa514f8f2a12ec2c9841f0ab945362df83cf0bc9452e47e8858a2930264126514785720d6a8a2c1b50ba1450e2048640a283107c25d855ca27f23f4469513d9212241a31dc7cf1221130626084c3005d18e631c807f0c75) (ReplayFast.packedGroup 6 0x3b92808c71f0f1201042ee803d130a26344cf91470cfe3f9642b890911f23f927c8c345007600fc03882ab04d24a54335822b002a1d4c03780631f220c9c08c8fbb0e4e1c4a7ddc6fb0a061e027c8c03d00821bf4388927891c7238c50e839313e1238e3c480410bba1c7c4718393144628d44e191470cfe215c48488f9127a1e7c2b38ee58abe3b92471c0410bba2c444df82ab25324a5430488e3165517be2f7872905824a027b1d1d104e93c763cf86f30abe12ac39384ea9dcb4afc51345ef80c601c400b806f071607a4949803f00764b2c3c480410bba01b400a8013071e02e408b92cf22821d142f78ee506e2270450386ad0442076478e90271f223c240cc823f23713c7611086ad047609048dc8ee703323b2a772c98715730dcc49645ef80821774038801700c60e2c01f803b259607a4949838f259e1e2401e85ef13aa28144cf8af704421c7c15b868703b23f94424c6ad0e8a240447f88f911ba23cc48488311092241c13c92d1061517be02085dd00e2005c031806f071600fc01d92cb03d24a4c1c792cf0e8a005408b801300da02e43c4803d0cfe1c742f78ab91382281c35681d9259a3b9446e89011fc93b9611085b90076010441888cb04ea17b411e85c91e392ae63a2801300da018c05c803f056e06d49668ee513ae1ab47dd8751157204348158f63073609cc8144fbb8e3a19fc2dc87890e4e4b5448488e1120e1bcc3d684ab0afa16149118ab89dcb0adc3a2803d007600fc35481d925a61d444e6810d20563b947dd839d23964042969c71d0cfe16e43c4872725aa242447089070de61eb4255857d0b0a4b4a96ac5b9117220f42e682db0c120ca43bf52d3a44627322f7c71d0cfe1d14009806d00c602e49498789007a00fc0208985130e269c35681d9259a17bc7f2c79f0abe4b022f7c2b70b72240447f88dd11e6232c42485ef0bda0c141e986090b920b5c7f25141807e00ec965838f259e1e2451a89f11386262451b867f0e3a1ab41b88221036a1d043599140a5a306643d65141a58e242448387ad0afa16142c18a2b228228ba967c01500de018c08b801300da02e4038801703d200fc4f68a1d162229344df8b2b06e206d40ec92cca527170494952cda14a409c7c8839d031a417a965c2ab045a09a2964c10d11e6212418352c78b7222e441185cd048e4b16304828f0db542ce859902b06064292961c8dd10514b062a084e4a57f00ec02084a108b94ade7e481691df14ad635984990901451e1129146a52718843a79292a5670a3c13a52af8d664a9e24c86dea52b188435786daa50719fc2dc871f0f1227b453d822505720d6c42b8909117220f42e682db0c120ca48e9c7270efd472e0ba89309c8305840b48efc91c719fc2dc871f0f1200ec0208a7b11c627b411282b906b6104442b8909117223e42e5879f0abe10ac22d8aac91c729ec4f6822505720d6c35591ca90b301042ee8b0b0b724a3c30488e30df21c3c9408a170e42216494d89b70d064ad242cc8e30df21c3c9408a17251e18845928063002e00fc03889e703d6474c7208a4710b2076471f5281807a00fc94051d380e2018c9478621002e07ac4f388e30df24adc8e98a171c834a9c94148e3a51e182402085dd161600f401f929511c64a6c4db92af1c824b0450b4e418d0616e439092b291c74a549478621164a182402085dd161616e401e8063002e00fc038923913ce07ac3558859256e291c3a481d91c8217b446288c7121223f445c88e3257e4b061a7839d05e94afe3108b25148e1d2430480410bba2c2c2dc803d0076005400b803f142e1c8415b85cd0de61a0c25589b7055609a439384e9045a1dbc95ec2cf0e254ade95b8a1725731ca48e952b793ce01c4031928f0c42005c0f5885913ce01b401d801300c600fc1d1838b073a29d413780b9136e0d8c85290ad04e63e4a42cd28f0c422c9435586090082177458585b9007a00fc95b8a470e9207642f688c711fa216495c8a170e520d3c17a82fb05820d8415a8a7525771e3c112835aa57300ec01f81b5056e26dc155826904de087c1168361242a29d2957c3a1255d4ade02085dd16160d14957c03d007600fc1d1839d04de0bd44db81b5142d4a5694786090082177458585b9252a4a6c4db8683255e285c39092b5836a4ace2e688b91212215c958c391071a291c53a822306c6485a957c03d007e0d3c17a8379255b29d40a78978a5570b6c951c8bf11ba210294dc03b007e0a6c1148268a52b4a3c3108b25007a00ec0318017007e01c44f381eb25464aac941d28f0c422c9401e803b007e4a6c02085dd16161c849478621164a18242dc9239068a4ab494183ad136e0d841c9838b0d0608845a68a750b9a1e2c15c929511854ab639085b9051e0aac4db86830442173445e88f3104e091c1b1838b14e94aae50b872923a64a6e52381d91fb23c2494d905ea55322f44798826a5474a3c3108b2513ce1aac30480410bba2c2c2dc803d007e4a9c50b8729069e474c17a82fb148e0d841c08379056a1d240ec89b714ea17b4110878f25454a9e9478621164a1aac30480410bba2c2c2dc803b007e48e40da89b7055609a4137821f045a0d8453a878f05724a0c523874903b24a962f692a3a49a0d6a941c6ab07262d343a092830afa160c2c28aeb22822b2a950c6670dbd4a7e8de885ca4ab)) (q (ReplayFast.packedGroup 6 0x77e02381de81ff00d407f43db80920f6a1ecc04907b10f7602483dc8bdb16ec2f6482591fa209245bc8fd11751f7e48487de9123242446247c991b61f22439c8db10e5205646d88148fcf236c3f3487d91b62242438c8db10f91f1e47687c690d323b4438481b91da206a3fac8ed0fe92136434884c908721a4421482b90d220aa44cc8b71131222e45b888a900f22dc40348cf91ba47da1d9c8f3076522f647988f0907f23cc41f486791e622f220bc867082d22ce43388b290ef219c43b48a590ce229244ac867112922d643389169103219c4404883916a233a41cc8b51071207645a881c902f22d440b47c591ee1f12437c8f710dd1f0e47a87c2903323d440c46f391d61bca435c8e90de5208647386f28fbf2384379465591b219523eec8d70ca9105e4418416876721ac1d942279042089a030c7df00c11f5e3ee80608fab1f5c03047cb8faa0182008c7cb00211f263e480108f8f1f1c00847c58f8a00423cfc7890f3d154e3c685528b9b16e42e645cf8b72173a2e8c5b90ba149960269264a5031ca4940491f8926247a465c68f11954afe34792bea41f1e4490751dd8f2647728f1c79323c546b602691ac8d77013c35d40a581b602928abc79122ad468e10491a28a2b083c28a41e9809e07a20f5c04f03d507b602781ec83e3013c0f843e580a20f923d9c7930f6507be02781ee839700fc0e545578f2a155a2aec7950ab915563ca85548ab71e542ad51658f2a45923d2c7910f4902ae01d80aa814f00ec0534109807a0422303c5c10c0d046602681188237013408d411f809a047a08ec04d023902e602580b8815300ec05440ad807602b208bc04d022d177e2df85de8bc716fc2f146058b821812301c5c10c0518062e086008bff17042ff41c9807e07220e8c03f03a1073601f81cc839f00fc0e743d180820f421afc79706bd17862df85e08bcb16fc2f247a98f221ea23d3c7910f4d1e8e3c887a28f431e443d050198f124062903c795240d239601f88e48bbb1a2c2ee529b8d224a6a909c7952425478602791e0a33b01048ce52c5998245bc0ae8cd6a58315042da52378e4e48da953c5851fc948de3a692368f871f0c00852a58a821e12941c0cf236949f6818818720d149e61f5848ca4e302e404880930ce549861f285c307761c4a8e5cee302d23ee204ac71301f2025225ec4bd097e00ba04ac66b0cd202548ec4913a186434c181903e908b1be4380877c8f5b012c027828c89f30adc3c58721036a0b6c421883d10d2242448988eb108a1eb437984f9060d46e6315877ca0531a0c0da8246a0331e343c58d7ea023014428e4fe58d561d043d64d598b8a19ac0e6826886931d043a18d58868f0d241a34f918ea21c9c29b878099071ab43548c829f07009c21092609e3b0f443c3c72724f11e163c286f50f0d3b962da8a638a9249c2503c13d02761e0248fc6b3083211fa1a3c3470101241e3a98637068e1dfa472c069003e0732471cf830326406246ad02103263e2a465c6b310b3124c36f48578e4e15143be44978d6618d424b86d890630d3c17a45ef8e524a04388927c80c7018c15086b5254d0d6e484890722e50a4629d87510a35018e42c80410bba00f40318017007e01c491c85ef05221ca41a7928125720bd415a87050e2207a41b083810efe4a4c3048789007a010445f86871062088c1ad885710ba242446e88f91196238c46a89d491c7238c51a8af711a716ec46948e38f1200f402088d58e3a1e7c2af84ea91a71aac3a488d490631a1c3c4803b008229844e28a2314c616e438e822103b21aac3a485ed118a231c48488fd117223e446988310b9522fe4d38989130a26342dd86ab0e92076411292a490631e7c32a855f082210ac22d8a528523216491c85ef117e1e2402085dd00c6005c0388291060207a494988e3138228144fb8a070b72089415d883106b5238e0318071002e48e442c85ef117e0a4418081e925261e2402085dd11c623944ea8a6115ee08848a385bb106307643a486ab10ba237441888cb0d6609d496285ec91cb216491c85ef117e0a444718687056e1c7c0318071002e0c040f492930f1200f402085b9123e27144eb822306b61d2442b885b121223cc47c88e51e39247e91c88590bde22fc14888e3036a005c343871f00c601c418081e90f12088448f914710ae242435992c6923f06d411b929310b222fc01f8a6303b20e2485248e38bde00ec01f9011055609a433392a691ab07642f648bf807600fc1b08829248627dc1b8898c90530aac13742918bde238c7c886870f1201042ee80310ec61c7c4148a23146a247c4e182250572451c2dc81b510ae242445c8823107a17342e8824705b60b7c10283f5052204b48da48298e3e1a1c3c480410bba00f441489d514c23f948a348298ea61c7c3438789036a20a44e282b9044640a41ad4829836a16e402085dd0ea60e4c772871f0d0e1e24356822123721e7c48088f911ba242445f882911aa215c2e685d1048e093432a91470c1210b452984a1051e1b8a8dcc55f228300f402092c0a053215c484872725a91f4e3e988569dcb2c440da928291c717bc4718ee51f2327dc0a789369dcb17bc3c480410bba00ec01f871f20220aac94c82690c12087c7c88a23146a270c8a385b90cfe1ab442b885d1212237445c88f911aa172c3cf86550856) (q (ReplayFast.packedGroup 6 0x4ede2fa863e861f0c6c1878712a76b03ac0b480fe8167021405953b38e1e1c0419353b1811a037405353af842207329cad1e927294eb610981caa757179c31f5209808248229d4c7350a4613a29d3c0c1017e41d27f0c0cd01863df2245c035007200dc7f04487890e016c24553a587ee3ada9d1cea91cc217a475e53a1862604729cfc7050e22147a8bcc3fd22f14e760d281b6a2b709640e542c78f2e0b1c8ad435b8ad60d6a9cdc0d901594e6609c811ca72f1ae40f38606a72b1ae4339464581a202b21adc5770c8a0d6a9c9c6ad25194e4615b933a86b735dc1c5835aa71f105421e538da40a228429653738ea64dca9c5c2b7060d4e260868306a70f1a6c3d15385858e1c4a9b9c72926e54e0e0d783bd0bc919162bb8644a7031a6c9bfc3850f454df635c875b07c617fa9a8c40f0c854c660da87210b99191632293510a9a4c642cb935d26b205443da8bf2a6f70cec9bcc2bf233d4dd61b388d8a6bb1d4c9ae4645a6ea0c042a685770c894dde39783830f454dd61c99146a6e70cfc3c05371868a3e429b7c2bf067e0bda9b6c22904d54dae1148672a6d306d416d535d8e4e0d143c0535982a22fba975c74d25d54d5e3e6879ea6334d741add31906b64ce28e3c1d9238d4d4e8f486728de7213437953399a064b8e0a78bd49e3b1ccc971435ba6320e3c6bc9353263219145ea9147071e35e42a08f1d06b6353298cd31926714d3e41c8892a6334d5c98c8151269d4c669ab87890c8a451c2a093591e3b15042ba87270f2e12cc3a88f910a361df428f83550806045c0158015059a03bc98c8f1ca6cf1f3498453558a764d529b1c36d17e547ae35c91eaa6af4d8c9ab464f8c9e154a99ec71f0d0e4cf29b2c08b005d4d8e1c793389b231d2439f8d908c8b19149aed3511aed4d6e3a786068c8b16342c88597228e4d746bc8d4d26a62f541adc10d0e8a157c9ad8ca7056e191492d8307065215d43938d2f0f021a143a793091ada23e4354835a8c8b23fc48693090c8a45ca9b0c6a9267624348b9535ba6b60d3c6b687850d5218248b9890f243a234c63b838d26bf053c681535d8b22163480c8597228e4d649ab44fd8e4a13f29acd35926714d6e3a79348a6b305445e5935b171a4d649a7535b895a0adc38f864d258e15d45df5359a6920d3c3a7878517ce18241c686a916f6476c8b9535782a22fca9aac75126914c2638f9308a6a71ed46ba535182a22fc29a7c7b517dd4d3615b871f26754d2e3a6934899f3057467c51bf8d0a46fa9a4c729069e1e029a3c137022d4d16160835ea687071c2ef464d8e8a22ac3e79257122219348b9534191ba476e8ed88d2a67f1d240ec88d3243f487c182533d86e21e7a99dc5bb0e92495a99cc15d02a22eba99bc22306d6485a99ac7df11f14cce15d91c690d721ac27f51558e524552998c67104d547f6086874b23f94cbe09e811c9927324c65a83651a29324e1b9836d19254cb610681ee9817302c1b9836f189d302e65a837518154cae27384e526531cc41e853278966139a992c2c105f14c8e82c818d1f654c8609c8116a63f071c98ec6970bc94c6e1608712a63316fc3895317846a148a98ac08d23014a9e20d92a6a3d70f8c23c5165a2ca19748e246bb8eaa1adc3d94605a3d613fa27ec74f0c3e1df43bf852706a613f41e985ff0c0a195c35d81a70bbd22660c384fe90d72264435531387a2138a988c5770f494c3e10781e885c746bc1718108a28f45bc8a3530d87421e12985c8a90aa54c261b9879ea60f0f0443b8060a60b1a4c39587a0a60723dc23e53018f9e244494652ff81de045a97ec5270ed94bee979877ca5f312442ba85aaa5ef126c2d952f5834645d2979c21b0c794bae2a0877c9f7715049754ce599ca15dc3968fbaa5e315dc27352ef912e22aa7ddcfbb0f494bb60a08108a5d71c9c3be52e9a35e0422973c7d710720a52972c7690eca443a966d2cd22114b8e0e382f6a5c315d42da51bfa37e1e7a96fc10f0ffa1f2a8fac49108321a542ba91f4a5bb1a548fa52db8cba1e8296cc491083211e296bc29f053a02022b8c57122cd4b5634a8731079e4572969c69319294b4620f855ca59f1cb43d252cd8ece44ea965d14b11b115ee34c857b0f414b1e2568561258b10542a952a78ada155293cc21103a149c610c863ca4bf0aa41528080a4a31d5c2c79004a49f1f5c41c8296a457147428d84bf022d47de2c384bb0aa9473633f879ea377086432051a78e9a40128c7c74d230716448025147a28e335a23dc66508f545e61da83e4a28f05445ce50058d7a1eca7f2c5970f653eee1be92c489f31d0c27c4f838f16493a6acc78b24a1245e0249278921300cc80248fd8f2e45e2323c7890c8d23de025927091eb16fc6ac48f380363e0a478c4a724bd13063ca84c091db00ec8c748eb8076460a13bc5bb04ed23a635691ba88db014423648e787ee469a470c78b254d23763c58fe491b71c0c7dd48d98f1e451a46bc5bb245520a63488828918b1a44965427d809e09f2276c03709d922ee35391cc8b9716e42e540fd806a03f22f5c5bb0bd506e601b81b8836f00dc0db43c180720f021e1c0390785027e019809e813700cc04d409d80660272050c0330141043e022810e820300d408040b3808602ca0edc04703b5077602381dc820700d408143c580720f120ddc0370375) (ReplayFast.packedGroup 6 0x26a9d7c5bf0b8a4eba6adc0cf0182378a6aac5bf0b82356c9e48d54a92352446fc82d31be1524616a82d71c8d523e22580a6a91b08040fd8e3ea91700e401b8e48a9130fe41fa8e9ca90f05940b08df8a90b03140668dc0a7731fcc9dc547da8fa36ec0ba8df8a8fb05dca3e548380360194053548185da51b2a3fc0470086375aa3ec17b1b4d51eea3d8e7b03ee398aa3dc20503f63952282c4010a0951e60b08e2ca8ef1b5c97954758d864bcaa39c2731bd951c63648e749d7f059c75f54518b7e1704a28545f824a04ac70b946f1c0149ce9398528a8a35144a2f8bdd8c26185c5ee546f826e03bc084546d8b7e1714a21546b9d0639fc2198db8a8d3008c05354678b9238b2a32c049008a384aa31c7010e1a1484231851ea8c351843b287671d09518674487691d79517e2df85c128bb2f9c3068bdea8b716fc2e2821503990ab615686dea33b50c48ce45058b82170c28283e4927724dc49d8080926324c44998080a8b31114a2bc40507a15156153821b0db5514e7298e0505ae3a22a28c5bf0b822fbe5f08bef0c162fa2a27c5bf0b8201ac034863ca89b3b0c0b38e3ca897512c6e281751c05512e0bc817d1b4d51260b38ec2a88f3adc3658e7aa88b05240408217042609a291fc7010df2103491f544384260732a20ce271c420b5c6f74ead9d5a3aec27a8e1aa87f01f403d863ca87b1be43d053438e664d0a8eac40323a91f6e3ed8528a8770cdc8ff852ca87321c445054378d2e45728eac20f23a9146643988a08a27144c28c8712a86b08340f65433834e0722a18c72d0af550ae06d9180a85304fc084530f8c0e4c3c2ff53118bca08548ae50bd9e1e05a47ef4b718d3a09b247dcf41217a08f487244c18e2223ea119c671046608d426046a1871e2e0498886a116e22dfa350c6a128522dec2a0893112661264975c5b30342068c5b98635237f1b841d5878496e745d404086370f092dc63da8b7c8d431a842c68b7296db13a422784e696d74b1c2b091be8dcb0df490746a1a8522dec498893326222dfc37286a1071e2e043da86a909322df45bc862116e21d3c2ff86e106aa0f8490d4b518e4e4baa372c38f0dca4c445bf942916f624c44998b810f6a12645be86e1073e2dc2372d31116fe1b945be87b528551b96304858916ea12b49888b7f0f1215f4a148b7b0dca18843158b5116f22ddc2c88b8107162db48b99361121e0ad415b927f16d617343948379035e0d3c17b4b7196e21e142a4854b0dc7486c370c6e30cae1b825b8c4a90b3a129c8ba878496a34c445bf86750cfe1a143438b7716e22d4431584a105561b8aa17c68f09421b62a16c3e326fa509c292860724ca083c01481e8a85350a4a15c38f170123ee2ae842511f550a698887b716fd509e1f1875b0a35499e3ec9266a70b1d4c9c254258d2e09aaa11c713235e0b049765421877a172aa0fc62125094e163cb9384a29b1cc48a6541d87020bda2c3c587254d4c46396931116f6506e3468c94a833187435786d8a81314f42d951e38d62478a988d3110af62dc433d940916fa1b941b08c950d361a4c5a88b770c2e0df45b7822307062dac15c81b50b9a22e48b49214a82f06d4410927f0b9950564688822a827163c35d54118b221aeaa07c58b0f65503610a81d0a81315ec3c885770a8232543d286590cea1a6c349836116a22ddca038b6b036a5024a05c4e309ca1c0c25c92ed0f0150265bb86e5077a4fd42e884e7118603ec42182df056a0adc389875316d91b9638a86e516ee1c743908b7f16d615dca03c3830f494fd638184b70efa1ba620483d08dcb1b949698b7e8dcb1c5c5be85410e3e2dac3728b7b0c564fd2372c71716fa150438f8b6b26961edc5c044ff8dd61b94374871524b6225c18384ff0652149c3c05383857e1c4a123c889258610e49c18246a80b088c90a54038d324ddaa00c3cf0bb94ffe0d381e8a62f1c449f4931706bd482e248920aa7fb1c1417b53fb8e064d229fcc5db09d14fde0e3869704cd4fd61a78784837b09bc13581bd045e00ba9a1c69726854fc646981d9119a21341854775a7e204f408c92650a060c743ba53f38c6e018c04053f181ea03dc3bac7750ede1c4a9f7c2d7036d464e8c983e4a7db03dc07a8712a7d7022c0689181014e02e49e7c4190d824f3a8d6c13702121cd408b91ad23561c4a0f1c029004a034c09c80b903c6045a9adc0e90201117631e935b0c85115622e865d08a9114622884430ce54fa6165823306bd4f9e07e833110a61fe29e5c3e9075e03fc9e583c083b717a40ed53e5819a223c244481f8bd2076c1ee8881103d4f8e01980c90f95111e20484610ce6174c22383d08a1317d428483e4a7c30314019804501d21f543f993df82ea03fa9eec0eb02c203fa8c5c05f00ba01648c58528836706cc1e153bf88121a3c9df53db8ef64f1c9ecc68b0c7d4f5e2d186dea7ab1ccc2f248039102200a240c3af078111ee23d8480a0a7012402290528ae3106c2b853d38dea1c0c27353d18cae199422c53cf8d3a4daa9e6d247013d4f2e43b87faa793182c6ab53c78ef619023d4c3ef0fb1113639787a8888311042268672a78b04bc07484f5021d4f0e0d2805700b22074429881703ba0cd430681b8a783487441053bf8ba60f429dec0e901fd0bce10a8029235e0bcc9ddc5d903994ee607e80090135)))) (q (q (ReplayFast.packedGroup 6 0x7cc0e693bb0bb6003427442e184a6114405341b38be607ac35a864080bf06cc8738201215a00a40f9805f0392073434b831903f6430c0f4822904d64b5401181ed0e6200341708075014d0b861ab874f0ef9017e0f98319005206cc87381fb218607b410090ad003a0054011852300ba039c7348e6b05a204141708feb0bfa040486e87fb114a547c18d903f00be0174a9141b3803a005401480230a460c640f9802b1cd239ac8d78feb036643742019273218607d485692530e6a0b842fa87710a124fe431f5253aa1e07349dd93f8a35f050408291af0e4e0d5a0d9c01d002a00a4011852306320c6c81f81f301f652f4168950f21c213d492990db09d21ddc9dd873106ae42b403e93ab0365494e0f983192a1e438407d801d002a00a40118523063640fc02f805d00b2039c92987630e4e14b4273889d0fe603fc9ee851720e5494ea8790e106ae05149299072aa4713d429455218bb618faa5ec31b207e52f4a8fc00d21c152f627a805f00ba52f49ad551b82ea4ee60cf93b9101146be0a091af0ee20d5a28cc5190a51543e0a4877b06ad06ce1d7805f09ea0f6c43d87f310de06ca939c5f903d9494e9299272a9ff07a4861527788e63e6a939c19f097b05d4a7f8f20863339ac7349277215a07d486183190592008c0148015003a00ac10090e724e617e4a4e84bd0e261ddc39891d4a4e7003486e8301063640fc02f805d01ce438427a9273021d06ce02f805d03664d6aa61c1692a1149de180831b207e0174073802b24ee1d7418c875f218607ec873800d21c2527486e84f5021e1ffc3f9886f29860b4417681011fd5530e02f81f3005207342e385db21b60ebc1e1549d88060f9293bc2c903e600a47348e6b09720b84389873103991de63b2852c8ee70724a1b81cc8a2f05a479080d9064b113c053431b83e639a47358517064a434c18b831b218607ec0fa90e72a1e42b2192c517293a39a473581f903fe081c86190ad21ce0c943bc451781de3fac0f98e691cd6530c869813b0a2e0d5c3b990e12a360e8493b551d803a0054202923aa4ef1d8c02f805d00b241cc0b09277033d546ea6190d3027653b2a8cc3c11e42545e213951581b2029aa76c4ef0239530e0f980291cd239ac0fc81ff040e430c85690e703da17dc9f6873529851de6a6193ec8ee70d5c3b9877927d95276077851701ea467a28bd4ed21ce145c0f98e691cd6527418b875d2186543c0fa90aca93b04ec28b80f71cd239aca8a90c303ea5274856551583e600a40f483a120e606241458f9aaa2703648c054ed8a2e03dc7348e6b040207ec10390ad2186434c18b813b293b0b843ad811c8a2f07cc014851721ce07ec10390c3293a434a28bc2d101de3fac02f805d03e6039c0118e691cd6145c9f687330e52544c31f451781de03d437a82f90a2e0e8483945178276062ca76851721c9544e03c8403081a102486e90df21b604043fb88730902109c2199511814e3c82a87c0f700524fb417093baaa1b07b4861550b819210cc04e5509810e0272a83c21b0101541625a855aa9f710d421990e309a2436aa7cd3ed023153b60c393a1207d53a618e83230e250036a76907329d253e4872859d0b2e53ec00695051e41003686f90e31e4205f406690db07e20034a805505a9f243942ce90df0b2e438ca76907302fa0334a7484d91fd64f74a81c7f32a0320240cf54fb9cd239aca7d94fca9ff39a4735818d29fb4fac7cd54fba9da062483954f9a9da062c83954f78116034405354f58892029a18ac0ef02310c3618a830d0e2553ce10a9186801b491c437800ca9d353b483985330a8639a4735812b026204947f590d3207e132426d80ef29d153b62cf90e50a66150c0d194ed032a40faa78c19521c953be0cc8f9aa9db439408c811d00460e4405c81971f3553ae25a8556a9d30c3c08d400d886e05f41e0800d01391ea602487a885df005400e808085c30bbc1708712a9cf0fac24453b9a48e4ee21dbc3b707a153960848727235d538e3a8874f07c94c1e02483af260d538617081cca9bf086c31f54dd8d721802a6dc2eb25d94f7609593dca9b302340478672a9af00d40cf880910161fcc3ec800501fd535629891ffa3fe0ce2a69c5db07a150ce1049432a93700d4a4d54d1806a04bc1fb949a855b1a4415654cf8aee4b3aa66c0d12301532e01d80d901015326230846b0ce5525e360949688df1a2c947428588de11d4339427b84f60a1433954c787ce01e44368481084e029aa62c05700b21da419b91ff24d5093e07582d701f90916122864b049d494e9298528a987176417f54c1808e0fbc2f487d7103a0772a5fc0ff297b49bc29454bb8a2203dc08c54b983ea06940dc54b7896614dc39384e890e321c4902800107b145c60719170a96b00e41f99204a96705840b28ed4a6ff1a6c37c937e9b7705946dd54a58cd616fc2e294a5014e01dc06d81cd04cd52c627a8e1ea95f173445b88c6a337466c13e54a58cd65292a56c33f28d952ae026804f276552a6a488e451cfa0b646fb54a7817e378aa52c26d275e09aaa51c70d0df20ef4274548d85aa04b407e4d418c163502a44d4891d4a0fc475b5269a91a49a472954a185b24e72a4fc13302563802a4ec31703d9526e90287f701fd52660689497811602e26ddc1631b75525601f803b04d9524e06293c9810e) (ReplayFast.packedGroup 6 0x53441fb80c3017603347cd8529241241cc09c903f09e613d4872847321b902c63b18097016242b47f5805f01ce03fc3fc8853036643843bd82468367025c0738feb01fe1fec452876302be00ac0d990db081214c429583ed07ee13bc86e90df293a112430f83d083673fac05890ad012e039c07f87f910a606cc29387f702be21dc02f94b50176008c00e80150052029c2918b6c83671d8c02f826e82bf025c05890ad1fd6017c073815f001a438409780ff0ff2214c0d9876304df1ddc123d0d305ae0ce20d9cfeb012e21dc790815f001a4384097826f01ce03fc3fb805f0056091c0d994d1296a437c86d85d7276d06ce17790e1025e016c06280c9017a41cc86f81b31f3509be02f80e707ce1034929949a848f039c09780ff0fee21dc02f802b01765344a5a90df21b6175c3218243894a0f420afcfeb23263c8404b8feb01ce007400a80ff02be02ec02d80c5019202f483990df1f361034129808121c206ce09c814526b640fc20687fb114a1fc43fe8023005200ac7348e6b09ea4f14137852d12260ebc3b180b903660a1c22390da82bf3c8404b80e71fd603fc3fb87e70fe220143fe8877016242b401a805f0046007400a80290056399c7348e6b29360f9c9e5842729f6149ca6883f307da437c86d90dd07a2148c27385d30abe143c9f68713207e0b2493980872186026c0d2824304721f242098439048e221c42e83b3095e12c4087921702bd143e7348e6b0e0a17d41f285130a1e119481f94ef21c953ee7f580971e424f2c43b80e700be526c1f380ff0fe6202487094fb21be094c0cf9072a997109c1f385c7077e0f4486d53cb81ce03fc3fb87e72a114ede32193ab89260f429adc46521b921de0228877207d17ce3fc88530671111620785f28457037422593b111d5025e7f5809702c241ca04bcfeb088a176481f80b1215a08ac790818321c6025c177935b0b4a43829adc0e121be02ec0918045006a017c07383f7240a1fdc2fec10105ae06de1d090d2812f3fac05884450bb240fc1158f210306438c0918045215a00d402f80e70052051c0a290e121a60b5c08087f70ff220544298097036e06ec9ce800f0b8e430c13790dd24e6475419ac3010ec60cd2137c3ed0bf9025e02f8097240a0fdc2d390de84cb099432f826e8457048c856805f01ce008c00e8029299603648c08147028a23ac11b90e121a608a416b81010fe21fdc3fe8815273a430c0f4822b060217e49e290dc8bb300740b0816920e63c8409c94ca888b01e41f38403081a103c20490dd21be438486d812f022300d402f80231cd239ac0b48f2127d6029c7cd842726b502c67f5803500be008c00e8e691cd602c481f8445022241cc09c91930bb205a40b68f2121c6532c06c93eb014e112c28b84031f36109c86f90db21ba4d6e06193068bb33fac058903f232621dc08890730272111402f80e70046007400a85d92936436c05d8081230e103486e90df279603242139510a32704bca8f4877805200ac0248047232643748618115080617e41f245d9816240fc0889073027211147f5805f01ce00747348e6b2756482486e80bb0092526a088cfeb016240fc0b0812b088a017c073801d002a00a47348e6b0bb221dc86f840d010204448c9949b018a02fc8d0d4fd1e41464e024804721ba49cc8614877888a3fac25ec0cd02c204ac02f80e7097917667f581610256111402f80e7017612f6a4d80490086062c93b90dc888b02c481f8e691cd60f9c18c90dd2756436c1f983f121c2437c09e849b05dd02c67348e6b088a437420193ab21b602c41f983f121c2437c23190e504a6063c8394253828e038417740b1801a39ac734844521ba4eac86d84031fd600a487080b10b8e17640e491a121a612f42ea85c70806048c022803500be039c011802b1cd239aca9183c510da21bc43b87fd113a1f543fd935b276e094c053919309de043c196852ca76f3c8406480bd276d548e022805f0046109c0538f210866437c231846521ca3e6c27980bd0fb512f60918045006a017c073801d01760184a4d8877097a0f128d0c5c70806048c022803500be039c00e952300c2526c43b83c5084e468425ed525097a41caa92c07529960384790843321bd4686091805f004600548c380a7028a3c849f090728bb302c42ec85c71fd639ac734844521ba4eac86d8123008a00d402f8023002a0b4416281c726b60be43fb8873240a0f1405d8427230e02a40a28f21018a41ca058c44521ba100c7f58123008a042c01a805f01ce00a40e682d1058a4d6c3f887f70ffa206490295232342179c2fc90c31226043c0ef84f3016249de93b90e4aa47005405d9187028a52f683980cd27f302fc9dbd0df08ca3e6a9d4c023003a005401493a8a757100c011801d002a00a42ed8523039a0b1439a919f0e261dc49db44459fd6048c022803500be039c011801d002a00a40158319001a43848d790db0812176ca698523039a0b4439a810109ce2db43fb84451e424814929c0c921bd46be27a812300520ebc2fe935b05a207342e383c30bee21b22fec4f50fe217de43c83d886330fb4a8f42f38eba18fa02fc05f21a6081c87381ff215a07e486181f3005239a4735831905e617dc19081ec8be7051ca65431980be0c6418dc2c5233d0c6600e80150052008c291805f21a6081c87381ff215a)) (q (ReplayFast.packedGroup 6 0x1fc0158e691cd61fc43fb8879102a0f64a5c83af0b8e436c1e882890832111c23c44b1882602247cd800100ee008c05c86c103a6439c10e85e907ba21ec3f984b105c3001c81f80ef1fd605a41708f208963057c003903f01de3fac07380fe882702247cd8023000201dc05c827100be084c10d90ad21ce069440f4089800e40fc024815f01de3fac01a805f01ce022400783d910f621e43f987cb017e030c83990df01fe06ce003903f01de3fac0b68522811301240af8007207e03bc7f58035000201dc02f802301120f741ec85e9075e439c86d8215043642b486981b3240a1f5c3fb8817049e14240dbc1691e4106ce00080770046030c05e81b28113001c81f80890092057c0778feb006a000403b805f01ce008c43d88790f8a1f2c1d780c3017a436c0d9d0df29ea3c820afc007207e03bc0af4007800e547a058d4dd07c9021604281b2800f001c27990e509ea437423980b0800f06dc003426f8c721a548a641b78326065413741b3817a0272003c18720e6437c0038127036d001e252802b03663fac07880f3048e061c83980450216000403b805f01ce008c0c980071f36437405c887105162004295810e836700d4022800100be039c0d984a5082648143ff83f90fe6439c10a821b09610b860008077004639a4735816d23020b84871450985ae4e7411b91808963434c85682d7020106ce7348e6b100206cc209c0e7021e00d4022800100ee017c0118193000e3e6c86e80b907d6175c08583dd0516430c48985e90436439a1e2c441014d000e00e80150286102c04040018006000483980ef030e40fa164c4010101091e1f383f907d6439c86e8e691cd60fc41fb90db05924382000c003027e000412382ee8593135c2848712848f03bc81f80d30163064c7cd4001aa3e000c077903f0002001c86e4097a40a22844024007832a064c93b4001800603bc81f812907ce001c86f80e7005213d412390db0812439c04b8001016221e43fe810f060212c41ee40b181de40fc09483e70161025e001800721be091c86d840921ce03bc81f84f502520f9c04b889b0ef1091e077903f09ea0f9c1d785f7007203bc81f81290163011402f8e691cd6091a003c003027e03bc81f801d002a02c4070951d21c2020486d812907ce10341ff90e721ba13d41d7809710da001a04bc00301de40fc073802910f21ff41ed810f060212c2003c00300520f0c2e385c9215a04140e6400380be039c011801d002a3fac01a809721ce057c00690e107f6104c16483c50272000c86f80e12a3a020486d83ff21ba0124983949b084e05a4a884003878a0b24209809721ce003487083fb02be3fac01a805f01ce008c0148e691cd6000c2ec816902da01e479090e32a2a4fac19284271f36436c02192050faa1fdc437850f0201000e20983c502720b2404b90e7001a43841fd815f1fd6017c0738023003a0054a4d80ff0092010c00180070fee43747cd87e710e6034c04083fd21b6542ca8c43c58592025c873800d21c20fec0af8feb00be41cc0b094d685930b2486e80bb0826025c873800d21c20fec0af8feb01ce007400a83c50102176409d813921a641cc3b580cd017e1fbc86f8f9b09e211a487243c59cd239ac1e281b321bd20163b28530878b0b2486e8413012e439c00690e107f6057c7f5805f004600a420290db075e0f1479094c710f220141ed85e90962430c180831721a61daca1d4805801a438416490dd09e243942348f9b017e168483943c5817a4ed47cd87f110f211a41ec84f121c90b26209815f1fd6039c7348e6b078a03fc9da85d91e424fac1ff82c8897b030c86f43c58176104c04b90e7001a43841fd815f003a00543fd88a5078a436c1fe80810276434c243c76b0a610f1604b90e7001a43841fd8feb078a41cc25e93f8878b1fec45287f710e621f420980bb012e439c00690e107f6057c011813905de0ffc86f80c91e4249aca8b83c50c2e121a209c09721ce003487083fb02be3fac02f80e7207e0114209949b100a13cc27a90e507664372402c3fb0eca1fbe07f926f0a59175e44080608a570e8448944b18bce17a4a864413a07e011404b90e7001a43841fd815f1fd600d402f80e70052104c86e84f502c241cc29590db096202ec06c80d30f521f2c7908f9b0fde21e43fe80b307ba043c13885e9060253fa295c00d21c213d404b90e707f6057c7f583af235e42b42e483c310de22743bc44b19fd6008c25890df29ea3c840c185238b4e438a258c09721ce0034870815f1fd60fec02f84b08a1f0f1416885c70b92073485644b1808a00d43ed84a59cd239ac0d9c0c9036510e62cd90e2882740fc022809721ce003487083fb02be3fac01a805f0046104c3ec888f032a4394231847321be3e6c0c490730b36438c0c18f212a2e1222209d4f10767118c23982c9a1be030c7cd428781ba523a137d0e508d23e6a129c0872a15091e3e593e30367030c8d0415fa3263faa058c40b04a5025e7f5801d02be025c095812f20e611148704097aa3e02c40af8877012e3fac02f80e7002a03fc3f887f7103221cc123826f084e06cc86d83f3296a12041e283c121ba171c0078403230e475431f90c30bce0774a5e8139028a244a137cfeb012e21dc0af9469048f017c07380bb01ba534486f41b381ce03fc3fd88a510ee017c00e844921be) (q (ReplayFast.packedGroup 6 0x1bd49fe53e181220d7a9efc913023a04dc17c53db8cfe1c742e6449f8946127a9e5c6b30b1211fa9e3c691278b08b41334f6383b23d8c9cb53bd8436190a9ddc6810b7206d4110836f11a2208c8a4521f83b2487c2c3c60d11a512ee25d8586a76f0a4c110941504954ed604c836f1e1d4ea633b860b295e4e5a9d3d029274320ac482523d894e48f29cec74903b2487c9cbc60b11a54e5615c836328094db6390885d10b649fc41f85cd0ece0b6a27cc5b909f11f2e10c87caa6c304aca6b535b826a535299ac13528754c7e31a93f2a63717049ca4f838b763e0a6acc5bb1ab14c1e0fd94c0a5cb131c9fa52cd825a4f9a326c78b0c9949de3c59360a4c3014493048498f162122939c6592949494e09293e0a35b03bc8d6523b8e924fc291cd2e5259923d632c88f48f8b04a43e2448787f6121a289c4050a2510e6026843885c30cec170424f825a093a91ac1f529414896099945ea3631a44a2a51af82564f7a0edc1fb03b5468e0ff93eea343103c9ed519384364f1a1adc57d06b5239e06788e689c30854270452f842a14ba261c40d098545c610a93baa2b704149d4514d8426538218ac1370629438610d950ea1bf1024a6950dd83ea4e72861c16329253f8634594189cd71d749cb40b3817a02ca657c21122b5328606193a696df033c7f0491382764e8246bc74111ad09f6105827c91b71a845b748a181a2525a440c08b299921fe10493fe8e671ccc98f487b8cb648e243cc03f234512c60c6818f1f490b1616284b090ef0a6c9b648738e9a4772438c75d0c0d21b610b9224903f08440e44819881a1b5c400c2190c851fbe06e80ac8faf1cc42f147cba4361902270c4092a41133e26784e10e251f1627a80ed021d1de636080b88bfb50e429445f78e4a177a2ecc65d08fd175e360847c8a5f176c0e6452d826a1f62243c135090d14ae33386710905148e36182968a3302148d8819e8a2f195c33382668a27010406e8449010200841e8450f843245c2284c0e304321b5c15944c38dae46ea25ec0dd29e912c6161802e894b00b40e544478d6610643478672887304e491d43d985760c2c91a921487830fc4218851907810ece3cb931a84f709ec18cc0d511ed0b8615f941c848f1c8c2bd422ba6120adc99a41e18df61c0c3c041df8a3a1d4446d851a836716ec35188d082bf0b041bc91548113022422941118272044408c84c30aa9044609c94bb0ab502c634782190dae482422940898d3a460422a405f8e061bec3be400f836a42b2006c1232779001e09d8313022d0006a8f8089001a057c003903f01de3fac000807b00be039c00790dd09e2439405880ff0ff2214ca7683010682434c19b93e70eca0b5c8738215215902c6003903f01de3fac0b0816d087241ca007c00d09de057c003903f01de3fac01a800100fe017c073802b07ca1ae400780b11f36010ca4d920502c20b843fb90730bfa42b2058c00f0002057c003903f01de3fac02f80e7096203fca4d87fb008e22948618531041a083c869876b21cd003e000807f0056003427783e50bce057c003903f01de3fac03d807700be039c011800f21be030c7cd811d096202e418081e101fe09c486187f11032077a007c4651f360ecc0cb90e4801b057c003903f01de3fac00080e70112003c87382150436003485690d321c20b5c08087fb114a02a63b4852c801f003c86d80a9001a4384044815f000e40fc0778feb01ce52fa054c007207e03bc7f5800100ee008c0b6816921c60c94790400f800e40fc07783bd015202c4a5b800e8163001c81f800d21c203bc7f5808902be00d4000805f01ce084c10490d321861dac0238110801f001c81f8e6b001e437407a8e690152144c00690e101de3fac00090ad0b9202c410690d305ea1dac16b8731195d02c6003903f001a43840778feb0112057c01a805f01ce430c02380b102231fbc2968161096222848398f9b240a06cc25e40b1801a1d9487040a9801a001c81f80ef077a182400790dd01ee000403f802b0152044405881b98dea13a2088c00d21c2001c81f80ef1fd60004106820921a642b417a876b05ae3282054c02b000201fc00790dd000e40fc7348e6b29c61c9c9f640898112439c1fd951e811300ac003903f01ee03d412390df00b6057c0778feb000201dc02f80e70046083c10a821b218642b486982d7001a438408087f70fce20549ce94b9046e532ca6183f31e42436c22480a8801f0c640af8007207e03bc7f5800100ee008c04490c30412003c0b0816d02d241cc8718f210a2e08ac86d811121bd003e003903f01de3fac0af80010112430c10490ad041a434c1278007207e03bc7f5805f02be1fdc3fc8853102a1fc443c80010112430c10690d3041242b416b820f21ce0f741ec800f0372104e30683388113057c003903f01de3fac000807b00ee017c073802301123e6c05c82710826434c22384b1094a42b410a90e70bd20f7443d887f10f21fcc40e889b01fa077c1968301023a141c29790e0894b02247cd80490962111c23490df0826434c0af8007207e03bc7f5805f01ce0b5c07e87f7094a21c2258c007207e03bc7f58e691cd605a49f58f20888f104c869815f000e40fc0778feb0002039c2588215215a0b5c0808001096208548568007207e03bc7f5841321a60b5c0448f9b00ee008c05c86c107a6) (ReplayFast.packedGroup 6 0x572e47c913d2725572631586e0847308e421e55c78d7a11e2ae2c4792b8710041f255c1883e16542aa4d01855654d25d6cbad02a23402adfc58d06290f3e39883cf08aa4c4424f4d01a2de3402a83c40d2a0d56f62a0934aab77182498c51b98e621d4429b91b8a44712cc91155b988fe1074a4e543384ae50caadbc11d022e1d449f655b5880e010402580d510d953ae2b594eaab6702ac056941d2736008c03a81091fdd45b604c868922d908d6055823506bd56c6011807502110b6e99e8371036a0b6c47f538f8ac64e3aaa8c6b504520a6caa85571aae209aaaa8d551051921663478858ab5f139425b83d0a363105446742a7854e46c2a96c70f2a594f2e24c93caaaff1634abf551f8d16547a98cc6832631464e20791928d1b1a349bb514d83564532ad6d1870102012c23d422b8e3e08aa955c683263206d495555ab8c1a3622ad4d5a1249a5522182c2bb060a5682aaac58b0ade569c3d095550dea1994a0755a78b16195c32e940f0e061552ac0c3ad0dbe0d2cac055a58cca1552aaec82d04f1546634786d901621b7aa03c6f3060d4fde343955c8e5f128435893f08d3308441d6444d8d321132349c72f280d12f63499518845f0aac1c08733038e4fdc28b8829045e12f49f855a38c3a17823e9c7d3229111361c1844caa9b0764aa68586ab430aec95d559f8b1e478a292c75b0a490ed61da83d0a86f1cc4a1b559d8d6611f2a8fc6af2a3d2eee342867f177550863049420a6a71acc9a9558f8e6a138c27383cb2b1d566e27384eb2b3314fc1e855978b121572acac71905760cb40da939506c60b6c42d46c18f221b02ac9c40709d5468624c85b3075a4abc370865d234156460868d50a34347ac10d91a0ab1f041c040558d8b064a32ac0c34d247954fea9f916f2b01562e155956aab0b1a44ac255898afa4a32ac2c2ab04ca145cac255878e5a483aa9fd53f299d561613393b127e1560e2c28d50ab031ed4a5f553f8f6a54fc8b794beaaff12ccabec533284d54fe1c2916f07061ee4a0d957d0aee325498286752a7e30ec0a98b62aa7f1ee4a9f8d6502a62f7aabecb8d02a6329a292c3e30a4955ee359942eaaf31ee46bb55778f7230eaabac65d0cca1b6aab9c7b9196955c6a7b828caadf01dc03a8356a5fb182497e51b3a3660eb2ab6c4a10dc1180e3578602aad71a4495753c18b764f044695569a43a234aab3c2a1072d50961169424aacb0dbcab1c221052652ba9c5c32d27154fd6112836901320a4c90a87d327e94dae11292188d831b049b5424984420a4c1245561a2d22362aaad5550f4151562ca841f28aa548a176c2ed0759557e34886daa433486490a555d86d64cdc90cd2190f3d54ee357953a85b720fc16d555b842e4692aacc0750565555e020803b08b5555637d8554a363084c28b91b0860b076442d925b0609193e47f88f924ae229c3275553a7da047aaa8d4f704d1553e39f81d911a61d9c182553b8d1654eaaa6d1d104f1552e10781eeaa930764a6e55478542232aaa2c2ab11954aa643c8326a05319dc1499319255240a216fc2b905bd550e0da931925460b7a8fcc2a123f122662c28898aa831a0ca9fc2b906c64e540da936ca82f1ce43c585b90c2e505a3d3c68d0f4d54f68b488b8aa77187436d55398cce09aaa9bc69104d154d6348826aaa6719dc467553181d64b32a97c20b056554b637c85bf10f20bda1c3c72f0d360e1c3d1552b8fde507436f55298d1a1e82328d14b0ca244faa93c03f007a0bf2a92c3e30eb61ae498751df8b761aac0ec91deaa23124ca88951ca31b0a3c46546bf8f261afc8c655238b2a4012a90c6f90f45547e30e86dcaa3b1a3c24994b4a6d71a6c9bf936aaa33010401f85e4aa2f034c47b50839dfa42142199082a2b31284347856d083611622efc68b0dba45642ef5511910211f2a87d4d90155194632886f1242954360ae814f17b553fe8038084a9fb05a478154fb8d8211fa9c4c2b70e964e22a7ac3f3271953c699d8beca9df312c3058c4c8bff1d3c2ff54ed83263ed2a71c04f00a2181aa70c1d91175069e0d381eaa9bb1a8c309873b0bd9531e2dd94c6a9af01d4a3454d5883e541295ec02b005a4af29b7c8c911a51ca6394936ea99b106ca6654d38d06172aa68c1632965533624885891e631b0423c4f2f9e6210c479754cb80fa01ec32154c78e8e495aa61c6b70eaa18029f2c7d927c93e3e8518f8f03324092260c4190981530601f803b04c952fe0a794bd82ba2f62a5dc491296b106422c5105a20a10cc79954af81321a2412554a5a0f206548094f89a03e06647c454a19f02405c0cc908aa92f3e2c8108199213d4206840904f03223daa840c18f031a3eaa258c4b1210240540cc8f7e896312c482481911ed1524e84081952029523e11682c106fe0d7aa2fc61317d536760c88f668983124423f4233846613041af4d939b3a361c3068d929b2f185c6cb54558e061572a1dd07f02c63ccaa1cd4d9014d507606d80aca82b195c33284529fdf50547f74fa99f5242240c6904ca833018444a8488a82b05b40b38fc89fdf41dc0b08feea80b182c6cd53038cce19ac3389302a7ff04f408c53fd8c2636129fcc099276d4576988864122b94fd633e824aa7e7179498881c8a6174c2c48553f185564fbe34886dea7cf089415d81d9060a09d48de884aa7c7))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc2e286f9070257cc8da82faa8e70e2ca24cc99029e2e4a8cdd19b073651249bf919b0706303cb0d8e7b05260e4462d5449a3360444b0d8cbd0702315cb1c811117f258d438786f90752095c9428e3d05f6368ca2484d528c1466eb1a94ab02221c3c37c9521169a32f417c82f72c760704a39919b055204dc0408315250a368c29c9460a8e704443358b4d2c6a52ac380870f0cb217042e28e7b04d60e440f58c8b064e51ccb1ec0ef01164762b1dc6f92c6a1c3c17b81112c3616fc2e28c5703960844b1cc3911cf60a4c64555218cb25482b1ac1112c3616fc32c85c10df20d1419d863927fa58d465e87a326fe303ca368e530df20e94a238e7b047a372c2bd87eeac6b0e64b1a563796d206d45f256358b8216fc1a286392c364ff419d946d1ca6044432c86f92c621e8cb19cd8f036a315ab18c66b0cb20e7c13351f78f76346a42ac5bf0b8221528dad4c50b8216fc31c937106290cce94293fc82230ccc0888b478e02574242accb10c1632ca088c1112c3619a438685bf0b8218e49fe8ebd168e1eec42a8e3d0b4a167c76185550aca35f242ad3fd10a92d1e3cc960f2c350cce08887992c3616fc2e083450c724ff475e960f27fa0ccc71e88558b82170c29f853307ca198433494490b2e168c23c4333875616a4a234111ac3616fc2e08527236a0ccc0888341068a0cec1a18639168e16fc2e1885500f2068c1e8857528992156334870d10aa381426f92ed1d86156c17785670aca0f2c69a4b478f32583a42ac16b02c23a641d38e3c8223149c38086f90f0204441998527236a586c38685bf0b8217142e186f90c7247dc27388550aea2d1c0e651f7a8de4ecc70f839123c201dc03d8109004602e40c98dec90ab1e64a2995fe8223149c9b983330a4e1c3438785bf0b8a170c37c885502220bec17c84e7070215d40e58b4780fe0f4242ac5c10b7e18e48da961b0b8a1be49d9839104fa51840f58c891cf6082414982e118a904462e085bf0c72149c8da833309be3b0c3cc961b0cd25184b0794490aca38f46be91f702210cceb0d87bb168e0cec1688527236a0c04b188ea51d120fcc09a833310aa22942985631968e149c2df85c126e618e28dbc7810c712d1e29391b5236e2d1aa62d3b3072258c28dbc5270e021c3438785bf0df251b417f832728de13a28dad61b0df218248db93fc968f522c29383010e0216fc2e086f92c661e0431c8e891ca651840ff8b471d4a04d41f994c5236958ce3cc961b0e1a1be41a287bb2c1e138c2b5838b1afa054c68d5471a8e23b0ab18c20f23c158be2df85c12c5b01e403b863ca7fb17049fe54ef8b7e1704a7753fda7fa185cb15c60b1b314ff62df85c127fa36328cdc66b0cb217042e2919a84af16fc2e282572c5308440e55627836a31428cdd19b2765589672885c91d4146be20384e6801300248d756238b022daab10c5c10b7e18e438086f9075a587e3c0840f24e14a0e1019282ac3b51849ac561b8716345c0a78bf2ac33061c70f53639d321e8c9b18da0a8e751cc73148718d720f8c43850bb85aa0b5c85d5029844240a2b0bc6df2c2b1034afd52f1896614cc39692f0ac2732ec658860d1965584632f86670db5583e5fb87bb17f157fe65e87bb1975489e3da87b726b120b62059226904b209441645d98cae176296dc97906de285a906c37106ea24ea535c6350c6e020244cc04b00a22264906854114e211ec95a85a314d61ee453f86bd2306120c37a92daa41b29dc44c96110f76295c5354d75892211ea52bc04b00a24ad220fc41f2bfd295635980510096106490646b78d6e1d54a714899913216742c4859114ba29fc2a08a7114aa1accb074a5580a2012c23e8d750cba295464a856114ed22662cf85970b3a014402585270b1a16242c88a5714ba29fc2568899175a1ae4a71847d0e9e19745388c950f6a29dab08c54114e1583e3dc8a6a91331d1c2be804b009a164453f88d50d524a34486889711315836200840b08f117fe31085fea27f1a1c89f54f3807e53cab05c20d03d158262488454ac0f1a749055557814e02b434894d8a68f03bc9a342c980a20b226cfc6710cbe555a6bac419092211f2689d16f1aea367c0ae8d129b3f0e3c6cf5359a2de4d6294fc6ab253d58161c194ceac070df4a6756018d0e0dd43cf55ff8d7a120a9acd3591ae953ee20c94faabfb0ffc1f2553385721c7c90c46f18e86161494646ef821a0f62376c74125191b9e0f388708c931d2418246478b7254ca21fc6ef0dce1bb43788646887710fc324843aabf717042df863eabf3240493f9318a53f56840ec929f04e957de10d8356abeb1cd443f81e9041a0bdaaf9c215039557c62b386852611575e1c292ce8c0f1cd401f803d05f5180630395d70c0157be1b58b68abdb1abc98748778d2221daaf5c379072d57a63388452a39f46f48e755e7871a31eaaf2c6b308f1578e1c686a0abc354fc68a4c5fa2e64e4c62f55df873e1b82901c131033e480c19853cb883e4f2a329c57d22e515762ae859b0ab508e63298238a27f088489f55dd8a4a0f8c8f58e6b022a47a2ac0c69105560e04ac055db8c7e1b82428c81510a121ae3c782bb021a1d2c43555d98b024b1aaebc403042a190aa16c6b928595756358940e9b0f1ee46c355d38c26182c6c555d18a82573e3938780ab9b166c2d385a525d5) (ReplayFast.packedGroup 6 0x31441af81110b7e17141bc837b073a073c71f96371c4605846f993471b13061c7054c5198a223bc2df85c10b8a07646c2947706f20dec1ce8cb317da073c62681b51c86388413981631baa22046d84c5191de19ac387839b06bd2d1e70783031cb123be0888271072d22de1b68bec90ab39f474c87692c7e103c7484513873e0e6491488551d321be432c87a31b32149c19481110cc219ac2df85c10db639ec5a3834f0696314413381af0a2636246d093590e3a4f6c45b88ef19ce36443b645138cb219ac133948104d60d2c0a4870d0b7e1be4a2385a30a2613aa628c5bf0b8a072c729823b2cae31425a3d22910aa39ec1cc8e990222591473186f90cb21e8c33585bf0b8251b47298267047658cc6268c17071a0764600485587320444b2292290cc219ac2df86590b8221545a3839f0db656ac6ca8ce7069e0764a368e3f04ce589a936c7490d564f9a5a3c39f10aa1be432c83990f4648a4330866b0b7e171436d95ab2ae2321c1a9834f071a073465b8d1704ce0d9cb138e4690ab1be432c83990f4636640a4866b0b7e171436193fd168e0d4c1a781cd26c64a441c6885504ce49b43638e6890ab21542e285bf039a1be432c87a3168e0a6414f94ef24da391c36281b51d1e102c5895363a7fa0d3c42a85c50b7e0d4c0e686f90cb20e643d18b47073e19ac32c826729de4d8c1b88e68aae32d1c6d05363852653ba948c5bf0b823214643860b190136661cc936324521be4380877d252256ac08896451cc619642e087a32ae236643dd8d9b19da07646454d999b3233ac0ec8c88aae348a474c81112c8a0e340de96310aea55c4b2bcc550f76315aab8c6610cd6196414c9570ac6348a474c870d0df2139c76194810f3a58c462b5363a4521be4380877d252256ac08896451cc619642e08d9519ce0764643838d1a2e0e649b1565582ea372ab29d60f17e54a469149290aca31504422564f8c163a62b24d6491c5d56ae9fe85bf0b824d64ad58d94ac9b085c334870d0cb21be422c84e701b646929d2d3a507f60fe475853a5a74a3af2b25c3ef07da3af2a2cc5bf0b865162b24ce230bd238f2b23c3f507f63a7ab22c5c10b8a50d25a3c5bf0b822d1a199c3331c7951a6976857528d148a61cc9228a493196464a5229873e48a41a7945b0b7e170492492f3081a19ac32c86f90f46099ca3b96451cd23a3c72386cb2c4f3624b138cb6ac8b16fcb19926d1c9a390c3658da0a8ef19ac387835ea49348a432c86f92c3651dc924835505624724b2252498cc219a492454778b7e17042069476ac8b1e8c98f40df84361c042df85c10df24bcc06f9466a45317042df8639043658543308659245106f60de8d1d06ea2ed20dec36b06d22fe2088c1bd28360442b21c82b049954f698c953d272958deb1b8b92ac83103cb1f540582c65012b1fc2192bf558a62df85c52c5158ee7268db10866392299acdbd086a3a720ded335037a086c08886610cb20d14b0a9229873e1b7a8e4c6610cb20e9436f41bda66a04440de86610cb248a20ded335037a0444335870f0b7e3a64b1d946d1ca60d7c8e49633a4da58cc65e526dac7e49b28e4c66b0cb24722b1fc37106d63262b1dc33b266958e62df85c10436102431f5635a53626faa62cdad1c4a08f4710540582d237ba99ad33507464cd4a0281110cc21c3438785bf0cb2170c37c839d0dbe1b6c17b94c528de169c42c959aa66b044499a839b2c371964957561783fe080c721547389324fc2a33c6610cb21b7a99ad405295606f4088870d0e1e16fc37c82f707160eb48cd82af05560a8415893351896315c4df8c0f1802308c33f94a9044a0d9c09b95331d32486c2af9209081e138a99ac111075a466c1c5940529560c04a3394a9007a0c5409b84ef24360f9c29a933506e20d8c68e53359c8e39f474881ff0ed24cd2a33c6f9280a1c3c17b81bd02220c0465e8c9906d63a647238e291cfa1b5c0ff8e8f019a053c9015405822216fc2e2940504220aac0e55405a80a0444330865922a60854b0b5405a80a044438086f90efe00fca5587010cc216fc32c85c50df218d431b95f3055a1b7c0408a072335501601f94ab02221be4a26940501c2051c5359284a89b1c0437c8780a80b04442df85c50df24a14a2d86d72be649d61c083ac852f080c0658296837b1c0437c8609280a1dfc0de490788920f42285c5c10b86142c1f241bd8c12044433086590db616fc0de8d8d162250143049275022106f6a028609022217040de944d120e366493ad46728c1241ea02944d120e1834088870f0b7e17042e286f9055e0aac0e5927507160e6c68d82f706d64a74b095467a33604f4a5586610cb2486c20586d8a89b182408891538cc2196436d41bd965618345a240a3a3b219642e181bd0146454aa02c60902224a46330865925214ece1b8929ca4eb31543068c4c848701042df85c3080a090c1a351b58aea0f42483c60902221c0433085bf0cb2170437c8d8f169e2d346cd860d1b461b6436d89070efe48fc0719274a33717042e2827d27650ccea338e2082231be4b0d81110c120cca5a3d4051b1d044632c8c9502222d1cb1a961b0df20e2c68e919b073a0e6c94294471b4651845fc85a32899466e0888b4723363a641b28bf8968f58d42e085bf168e18e28cdd19b28e658d438786f92c7246d417c56398e1e)) (q (ReplayFast.packedGroup 6 0x1e405d80d301ae38b474e812b0faa308e1fb94891d3e1deca6f4c17819e1b2c14a4a7da8ea0a523ffc3130ffd21562df85c500b207d40fb8e491cda095c6578a7d1b791ffe1808e5b008e1ffc01a8e11024603a4087839f1cda07dc60b8ea310aa0e846ef818d1c5921561d08e2d01961f542348e9d08e6215260bc4ef0b82170c27984fb1d3e570c74d4c01808e07ec3ea4b47808e011472d83171c2129f674581811012067c1d58e2c91df0e8c716485587d63a6a3e3c281011602ec05c460f87ce591c1f785cd8a163a6a2dbc70f0df2095c17c93ae8a27022ca1540a58116029220bd2611d350ec605f80cb1bb1089e9138d871b1506ce107961483631834305935882971b1c9ac4111829604060c381891b9d004600887010a265742008c1b1022216fc0088ce10a261984335870f0cb21be40d987a319da040436d86df2c2a085413382f7182e4ecc64641b3822200446758227020206cc67642278cb206c495741b3822216fc0088ce126fe0e0c1be8c17191a550466341b180220e6c0888a4d149e144c380870f0b7e171437c81b30efe1e040d882190c6a0aac15880810396050c17b94a9191906ce08886f90cb21e8c67685c119c616fc67085130e1e1714675860d10aa040415582af182e072c1b882f7191904060888ceb0f76339a008c011073604020d8c7010b7e170437c961f0efd05362e085c5041607b2082c6071439004633586610c1e04040888011051a0e745a381bd1bda062471e401182020414307801103620e341ce81b3029a0414080851302221c3c2df86f90712220417d9347044e2ed45f28b692a1a1c749fb855f2425089e0a78c23298a061c0b18daa83670404307838d002206ca0d8c38d073a2d1c0d881b3870251220d8c5130e0219842df86590b8a1be40e795f305e21dfc36d8e3d11023814b2a9652829b183c082838d1a3a053c5fc414b9c0e064c6e840119802183c082851302221c04330866b0df2004414681bd071a454c68e877f23ee345a008c101020a183c60088ef05a20d8433585b70b7e19642e0838d168e34745d68a7d14f234445da83890f121c7c3a4867f046e05440a6814b1a12484c2af879f0456240447c927f0b9a172c0d781b1076209a43e3801129ee089c21388cb082e06cc68b4c018a26183c080814f06b20b4408281110e020e2460095d12ca5300633086590db62164a2d81bd2aa12e061969358968f144c38086590df21824943877f2b55183e08081110c1e0dec1cb4a1f84464862307ca1f0b82171408881f111de144c38085bf0df22d1c62d860f1c8a38fc196830319121e04704813d0a7604725a3c101022257aa50fc8ef1802041464585bf190219fc38e810106c217140e7837918da2e0415d82232432157c2b2921318f9041608083830209183e64081b518010416307851302020e7471385bf26fe17140e78a1f07360df415b88ef0b8204143b18b470c7256ac7444b478a26391473281fd01961e64361829510761ef645a87bc943f04041be94488c1f04041be810128920adc196810586c20e6c1ce85c526fe16fc0e781110cc219ac1cb81050c1206f414688810c1e46240a78b688c1f16fca62860f1a222ed43908683036a550c45bc1751b61183e2df953d029e2f920dec5c10b8a083c0f641058a261c042df86590df21dfc9438d1b1b1a3154ad5953c82031be432c88ef116e04143d194770a26044438786f918a2383c080934705f104060de8c511c1e044462d8c99190a39a408080cb1c524e648a78b468203144c73e81bd18b631447078c851cd2080c2df8cb10e021be40808837052a1b0c3058e990d9657fcb108e8f0b521e02080c5131cfa316c6428e69040604449a38df9025a287c50d85bf109e1fd430787d906723a641f387632bf6040403d80e7022d32162df8cb10a260e8c15096212c9e32da307ca1b1962183c3ec4c51837a144c73e81110e021c3c2df85c10b8a1be41818e5903da45fc10782f71d321dfcb0941bd8a2604442e085c5037a39640f681f1051645fc03d8ddd29524bfc0c98e0e837b144c73e832d05a204442df85c50606383c0de811700f604dc0e69490837b0b442898e7d0e0216fc2e085c50b861be4077949128b6073474c807f0bd23a341f2850b229e1e0c6be815d1a35041608288ef2a4206f41c689ef197a32641b68b92968f057465649ef93de0dcc1b28d1c93df2fe41b38bb4837b322c62d83731701041647785130e1e1be417b89ef0df219640828b47037a0db41b487a318ad06f60de8c0106ea581464541bd8df219641c68c230f4606f25a3cb47176a0e345c04c4d9c16387c2f48e12968f0414af786f90cb21e8c5fc41058222170437c85130e1e0bdc8bf82f90c0e198433586590b8a170c9bf81c1168e09ac1af8c4d051a022c082802e989b322c636836d17012d1e9bf85130e021be414c82ab0552322c64387bb1912298c3c049ef822217048bf86610cd616fc2e28069009627bc0e58299051922de2e095211b3623bc642851302221c3c37c88b71cfa314462682f92a5a4d1c5a34c4d8b8231342df8d850b8a073c94e8cb298a317042898e7d0e1e0e345d681110cd616fc32c85c50df20a64133917f1cb20c0c707934705f207340ae807b1ae6453c08e48b78b820e3445b8bac91df17042e2811104e207c4335870f11de) (q (ReplayFast.packedGroup 6 0xc5cb224c85881246d2640c36b0f3d316e38685bf0b861be48d783d098ab1b7c31c4c51a44e00425c5c4f50fb524e6020870d0b7e170c03e807b00ce01d40a3893907a12d1e8bc858d08fd29f605786610cd211f249cd58f1271214e38086610b7e19642e0840910aa46a442949398e1a1be41e584e7027e0bbc08448ef89e6036438086f9089e3acc0b9816d1d1e37fc26c813f12723adc20488ef0f02241a49cceb10cc218243b2942f108a4d6436383a91ce1241e33085bf0cb2170431c963f0dbd23be10d82ef29b513ce2df85c3080a241a278cead11de13c42798e1291df3aa427d8e1691cb16fc2e1840528b20f4471a8449030636b242ac7012c7e0eacae8460f9c7a38cc71887010cc2196437c860e8b9b1984334847e812b16fc2e1840509220f42003d4bb07a100160028ddf012a001c2cf81891c59001e7518005032e377a002c095000a38440038ea30b3e061c716400791ca001c32c866910aa114c75081710b9923960038ea10a9e1964334885508a61c342ad94f7266a2ee2002c8551d3a012c0028dfb012a001c750803d01de4764041808b1b7a4cd40b880c9013a1fac44a94e71d3610042854855812a16a42ce8a7d1c5902560758007800a37ec04a8e2d027e16942d38e9f1d3a0fdc42a80ef28de045c00382d1063e39fc72d876903f24d6a42ac0951c5a166c75181951c21214e31c8835a5e65742307c77d0db2105e3b28854812b02540028dfb14fa16642cb8e9d1d3e0fdc066885311ca39fc41a814129023924a45860f1c2203bca3782eb0a523a2c27781650236499c18b84168c1f214c29885290eca183c75248e59d3e3a741fb87690a612156362935890a700146fd803d113e202c0cf81631b7a061c0c48e111bbe0134b1e4095800a02546fd48118e021c343fec04d00a214823f8c04b26c9183e2e085c309de13d4a4e8e9a882f07d472d441388961fba087c659287903f628584e281d71c3437c84e2814b17042e195fc812b04cc26a8e9e800b02540029479014a39b420b8e7f0e02198432c86f901d60254002816d1d4103ae2d385a51d3a3a7c3c086df0d961da49ac40a587460254a3c8004812b105c73f80fb040607fc73685b71c91001604a8e9d082e39fc09680051c2203a40878dbd082603f43fb80eb102a033c0528e6d1cb6466c0a64413882e39fc2df85c505a20b5c16a8e491d16097c0e7410f800a38440748045012a3a7420b8e7f025a03ec01a85bf0b8a032407580fd05a20b5c72485b728b6073c7368ea5291208dc364924e81d703a40228e9d082e39fc09680350b82170c3f887f70ffa48141f3948907d63a6c1f284ef021e0c0418181bd1cb5001604a8e9d0c1e00143fb8413082e39fc09680350b7e17144088e6d10a6392407580fd05a20b5417f945b039e3a2c72d8ea5046e097c6008dbd248e026a429c0050fee105c1278e7e9023105c73f80fb0b6e093c724460f819e03344778e6c800b025474e8815000a033c06180a51cda377c72d827f841609fc8f04005806a025474e8413082e39fc096800524091736a7b8dbc800b011c72d8005082e39fc2df85cd05fe392416b89388b9b03ec38785c10df20b4417d92cd060245fa209c3e707ee0fac2e68e9e812b105c04a80fb0e1e1be417c885501d6105c73f809505a203ec38786f905f604b407e87f3101216dc73683358196067a04ac0951c5a062c0c48ea308d2377a04ac3a30c1e392407584171cfe04b404a80fd0fee1f9c73683351b7a08f404d433581f61c3437c83350fde112c27543358c1e392407584171cfe04b404a80fd0ff2214c3fb88151022170411b81bb21ba396c5c584131d4a06cc19a81bc8827105c73f812d0825183e07584171cfe04b404a80fd0ff2214c408945b1d4a1d9c19c409b810e031c04d4095882e39fc408812d01f600d4380870d0e1e1c1c2df85c50df20b5c16a8e491d1600fc2db945b11ca073c17f825f1cda3a9411b8e5b1b7a031c02393c90fca1f643d4860f1d36119404a4855873a38b2408c5bf0b8207cc10382031d4a39b436b840d0c79144e40487f3049d10e610287a8882f20447168417248e10e46de81690a260eac7364513818e144c9e44811887236f420b92470256430c408851318aa3a2a21cc43918a120d60238b472c8a396a21cc3ab1cda10e442a881181d6105c3f9816b01fa0b4416c946d1c9110e60a2883501ba00ec20b8811025e048c74f8e110816464421c8e5b042639241d38e8b047648d262ac3a51cd931467168c510312377a628ce2d106a11a453ec18b1d4520d61cf8e6d0ffe396c01a8047082e204405281f7074238b40958e9d106a1b2c2464855874e3a2a289c5bf0b8a08dc11e93ad1c91029674e85bf0b8a033c06180c91cda377c6de80a5195e144c7458e49046e48d241ac3e714f9105e20b87ff8622591220bce5b0ffe38440918855006a011c20b87d5073e20d473644179c220f9c53e841718463a941f78e9b08c6119475181991bbd308e10d877b2c29105e1f387010e1e1c1c2e086f91d3e0fb4a31841694fb16fc2e08c231d391ffe3ff839f1cd91ffe3ff8835819631423ffce5b03ee1ffc0238835006a29f462a87d494fb16fc2e083e70c1e29f47524c55825631461d08e2c8fff04ec3ff8e5b008e00d42df85c104e20e7c73681f704e6377c08b80230172) (ReplayFast.packedGroup 6 0x90c25091b681ff51fc00284051912001c2df85c307a2109c01981bd1caa376404280ff0fca090c73281f90a5a064473784631ced08360d9870d0df2139c380870f009611941218327062a11a428d41b3809e06ca0dec007026616fc2e18005080a0f4421381bd0a32375a0dec00703ee062418085bf0b86001420283d1000e1c0438780ff0486376c193946f05a2480a07fc4a1289d028e2df85c3000a148c20283d1084e1c3437c84e7066e001c330866b1b860314a8487e50fd2213c41c820d191239cc0de8de501fe028c02787ad126609cc73040ff831a03fa0dec523000a1014106870d0df2139c2df85c307a2109c19b8dc3000e0314a8487e910721f94427804b014606f2136c21b241106f60c380ffa68e385a051c523000a10146448e73036639840fb8007066e370c062870d0df2139c02087010e1e16fc2e283010486151c193829728de03bc09b95f301fe028a0d9c1bd0366090ca26420d8e1a1be40028523080a139c2df85c307a2109c19b8dc3000e0314a84924718a200cc75e820d108a4e8c7308c011b8619ac32c85c1244a151c175948104da3a44727824116c1083629183371b8631444228ebd1d52012400380c5006616fc2e18005080a0f44213870d0df2139c020804f063e379406b827f1ce6021c102809d0fee1f94a37820d2b1d0c7e06280330b82171404287e5041a07b40c6831f1c2d08360f9820d0a8e1ea2628c00708ca118c6f281911d752e2e18881ec8a47148c00349399b6252046dc48ef82ce058470148e59d6605e46ff48558e42550a3edc3f7091248b42944523833a16d219bc005000e067427985b4848710242df85c125e6090cb1c42978b7e1704727823d0a463a1414b83370d861d8c31c45238b7e170429192f281cf001c05f85c1000a518c8bc8845102a519427980e710aa372c6e18dab1b7e36c427a82010fb5215600284f301ce001c05f85bf0b8610141e88427008217042e280850fca1f640f99269009e07b404080e3031a585c1888e0c8fcf1704002840528c645e442294650b7e170c1e884270e1a1be427384f3000e01042e2948101ce1f9c02580d7005e469404181f3042e1fdc429c0cb018a36da3fbc8150fed2116b258ea907f63aba40ac133024a385a3fbc7d5248e02743f5c1871b551f9e07394651bda37946ea8da51b9e37841fd8133040203145c5460f8092011c72e45478266052e0988e8481cf00dc0198db081bf0334a53409f806a00dc6f840959d7a52c47574007800e001438685bf0b861be404a8dd10096037c202945909e6035c1e88e351b5a109c0738e3d013e183c11b814b1c66139ca408e2702e2021c2a384868297183c71e80410e02198433586590df21364a228e270efe16dc3b38e250db6052a307ce3d0e0219842df86590b8a1be40e596290426389436d8e270efe1b1c3fa409f81be039c71e840501ae13cc380870f0df2388430784d91bde239404f94c52b6a389c3bf944105f61d9c5c7409f89b237bc2df85c307a2109c6d680410fd61fdc3f388150142027c063800b1c4a468cada8e268fd737bc025866b0cb21704006824f1c0e389c285813d288a4644b248b608c1f037c0738e3d0b7e170c20283d109e636b4a2c8e35108a12840b894508a8f4f3444e40e789e636b42df85c3080a0f4421394591c6a322471280c701ce05c49e487eb116615a42a784691c71105e10d91a481ff0bc4a2d40e78b7e171411b95f32989037e02580410cd216fc32c85c10b8a170c718841701fe102448380df07a2467429b85470ef6136426891791c4e37bc22c8e2f232e04b4068808b00924c7c040802f24e207cc0738e25019e526a07fc4171c62012c02087010cc219a432c85c50b861be471e860f0db21b1426c840709a237bc62d845901a2022c01780e701fe3894ada8e270efe1fd63b3935881ff109c7188e3d07f21704067848f111e1fd407f800d024204b470380811c4e142c106964917cd105e42984170c1d214e06f841789b213446f7816d1c69037e2df85c308120f4421389070ec64674718804b0e02198432c85c10df238cc3c083f725e61b0c36f80d52c9a4c7c22781211b5a14c4064922e812b001406f8095082e1984002859b0cd216fc2e18ce6906b16fc2e18c84882f314433086590b56105c663840910aa241c8d48834882f16ac49c86610cd2012c069841729ee214c04588812a3202e414c884511de32c49ac83a128c132c63629446882f196433086690b7e170c22c83d10812211436c8cb102e237046e184171b9532c632c86610db221147598ec3082e3ae206fc00501be31462d486610cd217042cf853322f211e206fc00518a2170c2df80df081232c206fc5bf0b8610241e880410e02170437c89070f024bcc52a80de98a300143308659108a025436c8ceb2492166ca288ec318a251841d583a7288e3a643ce8bf098a32fd42c88c5099d7198433485bf0b8616ac673c47919c70ff48da4095812a0012670d3590f6e357a658ccb107a1331e6f686590cc21b644228de5082e378a5a3c76526b120d638085bf0b8220d4b284a7daa7e25d2003c0050b7e19642e18a7d080a5164279800694fb02bc00286610cd217045a38a7c99671964a5d4cb18e0216fc2e086f9094216a4646c63925e61e02644c5bf0b823222296c3ed0a59322636b9270990f)))) (q (q (ReplayFast.packedGroup 6 0x3fe051809700ba01640f98083000e16fc2e28e0501fe51b40e582d105d208dc74c817702ea4ee46e5417581463814003800b0106025c00280ff28da0ba474c81770b7e17142e1844f195e0f44a3d83fd2c8a462c18b809481ff1ffc93440b39d7a08047274097800a002c26f80971c02001ca4f8083016606cc002800b28b23ac406693a501cd025e0418005001651649d280b301fe001c0ba842703da0a5c0d98133065206f404b429780160014a2c93a5010602cc0ba842709be07b40d98007026653dc0738243831237320f6c00528b2001c06f94f7290905d6005800528b24e9407f80b302e906f601a8037006624e46d341b38c1e321ca324175800e04cc0ba81b30912223c44f88048367001c099800528b23a9c02480e709be37fa0bac00528b2001c05d80df290a022c19240b3800a02cc00540ff800e04cc002800b28b216fc2e085c31d6e033407f83fd22f20f4427784270fb503fe7578049000e001400594591d6e033409993a509be3814073c03502e9020e002800b28b24e9400385bf0b86151c07f80e701063adc6e580cd09be113c70283d1006a0ff40d98eae8107001400580ff01ce001c2a39459274a16fc2e184df01063a0c6dc8df7019a113c01a83d107fa3a040d9c04902eb1f543f993dc81070014005945909be020c07f80e7000e151c9d281b30016001426f9459000e05d406680df0aea53dc6e040838e021be43c186610b7e19642e08035013e38042db876b0dba020a0d9c005001603fc07387010df21e0ca2c86610b7e19642e0804303661dac5828b1f0db206c20d9cdc31bca113ca7b4175800e1f5403087f3114a121c9ee8e0081ff05d410282070402399407f8e4482eb3a2410181ff1cf6394c07fc4df0b6d039e00380c5000a002ca2c93a501ce03fc26f93611c0903fe003800502ea137c70240e78016001c00280e701fe05d426f8df681ff0014005945901ce001c06280330a8e4e940598e810092499a073c0070a8e00140059459274a039c07f84df1c0103fe00380c5006600142df85c30ed6338c26f9233009237f2073c0070e021be43c1800500165164330865902ea1b64a2840b38b7e170c67140a3800a137c005c00b000e058c0058337000e059c6e24083963606c4580400b8a460014202800b0b7e1c042e086f9191a001420285bf0b864eaa005c5bf0b860014291840507a2128c0058007014604cc2df85c3000a148c20283d1084e1be419b87010b8217140598853010607b4b2281f30f061464073946322f22114a32852c81cf1be400580830b8217140f6807b0e1a4bfc273408381661c3437c80050a46101427385bf0b860f4419b80070e02020c6db81b30a32012c3c187eb234a0d44a374083a8f6001c19b88530016028c09985bf0b860014291840507a2109c38686f909ce170401980828167002c05183370b7e17040a680e7009a0144408896512ba253c626809509ea18440598dbe81cf002c0a6870d0df20014291840509ce16fc2e183d1066e0104380834701661464aad87828167002c0a68007014604cc2df85c3000a148c20283d1084e1c3437c84e70b8200cc0628083a68e518c8bc88450c1e090a005c0050a4610142df85c307a20cdc00380410b82171407f80b30106128c18f8519018a002c13e83fb1cf5002e00280410a4610142df85c307a203fc3f08083000e028c0998337063e146401980e708ca0a5c00581bd200d039e00383370a4616fc2e18005080a0f4405180ff0082020c18f851900661f8409988450c1e1ea43ec87e50015020e07f870d0df2148c273804d003a019ca5587e72902039a005c0ff0602001c05181330b7e170c0028523080a0f4421383370082170418f8519001602748bc808328c604548ec47e18e1a1be427385bf0b8a07cc934947b290207348cd804d01c6563a005c033013a02140058ded1bae4c1c6f043478e1a16fc2e283468f5303fc00380a3026616fc2e180050a4610141e884270e1a0cdc02085c50096035c18f8519018a14b41a3c1f324d2563c0e6431f8e021be41a340b381fe001c05181330b7e170c0028523080a0f44213870d0df2139c19b80410e02032c10680b30096035c2328845063e183c2968519068f0d1c3c1431f81fe1704002852301661194422870d0df21014273820d000e032c05181330b7e170c1e88427066e0c7c28c852d0092256c4b189730c1a3aba296c03304871f643f2950881671c3437c80050a46101427380ff041a001c06580a3026616fc2e183d1084e0cdc0598297063e14640de82428a33372c1fdc4a128a10c7e38086f90ffe1e0a14bc5bf0b8610141e885c10086256c4b18ded0c16124c4b541bd87f606f46f64243806616fc3ec89090fca08dc11e808510f23752106c20503fa080c72994811d1106f6003884507f6118c0c88ec48167001c065828f01fe028c09985bf0b860014291840507a2109c19b947b28fe06cc01980b31cc6375c1fd94fe8167001c19b85230b7e170c002840507a2028c07f81b3006651fc147947b019604cc21380b31bda0fec93340b3810a09cc3f087ed016506ce3358661051e0a342df85c11b9636946d9827316ee2de430584a116f503fe00380a30e1a1be40028523080a139c2df85c307a20cdc38086610cd6170464488530366083414680ff1b6636946db82731266) (ReplayFast.packedGroup 6 0x381a02dc0050b8238cc6f28e730b42169c004827f09e23ae49d184371a41015e06380bd000e015c02d8005017e37447128e2f001209fc1d784f52c9217f41ed40bf800a0ef438686f90143169c271409f810a016406480070cc219a471880970b3611e204bc005077a03aa042c059017a03240528e151bc611cc0ca8eb480b301646df8085012d0276200853307c9025e6e481951b5502160038dad000a0ef438686f90a0a166c2714083a946001202ccdab000e36b402c84fb09ea020c6e44059800a0ebc6d580591b8202140ca8dc8810b001c6d68057000a166c6e283c10107167c6e14059800e36b42d38005077a1c3437c800b8b52138a003c0c5000e02fc6d2948508d2062c6e440078016001c3e380de8017171400385c104fa02fc00580591bca020c6f08005000e00246f685c50b7e32bc6ea85c90e02170437c8dd70bd202143be8d80810b00243b28dec80b302fc00580831bc2001400380091bda17142df8caf1baa172401d80bb0b82102c02c8dcf010a375c2f48af910da466c6ed830319bd01662058005017e002c0418de1075e001c0048ded0b8a16fc6578dd50b9200ec02d80bb009a04f443680811bb6082c6eb85e900b221d41e14059834a016c02c881d102e220c0ee94b9065a186a042c04f029a21b48cd4083817e002c2318083017e001c0058005001237b42e285bf195e37542e480a507fe118c042844b09de015c02d8059077a1c3437c850b1bca13a4294813701de042445187ef05a2205c11b81ba810b00141de870d0df203f4041cde9031e373a02ec70d09d5002e0458007017602ca004c40d1911001e06583b1019a39c4234818b1ced0016003805d025600d404f80050016134426c8c5b084e020c27988532896025c042809d1012202c0048db7087236fa04ec007000a002c26c84d1010613cca25809f10a60174095819e812f001c002800b09b2134404184f32896027c429805d0256027404b9501000e001400584d909a2512c04f885300ba04ac62d84270fe600240818db905a20b5ca2d8db0812f001c002800b09b2134404184f32896027c429805d0256316c2138096813b001c002800b09b2134404184f32896027c429805d0256316c2138c23012f372ca808009a48e1fcc004809c8107027c04b80a101f2020c75b8e7b01ce080c744408381f2027c0808083040e0814732410187f20fbc0428ea68107020c04b805d26c2001a07cc09f0142025c002800b09a2136462d800700ba04ac01a84270b8205d40bb80e707f20404299817922f251c40d9923081cf03e402483eb01cd05de04f85c10b8a07cc5c5947a81cf001c02e812b01cd040608086610cb2027c05086dd28a103e6002800b080e001c75785050a1603e20bac1010016198432c809f01421b7400284d109b2001c47294511d6d04062a0800a8143002c00280a10ef658e2050c097000a002c20385bf0b8205d431c863d0a6e07cc10a91790142020c003805d0256067c9b0880907d61fcc08040a180ba001400584d109b2001c4728e831c9a144c0504175813e519a080c05d000a002c26880071d56392c7408179049d028604b800700ba04ac002800b09a21364472819e812f027c00380cd019639c2042c00500161704042405d800a002c2e0805d010b14cc8bc405d8106001400584d109b2316c2138007013e37d40658dfd010a37fc1f58097091e22544078893107219643348459033e017414a8271031252646e64097813e001400584d90d9637d2042c007013e001400584d91bea032c2688c5b084e16fc2e284f32896369c0428e05184637dc098819f1012491c0508237047a57cc6f84085800a002c26c84d118b6025c6fb84a30109025e1f7809f000a002c26c8df5040a13cc6d38033000e1344a2580490196025a042c09f000a002c26c8df509e6369c00384d12896101c020866b0cb217040a491911be617a40428dcd009620b4a2282131be208f45b04085800a002c26c8407029201048c88df30bd2369c00384d12896027c6fa8c5b084e198433585c1015e0214139828d0fca276440d808103b6084c0d28df0813f001400584d109b2316c04f8cb281f33b140c78e1e813f036c2e285bf195e001427980830016134426c8c5b084e101c00380410e1a1c3c04f80cd01be3acc6ff8e4d0096022c13f95b527ba476472f8e830ff21fec07c82d7116604f42b480810a9e086475a8eb70a0e4f0c180811c813f001400584d9000e040412185c50b7e32bc002800b09b204046f884f31bfe027c2688c5b084e101c00380410e1a1c3c025808b04fe56d48ec8df31bee03e402381f50262142c6fe83eb27c9040606d80ff01b617142df8caf000a13cc0058407000e01040ba886d02020624003812b000a002c2038ddb1bc637546e781ff0a16378402483eb01cd0406003810b020105d6003804d020103fe04580b3850202e2051d5030205025e09892668107001400584d109b223bc003400b800a002c41a80070b7e17042e28083012e07cc05180ff1d7a02cc102820103f639cc7308caf037a59140bb81ea81ff025c04180ff0ffe16fc2e2947b195e49a207fc09701fe07ec0518083000e05d43ff8082837b51f412b88b71be105de2df85c50396095ca56887728a105d66c4805d00b207cc2df85c5190e37cc6d9926928da072c16882372a35)) (q (ReplayFast.packedGroup 6 0x10401e94b7020245043c3845b080e15d42af84ab0e2211d45658aeb154e10542bf85531162218425e89b702060dec0a98a74897b03fc94092b1142d11d607f8541008200f43c387112502078423a848889471c745b54475807a00ec1c68399074211d47208fcd007a00eca68447586ea11d2244c0ff0e4e010401e94b7072204043c5806f00da01c4039893d129a45042a0878708b6101c2ba855f09561c44381897912a62524940877d0f6e10542bf893b12d2154c15b871f0c4222ac99d8960866f00f401f8336890f15049ae447586c2040c921898c88b715dc8a0444f8e9e18843be444b93564a4c4d343518ed21d9c89c40ff86a203fc2258101071a54fc53a444b81fe1ed40804439807a0104259853309d1101e01e8041096a15ac27543db896a565a1a8c0ff0202506c2bb83512bae1ee44d54351820203fc1ed8689008200f42bb872d09d612ac27292f1052e506c07c96052c060d4456b8adf1402296c38c82b9282d0d463dc8afb157a282c4b4857f036a02641a840ff81fe0a5ca678ae506fa25c41f7c15314dd03fe1ed8101167a489c94d83a913620fec2038ac501fe0fbc2b58ae4880f2c0c38e83fd22de2b921fec57f16d50fee1ba897087df25c40a9838d14dd0f6e08083db154250c42ba8b3d257e489a1edc10107b650c42ba92bf0f721ed459743db82021ee43da8a9b28362a9a1e0c04525bd0ec60da832d1e190d1e2af84e4862f1cd43968a1682030e54080829715e2580c1d84101872a0d1c59a831702010d1e1ca8347155a0ed62ba92be868f0e541d48b11068e2bc41c683b194f6054c4bf43a9807e0104398868b0bc90d1e1ca8297169a12d4b1a803d008215ac2758735143a06d41a3897e86a300ec01f80411e2a3c4478b84310b3a3c4a1a3c03b007e159c04c8f14852f12d401e80410e5a0a5a19bc38310610c962dc9258863f06d49da4317872a010401e94b715a245043c3855f0ad615d42bb871112fe2bc45568b4d0d0a57643e7890326124a0450e42e9847e42c214bc57309d50a167e881691e0109860cb81932045095e7c681951ec1093e83182d920f9090e01e80410e6a181c100c71109d507b601e804103bb1bd438184ea83b71c4427441bda9fa3f4a0bac68b02e906ee76a81631f9903ae15a80ea836719fc343899e835b28bc500832d15c905e65238a17065a2cf20bbc0991e1904060808b4c82eb1eec59a4105813225fa081c299298104063dd8b4481ff00f4020853309c903e639584bc81df0afc19d860681d70ae408240e7808e010c829903b1eee03e407781031dee05dc073868f0d2a21e40bc902d20ba03ac07f904281d70354a9740e781f2414c073868b020203ac82a8047207605dc07c80e70d1621e481681031dee10cc4c98a91047a172482186d320b903ae023903b02ee03e4073868b10f240b40818ef720a60ffc36a86d1076a410c82e9051047a17244d040e780863ddc82980e702ea417407581ac82eb05d40bb81031dee03bc07c80431eee011c81d820f0ba61754828902d0866264c11e904301aa0aca0d6c17702063bdc4d68a9d013225aa0bac17702063bdc023903b20a621e40bc902d20ba03ac57e8a9d0b9205d41da905082ef040c77b80f9008e40ec829869d0d221a5c0bc905d02ee05d40758a9c82ef03e434b869d00863ddc82983b520a2039c8298047207603e4348869702f2417434e81031dee03ac2198a9c820703e4023903b20a605dc34e82610d221a5c816817920ba03ac0818afc82f3083c20185f90c7905de02188811eed05d61ff83fd20aa10cc82841038b92040682880fd87fa0ed207cc0431eee011c81d828b00863ddc07c80d701a23bdc06a904300ee011c81d905301fa07a40f7887f035a17ec2fc902d04d2417436e80ff847a03ac4d640fd80863ddc8298e1d1c360a140218f7701f20354023903b01ae01dc8298667035a07ac2fc905d0dba03ac4ef838b072629a459b83e311d21d0c55f40f9a0a6010c7bb8e1d01de386c23a88f681df010c7bb8047051640ea075c0431eee414c36280e788ca415206fc4c909b61c4a061c759230502fea9f8bf48143094498a40858e924f0202bc0570e5a2eca02bc0570e622eaa02ec7bb175d015e3c48057176a1cd45c187150b721c9c5d8805d175202145d783932b3e2e545d382b7065a1cfc08684ad280d02163dd8bb080bb1bec37a856b0b165694a07405b8f6e2eba02bc0570e4e2ec202bc72d0f6a2eca005c005077a1c3437c805b00ae169c00540598702042202bc05700b20174002405980ae016c00283bd0e1a1be42d284e880af016c02b80850cb219a400283bd0176016401180a70aea114a02cc13f0e1e16fc2e286f900b204240508caf07520bda042c05b00ae021402c83ab0143356c6ec80c31ce10216a40805b00ae02ec3358023074e0eac475405b80ae001c05d805b010a001402b8023050e02ec05383bd013f1964905408580ae0164088405d877a1be402e405b9c62030c0678dd101fe389202cc03b0b8a170c3f8405780b2031c05e8007000a0ef433486590b82015c299805b0b5202942d1859d1c0e37447128e2f1c6a38e4004827f09f610dcb24845b1a41016e06380c9000e38c41d18e7080af1c0438680570b1a147a02bc059018e02f40038005077a1c3437c8085013e124402d80570142) (q (ReplayFast.packedGroup 6 0x7645308f1b214a08f418b4013807e01c407f801703d206d4852804700763c3c02090b7007a3f7c38f82b700de01b40188015002602e408b8f93216640ac05e83290742048c95582db20ca0fd40fd818324cd041601d803f1052006400780ff00de005400b8071020a2d1450889b1167a0e4c1b881e906ae29041d48b03036a045c8594105807600fc4148019001e01bc036803d002a01c40398105143a285c4c3839313e2567c08c89fd126e48340868fbf02d23bb2082c07100de04141c983570e3610e401d803f1052006400a959f076a101c08c845b091205e419681ad1456588c5134489802603fc03680b9208e064c7d1445b8032116c96d89b688b70dc455c4439866e10e4082c00f00de01b40388073020a0ea45894105807600fc414800f137e00645a68371036a3c3c1da8105155910e637a9182866f1bd4007918314390c5e112929e82031c849b440f981fe089411189848033116c07c8101001e01c4037806d00e60064589410181f203fc037806d00e201cc08089e31262506c32183172862272218bc0ff2836277430b800f13da55544e7803b0ac632542bb869b1eae02644c24101a836040400785b91a2619dc353800f168a5554572878d12e250c464a94cf15421a6c1b0841527f226c2080c00f2836006459a872d299e581430b938106c2287481489be803315dc0f69182801f040400c84bd136e003c56587430911003e00c8101066e2a9c285800f165e0ea458580ff13ce1ab43c58439062e4eec4bc4489803204040078b2f091203fc4f386ad0f160cdc55383a916161a0428584bd136e0884467890f22de2bac2bf93928a17105428544bd80320404007958b165d12262dc85bb161614b459243378032040400783b5165d04060078101283645844d5429786d206d43e99394820303e414b810128362bea14bd43128362a6a080c6830b720a5c396833704421ab43c5806f00da01c4039810112d2254c346920f082a24ec1b0837d119e250c42e88d882030a5c3968337020212240a984bd14161b944fb44bd8d1a151c533448995be1a345004101a8620a5c11086ad0f1606d49dd836f22921054411956102010cde07f941b13b9003e00c80ff0f72003c4f3845b13c5003e19b8019001e1ee459e83ef807a01043c38541073e0782007c019007600fc02083ef154e003c4db869d04d219c42488456801f00643dc8b3d07de2a9c2448b0b001e0a4c25e400f807600fc13289b70526148c2a38a1725b6003a291c979007a00ec53a8369036f06dc7f544bd803225e41ce803d0aea3fba1f7c01907de25e425e89b729820dec53a81530a1745bc57544bd803225e450b867b0f722cf4352878b007600fc020829325b6559404c882b1e1636d479193b711be06d421486cd1616182425e43ef80321ee459e803d007e151c940834f14ea0ad44bc82f507024fd44db433787de142c1c387350f720cdc1c18547280626c4a938a6f15420ad49fa897087df1ee436180ff00da01c41598385085e1a6caeb94950ade08b44b883ef15c9142e3dc85230a161ee422d89b08a470a4c07c845b160628440da852328622a82291c03f00763c2c04c89708a170e14a6044f9886a43a2255c2d905ae3cb2217c723270100663db801887fb00ec01f822d06f62dc21fdd3a12ac908ae1bd8264803300f4020801904560fec505871f0f6a489c2f087270f0e450415b840712d212ac2af8adf0a4657c21fdc22b0bde489a115c01904560ea439a87b50bde2c0c2858439080e1c741fd8ac507fa2b921eac71d07f90cae07f803d0082278c2a093fb0f0d08ae3da801901fe00f402083d5075210bc11589c1130a278c1b88727296e101c195442f8f6a1a143cc869100c628442db856712e108ae3da806f00da00f4020807100e608ac4c38a110e4e52dc20389fd241a0ff4500422b8f6a1a143c5803d008210bc4cf89b10b7252dc8a085410f0e265c2af935d125a12ac3a1822b131110be35687b50f1601bc036803d008201c4039822106e210ac5818727296e101c55b83fd15b110ae1b886850b7206d4217914508564cf448092c309f2233a215c42b086e590c32a442f86e21a1445c88c310ce234441588ff049a10bc99e44f9885a09321eac71d0e3e17e2195c9cd07fa273a08dc6af0bfd006600c87990f6a046c29480630bf9006600c811b0f6a17bc2fe40198bd2006408dca9b244e15d48a0401980e203fc00b830103d21e64037803d0076005400c803f008201cc30892930bba018c34789c913f62a3c54a94b70d5a0dc40da81d902362a0c1f28f09204e3f6485284f9214e0e7419583d524a6417a308c7b50bf917a62f487b5244e17f61da8aa08bf71c5c38f8a108bf30ea450245e98f321784031868f090e289a2f0c487147516de01d803f055620a4462826906c229bc10f95328a5b1a2c2964569807a00fc1b088312485153e01f80410d161784296860911a62c722a3c03d007e1cd41bc915e8a5b00fc02095a28a531a3c34889908a4701c407f8017060207a43a2878b11fe193c99d83250afe14642898ac52a4a2c7228cc0ff002e2af4a928b168a2701042ee929315ed142e01d803f26b226c4279c3811051136e15b8324897b1c942f144898e4a11d601f80410d2a1792081d33d24964512080c03b007e2a2452d837d276903fe24480ff0e4e) (ReplayFast.packedGroup 6 0xca41a793bd15f6530c353803115ed03ae0f6817900261cd4007806f00da00fc020807100e603ac9ea8b13133e03bc1b58a352b420aec42e885b243a496c0ba8b0300321d341a7877f0367504431e4175802603bc51a800f00e201bc03680731626553ca088af681d705e4075899f0d1626ac0ba87bb136105d600980ef13120aec01f80410e6a178c30481ad02f21e2407f85690c3e22fa075c17906d606cc075817502f2004c39a803f008201c403980ef04561b0c3dd8b03043e178a115c17503da08940bc80130e6a08ac57d8b03146a1a3c38b82bb151e4864203856115ad08ae0098735007e010403880730bc61a2c10fd4110c8105d60bc800f162205d45a240eb83da004c39a800f069e463c075897f162211d43458aad27ea2cd20f6c179002603fc01f804113aa4f5434589dd0f760caa0f5c55f048506ce0bc8013007e010433a93d5036506b62a3801280c706b400940198032018a0d6c381298105e600c80130a8e4ab2082c71f020905de1b39375062e21743639568820b0d9c9b54015807600fc1cc839f04c9004e082800f12fe004c53d815322de2bc2009c00f0026041459a8015001e03fc4f6828f052607ac4df40158032003c0828b4d01fe27b400a806f00da00ec020807100e605dc556849108320ff422a8457137e157c34a837104424cf49d38b1282ef003c0098105166a00540bb8019001e2d3407f89ed06f626fc4bf83fb2be105de007810500322d340098b350f762d1433c878901fe27b43538015007601041f781eb137e0dc41108e6721b63c84216843711a223e499e410581fe05dc082918f13c505de0828179002a00640bb918f167905de8c786790e3e0e3c53782b906ce089490c91830abe07b2082c17902ee04140d6828f003203fc4f38293136e07ae01d803f0455041600c81ad14ea515408241ad8f7605e6009918f26b2006459780ff13ba00541c98a3b056e0cb439f838f14ce0d9c9ba830510b64b2428c4177802a004c07f817702f227741c9838f1476299c1b3831728222c5a0bcd18f230600540bb871f002603fc01e8017007e010403880730dea1d543ac81eb0c82178c3dd89e314822c7458182b703b24e749d481b11fcd05de0d6801907260e3c0bc8a750e9a05da0d6c01900262cbc07f89e70d4e0e4c1c78a4714ea00c4592875502ef548c082c15d15d500c63a493e6802b004c5058019142e003c50e87bb231e2842009c019001e01bc036804100e201cc01881050bba018c347869100260c041c9821f169a26fc5898aad0f12088421586ab0e4e507c5954013820a006403186910d1e01042ee80310026003c07f806f00da005c038807303d24a4c1c4838f13da2d344df8b13155a005459541058062004c0378071020a0dec0d68357071e0ea4007806f00da00ec01f807100e62d1452689bf12fe2c4c1da832d036a05dc55641ad802604141bd803106c20064007806f00da01c403983010726087c5a689bf12fe08841d48b13036a0ed455695f127424522082c00f020a06b41c983a9162106b6082803100260d840d6833701fe278c5378b032b4249342a74337801e03fc037806d00e201cc196873f07522754530830515ee504458941ad875228d2082c013003206b41c98104835b06b410f8031002600640078a7b0712089400c800f169a19fc1b0803b007e1a44155897f04d254cc00c800f169a157c2b38d9f1559087e00780ff13da0e4c4e141ad80621c842e3801306c2006400780ff007a00ec00b803f008201c40398301056e07a40d689ed13ce27144f186b10cfe0cb419b92ab130a1a449f882ab253209a431f821f0d7616741a39218866f003c07f89ed0c121834a6189d6835b0c04018801306c2006400781ad168a04160828388835b003c196873f035a29ec1829595165626fc3579472835b1cfc1968301003203fc00b86b1035a29d41829595164a26dc3aa930f0d76118c9f841ad865a01c407f8017060207a415b87210cfe04140d681b525561824306936d298656845d641ad8cfe1cfc196807101fe005c18081e9056e1c8401e8041131a487c07c95a12a66269c42d855f298622f497e84e4820b1ac42e380ff002e01c4039869127e20aac94c863f0eaa4c3c23186ba8063004c1b08019001e03fc01d803f143a285c4e0839313e200c42fd8105130e1a4446282ab13ee24dc13495a110c217e4482867f0f3e157c2b38d9f13f504160078a1d072600c400c8a170bf628444f880ff1382004c1b0868704420cdc082838f13ed041639f8019142e1e2407f89c1007a0104ad082bb10b648642fc855f0b7202f692a84ea8063003c0184013801e04140098031943a164443940138032018c34780410bba00ec01f8829001e00c400980bd169a26dc1c7836314e902f6007856906e226341c789be806300ec01f8829001e0e4c4df8b11155a06d49da897e80270064031868f0082177401d803f105203fc00b807103d24a4c0098a471386262451a8a27146e00563c482210d5610aa009c07101fe005c0f492930082177401d803f1052006400989e7136e2c2c59281d9252d004e15b807101fe005c0f492930082177401d803f10521b0c0078789002626fc4c2844b133e0e3c0ec88bf214a1724865401380e203fc00b81e900821774007806f00da00ec01f807300262c4c28989d5071e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x884536838d13c10ae6019803700720ae49698b01083e2a7c2bc844d22ae575c507836106fa26bc8a28a6d0d06230c1119642883f0ae420f842fa2de2b8a20fd2d316021a0439694cf2c0658149c0836112de192c4d742b9a2de0ae420f92d315a9107e15c85772c064c1452f815312b10ae6217824705721a04341898e857345bc217803300721b4415c892b13324e3c44388672836581435342b98da245bc01a94cf06c20e0c1be86cd0c9627fc52c941b0572107c56e464b806e00e42b1916d10ce192c0a989f48d9b171ca0d86cc8da345bc1238947150e533c1be815314a1107e305841e8d9b00d44b38941126a256430582b9083d1a9e3258a090cfb00dc01c860b0b9d09161228b230cfa2b6c4af856f0d4e2c6c39187a5029e0df45d646a7848a2c8c3538b290f72506c58a46a78cfa2b6c1229555164519f60a8895e8c9700dc01c87210ba114661c78bac80330aac00c862b03861b8428c85f906aa1e12321c2ab2ad9091601980390c962c54321824515261a148b78adb0ac2105421e88871112219c480864f0f3e2bd438b868b163618ac947467b8d664fc2122c64b162a124c20c8643006600dc33d89a50d0e19f42af92dd15ea193c461882b231a091233ec67b134a1a1c321864b162a00cc01b80392af6232c304828f048a209c96188671202173c3cf8af50e2e500458d467b8c96551458a464f806e00e438e85d08c87193c32189a48c9f192c58a86910556192c9578b14849300cc01b82488c971eec3db8b1b231e2ca2321c37512bd003e007882c8c7f003c53542c9801e0b2230dc00f2bb90f3e00783ce8c23003c3714607801e56022ffc00f2b9917f600795ac8bf7003c9a94233801e08ca24fc00f093d17e6007923c858b003c16245f7801e1f2a2f7c00f25d5143e007850e8bd3003c5b945e1801e4c5a2dbc00f263515a600792d68a9f003c97a4547801e23d2296c00f24bd14a60078ee48a47003c5314519801e23c2289c00f2435142e00791e88a0f003c8c3402f801e00ba040c00f010113e628384f921da10cc87544f9886e13e2283cf271e4a10c479144f38e0a1e0225ec23f04763c4a244c71d239911de0f7932d041e1e1223ac70d0e061c2437d955288b7003c2059220889712cc8d644398d565532216c58d23410ea635383a8852f088c14b410585720412215c789227d08e6325823885b71c7c16d441f8d0621521bfc6b306fd0d1e3378346880f121465843fd8d0e32021fdc58123f900c616080308167035405943ef8b2a107a1f4c73526490ece39a83b285c31cd417042f78e6a0bda17ec73505f906ae25981aa81cf011407343c38e6a45c21dac14102861e121d7c2ab06f64f1a1d4c67d276d0dfe20c9510868f197c98143378d463d8a195c749243d0c1639a93de85f71d6ca1642f98e424aaa148c6fb25c9090e007840f04324912115c2f12865087e1ba8371172507b60c48f7483d7195c32e847c83d31ad48fc82a10cbe1eb20d9c433212106b653e89448357014402685370ea214820bcc47708e219ca0bac73505f503fe283932e81f311dc18c409b847e05bc04d40ef81165452075c00f22e902f6007950680e700545fa8d7b0ac6351a00ac0150ace15845eb407195ce25d42b28b4080df0ebc1f483c280db088414988bb104a52ba031c4b30521010603c80770c8100fe00781a1243500f639384e680771d44393928880631cd41bf82f680331a2c31585f6802f003c0269240802b2f042b28d3080271cd41cf82f505f208440d581ca801f004c00782b50c0e1cd41cc9526801f004c077817900621c7433f80ff00c6003c00b89c3044a486400980ef002e018c00c817906d600544c44017801e018c0bc80310e3a19fc00b836b143d005e00b800f00c605e4018871d0cfe004c07f803b007e00f43cf88f90f7645a4ad0898509e6277201ec063003205e41b680151259005e00780630032005c0bc80310e3a19fc07f89e3044a48641b580151361003e0bc879d0abe004c077801702f2003c52087bb14764afc51385671279003e03180190652005c00780ff007a2d144f194110c922c7201ec55f02f21eec01e855f02f2004c39a80ff13ba4afc20389c90ac2273a01ec0630e7e05e4018871d0b721e240098735007a0104ad080bd10b5018e00c8329002603bc00b8031035a003c07f8a7b138a288c537873f2822487c5d64019802603bc00b817900621c7433f81ad001e03fc01e803f05ea0d8400c8a7b138a288c53780630f3e240490e858728222eb2031c1eb00250066009803f007a0bd41c0836102f200c438e867f01f2006200bc017002600fc01e834f05ea0e0407c836125020ad40bc80310e3a19fc00cc1eb2431005e03880ff002e004c95c81e902f200c438e867f035a1cd4007803d007e01cc53d89c514461d341a7877f05ea250c304836100c6299c9498019175a46644698a53118e159c9ab4063835a003c53d80310b8e01c403986c3036500c60d680130e6a03fc036803b002e00fc02080710062271453080ef27aa11d42f187330d1607a45118a53131a0acc533829300c629bc30f8943175a02640ec8f1880c706b401880410026298401f93d50d16299c3dd81788063004c00780ff00de01b401e803b002e00fc020807100e607b40758733162603bc1c0806303d228d417a8829051e) (ReplayFast.packedGroup 6 0x1d4c52286a9085a243c90e88d313ca0e34539814f12ed0b76354874106520d3c1a28a15148a092615b810d24ba10b202ac6a90e4a14ec3a8935525161e0450a860906520d145228055121a45cc2be83d280ab0adc3a0925b060e042c2598f8280a700fc0ef805300aa091421d8b51161e19e43929285149609242a0878505ba210444483ca84930b7c15b89eb143607649a189bd0492209445d443b80aa10ec8c78b0e8877463c3048679048a150421d89eb26ba0f2c525936f110d0b7601b803506520d3c50d871f05b90f2e8b791f515de0f2c555443b871a29e40a7897c85bf0aec16f441f856e4cfa02ad18f161e0934599405380aa00fc12281df00a609343db916f15b9015601f824503be014c02a857d07a609342bf843a87a71c9429d87510efa1e043188633068a0d5420f805107a6141a20fc7510a7648aa02ac03f048a077c0298541049a45bc8fa8055083e00ec21dc7b71575107e126916f23ea015431887b7157624942c68f9101d60f4e2a792f680ab01543db8adc849b18ac2374055895a015434292c723860f2a02ad35d0e821e242dd8a2500aa27e438f82b70fbe20f43db824d0c562a6202ac34f0f0a18ac25d40538d5200e4002843b090e28cc2a0916f22e62b54487890b243a22a48a580530e3e280c1a7935526921e1455a86ff0c124b1c4698a8d13a64f3c1c6899d266e297a029c7410d5210ec2438a330a8245cc48588a9121a225c92d916f15aa0154029841f07a610f42c68ab5095a04341fd927705760adc52f935b071a0c240ec89d2887b45bc56a854100c62ad496392f9151910ee8b7858315a910be0758f90883f1aa43a08037006a20fc46485eb0c121e14194834f0af2280a126c037006a150496a878506520d3c4fc871f0af100fe0ef824505722cec4938b01049a2b0c9288b43244e1a2c2c68499251e4abc316803f2812144a126c24503be2c0415c8b3b23ea45bc54f8ae30d0a0f2c44288a72bb1077e12281df049a1a0415c8b3b0c9e230444583cb085d09360ef8245049a121c340864f1182222c1e5841f22de28b220fc245231e107a216c58522e5107e340864f1182222c1e5854122de2bbc354841f0ace254220fc6810c9e230444583cb124622e489e8033007210ec24287b715ba194c2f743cb806600e420a85610879093615c824d0e821d242168b4a849b1a0415c80370072121c522824d0e4228541a793550a8256f43c28ac91696182435485cf117244f41e5424d8a821a0401c80370ba2230c421824d1172224489e87850c12234c4f2839516963e443548ac907974a342bf916f15d1093601b803506520d3c2bc8a1483bf091415c824d07962a9420f844d03be0e4452241df883e0e545a59547165a182c33b867d1172224446b83d30e82230c421913d24fe1aa43c585bb251a077c50a9355159215fca668ae883bf0f4c01b80350e420adc41082dd09ee0ca4564853b03bd113615c841f2a8e2cb41ca8b4b0e8219dc33e88b9227a1aa4ac4441f93ca107c2be918f1696113459686770cfa22e489e88dc889b21ec34784a1231e2d2c01c80050832232cabd86b3063218246ac442d8726291220fc41f231e2d2a20fc9e5125200dc20f8ac90a764d5450a872126e229149d48b2d094217ba20fc9e5240e2ba42bf88dd121e487420f84871489107e46993970c1255ec59643cb883e10b401c80050aea15041e5844d094216d40d181a114aa17a2226c039000a19fc38e864f117215d41e585411186210c44885c7089a24644ed856d2ba21d343db89ea87971c9c2a0807d0796138c27287090e064d24a72444d8a824d7401b8035089a1e14194834f0ada246c48e8579856e0b722b6c35506a6153c24f85b4889b091430492f311a6574451c874d0f6e292a216c41f138e19fc32788b9112244f4122854126ba2894469860916a200ec55588e11501107e33f864f10ce23fc45c913d048a0e5420f8aab0e821aa42268a87085a0d84244855f251a0e542b68aaa885b1134543839515561aa43a089210cfe193c45c913d0f6e2a64150928d0b0a15b454085ff085915b62c28593150111361ca8aab0d521d0433f864f117244f422644bb8f6e2a62226c3952b1a2aaa20fc67f0c9e219c47f82452a8e107c30584bb15ba11342bc8488889b551c22644bba99a12ec2b68795007200148bc858909224f3ca7d888108a9107eaa383950cfe193c45c88910c862ccc351841f0c962bbc25d8acf0e8e17ac1e994cc883f107c4be464b8cfe193c43388ff091215944be4643aa8e19fc327886711fe22e444887b711ae0f4c2268489299a2b742bcc56512cd11364b3836d071a299220fc36d05bf0e3453c424d953e091415c8b3b0cfe193c43388ff1186210c41588b911221c7412689af083e283c22689e105be29b41c58a3f11a6182432181b085bf00dc01a836705bd113601c80052a8e25bc984856515c6489c35f8b42883f091415c8b3b0cfe193c461882b049a26bc34e85c700720e04226841f13c20a64aa382290c7206c49ac826b222a439c36584492239107e15c8b3b0cfe193c45c8891083e29b40a7896e889b091415c8b3b089a15e44f0444d871a11322bcc24505722cec33f864f1172224420f844d94da0db44b7441f871628fc46986092af606c2126c2b9167600cc01b841f049a0dd44b7441f8446)) (q (ReplayFast.packedGroup 6 0x5840b18edc83771f843ec81ba91bb05840b18ee091b350146d6816302c2369a172c2e501bd229634b915c85cb0b9445248d782de3c0a468cbf517620d9c5c748cf84a2097433948c58cb219ac13548c3918623147a1817f1ead23160bd817d224d230e783908d030a4282460c1611ff522fe32e93309177195ca9c48b38c2e184c69b482d8d8622ca091c82d024522de7eb81691e0d22ce5ee8bee916305a477f48a582864ba2451c5b90b763612449c50b08f9224685690d305ae3faa41cc8391f39093e1278fc71f960b4c7e6488baba6365c6c14887881e480243bc035007200cc76b40cb819621da442c20303fa3f72091c1231f72049c7e5488387ca571a066c50b08f1032e06580cc90ef033406780c71dfd00de01a803700663b3a43ac18703164172200c47b08021072199c333298a0f62329c00504ca36dc7348e7b0ca6390a100c6fd040121c632f95e8908b0114422441d8d7a11fc23d841d07c9214e0228852904f032c413480f901e209a436c18b2085219e0c59048905b04ac416486183fa080c831480f819e203a42bc2191009215611d83d890a701240239034908b011c0218f648417013c1058080849f093c16a82d720c9210e83a81872081048e096812b02464052366c04b0d9921064208189030e3d62420cfb903263d6a41fc1c106960bd241ec6c5208920e60c99040906b3cac3628f24819b20d406280cd1e4920d677c80c920e920c60c6818f1f3d20b609881251f7920ae02580d10101209e6508b6f1f39209683a86c520f5028e09580a290473fcc3628fec9043084410b8174903b3df4809819920f1206e40d8b410f722d3a371c6e32519206e36192270f762d2240bc7350ba2461432040e5816a0392097c12b025d203e0608f86900b190435b808087770eec27548038322063482e412f825e048c80f47ff824a04cc7e147fb8d963d323fcc6cb20151fde1d087808fe31c2437f8139028e147a22bc6590cd2115a3f6c16f1e011fae39a82e70e251fa63f490d503fa42d23f4c1ff040642ba0fbc7e90fd608140fb90c88fd71fa486081fb21b11fa60fc82070406431a3f3d06d03f241fa3f2d41d23021a54a6c45118a2211d205fc0bf17650f7640183dc85bb1d0c16e47e1837605eca5947dd8c2e54f23edcf810326405a3ecc16b02de3b320ddce4103751f4e0a7815119ed098612b8261030e062c7bb425784c2095a3e5d53f17e51e2e160878b2c0a2eca3c5c2c10e0a1e2c5da87b517621f1e1a795d08f53530c5d6478b8e0a460a3c1c94506d625ea3a0c53b24f51cae39a85c10eba4e0a0a2c5af0b5602f60a280e1017914d62df86970ce50726259853509d1003e025800e835306a40e44725804602e2252c5db094a437a225c44b06291b765c0914684c3062413046a780f655621d3c0991e2a3c4c2188f108523533c1c1943125a615dc2a086dd0d4e0a443c2803d074e4bb42da802b28ad1c8e085818711a900b6930802d07c91bb60b38161201d15ce2b991c50cba5412372c1e109d11b8e3a287410e86334236ec7230aee1504a0546a7a862533c1c1837d28361c8c3c892d30dd20a4401586a70aee1504ae884e70e9e50fc08446a7868a1dc435346d187ee14c2366c0d501011afe35f8f5502da3b7a35fc16902e2403a353c3bd0dd2001495e43d38b1a0f4a340c04f041e0202042c2b7010916560e8940d06a61e1225ec4bd0b290f7e3a883e307be4bea33ec49b092a0202174c65d0cae012c0288482848323ec174823b04823ca2174c2e91e2d19de3a7863c8203040495191448ca709042e483d88c9f01e403f82b28c971d449114643983605445ab4595a17208f479d45718d8e43ba167c3990f0100b6015802d059d15be65f82b7191d109614484610ce5108e25092e087b30f643218c3887b316241ec890b0f9a108c6248595183a268c119857106f230a45af95f118110f661ec8c4b0b2a30741c68bfd0d5a1bc48a78c328847165460e856f0bd500be2118425005d18fe16181ca8c37068c0d0861b0c7e15242d486108c37068c0d085e90c7e129c8df459596be054c8b78c3887b30f642ca8c39071e057460e43d98c360f648d38c4687b30e545fe86bb18860e3c60e83d9188a56a43dd8361299e31221ecc39517fa0e3c60e82250d76310c0ec874923c630cc0ae8c39021a45941ec8c4906da2d7a321c15116bd187e38984e3077a001230dc3931829181615f833f02e917fe0e5834b0d3117ae1be92ce8ba3085410d81748547127415180b503d61b7a2e7d59309cd164e10b821304c903a6074948c878b53641e2457986be4fa438784f7859a17ea221c65d0cca110ca6c951489770afc17b448584220bda226c74f0c3e1c943bf443d84421f7221dc74f0c4e215a1e5c38317190b7e35486ec83cf325432b87b2834f08240d34115a6fa21c410781e707c61d7435c94e30c36146c2928115027a142c007848285731a249618889013245aa122c78d2361077e0848029039101563a6878080a71d34aea403f848a0ae40ef803f00a62c24392805516960e543a689e50a824d2c3be8781142a18241948345083e291202ac03f0a82015216ec585021a1814216424981b60aca02ac2450572014c01f81df1612015456486a90e821c9416e92850f0a2914194834f0492285216ec05515921c9430482dd0f02) (q (ReplayFast.packedGroup 6 0x260a2e9c8b30ba5164ea4c94f71102106436042c98592095c13493ea8a5753dcb03888089f73cbc21a8437220112d625a8f4508623d2a25ac435086e44aa12bc25702ce05c47824319863212d40b981651fa512d60b5831986323f340b38ffe863305b40b0908885db0bb4376816d1fa90bb68078161213d0b2675f8e3884d338ec0b38ec084af3d540b1909e843b05940b38e9483e321fc0f882c305ed084e47788fb11ad07467ff8ff705a63f8a017c02f2a0906ce0d98f02837b06f4498817102da3b320ccc63f03a105f612b9021032a427a046cee3032a3c12001c319011a13542c890050eb2469c0a186bb0d860e540cc817d0d26575c98292cf021218e41cd839900520bb40e781f1093608740014199a00a1c0435e86bb0f2652642958401081612440cc417d811a135426c9609011a135425a8591072a0c6426c91a7062a050c35d86c302fa03141cd839f0a7e16c424d8269042620c4159882d04221f5a134c8c3120a210c03987672925084e15294370d9a09a20bec08d09aa12d42c8838f072a0c6426c90050dea469c18a86bb0d8605f420786390b622294130846504261f8449787bb16ca0a4c5be42138426059c12bc18b11d1084e10990932042427c27d87d2842701cc3dd81df829e0544683417d811a13542c8838f072a0c6426c90050e021bd435e91a7062a050c35d87930d8616c4205849b04ae05f41d682c903be1a7c41c826883bf1f5c10981de8593164c45f800f0592120a12bc5b10d86178c1c482f10fae1a7c41c82568bc750dc1c08109004602e412bc2570bc620d413445e38d8e1f822e9cd411a750bb618c808d09aa23920efc8a50bc6174c17681de8ba722942f182f103bd05f646186c702f9112648e81710ff50a261b5831684df0d3c1d6408d904602342ba826e818b103c8dd408d818a023406d9483015a150c29f852c811b0234062854104de168c2c886bb0f261b0c48d88a129324014144870108a219143ec84d10ba509be062859104de40142248591200a1c0435e826f08160314046852b0d761e4c0ccd3eb0331112622481dc8ba7221c31c84d3263909be04688e4833323cc053408d87461b0c2e985910d76023413785a9072a0664062408d8b221aec2e980c501b21b0c053939b011a185444386390d2e0e741334615818a16441ca85a9033352640cc45d3874248da295c0dd0b61130e3fc816d1239031606285750b22031418c8421892216c218cc591072a1aec2104269905a200a062c8230b220e542a086bb0f261b0c80286bd0dea1c143808759071e1084134839f073645ec091919f0986035418c80b90376197401380252c1a570c8dd847910a6168c3d28831105a1a5c159881f03e600dc29585d324ce031430a88d10f76517a30ac1871dd9174e30c861517d114ae12794930ece1562261c591200a09a41cd839f0d7615041ca84210e061bd420085a3098657043d2880303da12c43b3807284d3164435d83950842401438086bd0f2624942d1849b04d220e405c80270e061bd40ee959b0ba61f84363883084d3164435d8541072a1084492840b0d7a1b0c80287030b460e3c38286f503ba45e4241852b0cba1e8440e88872326205c1348908924b164435d8541072a10841c790050e021c0c38286bd080216c41ca86bb0f261b0c2bb853f0fb2010431c9193102e23dc34b890987120eb2210c6bd0b52100406980b9004e1084ae248e58b2216c240ec81d0d8e200e4018f8e90eb159c2b18cda9073109447b483190ea23920ccc1991072249240ec81d1062367482141998d8a1b2c8e0904503323e82470c16302c23b4a458c8910d9623d2448c89102c2058c76c489191623f3a3f0c7e1294911f64708890876f03f41db847c8c831b1436590e684df103c320821504dd23d647a92b68baf10642eb46c9904a24240b086c891c323847f482d31fb524c60b381bc925f52fc5d9482782d205b40b58f3e901f209c407492b869e0bda46ac8d50312061c7b84839925620e2496cf9b032640fa42bc0db10ad24ae363819320ad249e82581931f4d235e77f818521091c8e7f786cb124e1c8a421c90511ae422241ec0ad03751f6641281870fb21b2c41e47d9904a210c36387d8924705940b09002906b058c0b38f568ff720d436387fa90470e4c99747f990461b1c3fc49218e3e2daa48ec9231241238e4718189030e3db248dc919123a246a493c92702da3f3a494c25b2839248e3658922924f059c39149259f3a1b1c7d849238d8a43d2490d0ed0d8e44ca48ec189030e1b2c7b8491b8d96235248cc9190312061c7b349199efa064c80948d5a03a064c7c347d9830e415a364c8230d921fe20dec7d903791c8e8048161212907b639181ed11a92426412890902c21b1c80546298c520202203d447080e1b1c73849099fda058483a4825a12e2092474c18720b505f60be890902fe23a2484cef9030a41da0bed0e320e605f479044b5896a570246fcf5702de449a401c80311be3de211ac2c1046924160b2816702c63cfa47dc17f02fa3cea47ac16102c63b42478c6590cd2114a31fd19f0c7e0bd2477d095223205ec7a448e982f63c9a3c1c783125d2396812819521451cee39e873f0e763342470c89105b20b5485548838d7a583444148df831e3eda436c049008a406a1fac3f522011f860c3886c8fb3) (ReplayFast.packedGroup 6 0x87610e8e3702e638aa52fc33b0975296e03580692bf529663588a3894a75274312850694a320e4ace427b88e21acc234827b0dbd2936345868f277e515c3704a4b82c63c7a513c203052a498c19841318262289a442c6cb1109289e0938135203d21b60248045144e21b2523ca471efe064c80a4a478312061c7b44a378ed228da522c6c7168d290651f876921fd28fe3b3876521f11fb6a1887ec9407280c7c04a3b9466288e511909894731b849ec86de941f05b40b88ed4910b28e40b28a0e8bc7178c0b08884947341cc0b08fea8fdb1cb498293128c5318a40b287ec87ff0e8c1ff4a378ece3d4c0b1909c946b1d7c1934a3382ce05c47804a2f8ed64d6250ec22911d525e650e8978802f192c01d80630806005a502cd43244e3512500d22726b258ac6c649bd937a2812482c90502e628024c9c22d26290ffe1cd81ba839312cc1ff84050a361bd40e4428593260a1246ec5330b6522de46e88b6945b197c9504a2b8d66176436f4a2782c23f02512c72d2a51288e0b18f4e943f50c44f849fd81b627f2505c4b31415148629080fd09c528760b7816b1da5285e0b5816f1dc128460b2816f1dc527f60509438878b03741e249f7a1f605bc79949bd82d628421fcd4f30a390fd61fc83f492e303040678fa68fb30504afb412f8fb204ba20dc6690835130622a94150a5613024adc9fd1e7d241687d816b1fed210e421890502e6256a097c12f12e204a47dc41b9896606e48f9499382c2058c76d48c193262302499c9bd13ee24ca4acc13312b118a650b90868c4f189c31441699e7a05a47fe48c19182421250dcdbb1c51285e0b18f3c942b3cec0b19084942305947e544ab9ff605a479d423d895608f485e4a0f82d63f224ffd37f13fd264e0b2816b1f9d248e4c98922941751bc504c4d50a3d28167fa816120f9280e0b08f5c940343ec0b68ff493ff08b434d88bb117e19ca228d00102d23d02050c0db014211424fec1691ffd27ee09f92e893f330f46b3831f1a6124ce1b6893293af4fa40e649cd93ae27324dec9f7137a325a4fbc36f06ca0dcc61049e793ce31024e9c9d3043e0dcc60749f598fa35cc0ec8cdc93e302acad880ac93df27bc0b381631e4d27be83b81711df127b6a1d816702e23bea4f5c76124c1247e1a6920892131acc440891f1211279e04c8d3493cb16ec355824493c755cc65c49e19abe0cb466a49ad8e8626b24efc74b09b5033633e80cc93bb350c3dc8d4693b70ca43a795d093b307d491949d786e60dd460249d59afe1ee46bd445989421a3c22c49ad8e8a26b24e9ccbd06de315a4e7c37506e6301a4e6cca306de30d24e4c71719761c7c6d149c7aa82329a4e2cc3d052e359a4e1d53f185527063dc8d4e937f06ec44886cb073623d2445c88b1b2526f61b28369181926deabc8d7a936335eca9f8d7e935f0a3c95749ad8e72334a4d5c5430a25269e3da8d04934b1ed46a749a38f6a34924d0c28f2abd267e26a85b2933b1eec6b04999aa7e34924cbcd790f7635f22dec74f0f8d12be2de84af24ad23868b182de8fc71c043f1482591c22092474c8e90dbd264e0b2816b1fad248e491908c932342540b18f48931f521c714498d8d6a0a6c9f7498994aa520a412cfcb02d23bea3fdc82502c61fea241c661014a120a4c3c6b310a61994b068610930b44a43b390fc8ccb197433286d892ff1c148e949799e5a05a47fa43bbab8645e41dd40598046016220dc7950cba199420d943892ef065480b4973ac1646ca4b8c7d9025e3f424b7c2ab2abd115e00283bd08ad25a6ad791ee918b23143f5826492cf00d40198ed48fc71be4387870d0c3d12ae76a84ab1e1d066610a81988dab031c101809a8c5f18bc31680808d9f118436a86cf04f5026e11f87e30135258e2728405265525863a987810dfa0c9a3bbc7770ee21c4a18ec0f5063a047a4afc189030e3daa4aec22d1a01138635784e10dc1256e0b88efc92b304a44ac43b98772515a4a9c0dd12a61fba4acc1352029254e98a8440929b03f4a8f917892931c0c271436397662e441b18b66928f2ebc5f8836b16c5250e3a18745172d25065fc821f16d124f64f78c9906da32f249ccc93171a2fc41b38bae926f1cd49c14935a6921c148aa434393de2e4a1a0c34306820202499c375180524c61b5837117050cfe15f833f0e521d4c95449258d2247b2484c88101561fbc047847e8f971f2c9ac48fb9c6e058c6e3425791de135412b47cb8f962eba479c75b2bd923be4778fd502d23c12477c16102c63b7a474c6af110e576a46bc005086e10c46e048d18cc2196448386d891671ac49f748a5a9da416a102c2050406443a443c40f08161b8243fc46b27a12186025804d0221214e025805108f520fe0c48fb49073197433286de906b586471e46eda92e1bb482d818d1f69208e2858f30903f207c7c281932035207e0c481871edd207640b8e3b032e374a40bc189031637aa172c2e501bd004e1cd801290074204a5042fb822a0bea172c6fd05c907c699681f08fff067449842a38d6a0a8a3fcc381107d1f6609587fe894b085425244438cda110a3e9cec1031638da376c18f03223dd2360c16702c6371234fd3852b6d18fe331866d0905186620c808885cb1c2c38782e48ae347042b891348c2b12d48988f55086644b22f1c86120c207fc83841ad835a)))) (q (q (ReplayFast.packedGroup 6 0x23c416786610b7e19642e086d90106025c46b843112523adc0308e8e812f198432c86d9000a0ef400488f1059e1c042e691830021020e04a86610cb21b6400283bd2912012400488f1059e16fc2e0840726b2020c75b888b0ece1e7474183991d1d020e16780050b7e170421880831a7234fc44781b110d212047574095812a002a024c009001616c40048e35012a3b0c0028eb307e2001c16780390cc216fc32c85c50a0a1b640238eab0d8a004402493590b1e1d9c7438913072a0e4c1cc839f1c3225cc3078e75024a51eca3685ff046e493a04ac2cf0cc216fc32c85c12c823152041c431091d01863ce888a808f0b3c2e085bf0c72002430f8ec28017025c004c0470b4a15dc023800900d60b3c38086610b4e166c3d988d11036002a023c8610011002e40882cf14b6014402685bf0b822b0457f8b1903620252004c0470b4e168c2cc80610012038c04180a5094e0aacaad85132c52052ca3081370015029602381330106018400485990b46169c380870f0b8217140a6946104fa07ec0529463141604dc242867c814b002416780a5062a09fc27882ef1aaa3af20a6c047010601840a082170cf904ce1cd8060801700241678005007217040059463233602940a6827f09e249a46ab94f52745018602380832c36198438085990f6600442d185a7059e001401c83bd0cd616fc32c85c10df218e412f877d03ea1e8c13583ad2902194c19982eb244e0834030888b1d7a372c1f98133047e26e493341f58aee124416785c10b7e18e42d185a70b32097c33087010f660e64a30814b0efa0044002803904ce0bc40fe9227044e27744458b3f077e07d2133c2cf0cc21c043d9801128de282c05284f119c1097e33586590826097c13394810759097e209828701160e04a3782608107011c2d18082808f011c26a825f0e0219840238fe500220b3c2df86590b821be417e96410db20e6c3d184570c3f489c44544578cc2196436c8457059e001475b8dcb0866173691389dc85fb097c3808661008e3f942d2865927ae0044167922711b20b3c2e085bf0c72101c2bb8bf084bf011c26a80470cb21be412f87a30e0219847f28011059e1c3c2df85c50b9a32bcb2082fd0db2187ca54922713c5187e1cf85cd808e097c2d287010cc23f9432c93d7059e17042df8639080e0b3c335870f06be187c3e5425f808e13541cd825e8b9305d41c4425f808e165c38086611fca004432c93d70b92101c1cc825f1102173212fc2cf0b7e17049bf825f0702489c44594531969172616786610b7e19642e08c54808f15dc02342eb859e16fc2e48226808f011c1d083a30fa9011e2d980472b7e020a129c39f05ed07d69198ebc822325ac9334061859e17042df86390d8205ec5228dca808f2054005811110161fdc1678005077a19ac38785bf0b8217143f1835f05d607d442a919b029a011c41a86390d8621f4af9806104a651ac0ff963a90fb0b3c2e085bf0222202c3f188350c7219849f84835859e198432c86d928a220d242ac7e30cd61c3c1af82eb073e07d22a3d2270f722fd20fac2cf0cc219ac2df86590b821b7c1358639131d044640580830b7e1714088946f268e07d46578a5e83eb51bc19d87d48223020c40586610e1e16fc32c85c5001620540888caf0a8e466c17b814d008e07d436c885483eb0b3c2df85c1120e18e403e81f5021215d401192728a8f202c041839f022107d633086590aea54aa088c66b0cb21f54a40826711020442030c06103ea067c406887d091e151a030c005007201849338895091e38c24c7c407128d21563fb82cf000a00e42df85c10c725184934935924663ac43628ebc90170e6c1cc87d5859e19842df86590b821b7c31c84072c390b3e2a087010df21e041d082ce8b93001472385c91d3107ee3ea820703f6395a3eace8903f2398a307c66b0cb2099c00283bd0b7e3a4c73a8ec31ca2589442a42cf8a820b3a13fca6304fe183a3bec0071c4a031c6d642cf8e021be43c082cf0e0216fc32c85c10df21df491f8009255e4bca167c7010df20b3c3c04253800a00e43ea9267248e38c41298dac85d738a40c38e0e83eb38840fa8e22859f0bac3fb834f29021d8c00280390b821714a37800b102a4d74a1a8047059e38cc71089d91c450b3e1678763000a00e40cf92671016227c9358e4f03ea39820feca1b2c2e07f47224815902a263a0a5ca61029638ca531c049008637823fbc00507e20fcc7584707842a0bda177c00507e61c04386851f00160bbc05284f08d831b0471942ef800a00e49c681330e0d0b3e2a082cf05d61c042df85c10df21df43c0923f0436050497984a905de4d2408442cf8fee0b3a530c1350266389a50dd6171cc91fde37c87010fed0b3e16785b2931f38cc383c1291c0d011e02380451c150b3e16785970e0d1b066e1817b1d21151e72f81f51c990bae00283bd0e1a1e1a167c66b05d61c3c1af86f90e020b3a175c7010df2151c38385990b2e1df43c085750106520417586c101b64d24a3446c18cc219ac32c86df04ce58bc05642eb85d64724b1794688c3f263ca43816b1bdd151e30f86c10b2e1f8c46c87010cb21be43be87810436325417583a50a8e0e223f1cdbb143605bc6d646c18d8236b40b88e348e0f1c1c2a087e28c3f1c04386870f0e0e1be42cd859f0c3d028606d80a12aad) (ReplayFast.packedGroup 6 0x269a167c14f02a23412052c489014a0f643448d3c84fb543468440a58f3e122438b8d8c808f04942b580850352094c02386c3059e20e4370838b281a09f4a7b80a513e202b440789192b3a2354471848b025e55bc2f191d507e22114246427d84fa0e640a88d331af635a466d8cab187e02641d842cf824a15ac04281a904a6011ca0e9279073609f60a88d331ad232ac18f8c3e832328fc5209122808f15ac2d9857d010a04942af81a904a6011c1b0839b0dc24abc1c58609032226b43da838d0cea1564984890111f249fc89e939318fe4c645ff4191939209f2023c38b008e1b841d6956f0fb220f2023c55f0ad64fa40238191283a1ed42ac815113f106464e989c90322507413e425385820de41af93e9037f011c1298a2c835300143cb85b30d661a2c7f0846f0e624c442f2827b0c5a06fc9f981a927d20b3c33941bf8e621e5c8ad82c1071606fc4f5889284fb15f437092af0c1219d43cf890111f249fc453815104fa35ac98c8cac8323274c4e481910f9e240c1f941918afa054413e8d351ad60c7c6564085824a21ec04287511f76574439384b302cb0b8ca5b4085824a0f3c09286b327e204942b583a9066616cc393844f0bba4d741c6840702ca064404242cf873620e20c8c00510f606441aa83a50f0e53943b886e0810b1e143048085190605441674085a032358c6bf8d8f1b3633b46458cbd095a1c8404241658ec61b0c2f0878713e218a43e08915113e102c4ac86d124d628540b2908e8817001443d814129ca1dc4aef4333866604921f9c4892c020f621d4c12507520f3e1e783f2880f0c54288878687e71acc393844f27e24d741ebc389072e21ec15086e1075a18d43b880eb005a0a8a1e7d3730d660d3c3c2800b0c6a041c2f48513145a0e5c15180b50a2a0a321d4c487024a16cc2b586b30e4e113c2be85dd0abe054419981b5a7e20e342ca89cf08ee06d469a8d2d199634ac64e8c2718e20adc24481d9044221220dac9cf036a0f3c47c913d07510f3eaf8848919490ea616f86e30d5a31d20dac6850f12228c6b98d6b195a310463e89f5036a040c24486ab044242a421488ae86671acc2ee8227a7e20de49a4834f27d2011c9f141d79af254fc6814125824a15ac0eb8bd5044e16ca0ebc1d7024b049419983a8877f1eec5eb43a9860a052a199c125066615ac0a88d7b0b6616443dc8d7e866704940a8833286871eec3db8d7c866716cc2b587bb0f6e16446be43058b2216ca092c12503ae16cc2b58bd5044f0d6c0fec15d175d075e2d9815b8ad60d6c0abc15126bd054e0a98d16824b07f426681250e4e1e4c3a68b5105c648da092c1fd099a1c9c2b585b3024a055c94587511f220b8c3cb815a82af1334393815702b7089c11a41578abe00149c2857d02ae1a943db8bd917862f3c5d08415095a4c2c2164157800a4e1418a857d20322fe45e28bd117b62e8c25692c70e96043445688ab243a225c28083fb02ae056c0eb8141069e0bf45c9874f0e3e0adca7841d787da1d2c4c0897d0ec61e143c089590c121d3c2988bed11361a8c2f681d707ae1f0a092c74102490b8e002814105c61dda17ec0050f2e0ecc97441258ad6049417c87b703bd0be62b582ef82a209fe0a78d08824b00142b581fd099a1c9c9c2827f0ad64064092428782a235fa092c0050e4e13349c2856b02a20c546a98cdd1a6a0434143812505d70e3463e4287862a0a1a092cd5319ba043469a836106f604944f38c411de23bbc6d4842907510b3e66d8d511ae231ec8ed842c84ff1edc0a886a5062a336cac88d331aa210b448792c304fe0a1e1438a111dda058c8414287862a53dc099820d13e2031c47e427f9a660d841bd8c3f2ac6579a13ecc37185e4b1c620426b856e0be2133cbf9178a2f445ed834312422e4a12fc23717a216045ed42378b0616145e341fd83fa15ac3c387032ba20644113918f046b54345da42278f6e24ba106c39f123507f63c387032ba207ee1cf8399110a23020fac5832b0506461cc85e0831f07d47c48191031e3dca0fad3232135073e08788ee8393062c4bb41b99dee058c811414d845a1a9a0a5c14b26b22fcc3da8bf08297151cb0741378e721d0c5e64133a91e08d2092c92929ee029448d409f86b622c4a7b80a5013d043ea7b80a504c1031e37e84f2814b0474a6b811e813f246c1ad400787e2001a00bc0171f21027624884c0813714cc0dc409790a6208a008c5750021025618e83048107102c0e4406186f62572024c7970af1011e2ff81ce80231a541e7400b8e4e1b92004c0c70135001604e8004800f10cc064950b111a123a002c047000e002416780050e021984334870d0b7e19642e0800b0b3e16a403085550f66043c36c8073002202542188eb70f6a222a023c0830016001c00487010cc219642cf85a90f66043c36c80470021001e4308009021e020c02486610016001c2058659012e26ac36d4097812e027600283bd0012027a04bc6610e0216743d980110cd200142998095086e025ca7b8482812f0b3c2df85c10c3e372a04ac2cf0b99020e0058061859e16fc32c85c12c824abc31c40498cc2002c00387010b3a1ecc0088499008d001e00585c10b86027404a8049001200141de88f10cc219640038e3d1c6210c436c82cf0b8216fc2e98d39036234fa003c007012a01240048005077a)) (q (ReplayFast.packedGroup 6 0x1264081813b0295040e24d84950a9a097c081814b0e4e121c07587810e9e1edc5f38bbf17962e74354863b2bb1040e0a58487024a040a002c0050789115e0029516889f00144fe444b800a27ea223c00525d1110e00294e888830014367443d800a1faa219c005119d10a60028952884b0014492441f800a24da172c00505c9104e00294f888170014a8743f3800a1f921e4c00508490ede002844a876700142214179800a05e2187c005061d037e00280de87530014aab43a5800a17ea1b8c005099d0d260028446868300141d94333800a5362192c00529910c7e00294e4861b001418642e3800a4fb2165c00527d50b1e0028774857300141634287800a110213dc00511ed099e002919484a300144764239800a19ca103c0050e2504ee00284b30f2e1c9c7c8864b02761a7a0fdc14f1a2d06d61a5834d0bf104961a78785024a0de413781070a1d00de2ba803682eb2da499e8b9282330cb420f40bf83ae4d6201bc305006d02863dd8bcc808f19e43428bbe806f011c05080370ad604641f880be82330fc45fc4047a4f6028401b8047176615aca5e4047808e00dc26f84dd0142046422783f3090e1acc1d441198ad6137c08c87b702b707f45ea41198b6615f41f982668143011c01b80a10b66132c2af856b0afa163480c815b02ea2f0c5ec8bcf17ea105425692c5115a1f3c93f87b917e20ef40da81bf16ce2e44344914517c60f247f0811917d61a8464185bb087905d60ad814b036a06fc3da8bd717822f345c783711241056e5e88bf9178a2f6c5fb871702962dac0da81bf128102862d98005008e132c26e858d0afa4e142b5901909be00dc2af83f3020602845e18bd9179e2e845c88743095a043415b92c511561f3c3268325122213fc5f1842d05be1d3c12686a517cd028601b80a1008d04be1a3835e814300142b584dd09964e142be858d09be0fcc08183bd0abe1edc1ad867b089e028412683d7071a197c17186a1121e242c93f921d11521f341d2833306c21e6c1af87051f76182446985cb1735040e80c8bd117f22f145ed8ba317261d2c25692c70e3e0adc45594c7112e0c945f684fd17c904061fb853124de003201bc5b30b2200da050c00510f61acc1268102813f00141d6830d072d00de2d9858d008e027c08084df0d664fc401b865b0e1647e494792af2a560e5c20484a5056206ec1a085c8806f1acc9f884df0d8602840dd8891050a0e241fb815b072e09c4150811901ca1b844a688f5019600ac252811f006e04bc43692e703e6247c2f1415b85a20a1419d82bf02ea20942528a3726b6081c45b40a1800a1acca7b952b014225340f54103892e09ec1db4101813e011c08181fb0b1a137426584df0ad61acc9f8838b077a08e40ad8151187e35ec6558d6919b60adc196836f020108e600287970d163f8413d91790ec256743898671059613da0fdc0050206011c26e84cb09be15ac2be809f077a113c9c2858d049a19ec1438349024a0e346418c5f121e49fc0a8831f195645146b441038b1a040a0dad3f1055613841d7415b86f204cc0dd4103813e15ac359804709ba132c26f857d0abe4fc40ad8103037e1ed40da81f582a2353a0dac38d0e86054461e8ca918f2572c99e4119854229348fc41038d664fc41de81bf13a6272408c868502a21e7c4f38c41195a240408182b911124b0c6b582390d1626bc125415b8d66113c243824d024a05440da409f808e056c04f856b03bd027e04f85b2810b07d4042409f86b615ac205800506b6137426584df270a163404f81fb07360ffc063941d04a20d7a205c15113a9087e6bc85811ab9056e2d9821f02b50fce1a783f30f09101e0a88d7885f305441a1415b85f21edc0ad43f3a6920d3c49a8705070212940ba421f843e011a129c37907d1087e2b585b306b605441a18005099613749c284df024a094c47f925b0b1a087c3db8d5319ba0adc175874b021a471c18389db1ae5094e33c855f2612087e3db8cac83531eec6a4412586f224d2023c3050ad616cc2c6804681f31ed45e040478abe049402380f9043e2f0c5ec841517f202fc2af8bd90afa2f3c25685530f9e2444456927f17f204dc2be86b327264fc45bf8b670352094c1508be3172256ec370421f8abe049402380f9043e0fc611a87b507b32f5c0ae8bb087af1a1c3428b58844f05745da421f8abe049402380f90d6615f42af93f10352094c113821f0f6a0dc65b28371171d089e5dd8227066623e445387b517822f5c9638bcc85c70e3435086ad0dc503e6393887b01f212cc3a894b71f220b8c01d43cf92622d5c1b38b5287632e9c1b38b8481f303e41e743a9a7e20f5a07cc00510f61c9c07c84b30ea252dca118f9081f31c9c227857d01f22fe45e18bd917d62f3c20a84ad11c2154a113cbc517b62f942518bd081f3001435985dd17761c9c227887b0afa4d749f88227071a1a8410f86ad0dc6242c45487cd06660d842f0878708161e1406383ad0c121b4c1af80f90ce235641d2cbc917a657645de433389121e7c38f8b88843f2f145ed8be517a22da438e821f16d50c7e0a88c3e808f49ec023411982a234d2055d4f7015602b4130802300ea04620dfc00507160de41d982c127d21d841af8fe1037d02166b185811afd011e09286b327e215ac042804705df0bbc18f81511362341a18fc151029e) (q (ReplayFast.packedGroup 6 0x34a41c98cc905760c5c90a885b24b6217490e82971a4a553ca088d20862f074c69482f919de0894135429783a634a43a687c705f233bc64d836703a634a48c780c32822349414b8cc885f3074c1c78d2883a7074c3da84871a49074e54287b71a46074c67789990c36122c13ac4992581074e3db8d2319921d1454282f906720a3c15082b1055e31bc24c81d327261ed42be8d250a4617ba0e9c7b71a46332461282210d5a243c8de827503a6076418b8d2086731edc6918499071a31bc3db8d230dc2268c30487b71a463324542861b091618842d88d210afa4d0218bd29313450be63db958b1a450a5e6908395065a192463742959fca005a135c39518dd081e3a887270966081a02bd41104d6015caaa815d17a509ae135805707265554146c15d173109ae135827f872a07da135c26b00ae0aeca0d829104fe4d645b2838527020e1c8bb8715171e20b45f088d3267e4ea446382d3259509fe0ec82250d560aec13f94dd0c2609e6466923b0fa2064c13c427fa83645845b1426b8e9216ec02b878f28360a44111839503ee1aac0ec943104d61a2413f8257051a195420a955517a90a3615d87d1109a09e40c9830a84af076412b427f84464d641498317066e0d848bb8be084d707645df8bc104af53748e894e080af0e3c5d6838f00ae0e4c5ca4057871e015c9c08b5728362ebc1488bb10c26533c2bb869325a60d845c18bab065a09aa11ac2250e8e076437740558e4e01520fbc1f722de2dd20fbc15d11b506fe15588290a2e0ea2081c5330a8215dc969872d0f4a1e8434d81bf2c060e0c32e83db283607dc0a8827f0a8215dc96994310e5a1e943d0869b037e580c1c1865d07b6506c11a81510f72040a11ac1511a0634bc0fdcc3b194e0a5c6b241f780060e4c9ac914702a2340c61d8ca72b2a35920dfd2d3283615042998527037e55540018bd517964d645ef84ad0b721c64b018393175e2e742c0886a837f15042bb872d0f4219740df960317620f6c1ef41bf837e07be2bb872d0f421a6c3d292d32836580c3dc83cb16c62f7caa08bae837f15dc39687a10cba580c1ed8234826f04dc5e8873d17ed056e37b870909cd02c62ba841908b215d420c868f0d662954957942f01b602c42a181a10845048e1e78362822304447ea81971eb504460c581891ebd043e29c853d0a250396a868bb502a2342204fca2d051901060208393013d032e2cb80168157073c9138481043d02966ba877925b1027e04f80170b46165c020848b0f3215ac2ba84d309aa131405580a50886198c336847e81570984052d4f70149027e00b85a30082122c2a184d309aa131429f85130c220e2c29f879907221acc95793f10cb6027c1c482bf0e56174451c4041808200b4245856b071e489c203879905f2052a052c14b04ae26fc10f4041805a005c2d18597265e122c2a1856b0aea134426a853f244e010408782610ad2029406a86bb092d0106087804103760294001815a80834cbc08782610732032c43b8123014a1aec0018395092e4d6403b804103de07dc4188767292620941fa8110814b1e640a589bf03f500b600b8597005a168c24585430aea134c262853f0a26184441c838f0f2e043c03081bf21c20eb41ae82070ec217c42fa8478805b15ac00b85a30b2e122c2af85430aea134c26a853f0a260ce4016932f04c20e5c35d848f00ee125a016d1f90d16196c1ca898d04e21844304851310721b0c293932f01561f8406580e52bca02040f9862504360a543b0802d075a048c41d82d106c222d405287bf11fe1c5c39d88bd0eda289ca8683fb1a110ce699787ab072e184428991f90cb6263413887ab10721b0c05587e101961ed407295e5010207cc312821b052a1d840168123106e0b444278339104a0f6224bc0b9004e024c441448f910e296210fc48f043d101e2038bf287f733d467f8581258e4bbc1fd448f8b0616146a6448b8a82005a237c1a7064d0c1624c830483cb1a2c237861d255e18b42fb4097897e079404b44858d7247aca1383e30dce12fc28544838e7e4e2a240c581133906a66a581a91a8911de063835e8373270c60c40178aee00dc24c81b9024a005c8c79455044f0f64113815d00bb01745d943df82ba2f5a113cbd50f762f620dcc38f002d049600b9455002e0e3c0ef8017006e0e3c8c7849902a2040c3dd935e8207053c6824017824a040c00b856b17b1005e01b8103024a0f7c00b84990ad626da00bc0370372166400b849d044d06e601b8103024a15ac04284871aa2166466d810d0aea06e21efc125020615ac6bf43c5855649d20c7c18f0ed212c20fec8171c75049601b84990249073e9138996824b073c09280370b32089c91341cf824a040c01b85990ad635e41138342824b15d409281030ad62f543db8bda824b073c9138037093612540e7810301d6157c2b595d10e9e1edc6978d4d1ada1a1435481570de204944859367194d073e01b81030ad635e469a849b092a0d0c24380eb19ba57443c2874f0c1235cc0fe827c8373043c0e78315037107f60928cad2be2240490e88d305d5005e01d8f910436005a081c037093215d40a8810317f200dc2cc855f078a2fc43528bc3179e12b42bf874326024b12081c575020605440fe8036878b052c113c72700c63e441e983de83fb089c24c87b703f9040e0a880370b32) (ReplayFast.packedGroup 6 0x6c8c0804f0096013417d43f593760334032801b2302012c1d4838d00a2013c026811b07160bee17d8a551552026476581931dcd0ea6a0d80cd029e29da1c3c7b715990a6e3db8aec845308a414d86b50f590c6e028804f0c3a180a186c127070d0bee4f48b2703b2292214bc04b00a256742088a550d6607ac54b85bb0d520b7c8fc93f11216272c2158994835b08844f2409f8d6a027a0bbc735061a12ea066c0cd12f6015c148817706fa06b20bbc0cd299e25ea08ac39d299d03360668983022a1edc4b6411580a2012c95a80cd130604544a7806302ed045602593cb0229083e028804b009a207a0bbc7b512e904562be80cd130601444ab8a55129657643e787b5122225d416f811b12c903360668799072624fc1ca81f7031e0e3c4a286b712ca07644b686b10f260194027804d2b3e21644a783a9046a04343c18ee7205e1b5418d40cd819a1eec4ba40cd871e25140c6874d0d6e2594033806500d201ac1c98395269224fc0fb8177127502d6a49818710cd003e9be840f23ca083c3ad86b929c612cc292813d0102003c23d80b505f5003e2598525027a4df429b875b0d72538c20791e5041e0204066849d001e4d4431f873105f103369be91e5041e1d6c35c94e31cd6045425f853d0199044e9be91e5041e0a5c089867d09090c6e15d926d06364cfa1ecc38126861ccc78e834b22850f3e35686f08797166c06543c5832a411a1e0ca3713d905e60488178877f12cc2904371a09e061c845411184c20edc08842f985f21434997431b8c122682172c379058224aa136c7290c0a4d2443d82e480bf1c9c2a285cf09ca017c13681e085cf0b9c1b8413982724d1c18d811687571bd44a4438783f20c0c1e04385977205745d240e985aa17cc0744383993e16146564367881a1a021b1d10905aa4032156c1030aee16448c185af0b561c0c9e9813f092a042401587ec84bb068c0d08080842f1b5c2da41d389520ab20b2c58103a5018e29d875100c64a2c37d87fd0f0a059437084a7095203aa0b2c1650a76018c3c282170ea24a2c37d87fd06aa005c2fc825c82cb14ec0318785075614ec03186e10b420d8a031d1b90ea20cdc43d95d102ca03f42c6806282cb12cc393875102c90cde19b887b06671a3c20c86b311960ccc219942a86c70a5c30d4337894215d434794b486171ac40c78858806f00dc2da4305868a0134027896084bb1e141d585b4831f0e7c91b916f005a0314a5f839b299d048e499812280ab150c29f8512805b51540628305005a0dac1b6805506da0efc5ea405585562d72016d251060a09740628055072a0e4c1d1802d031e353463b8235282235b2182c15d01890be61719264852b0e7c7c8425d84ba0ac41ca83a32b3e164424c83052822125c200425d8726451c02a83a3031f49442c8825c818b01541cf839b07260e3c1d180c5031e0a5491b8cc2852b3304a6787bb198909760018276831f1ac40c78cc5241e1e9c37a8294831f567c016c02d093223920c6c53b00050316062839f246d03161b180c523c6063402a839b07260e8c3c9802d04ee16c499784410dda1e7440140c5831a01541ca8393071e0e8c147941122fa2eb42c8820b03b209dc062825d26b24944997818f0ece0c2a13bc0170b5d09769288002841731a40d8c7bb18cd06361c791830eaa2eb43ab87370dea0e7c1cd839507460634155920f184234646358cfd04420764355810d05f220bc92d88c906121d9c2f6418d871e460c3aa8bad072645f43d8839f07360e541d187ab041606348bb8639106206c412e8d0a831b0a3c68c8c6b1a2a063430980af04ed082e8c187af0eae1bd41cd839507260e3c1d18793268e0474353938704150976309860b1a19082e5d9831907fe113c12e80db1a2a31ac68c864f0d4e308442b820b04ae1ea2185c39f074649f20c6c6ab03b2179c147830b065a1da43b3827711a6063c46687d105f208840c6906b018a0aac3698c2126ee300a0c6c18d206640dc1bb80c510ca1b0c3de430ba0d23e5c0c69030831f076419b4055873e0e3c1d1804d00960c2c44c805514e2063c1b1c7b123050cde13b906f031a40f202ac89900a90c2e1cf839b072a0e4c1d1836306160cdc1488a4906da24fa19bc30b066e2924ac3806500d24584159433794860d9c1b589f313160f143dd8a3c86171adc035828f07060c2c1b3836b06da07dc11283851642284c4da83c526b246ec19b9343160d0e16185828f070e0aac1c24387844a26a493681d90d560be4417876726dd0e16032806900d60acc8dd83850f7628321c2c225009e4d0c3dd8b1915fe07643068439031241ba185c06500d20e1c185838513d10e1e0328069164e0e16396920f270e0aca185c22505761d240ec86ab05f220bc92d830b009e012c1c2438385761adc027804b05220e0c59389e90e920764355822505f220bc92d830b070b061c0c98f7a87070db40fb836d0e9a08941c1874903b21aac17c882f119217b430491d287071adc4b24363809a0e8c1cd804b0b22200a1aeca0708250ce600b85ac862f166c2cb812485f34acc1d64297809a4042135c2971a4609ac69481d31a4e0a443dc8d24852f074ca0d8d2684d7074c6938291071e3494677916125a6506cb028c251a3e348c3ee8c9a83a70be467781d306da2eda0e9c1d31a5209ac17c8cef03a6))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c8c78bd087df0f2c02b8bd087970f2c5e5941b179e1ed45e68239093200de2a0803687970f2c14887b7179d0f2e3dc8bcc877b169c00b43a98b1a55f21d2d5f926790e1e43f845686c70eac193420ba65e4d1c9e941e7862a4cbc08f811d08ea139c272802b00fa4ca2016c1b106c61d8c016820b2c0a31aa016c02d18c206c40f38c6306c61a346358717070e1a445fd83a918ca16041d28b6a87530e1c1b181b10d1a31ac3da8c6d0ad6569a1d2c37503ed0e1e1b181b10d1a31ac3da8c6d018b0314957402d83620d8c3b19403005a31aa0d8c36303620e1c2c58c6d074a06c41c3858b18da1ed41b143a58f7231aca0d8c668363079c63181b122de160463241b198b20e9463581b118ca0ea463092a70e060d8c3b1820b0f6a575463643a9874a31ac1b183a918b20e4c62e82b706c60cb40f38c63074a31ac086873d060e211c3e695f103ed06c63c483630e36079c63184ad036231842b092c50f6a22ac63683930d7631749c88bac83630d8c3b1802d83620ea4358802d10b106c60d8836287531ed463643a5a2ca0e1e0fb815118c9079e1c38c6b074a31b43ab858f03cd0e961d28387283631aa1d2c3630f72319a1c3c3630ec6082c1b187b52b3e31b21b1cc69231e0d6e243839685db095414342c982d6422a07dc2c905da03ec0884311862212ea19ec36322410ce64b7840d27e10c6e19e81c109750c5e3af841e860b01042da411387c6163400781130a39003e2c6800e85f72f0c02b8bc4801f0f8c00742f18cce197c06b827a85d31a449f880051a010b162cd828e802b00541e5405f802a017a02ac01500a9032e00a80ca8537005419c4277802a09da01bc015006d097600a825c852f005418b41e5802a07920dac0150369043e00a810e851f00542454017802a005a020c0150081049600a8124850b005421740bd802a02f2125c0150c4d091e00a862e805f00540174145802a0512121c0150cf908e600a861a809300540244019802a0062119c0150ad908a600a845a841f0054121420d802a105a008c015002107a600a86108397005430341ab802a5462098c0150749046e00a823281d7005424f40cd802a17e2052c0150589020600a844480df0054287406b802a1782034c0152411019e00a85b680cb00542b44051802a153a026c0150a59012e00a852880430054291401f802a144a00ec0150101006e0758015802a02940338065003a006c08180210b6a12440538229003d00862bb8015802a07a42a081ca803f06f4066401583d2029400a801f00ca0144025804d03960c1408d81ed0b3200842eb8347072e0d6c48d820d073611da010c02103d20054025805100360334052804d023607b42cc81eb041e072c03280a700d22104142816109ea472a034c727009a029402580150b3223541078763003e0334033801d00d201ac08484df0b7a0d3c4718a470f0a04c431e85c70bca01bc178886f0c522274368411b814a012c026801b019a007410781e903961d8c03380650abe16d424880a7037a210c519810907320e6c1f682d1148e2464101935a804307a400a811b0b1a008208dc11b00960294026857703d9046e08d81e90042046c0f481ab0395046e2af8239048e07a400a858d003e2b4c08d8ac084730294066806700ca007400d80a7037a08a6b02810883d3164400a411b8f722b1a052c0150b1216442d0804b00a207ac64a801f014a2b8414d8af2814b05440664021803e2b041c38ad2802b45bc00a801b019a019402880a5014e08a417488530236019c00e80210096013413085a70d7e042464a81cb26920d3c1d5878521be0b940f4401580a2006c03280a504520ba4429811b003e019c025804d00d201ac1f7918f100a09842d39183114a1bd41d0839d24721e8c00a8b4084530144025822907de0e3c0f4422980a2013408d851d04522b4c2c1916f156508a62c2858122de2bca0f4c0cd02a2053c52e41cb803e206c0e58b3882370144025811b0b5211ea0e5c01f244e206c598411b80960134130401f8096014400f8a570b420e8c528407181be467a030c34107161d8200fc1cb003e0334025804d00c201c4557856703da15ac0a88af280e301940e580610472006c19b80712302046c0f495472bd507a606685751085046e5a48a4f00ce012c026806906ae28841968a4680e3019c03481cb047208a41cb948f06f60aac8f340618472007c0308071066e1ed4521407184720184025804d003e0334514856703da15ac0a88a3080c3012c9e5804b009a0184038857503d901c619b801f0f321ed40384061803e0334025804d00c207b42b385651515018600f82390096013400d8065014e018412582610afa1ed4028859903d22a8c08d829680c3072c1148061072d092e0668151133507a63a2857d049607a4066815113a1092e0668099003e0dd4342856700ce0194034806b27260884487890b25861f34125848902a20a3c57395c915b108e61c580cd029e072c00f889914fe1ed41828a708397164452b404f8d6208e200fc3a923ae0ea400f898900c1007e1d4838f07520e2c5a783a9071a27a41fa8b410e721ab44dd80cd00a2013c00f806905f6180c18d88f32bda182458681cb159a1c1438c86f1121e243493f88bd2632534c50c83bd06f20bdc194876d0a4e0eac2b5815115d90bee4dd80cd00ca) (ReplayFast.packedGroup 6 0x2d9c19a8b630f762d943a6818d269208ca19ac13106162da2098c33502622d8a19bc7b516c90cd619b941b16ca1ed45b34131a86204c2192c38b17450c7e1928b8d066a2e4c3db87b9063d0c96192941b17210c9624c833517261e643da8559047200da18fc32517210a3e11c828e846715d4ae8835504660c7c02f4335866a45bc5c3433582ba0e3c5c142478342068c1d182470dc100b6aeb802c864b0a442ac4321aba2067603d807d03390ab639686930f22111c1a084050755067633b83b4805b00b42138693033a1e4439687a10cae040c19085b50b5e1ffca37846903f706740b381ec805b07ec19292cf06fa15cc19a85630d264c14016814f183500b61be8361052200b40a78c90805b00b41568d6a805b053c6828d090c2e0e54814802c83f70c94967837d0ae628942b18693260a07ec6814335866a4b3c1be8a25064a1a4c98285632aee158c1ae87b91ac90d762b187b9138e340a19ad2cf06fa0a4419285630d264c142ac8573138a3412192c5eb064a02642b98442864b053c2138693260a2894192833527360e8c79382910d8e1b2c7ab8f49081a532c2d4896906831a4c084802b09721fb219acf030fde56cc3659094864b17ac0a8916f1a050c8621480ad01b216d2186c6b304f509b61a7821704da08e41d6426d84e20de41368735250a0c32136d35506f2463c1388621072e0d3c39a887b0ea60afc136835d08dd09b63a9826c861b463c1cb42798576089435581d904f2234a13ac55f04e90bc64bf835e80f31e4c208405f80f2017a173c9d31281093606f8946837301fc0dc41e5849a0792169c79713fd0ac633782f085171ac44b7422b81b60fca10bc3a305620abc1cf8021002e085c3c2420f8d1e114a104c06f04521e120edc20f00de16aa0dcc731079a1dcc3eb41b392664e6c0c0ca0f12b505e649c893d244e1ee42ac83651a3105de0c0814a808b039402281de82c71524318878482631edc5b3412f8dfa076a076cc0b13a61ee43db855906de314a06fc0df06da0da462740df983e0dd468a40b7975216042c18bb524a2014a052c58f066902260198de70112062471b40899bce02240cb8ec081131e443cb879503be1e4c07286ff0cc6196c37b859f07420e8c3c091a9244d01b69a78c16806700cca7b82cb2932164c3cb87930f2a03940ef9547008b1edc0ab40338112210c1cc808905a623ec1db80330b1a05f2019c089016e00cc23985b0806702244f682d311f60edc2198127016e2644a6a8045014a0fac03684f5144613640c389ed10863c0c01980c90366506411587e680db0fac04482d311f60edc219812701da01144218361030e05440a78f03156233dc064830d08820a2c1158c73122e5064036837b186102de169808911f60edc234817c814b424c0b18f46812311ac1e482f10649022616980d3027e0e84a6a839d074611141db8331041202241c891ab01720c9c012802301221c0c0848177014a0e1c098832502f216ac0dc84d9123a0c840a88d2e814b0b4c069813f07420e744fb8089072202e40118109088a0edc10491ab064e1d743a98093004e28d41d18657015210bc1ee83ab0b420b9c52680a48153167c2d495c4814b237c48e8a2e8113034c1d082d3027e0e744fb8445076e0cc409383a329aa029406f842f07ba11c42d0858d0b2211cc21c83ed09ea0f8416882f701120e340974089885e0d041cb8215016e01a4044826b09f2080c054876923fd0f86069813f0212008c05c8151029e0e3467b43dd85a604fc1ce842f088a0edc19883a113ee0e8ca6a85ab0486119428e843909ea0d0410a82f704ca4b3c0ca89cd22490d06217878511be1dac0fa41b9881e08542fe40df81a604fc1ce8445014a037c37a87a50b52167c1db833107460e842a0853f04ba06e410a82f704ca042401180b9071a24cc0ca91248373237c4c3891d0fe90296069839d088a0edc19883a307421bf4382871108961f1c8c18341087a23141cb80e50fd202dc05284d90b3e16a430c8321037206541204321832a1852052c0a505a21c1438883410dfa1e94217921108720fb49ad87b503bd0826069813f073a11141db833107420a2c05c802500460424104870523560b048c1839684130e7422282f72bea08240d38301064209742f383e100e20f9c21783dd0873445c0b78f4687bb13d41ee87c4845707fc1018439045627ba227c6ff0e12147a222cdc702de3a52221c14f0c851106525906c8873419c0b18f1488673bd40b19020885f3d3c0b7911e86630cc477a4423881e1a02198c16f20990b4e0de839d12b6209c0b78edc834b07e40d282d309da214419844198baa57ca20bc34b0d320bda19ac75723e50bce40683348167022c05942e7881212ec17382150bb61d4c17944118e4e4d2c3a6844a880f12cc1db8a0888030e3c01643fb8e9e18848e943f597622d942ac8be10f1e088c323885d27290fbe2d183bc8097008400b804a87971dfc3c082150a96097402683ac8763085412e40a1869e1504ae885bd0aea24d43c293e30756041cb16821500d1014e0508bcb07962f445d383b100a60fd45e643b187962f440508bcb0d620fbc5e78793174e0d841d8836b16b6074c19c872f039606fc0e0825c87eb09fc1c98b970576568442e885b243a496caa794111791014e029815d178d02861f78bcf0142)) (q (ReplayFast.packedGroup 6 0x2c03b9428818705745ea40a583e202940f186c3018615340ae838f059e0172061c1f1014a095c061945519b1095e0f8945504f21a8c15a825903e2029463c838f04ae341213cc1f1014a09e4a088d6e856b0e540f8425983e20e3c12c8279a8aa07c212cc1f124a2029467d815d1a9d095e15d91c704f2076442586c7239d07c605281e303e21edc361814b02a245bc6bd424986f6095a0f8c0a503c609246d181f10b120d0a0f8c0a503c61b0c0f84249814a1b0c0f1814b29d605446be40a5814a1ee401687bb049245bc6bf425784ee0e8c0dc42498d861ee401680a503e305440a541198b1a09da085c2590491029605287b9005a1eeca2a94be814b1ee401687bb014a0e4c1c78cc4814b0e5420094110a320c043dc802d0f761b0c30981d92a92095c466884d071e308408c8c97070207c405286eb056a0af41ec8d0f0c724ea4866818f06ee431c431881309d9029691d91c70216029467e42fbabc23682070c40d01c20072175c67f17bd0ab60ca81971ee90a467d281932091025618a937b0129015e2da930500ae078c148941b055a0504a6583c08537040c2bb85ab0b5e04fc15641ef8a060c5a0d8d0e502de3ca202bc02d03de078a016d2d30e5a580c0168057176a078cb02831f03620a6c9c08b6885371f745f241b1a83600b402b8bf2805b00b40d84057836200b402b41b1ac0606c414d943100ae053c9698cf2853706c4a1892d31a7906c6b01829b036250c467a41b1ac0a0e4ca18955519e2078c6478cbf065a1cfc2b7878d0e3216e41ca81b106562eb4a09826b021a12b4379848285371e64a18814f05f5078ea1882912c06078c2b982ce83c70a44a0d935925a65814b01872d2702015c5e08bf722de1a945eb841507e9044e2a0827680ff14ec13b400f8b1a044c8f283e3001e549423d851d03c60a6a03bc07f00ee1744174c01d041a1c1a16cc2c109320b4c516835e85a7126402a80aa85930d341a5801c8573086c383405d80ba2ec2155c765221908b6259932705724d1a100c27d2ba107f61fb848c83d71aec928841c839b3e6c3658fa6838742ec85a82d921f506e6018806b01b208b43cb948f06be1bf4382844b03fa029c01381b900fe07ac0e181cc83d701fc116835f278a1a5c0e6c3d1025d06e603580d903fa029c0138031045a0d7c382948f0f2e1bf4225838d29324fa40dc93c50d2e04bc07e945703d506e606c80a7004e073410081b904b9080686f812e83fb00c4116835f0e0a523c3cb86fd08961c445b6806a83bb48e42b8935880630e840a3806b01b208b40ee93c5006223ac34e8697004e008c1af95990212169410041dd8a82051c1c5806b045a1e5c040948f06be0e3c2d485a50dfa1c14b0186e1088e077426181fd12090776b01814a810308540404183a0b64344181910a80d7060c2a0806a8307060c1d081dc8307060c14d41f99946161465e41dd845a11dc035418380d6060c3c283a104ed06ce1dc84e483070994116953500d6509410a840d0c7a1d3c13b80bd0f024fa41e14177840607e4862406b845a01ac382835e82cb0ba40b28d3480f745bc10f406ba91e05dc116942504ca4fa41af806b039a1bf403d82fc82ef0e2c1329425117608b4a9a81b307d20bfc3008639071e0b4c0c1817712f207720bbcf3721fe05dc7fc418383660fa4169822d2a6a0e3c0a5818303fb1b7465b92271969060e0d983e904ca509445d822d2a6a0bfc300838f05a6060c44587671401060e0d983e904ca509445d822d2a6a0bfc3008639142e3d0c8018641030644741f7912683bb20b4a2e9358836708b4a128265229a0d7a0d5c3c521f903b6a0a81aa803f0e6c00f404f8f26013a00fc1b3074603b418c81430a7e007a0d9c3a301da16d425082ab0fde0e6c421416189aa005a088c1fd0222058416440ed8746015400b4071873a45bc272820103ba0bac2a0807101d906a62e681a881db16a42cf83a303661e5c1af865f0cce28b4438822d0f66102c0768180836716a42cf9183013a06cc33d804480e3139429f81dd04021cd42758709028e068c00e834b073a01c2175c10309c90ba62c2826a84fb08e405584a9094e006a13ac23904e902ae00b85b480c30d04042825f066a1614174806109220fbc3f78d3513ce159c13e838b19ba04340f38ef480c30d04042825f05d2063419a85850afa08cc0d081a3074602ac10f86b3016208e412386e1107211e469a8d6b0c12141c2b38625074a52741c184b700c209f2055c34105d61b0c055808485d70d0404282e906ba097c0c683350b0a34d42be823306ea0cd42c2819506d20e0caf8890125865594175436987460de41c5939906c902ae2be80aa85d30d04042857d05d2124405880ab8aea16ac2a080aa85d30d04042825f066a1614174804107de0e8c1ae838b06f633749cc810d0cf6087c1b28373291e0e0a1b2d04b0d9640fa1aec3350b0a09f2174c3350b0a09f41a0808504be0cd42c28d350ace1e5c116838b06f633740f393e9021a41341b98383071a0b04afa903913ea1ae42de82e901550d06a1883350b0a097c69a802d8aee00b219ac341043e0cd4a0d8d5086830d0419a80848683354c14889c0866b354c19a87b7043d0cd66a9857d093208cc11c89a4846701042d8418d831a160c2c28c30831b31042c08c36826304c45b487932862) (q (ReplayFast.packedGroup 6 0x63c3588859231e016c112879309de05740ac815512a225545eb8717026604dc90b933726ea0d845ae831f06720a2c0e981bf0762072a09bc10d0e960aec3c7885b10be496c257880726660c1c0ea8273065e1f24179819a82670e4c0c7800103ce164482140c580b6515406140af8cf20baa007c499001d02762a0820080bb150413e405b80ba150402e809d231e2ed416b80ab0472016a04ec05d231e2ed424c8137175d01765d882d7014a1ed402e8bb502662e941ca81f707262e540c782d7018a1644a08956b093251542ec8bad16ae2ea405785bb0d56076420a809c826f1edc16b413386162eba094cb5d05de1584094411584e63dda07cc2230d0e09142b0885d12024aec077c6eb07f903b65e6916f03e902a62b28cca813b0884215955c8133026411640978d22074c13d80ee810309b4af1400f812e003a02cc7510e4e0452012c4990155002e0d185410b4a13642d4805908aa0094264859f014a020405b85550016097c30a8bc501f20af2005c13f074616a437085a50b3e02dc35d91dd091e1ac40058215073a02a2040c45517962efc30a858122a22f5202cc025099213642d2859f0aae01640a5838f044d01661d185a50b52167c09f80b70dc203b4040939b00b25612017c435086e4442012c5a50746009426c859f0139009609b839d027e029c011810902661354012802f2736167c29f8541003a0b2405281c10636561428b93e326b21ecc02b81d702a60e5a09bc39d099204fc2d483a1062a16942cf84d90a7e150400e81eb145a20e468086e10c4a15542118215031a09ac0b28241026d0596264859f0b5220e42aa813f02ca477435880a9a7c6042401580a882cb0594042413783fe309c61587b50aca16046178183072604da0c6c61509f20da40c6838f08850da604c83a7097a08ec79f834d88623ce20f5c541014a150429f84d9062a13242cf85a50b52155c0f58033069a1aec1ca849683d70da40f5834d843e12d41a6436983d6087c452406788f6176403395c280c302142b2806080b34e6c06c813f00b2029a12cc56b06ae073c0a8814a839f02940e7825886bb054412c4357814a15ac1c78157044d08a60a18228839307241b842fb8f124d3202bc05705f5089e02b8226806f015c01b405d80ae01720d4c057035107e602b81f8808b015c02241df80ae077a0bcc05702f1037e02b80de852f015c14b412380ae048a092c05702490b9e02b82e6810b015c042414b80ae052a1a6c05714090d2e02b89cc8687015c4f0434180ae24e2126c05704990cd602b887480e7015c039432b80ae52fa190c05718150c5e02b9018861f015c5fa42ff80ae346217ec05717b10bbe02b8b6685c7015c5d042d980ae2f3a16bc05717650b3e02b8bea857b015c5e142b580ae2fc214dc0571aa10a2602b8ce884f3015c6d1425980ae35da12bc057071108b602b8cce83ff015c616418780ae2f8a046c08d0316061c77b41f192260c549bc41d1a2de097a0e1c1c303a101362a1853f009907b602b82ee83c7059c0b88dae83b705c477141b382e23b220d6c37905b1054e913838d02a5067e01981ec82ef015c039845926b1025e1d491e507c6163404b4141a2de304c0a88b54826f0e3c608945502ba304a098c2e327fd04ae34481ac825304c45ac4121a762001208ac22d077d040e2dd86a90489040636f93d7077903be24c928f2b724ad202bc0570aee040c08a85b480af1cb42bd83ef25a6040c02b81b309cd015e08183ef0f421a6cb028a1f0536168402b40e582820c8205dd5cf0f0a50841d540b78b6216ac41c8665028e076a051c4fb220a440a04dc5850b060cd2023c6450d664fba016c2d7063d00360168bf8800300048c78001002a003402391dd0eb2478c1f780ef0b66026c1d090d6808f029435d8be726b20e541c981f7173a0764862932d2a96435c3b390f6801b029400a80010d7615ac2ba8577001a2f9c5df8bd517e20e541c9804703ee2e740518225071e2eba051c4150f1a477a006c5770ad600541f780010d7647748f188b30eb20e541c781f700a6160405b8bd917322d741448bd28017086c247919280030fbc00a856b0aee002c0a586e1000203941d0821b002e135426284d30292221c00e80bb04be39e483c8ff10256067c051880905a21fcc1ab800d061e410a072c00b000204dc2bb856b0aea040412f8391071607dc02980e5070a4e4c48588a902421ed4497412197ae4b1c5fa41018002002c1f780150ad6097c86b809b01df169499787e0813716cc87893990ed2410c5cf810d179900061f785770016052c51686e1002a15d429984b30b66068c0d083a1048e03bc080939f0a3a03f4a79809b073a561417b810906be048c0004101a68e4c8401580290dd213a48ad83c3063e0e7423e40ef8aee002c0a583ef002a14cc2d981a303421b84259875f0a3653cc5168575074228ac0779537255e196c1c58407083e0e2423e831e80170fbc2bb8037001603261d08f90801715dc1f780370016121c9cc400b8aee0fbc2a08037261a1d8c00a856b0aea04040d1824b001603bc0644101824204fc12f8ff121de43c4080904281931d8c01f8541090e0e8412f80e721de43c482190d71e520fdc09480c9246605dc0ff917f2161002e2bb83ef006e150400a847b22f2527420183a103420e74015825d018e) (ReplayFast.packedGroup 6 0x15240328397012a297c07c8165067d004e1d1801100960e341cf81568023012c00f839b0746004405580e300260e3416084170565004e1d180110156005c05293590096007c0c7839b073e0094059850900de041c065401180ae0e6c1d182590a66004418c801a8023150c29f80650a66096402b8013014a012c00f818f07360e8c26c824d00360e5c04a8a5f0422042c11486cd0022084c7d4802f0351015e00f818f07360e7c1d1838d05820bdc08582591086052a009c0a526b2012c00f818f07360e7c1d1801300ae0e34160864f05ee105c400810b0452135426c84550352052c05187671185015e02b801f0096004c0a1818f0a7e01941cb4057803e012c0098143014a0e6c1d183910716297c32782110d9a14cc04a824d0265012e026804b014a4d6402b801f07360e7c1d18017015602cc40c806f038e0502059c1910f3a0d44155910680970a6400f818f0095015e14c801f031e015c025c1050095015e02b82a5003e0e6c1cf83a3014a33949bc804d0156041c1214057803e0a640c783010097523c1cb4025814a015c9ac401f809602cca37801f031e052c1d18025021e04f400d838b0239007e052839b073e0e8c00f83ff063226f49ac80db024a1d9c09e89230432103c00e40cb831e0e6c1d182a10296096418c40b387360e8c06580b301aa02ac00b827708d2067c0b9813281ab0e8c0a1810909aa0134011942b108502ce1cd83a307fe0c64059829704c1032e025818f02960e8c169404b87360e7c1d18161052a053409981c901aa0a04059846908e6032c025834710860864178801a829b0a540b08217031e0e6c1cf83a328de05fc0a6801b037602cc0bd414d863a0e6c1c5835f029a04720bdc1bb0632280c0858297008205ec0fc811082ff0e6c1d1829f053a0e34010801b002e0c620bdc189049d059622681a682c305840b2838b05520a9410b839b073e0e8c0bd878502fe012c9f491b3081a117c2318467106611720bfc16102ca09240bdc16105520a940104165831e058414c835a82c3058409141198a7604620b0c38d073e0e8c0abc0370a124a920a3c2d52a6105061cd839f020e0bd208ac2c105ed042e108810a81e347c48cf404789320ccc0238a2a81a70e7408d40938596072403d81ba80f30e7403d83b70596024c03588bb039245bc2d285a727e201140ab80790149024e0e4916f0b4e045411c8a2d01a650a4049934503d9034e8b780d3004603c405c835f072a07b208ac1c9074216948b7811500f20d5a08ac0d30b4a04fc08a942904b2031c3c282f705d2058caf993e900890456069802301720e34022407b80f60d84165884307de267c03dc07b05960e8c0b78115028e0e840a04147832a3ca20a0c1470282065479a4147801606547a841418b4e02dc0ca8f4a822b05cc01940dfa7c202e2049c5a701a6002c1ca9251269602e435e8027012611e40aa825880f70edc165807b02de002c1d183611dd23bcc0b983310b4e3bc405b83a11dd502de1fb82030ed201b4011942905a24d6a036c20301a602e4138806d11cd01ee1db82cb00f63b8c0bf81611de901ee1db817b030a058481040718dc21e140ee402f805e0d32033c115207500c61ce835e8017150400580a500cd002e2d28533001600c400d807109ae14fc12e859f0b520e8c05b86e10c4a0eecaf240678a7e097401885330036002c2cf85a500f6019c1ce912502da4002033c0310a66002c00d853f04ba01ec2d2807109ae131c2cf85a900ce1e4c35d839d077611ec165818080f70d043fc80de80cf454410f40318a660e741d0800b04a60e8c018838f0f2e068c2cf85a50b52051c03d825d028201c40b2939b2a260b2c98a93e9078e008c03341658b4a051c1d083a30b52167c1c780310016094c03d825d028205660c086bf05ce16141a5414180f60c7c2a081d1029607a405b821522ce070c0948909048101ee2a4840f110e052c261807b26b20c844c24099813205020aac01f0342294c370415390f20c42018c37b0b3e00c20a2c25d04ed04de09285ae8267257c3ed40ef8a6616340a240538dc2106436f401b8036014a062c2ad114902860508f8b032e427a050c18b107d027600d935500a5006e06280ef00b6006c0ae916f05f9006e0628137029602743a7843b003602841d095d08037126c00d95d08143031409b80370295027609b81330f6e2e74062809d02962f9c0a9831f07020d3c0aa890b115245bc3e38bd50e0a15fc9638f1d01422efa0aac13702661edc5ce8be70d5210b20a9c6a902a62434216415385f612b48b78bd4826f562c04e4133813a0314243958b029504163a983450e6a0e0417093730a920f2a07cc2bf0ea60d140f8832681df03bc02d409d80b6027406280ef82ba45bc5ed409d813a030e8b782fd02ba016a04ed16f01de07dc3db87b500b6030c02d954709320a848fc86e10d1602745b28bd717822f841b583d4813b027411c876f015503be3db805b22de03bc08280f902ba2d72082c7b504ea0f7a07cc68706d61ab43da8105087e0c7c1368bd701f202c45e040ef8d5a016c11287430f1e2d8c1268bd50d0e15fc9c9890b22961f3432892bb0aa203ba062d18f014a025e02d809728aa0caa04bc27f018a51541c9805b051a1ac4138879309de016c099857d0b021aec04b8bd316ba0dac11a4133821a)))) (q (q (ReplayFast.packedGroup 6 0x6f400a80c3004a010c0dd825729d623bc2be81bd002e0fbc0f8807f000608cc042404381860094021884304ae035402681f10226029206ac0c3004a51bc021819f01a307ec0ed81930365010e0128043018501362348257004a02ac0268037014a07a2064c1bf07b5028e0e8839681171fec03a4029806a009401480c3014606ec04580150221022e06882cb2932022c450888104a21e4c74b8469008a0742051c0c3006a0094021c4d5024900d601280290186210c18c821d28de0b2c0994025874600d40cb8029073a009407980a30b4e07340e34035804a03cc2af80a301860e84014814f073a3eac87e80430326413ca3790010746169c01a812d21ca25c488d85a504061b2c890807103fe079c3b483f70c1234342ac82ff074a493a012c02501e60e8c064865b0cc60402064c3a30192009407985a50146030c1d0802905960e7403c896702d225e40db8769026a080c2ac85a7038601d40f384ab0382033c0fe8199047a26ca064c02501e6169405183a10f0a035406d8144804b030c1d080f30b4a029401282cb014600a42d383a3073a01e40644155a5a2469c02240258dee0092079c15501460e8400585ab092a12440d0825d0302042401580f3014a4a9431986e9038906069e995cf01490556051800b019616aa091c0a50195028e1ce8591024600a4061858d052e16842cf83a107460e449cc8155034a078405184710ab601120aac3a301860a5c2d080a5037e54140f641238052030c2c682970b42167c1cb83a303460684091818102124d740158023014a055405c81d88247079408cc1a303e202c405640c989561b2c0db40a3925a1b2c4934029824607c40148361014a01541a98355048600da014c029074248dc05240298146030c00583a30742048c1b081e1005204642ae80448053030c1d0800b03c200a42ab80448053030c0d1800b07420a5c06480a30f0a00a40b7804502e605ac76e841b0ab900a60d081a300160e8c0918361021207142438029004614bc1cb8a1d04c9071639384e282c70c0c03e40c983c2028a061c0c900c645bc0b183f1018506260588bc482c703240c4801a82330ecc45f40c9814a0464064801a8233006c08c80a480ff01fc052406380c6006a09dc1f705260bba090c319037a0bb4131812081df0d3c1bc82e502c601540e2825c807704ec7c8803b058a03ba0f2c4870149004e19481e4801f003c0094047808e004a0aac1550025014e02980128413083c00940818102004a059c0b3002508063618258835b06b400940e58d860392080c101002507fe147801283eb09d4009405d80ba004a027c04f002507c6ac5801283d70c3400941e9aad6004a0f3c247002507961fd801283bb456400940458d860112051c6c30145018e031801283b3294400941d783ca004a04fc09f002507562478012836b06d400940b18162004a0e9d5e5002507464c68012839f559c00941cb91d2004a0e3ca2b0025070e5168012838354d400941bf9072004a0d4c4250025069e4438012834b08e400940498092004a00cc019002502be0578012833b0a8c009419baaea004a0c8c3af0025063642c8012831708bc0094189ab3e004a0c2d5470025060e153801282ff47e4009417b86fe004a0bcd53b002505d62ef801282cb5474009416190e6004a0abc349002505467f08012829b4abc009414b90f6004a0a1d1dd002505068d48012823f1874009411d8c56004a087c6250025042e3118012820f1ad400941058d66004a07cc6af002503c6348801281d71a3c00940e38d16004a06dc6370025035631a8012819b124c00940cb8932004a05fc4a9002502ee2538012812f1b6c00940758dc2004a032d04303263e7a02bc11d023e01d4392401380ae0e3c009918f00ad004e00980bf00ca015c05d8393228e09642c0810d23061644105905b0aca025a05fc06519f202ee928805680fb08ec0d2405f80fa017a059c0112529026e3d5809a815f0044b0840a382f2052a037c1750019015e02b806f17e50166299813680af015c03791470e8a01942c1805927260b7c0fb8be72afe0e3400d40598026489c03780650b06242c454805923ea2efc96383d31795016648588a9121e49fc00992270a8201bc032858317be02bc38e8077177e4b1c0ae8bcb00b604ec00a805880ef15042ba80bb07420d541a980eb006d01be0a88065a2de2f548b7935f22de01941c781ce80cb45bc99c80a30652019403b8d7900de087cae892a50e9e18246b682df121e487446980b28147019403b8d7900de087c6a6810d0e96028c6b682df121a496c18481d901670e3463b40a38a8201bc009874f087657441aa8051060a0d4c1214077a5c60e3c681406f80ee0e3c037916f039d01de928916f017e01be8b78bd50a6e3e441d0858d026d01968b78cd70726121c0e740578026121c913405580220eb2025c01104dd00be1ac81a30342054418f878b0742057c1728379291e1e1417493e90c6257ca012c6ff0f01008603b80e0802745bc1ae82b480230e8c1cf839b003e00441578055015603341f7810701e10046025801f07360e7c1d180110026009407183ef005e0a74141820900424d2449a86ff033a02741158842805f009407180110096007c1cd839f07461424159897f082d0096009801f00224d54025818f07360e7c1d180ab0a96) (q (ReplayFast.packedGroup 6 0x6540cb80a500721e14063802100c900a61c7800301a60e8c0d181a1001600040ca83a1073a0e2c014802d07de0134129806700820b3408b8365273e026c1734067800600b41f7839d07460e2c0008195032e019499080f506be199c338847e809b00b41f78003074600040ca8197002e0edc02680659ee21b2c7b3404d802e0edc001839d071e034c1d181a3001600040208079273e097a016c00307420e8c014838d073a068c0d08001032a065c00b802d076e013402086fd0e0a0b04223402d80060e841d18029071a0e741c780d30346002c0008195032e005c129802d009a0b2c020939f02b2097a026cf6b1ece03143ce8173027500b6001800b0b560e2c0d1939901060a140524001802e000c016852700020edc1d1804d073a0e2c9cc9321005603d407b835f00ae081c05240578cce197c07981c2809b005c00083b70006007c01fc39d26f60492003c05b02ba45bc17e8bdb0f6e1ed40d28bd6800300b4293801700060e8c1d0839d000206ac827876903263eac1658f41010e00e405280fb007e001c1f7912529aa05da003c3a321ca068c29380712236079c089806d000e03ac01386e9222500fe00b82cb1e82000c0b8845100f200ca01cc003073a0e840d181a503c2031c035804102a90006001839d07420e8c0d181a101ce00b4293800100ca0a443b48039034a031c3c286cb049600fc026905507de00841b380c5003e019c0b995e2809b04d40c9804d01c20d9c10a8f9902c63e5201cc06504061da409a80e7014a015c0b58173018a0fbc03d8193009a3d7c01c84df1f5901ee0738f7720aa3f1406083f709be414401c848c80af02943b4830f0f3a03141f781c6809b080c09a81931f5e0fdc067938d021a4a0a000c003073a0e841d181a3034200b429380170596000479a90d702de01ac052800901f607cc102850701c2074a000c0170596000c1ce83a10746068c0168527009a06c43b4800100d60c3c3ce90f2809b00b4001839d0742068c2938203009a05bc004806b0149013600b82cb00060e741d081a3005a149c77b8057009a01ae063804100b1015e0b5807b1dbd01363b48203026a03a41878edf0f3a3d541f780b71e9500b600b800300160e8c878802d009a41641d0839d032644248908fb3014a0b2c36a8f50809b005c00183b700ae0e8402640578006002c806816b073a4482026c00300160e8c87891090406005c1db900d073a448419e8147063e0c04092402d8006002c1d190f10346068400b81a50d8e1b2c89d912f017a103434083ef01c2442406390cf226e085485f804d076e1744806816d005901361d190f120b20e74093830300fa448201ec70500060e741d083a30346068400580170082007c8cf803d00f2006a020c38d01bd00f63af839d07424f8c09283f8802f005c00187950f261bfc3cb86f700160e843c081ec802f000c3cb801b0fe20e8c00f87090dfe198c32d83a10016068c02c839d089e146c09c84bb29e6025a001c03d000600442108016807b000c331865b00221e543cb810100fe01040ef801a802f198c32d803d002e04042a08200807b2074a7b87970fa6078c8fd801a800709dc0018261007a007c299838b265d00f609e87350099000e13b80030a82135405280cb0b61000e01e800307de47ea01ec8dd00070b2c001801f007a015c04680850236072404980110fc201ac11f82ef025201040be40858086007c04685b307160e3c00883990b62010405a808911de22c404281f903ba150404c8343065a161413c4089863e0b8c1968541061d015e0018057003d00f6001801f08ca035402b80910cae0fbc2309167059606f400f817d007a04a4008838d0fc207dc14980ca807b0fbc04e853504ce150427283b90079000e00185af0e6a022417c83230261022600182cb0a8614fc04480d70b6102260de80890036523c0be8129011a0b0400e88210fc208fc1bc81c88113459c23085b080070b2c2b583ef0466005c044838f00061aec00d814302c21c140c7808b0ba20752044c08511de006c0af8088809b0be402683230825015e1c5838d00ad025e0528096824b0e841ce8138822705fc0f541118716007a07dc461037d03ce080818d12c50356333867104620ac423c40a1948e0b2c4f6409d814a07c2044c0a5035901862a080a480870e040214059813a007a026c73503de0be2021c37b003d00d607880110702062c02a8183036a072c055402986f606e402a4025a4a21aec1f2401f8052010c0128035009a005c1f78149003e01640d3807504364384415831304c1016600f8035004a005c26a83ef01861b240268035004a005c3bd80a4809b009401494eb0086030c01a805504ae096c131804d0cc61e4c0228100809b009402a825703e2009401a805504ae010c12d83ef059600a4130801709aa030c36482c7014900d6012802929d6010c061803504ae013407d82cb014204dc0f8807f00060182026c79304d2022402c80608053010c01280c30afa00a412b825b052e03540f880f3009a14ac05584d90e45013606180d5008615f4014825703e20134079c6ff0dee0a5c06e859d0922029c0ad802325da1e0405240d5808615f4014825704aa098c06a84670009035602182cb0afa00a412b825b03d2013606182970afa00a412b804304b60094391946f1235010e01280c30086) (ReplayFast.packedGroup 6 0x5418c40138026001400886670cbe05040004013800a0044333866f0cbe002c08080190385002e00582970001002e002801300160e8c058800501b207a405640138016000c9a3819f0026005c00d8005002206fc05581ad09b208244f8401b80064d1c005819f002e22040028013000216340048397039e061404f8075015a14540ce4017800a07d404e4013800a032a005c00502ca000c9a38005001607d40cf83a3002d002e00193470002001400880170026196c33181410015005e000858d000a0024001819f0066168403a81d90a2a027c007839680270044000858d000a000c9a380170b42167c0df83db002601cc00e8003268e0e843b4801a803b05c4779401b82e23baa00bc011000216340019347000a005c009801d015628ec05d80bf00360284106819b07b5006e2c680130006006c0868769199a159c144401d800a167426481bf0ab5006e002858d01da1da451d859d0191005e0b381da8027000c00b810d04d6158c2b3829a800b02940008015000a00dc39385410026139c02f805103c1004e00080a5000a00dc2a08015027e003c0d183a12ba2007c06392a5075610241ce82e8800b00142d08000800b0fbc03082770026007c3cb800508ce00660de812108510016009801f0f2e018413b80a5003203744c98467050e10a400280a70d2e008c07281088033000c030827707de4d1c0cf846901a1004e052918f002645bc022401380c209dc1f78797291e004c1bc88428027119c214400b83c623ea001c1110026002c9ae8003014a0462001c1110026002c000935d0676000c2c680950b4200540d183a326f604fc15f8019057201a405281e703d2054c1b14019889201d2009c00306760152001c39d00060e7424380150026048c2da4013802216741c58487014a06fc1c983db03d9003e000800d013a0e7400893e900261684007810500a5004e00680a500160e741d0811500221e5c2d081c300621bf43828711000e112c14b84e6801f0294006c3a1071a068400581a303c2031c3c280010062092c00a85a10b1a0d1c8bc81c4800f45bc00e8001000e0bf40618009001a009417780cb0b1a005416c80190036197c11881f70d5a0f3c487800f030e0084167812b00260af2010c01d02a1003e00e8007004a0bbc2dc8683048a003a00dc0070002163416c8009001a030c00d83cf2bc5006e003802505de030c3cb801d02ae0af434482fd0032032c004800d121e4b0c08182cf0036061c2dc82450d5a578a00dc10501c61cc408f804906c205d200cc0070186009417782212bc5003e05882bc800f008400d801d000e02740218191003202040d293e928860152003c0210036578c00386ad0042006c0078379063e1c7c1b0916f046e00741c58943251a242c05887cd07ae1ed43cf81f500e5003e00e8021000e45bc11b801b071a0e2c0fb89432726243492d800f035a015418f832900ba1ed40769389173d003e8b7801d034a003c00383a10342008400d838b128608dc1c681f72726243c93f93e90022032c08281d700ea014c3048115063e1ed498c8be0802711b40bd400f800e027419b4007801200a400e802717da004c008817917ca02745b4800f000e0c7c1d28609019601d2003c011019606b403a81a10346001a007c01d004e2fb4007801a805300740138bed01f245bc5ed80110ac206345e24027a2de2f6c00e80270ac20622013c02516d2009c5f280130d0e16ec5fb871722de2f6c00e802903ee1aac11080b1178a10544f2842b1202231c1fe8587064a016a014c38d0185009e00e801101c60532012c01d03e1004e00e806301020c7c0fa801317da0094304811d01b62f941d28b690086275c0c84013803a07d42438ba300c6020418f82b7002202cc0bc80f117ca2da400982da804b00740fa80632bc60074008819b00ea02bc0318081029606a48b78bdb003a2da40378687044224044f280cd178900768b78025003602941c5838f003a0bf416c800d05c612b435282dd0a4e009c18f802f06f2012a013c02500360e3c00e800d0d4a0b64052838b05c610b4486889724b60bf42568743062e097c15b89df030e13f416791c72bc50076012801b071e02941c587b71746007418f82b70e3e2f443a58bdb095a0c5c12f802717ca47d45e295d91156225ca6384fd17d9009e012801b071e02941c587b717460adc38f8bd10e9612b433c85b909b61f7c45588b92bb201dc5e2401d8f6e009400d80a507160e3c1c680ef05ca07dc5f281af0b7a1c7400e4025814a00ec02c40218b1a000200ecba317da4ea45f24017866a02a411640098b220002003c10f02160072000c001032a065c00b80030746008401480071ece0e841ce8f691ed6080c00480471d8d001e8b7802100060e8c07d8017000e007c1d181a10016075c05880cb0386074c07e80310dfa1c14223812e800f008400183a301f6068c0d0800b0196001c2d5807503a61c4428384cd0ba1001e39a802100060e8c07d802903460684005801703ae02c406585ab00ea074c283840301fa043c2748079005602e4013802507ca4e7c15c8379000d00ae0148003001600041ca825f007a147a014c017076e008400183a300160e7401f801f07164c8401580f501ee015c1af4021802e000c014801f00420edc01f402180060e741d08029003e0e8c0d0800b0002))) (q (ReplayFast.packedGroup 2 0x5c05580110b6203fc420816d033d005e0098005019a1fba009c00b037a004600a8000801f002c00b81bb0002004c0079345000a000c00883a1233e0bd41618009072e041c2d08052802f004c0079345000a005c9cd951301d6023c0278005000606141cb40178002002c00b400f8016007c000800f002f) (q (ReplayFast.packedGroup 1 0x28a006c005034a000414b80128017003c0058001002a0044007801f001a0272009c00f001600460218318801f00441ce800e8023002c00180131102) (ReplayFast.packedGroup 0 0x70016003c002800d006a0004007800b291e001400480030b42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35803 : (runProg 6 (evenMask 217) (s35803,get4 s35803 0) p35803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h64 h78 h79 h95 h96 h103 h106 h112
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35803 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,Z7134,(R u1 Z7 1)⟩,⟨(R u4 Z986 4),Z4282,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z5072,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,Z6150,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z3651,Z7441,(R u68 Z174 68)⟩,⟨(R u95 Z1163 95),Z4477,(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u103 Z2028 103),Z5302,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2759 53),Z6506,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3877,Z7706,(R Z464 u42 42)⟩,⟨Z1341,Z4681,Z1341,Z1341⟩,⟨Z2215,Z5561,Z2215,Z2215⟩,⟨(R u121 Z2936 121),Z6788,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z669,(R Z4047 u78 78),Z669,Z669⟩,⟨(R u96 Z1537 96),(R Z4783 u78 78),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u15 Z2414 15),Z5854,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3101 u128 128),Z6936,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,Z7198,(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),Z4312,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5113,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2697,Z6294,Z2697,Z2697⟩⟩,⟨⟨Z254,Z3729,Z7484,Z254⟩,⟨(R u96 Z1217 96),Z4502,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u112 Z2070 112),Z5387,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2806,Z6614,Z2806,Z2806⟩⟩,⟨⟨Z546,Z3926,Z7760,Z546⟩,⟨(R u95 Z1385 95),Z4700,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2239,Z5675,Z2239,Z2239⟩,⟨(R u57 Z2955 57),Z6819,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),Z4167,(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z4811 u78 78),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u112 Z2489 112),Z5871,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R Z3205 u128 128),Z6980,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3568,Z7232,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z4358,Z1093,Z1093⟩,⟨Z1954,Z5171,Z1954,Z1954⟩,⟨Z2717,Z6351,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z340 4),Z3782,Z7567,(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z4608,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z5427,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6692,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3993 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1425 96),Z4724,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5699,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u57 Z3010 57),Z6845,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z901,Z4190,Z901,Z901⟩,⟨(R Z1734 u42 42),(R Z4846 u78 78),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6006,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),Z7046,(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,Z7399,(R u4 Z158 4)⟩,⟨Z1121,Z4398,Z1121,Z1121⟩,⟨(R u103 Z2007 103),Z5223,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2742 117),Z6430,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3833,Z7647,(R u68 Z378 68)⟩,⟨Z1316,Z4636,Z1316,Z1316⟩,⟨(R u106 Z2182 106),Z5498,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2910 u128 128),Z6746,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u13 Z653 13),(R Z4030 u78 78),(R u13 Z653 13),(R u13 Z653 13)⟩,⟨Z1500,(R Z4763 u78 78),Z1500,Z1500⟩,⟨Z2356,Z5815,Z2356,Z2356⟩,⟨Z3050,Z6902,Z3050,Z3050⟩⟩,⟨⟨Z952,Z4241,Z952,Z952⟩,⟨(R u103 Z1797 103),(R Z4891 u78 78),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2609,Z6074,Z2609,Z2609⟩,⟨Z3372,Z7087,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,Z7159,(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z4297,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z5082,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2666,Z6178,Z2666,Z2666⟩⟩,⟨⟨(R u13 (R u1 Z186 1) 13),Z3675,Z7449,(R u13 (R u1 Z186 1) 13)⟩,⟨(R u95 Z1169 95),Z4482,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R (R Z2052 u39 39) u48 48),Z5311,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u53 Z2763 53),Z6526,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3881,Z7724,(R Z487 u78 78)⟩,⟨(R Z1366 u31 31),Z4685,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2223,Z5565,Z2223,Z2223⟩,⟨(R u121 Z2940 121),Z6793,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 (R u13 Z707 13) 15),Z4130,(R u15 (R u13 Z707 13) 15),(R u15 (R u13 Z707 13) 15)⟩,⟨(R Z1551 u78 78),(R Z4793 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z5859,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6941,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7203,(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z4324,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,Z5132,Z1925,Z1925⟩,⟨Z2701,Z6310,Z2701,Z2701⟩⟩,⟨⟨Z277,Z3735,Z7495,Z277⟩,⟨(R u96 Z1222 96),Z4508,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u112 Z2076 112),Z5394,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2817 53),Z6634,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3966,Z7766,(R u4 Z555 4)⟩,⟨Z1394,Z4705,Z1394,Z1394⟩,⟨(R (R Z2264 u42 42) u48 48),Z5679,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z2976 121),Z6826,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4172,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1646 96),(R Z4818 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2498 112),Z5961,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3209,Z6997,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3575,Z7245,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,Z4364,Z1099,Z1099⟩,⟨Z1963,Z5181,Z1963,Z1963⟩,⟨(R u53 Z2724 53),Z6370,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3787,Z7586,(R u4 Z347 4)⟩,⟨(R u121 Z1277 121),Z4613,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2166 106),Z5445,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2878,Z6716,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z592 68),(R Z4002 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1430,Z4728,Z1430,Z1430⟩,⟨(R u112 Z2285 112),Z5706,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 Z3014 57),Z6870,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z911,Z4206,Z911,Z911⟩,⟨(R u106 Z1746 106),(R Z4871 u78 78),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2576,Z6018,Z2576,Z2576⟩,⟨Z3323,Z7070,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3620,Z7412,(R u68 Z162 68)⟩,⟨Z1125,Z4407,Z1125,Z1125⟩,⟨(R u103 Z2012 103),Z5232,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2747 117),Z6454,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3840,Z7661,(R u1 Z389 1)⟩,⟨Z1325,Z4641,Z1325,Z1325⟩,⟨(R u106 Z2186 106),Z5506,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2917 57),Z6752,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u13 Z657 13),(R Z4034 u78 78),(R u13 Z657 13),(R u13 Z657 13)⟩,⟨Z1508,(R Z4767 u78 78),Z1508,Z1508⟩,⟨(R (R Z2370 u42 42) u48 48),Z5826,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u64 Z3071 64),Z6906,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z964,Z4248,Z964,Z964⟩,⟨(R u4 Z1822 4),(R Z4895 u78 78),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,Z6090,Z2623,Z2623⟩,⟨Z3378,Z7107,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7188,(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z4302,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z5088,Z1871,Z1871⟩,⟨Z2670,Z6202,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z213 65),Z3692,Z7464,(R u65 Z213 65)⟩,⟨Z1185,Z4491,Z1185,Z1185⟩,⟨(R u112 (R u103 Z2058 103) 112),Z5332,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u117 Z2783 117),Z6550,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z522,Z3885,Z7742,Z522⟩,⟨(R u95 Z1372 95),Z4690,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2228,Z5576,Z2228,Z2228⟩,⟨(R u121 Z2944 121),Z6798,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4142,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z4797 u78 78),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z5863,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6946,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z7216,Z35⟩,⟨(R u117 Z1064 117),Z4340,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,Z5157,Z1935,Z1935⟩,⟨Z2706,Z6326,Z2706,Z2706⟩⟩,⟨⟨(R u15 Z289 15),Z3741,Z7509,(R u15 Z289 15)⟩,⟨(R u96 Z1228 96),Z4589,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2100 57),Z5407,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2834 117),Z6654,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3982 u78 78),Z7837,(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),Z4716,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5684,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6833,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z873,Z4178,Z873,Z873⟩,⟨(R u1 Z1668 1),(R Z4823 u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R u112 Z2504 112) u128 128),Z5974,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨(R u95 Z3256 95),Z7025,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3585,Z7269,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,Z4373,Z1105,Z1105⟩,⟨Z1970,Z5189,Z1970,Z1970⟩,⟨(R u53 Z2732 53),Z6386,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3801,Z7627,(R u68 Z361 68)⟩,⟨Z1288,Z4618,Z1288,Z1288⟩,⟨(R u106 Z2173 106),Z5476,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2897,Z6736,Z2897,Z2897⟩⟩,⟨⟨(R u15 (R u13 Z603 13) 15),(R Z4017 u78 78),(R u15 (R u13 Z603 13) 15),(R u15 (R u13 Z603 13) 15)⟩,⟨Z1435,(R Z4751 u78 78),Z1435,Z1435⟩,⟨(R u13 Z2304 13),Z5794,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨(R u121 Z3028 121),Z6875,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z916,Z4224,Z916,Z916⟩,⟨Z1761,(R Z4875 u78 78),Z1761,Z1761⟩,⟨Z2585,Z6042,Z2585,Z2585⟩,⟨Z3339,Z7077,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3635,Z7423,(R u68 Z166 68)⟩,⟨Z1129,Z4412,Z1129,Z1129⟩,⟨(R u103 Z2018 103),Z5250,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2751 117),Z6470,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3860,Z7679,(R u65 Z421 65)⟩,⟨Z1331,Z4646,Z1331,Z1331⟩,⟨Z2194,Z5524,Z2194,Z2194⟩,⟨(R u57 Z2927 57),Z6758,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u13 Z661 13),(R Z4038 u78 78),(R u13 Z661 13),(R u13 Z661 13)⟩,⟨Z1518,(R Z4772 u78 78),Z1518,Z1518⟩,⟨(R u106 Z2379 106),Z5830,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3087,Z6911,Z3087,Z3087⟩⟩,⟨⟨Z969,Z4254,Z969,Z969⟩,⟨(R u4 Z1831 4),(R Z4899 u78 78),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2644,Z6114,Z2644,Z2644⟩,⟨Z3412,Z7115,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7194,(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z4308,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5103,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2683,Z6218,Z2683,Z2683⟩⟩,⟨⟨Z248,Z3722,Z7479,Z248⟩,⟨(R u96 Z1210 96),Z4497,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5339,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u117 Z2787 117),Z6562,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3906,Z7755,(R Z541 u79 79)⟩,⟨Z1376,Z4696,Z1376,Z1376⟩,⟨Z2235,Z5584,Z2235,Z2235⟩,⟨(R u57 Z2948 57),Z6806,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4157,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z4805 u78 78),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u112 Z2482 112),Z5867,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3158,Z6968,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,Z7223,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,Z4353,Z1082,Z1082⟩,⟨Z1945,Z5166,Z1945,Z1945⟩,⟨Z2713,Z6338,Z2713,Z2713⟩⟩,⟨⟨(R Z328 u79 79),Z3775,Z7525,(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),Z4602,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5415,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6674,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3987 u78 78),Z7844,(R u68 Z577 68)⟩,⟨(R Z1420 u32 32),Z4720,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 Z2273 112),Z5694,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3000 57),Z6840,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z888,Z4183,Z888,Z888⟩,⟨(R u65 Z1694 65),(R Z4841 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5986,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u64 Z3269 64),Z7038,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3591,Z7284,(R u4 Z153 4)⟩,⟨Z1114,Z4389,Z1114,Z1114⟩,⟨Z1974,Z5194,Z1974,Z1974⟩,⟨(R u117 Z2738 117),Z6410,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3809,Z7641,(R u68 Z371 68)⟩,⟨Z1305,Z4628,Z1305,Z1305⟩,⟨(R u106 Z2177 106),Z5485,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2906 u128 128),Z6742,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 (R u13 Z613 13) 15),(R Z4025 u78 78),(R u15 (R u13 Z613 13) 15),(R u15 (R u13 Z613 13) 15)⟩,⟨Z1447,(R Z4756 u78 78),Z1447,Z1447⟩,⟨(R Z2345 u77 77),Z5809,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u121 Z3038 121),Z6884,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z935,Z4236,Z935,Z935⟩,⟨(R Z1787 u39 39),(R Z4881 u78 78),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2601,Z6054,Z2601,Z2601⟩,⟨Z3353,Z7082,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3642,Z7431,(R u68 Z170 68)⟩,⟨(R Z1155 u31 31),Z4417,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u103 Z2024 103),Z5289,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2755 53),Z6484,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z436 u77 77),Z3873,Z7692,(R Z436 u77 77)⟩,⟨Z1337,Z4676,Z1337,Z1337⟩,⟨Z2202,Z5555,Z2202,Z2202⟩,⟨(R u121 Z2932 121),Z6781,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z665,(R Z4042 u78 78),Z665,Z665⟩,⟨(R u96 Z1527 96),(R Z4779 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u112 Z2388 112),Z5834,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3094,Z6915,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z978 4),Z4265,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z4903 u78 78),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,Z6130,Z2649,Z2649⟩,⟨Z3418,Z7126,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,Z7135,(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z4289,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z5074,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2662,Z6154,Z2662,Z2662⟩⟩,⟨⟨Z175,Z3670,Z7445,Z175⟩,⟨(R u95 Z1164 95),Z4478,(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨(R u103 Z2029 103),Z5305,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2760 53),Z6510,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z466 u42 42),Z3878,Z7708,(R Z466 u42 42)⟩,⟨Z1349,Z4682,Z1349,Z1349⟩,⟨Z2219,Z5562,Z2219,Z2219⟩,⟨(R u121 Z2937 121),Z6789,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z670,(R Z4048 u78 78),Z670,Z670⟩,⟨(R u96 Z1539 96),(R Z4785 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u15 Z2417 15),Z5855,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3102,Z6938,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,Z7199,(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z4314,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z5114,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2698,Z6298,Z2698,Z2698⟩⟩,⟨⟨Z257,Z3730,Z7486,Z257⟩,⟨Z1218,Z4504,Z1218,Z1218⟩,⟨(R u112 Z2071 112),Z5388,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u53 Z2807 53),Z6618,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3942,Z7761,(R u4 Z548 4)⟩,⟨(R u95 Z1386 95),Z4701,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2240,Z5676,Z2240,Z2240⟩,⟨(R u121 Z2973 121),Z6821,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4168,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z4812 u78 78),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u112 Z2491 112),Z5872,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R Z3206 u128 128),Z6982,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3570,Z7235,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1095,Z4360,Z1095,Z1095⟩,⟨Z1959,Z5178,Z1959,Z1959⟩,⟨Z2718,Z6354,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z341 4),Z3783,Z7568,(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z4609,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z5428,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2859,Z6694,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z587 68),(R Z3994 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1426 96),Z4725,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5703,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 Z3011 57),Z6846,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z903,Z4194,Z903,Z903⟩,⟨(R Z1736 u42 42),(R Z4847 u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6010,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3317,Z7048,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3601,Z7400,(R u68 Z159 68)⟩,⟨Z1122,Z4402,Z1122,Z1122⟩,⟨(R u103 Z2008 103),Z5226,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2743 117),Z6442,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3835,Z7648,(R u68 Z379 68)⟩,⟨Z1317,Z4637,Z1317,Z1317⟩,⟨(R u106 Z2183 106),Z5502,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2911 u128 128),Z6749,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u13 Z654 13),(R Z4031 u78 78),(R u13 Z654 13),(R u13 Z654 13)⟩,⟨Z1505,(R Z4764 u78 78),Z1505,Z1505⟩,⟨Z2357,Z5816,Z2357,Z2357⟩,⟨Z3052,Z6903,Z3052,Z3052⟩⟩,⟨⟨Z954,Z4242,Z954,Z954⟩,⟨(R u103 Z1808 103),(R Z4892 u78 78),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2610,Z6078,Z2610,Z2610⟩,⟨Z3373,Z7091,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,Z7161,(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z4298,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),Z5084,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2667,Z6182,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3677,Z7450,(R u65 Z202 65)⟩,⟨(R u95 Z1172 95),Z4484,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R (R Z2054 u39 39) u48 48),Z5312,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u117 Z2780 117),Z6538,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z493,Z3882,Z7727,Z493⟩,⟨(R Z1367 u31 31),Z4686,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2224,Z5573,Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z6794,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 (R u13 Z709 13) 15),Z4132,(R u15 (R u13 Z709 13) 15),(R u15 (R u13 Z709 13) 15)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R Z4794 u78 78),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u112 Z2430 112),Z5860,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6942,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,Z7205,(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z4334,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1929,Z5135,Z1929,Z1929⟩,⟨Z2703,Z6312,Z2703,Z2703⟩⟩,⟨⟨(R Z279 u78 78),Z3737,Z7501,(R Z279 u78 78)⟩,⟨(R u96 Z1223 96),Z4509,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2083,Z5395,Z2083,Z2083⟩,⟨(R u53 Z2819 53),Z6638,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3977 u78 78),Z7805,(R u4 Z557 4)⟩,⟨Z1396,Z4706,Z1396,Z1396⟩,⟨(R (R Z2265 u42 42) u48 48),Z5681,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 Z2977 121),Z6827,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4174,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),(R Z4820 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u112 Z2501 112) u128 128),Z5962,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3211,Z6998,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3577,Z7251,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,Z4365,Z1100,Z1100⟩,⟨Z1965,Z5182,Z1965,Z1965⟩,⟨(R u53 Z2725 53),Z6374,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3789,Z7589,(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),Z4614,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2167 106),Z5446,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u64 Z2879 64),Z6718,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u15 (R u13 Z600 13) 15),(R Z4004 u78 78),(R u15 (R u13 Z600 13) 15),(R u15 (R u13 Z600 13) 15)⟩,⟨(R u96 Z1431 96),Z4729,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u112 Z2287 112),Z5707,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 Z3015 57),Z6871,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z913,Z4208,Z913,Z913⟩,⟨(R u106 Z1749 106),(R Z4872 u78 78),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2581,Z6022,Z2581,Z2581⟩,⟨Z3327,Z7071,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3625,Z7418,(R u68 Z163 68)⟩,⟨Z1126,Z4408,Z1126,Z1126⟩,⟨(R u103 Z2013 103),Z5233,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2748 117),Z6456,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),Z3841,Z7663,(R u13 (R u1 Z392 1) 13)⟩,⟨Z1326,Z4642,Z1326,Z1326⟩,⟨(R u106 Z2187 106),Z5507,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2918 57),Z6753,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u13 Z658 13),(R Z4035 u78 78),(R u13 Z658 13),(R u13 Z658 13)⟩,⟨Z1509,(R Z4768 u78 78),Z1509,Z1509⟩,⟨(R u112 (R u106 Z2375 106) 112),Z5827,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3072,Z6907,Z3072,Z3072⟩⟩,⟨⟨Z966,Z4249,Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z4896 u78 78),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,Z6092,Z2634,Z2634⟩,⟨Z3380,Z7108,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z7190,(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z4304,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1877 53),Z5094,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2671,Z6206,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z214 65),Z3694,Z7470,(R u65 Z214 65)⟩,⟨Z1186,Z4493,Z1186,Z1186⟩,⟨(R u103 Z2059 103),Z5336,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2784 117),Z6554,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z529,Z3886,Z7745,Z529⟩,⟨(R u95 Z1373 95),Z4692,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2230,Z5581,Z2230,Z2230⟩,⟨(R u121 Z2945 121),Z6800,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 (R u13 Z716 13) 15),Z4143,(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R Z4798 u78 78),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u103 Z2438 103),Z5864,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6949,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3543,Z7217,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z4345,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z5159,Z1937,Z1937⟩,⟨Z2707,Z6330,Z2707,Z2707⟩⟩,⟨⟨(R Z304 u39 39),Z3749,Z7512,(R Z304 u39 39)⟩,⟨Z1231,Z4592,Z1231,Z1231⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5411,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6658,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3984 u78 78),Z7838,(R u4 Z564 4)⟩,⟨(R Z1417 u32 32),Z4717,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5685,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 Z2981 121),Z6835,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z879,Z4179,Z879,Z879⟩,⟨Z1680,(R Z4824 u78 78),Z1680,Z1680⟩,⟨(R (R u112 Z2505 112) u128 128),Z5978,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨(R Z3258 u128 128),Z7028,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3586,Z7275,(R u4 Z150 4)⟩,⟨Z1108,Z4374,Z1108,Z1108⟩,⟨Z1971,Z5190,Z1971,Z1971⟩,⟨(R u53 Z2735 53),Z6394,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3803,Z7633,(R u68 Z365 68)⟩,⟨Z1299,Z4620,Z1299,Z1299⟩,⟨(R u106 Z2174 106),Z5478,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2898,Z6737,Z2898,Z2898⟩⟩,⟨⟨(R u13 Z609 13),(R Z4018 u78 78),(R u13 Z609 13),(R u13 Z609 13)⟩,⟨(R u96 Z1438 96),(R Z4752 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2316,Z5795,Z2316,Z2316⟩,⟨(R u121 Z3029 121),Z6876,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z917,Z4229,Z917,Z917⟩,⟨Z1765,(R Z4878 u78 78),Z1765,Z1765⟩,⟨Z2598,Z6044,Z2598,Z2598⟩,⟨Z3341,Z7078,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3637,Z7424,(R u68 Z167 68)⟩,⟨Z1135,Z4413,Z1135,Z1135⟩,⟨(R u103 Z2021 103),Z5277,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2752 117),Z6474,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3861,Z7682,(R u65 Z422 65)⟩,⟨Z1334,Z4648,Z1334,Z1334⟩,⟨Z2196,Z5526,Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z6759,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u13 Z662 13),(R Z4039 u78 78),(R u13 Z662 13),(R u13 Z662 13)⟩,⟨Z1519,(R Z4775 u78 78),Z1519,Z1519⟩,⟨(R u106 Z2380 106),Z5831,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3088,Z6912,Z3088,Z3088⟩⟩,⟨⟨Z970,Z4256,Z970,Z970⟩,⟨(R u4 Z1833 4),(R Z4900 u78 78),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2646,Z6118,Z2646,Z2646⟩,⟨Z3413,Z7116,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z7195,(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z4309,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),Z5107,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2690,Z6222,Z2690,Z2690⟩⟩,⟨⟨Z249,Z3725,Z7480,Z249⟩,⟨Z1212,Z4498,Z1212,Z1212⟩,⟨(R u112 (R u103 Z2065 103) 112),Z5354,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u117 Z2788 117),Z6602,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z543,Z3910,Z7756,Z543⟩,⟨Z1377,Z4697,Z1377,Z1377⟩,⟨Z2236,Z5585,Z2236,Z2236⟩,⟨(R u57 Z2950 57),Z6808,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4160,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z4807 u78 78),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u112 Z2484 112),Z5868,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R u64 Z3171 64),Z6972,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3551,Z7224,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,Z4354,Z1087,Z1087⟩,⟨Z1946,Z5168,Z1946,Z1946⟩,⟨Z2714,Z6340,Z2714,Z2714⟩⟩,⟨⟨Z334,Z3776,Z7527,Z334⟩,⟨(R u57 Z1248 57),Z4605,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z5416,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2845 117),Z6678,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3988 u78 78),Z7846,(R u68 Z580 68)⟩,⟨(R u96 Z1421 96),Z4721,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u112 Z2274 112),Z5695,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3001 57),Z6842,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z890,Z4184,Z890,Z890⟩,⟨(R u65 Z1700 65),(R Z4843 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5990,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u64 Z3275 64),Z7039,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3593,Z7287,(R u4 Z154 4)⟩,⟨Z1116,Z4390,Z1116,Z1116⟩,⟨Z1975,Z5207,Z1975,Z1975⟩,⟨(R u117 Z2739 117),Z6418,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3823,Z7644,(R u68 Z372 68)⟩,⟨Z1310,Z4629,Z1310,Z1310⟩,⟨(R u106 Z2178 106),Z5486,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2907 u128 128),Z6743,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 (R u13 Z614 13) 15),(R Z4027 u78 78),(R u15 (R u13 Z614 13) 15),(R u15 (R u13 Z614 13) 15)⟩,⟨(R Z1469 u31 31),(R Z4759 u78 78),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2346 u77 77),Z5811,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u121 Z3039 121),Z6886,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z940,Z4237,Z940,Z940⟩,⟨Z1789,(R Z4882 u78 78),Z1789,Z1789⟩,⟨Z2602,Z6058,Z2602,Z2602⟩,⟨Z3355,Z7083,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3644,Z7432,(R u68 Z171 68)⟩,⟨Z1158,Z4418,Z1158,Z1158⟩,⟨(R u103 Z2025 103),Z5290,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2756 53),Z6486,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z440,Z3874,Z7693,Z440⟩,⟨Z1338,Z4678,Z1338,Z1338⟩,⟨Z2207,Z5556,Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z6782,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z666,(R Z4044 u78 78),Z666,Z666⟩,⟨(R u96 Z1528 96),(R Z4780 u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u106 Z2391 106),Z5835,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3098,Z6933,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z980 4),Z4266,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z5059,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,Z6138,Z2658,Z2658⟩,⟨Z3420,Z7131,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,Z7145,(R u1 Z9 1)⟩,⟨(R u4 Z989 4),Z4290,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z5079,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2663,Z6162,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z176 1),Z3671,Z7447,(R u1 Z176 1)⟩,⟨Z1165,Z4480,Z1165,Z1165⟩,⟨Z2030,Z5306,Z2030,Z2030⟩,⟨(R u53 Z2761 53),Z6514,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u106 Z476 106),Z3879,Z7719,(R u106 Z476 106)⟩,⟨(R Z1363 u31 31),Z4683,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2220,Z5563,Z2220,Z2220⟩,⟨(R u121 Z2938 121),Z6790,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z672,Z4122,Z672,Z672⟩,⟨(R u96 Z1541 96),(R Z4790 u78 78),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u15 Z2420 15),Z5856,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3103 u128 128),Z6939,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,Z7200,(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z4321,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z5129,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2699,Z6302,Z2699,Z2699⟩⟩,⟨⟨(R Z275 u78 78),Z3732,Z7491,(R Z275 u78 78)⟩,⟨(R u96 Z1219 96),Z4505,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2072,Z5391,Z2072,Z2072⟩,⟨(R u53 Z2808 53),Z6622,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3958,Z7763,(R u4 Z551 4)⟩,⟨Z1387,Z4702,Z1387,Z1387⟩,⟨Z2241,Z5677,Z2241,Z2241⟩,⟨(R u121 Z2974 121),Z6823,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4169,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1643 96),(R Z4814 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2493 112),Z5954,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R Z3207 u128 128),Z6989,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3572,Z7236,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1097,Z4361,Z1097,Z1097⟩,⟨Z1961,Z5179,Z1961,Z1961⟩,⟨(R u53 Z2721 53),Z6358,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3784,Z7575,(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z4610,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2163 106),Z5429,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u64 Z2876 64),Z6702,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z3996 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1427 96),Z4726,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2282 106),Z5704,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3012 57),Z6860,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z905,Z4198,Z905,Z905⟩,⟨(R Z1738 u42 42),(R Z4848 u78 78),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6014,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3319,Z7050,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3604,Z7401,(R u68 Z160 68)⟩,⟨Z1123,Z4405,Z1123,Z1123⟩,⟨(R u103 Z2010 103),Z5227,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2744 117),Z6450,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,Z3837,Z7649,Z384⟩,⟨Z1320,Z4638,Z1320,Z1320⟩,⟨(R u106 Z2184 106),Z5504,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2914 57),Z6750,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u13 Z655 13),(R Z4032 u78 78),(R u13 Z655 13),(R u13 Z655 13)⟩,⟨Z1506,(R Z4765 u78 78),Z1506,Z1506⟩,⟨Z2358,Z5824,Z2358,Z2358⟩,⟨(R u64 Z3069 64),Z6904,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z956,Z4245,Z956,Z956⟩,⟨Z1815,(R Z4893 u78 78),Z1815,Z1815⟩,⟨Z2611,Z6082,Z2611,Z2611⟩,⟨Z3375,Z7099,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,Z7164,(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z4300,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z5086,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2668,Z6190,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3690,Z7451,(R u65 Z207 65)⟩,⟨Z1178,Z4489,Z1178,Z1178⟩,⟨(R (R Z2055 u39 39) u48 48),Z5326,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u117 Z2781 117),Z6542,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3883,Z7728,(R u15 Z512 15)⟩,⟨(R u95 Z1368 95),Z4688,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2225,Z5574,Z2225,Z2225⟩,⟨(R u121 Z2942 121),Z6795,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4134,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z4795 u78 78),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z5861,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6943,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3538,Z7212,(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z4337,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,Z5136,Z1931,Z1931⟩,⟨Z2704,Z6318,Z2704,Z2704⟩⟩,⟨⟨(R Z280 u78 78),Z3738,Z7502,(R Z280 u78 78)⟩,⟨Z1224,Z4510,Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z5396,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2821 53),Z6642,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3978 u78 78),Z7812,(R u4 Z560 4)⟩,⟨Z1398,Z4713,Z1398,Z1398⟩,⟨(R Z2266 u42 42),Z5682,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6829,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4175,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4821 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2502 112),Z5970,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨(R Z3237 u31 31),Z7013,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3579,Z7253,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,Z4366,Z1101,Z1101⟩,⟨Z1966,Z5186,Z1966,Z1966⟩,⟨(R u53 Z2726 53),Z6378,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3792,Z7595,(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),Z4616,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2169 106),Z5451,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2882,Z6733,Z2882,Z2882⟩⟩,⟨⟨(R u15 (R u13 Z601 13) 15),(R Z4014 u78 78),(R u15 (R u13 Z601 13) 15),(R u15 (R u13 Z601 13) 15)⟩,⟨(R u96 Z1432 96),Z4730,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2295,Z5792,Z2295,Z2295⟩,⟨(R u121 Z3026 121),Z6872,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z914,Z4218,Z914,Z914⟩,⟨(R u106 Z1752 106),(R Z4873 u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2582,Z6030,Z2582,Z2582⟩,⟨Z3331,Z7072,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3632,Z7419,(R u68 Z164 68)⟩,⟨Z1127,Z4409,Z1127,Z1127⟩,⟨(R u103 Z2014 103),Z5234,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2749 117),Z6462,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),Z3854,Z7674,(R u13 (R u1 Z398 1) 13)⟩,⟨Z1328,Z4644,Z1328,Z1328⟩,⟨(R u106 Z2188 106),Z5508,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2920 57),Z6754,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u13 Z659 13),(R Z4036 u78 78),(R u13 Z659 13),(R u13 Z659 13)⟩,⟨Z1510,(R Z4769 u78 78),Z1510,Z1510⟩,⟨(R u112 Z2376 112),Z5828,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3076,Z6909,Z3076,Z3076⟩⟩,⟨⟨Z967,Z4250,Z967,Z967⟩,⟨(R u4 Z1827 4),(R Z4897 u78 78),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,Z6094,Z2635,Z2635⟩,⟨Z3382,Z7112,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z7191,(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z4305,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),Z5096,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2672,Z6210,Z2672,Z2672⟩⟩,⟨⟨(R Z225 u77 77),Z3696,Z7475,(R Z225 u77 77)⟩,⟨(R Z1207 u32 32),Z4494,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5337,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u117 Z2785 117),Z6556,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z535,Z3889,Z7746,Z535⟩,⟨(R u95 Z1374 95),Z4693,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2232,Z5582,Z2232,Z2232⟩,⟨Z2946,Z6802,Z2946,Z2946⟩⟩,⟨⟨(R u15 (R u13 Z718 13) 15),Z4144,(R u15 (R u13 Z718 13) 15),(R u15 (R u13 Z718 13) 15)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z4799 u78 78),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u103 Z2441 103),Z5865,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6956,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3546,Z7220,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),Z4346,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z5163,Z1939,Z1939⟩,⟨Z2709,Z6334,Z2709,Z2709⟩⟩,⟨⟨(R u103 Z317 103),Z3756,Z7518,(R u103 Z317 103)⟩,⟨Z1235,Z4597,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5413,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2836 117),Z6662,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3985 u78 78),Z7840,(R u4 Z566 4)⟩,⟨Z1418,Z4718,Z1418,Z1418⟩,⟨(R u106 Z2270 106),Z5686,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6836,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z882,Z4180,Z882,Z882⟩,⟨(R u65 Z1689 65),(R Z4825 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u112 Z2506 112) u128 128),Z5981,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨(R u64 Z3265 64),Z7031,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3587,Z7280,(R u4 Z151 4)⟩,⟨Z1110,Z4376,Z1110,Z1110⟩,⟨Z1972,Z5191,Z1972,Z1972⟩,⟨(R u53 Z2736 53),Z6402,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3806,Z7639,(R u68 Z366 68)⟩,⟨Z1300,Z4625,Z1300,Z1300⟩,⟨(R u106 Z2175 106),Z5479,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2901,Z6738,Z2901,Z2901⟩⟩,⟨⟨(R u15 (R u13 Z611 13) 15),(R Z4019 u78 78),(R u15 (R u13 Z611 13) 15),(R u15 (R u13 Z611 13) 15)⟩,⟨(R u96 Z1439 96),(R Z4753 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2342,Z5804,Z2342,Z2342⟩,⟨(R u121 Z3036 121),Z6878,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z928,Z4230,Z928,Z928⟩,⟨Z1773,(R Z4879 u78 78),Z1773,Z1773⟩,⟨Z2599,Z6046,Z2599,Z2599⟩,⟨Z3351,Z7079,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3639,Z7428,(R u68 Z168 68)⟩,⟨(R Z1151 u31 31),Z4414,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u103 Z2022 103),Z5287,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2753,Z6478,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),Z3866,Z7683,(R u65 Z427 65)⟩,⟨Z1335,Z4673,Z1335,Z1335⟩,⟨Z2198,Z5531,Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z6760,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z663,(R Z4040 u78 78),Z663,Z663⟩,⟨Z1520,(R Z4776 u78 78),Z1520,Z1520⟩,⟨(R u112 (R u106 Z2385 106) 112),Z5832,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3092,Z6913,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z973 4),Z4257,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R Z4901 u78 78),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2647,Z6122,Z2647,Z2647⟩,⟨Z3415,Z7118,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,Z7196,(R u65 Z25 65)⟩,⟨Z1018,Z4310,Z1018,Z1018⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5109,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2693,Z6224,Z2693,Z2693⟩⟩,⟨⟨Z250,Z3726,Z7481,Z250⟩,⟨(R u96 Z1213 96),Z4499,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2066 103),Z5355,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2789 117),Z6606,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3914,Z7757,(R Z544 u79 79)⟩,⟨(R u95 Z1379 95),Z4698,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2237,Z5586,Z2237,Z2237⟩,⟨(R u57 Z2951 57),Z6810,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z758,Z4165,Z758,Z758⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z4809 u78 78),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u112 Z2485 112),Z5869,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u64 Z3174 64),Z6976,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3563,Z7225,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,Z4356,Z1088,Z1088⟩,⟨Z1949,Z5169,Z1949,Z1949⟩,⟨Z2715,Z6342,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z335 4),Z3778,Z7528,(R u4 Z335 4)⟩,⟨(R u57 Z1250 57),Z4606,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),Z5417,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6682,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3990 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1422,Z4722,Z1422,Z1422⟩,⟨(R u112 Z2275 112),Z5697,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3002 57),Z6843,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z895,Z4185,Z895,Z895⟩,⟨Z1712,(R Z4844 u78 78),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5998,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z7042,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3594,Z7290,(R u4 Z155 4)⟩,⟨Z1118,Z4392,Z1118,Z1118⟩,⟨Z1976,Z5208,Z1976,Z1976⟩,⟨(R u117 Z2740 117),Z6422,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3830,Z7645,(R u68 Z373 68)⟩,⟨Z1312,Z4633,Z1312,Z1312⟩,⟨(R u106 Z2179 106),Z5487,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2908,Z6744,Z2908,Z2908⟩⟩,⟨⟨(R u15 (R u13 Z615 13) 15),(R Z4028 u78 78),(R u15 (R u13 Z615 13) 15),(R u15 (R u13 Z615 13) 15)⟩,⟨(R u95 Z1474 95),(R Z4760 u78 78),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R Z2347 u77 77),Z5813,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u121 Z3040 121),Z6891,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z941,Z4238,Z941,Z941⟩,⟨(R Z1790 u39 39),(R Z4889 u78 78),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2607,Z6062,Z2607,Z2607⟩,⟨Z3357,Z7084,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3647,Z7434,(R u68 Z172 68)⟩,⟨(R u95 Z1160 95),Z4419,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u103 Z2026 103),Z5291,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2757 53),Z6494,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z461,Z3875,Z7694,Z461⟩,⟨Z1339,Z4679,Z1339,Z1339⟩,⟨Z2210,Z5557,Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z6783,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z667,(R Z4045 u78 78),Z667,Z667⟩,⟨(R u96 Z1530 96),(R Z4781 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2401,Z5836,Z2401,Z2401⟩,⟨(R Z3099 u128 128),Z6934,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z982 4),Z4278,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z5067,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2659,Z6142,Z2659,Z2659⟩,⟨Z3422,Z7132,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7150,(R u1 Z11 1)⟩,⟨(R u4 Z990 4),Z4294,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z5080,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2665,Z6174,Z2665,Z2665⟩⟩,⟨⟨(R u13 (R u1 Z180 1) 13),Z3674,Z7448,(R u13 (R u1 Z180 1) 13)⟩,⟨Z1167,Z4481,Z1167,Z1167⟩,⟨(R (R Z2051 u39 39) u48 48),Z5309,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u53 Z2762 53),Z6518,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3880,Z7723,(R u106 Z482 106)⟩,⟨(R Z1364 u31 31),Z4684,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2222,Z5564,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z6791,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 (R u13 Z706 13) 15),Z4126,(R u15 (R u13 Z706 13) 15),(R u15 (R u13 Z706 13) 15)⟩,⟨Z1544,(R Z4791 u78 78),Z1544,Z1544⟩,⟨(R u112 Z2428 112),Z5858,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3104 u128 128),Z6940,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,Z7202,(R u65 Z30 65)⟩,⟨Z1044,Z4322,Z1044,Z1044⟩,⟨Z1924,Z5130,Z1924,Z1924⟩,⟨Z2700,Z6306,Z2700,Z2700⟩⟩,⟨⟨(R Z276 u78 78),Z3733,Z7494,(R Z276 u78 78)⟩,⟨Z1221,Z4506,Z1221,Z1221⟩,⟨(R u112 Z2073 112),Z5393,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u53 Z2810 53),Z6630,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3962,Z7764,(R u4 Z554 4)⟩,⟨Z1391,Z4704,Z1391,Z1391⟩,⟨Z2242,Z5678,Z2242,Z2242⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6825,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4170,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1644 96),(R Z4817 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2495 112),Z5958,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R Z3208 u128 128),Z6995,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3574,Z7238,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z4362,Z1098,Z1098⟩,⟨Z1962,Z5180,Z1962,Z1962⟩,⟨(R u53 Z2722 53),Z6362,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3786,Z7576,(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),Z4612,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2164 106),Z5430,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u64 Z2877 64),Z6714,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4001 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1429,Z4727,Z1429,Z1429⟩,⟨(R u106 Z2284 106),Z5705,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3013 57),Z6865,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z908,Z4205,Z908,Z908⟩,⟨(R u106 Z1743 106),(R Z4868 u78 78),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2560,Z6016,Z2560,Z2560⟩,⟨Z3321,Z7068,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3613,Z7407,(R u68 Z161 68)⟩,⟨Z1124,Z4406,Z1124,Z1124⟩,⟨(R u103 Z2011 103),Z5231,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2745 117),Z6453,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3839,Z7650,Z387⟩,⟨Z1322,Z4640,Z1322,Z1322⟩,⟨(R u106 Z2185 106),Z5505,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2916 57),Z6751,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u13 Z656 13),(R Z4033 u78 78),(R u13 Z656 13),(R u13 Z656 13)⟩,⟨Z1507,(R Z4766 u78 78),Z1507,Z1507⟩,⟨Z2368,Z5825,Z2368,Z2368⟩,⟨(R u64 Z3070 64),Z6905,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z958,Z4246,Z958,Z958⟩,⟨Z1818,(R Z4894 u78 78),Z1818,Z1818⟩,⟨Z2613,Z6088,Z2613,Z2613⟩,⟨Z3376,Z7105,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,Z7167,(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),Z4301,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z5087,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2669,Z6194,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z208 65),Z3691,Z7462,(R u65 Z208 65)⟩,⟨Z1182,Z4490,Z1182,Z1182⟩,⟨(R Z2056 u48 48),Z5328,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2782 117),Z6546,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z517,Z3884,Z7730,Z517⟩,⟨Z1370,Z4689,Z1370,Z1370⟩,⟨Z2226,Z5575,Z2226,Z2226⟩,⟨(R u121 Z2943 121),Z6796,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4141,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z4796 u78 78),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u112 Z2433 112),Z5862,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6944,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,Z7215,(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),Z4338,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1933,Z5137,Z1933,Z1933⟩,⟨Z2705,Z6322,Z2705,Z2705⟩⟩,⟨⟨Z281,Z3739,Z7508,Z281⟩,⟨(R u96 Z1226 96),Z4512,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2097 57),Z5405,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2833 117),Z6646,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3980 u78 78),Z7834,(R u4 Z561 4)⟩,⟨Z1404,Z4714,Z1404,Z1404⟩,⟨(R Z2267 u48 48),Z5683,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2979 121),Z6831,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z864,Z4177,Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z4822 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u112 Z2503 112) u128 128),Z5972,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨(R u95 Z3255 95),Z7024,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3583,Z7254,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,Z4368,Z1102,Z1102⟩,⟨Z1968,Z5188,Z1968,Z1968⟩,⟨(R u53 Z2731 53),Z6382,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3799,Z7624,(R u4 Z353 4)⟩,⟨Z1282,Z4617,Z1282,Z1282⟩,⟨(R u106 Z2171 106),Z5452,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2895,Z6734,Z2895,Z2895⟩⟩,⟨⟨(R u15 (R u13 Z602 13) 15),(R Z4016 u78 78),(R u15 (R u13 Z602 13) 15),(R u15 (R u13 Z602 13) 15)⟩,⟨(R u96 Z1433 96),Z4732,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u13 Z2299 13),Z5793,(R u13 Z2299 13),(R u13 Z2299 13)⟩,⟨(R u121 Z3027 121),Z6874,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z915,Z4222,Z915,Z915⟩,⟨(R u106 Z1755 106),(R Z4874 u78 78),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2583,Z6034,Z2583,Z2583⟩,⟨Z3337,Z7076,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3633,Z7421,(R u68 Z165 68)⟩,⟨Z1128,Z4410,Z1128,Z1128⟩,⟨(R u103 Z2016 103),Z5249,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2750 117),Z6466,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3859,Z7675,(R u65 Z415 65)⟩,⟨Z1329,Z4645,Z1329,Z1329⟩,⟨Z2189,Z5523,Z2189,Z2189⟩,⟨(R u57 Z2926 57),Z6756,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u13 Z660 13),(R Z4037 u78 78),(R u13 Z660 13),(R u13 Z660 13)⟩,⟨Z1517,(R Z4770 u78 78),Z1517,Z1517⟩,⟨(R u112 Z2377 112),Z5829,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3086,Z6910,Z3086,Z3086⟩⟩,⟨⟨Z968,Z4252,Z968,Z968⟩,⟨(R u4 Z1828 4),(R Z4898 u78 78),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,Z6110,Z2639,Z2639⟩,⟨Z3385,Z7114,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7192,(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z4306,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1893 u39 39),Z5101,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2677,Z6214,Z2677,Z2677⟩⟩,⟨⟨Z242,Z3719,Z7477,Z242⟩,⟨(R Z1208 u32 32),Z4496,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2062 103),Z5338,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2786 117),Z6560,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3892,Z7750,(R Z540 u79 79)⟩,⟨Z1375,Z4694,Z1375,Z1375⟩,⟨Z2234,Z5583,Z2234,Z2234⟩,⟨(R u57 Z2947 57),Z6803,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 (R u13 Z720 13) 15),Z4154,(R u15 (R u13 Z720 13) 15),(R u15 (R u13 Z720 13) 15)⟩,⟨(R u95 (R Z1605 u79 79) 95),(R Z4804 u78 78),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R u112 Z2481 112),Z5866,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6960,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3547,Z7222,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z4350,Z1076,Z1076⟩,⟨Z1942,Z5164,Z1942,Z1942⟩,⟨Z2710,Z6336,Z2710,Z2710⟩⟩,⟨⟨(R u103 Z323 103),Z3763,Z7523,(R u103 Z323 103)⟩,⟨(R u57 Z1239 57),Z4598,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5414,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2843 117),Z6666,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3986 u78 78),Z7843,(R u68 Z574 68)⟩,⟨(R Z1419 u32 32),Z4719,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2271 106),Z5693,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2999,Z6837,Z2999,Z2999⟩⟩,⟨⟨Z885,Z4182,Z885,Z885⟩,⟨(R u65 Z1692 65),(R Z4840 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z5982,Z2507,Z2507⟩,⟨(R u64 Z3266 64),Z7034,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3589,Z7281,(R u4 Z152 4)⟩,⟨Z1113,Z4388,Z1113,Z1113⟩,⟨Z1973,Z5192,Z1973,Z1973⟩,⟨(R u117 Z2737 117),Z6406,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3808,Z7640,(R u68 Z367 68)⟩,⟨Z1302,Z4626,Z1302,Z1302⟩,⟨(R u106 Z2176 106),Z5484,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2904,Z6740,Z2904,Z2904⟩⟩,⟨⟨(R u15 (R u13 Z612 13) 15),(R Z4020 u78 78),(R u15 (R u13 Z612 13) 15),(R u15 (R u13 Z612 13) 15)⟩,⟨Z1444,(R Z4754 u78 78),Z1444,Z1444⟩,⟨(R Z2344 u77 77),Z5808,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u121 Z3037 121),Z6879,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z932,Z4234,Z932,Z932⟩,⟨Z1779,(R Z4880 u78 78),Z1779,Z1779⟩,⟨Z2600,Z6050,Z2600,Z2600⟩,⟨Z3352,Z7080,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3641,Z7430,(R u68 Z169 68)⟩,⟨(R Z1154 u31 31),Z4416,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2023 103),Z5288,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2754 53),Z6482,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,Z7685,(R u65 Z428 65)⟩,⟨Z1336,Z4674,Z1336,Z1336⟩,⟨Z2200,Z5551,Z2200,Z2200⟩,⟨(R u121 Z2931 121),Z6761,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z664,(R Z4041 u78 78),Z664,Z664⟩,⟨(R Z1522 u32 32),(R Z4778 u78 78),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z5833,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3093,Z6914,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z976 4),Z4258,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z4902 u78 78),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2648,Z6126,Z2648,Z2648⟩,⟨Z3417,Z7124,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,Z7197,(R u65 Z26 65)⟩,⟨Z1023,Z4311,Z1023,Z1023⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5111,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2694,Z6226,Z2694,Z2694⟩⟩,⟨⟨Z253,Z3727,Z7483,Z253⟩,⟨(R u96 Z1216 96),Z4501,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u112 Z2067 112),Z5382,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2805,Z6610,Z2805,Z2805⟩⟩,⟨⟨(R Z545 u79 79),Z3915,Z7759,(R Z545 u79 79)⟩,⟨(R u95 Z1384 95),Z4699,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2238,Z5674,Z2238,Z2238⟩,⟨(R u57 Z2953 57),Z6814,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4166,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z4810 u78 78),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u112 Z2487 112),Z5870,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3183,Z6979,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,Z7228,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,Z4357,Z1090,Z1090⟩,⟨Z1950,Z5170,Z1950,Z1950⟩,⟨Z2716,Z6350,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z339 4),Z3780,Z7558,(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),Z4607,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z5419,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2847 117),Z6690,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z3992 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1424,Z4723,Z1424,Z1424⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5698,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u57 Z3003 57),Z6844,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z899,Z4186,Z899,Z899⟩,⟨Z1724,(R Z4845 u78 78),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6002,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z7043,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,Z7398,(R u4 Z157 4)⟩,⟨Z1119,Z4397,Z1119,Z1119⟩,⟨(R u103 Z2005 103),Z5220,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2741 117),Z6426,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3832,Z7646,(R u68 Z377 68)⟩,⟨Z1313,Z4634,Z1313,Z1313⟩,⟨(R u106 Z2180 106),Z5494,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2909 u128 128),Z6745,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u13 Z624 13),(R Z4029 u78 78),(R u13 Z624 13),(R u13 Z624 13)⟩,⟨(R Z1498 u77 77),(R Z4762 u78 78),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2348,Z5814,Z2348,Z2348⟩,⟨(R u121 Z3041 121),Z6898,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z942,Z4239,Z942,Z942⟩,⟨(R u103 Z1796 103),(R Z4890 u78 78),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2608,Z6070,Z2608,Z2608⟩,⟨Z3359,Z7085,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3649,Z7440,(R u68 Z173 68)⟩,⟨Z1161,Z4420,Z1161,Z1161⟩,⟨(R u103 Z2027 103),Z5300,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2758 53),Z6502,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3876,Z7695,(R Z462 u42 42)⟩,⟨Z1340,Z4680,Z1340,Z1340⟩,⟨Z2212,Z5558,Z2212,Z2212⟩,⟨(R u121 Z2935 121),Z6787,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z668,(R Z4046 u78 78),Z668,Z668⟩,⟨Z1531,(R Z4782 u78 78),Z1531,Z1531⟩,⟨Z2413,Z5837,Z2413,Z2413⟩,⟨(R Z3100 u128 128),Z6935,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z984 4),Z4281,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z5070,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,Z6146,Z2660,Z2660⟩,⟨Z3424,Z7133,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35803 ok35803)
