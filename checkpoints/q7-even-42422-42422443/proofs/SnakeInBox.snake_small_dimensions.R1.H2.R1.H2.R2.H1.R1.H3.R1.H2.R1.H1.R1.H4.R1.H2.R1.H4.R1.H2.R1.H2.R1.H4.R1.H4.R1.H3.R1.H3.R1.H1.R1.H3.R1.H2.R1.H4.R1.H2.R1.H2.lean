import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s30780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440975) (lf 90117) (lf 90117)) (node (lf 15503532199) (lf 126451891093532) (lf 15503532199) (lf 15503532199)) (node (lf 14564335817) (lf 8855473106447699329120) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 1153035863748902932) (lf 1941707) (lf 1941707))) (node (node (lf 7379454317793767374980) (lf 3441023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 8412634127599762243630) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 1022407285701640218) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347121) (lf 1153049058693939232) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10403094675) (lf 1026932874287022156) (lf 10403094675) (lf 10403094675)) (node (lf 16577454265) (lf 1135009369001230394) (lf 16577454265) (lf 16577454265)) (node (lf 123159866687688) (lf 140752723607612) (lf 123159866687688) (lf 123159866687688)) (lf 2056411)) (node (node (lf 1946378253) (lf 1144008871808172060) (lf 1946378253) (lf 1946378253)) (node (lf 4228259873) (lf 123159664394326) (lf 4228259873) (lf 4228259873)) (node (lf 1892579) (lf 7010591487311040937996) (lf 1892579) (lf 1892579)) (lf 3326229))) (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 837764096744439852) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 1022407284762116108) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 7010483408616565243930) (lf 8389501029) (lf 8389501029))) (node (node (lf 42333143965709) (lf 119855693643804) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155303) (lf 11677925422) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353681) (lf 1022418281220735008) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 7010609521500759752752) (lf 974931) (lf 974931))) (node (node (lf 10268893331) (lf 15301927012) (lf 10268893331) (lf 10268893331)) (node (lf 1515673) (lf 139651667968076) (lf 1515673) (lf 1515673)) (node (lf 6107537437) (lf 1022435876628267088) (lf 6107537437) (lf 6107537437)) (lf 14093884496544902529086)) (node (node (lf 10805764239) (lf 13690830876) (lf 10805764239) (lf 10805764239)) (node (lf 14161600707) (lf 15033368672) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 7305586271203111387150) (lf 57731273252903) (lf 57731273252903)) (lf 3195173))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 3959775243) (lf 119858310889516) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323533) (lf 1022413881966198798) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1153024869035114522) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 837764097616855084) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288719377) (lf 9372080992216517935150) (lf 3288719377) (lf 3288719377)) (node (lf 48934106587207) (lf 1022425978070679588) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 1153040263674527792) (lf 2007157) (lf 2007157))) (node (node (lf 5973155865) (lf 1026940568519524359) (lf 5973155865) (lf 5973155865)) (node (lf 4094124061) (lf 9371954907919625748556) (lf 4094124061) (lf 4094124061)) (node (lf 2089185) (lf 7231790286609372577804) (lf 2089185) (lf 2089185)) (lf 141304291786976)) (node (node (lf 855771900466610318) (lf 113257751363612) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 47834058006599) (lf 17046683768) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 5903633724897170210836) (lf 66527500755045) (lf 66527500755045)) (lf 3309873))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 1035922480349102124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448519) (lf 1022435872601735188) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 7969786161343779700768) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 981880385204600878) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 123157785346106) (lf 3959840787) (lf 3959840787)) (node (lf 14430134423) (lf 1022431476434206768) (lf 14430134423) (lf 14430134423)) (node (lf 2089207) (lf 1153049060572987452) (lf 2089207) (lf 2089207))) (node (node (lf 10404224881745549475850) (lf 126452763656294) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8523341871) (lf 8486466157483194499150) (lf 8523341871) (lf 8523341871)) (node (lf 15101272273) (lf 6789122472035066576908) (lf 15101272273) (lf 15101272273)) (lf 3178765)) (node (node (lf 55528357404707) (lf 1135024762163740700) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436416071) (lf 9372081014206750490710) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461608) (lf 7969714097152671875092) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522881)))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 138546787581980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 9298194966416557129828) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 7969714098252183502870) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 94560953008133) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 113261375242286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 1022420479841370138) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789224625) (lf 1153024869706203172) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 112159246712908) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 7896134317226884448332) (lf 12819161239) (lf 12819161239)) (node (lf 1008925627905540248) (lf 1044959920871243838) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304224719037)) (node (node (lf 2214830101) (lf 1144009971319816220) (lf 2214830101) (lf 2214830101)) (node (lf 3825606689) (lf 138552827412566) (lf 3825606689) (lf 3825606689)) (node (lf 57731139018789) (lf 7674692288364302270476) (lf 57731139018789) (lf 57731139018789)) (lf 3277079))) (node (node (node (lf 1597579) (lf 3277149) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 7896125292435443646508) (lf 11879653541) (lf 11879653541)) (node (lf 5436448843) (lf 1022420478901846028) (lf 5436448843) (lf 5436448843)) (node (lf 8389500973) (lf 1153009475872096282) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 126450682527751) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 963865985822670894) (lf 105015105872015) (lf 105015105872015)) (node (lf 8855446076609906966672) (lf 1022425977802244128) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111830139851395718072385586) (lf 7969840213335401267248) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 1089656) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 8855401037858544992332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402653) (lf 140752723837016) (lf 8389402653) (lf 8389402653)) (lf 17114783983)) (node (node (lf 1319055) (lf 1026932871938015260) (lf 1319055) (lf 1319055)) (node (lf 55530505183301) (lf 131956697071716) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563297027211302) (lf 7969714093854136991758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162407))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 11543707692) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 1022425976594284558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 1153035864151556122) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 1026915281966759980) (lf 13892968591) (lf 13892968591)) (node (lf 7583703057) (lf 8265060181606887161914) (lf 7583703057) (lf 7583703057)) (node (lf 12618104419557713788950) (lf 1022418281623388198) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980549861) (lf 7969849224932702535736) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877015) (lf 1026943869269082208) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860061) (lf 9372026965513663807564) (lf 68723570860061) (lf 68723570860061)) (node (lf 1794255) (lf 8559955859918876213260) (lf 1794255) (lf 1794255)) (lf 3195139)) (node (node (lf 6509830173) (lf 14630469660) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 981902374564741206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 6789095454835348815892) (lf 66527500755017) (lf 66527500755017)) (lf 3277113))) (node (node (node (lf 1384583) (lf 3473785) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 1144008871808794668) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 1022401787874983958) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 1153022670414479392) (lf 1974385) (lf 1974385))) (node (node (lf 14026940559) (lf 1144009971790233646) (lf 14026940559) (lf 14026940559)) (node (lf 12416491669) (lf 12483231802) (lf 12416491669) (lf 12416491669)) (node (lf 9076770979996205891734) (lf 140752723509296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 7969930293024530235454) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 138547391594616) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 9298140911126400680014) (lf 17114325179) (lf 17114325179)) (node (lf 15101206689) (lf 7674566187574735667212) (lf 15101206689) (lf 15101206689)) (lf 3293453)) (node (node (lf 10773348923201055662084) (lf 1135026961187029020) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5973286981) (lf 8486529214475047567450) (lf 5973286981) (lf 5973286981)) (node (lf 1080992018976014504) (lf 6936768486617095995412) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3473751) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 95669054717996) (lf 3825541159) (lf 3825541159)) (node (lf 5302214667) (lf 1144040757646000230) (lf 5302214667) (lf 5302214667)) (node (lf 2056363) (lf 1153022669743390742) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 112159112134684) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 9298086850338686091310) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573321) (lf 1022431474957811738) (lf 123709085573321) (lf 123709085573321)) (node (lf 8892402629997261095088) (lf 6936768496512700645414) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243006692703223812) (lf 14362402902) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135252682408086) (lf 117661435084876) (lf 135252682408086) (lf 135252682408086)) (node (lf 14698569931) (lf 1022431477776384068) (lf 14698569931) (lf 14698569931)) (lf 1153060609606975676)) (node (node (lf 33537050976269) (lf 963872580610506780) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441185969377509408) (lf 126458467762266) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 134705812644037) (lf 1153025967607234572) (lf 134705812644037) (lf 134705812644037)) (lf 3244315))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 918828890037256236) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 1022435872064864268) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 7969786158045244817434) (lf 16175177933) (lf 16175177933))) (node (node (lf 774698310208405636) (lf 9060679708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 9298140893534214635566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 140752723378208) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7969849220534656024624) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 17046683653) (lf 2214797335) (lf 2214797335)) (node (lf 103916399583387) (lf 8265123241897275113548) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101288655) (lf 6493893502061884063756) (lf 15101288655) (lf 15101288655)) (lf 141304359002353)) (node (node (lf 1269911) (lf 1135019264605519900) (lf 1269911) (lf 1269911)) (node (lf 11953940561512800755716) (lf 131956831289446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108608413863) (lf 7674638246268285353998) (lf 128108608413863) (lf 128108608413863)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 963864886311043116) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 140752723230734) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 7674584212968361459744) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 94566053412869) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833321) (lf 9371864826031473524794) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748119) (lf 1022431475763118118) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 1153040264211398712) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416458905) (lf 1144037459715145824) (lf 12416458905) (lf 12416458905)) (node (lf 12685107373) (lf 119860592590926) (lf 12685107373) (lf 12685107373)) (node (lf 2089167) (lf 6493947545257412608012) (lf 2089167) (lf 2089167)) (lf 3547567)) (node (node (lf 123156108083344) (lf 16107044892) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 8855446079352376918102) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 8559982885914686996500) (lf 62129454227497) (lf 62129454227497)) (lf 3391803))) (node (node (node (lf 1384581) (lf 3391869) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 102266258800686) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532684431) (lf 1022413882503069718) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992432) (lf 7674701306558673305632) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879587985) (lf 1008908580172857402) (lf 11879587985) (lf 11879587985)) (node (lf 16443023509) (lf 9298122885732774887482) (lf 16443023509) (lf 16443023509)) (node (lf 66526426882121) (lf 1022425979412856888) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543862660726840) (lf 7969930296323065118788) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18143888236565) (lf 11543085084) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564847) (lf 1026933972792016974) (lf 1564847) (lf 1564847)) (node (lf 141302345441441) (lf 7231862344203410636812) (lf 141302345441441) (lf 141302345441441)) (lf 3244303)) (node (node (lf 15369347237) (lf 1080987063388209180) (lf 15369347237) (lf 15369347237)) (node (lf 7047159881) (lf 1035947769116541018) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 1153018271562596372) (lf 909411) (lf 909411)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 9297942734051098345516) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 1022398488668962828) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 1153049058022850582) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 229381) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 123156980039726) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178579145) (lf 140754333941786) (lf 132505178579145) (lf 132505178579145)) (node (lf 974965) (lf 7969930279830390702118) (lf 974965) (lf 974965))) (node (node (lf 1252013892092182534) (lf 15033475168) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 8120639529) (lf 126457528238156) (lf 8120639529) (lf 8120639529)) (node (lf 6510305357) (lf 1022431477910601798) (lf 6510305357) (lf 6510305357)) (lf 1720444884832141422)) (node (node (lf 10805797015) (lf 102262634922012) (lf 10805797015) (lf 10805797015)) (node (lf 97322144410151951708749891) (lf 139652607492186) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8707908163813707907236) (lf 1153040261258608652) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244321))) (node (node (node (lf 565253) (lf 3457381) (lf 565253) (lf 565253)) (node (lf 3020251171) (lf 8265069181109560524844) (lf 3020251171) (lf 3020251171)) (node (lf 100344827885064449117683724) (lf 1022399588314824718) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676909) (lf 7969822186842263846938) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 139646903238684) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 9371972905825460846638) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1022418281489170468) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 1153030368069730352) (lf 2056419) (lf 2056419))) (node (node (lf 3825410069) (lf 1026938371710943318) (lf 3825410069) (lf 3825410069)) (node (lf 1126003273486385306) (lf 8412724216084984234060) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 17114603735) (lf 6493920523659648335884) (lf 17114603735) (lf 17114603735)) (lf 1157564759124345056)) (node (node (lf 12819030159) (lf 1008919572671741980) (lf 12819030159) (lf 12819030159)) (node (lf 1026930679425286276) (lf 16107110512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 1153024868229808142) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522861))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 26941055131685) (lf 8855446056262632734764) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920481182758551566) (lf 1022413882368851988) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114734831) (lf 7969741125347505913888) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473613) (lf 1144008872278605868) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 927843785873408058) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804250415303) (lf 1130506872374657072) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 1153030368875036732) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437539397651) (lf 125353252028516) (lf 32437539397651) (lf 32437539397651)) (node (lf 138551150198956) (lf 13825409102) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510288929) (lf 7969687071156861091852) (lf 6510288929) (lf 6510288929)) (lf 3227913)) (node (node (lf 11476967587) (lf 981902372551442460) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 9371972927815693402198) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751488355205353373736) (lf 6936696429023057936404) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3350935))) (node (node (node (lf 1646737) (lf 3539325) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 112161863598126) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 1022435872735952918) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363537) (lf 8560226086891635212320) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1543675923) (lf 1135009369605242938) (lf 1543675923) (lf 1543675923)) (node (lf 134152767963284) (lf 8855446063959214129210) (lf 134152767963284) (lf 134152767963284)) (node (lf 12691792317210438467608) (lf 1022424880169648188) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007707) (lf 1153049061109858372) (lf 1007707) (lf 1007707))) (node (node (lf 15944730714125) (lf 1035922479140667420) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228358193) (lf 1135020364117508174) (lf 4228358193) (lf 4228358193)) (node (lf 827491) (lf 7969786150348663422988) (lf 827491) (lf 827491)) (lf 3195157)) (node (node (lf 88859811084653856798556166) (lf 125352379449372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 8486529217773582450784) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1153024868632461332) (lf 614443) (lf 614443)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 1135033558256893980) (lf 11745419427) (lf 11745419427)) (node (lf 15638077641) (lf 9298194964217533874272) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 1153040261795479572) (lf 1941675) (lf 1941675))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 8855355985369596788782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434513) (lf 1022408385213284378) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057660081) (lf 6936768495413189017636) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 1035940073541779532) (lf 14161191059) (lf 14161191059)) (node (lf 12416508055) (lf 1144016568390189114) (lf 12416508055) (lf 12416508055)) (node (lf 1008925627905540248) (lf 140754334220348) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2056379)) (node (node (lf 4093878299) (lf 11677319196) (lf 4093878299) (lf 4093878299)) (node (lf 4094107697) (lf 125358687682646) (lf 4094107697) (lf 4094107697)) (node (lf 1859779) (lf 7674674273965792755724) (lf 1859779) (lf 1859779)) (lf 3162391))) (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 9297996777246626889772) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 1022408384273760268) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 7674566195271317061658) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217805837) (lf 123151744991239) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 138550143057966) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609906966728) (lf 1022420480244023328) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974899) (lf 7231970450385677025328) (lf 974899) (lf 974899))) (node (node (lf 118207768879251) (lf 15436128358) (lf 118207768879251) (lf 118207768879251)) (node (lf 1531963) (lf 8043744298613848326220) (lf 1531963) (lf 1531963)) (node (lf 8389353501) (lf 1044959922079203408) (lf 8389353501) (lf 8389353501)) (lf 17249067255)) (node (node (lf 12819112087) (lf 963882476215304220) (lf 12819112087) (lf 12819112087)) (node (lf 14161633475) (lf 138553498501216) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1153003977508569102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227941))) (node (node (node (lf 122887) (lf 3211625) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 1022418280012775438) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 7674701303260138422298) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593105863934074886) (lf 918828890909671468) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 7583703087) (lf 7600977394952135344186) (lf 7583703087) (lf 7583703087)) (node (lf 48934106488855) (lf 1022431475628900388) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 1153049059767681072) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 1080983766262743130) (lf 10268893333) (lf 10268893333)) (node (lf 8389107771) (lf 1026932873280389196) (lf 8389107771) (lf 8389107771)) (node (lf 14698602703) (lf 7305577262904345001996) (lf 14698602703) (lf 14698602703)) (lf 141304157569248)) (node (node (lf 1318945) (lf 1135020364117164060) (lf 1318945) (lf 1318945)) (node (lf 47834057990211) (lf 139654889193596) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498665) (lf 7969669061156398088212) (lf 57731273498665) (lf 57731273498665)) (lf 3178809))) (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 90673421184014633310388236) (lf 9371981911925203976236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912858267791) (lf 1044959918052671508) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 8560081971703559094304) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 1008901982968873006) (lf 9731956877) (lf 9731956877)) (node (lf 12685090981) (lf 125356808634426) (lf 12685090981) (lf 12685090981)) (node (lf 16577650887) (lf 972874283179769904) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 1153029269497610302) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404368996933625331722) (lf 1135033558995271782) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 69823216705583) (lf 8855401038958056620110) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248821465) (lf 6936696424625011425292) (lf 17248821465) (lf 17248821465)) (lf 3195149)) (node (node (lf 10773096719422698307588) (lf 1144031961552699420) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5973286983) (lf 8855446081551400173658) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 8560009907512451268628) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 139646433427484) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 9371981942711529554020) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 1153009475603660822) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 94566925828124) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 8265069182209072152622) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461164236816) (lf 1022421579353014298) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419117745) (lf 7674701308757696561188) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 945840594210685075) (lf 963883579015348302) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16577454247) (lf 8043708269816829296716) (lf 16577454247) (lf 16577454247)) (node (lf 123159866572952) (lf 140752723623998) (lf 123159866572952) (lf 123159866572952)) (lf 141304224653501)) (node (node (lf 33537319477261) (lf 918836583665713180) (lf 33537319477261) (lf 33537319477261)) (node (lf 1441185969646010416) (lf 139652339056726) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076773038304280644) (lf 1153024868095590412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293463))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 8043699245025388494892) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921869) (lf 1022424876948422668) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 6789194537325686030362) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136398098436) (lf 126452897726492) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 9298122879135705120814) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609906933904) (lf 1022431475360464928) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023669) (lf 8560136023695180660784) (lf 2023669) (lf 2023669))) (node (node (lf 1761431) (lf 1106040) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 963882478497087564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389238813) (lf 140753059471464) (lf 8389238813) (lf 8389238813)) (lf 17114783935)) (node (node (lf 1564833) (lf 1035940071326973980) (lf 1564833) (lf 1564833)) (node (lf 11953832472922519257092) (lf 15301804132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 1153009475066789902) (lf 131407277777063) (lf 131407277777063)) (lf 3211559))) (node (node (node (lf 1171591) (lf 3457387) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 138550008840236) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027697804) (lf 1022431474152505358) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735143) (lf 1153040262198132762) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842263877932630150) (lf 1035922481221517356) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91882494582086001678942224) (lf 8855355991966666555450) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104419557713690646) (lf 1022420480646676518) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2072821) (lf 1153025970560024632) (lf 2072821) (lf 2072821))) (node (node (lf 10805780629) (lf 1026943869403299936) (lf 10805780629) (lf 10805780629)) (node (lf 4094009373) (lf 1144026463994839116) (lf 4094009373) (lf 4094009373)) (node (lf 2089179) (lf 1153002877862707212) (lf 2089179) (lf 2089179)) (lf 3326211)) (node (node (lf 6509830169) (lf 15033171996) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 9298140915524447191126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 6936669407425293664276) (lf 66527500754985) (lf 66527500754985)) (lf 3309881))) (node (node (node (lf 1646727) (lf 3187075) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 9372080991117006307372) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198023) (lf 1022405086409916438) (lf 13893198023) (lf 13893198023)) (node (lf 62129722695761) (lf 7010609512704666730528) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805715085) (lf 12483338298) (lf 10805715085) (lf 10805715085)) (node (lf 16443187365) (lf 138550948364346) (lf 16443187365) (lf 16443187365)) (node (lf 1777753) (lf 140754334122032) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 1153035866567475262) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698111115) (lf 837764092583575580) (lf 14698111115) (lf 14698111115)) (node (lf 12819325103) (lf 8486511193479468286030) (lf 12819325103) (lf 12819325103)) (node (lf 17248821409) (lf 7969714092754625363980) (lf 17248821409) (lf 17248821409)) (lf 3326221)) (node (node (lf 11611185315) (lf 1144034160575987740) (lf 11611185315) (lf 11611185315)) (node (lf 7047028805) (lf 1026940569861783642) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 7010555462912068419604) (lf 909421) (lf 909421)) (lf 3227973)))) (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 8043564137036567134252) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 9372081028500401651824) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 1153024868766679062) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 112155286536199) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 9371873826633658515502) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595529) (lf 1022435873004388378) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107209818288) (lf 1153018272770555942) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268876947) (lf 14630821978) (lf 10268876947) (lf 10268876947)) (node (lf 135252279607446) (lf 119860458373196) (lf 135252279607446) (lf 135252279607446)) (node (lf 14698569883) (lf 1022435875822960708) (lf 14698569883) (lf 14698569883)) (lf 1153060609606910140)) (node (node (lf 1946329101) (lf 981886979388424220) (lf 1946329101) (lf 1946329101)) (node (lf 1441184869865881632) (lf 131956025983066) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 128108474179749) (lf 1153029266142167052) (lf 128108474179749) (lf 128108474179749)) (lf 3277083))) (node (node (node (lf 106501) (lf 3375461) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 9298077842039919706156) (lf 15637881001) (lf 15637881001)) (node (lf 5436448781) (lf 1044959917515800588) (lf 5436448781) (lf 5436448781)) (node (lf 16175177901) (lf 1153018271965249562) (lf 16175177901) (lf 16175177901))) (node (node (lf 918813498284261508) (lf 138546786828293) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 8855446057362144362542) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 140754333990944) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 1153025970023153712) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 17046741118) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 8855419052257054507084) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603739) (lf 5682263784414951669772) (lf 17114603739) (lf 17114603739)) (lf 141304359002337)) (node (node (lf 12819062927) (lf 1144026463994478620) (lf 12819062927) (lf 12819062927)) (node (lf 125907840311491) (lf 15436021862) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1153018271159943182) (lf 131407143297191) (lf 131407143297191)) (lf 3375405))) (node (node (node (lf 139271) (lf 3408241) (lf 139271) (lf 139271)) (node (lf 12550758539) (lf 8855419034664868462636) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139599) (lf 1022399588717477908) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 1153011675298037792) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 94566926450732) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833297) (lf 113262180548666) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384967) (lf 1044959919260631078) (lf 14564384967) (lf 14564384967)) (node (lf 8121147495) (lf 7969849227131725791292) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942553) (lf 1035953267547095140) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 123159127523406) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465285902542) (lf 6789095450437302304780) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3383707)) (node (node (lf 1335331) (lf 983068) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1008923972329013334) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738633) (lf 1153006176934510612) (lf 66527500738633) (lf 66527500738633)) (lf 3473723))) (node (node (node (lf 1646725) (lf 3416479) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 8264979110216524578862) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714383) (lf 1022424877619511318) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510795824) (lf 7969849211738563002400) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027071633) (lf 1026922978548154426) (lf 14027071633) (lf 14027071633)) (node (lf 103366442385556) (lf 8855419042361449857082) (lf 103366442385556) (lf 103366442385556)) (node (lf 66526426882073) (lf 1022435875017654328) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496542763149099064) (lf 8560226106682844512324) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18143888236557) (lf 963864884028997660) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 9371972923417646891086) (lf 17114325167) (lf 17114325167)) (node (lf 141302345375905) (lf 6789194529629104635916) (lf 141302345375905) (lf 141302345375905)) (lf 3260687)) (node (node (lf 8412490009117514285188) (lf 123153356161052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 9298194960918998990938) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 6936804515414115024916) (lf 909387) (lf 909387)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 9371729710346070769708) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 1022399588180606988) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 6493974574551758274586) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 1089564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 125356003328046) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353741) (lf 1022407286104293408) (lf 132506252353741) (lf 132506252353741)) (node (lf 958547) (lf 6936804530807277813808) (lf 958547) (lf 958547))) (node (node (lf 10256777027746147745798) (lf 15033171975) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639513) (lf 131955086458956) (lf 8120639513) (lf 8120639513)) (node (lf 8389402715) (lf 1022435875957178438) (lf 8389402715) (lf 8389402715)) (lf 14093884496544902529086)) (node (node (lf 10805797007) (lf 1135009369000722460) (lf 10805797007) (lf 10805797007)) (node (lf 13356277955) (lf 125359358771296) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 1153049057351761932) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277089))) (node (node (node (lf 1155205) (lf 3539301) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 927836089292013612) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 1022405085873045518) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 1153022670011826202) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 139647037456412) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 9371981913024715604014) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 1022420480512458788) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 7969930285327948841008) (lf 2056403) (lf 2056403))) (node (node (lf 5972893717) (lf 1008926172224684122) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998013082) (lf 8486511192379956658252) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843415) (lf 6789068428839538032652) (lf 1843415) (lf 1843415)) (lf 141304291885296)) (node (node (lf 1237135) (lf 1026933971449659420) (lf 1237135) (lf 1237135)) (node (lf 1026932878448541828) (lf 138554572243056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 7969849201842958352398) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359023))) (node (node (node (lf 335897) (lf 3539313) (lf 335897) (lf 335897)) (node (lf 26941055082509) (lf 9298167914032467279916) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920480632667160590) (lf 1022424877485293588) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194319) (lf 6936768493214165762080) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957261) (lf 837765197128482862) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026295952) (lf 9298086856935755857978) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441649815) (lf 1022421580829409328) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 1153035866433257532) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397643) (lf 1135032459349426276) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564735) (lf 138552290541646) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 8559982881516640485388) (lf 6510223393) (lf 6510223393)) (lf 3260681)) (node (node (lf 11476983971) (lf 1026938369496236060) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1035945570093285462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404901) (lf 7010483405318030360596) (lf 132506789404901) (lf 132506789404901)) (lf 3375425))) (node (node (node (lf 1384601) (lf 3359103) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 7896125293534955274286) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 1044959918186889238) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363505) (lf 1153035864554209312) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812111379) (lf 927853682484691020) (lf 1812111379) (lf 1812111379)) (node (lf 134153036398740) (lf 9298167921729048674362) (lf 134153036398740) (lf 134153036398740)) (node (lf 12691900403601495359512) (lf 1022425979681292348) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007675) (lf 8560262136579375169606) (lf 1007675) (lf 1007675))) (node (node (lf 33537051025429) (lf 1080958476085461020) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228358177) (lf 1144027563506466894) (lf 4228358177) (lf 4228358177)) (node (lf 843875) (lf 8560081960708442816524) (lf 843875) (lf 843875)) (lf 3227925)) (node (node (lf 10847144904496058220550) (lf 1135032458745249820) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 8855464099248444571744) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 7674701299961603538964) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342663))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 1144040757645852700) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 9372026976508780085344) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 1153049057888632852) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 9298077843139431333934) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 1022413882771505178) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314385) (lf 1153018272636338212) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403111059) (lf 112159112495180) (lf 10403111059) (lf 10403111059)) (node (lf 16577405095) (lf 9372080998813587701818) (lf 16577405095) (lf 16577405095)) (node (lf 123159866687640) (lf 1022424880303865918) (lf 123159866687640) (lf 123159866687640)) (lf 2072701)) (node (node (lf 18143888187405) (lf 1080959575597105180) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094107681) (lf 126458199326806) (lf 4094107681) (lf 4094107681)) (node (lf 1859747) (lf 1153022669072302092) (lf 1859747) (lf 1859747)) (lf 3211543))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 9371783753541599313964) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 1022413881831981068) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 7969714100451206758426) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 125353251864604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 139649654702126) (lf 105015240155279) (lf 105015240155279)) (node (lf 8265082710607389065360) (lf 1022421579755667488) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 7305757426680649449520) (lf 811059) (lf 811059))) (node (node (lf 1237139) (lf 15436144742) (lf 1237139) (lf 1237139)) (node (lf 34638710399003) (lf 8265105227498765598796) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389402701) (lf 140752723771472) (lf 8389402701) (lf 8389402701)) (lf 17249067247)) (node (node (lf 1319063) (lf 981896874993221660) (lf 1319063) (lf 1319063)) (node (lf 8338874188302428700867) (lf 139653010145376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 6493974567954688507918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260709))) (node (node (node (lf 188423) (lf 3309929) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 125355869110316) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697860) (lf 1022420479036063758) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523751535) (lf 7969849208440028119066) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892722831) (lf 11543814188) (lf 13892722831) (lf 13892722831)) (node (lf 3288702993) (lf 112162668904506) (lf 3288702993) (lf 3288702993)) (node (lf 65426915254295) (lf 1044959919126413348) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121131109) (lf 7969840217733447778360) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780631) (lf 1135026961791287386) (lf 10805780631) (lf 10805780631)) (node (lf 33539064438813) (lf 9371972922318135263308) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114554583) (lf 7674512144379207122956) (lf 17114554583) (lf 17114554583)) (lf 3162371)) (node (node (lf 2214830097) (lf 1144027563506122780) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 8265123247394833252438) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 5903651739295679725588) (lf 66528037642343) (lf 66528037642343)) (lf 3211577))) (node (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 9298239971626505338924) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730831) (lf 140752723279892) (lf 16040730831) (lf 16040730831)) (node (lf 17114718383) (lf 1153018272367902752) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715087) (lf 1080959577006932014) (lf 10805715087) (lf 10805715087)) (node (lf 12685090965) (lf 126456320278586) (lf 12685090965) (lf 12685090965)) (node (lf 14430036119) (lf 1044959919931719728) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 8560181067388035842110) (lf 2023655) (lf 2023655))) (node (node (lf 12550627475) (lf 1135039056419192944) (lf 12550627475) (lf 12550627475)) (node (lf 12819325103) (lf 9298122896727891165262) (lf 12819325103) (lf 12819325103)) (node (lf 15101272225) (lf 7010483400919983849484) (lf 15101272225) (lf 15101272225)) (lf 3244301)) (node (node (lf 88255274378863047984037892) (lf 1080983764853276700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 9298167939321234718810) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 1153009475469443092) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391811)))) (node (node (node (node (lf 548875) (lf 3359063) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 1144052852273938460) (lf 2751782949) (lf 2751782949)) (node (lf 5302214723) (lf 1144039658134372452) (lf 5302214723) (lf 5302214723)) (node (lf 1859787) (lf 6936768487716607623190) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 95666437472284) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 8855364992568851546158) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573325) (lf 1022424877887946778) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445818464107210014928) (lf 8560145024297365651492) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220629) (lf 1144027563506122757) (lf 1220629) (lf 1220629)) (node (lf 104465954029718) (lf 9298086866831360507980) (lf 104465954029718) (lf 104465954029718)) (node (lf 1794139) (lf 140754334236734) (lf 1794139) (lf 1794139)) (lf 1153060609606975724)) (node (node (lf 2214830093) (lf 927843783054671900) (lf 2214830093) (lf 2214830093)) (node (lf 1441185969646010400) (lf 123159932829786) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076773038304280612) (lf 7674701295563557027852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 8265060173910305767468) (lf 15637749925) (lf 15637749925)) (node (lf 5167996941) (lf 1022425976460066828) (lf 5167996941) (lf 5167996941)) (node (lf 16175177957) (lf 6936768489915630878746) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552835723) (lf 131950321729564) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 8855419035764380090414) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855446076609772716176) (lf 1022435873407041568) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056437) (lf 1153024870511509552) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 16912523388) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 9298122895628379537484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1567320846488928284) (lf 5460875833932270125068) (lf 1567320846488928284) (lf 1567320846488928284)) (lf 17114718399)) (node (node (lf 10403111055) (lf 1080976068271767580) (lf 10403111055) (lf 10403111055)) (node (lf 97926681079912863791333380) (lf 138553766936676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 1153012773601722382) (lf 135805324288199) (lf 135805324288199)) (lf 3227943))) (node (node (node (lf 1237127) (lf 3506539) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 139649520484396) (lf 12550791339) (lf 12550791339)) (node (lf 1062962225558880396) (lf 1022435872199081998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927759) (lf 1153049058291286042) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 1080958477495304236) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 918836586618650682) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419007622332438) (lf 1022421580158320678) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007269) (lf 1153030368606601272) (lf 2007269) (lf 2007269))) (node (node (lf 12416393365) (lf 1035951068658057312) (lf 12416393365) (lf 12416393365)) (node (lf 8389107757) (lf 9372081008709192351820) (lf 8389107757) (lf 8389107757)) (node (lf 1761487) (lf 5903633720499123699724) (lf 1761487) (lf 1761487)) (lf 3416479)) (node (node (lf 6509830161) (lf 15301640220) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 8412724221582542372950) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 7674539170375017906196) (lf 66528037642341) (lf 66528037642341)) (lf 3326265))) (node (node (node (lf 1187973) (lf 3219847) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 7527109347266800336942) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197967) (lf 1022407285433204758) (lf 13893197967) (lf 13893197967)) (node (lf 62129454063665) (lf 7969840204539308245024) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 981886982274367546) (lf 11879456909) (lf 11879456909)) (node (lf 16443187349) (lf 139650460008506) (lf 16443187349) (lf 16443187349)) (node (lf 66526963769431) (lf 1022420481854636088) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164280) (lf 1153040264614051902) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698373275) (lf 918828887084204060) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866543) (lf 8855446074954330406990) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345441489) (lf 8560009903114404757516) (lf 141302345441489) (lf 141302345441489)) (lf 3162383)) (node (node (lf 15369281699) (lf 1026943867054456860) (lf 15369281699) (lf 15369281699)) (node (lf 5973352521) (lf 9298185953719744233562) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 7969786154746709934100) (lf 893003) (lf 893003)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 8264925065921484406828) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 124805308178464) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 1153025968278323222) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 113258623778844) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 117659421818926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573265) (lf 1044959918455324698) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818464106941382832) (lf 1153024869840420902) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 83572884127876) (lf 14630469639) (lf 83572884127876) (lf 83572884127876)) (node (lf 135252682260630) (lf 123158993305676) (lf 135252682260630) (lf 135252682260630)) (node (lf 14698504347) (lf 1044959921273897028) (lf 14698504347) (lf 14698504347)) (lf 1139548161054703804)) (node (node (lf 4093878293) (lf 1008908577555300380) (lf 4093878293) (lf 4093878293)) (node (lf 1597507) (lf 14630715482) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 7969930265536739541004) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178785))) (node (node (node (lf 172037) (lf 3391845) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 9371864818334892130348) (lf 1400875) (lf 1400875)) (node (lf 5167947789) (lf 140752723214348) (lf 5167947789) (lf 5167947789)) (node (lf 16980484325) (lf 6936804518712649908250) (lf 16980484325) (lf 16980484325))) (node (node (lf 7527046280383705464964) (lf 138547391594524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 1008901982096457774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 1022408385884373028) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 1153029268558086192) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 17046683655) (lf 5972893719) (lf 5972893719)) (node (lf 1126004373065261226) (lf 9298140910026889052236) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1843419) (lf 5903624713299868942348) (lf 1843419) (lf 1843419)) (lf 141304358904033)) (node (node (lf 1269903) (lf 13825064988) (lf 1269903) (lf 1269903)) (node (lf 918844288368394372) (lf 138553901154406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 7674674275065304383502) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391789))) (node (node (node (lf 204817) (lf 3441009) (lf 204817) (lf 204817)) (node (lf 6862972516324592599178) (lf 981879284820557868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523106831) (lf 1022401787740766228) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 6494001599448057430048) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 94566053412871) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 8265069188806141919290) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16577667287) (lf 1022418282294476848) (lf 16577667287) (lf 16577667287)) (node (lf 8121147479) (lf 1153025970828460092) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139161) (lf 1035953267681312868) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021037) (lf 126457662455886) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 6936669403027247153164) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 2617548835) (lf 16912449564) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 9371954913417183887446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 6493974571253223391252) (lf 66527500738601) (lf 66527500738601)) (lf 3506491))) (node (node (node (lf 1253521) (lf 3441021) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 8855274920576303972398) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781587041621250719886) (lf 1022425977131155478) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312604388730732592) (lf 1153025968949411872) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027202705) (lf 1080966174076698682) (lf 14027202705) (lf 14027202705)) (node (lf 134153036562596) (lf 981886981401952314) (lf 134153036562596) (lf 134153036562596)) (node (lf 66526963769417) (lf 1044959920468590648) (lf 66526963769417) (lf 66526963769417)) (node (lf 1024123) (lf 1153035866970128452) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477275) (lf 981879282806915100) (lf 33537319477275) (lf 33537319477275)) (node (lf 2089151) (lf 9371981930616901648462) (lf 2089151) (lf 2089151)) (node (lf 1153045214162190496) (lf 6936768482219049484300) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3326223)) (node (node (lf 1368103) (lf 1135030259721961500) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1135026961187274842) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 7010609506107596963860) (lf 909355) (lf 909355)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 102266124582956) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1022401787203895308) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 6789122479731647971354) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 1105948) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 126455514972206) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178579089) (lf 1022408385615937568) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 7969822198936891752496) (lf 958515) (lf 958515))) (node (node (lf 1252047977019793414) (lf 15033491552) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1405189058262794264) (lf 13691191372) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6510305309) (lf 1044959921408114758) (lf 6510305309) (lf 6510305309)) (lf 1720444884832141374)) (node (node (lf 12819112091) (lf 1144016568389681180) (lf 12819112091) (lf 12819112091)) (node (lf 14161584323) (lf 126458870415456) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 5903624714399380570126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326241))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 3020251147) (lf 9298086849239174463532) (lf 3020251147) (lf 3020251147)) (node (lf 112713566560397) (lf 1022407284896333838) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 7010609509406131847194) (lf 16980484269) (lf 16980484269))) (node (node (lf 43433863553039) (lf 783720902088310828) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719405) (lf 9298239972726016966702) (lf 3288719405) (lf 3288719405)) (node (lf 981902380672499858) (lf 1022421580024102948) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 1153035865627951152) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 1026940568519524357) (lf 3825475609) (lf 3825475609)) (node (lf 1548349) (lf 8855446073854818779212) (lf 1548349) (lf 1548349)) (node (lf 17114603727) (lf 6936642381429482881036) (lf 17114603727) (lf 17114603727)) (lf 141304291885280)) (node (node (lf 1564823) (lf 1035941170838618140) (lf 1564823) (lf 1564823)) (node (lf 1026932878649892996) (lf 139654083887216) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 1153025967741452302) (lf 1908841) (lf 1908841)) (lf 3408175))) (node (node (node (lf 598041) (lf 3424627) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 9371954890327439704108) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448523) (lf 1022425976996937748) (lf 14027448523) (lf 14027448523)) (node (lf 16175194287) (lf 7010555469509138186272) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 11678031918) (lf 3288604689) (lf 3288604689)) (node (lf 1080961228892078224) (lf 117660227125306) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804250415255) (lf 1022424879364341808) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 8560262131081817030716) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738724379) (lf 1144039658134208519) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 139651802185806) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 1153006176397639692) (lf 53332287299617) (lf 53332287299617)) (lf 3293449)) (node (node (lf 1017906985415508131) (lf 1035945568885194780) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1646665) (lf 9298239994716249522262) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 7305631310497920057364) (lf 132506789404841) (lf 132506789404841)) (lf 3408193))) (node (node (node (lf 1646745) (lf 3383707) (lf 1646745) (lf 1646745)) (node (lf 130304812884109) (lf 8043699246124900122670) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412361) (lf 140754333909014) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507191877809) (lf 8560262115688654241824) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 13691297868) (lf 1812127763) (lf 1812127763)) (node (lf 12819308711) (lf 9371954898024021098554) (lf 12819308711) (lf 12819308711)) (node (lf 103972048137830297584074776) (lf 1022431477239513148) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072827) (lf 8560262142076933308496) (lf 2072827) (lf 2072827))) (node (node (lf 1946378261) (lf 94566053412892) (lf 1946378261) (lf 1946378261)) (node (lf 4228325425) (lf 9372081009808703979598) (lf 4228325425) (lf 4228325425)) (node (lf 811075) (lf 1153018271025725452) (lf 811075) (lf 811075)) (lf 3277077)) (node (node (lf 10847144907794660253702) (lf 1144039658134208540) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270277) (lf 9298185957018279116896) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 7969849205141493235732) (lf 1958125) (lf 1958125)) (lf 3457357))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 90119) (lf 90119)) (node (lf 15503581351) (lf 1144046255204073500) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1035953266674679908) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 6789122477532624715798) (lf 2056431) (lf 2056431))) (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 9371864819434403758126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 1022418280818081818) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419314353) (lf 7010591500505180471332) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161207443) (lf 112158239719431) (lf 14161207443) (lf 14161207443)) (node (lf 16577405079) (lf 113263388508236) (lf 16577405079) (lf 16577405079)) (node (lf 119311374549144) (lf 1022431477373730878) (lf 119311374549144) (lf 119311374549144)) (lf 14020088513050675347516)) (node (node (lf 33537319477269) (lf 95665565057052) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094042145) (lf 14362280022) (lf 4094042145) (lf 4094042145)) (node (lf 1876069) (lf 7010609501709550452748) (lf 1876069) (lf 1876069)) (lf 3227927))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 112161729380396) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1022418279878557708) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 8560009910810986151962) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000833945388945089052676) (lf 125353386082332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 8043744282121173909550) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855378520966094717072) (lf 1022424878290599968) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 679987) (lf 7674692308155511570480) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 16107217008) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 8412679180088710447180) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510190621) (lf 1044959922616074328) (lf 6510190621) (lf 6510190621)) (lf 17249067199)) (node (node (lf 12819112079) (lf 1008918473160097820) (lf 12819112079) (lf 12819112079)) (node (lf 1613893) (lf 126459138850916) (lf 1613893) (lf 1613893)) (node (lf 108202919607636519910162470) (lf 7674566188674247294990) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3309861))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 131952938975276) (lf 12550774955) (lf 12550774955)) (node (lf 936861435992506508) (lf 1022424877082640398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211023) (lf 1153025968546758682) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 1008900883457245228) (lf 13892706443) (lf 13892706443)) (node (lf 7583703085) (lf 8043699252721969889338) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419557713788998) (lf 1022413883576811558) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566565) (lf 1153024871048380472) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 1135026961925505114) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 9371981929517390020684) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794263) (lf 7969660049559096819724) (lf 1794263) (lf 1794263)) (lf 3187075)) (node (node (lf 53328528777233) (lf 14362001436) (lf 53328528777233) (lf 53328528777233)) (node (lf 98530627489893313900199942) (lf 8855419057754612645974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 6493947549655459119124) (lf 62129454243881) (lf 62129454243881)) (lf 3227961))) (node (node (node (lf 1253511) (lf 3449251) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 9372026947921477763116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448463) (lf 140754333892628) (lf 14027448463) (lf 14027448463)) (node (lf 16040714415) (lf 7969822190140798730272) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456911) (lf 1080959577141149742) (lf 11879456911) (lf 11879456911)) (node (lf 16443220153) (lf 131953878499386) (lf 16443220153) (lf 16443220153)) (node (lf 16577650839) (lf 140749300326448) (lf 16577650839) (lf 16577650839)) (node (lf 2023639) (lf 1153030369009254462) (lf 2023639) (lf 2023639))) (node (node (lf 14698111123) (lf 1144046255673950320) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 8855419053356566134862) (lf 1564859) (lf 1564859)) (node (lf 17248821457) (lf 7305631306099873546252) (lf 17248821457) (lf 17248821457)) (lf 3260685)) (node (node (lf 10773348921001831055364) (lf 119854821228572) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416069) (lf 9371954915616207143002) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 6494001592850987663380) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 7527055302971760164908) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 1135033558257041510) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 1153018271696814102) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 95666571690012) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 927837188803641390) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595533) (lf 1022425977399590938) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107210014896) (lf 1153025969217847332) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182728842672787832836) (lf 1144027563506122759) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135252682408102) (lf 9371873843126332932172) (lf 135252682408102) (lf 135252682408102)) (node (lf 12765696388194831515674) (lf 1022425980218163268) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 9445872513900345131196)) (node (node (lf 4093911069) (lf 12482723868) (lf 4093911069) (lf 4093911069)) (node (lf 1441185969645944864) (lf 125358956118106) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 134706081112293) (lf 7969849200743446724620) (lf 134706081112293) (lf 134706081112293)) (lf 3162395))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 8855355984270085161004) (lf 12416589993) (lf 12416589993)) (node (lf 5436448837) (lf 1022431474018287628) (lf 5436448837) (lf 5436448837)) (node (lf 16980517101) (lf 7010555466210603302938) (lf 16980517101) (lf 16980517101))) (node (node (lf 112711552868493) (lf 8926461980) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 981880384332185646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1044959918857977888) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 7674701315354766327856) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 16912539772) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 9371909871923351961676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101288663) (lf 5903597691702104670220) (lf 15101288663) (lf 15101288663)) (lf 9445881521099734106302)) (node (node (lf 12819062935) (lf 112158239719452) (lf 12819062935) (lf 12819062935)) (node (lf 11953940559313576148996) (lf 139653278580836) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805324288167) (lf 6936768483318561112078) (lf 135805324288167) (lf 135805324288167)) (lf 3260711))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 8265105209906579554348) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027648652) (lf 1044959917650018318) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927727) (lf 7010501426313609642016) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 1080958476085460999) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849681) (lf 9298077849736501100602) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384979) (lf 1022424878693253158) (lf 14564384979) (lf 14564384979)) (node (lf 2023543) (lf 1153035866164822072) (lf 2023543) (lf 2023543))) (node (node (lf 14563877013) (lf 1144037459580928096) (lf 14563877013) (lf 14563877013)) (node (lf 8389107741) (lf 117661569302606) (lf 8389107741) (lf 8389107741)) (node (lf 2089175) (lf 5903651734897633214476) (lf 2089175) (lf 2089175)) (lf 3514795)) (node (node (lf 10625756950164750401552) (lf 15435874332) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127007486173379) (lf 8486511197877514797142) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 7969687075554907602964) (lf 62129454227529) (lf 62129454227529)) (lf 3359035))) (node (node (node (lf 1253509) (lf 3375485) (lf 1253509) (lf 1253509)) (node (lf 103915460059277) (lf 7600896323561772761134) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893165199) (lf 1022408384944848918) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992464) (lf 1153024869437767712) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940557) (lf 1008908580038639674) (lf 14026940557) (lf 14026940557)) (node (lf 12684927125) (lf 8043744288718243676218) (lf 12684927125) (lf 12684927125)) (node (lf 53332287348761) (lf 1022424879901212728) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466033208) (lf 1153049060707205182) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 981886983751221386) (lf 927836086473162780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325179) (lf 9371954909019137376334) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 1153009474932572172) (lf 123709622460577) (lf 123709622460577)) (lf 3211535)) (node (node (lf 11611218085) (lf 1035951066443415580) (lf 11611218085) (lf 11611218085)) (node (lf 7047094345) (lf 9371972930014716657754) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 8560081965106489327636) (lf 892971) (lf 892971)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 783720901215895596) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 1022395190134030348) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 1153035863883120662) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 113254932381703) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 119858445107246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595473) (lf 140752723329050) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818463007429755056) (lf 1153025969352065062) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237015) (lf 15033171973) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 125358016593996) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 140752723673156) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2089087)) (node (node (lf 4093878285) (lf 1080966172666970140) (lf 4093878285) (lf 4093878285)) (node (lf 4765294659) (lf 138553095848026) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1153035863212032012) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211553))) (node (node (node (lf 303109) (lf 3424613) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 113261241024556) (lf 3154485291) (lf 3154485291)) (node (lf 7315496973) (lf 1022398488803180558) (lf 7315496973) (lf 7315496973)) (node (lf 15906676941) (lf 7010591495007622332442) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 138546786828295) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 9371954891426951331886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1022413883442593828) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 7969885249331675054128) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 17046757502) (lf 2214797333) (lf 2214797333)) (node (lf 1126004373065261210) (lf 9371927886321861476428) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15101255887) (lf 6051198665889813790732) (lf 15101255887) (lf 15101255887)) (lf 141304224686305)) (node (node (lf 1564827) (lf 963883575726948380) (lf 1564827) (lf 1564827)) (node (lf 8412634141899923931268) (lf 139653412798566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 1153022669206519822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457325))) (node (node (node (lf 335889) (lf 3457393) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 9298140892434703007788) (lf 1417261) (lf 1417261)) (node (lf 12322920481182758551622) (lf 1022405086275698708) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 7674593220167616217120) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 1135001673023848492) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328744) (lf 8855364999165921312826) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564384919) (lf 1022420481317765168) (lf 14564384919) (lf 14564384919)) (node (lf 8523800679) (lf 1153029269363392572) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1080989263820882020) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 131955220676686) (lf 16980091053) (lf 16980091053)) (node (lf 6510288977) (lf 7674539165976971395084) (lf 6510288977) (lf 6510288977)) (lf 3211529)) (node (node (lf 11208532131) (lf 17046683676) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 1026938370838528086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 6789122476433113088020) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522875))) (node (node (node (lf 1384593) (lf 3473789) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 837765196256067630) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 1022431474689376278) (lf 1712209) (lf 1712209)) (node (lf 141303419363561) (lf 1153030366995988512) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 102263507845178) (lf 1204243) (lf 1204243)) (node (lf 134153036562580) (lf 9298140900131284402234) (lf 134153036562580) (lf 134153036562580)) (node (lf 66526963769369) (lf 140752723574840) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040507) (lf 8560262135479863541828) (lf 1040507) (lf 1040507))) (node (node (lf 2214830107) (lf 1008900880973791260) (lf 2214830107) (lf 2214830107)) (node (lf 4228358201) (lf 9372026966613175435342) (lf 4228358201) (lf 4228358201)) (node (lf 1859683) (lf 7010555458514021908492) (lf 1859683) (lf 1859683)) (lf 3178773)) (node (node (lf 10846892702916925472774) (lf 1144037459110920220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 9372081016405773746266) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 7674692292762348781588) (lf 811051) (lf 811051)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 8264979109117012951084) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 1022405085738827788) (lf 14698537163) (lf 14698537163)) (node (lf 7584194605) (lf 6936696432321592819738) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740957921293) (lf 117656804573212) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 131953073193006) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353737) (lf 1022413883174158368) (lf 132506252353737) (lf 132506252353737)) (node (lf 974947) (lf 1153022671488221232) (lf 974947) (lf 974947))) (node (node (lf 1252047976952643590) (lf 15301910628) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1515689) (lf 138552156323916) (lf 1515689) (lf 1515689)) (node (lf 8389353549) (lf 140752723689542) (lf 8389353549) (lf 8389353549)) (lf 1720444884832075838)) (node (node (lf 1319067) (lf 927853678659469340) (lf 1319067) (lf 1319067)) (node (lf 13624729795) (lf 131956428636256) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 6493920524759159963662) (lf 1892455) (lf 1892455)) (lf 3178789))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 117659287601196) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 1022408384407977998) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 7674692296060883664922) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448974183116652550) (lf 783720902222528556) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 9372026949020989390894) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 1022424878559035428) (lf 1761367) (lf 1761367)) (node (lf 1126035163149254866) (lf 8560262124484747264048) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 5972959257) (lf 1026940570734198874) (lf 5972959257) (lf 5972959257)) (node (lf 4094124077) (lf 1008918474770874444) (lf 4094124077) (lf 4094124077)) (node (lf 1843407) (lf 7010429357724455305228) (lf 1843407) (lf 1843407)) (lf 1157564759124345056)) (node (node (lf 1564815) (lf 1080977167783411740) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 16912449656) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 7969930266636251168782) (lf 62129454243941) (lf 62129454243941)) (lf 3457327))) (node (node (node (lf 598057) (lf 3252619) (lf 598057) (lf 598057)) (node (lf 90671650296583557193433100) (lf 9371972904725949218860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912858300559) (lf 1022431474555158548) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 7674638256163890004000) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 963865986829303854) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 119859250413626) (lf 3959840803) (lf 3959840803)) (node (lf 14430134471) (lf 1022425978875985968) (lf 14430134471) (lf 14430134471)) (node (lf 17114783959) (lf 1153040264479834172) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738707979) (lf 1080990363332509798) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341883) (lf 8412679181188222074958) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401054597152) (lf 6493974566855176880140) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326217)) (node (node (lf 1351717) (lf 117655797940252) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1144031961552978006) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461640) (lf 7674566191972782178324) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473729))) (node (node (node (lf 1646761) (lf 3408255) (lf 1646761) (lf 1646761)) (node (lf 6936768500368374268044) (lf 8265060175009817395246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434569) (lf 1022405086678351898) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347153) (lf 1153040262600785952) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10134659219) (lf 13690830855) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 9371972912422530613306) (lf 12819308695) (lf 12819308695)) (node (lf 12691900407449987383320) (lf 1044959920737026108) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089211) (lf 1153040265822011472) (lf 2089211) (lf 2089211))) (node (node (lf 33537051025421) (lf 1135001672419213340) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228325409) (lf 119861129461846) (lf 4228325409) (lf 4228325409)) (node (lf 1876195) (lf 6936804511016068513804) (lf 1876195) (lf 1876195)) (lf 3293461)) (node (node (lf 11745435815) (lf 1080990361923141660) (lf 11745435815) (lf 11745435815)) (node (lf 15638012101) (lf 9371972933313251541088) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 1153025968144105492) (lf 1941731) (lf 1941731)) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p30780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2475650558c96169214ec29d05360c3a829c3671f553a5e6de828f1d2d414671981731af9413e0a981d0a09b413458f4ddb9aca064c6ed504d93aa14845cb504b8cb6123c34950498cb6125c34948339e1a20ca823c6c7047e0d8c32987cf8dea1f3a822c6c70c421c1e37a87068f6f21643db50438076010424d844e9f9b05e463f47bb9f9a1eea820cf0f071940fe6f28d6f02f238a27b4c6570d1d1f3e3838f690f9d40f629188e090072164401503b86c20d7c46d503990f240de3a8838a9f4f1bd47d38706a06b0d6417d5033807600fc16682430505406615e9018a063182c349502f841a334a807d00f00c10cee14f82a5067540b6030900f015540ae32e9029849a0d9415b502780da01c416a50258cb21cba811c03b007e1a3c810c60b0505407e01e803b008235242c48d40a03b195c2db501b9e561f6a80cc237052920e642c88388e8f010c3a3475990be1d64030479d9016073c3ec879c9feb01847fa81e2a02f1b1c310857905f20bdc0ef833d0b1a1c1c41b886710e940560a3808085430a841045013902a1e0e43587829ff305447fc490b88aa130c4855001839e40043c34817902e1de64368778a0230fa427f500f9ffe1d5a806c51b0a3e2c52805c0f9023540265cb8f5f9746146458f47639ebe1d8a803c4a1010140161af835d15812176026804f06291aa6433885d0d51400e3ca876d90d61db2800c85f0f311c8636b864b08ea0efc3908f8f0b453db636d84c71eda168a403c8071fff21b43b14ffd837a0c4a7fdc12b06253fe607880809fef01340278312929703cc04049499292252c0404ff58f421d5a3adc4ff00c21d6c40c42d385a602027f9c70306b13fc602582b68f47217c3d14fef81d202027f6cf0f07153fae0aa80809fd30b347f3c65d05653f96099814109913f861958fe10a1d3f8e10a81e284933f4c28b8615097612e4124824500613e8637f86651f413f863eb87e3104d3e0e37f86dd0cbe1cba407c867101d211e2fd866f1f06211a7efc6450db23e6a7eec7e30fad210642c884090f70af414b47cf90f61f3c38dc6f70e361a8c1934fdb9e5621ba7ecc67105720aba7ebc07f05b93df630f8f7c9edf15ec7b74fd58dae192c38c4fd38c1a1af428b4fd1878a168a7e7c4e506293f3643e87da9f970d347e4c2bd071d3f1e1ff80809f8b1c0c78583388f1f21ac3c74fc38eb60182785c7030c2609441298f0a8f8f0c743cc885f0f8d1f2e41587ca9f8312c42644fbf8b6217927dec6310d193eee322871890e31974349484b909617ea3a6c74d10e13ee623d86729f6f05dc1c74fb5849a18527d9c41b0c291086210880e903b21f440e471f8dee1c7a7d8c3d11e0d3ebe328871e905f21c443987dc8e9f1d3c4174f1b8e063c6a7d6c25302d214161b38f8a8a031c0c1b3833685b3140403e850485af0b6403b82d69f571b9c09583149f532144339442190ce220220ec421083a00c27d3cf731f4b1bdc36b864b0e3516a62bd85a89e8f10547a34fa38e621cba7d0c36d0e5d3e7e1b9872e9f3b16042c282089f373c4c38c47538ea6211c2fd4f998bf621bc43e8846904b1d3c4124f9182ae1c0c7c84f9790e6207a7cac247066b1c0c19a441b8836105c01844a98952207a7c9c2c70ce13e461b5833a9f1f20fc4404f8d8b0616140184f8b8e060cea7c4c6d90e311ff642c87fc9f0f21c443988528e8f1d1c3b680c09d0f087c10c8e869f0b3c344284f8390fa21427a3c63f1e8d3e063228f7f8dee1c6a7bec2c70ce53dee2bf86c90c6a165a7bcc0c91eef09341b582b29eeb1b9c09583109ee73da443d4f678dee3d9a41fc867107d3dc611f8294909321242fd4f6f878a16a27b6c84110b220427b3c23706c20af43908f6705290cd61b383349e4f3c9c39047198dee1c627b5c23f05860a527b4c87d10dd1efe42c87be9ecf1efc42c88828eb7213c3ad4f658d7e041c1884f6387360f527b0c0f103a102c601d827501613d7e43687969ebb040c35f4f078dca3c1a7adc4cf09aa1afa7acc03d029a02022d9c5810b6618527abc1d703e53d5617b82f30d9a08b42f24f5380a20e7c20a83d29ea3013c121824504113d3e111822105013d36235839f07a53d267a48f4b07b20f5c230839b08893d2e1f983f508893d262358f049e8f1c0c12386149e8b013c11280809e87145430a4f41848618fc79fc4190c29138e27184df0d7d3cf61fa846109553cee02883f901013a06740866d1cf53ce613a82dc9e6f09ec7994f359e6602cc31f82809e6700ec05847a190da1e826b9c0eb01e235ca3f8c86b0fe13cc637e86350d921c3a797c0750a053cb60b3816b00613cae43e87ce89531d3443f44a3894601e42544f298dee0d8c329823f0e3e3c9e790832a8b2b15fc2ca4f258dce1afa791c7010832145a3f0c887071e1d463a887e087670ecc0184f1d8e060cd23e8c6f71e3a1d4c4378f190fa21d3443f871d0e3e1a642f587069e330ca434e8f189e4321fc78fc8730fa13c7637b87cf10f60ca4351871c9e37093419a4f19865617bc3834f1787fe179a78ac76d10d62012789c5fb10fe212643988489e230af4329836107161c6c787c7db1e1b21f443d4f0b8a2e3c2625c84bb00613c1e2c08663040e16ea782c39f07b53c0e20483c508ad3c0603a807b05b9178611f823b142d177e2ef807f0bc1) (ReplayFast.packedGroup 6 0x4ec07c91158986046a3bfc46301951da6281848d07a50bc61788f5c83c7017402c805f03c61e9c3bf87692227043c00580a4a223040408a510f8b260ee2886c46109ca0f4a885c08d016544263ae879ea20f1ddc3ae81faa20b1e0c08d5103810a0304053876f9ffe1dba880c10f2186046a86dd0db0ee143fe07e816302361e1c3c850fd89a60f4a87dc591077143e63c787608e373c34795871a8fbb1f743ed8f1f1e1a1c6a87bc6b5062543d637d869f10561f4c441871a8d3f1a7c35290f39efe43c67908326a1df08ac0f950ed8262437c07e87710f0e046a7e3c0411f8d00467e180610f121f9408d8011078d43ae2c983bca1d3202c3764a1f943e0d3457d50e78daa13b426350e58d460c9a871c0fd0231438606980d11cbd437e04480c0a1bb037c06a8da4a1b71e1c08c50d98dca16ea793c3411e4d435e1f68d22a1ab07540fd47c18afe160c22483f3077117663ab87c10bb11eee3dd838a9e6b0fcc79a50d390162202868c1d503c5433e13981f29da33bb4768837d1d8143361df84cca1971c0c79250c988123ce2863c3831cd13e7e7cf82b2a18b03ac05c50c38ef21e12860c0e3017142fe3298f7ea17b11e454150bb88f22ca285cc2191f8542a61b490a9215542de3b3877ca16b0d94859c24d1f1542c63298ab2a15f1b4438e50ad840e0c5256bc80701512b2e56b8479159542ae37083690e5d42a63058f8a90d70d0c43550a780ea04521e8c6610dc60f442da50a58ca61c7a426c6e10cca2132354c6d30d51428e1218284a143090c159509f8d9a1afa84ec2430c29426e0f882faa133416478e441d883a18527f1c6cd1fc5425e3668594a12b022c018509383e2165a79cc6551e7142462de85b6a11f1d643b8508d80fe01ec285508b877e132a844c6130509421e0758448a10b16f42cb508380ea12b2840c1f10c72167283fc33f20fb08ec195507b8cce185283cc2471e3941de0478f32a0eb07ac1405073873a0ed2838c629069a1c1a837c5eb0e3141b641c858a9d9b3b342618e109ee73dcc383506b87360f4a834c7f30ebe0eb2833c825110a3f52832c3ab0fb20182831c6350d921c32406c80d10c139de73f8e770986382a82ac31705e93f7e31a8fdea05b1d3443150178466178a805c6c50b821bb27fcc7570f5207da7f1c1f105e93f863a4876e9fbf1b242ca4fd18c761c3242bc47910ad3e8e11885e29f3f03940404f6d89da1baa197c23f065d3d9e11885e6900320047a4c80f098d3ce611b882a9e6b0e6c1eb47218dee1c8278cc03320593c4637a901684931c041244f038df63f8243ec6f71fbd21ce2bd8f6c90db00ec79a486b8dea3c62433c6f71e21219636d8fd090bf194c7b3485980a23d2242bc64d1e05213e2bd9054909b1bfc7cf433b8e060cea425c04520150a8602782a0908b08bc7fc483d806e3f8a41bc6ff1f4520d60768f388b4f15ec2d3432b8df60caa2c5c5790b15168e2bd85a283cb00dc0f241e7806e079a0f1c03703c50eb601c83ac875700e41d543af80720eba054c0330151029601980a4814f00cc05340ab806602aa08dc0450235047e022811e823b011408e4119808a0462088c035022102fe02180be8183010c06040c38086030a0fcc04703f107ee02381fa83ef011c0fb43b180720ec20f4c03703d107f602381fc821f00d408743c980920f221e5c04907950f1e02483c68e3b1bdc38e45a58af616921ccc87307311ed643987b4906321cc41a480d90fa20f23fbc87d10191fb642787ec8f5f213c3d747a5909e1e923b3c84f0ecd1dce42787728feb213c3fb47eb90be1faa3d6c85f0f591e1e42f87868ef7217c3bd47e390be1fd23dcc7e30f71204e418881290572164425481b90b2215a405c86710c91fbe43388368fb31f643f747fb8fb2206a3f4c7d910151f963ec87fa8f8320ac42247b190561f023d4c82b0f611e9e41587a68e9321b43a4475f90da1fa23a2c86b0e891d7643587a88bf721342fd43998fca0e62030c75f00c11d5e3ae80608eab1d5c030474b8eaa018200ac74b00291d263a480149e4f0d8c32986f702ba08fc79347d78fae1f8c4438f7e903f21fc439881f0a1d3ebe37b8fae864f1bec193432f8df60cba194c6fb06510cb637d832c8a1f1be4287458d8af21632812c6ff204940762c0901ca09718c482550438c62410a7f4c2431fd102c607680b09ec701447b14f798cce3de2830c6511f113d360288f4c9eaf08847ab505f811a3cda104c04f04110f5e02883d687b701441ed43d580a20f521e9c05107a50f6602883d89e0b0144782472f8dfe1cba0f9c03f03e5145e38085168e231bf438840b7807602da059c03b016507762c281dc874b160c1d24115807a0452065c04b019516ee2c085ba816b00ec05a40b9807602e22cbc57f0b2d166e2bf859a8b7316042dc45b78b0216da2dac5810b690ede02083b6876b01041da43bb80820eea1dcc04107710ef602083bc866f1c0c19b43398e060ce22ccc57f0b3116762bf859c8e2b1bf438a47138dfa1c4a387c6fd0e1d1c3637e870ca06718cc8194fd38e023f4a7cec04f1f391d163a28014812b025430a4a6594ca0b0c1638a1894cb2af415e8a64a0bb0f5c2c183a10d7d416e35f810b01354166307825304a21afc25bc4b5096e00c204dc60f0c1a026c7c64ffd9ffa0c3a82bce6f1d8e)) (q (ReplayFast.packedGroup 6 0x2c4a953d00d2011413682682a7854e27242958b12854f148c28f89a0853f0a7c1538614a54b03ec0be912ea5470f7403c87e7228a109c059426781f6043a12fc25f0bde099a950c7a903f54a7e01b8135008a0fc485c529d826203f48008118a53703ec0be92998276043c40b84f8a52f053c08a529588de0f4a797c0791e5d4a4e10681d503cd430e861810ea5231fd47e18005078d4a3e25584a5251b18c4226528b8312473e8e781cea5130fcc237906aa50f00e41f48fc2a50b022405f5283898631ea940c38106f6335a7a7cf4f05420c42055c0d7015549fe0498f8ca4fb034487651e1a48e478293dc0d1189549e63368caaa4ef44a463552758b8a2e9a939c12f24e303e408c526f8d6a0c5442e81250135494e35a81a703420c525d8c5c1176140be9298d1507ce348a65accb5205e3312936c6870bbd49ae7e1877d021d49a606b9267810e0292676d26719da0e1c66a5267870a0e2466b5265829e142a899c07d2265498e17b83112253050c894526181e2052c0e8525f83520ada92ecfc30f920c7292dc0eb03a149666508ca30706327a92bc63d0d5e0d5c38a4cb58432084c65a5255807200dc65f525387de0fac6884ff583aa3fd2928c14d2221493e2bf85830775493606b80df185d444e3bc9112935326ac2e089a8a497009408a4b8397062e1a924c0350072316a923c01f00ca02ca922d1ff1929490e04580caa4230fdc90852419f861e6c0e7523f8f12046a91ecca702e23232629cc5d0986314a91dc28f189d48e662b8c7f195e05f48ff51718c3245c291bc5730e1948d60ce819906212ece5d585bf176548ce58e8b190b822c5a809c11b202613e2918c7370e1948be0678fc2a45b1d8c0e7522b87f6484a914c57f0b02489e4f785c113d92fee5fd8bf90b9a30025fdc5c10b8a2fea912c0250165488e2c48ca6a44304c408d4b85939e17044e64b838afe16045c285c11705487e35a86bd0b02160c274846107a948762ad8d22a43715fc2c084050bca01ec11982270a12135c87b52198e4e1d0290bd2152413482465652158ab6156469052138afe160c1dc52118b02160c26983d6911f22344478080a41f34a4692855d196148361fd83b6a4170b44119868e9fef1ad47fb52098aae32aa8f1c03d23c5481e28e8b94a40b074403d814524071ad42c0858506220c4c1b88208a40301b403781d0a3ff15fc2c091fda3f227428fdc0610fb20ec28fcc9cf0b7e27328fbc3fb01de10fc256432990fe3c7c19451f58312063460c51f399ea0e2467251f18afe160c1fe83b8a3cb05dc8f251ef81de12928f6c16b02ce3e328f5ccb119ee0e2467451e98d5e1c328f3c3750e5d479664a8189031a318c61991e3820247860468f8ca3bf01dc0e851dd8d921c5280dd01b071d474632286d11efd424e36690929f7f0fe47df4da3808a47446d151db8bfa180c1594fbf844e3efa8ecc39b0771475e3f68818a3ab05248e9c4db07ee141a8e8d1d1034a36aa8e8c0471b5a0c241818dbd06fe36da8e7c7970ef2043a8e6c0ed1e65439e25890e6a3971b9418851c984a23c728e3c59d045a16528bec6c522f9471607680f50891421e0799086a38703ac22546838d0619f430a51c181e2413a8dfc157237b12c428751bb8c5e46e61a9911c8f271dcc3c951b78c5e0d4c38951b58c5e1c4a8d9c1570a1e209444290608d2f3dcc38c46958d2e17f434a51b18e6a42aa8d7c63109361a32432c57b10c9422e08b908aa157196485551ad897212ec0b68f8b04a2094c01851ab8b9a1baa8d4c63d0e29469e31d8714a34b0e9c2c551a38e621c3a8d0c6e10cb20dd441b519f8b7e190c7c9519d8dce0c428cdc16d0a014666375880d0b45465e7ae82faa32b1bb48c9c80b10a9464616382609f27187c7c9518f8bb6195c34650d3a1a63dfa8c6c7371fa1462e322835f21e946261af823b21e5461e37f86e10d7d461637286bea2e3191436885cd22e23dfa82ac883110220e4405858d0dda077c82a5183a2ee220a8c0c2fb05ea053408a428183e218e414048319062214a874d0e9110145fe2e6858d22f61bb28bec5cd0b1545ee4188862a0db41b443451799e1a3dfa8bbc81b0ce145d67c28718a2e7053c28150938c72424a84cc703213145c67c2866e8ed31da41da516f8302440a8b6cf5d22b945ae14981f6a2d3041c35f5167882a199c89847758fca1dd28b2c0d5014e1d943f18455078d458e33182aea2c3455c3a5515f81f20442227c5fd0c121122223c44f0c02111a3cec0df0f3a121a897c3df072e043c89783aaa2bb052c08a515b855644c28acc5a103f1455e3c18118a2ab00cc06d874a89b316b426c83d6a2a7180c309844a81570614055515181f6453e0b8810ea29b10142f2859d0bce18b42f2514b8d9a16728a4c05f00b611541e3811d228f1f943c65145872e0eaa3d8c10d05f10b2e3ab87b10595450e1d587d90ed544ee89d85e6a28303d4256513f81de12aa89ec07f227701ec28151398232003c0fb513782a2074289ac153225a44ce03c81d0949317f4304844a947f29242768a3ea26318fc84e512f8fb21e02896c1530a1144ae03f807709551d1e0448746a25303fc08a512781d6413a892c3e50eb1448e3728663040e16da890c81b0fbd447e31e911d8d961c5288dc43b0882185288cc217006e01140998fc2a22f) (ReplayFast.packedGroup 6 0x6cc75045ad81ee016c93583dd021e00b495691491d4e3a9423185ad07a9125602284951c193d468b484dd0a0d21b6202930280bf37a402f81891cb511a60228289806a016c98641218f12046202fcde900be0bac706812108d2064c6ba427f84fe180c1444469825e3a0c02d80f7004a008424480eb1e66054c43682571d5204443bb877d0f061e948688e911ea216c488b8ea485d700840828e2d02e205e472d8d75028a122202fc07907ba0fe4201840507fe3a947538ea91d4604ec02f8e0d020a0bac9748e2c80bf1014754813b07f23a941ee80f71eaa017a175c03500b600940828e2d02f235d40d080b31b5e109c17541219bd24bac70681051c5a05f409042eb81aa4af2090cde925d6383497284950242396c0a2846900b603dc012802100320bac9358ea3019a020479d84031d4a3a9c89780db084e4b9a972ccd719b204ec09c8ea91d364b94988c4dd25e912560168049008e3a94748812907f216c41eb4121a5d638340108019092a4c44753840302420202988d2eb1c1a04147168de926263aa40a4840526214c4e06f8171026e03dc98944959bd24bac70681051c5a05c409b846901ee01e403a80cd092a3a9c9888ea9262715748e75311a5d6383426b8506892b03340828e2d02e204dc02d80f701d236bc021926a88d34bac706802d07ba11a475282eb1d460fa41f38ea91d4e052426d92c507a61254281530f82a603cc962530d8e961e0c985c0f702314c2625f811aa5e701d424480f31aea10c475352eb9bd204bc07b92f2a547036c7535197825e457c8a4c0f70eee3d563c1911488d30f7c1758ea28617158c34942f1a28e0f2a175c02d221d044e097915e80bf04bc022805b004a100c1ff8ea71d4645549518d7480b711a470682eb1d36087c755805b07f210141ff8ea51d523a8c02f91971bd1017e2348e0d05d63a6c10f8eab00b60fe475284051d52130c1ff8ea3072e100c75382171d0608447488cd719b20bc41858ea1229236bc0d492ea80b70bac74d821f1d56085c74182111d2211a4706805f00b6015c10580f7005a335c66c8f550202040c1788e2d0d5616bc980828b0dce17941eb85870b263a94751839702321e143c4875f0ee60eb494284271b5e4b2c6ba84311d4e044c07492c4a60f436c94252fb872e4bec88b530587961f943c6811aa607054c2444f55805a0bac74d82171d06087c755910f1d4637a41088e9108d2383402f805b00ae03dc7aa859f0b623a941cb91971d524c0c25f83cb0fe61de408853038a0e0b640a985552516396a980c02b230a08228ebc5930bc9465e1cb805f00b6465c8af85870efa1fb41d751978986017c02d915f0eee1df43c087f10fda1fec98084f8a13f0094799458fa3ae13e2235c55d1d4e0fd423083d285d7336466b82eb1d0608347488305004a00ac00c8021005a0864755909f0b624bdc25b86bf1f7e16442c786c907f20f542a1853708c211ac2229008a13f3a941758e83041a3a4418282191d5611a4706805f00b6082c07b802500420064015802d19ae33648cb840525ea12fc25b811b0d7e1e2487d87f51d460e5c1e5859f213e17928cbcea5232e3aa2980c05f04160e5c1e383cb0756167c23c85e508063a9a8cbc0f708d2383402d84c302361e143bc9196a5fb05e496c519785d63a0c1068e91060a11a4706805b19ae33648cb82ed25f94bfe1ff83b885d711a4706805b01ee00b417586e5060a1b9c74882131d564bd475492f71d4a130c08d87850ef20ba497ed15f1bd14bde1fc83d685d7335c66c92f705d54bee3c292f98ebe0eba97bc103021237a471684691c1a03dc0be92d4a5eb05542028506a5e7457c8ab8776a5e3008400c83fb12954bb621380eb01654ba60b88e5a88d3082c07f92e905e600ac17b86cd03e6095c01692ed1d56443c7518e9b04223a446f4812106123a8423492eb86fe396a234c2111d223efc752820b25d6008400c80810bd2122407280f30cd235d46d78ea708aa11a2974d2e919ae336418186e51d224b941068e82a5df03ac79952e9a5d23aac976c213043e3a441818e9aa5d303fc6f4805f00b6082c07b802519ae336497691690d9a4ba42f252ed81fe1aac18382f6a5d7017c02d80f7004a4ba603c83f908060ffc7528ea71d4604443be87ed228a109c21892e7816635d2972c10705d54b8e1da8ea2a5c30e6c1f983b4a5bf10fc25252dd87fa140a96dc0db0862029a96cc087014d4a2e09b928aa00304c4800811aa5af08cc04052d5825e49c68619270a5a70ff404052d1810a033c06052cf8c5a1a3a966c0d1037e36ba945c0f925154b2e04580e301650c0618086bea58f3ffc3af92c6a59315c475652c7886a06341d5800d014d4a5e0809296a24b012489252c58032008404052c3802e007c0404f5d9eba0452175c2eb0d7d444e7ff9112a58310d405352bf80ea01e428550fd8802118487e52bd80920e5c83252bb8466179295cc2ed0d7d4ade33085b6a2a304dc8a8408f811e024430a52b58802052426b8502a21f0ffc88752b3852602fa958c45501814abe14780bea4d700d493552ad806a04ec1f6926aa5570e5c2d083c88153021421880a895af038c7994489807603ac040446987ce0354218808515ae122222fc45f08d21852954c6c30e0d4a9e1af823b0e35447e1ab911ea0134a9c8048b8d0a4a))) (q (q (ReplayFast.packedGroup 6 0x53c96943af8026001472d80df01fe383409881011c5a03dc6d783af1d4a436c26c43af8b5a00e4751802d07e60ed42d680391d460fcc07b8013020238b407f8e0d000a396c01681030142037c098842702ee156c3ce83af200116b60168013020602840028e5b01be03fc7068131228513f61fb808089b3022495840a187ba0fbc1f08eab01423a92234c03301be04c487e40a199ae33641f383ed1d46136475440058026040c010802d19ae33640a580a11d4e001496284891aea11a41f783e707da0f847558ea31d523a9426cd0fb09b21afa234c1011c5a03946d780cd08d23a9422a81e888d3040471680ff1c1a00cc022805b01ee00b44368ea9026a1d2c3b6878321be046c1d7c451097e0f4a0f4c43322dd001603c80130296074400292c91d5100161ee80a11d4e004c07f8e0d008a016c07b802d026a001475283f31d4600e40f484bf05d645820f4c03901fe383409a804500b603dc08d878908d23f0a002c01301fe383409a80a11d4e03dc26181e9000a441407f8e0d026a0f742d641e98026028475387e71d460ffc75580ff1c1a130c09a83dd00f2011402d80f7004a0ebc40a879f22aa35d479982570aae13f43748e9b05d23a0c98285c103d11f9e07f8e0d026a0f7407b8f55007203fc70681350b5b011402d84690e950286009814b01fe3834022805b004200642d680f325e23aa40408ea3026a0f7420183f500723aac75284c3072e0ebc3f380a10e950ebe00980ff1c1a03dc88240a1802600941d583af084e162474182e91d3602cc3748d750142274a8a2c087102f48b40534013824a004a0fdc1bb1b5e03440d28e5a818b0fd423183d280bf1394175401380263aac0628ea907e2017c6f4805b01ee00b4706804503f649ac88084bf09863a94175c2eb07ea451475344fb821e205c27d41fb9c1a07ec75280c51d52465c6f44289887e02ca0fdce0d03f60fd47538289228b037c2348e5a851303147548de9008a004c75583f105113f1e7e1877d22bd11a606a914883f737a40c48e5b03f612fc706804500263aac0628ea907e2017c6f4803500b603dc010801902361e243c68fc30ff60334234808083f738340fd802d008a004c75580c51d520fc402f8de9006a016c3c482eb1f8511a60a88e9b0dd213ea175c3d308c24a5475380d51b5d07ee706805f261503160098eab05d63a9c1f78fc71cb6037c0fd8ea507ee017c6f4803500b600b426983d308a211a47068105029238b496280c51b5e010c84790de88d3037c234514380b603dc87ec04522c10bae0fd8ea5005a43f20fdc05f00263aac6f4803500b6450c753840103f638340a492c5019a44943cc82eb256907ee6f48fc71cb6062402f81fa8513017c14451439bd200d402480131d560f9402d805f1f8e396c06f8fc30efa03dc8a18e0d020a453c71651438092016c0098eab07ca017c6f4803501be4c32175c5551f8e396c02f8de905d6073a7e3c05f00263aac6f4803500b616b4753886d1d4a067c0d48e2d1b5e03540448455224a1dc4060486d87ee054c26985650a0512563b890de80bf37a4096805d026e04bc09d8e5b1c1a3aa40828e2d00be35d40bc8087092a3a8c8e98ea5072e048c75385ad88024c3a24ac3fd025304a428341238862450c96d405f9bd204bc70681391d3604ec75481371cb6017409680131d560094010848907ee0ff42008ea51d463a9c1cb805f25da048c3f9875f0755048e95583031d21017e22a81bb1b5d004e6f480210246004c09b813b1cb621b475440138246125402f8de9006a016c010801900263aa4202886d1cb616b40408507019a038c07784bf1b5e3a9c7e3884b1c1a041426d8e2d1d4a02241f0908f25613f1e3c18795039e155428545ad829238340fdc0f724e1004e091805f1bd2016c07b810f0eee1df43ae87ed1f8e109c2d68ea307d245141d883ab1d4a161c00983f91f7e1794748859f03f53f1e6f4805f092a048c912805b01ee033407792ad1d4d16b607b810f0f021fec24a805b004210fc75392ad07da03542ab80cd01be36bc27c8fc71cb612fc0a28e0d0b23130c9448ea4824737a402f84951aea16b48b28ea902764a8c07b810f0efa016c016812325c649ac956928707c63a9c7518ea50b220f4c2f4848f076d4a8e02d80f707ba100c951926a824712fc6ba805f01ee37a42d691651d5204ec08787770f064b94962812302363832972c0f70276043c3be849500b600b406692ad250e3a9c75185910bd212741db516581ee00b420290fb1d464594706812f021e1ddc3c1812f26154596202849500b603dc010801902920204066916524d60f7c8ea8ea4a2cb041471680870032101401081490102017409b81391cb63a6c98792f301ca4bd47538daf097e136c752839722c916b66f48cd719b216b4097813b027238347548e9b262245a22d6cd750b5a4b8e06b80cf1cb645260d48dae8b5b35d402f80f71bd2125402d802d24d60f742d6842722920fa497151499bd2017c6ba85ad084e125407b805b24d60f7408787770f0600b475492e307ba00b466b8cd907be3a9426c9169261638321d4c42707ba161c1d483b71d4516b624a80f700b649ac1ee810f0efa1d9c0108019005a335c66c80a7010e02147168daf020a042470686bf0b5a3aa426c8ea507c23a9c98780e91cb602040aa8e9b06fe) (ReplayFast.packedGroup 6 0x536114827305b900460a68010875f0ed41d783b8a1ff0fb4070874aa1fb03bc05c48438ebe210a87dc3f508c20f62176c3ff23ad00461768f5c800700449488003247d43b602281350eb1425e84b81f283cb084c2c481d503c90aae12782ab012943ae3338474a1b70ffc87550c381f604ec0be810e9eab087c7a8c1410eb13c563198690801300e43f5875900120eaa755c0ed023d3aa678a84868003000400181629d4f03cc0e84ea59ffe07ba751c4d30a113a6e00989c89d2303cc82740978132025c30a4e838d123d9a72dc4671c1b03a42524de98cb610546d7c6310c29252e0a2894a8b1f163c1d54cd98e061afa3b4c2c30ce1161e1fa83d4856b437c07e90da855b0ad430582ac852f192414b44fb8c6a47721d4cf1d0d960806301871483f71c04220808d1fa6023a050c0a1088904a60a581152222040c28b411f811a3cca009c0130a3a146c4ea41118d861a5a083c9cb0a562c52050c63f1e66111a02fc6570b69016e0cf8516805b03e496a40139396148c5d14005800a01fc03d805f097e36bc00983e301423a92009c11f0026383407f8de900b603dc0168ea5009204a40fd926a805b017c0168107000a01fc25f83d70402001403f802d00be12fc1eb86e50b0d041e01680131c1a001403f805f097e0f5c2cf811f01fe37a402d80f7044e08b47488e8303aa441c088405f823e004c70680ff1bd200d4002805b01ee00b466c8ea50142041c75582271d22011c088805f0ef9041e09481071d52336475280a1023e004c70680ff1bd200d4002805b01ee00b408784fb0efa1ba474d82251d22011c02fc05f1f85041e66c8e5b1d4902860098e0d020e001403d807f005a028475383a91d560fc41f58ea91d46136c3b443a9805a004c706810701423a9c02c811f01fe37a40828e2d000a01dc02d80f7004a089c1168e911d06396c75481110efa1d9c3d290d12526095c1d492fd07d235d4751843f0169396e00991d51c1933660098e0d000a01ec03f802d19ae336472d83e307be0f947548ea31d5643ec7a84e5b8026383407f8de9020a38b40be80131c1a03fc6f4803500b6012408f81051c5a099c3be81fb1f8504a60098e0d01fe37a4082817d1c59047e0098e0d01fe37a4002807b00fe04ec0948ea88027001403d807f002612fc08f81351b5d047e009800500fe12fc03d811f1b5f141c754486d863a455c3e1458787a64adc1eb42eb82121afa08fc013097e0114002807f00b603dc01684c31d4a0f4c17584611d4e0fb408f8e2d020237a401a916083df02140f7411f8026130c752802d000a01fc25f83d3252a36bc22882eb01ee436c86f4013823e004c72d85870ae63ab23f3c56903a1161e002846b80f6477a0f7c0cf014d047e75381ef025e37a40998e9b08d603dc08f446b800a08cc755822b1d060894748807f005a1e2c3d3846b1d461624949446b876a0ee417683af8c6e165a0f7c045000a01dc02d80f7004a00b41d78de902060284235811b0f121e0c7e19155006e35d479981ef1d050ebe01a8045000a016c01683af0f4a11ac1448fc31d460fbc7558227045a3a4474181d503ce161c97f446b81aa36bc00981a91cb50ebe3c480f70235004e0098e2d020237a409880f70312430c910401381ee48843c587a9002636bc1d78ea708d6119c002807700b60094065828b259a3a841bf8e9b044a08ac7488e830b5b07540fb4591a23602ca235c3af1d4e011409880f724421e240bb80131b5e1e147ff800500fe016c01690010aaa11ac75180391f860f7c1f58ea51d56118c1ea85dd225511ae2aa800500ee01fc23384a5084e10fc96c8d74875f03dc0bb80df0ab64002144c03907ce3f0a009c17701a243b422880f724421e243b987850ebe3ffc002807f005a40040098ea507a6134c2ac8ea880271554044807700fe136475384a5084e029c6ba843f1d460e5c1ef83aa800b03dc009810101fe38b470680051cb604c41d78ea708d636bc068808905123aa42d680ef1aea05cc2c8922121fe40043c28fff0a32029a2c8c4bf0ac23cba144c591000a396c2358daf002603fc70681011c5a0a2475280d1026203dc01681770ab2073c8008795097e1db41e9879d88a2437a144c0051cb611ac6d780d1075e3a9c00980ff1c1a04c4022805b01ee44541f187891f864a1c0198ea31aea03bc1444591800a396c2358daf01a20ebc753801301fe3834098804500b603dc1fa840107f63a947548ea3222a4a1c3c4446b875e3a9c0098cd719b203a41448ea30b5a3aa42358d750b221e143af879d1d4a0e5c96583e9084e0eaa3cec0e9004a00b41fa846325960f54921843b0cc644c4799459180260ebc75380e90b5a3aa407f8e0d000a396c09880f7005a046c88a84bf018a3a92235c013075e3a9c2d68ea905123a8c07f8e0d000a396c09881011c5a011402d80f7005a035c0b98591039e4a1c3c4811b222a12fc2358ea48b5b008400c814f080202022c8c2891d4600e400980ff1c1a001472d8131008a016c3cc879b0eb24a1c1ee8ea9029e4b12144c3af1d4e004c07f8e0d000a396c09881011c5a009401683fb0f3a3aa40bb8559076a0a242138d7501ae45121d7c0051cb6004c07f8e0d020238b4081805b01ee00b406f80a108d235d42d680391d460ebc071879d1d5215740bb9001097e16423cec0210032)) (q (ReplayFast.packedGroup 6 0x35c0b98816a6d318dc2ca536781f6473a9b2c5c50da61bb29b1c24f049600c29b0c15d26b94d7e1b890aca6bb0d7411f832aa6b718942c553598af6193441544b389661afa9abc64d0ea54d5605d845aa6a70dc48b153518bf20caa9a7c08d02dd4d36103830ea6970dc418647b98b9a1ee2971d12325c63c1a9a4c0df20014d1e175816e907701ec2f447b98c3e163441d87ef0f72215413093458bea19c28bec7b704c9424623d866e906345f4418866e9fb31efc40d82950ce207d4848480d8c86173430c857d101a21a40fa881b1fb14d0e0fa8317061d4d062de9092a67f197c36e85b6a5630914958533d873a4cda99dc03f007609fa215c42b0ce54cd68a593350b2d4ce61a0833f12fd4cde8409093266b0ffc1da5333882a112a84dc6cd21354cc6352882a9e7f18c479f532f814618ac132532d80f601d416a532b86ce41e2994c0ed01694c9e315882aa64b08bc16a5323848e0d4419c507986a241e2990c40f0a1d3ee63238fb8a63f171433843b38d9a0eca221c43d08861852859c36d216545fe30c917ea63b023c059531b81da02e269fc5fd0c121112100c2010671299e53381891a7d4c663248670876718dc2ca83b30b2d4c5e0f68030a62b0dac78d4ddb880e18526e3c0610fd2121a69fca6702fa386a55fcddb0312063469f4a679b8e05dc6ea4a1b957e286c5335313844a0822988c0ef023d4c3e89482f8a2c7081c8b14abf858e0af455f50ad8dca42b274ece9d06fa0dfc730530d8b8a302a985c0791fad3a7674e83811ccd4c0e14292cb21414c0607a82dc87470e8c25e4a1b8586286a8e3d1c70bce165297dc50702920554186480d8da6190c2e285a5101a1bb297ac61f04c94bce223844b0082106a78bc5971e2e1672978c0e705b90ece0f683b2970f1b4436c8b86a5db42d40b481651f1a0dac8298f750dce080c17384b719b14bae04680b6a5d33e4c973c75310a119d62e6861910721edc40d917d04ca10c433a52e5867e0d044b852e384660fe42f452d58c661a4a83ac24520e94b4e10386e522460c3c2de83170dd94b362de8670a5930b0c8c147698b9a1da2963c24b0406077295ec6210d8e163295bc625057a099495ac173071d1da63248768a56307ac0ee49258b0224947c652af8c32173441c881b22fa10bc33752ada1d24742955c62f106e1aac38752a7846617a28c1c6450c3247442e69182a547198c89182070b7a3f628a7c86f0bea453a94ac2430c661852948cf0722464a1e1fc83d2a4eb193c2df87688fc3194c16187e10e3d46563118625144d401e8ca86709ee73dcc7bf449f893e401a938c5cd24e945561a091548007011400147218af61c82789c6f71e253a8e2b08ea28b1f0fa42c751cf826e473a934c3df257921b6099886ca0b31c0c82c505d80a241727aac3f11ea91da630d8768a4870cfc953500181fa400291fcf9d260148b61f192fa82231b44088446981fa11a20f4c0d503d1482e06b92c6a29b0224957513b8466453234fc405227517c62f8869e8f8318ec3e0494b809a252a133c13904cd136606a84d8a3c3035495851df87d64aaa88ac135222902a606a80a8a3bb00ec8f051598c66482a881c0cf2205402e10991588afb1b4c80543998afa0e620a6c0ed02990bb611682ec9d07100c74143a986a60ea28ecc5612569434610690d0a2fb18648be51d782e649a2432c64d10c9463e316918ea21b0fd488650cf8452433a870c0d521c1437607090dc909f1b5c427484b825e212a150c223054120de32c8836906b08bc41a4ad781162b5a8eac14b2221368e0218da2a3a70fcc8ec519781c6490a840c6cd210141ae1f9906a9ec70fcc7b14f57807e3d5a789c57b1e263e92882c3691e3909261248b9f0c3e290c30d9104a29f3cac193424984922e948a7854b1e1145be1ab8712a2bf0be4865d12906253c260098b8c8493272c7848249069e4412124c9cb1e1217ac2f790cb15c2457c8b786a322aa2e3420c8249220b447c5d1424986be17bc2f5916f0d463dfc43f8f1f0656055c7848617123a24648828a990cba09228b7c35f220e45128b2d2e10b69457e58a86271746453e88f8f08a1973c248658b150c4e3e445d150cba196247448c8013171a10640b6851706ce46b2865cf091f230d547ca4f098bd617bc52186290c5618945d18b1517361b248a7873117422e9436889cb06963c2454c82bd06c2219c7bf831711061efc14a81f51f222b841b38353061a44a417b4f918bd63dfc43f8f1f0bde45541958b8d02ae106428b86b71ff93c2632e8a430c522e8c8a78731174a2e843688625173615fc37e862b162a17ac30b85ef123a24641a58f91171a106430a824d0496093c570835f1efe21fc78f832b02ae3c2428b4f9194860d2c3148ba3229e1cc45d28ba10da218945cd85eb0bde4554570824d0e3221fc7cb8f910bde17ac368915515c215fc36485ed0a1e12bc25890cb170145561af815d0fae0caa8a7ca430c4a2e6c314906317454526370872ea28b17ac2f790f2a28710142854fcf9e0e081c7e75105a20a441e3688ba0a20b0d0c1b08653047e1c6c4379045173621843828f7f110621fc4208f1f06560c9c0ab869d0d9a1c1c838861b0c4e290c5cf8b15212607c42de85db173a2e842d286ed03ea0c5c17c801322522e3418984190d6e145a7f5c22f1fd5) (ReplayFast.packedGroup 6 0x5214571834306be1b44360862920e22e9e7d38875279e2e9aa42c6cd28ee520498a8ba7067a0d443258a450c520442a41c523139952061b2931505ce4d32a3fc3f9045a17a29a6c6ab269951f602480470b5107fea158633059a07fc347869308061792a3dc6311f6951e616c8eeca03741fc19f82bd203551de36686cb17593ede1618fb6a8eb4f74790935ca1d31b448748fba9527191c3248a9297632ea45d88bb8976749c45d9547397762efc2e68baca8e30fdc1eb546f85863ee2a36c0f105b94b5e20192d68fc30d843f0546b8ea20b0c1c75469858608dc97a54678e663f42a32c027005605baa31c0c908e9518634886950c5e1cf27fac20d1fe944e63c387ad2271517e04280be9d5709d4755545d87fa010402580e71fd541b62be85c120d9516e1c08ecaa8b303b416e54578c621a44347849b0e794ece9d990449baf35840c98dd6a8ab10542478444a8a702dc97582530671514633d808e9f7b123c32d8fbca0f7093483d51d7a01e475aa23c631288d49ae07c926aa80715fca0153578df24d5a7dac7031f694cbe1a5932e9e831c047a0533986864ce279fc7011e7d4b261b092c8a29b034c8a647c18c1a1f029b1c62d26c5513e36c94248b531b5c2d4509d8dfa42729c7c60f271d4aae39892aaa38315c48e05161808e45823d8c3170f6141563629054a89b01dc2f4544b8c621a3a8bdd17b0af9512620084a4a73f1b749cf544789361a4aa22c4770895510e31a9334a35701d425251938b9a46ac8c98647090219ba880c0f92201510611f83269f7318747dc543f86820d0c506543d971a13b45bf543b87360eda92fc1ab24bd50e62408672a86f121430e8672a86b191433753818e0216043318f40a6c7195c9b151a58d2211142de91a4883b196c20e5013826a404a241c48308ad10e6337938108714dee313937aa86715e4311942ea8631824226542f8df6194c11f882aa3571b148d5541d8dfa50728b7c63d22dd50b633390a0a857090c32e82cd055d1f567ee88870faa20942588f7f0be717cc28754298b8a2192a13ca5302ba25ea8b8c48522e150963288f7ea847194c3288a90a843091c16a5327a64e220a98bc62d0d9a4c5aa0fd1451ee5500620a9400a83b199c84e4263846e0afc131541b8c661a3a418c5cd106129262fe8a49089a0fec255518185f604048c05419a662153402888590bb60ecaa0bca8b0e3150563558836a827100c2524753847e1d4a140c2430501504637d823b264f1024993540f8ca21c627ddc6d11f7550362548f88a8171b2c1a99098a81319147c45407812e05ba196c3450476187c19654059e424742a01c5810bbe34aaa00c65b091e4cc48e98444a1e70d8c329823f21e54ffe30982b2a7fb02ec15b47538caa10243a95379881e4de27a4cf4911014fee3058284a7f311dc22c53f78ca604422cac62d0b294fd63198282a7e707d452dc5c1109d16a632585a893eb1864415499594b627d44ca47d186be1f424fac34313e94fc63648596a7df02dc97580910a2d4fb692187b2a7d718bc398870ca7d318ac9ef53e79d3a3b2298bd335262d4f968208fa4a7c71b449ee53c186c2194c9e053e1807e00f417d53df8ca2102487a53dd86c242fa9edc35322cb1b2c3884afb8cae4592388cafb0e214f663658710a2cb176c8b28594a7af03241564afb8e8218bc38a4a15942a296415e8ab294b70d3c1a08afa943f296c50f53d581d644da981c2430c660b3498153d38cb6123c34853d182fa37829e7c80b25a54f363b680c289773f4c25d8516a7970dc49695331891e4cc49d653c984420822545c65315154f1e322861b1ee54f161a58237256d2bf61b883108bef1c0432e8f408be317dc2f84ab78696219a539cab715fa0d8453953c3809e1c0c318865d216a09341018165271e3eca545c65115153ed632e8fb4a78318a41a68f72a5db4bb498a52958cba4a529dfc3fd0a152ade1af835d156d4ef611182d4a77736e4068929ca6af15ec207935694b70d0c19f8a5aa7731b2c7e853b789320ee29dac15d1e054ece417838ca7630dd48a453af8dc20dd48124331866218529b1c5db0d2112ee25c84bb26c618529d6c631091e4cca50ac2c7058628529d5c72703814ea61e289fea7370d4c9cd53a785ea004417d5347812e4d1a9d2d2bf209d4e8e1b783a8a743454c159483ba286101441d539f8cbe16d284ec63d24ae427298cc2c326310ef61fe83bc951b1544546539d858619243395335808200fc2ce5317a62e4cd29cdc36d1e354d9e0b89366a73318c49cbc419089545f63149071057a08dc8be8876a72b15ec326840f10554e4e2ed91228d5315ec3544ffb8dce3fea5a3c5c1168d4e461c48e34a71f1ad41b3850502d221740b28f8ca71b1b9c82c533195ae11d2997c237057a4cba931c37124c54a8e1b892a2865b4cc419646a58bee1a94193538b822e07d418a538987de4902403c0a707de201a9c3c3ef0eb14e16126938382da14129c0c5bd074e16529bfc1570a094df606a8747890e1d1c4024299808e010c14c537b881220aa9bcc65510554ad611d82c720fe4ad497a5377809e01442dd53758c260a0a3d7c7af0f114c7e321931ea6e7294c15e8aac900f201c243537183ae0c4a9b7c1d704114db632185c50da616929b5c36920f118e631c8598a007400c0e74817810e)))) (q (q (q (ReplayFast.packedGroup 6 0x27cc3658bc30bd6275c1a7904510ee20e495e81df10365004590893712661abc35686ab262a520485a92c706ca09341738bb70622467c9e78105177a190420d8dae863713ac3658bc313ae0c6c2fbc52317310c6e12b85eb0b6613ac3658bc313e6275c1a7904510ee20e495e88751016206c42094011642188449a89310d821abc3569477154a459c2fb8f4127022d745de8641176e19c4337857d26da0b2423f831b1fe951de310834f208a21dc41c858b074e21d4405881b26871da45de93430a8e2e947b68b8a95374d0c5d2873d039239bc54d9473a10e44da2dac5b517853db636a8f6c94df191c537540f87f20f523a9c6fb0ea54d0e318849b083211122d9c5b326865006a0084eb0a56275a2d9c4eb0b662e649ded40109d616d280ec61308891b3675a85891d0916d629189d68b6727cc2f584eb0b822edc2f589f30b9a16f427586ab0b6616d432b8bbc8b6727cc2f585cd09d62ef436691d3083216f435686ab0c62195c80e85b3281e1a442248207238a09b49de540f88321aac2de901d0d5a18c42d986570d9a474c36586b1093a18c420c8f23089a047c1369456a80313ac3658bc2a68713ac59086cb0a9615048045199a2462b92852c34306be3dca848c5c123313ff632286d110ee21d4437881b10163c3433886ed06fa4742537c5cd212113ae4f986d10bd61b04275862114de4294822869710ea192c328865310164d0c29f8ffd16a94d0e29f8a88a14b13ac1a6834f0bd627cc852898f177f4cac4b84a6f93e613ac2f593430ca218840888a6f06862efc5704a6f93e613ac2f593430ca218840888a6f0d961ac4a00834f1d3550060b68f22a717206c1c18670a68713ac9a18b530a5226d29a1c4eb0d961524971c013171a45c62948e9aa193038406d82649ffb1b049e54fbf8c625002275c9f30da21b2c275871d27ba3f541af8aa3176a520457544eb94de45c44f986d10e2e17ac36586ab11061efc27585bd0b822ed432b901d28ae07d415c91231546194c1b0885f1ee2292c9958aea89d72204405888313e61b4436086ab0dd61bb418b8ffd0d96210418b90c915464d0c1b38aeb047e0d8432984eb0f7e45c44f98a6f0da21c5c2f586cd0d621aac0fa830914b63dc45da82b90cae515c7df84e9171213b45d1853525c54d0e3298a6f22e218c4365892f125a27cc36886af0d5a1aac9a1830f1eea0c445da81f51712049432b820510be13b420d8a4b174618541238535046a2bac971cb9722aa2752864c9f30bd61b2c35590c8a2e327cc2f586cd0d961b04355947317763eec87492c911060c5c551884121930dc49c5830e94df29bc4f986d10dee17ac3659171281e4e140b693230a92508c38c88830af22c7c5519195149643245ad5171a2e227cc53786d10bd615e436586c1163e2bac5cb862308160d7c38e8883110250bc40592e2a2e351dc29a9170a5c72a8c1b8934325a62ed28b8c9f30da20d7c38e88811016220c4208a6f0bd615e43658549163e2e8c5ad862322e219442049411177650bc5258aa306e24b8aa3bc6cb15d629be4f985eb281e4294a3b8a6f208a0d3c4c74a6fa81e51dc2f589f3214a1b4443a886f10163c347ea87190e3a2b941ad85490da21b049698a6ea8ef27cc36893850a9251dc4378f0d0e324f743288a88a8ef05b42f59045067a1402a07c6cb20994296368834321494fce29a904ca6873f549a18880a7c73c34a074a6f8ca2194c5375343901620fc4f985eb0d56296c9a1857ca14b41144378f0d21494e2e0fa820714b62ed2971c9f30da217ac36586c125a650ac9f98bb4a1cb0d3c4d04bbf8a52263a4f9cbbf13e614a44e950a586be1c725e9c36121492e9e1af85f4967f1b644ef4ab58686266254dc6ab1cde0bcc89481ab062127ce9718b9515362ba44f98bbf0a562ad429a8b3e956b2efc2f58ab510fe1d34a3b904493e714d44f94ab5a7c618c435784191f6a2e9c29a8ab527ba1b642a38bd295372a6c5e08bbf068617ac1af904510de3c3479585f58e3e1c742fa90e4a6f34e2c266535b847e4de2419c83326b5520e2f28694977f1b2c5df53e3a5c62e9c5dc8b950c8a4f8ca418547170d520e2f586cb177e18843608f7328ef0d3c4e953e3974e2ee432292e3172a1b2c5df93e306be2ba29f1c5eb0c421b042a3816d170e140419e8696a5c71b2c9718bbea69b191438f52e38a46274a7edc7431f412eae366837125c64d325d3cbc11537150454d8ba10d962b8e28d8bbe9537152c5ca45eb8d9a2eac36685eb171e520ca3b45eb8d9a17ac5d38a9b0a962ebc1b086cd174e2a6ca3b86c10da2194c7b9834f139917be1a1935d1fb64aa22f5c6cd28ee2e9c54d86b10bd621bc2f78ae327c62ebc2a58541171e146c5cd53e386ba189c58b86d127ba21fc78f886b02ae3c8ca4245ef8d9a51dc314932b148917ae3148a451e1a17ac571936b27c62eba2f5cf2b0bd617bc1ae834326ba1c6c5d7854b290b2e3c0ae89cc9e7f1cd40094ba78d9a2e9c5d7884d28ee3cfc4268735173614a44e653cf90ea202c43b88410da61b0435585a526861bb279fc6cb175315043a14ba786e21b34a428b8f28ee1abc9e78ba7148a186c313824317522c5c32e8f3ea90b1b34a428ae30da20dc45d385ef0bd645544e64ba7a8ee1b34a428ae306860d7c36886c1174e4aa29e7d4770d9a) (ReplayFast.packedGroup 6 0x7cc7a780ff2866026c93186b50b0216141049176a867039ca1982da9e9f1ad430785ff0b0216147a754338d6a0a94151830ea4b34964a0082212865496691c8ced99da496291cd23928ef15fc2c28271283f08a40f95239a472507c8f5943fa80250ce7ce94318c0a183c1b8920303420acaa00c6b52801507e11086b506260c3c0d191eaa4730bbc35a857f0b02161439d925703e63d5c114830f0626068c8bb8371247247cc9c08a1b14cd49e66579279193d502e6808cf7070a32c27a7cf4f21ed500618781a306254ff6306857f0bfe160c1fd93f988960eea8ebcca71856323406b813723ad49fe082927e9f3f18143078f9f1f394fc620285e2a79f313c684829319a548ee91d8cd2a77b4afc20084aaa6d719749b553b3880642129c0ca0b13fa170450253258c06182c34752eda5da38a40c08d6ea5db05dc0c68d5ca0a7414c6f2818d1a95414e0c49052a55b03c499251718802127c2854fef88023fba2d4cfd51f1e16a2784cf09126b45c449a5053832635ba3ddc93b06ce1b9c42e940b0f76414c2a78bc2a0a7151c3dd854f25592a7631492a88f77414c49d836705ce4e3c3738cd910ba4e342828169096e081483c92ed27661eec55086c3270241c44378f0d1faa2a723ddd05312760b9c373836710ba426419e90791eea0c5c0fa87baa767414c49d82e70dce0d9c42e9099067a41e4a0592ed1eea0c5c0fa8aa30f771eec9c053a78a3a2a5a956c53b0e0a004c8b88be69eef00bc10283d492774ecc1b3806d20a63dd411285471eee4ab416e93a7208624ea9d3c54727664132956d3a706a24c527bbd3b3007601042a38f77209a17f4a184f77a74e4ab40da8f76a7674e9c4a2c353262924ee0098e9b128a14a449d53a786ce3dd418b854f20f24e9a3ddc65306c20af43dd9018a74f24cc4628929113623743688ab69dff156c2ac8efea717156c2ac8ebaa55b01b41b38f75025642d4956853b226d239615e82c711c94ab603680170a9a4ab29c0c53b148625c42a3851d14814ab606581c0a13b365c72481791c013ff6361861b0c8a1b447fe909d06ee0de4803509d9ffa1b0c30d86450da24744956938b11053ff630d86c31ffa4aa21cfc663040e0e7c84e45eb858617ac9ce536b8c660b347f4869301764fe243dc23710f50db61a6862906c242fc15e823706da220c3db882b831a099221bc437085a20aa9a8c0b3017218cc0475343870e0e0476a44fd80a213f2990c0ed01ea454a83ec34520f94ba60fa93fca5c742d41268663040e42b40d682b6a58f0d1c11d83632363194c3e747d58db21f528bcc64b047618ac7895177861e06bc189514f89624c82427cfa51f1e213a8a2c5db27e144861fa83d6a1e31cc4426509b8d3a1c1a7a0c6db1e81424620494331105422e1af86d909620d040ae850f0faa4d424fac57913e93e662bc86211f324112842c5810afe1792812c23b068e0d7c3e7c7cf204a1a7487850259efe1a643e74fdb9f0608222fdc61b0e0d16ee2bc8623081217ea2dbc825110a209c7ee8ba6873f16ec2db839f250d3f2e11681f29f4309447c5481d811e02c21b6c6531f960db43ed869922f117ce786881d096217cc7c44f6f84b6307a7a0c64d1edd3cfe38590850ce10e9621183a49e730d44991909b24a23f8a3ebc08d006112ce38084b28d430cfc193432f8d4e1a841b187d7065d36be35386a10d360d0c1af9145283e453c3834baba87e26741a78b0493e70b9c01f803d05f124de17393a6905f3d5c2dd947f0b6d17ae890838e89d7011c7fa431b8e6a4092173c4eb105e146c4f984eb126e17ac18d8ae10686411443a880b10ee2104173882f0c421bd42bc86c10aa20dd42a78b5317024d6c36a8a9925a636ba417c2e70a963ce44f984eb175624dc17385eb0d821aac5a883430a9e0dd48228b7f287a21d436a882f101e202c37786eb17220c5c2de831121164e7a79cc31b05ce152c56f4daf973a17044324bab8aa20b9a3b4c81b0ed12a6e39a884c8ea715e43a9885114dd13ae27589378a820b9a365c6a70a1d13ae36584eb126b004c5cb482f8daa0f1432690908c830d3c0e493b286370c6c275c54b05cd0db6838882f1f950c6e365831b09d64b8c1b6431b86da0c6c4e8858b8a462e4a275c36d09d60b9c35587351f42260c2918a9689d70db418d82e70bd61b2c2c584eb25c516ce4e485291719162e31086f50af227445c9834f208a21dc2a8836f16ae41e42078f39148d13ae8d882e686db0b9c365831b17762e5c79f90aa86370b9c4f985eb0af21b2c30c85cd063619241b68b970df24dac525823725d2103c2a88b5a86db0b9c1b685290a4615045c6436d85ce1b2c2a08e9a863719a417386cb0d5613ac18d836d130513ae33482e70d961aac551836d8a823f6a18dc9f30bd6173417386cb0d56148c30c8669152e0db47ed834f20f214f48228a4116a221dc163864722ed0b9e27589d728022c843658bc30b6627cc2f586c1069e411443b881b063629349de8b9928ee2a941738bbd233e2eac5db42e78d960c6c173835909d6500459093bd173210642d986c1178617ac4eb834f208a188443b88390b160e9c95e81df0c622a6a173c4eb28022c849de8b990bd61b2c5e186210b661b044f989d7069e411443b88390b160e9c43a880b10360b9c9a18aa485cf13ac18d8a4d0b66)) (q (ReplayFast.packedGroup 6 0x3dbc61347c183c217243428cab174a1ad42ab8cad080a421403d82270a12135c18945cb83c2047412e82ed0b921a1404d92570afe16147e585810d5e112489d8ba5039248222e4c6050bfe1a3c34991eb0aef08cc9d942eda2be0784176868b0d1234aa176c11d04ba457c1768437092f32bc0e4894f12a2479221bc23121090bb608e915f04ba078430285ff05da1a34202917a85db01cc03581e10d0e479465742878afe1614a0f425da26e481208ec09b24ae078430285770afe17fc2c085850b0601e403b806d019a07cc2f2828704ba1a4407784a1093a03cc24b83b724aa0bb44ae8c0b14be30345ff8b4516e62f9c2e485cb039618ac32684091f864e3c3c48aff0df608ec42487ff10ae2f6408e812b183631c412d8c6c85db15fc2c18079076e161492b807703e616045318b47196e0bb461080a327010bb62c48a6884bb01e42c0857f00ee161404d925703e618342ff80ed01ea097490991c5168e0b3c2c4842f19850b3e61584331a2109760f085810afe01dc07a82cf1f3a039c07680f10572161404d925703e615dc6058a5f157208dc32782ed182a326c60f8c3b193a09742d0829319520e3c3e087df086e2d12176c57f0136078403c858100ee17942ff860501ea1a3439b8bff03924e02143c0790b0215fc03b85e50136019403681e10c0a17fc14380f101ea32bc346873705da47944fb42ed80f216042bf80770bca4872143c0790b0215fc03b85e50136495c0f086050bfe1a4467284a101e60a1c6578a5d03922602168c60d0bfe111490a80b917cd0a1e2bf858500ee03bc0f987cc81372f0c04d915f050e0b4418b857f0b0222ec11985e505ca01ac51282ec91770b9467f834f1176289630791e306722eaa224c57f0b0208cc67a42d181360c5c168833d05db15fc2c08bee85a3026c8af83170afe160435782fb03be2ebc5db902d17810a1e04d860f0afe17fc2c08585063e0a1c0f982e3050a112417682d088932f0c04d8ced050e0b8c0ef831722be160467f8343233e2b948168b0285a315fc2c093b324da0b42143c09b19da0c7c8af860d0afe17fc2c082871a120b9468585e527660ffc2248a2514d62c145a6833f185233e42188cfc944b18342ff84490afe16045128cbb185233e467e8431146a096c66b926d1a0128961a1834d1449342e6198cc519fe09745358343144934261438ced0d5e40d267ac3ff0bc92fbe5d78bb7178233d482242d18c1a17fc2248d25186a2fbc68b4287813633b418f81e10c1e15fc2ff8581050e0a0c17282cd05a21794343806b00e62bb4552835d1a160bfc684517ba41e2e92684c6b50d7a1ae435781bf036e416a168c1e10c1e17fc676828701360b94168825722be30cc6628cd3196a318c86881d50f3e1e0c3ae81f722f60bfc9e78d0906ba26749298185195d45ee9398c7aa05b45ec95e4cf5a05a15f2676c933271d2fbe2188b2097cf307c64f825b193516d60cc83148137183c2ff809b19ea488c67685b505060d644f9938e8b6b026c2da8ff70d5e478c17c45b599ea488c676833d0b6a078241ccc85190e0e2463f45b58c0a183435e857f0bfe145c2da8bef17ee27ac31086c7208a14ac2948877166e2f9c41c849b23493dbe1c48f6f1935496611382089f9b3f3462b5239880a4212911d09f01361abc9874cf583c216042c28cf5213e488c1118209059a48e41ac8199216948e604d86af05e9488e67a909f1e231ad492c4cf583c216042c2940119ea498c113923899eb1ad467a8311028a48040e8807900ee488a67ac30908d6480a65cc07900ee4212613ccd51972096c613409b807e078435a857f0b0a33d411481f3059a3e7404d830e99eb3c448af8cf5045a50fc6764cf599ea33941c18cfe9e23457c177857f0d5e2f0c7888baea4c718142ff868f0ae61a4291cd4310411488e7fb940106123e7a65bccb70b1233728bbc43f076d0b4e2bf8585007e08a416981f2969716042c184db07ad026e2c085850542427c7fb86b50afe1abca3b90cf05ee03fc0dc917701352d1e5a38b4a94d3096c6154a6394d21704531515f8afe457c5d7519f8afe0d3c4fe515f8b022edc2e08bc0a07340e4822509f8d6a16042c28311054243da42ad22319350b4630785ff05060b341688f9c8f9b331412d8c328b4f190c3238b7483c315fc5d78bc1177a215439d92570f9a078418b85810c321b142d38bb70c861b4c8034f4f86e234220f0c57f0b02177c0f04cf7822a03bc84f4c118afe160c97f4abb8b02160ca0741e1977a078442ad4030f9b160467b41e1977a2aec2c0930d2472078467285a7858e29320f0cabb149a1d0455d82d7051616045de8f4f24c64c3491c8cf51a4e050466282170aaa07848af8c11063a190c8cf87c30f9a21543ae87fb107e07dc27f83e30b4d457e2c08bb7177a3d3c357930d0d6a467c42a883f26da07d48af530d8afe2eba931c5630e8149660d1830e99ef33dc91cc5cd0b7e304267bc57f0b024c346064ce98cda33a255dd2571e9e3fdc5de873b1a5648e455d80ff007a33dc92c9263281632c413a837f1a1606e40d7809aa4c706640d181a11a16026c1bb82751a01496667b91eb19d2068c1be8d0a95771ad42bf85810b0a0c4487b82a119d20b0c1b88ab90b7e2aea91cc6af05f13d3e01f8ff70d6a15fc2c286af24720bdc92c8229219e) (ReplayFast.packedGroup 6 0x3ec0418779021e04ec0978d1323b231ca0d1c22f01ea0b743458d168317323407d81470ef2062c653923d026e043a0c5c08301de051c3bc91370ade430c68940c38802142a041c1470f42043401a86bd0b0a160c0618ccf008e08940418cdd041e062c6538137070234140d1828f188e012c41a87c10076022c45d80308f8320d40c580c3199e020c66e820f008e1f0401a8c2b0156475a41ac08319ba030c6678035008e051c3d08225041e062c6538137070234140d1828f0366311a0d1cd1114be1f043ac87710c1a17fc1658257015630ac56b8c47250a323422292ea8317068c0418cdd0186333c0c58d05051a181430782af0c1a17fc22289830b6b05f40c98c8d221630aa0d1c08319ba030c667818b028e1e841128fff0d6a03ac0728c2b188e02ac04280a502f216d4646418b8186333c0418cdd041e051c3d08225008e1f0401a819d191a068c0d38c73188e04bc847914c815715fc2c2825704b643bc65f4083828e3ffc0418c47015630ac0c58ca7106a2ae416781ee957305e40ce8c8c906b062c6538083188e02ac6158085028e1e840618ccf044a3ffc302860f056e4ab412b81930149062e0418c47015630ac04281470f42030c6678225008e1f046888fff006a04dc0c58185197e07bc10687590f321dc40608479039d02ae0418c47045e051c3d080c3199e089402387c1006a1814307857f0b0a1abc86780ed197e08340558275106a3aac16a8c8d05160adc0448ab9194e04dc3ac8771017d2ae60a881d1218a0dac8c68358815716142bf90cf197e020c0618ccf028e1e843bc86050c1e33e48688257239a023464680fb02f6043c09b812f194e31cc95682ff056d020e0a3877900962ae46538137010600ec0458f8d01ee298c67c8187021d020e0618ccf028e1e841128abb0f822ae465381371ffe30ac0418257059e02aa041ccbf041a039c11782d50516020a55dc04b045e051c7ff857f0b0a00fc0f990cf05c6095c6158cf90322444c933812f191a49fc6394ab98186494a112cd110afe161407080d501b633746238c2b219e2ae465f825721a1030e3e08d11044a3e7406180e101aa33741518c468f830f7457f40c381860c0c639812f0f8200d47e340c3844a3e74145857f0b0a2c0c3c48773168e33741518c4728be030c615845108aa433c6878cbf1576086468a4b4785fa341410a8cbf05c60de467c41478f0a2c0c0a34a5d87ba1ad435c85810d5e344c1f1921f14b92bfe2bf8581257640ba52fc57f0b0219a433683258bbe34520a3cccf028e2bfa169c0df039d051e0a38137034a329a0a3c2ff1a0a1eac01a857f0b0a2d1c0a38d1514d2297c5f781d5197e00fc11581f305c641e467c82d3188e034c0678b4a85a701342c0858324fe32341928ae50b42343c23784e507b5051e16982ff1a0a051c02680470f562f6465f81d517df45ac0dd8c4697b308cc2bf8585007e02049d983dd1a221d5406d80e1169730ac8678cdc968f083c1098cdd168e3452169c147009a15fc2c08079169608341078213197e337468a82d3202d2d2e0668079008e15fc2c0875514d24aec68a4aff8f0a2bfa581c30315ff49cc6394a5f808e084c3aa47c1808e0114667830318e517260fa83172801017668b805d027a050465391c11a25017618b81f500ba43da041c0471605017602e85c9007a0844023804d01fe3e3404187c114be329c57f8b03997e49540ea8ff895ff15fc2c290cf185600cc807818a94bf07d457f47c183ea2c0a02ec2110afe16041ee8d1714be2d2c639805d00b20f7468a902f0f820f9407a868b0ada343c255845108c6311c06191390ee1172618b85d30b912d2e2bf858107ba29a452f8d1494d30f743e083e50f872d2c68745d38d5e51dc17b45c998b604e4924821103ea011c65f81d503ee1eac3ae87a10f86172418e8a69168e1d2c2e98d1496e72d1c68a86e91a2615c468b4b478afe16049368d16968b069c6824a6983ea29a46398b0395fe329c1bf80d11a0a06e46234aff862e3c4255cc08b239929a618b81f5022e43da531c08b0161297e11886870bc5062ea3b828719f2095c0c580a494bb41746874a358712329a512c0d101ba31024fbc227276526262e085bf177125763388f870bf505a60b4804f0c0a183c1b58ff102d1254601e85850b06024c0808030917706e4085485798de31ec2d08c74907320e468c47cd8f9a32a2424c84907e20fbc6904849a1ae349a41ccd230b4233423ffc1511ec11f3664e85a1195d1f061f583f11a25172665f9293199d125e30685ff28e511264eb8ba50a522f0a0b4c16921690bb6117930085a32154657416982ca05a47c641e1a5863cca08ec5ff23d1026e04d81e1023a1f3424b82d104ba1722168c1e101361f3424b82ed22be047492b898104ba0b443428ce5195e0af41c08f4f13110b462bf809b24ae26040f0849713ee18142ff85850d223f2c3ff87c108920b423e0c6050bfe078434887ff0136125c90a87c08fff078404d849724351f368af81e10f9a1a2c3438d2301361cdc176811d13ee09742ad8cae886f101421b47cd8bfe47a404d42ed813607842ff86af24620bb22e5cfcd030a05cc62a44978e6e18142ff86af0b9248dc34942eda2be047412e8497023a0974176809b24ae15fc2c28fcb0b961f040e48177031a297441c811f184a))) (q (q (ReplayFast.packedGroup 6 0x404646802504b220cc41ac569194d051e25f84c3028d20ce12c85550b02400406680dd01ae337461580b309363a0c41a449780ba316c89482cf14ba31cc68982590aaa045403e921f0156343c2618497191a178e07e9012892f344c02e8c5b225231cc167811500fa487c0558d0f0986457465385e3138d0b3e689805d18b644a4639813504b2155430685ff1a2211144198ca701be125c08081a10bc6477462381cf18560b3c7528796892f344435e8833194e037c12c85750bfe1834222805d18b644a46398d130aaa323428b8177209a400439b8497106b47fc68a48338bfe1834222825900ba316c3578129209a15ac38647d78d6a1af4026805109d11f0602590948f4b1a2c8a045e380ba316c0c7818d19f230ac1728ff723c5125e2c08583097e130c97b8d0e84b3178c65382590a8e0b64689805d18b600f430686bd0b0a160c28b8559123a3cb2192c14f04cf10042844259892e2e84133851d04b2345c393849704ce1ad42bf85810f8228044fc883713120c9224bc2590afe160468b84970bbe1a1439887d6892f017462d8d151066344c3748cef04b2345c3938d0504ce1e9439882e519f21f0c3748cef092e0dec653483384b2345c39382670d6a20cc20087d7106e1e923ebc2670c1a17fc3eb483380ba499462d47d7888a1f0a3d2d1ff0a3a188a12cc2591a2d188e2bf858117f5096612c87408b9303fc7c642598b921e9404d826704b2147429080130b7a18342bf85ff0b021abc92b870d0d0a111459c8b3b145a1b144198fd484b318342bf85ff0b02161435787d724ae1c347e5926d0d0a32fc66e8d11088a09642ad85e3194d09662bf858113da27bc4d389770d8a188c325906d085209641be8f128faf18342ff87c3088a1a1468b45c98f4a099c2bf85811a2a17243eb92290a3627ec2e08a028faf15fc2c0851d0a46300c2e08bfc8f8740347af45c99a2a1e94133805d18b618342bf85ff0b021724615844d0f86068c653818d0fae146491347d78afe16044d447c39856017462d86050bfe344416786910f86498465347c38ab606344d345c9a4ae18142e4931b21fa51822e4c05d18b617fc357870d0e2a1e9430684450d1633741728cef0b92344c7488a348f4b1e9468b47c195c62e823d2c7a504ce017462d860d0bfe1abc5d0873d0e2a147428c89af0bc61114653868b19ba0e241728cee8f4b1d0468b45e380ba316c01e814b033e07440d481ab00f201dc03280eb01e23e7c93745c98afe16043748d150b6b1a142ef426784ce2e321eec5270a522cd2133c93500ba316c92b8267194e15642ad8d131a22053c1ee8cf7185513ae9258f3287bb099c653818d1391099e2ff805d18b618340a5819f03a2323407580f3210e30ac16781811349078e5e289d90a522f2a0d1c14b1d4d06860258950828f343c055c5810b064482041ca4f01462c9202ec08319de02ac66e8a3503c6068461580eb028e017430685ff034611142da41e3834230ac075825c8343020c0a3805d02f232340c28ca70d6a48d2055c14700ba02ac0c98c2a8157020c677803b01da078c2e48ccf009e088c055909f034205146888081034644ca0f1c14700ba329c91e81871d5633e2055c0ed03c6020c6778147027200d42c085850542341484f80ab1f861f2418e837f194e05145b981d08157160453480ab1a2a3a0c68841e3808e010c0f14147810633bc086821b042e33742e98cbe80bb0174688808319de04e40a38c7301f2043c13380e1213e3372133c0f9008a34440418cef027200d42c085830eee1df43c18fc307ba0f84687930907ad051e041810d0d5e051c17c42258b0a160c01d87d6828f017468881a1006a02ac0418cef0272089462380430eaa3ffc0a3877d009a0434302860f0afe17fc2c28583007e174c66e810f01ee002c07d8031191a023461580a504ae3f2c7ab8d150d22333c158866d051e2612112c1470efa020c6778267035a32320d0c0d501be311c0d08ca6828f017468887a5028e038406a822519ba078e6238ccf0337088c1518f9c828f017468880ab010633bc09c80350c0a17fc7e18049008e010c6878ccf188e051c03f83f707f23e746898d1505461ba466e818b8d2219b45dc4147806a017468880ab010633bc09c8fc30086311c0248d0f0b02160c23783d481570f741f683e10f86344a02ec08319de04e408680350d5e02ac02e8c8d01f60be408785d30efa33740a38c470086034c7e18389194e345c079857303a2054c0a28a5c828f020c08686af05f2174c66e8cef07120df45a28ca680bb017465380f30346097202ec05d01a21f0202ec08319de04e401a85810b0a0e141bf83891a2e33e46828cdd0d1651dc75582a1197e30ac66781d500ba0a2c16b825703c613aa055c57f0b02082c10f821b1a2a337434484030bc5020e0a38fff0106066c66e8835194e062406e88bb026e062c3d08779070e33e4055811f20be095c65f883d001e043a055c19b19ba20d465380dd031204dc0a38c2b0156444a45dc0ef01d230ac62380ab010a029241ac08301e620d20cdc08301ea066c0c48ca7106b05440e881a38ae6345a0cdc18b021a15fc2c286af033630ac8678eab05f5066e0c581a301ae033c653819b188d068e0c581471ffe068c05280850f8306d462341a38106095c0d1418b828e32340c58c2b02f2) (ReplayFast.packedGroup 6 0x1742e186910c1e0b9419c86af0e2a0ba435e860d0a2e000c3d188cf0ade2b5c16691970a7e3a6a2b7cc3d187e15bc62248cf83360c0c94e8c388b93183c19c8c931902322409f856f19060bf41bd8c8a8adf00dc2b740ff827203fc922456f808e3fd41a6833f133503fe0d082e900ba170c09c8003242a47fc07f4259809a172207fc05d0b86212400180410b0a160c693856f027e013407f87a30062022c62741a180ba170c09c884900064854020857f0b0216142c188cf034209644f791ff009a03fc64a80310116313c3a387a30516433c67293c92475096602e85c30c0a15fc2ff85850d5e09620d0c13900ba170c302857f0bfe161435781a104b31a44867825905e906860018177000604e402e85c3192a32440d0818f177232243368c8504b302c40128258946b063c64449efa48a47fc2b7c00300ba160463d856f200212fc79a490b921601724f6c0dd01ae30924d4c13f026231e2467c13f106f04f467947a38086000c02e85810e8e073c14587950f361db486f84511ec61e8c7e180371986136466047a384163e7465a4747a0064a12311c0df24f5172e5ce85c1173515be64a8d2318f60eec9a442a98d6a16042c2820905520c421ddcd27250634720d0cc9303423252143c19b24a506863748c868007017431180030342242c2b581d0834315fc2c180790add04e6608805c8007000c02e857f0b0630ec97f922b195e0a1c64d8219006e012c0208cab07de04e48f88cad0342327c93c874701c20eec3d190ed18d603fc7c6808b17ce0c0c8688c9c8777038440491f1195a155c245842708664b2c60f41a1827232ac02580410b0a160c1dd80db183e022c01880ff213e04e402585830b0a010465583bb01b6307c045803101fe31ac8f88cad0aae066c07381a10d6a1af43078581045e3d641f98ca90f9a13a42618bcf0a8206fc04d8ca51f1613fe1af8ae487770a1c0cd8139193a011c6578cab07de326c10c803707761d5c3d48c9d195e08642bf91d30f9a43521ddd1f1195a04d493b4139995e32ac1f78c5709fe307c06d85cb077604e409d8ca128ba32b21ddc2871936066c64e8047195e086401b80410afe160c3aa8fff106e31fc1dd92fc906f066c64e804b0b0a160c049927f006231ac07b91608b9732ac27f8c1f01b6315c65783ef050e326c10c804b0082181430785ff24f21a445f38283119e172c93f8c6b032604bc2bf85831e320eee21383ba8b97307c2e5897a89ff315c27f813b135113fe65584ff01c220dc64f49d983361ad418a48378336012c2c185850082022c01886b50d7a06ec085881983660c5227fd2cb195e0a1c64d8219006e32ac1f788371f8620643ac8809084e47c41f7857f0b0232b42ab848b24e213fa41bc57f009220da4d4d1f119591d1e6508caf0dd226a2143ccaf0e8e328410f922b19560fbc2bf85850b0647c465681410dd226a42e990cf28ee0a1c0d08c1f1946095c1dd91d318fe036c2138ca902fe012478c49a98c0a17fc93c869117711d1e915857f0b0a08ac17481f305c6328c62b8caf0c0a18342bf85ff0b0a493c0ca844b23fe433c78a4623800632c40d48c508adf0edc30685ff01e6470a167c6231741000e02e86050afe16042c180030ade11447b1874724260eec97f83fb13120b3c2b591af23fd20c630c88309313348c22a8d1c907b04bc88043ff82960ffa3a3c58108a23d8c6548455107915be001856f0e8d20de8e98ca88e8f0174915857f0b06017497f80bb0c0a183441b84751a3a15fc2c087468adf000c05d805d0c0a18342bf8581077e15bc608922b08ea348c3a3c9bd0e8e26ea4c2c12f24d520162bf8581100925de1f18f50907b48ac65548058d123e8a2b7c3bf000615ba3a3c5c1138115be3068605017611dc23a89b4801744a462b400380ba183435e8003001631fc2b785c31956035428b91f1195a155c1f68805084e1d1c65484551079254631086c71f4d1d1e06a85811ec611443a348058b8632ac05d86050c1a15fc2c183b700f20fcc05c84751952495c402456f98fe060460f400b80ba002c2b749359a5633a469248bb80ce074241bc57f23a5201622a88ba87ff15a4753418b8a3a078a005c05d0b02002c7b1854d1e69002e02e80030b86002c0c58d188017000c02e80eb00161594827400b87fe03ac9278427106e03541f081a5121607442aa8487101220143c3876d09b247846498c6900164452485c07d242522ee45d8b0d0a462c2a45dc5210a562da241ecea909b10ffe1ff88378b8632440be8c5f0296496c41ac56b1a490ffe2c084511ec611540c5cc8f030605f467d8c5d0296484c8f88d1b0b8618142ff83ff1a3a0454172802519e202c4374818b19bd170e2bf858307f645da2b7d3fd2425125e2b78e90859f15fc02e858322660ee2082c04d020a0892001c05d2456067c02e91f101760174302860d0afe000c8e98474800732ac65683ed059e315c09d849701aa017435a86bd0afe16047b18ca908aa20d4112810509d231ac2618b5f16c2304465785c3000520d6167883398ae064c60f42cf859e017224bccab195a02ec302860d009a01443eb8c6b08ea242c65442cf82020966909807d0229051e3b780a480bb017412c85631a2d017612c805d18b60b3c24b8101191a051c0bb8834828f344c02e8c5b225231cc1678147092e)) (q (ReplayFast.packedGroup 6 0x258c61d87cd01a6201464f4143801e03dc02a8057019a000c1d3857f0bfe16143578c7f01fa07140e380591876034c64f90cf1092326c168814324ae1c3434582d705ba0a2c1118c9d02321ebc2d6414390920a940a141c7838a03dc63f800f019a000c1d3860d0d7a009479992570a2e0a1c1788401038e0b4440285770b6a47aa178ccad02be02ac5c484c319510a1e07b8025019a3ccc92b827b1946060c4ea41c78afe27ec5f6851d0ac22ff20e2c0f718fe03f4007857f0b0a066e65580d501c230ec64f8ad7219e095c07b8c9b033632740d3c05521a2455c3cf41438afe16042c28c0903820a843e64059807616142c187c0801f050c00780d9019e310407b81a9193d003e84f81c70286033c07b80cd001e066c89b8c3a801f427c0e28849050e057c0558143019e03dc02a805900ae033400181a705e232b464e87cd19520e5c26183cb260a1fe400792a085e30bc49298c5085e308bc302860f0d16497c16d41a78286033c07b86b518d6069c61c415f8d6a1af40af84e8834f069c18a42878286036c1438d2501b603dc65580d923823382143c1c7019a413c20081c70286036406780f7019a30ec64f846709561a2c65841c78286071c2b080db01ee32ac2b88d24838f050c06d80f70d6a1af40e384e90a6e242c41a8caa838f050c07b81c7038a0bc4143856918d50bc62b48cac85db18342ff844c850f155406c80cf01ee015402c80030ad230ec64f8ca91092066c1cb84c30f9a0f2c3f8881509f107160a180d9019e036c07b81c4838f050c06c80cf01b603dc05581c59956312c1438ce082bf0fd490f414381ee307c0a181a9182d050e0a180f7183e033406a80d3185e30942b481d10d5e05442e982f88287057c61780d50286305a0afc0f7183e052c06687e6828703dc0d48c1e81ef016400180d701a2071407b924d182e21240cd8c331846057c61683970b42050c60d81b5183a03f40e382ed0796451c91042ed82be30b425f84c31862158419241c781ee035c0a18c1b00b249340688c17038a066c61188491866057c61685a1038e000c1cb804b019a306417684c31862100412c42ed85e2212a0e3c0030afe160401f89530b1230820a1c0f701ae03440dd8c1681ef071406f80f70c46298c67e814303720dec683414381ee0714311819b0d6a06fc18a40f78b0a07142bf90cf01a2000c2c0884901ee313c61e8589054a31240a181c7189a0bb402782a109220c0c621833b0dd22dc41e2812b17ad12466268c490386000c61c922d186e478c0e042ed81a203dc0e382a51892000c0e28849189e16142bf90cf187a16240668c3f0b420cec11786050c1e314434582ed05b6495c15b83730e750cee6268c4f0afe160462186e9180d071e06880f7054a312400181c51092313c2c2857f219e30f42c4803b019a160420091d9067630fc2d0895504b1050e06880f7054a07142c2857f219e30f401d881923b200ec07b8585038a15fc86780d1187a0a9440c804d08a231244248c4f00b2033435781c7092230fc11183030102310c0a187b1186d124600183970b12215c8ef41c7807603dc2c281c50afe433c0688c3d054a20642288c490006212462785890922124c0e38303187e477c3f987a12525071e06880f7189a000c0e28849189e16142bf90cf187a162462182cf0dd2071c4fc481988a203446248003038a212462785890d6a1af42bf8c39103210042488c4d09d2130c5e681c713b520660688c3900060e5c0e28849189e162402c8819189a130c1e38857a5f21fca40cc0d10006071402b80cd067630fc8ef85a10ff21ea486a433b809e0962152c461121509667f5909e82bf118c48540f781ee1ad408281c50336206207bc04b0076022c7c681c5033621242c2857f219e014c06682a508ce032c145833b04b2242c09280f70006183435e858118d231b46378c7510ae07541cb900b15ca145c0af87aa921716042c1858684b3071404580cd08ce032c14582a5009600ec7c680f7033621242c2857f219e015402b8c7b19a63254662825918c605c408787770eba16b20afc003007215fc2c081d50b121d240af8be89093100c40242a5811603341528467019520e61cb83c6854b022c025803b1f1a0a9407b85c980aa0462152c1c5054a0a2c04580b1033616142bf90cf00ae1e2c3d485c906f632f42d68ccc8b93332c2d68cba838b037451289ed0b92071441c81bf19b520e61bf928119aa00b41728c588b93012c01d808b1f1a049463845b58afe16042da45c381ae454485b80fe80bb0f947e1400380ba47c400141398eaa3ffc07fc17325b1000e02e922b00ba15fc2c185ff000618349fc4003800601742e180ff01be03743118ce1011602c467e818f1822170c0cd857f0b02474c41c89ce81ff000c02e85c3242a15fc2c08139109203fc92784272426474c03585c91216349c6918d1d18c6273c4d483bb078a04142438c9510121dec8a849a9a5324a6c07b82251929242e2e488cf8afe16044e689cf0b82274a3d1c9c7139e0f144da45c980ba03fc909806b0afe474c09c8003008247942e48177031231522e4c6bd0d6a04142748b830342062462941a18312318207fc90b2222068400182e501fe15be0bb8a3481ff17fc35781a105ca1c54174805d0b8604e44248003242a03fc2e4856f225226a22b7c6050bfe) (q (ReplayFast.packedGroup 6 0x410c499889b11fa14cc19d42a5854a069c216862f05ce1c32216c063003a01c403985e9085a259c456857d0b82257c9cf853d0a720f4a2bec03d007635ec0c98dee885b173476142a580c61ccc499428786c608fc9da40638c6e069c2be87ab085a1b443a4888310fe221c3db8f1f0ea20d840318957054a23d4143819b047e233419e907f256e22b2152c6c70c6d018e21686370f56018c96487b10d8e0a923d8c7ab085a4b241b086d10e92221c3a8887f1e3e220c3db8637034e15f4143819b11920cf495a88a48e934f743d5442d8afa1eac5dc8361269a18dc21688f70d8f0d4c0cd442d8afa2ee43d582c30c6e069c4ac822500da01c416d803f00821864441881b26321b34443875110fe3c7c3db857906c208fca1782870336234c19e870b04ca4ad4216463780c615f44b287ab058618da360c1791c6518de03189690da2018c2be89650f56194c96493dd12b6220c173881b0b3300fc02093350b36185c966457d8afa1eac2cc86d103360cf412c8866885b101c01d8041089a10b444845998f5615f41b0823700c616649ee888310fe221c3db8f1f0ea225a40d3895903360d4c19e88af11ee4adc83e459980c625a436b862f034e1bf43d583610afa08dc12b8653044a005c00d895912c218942c0865703360d4c19e88f704aa376c87a457d8336018c2be88d712d2018c2cc835111f11666368833d0f56194c031803d007600fc0208363047e43cc38d87dd217e1a74430887f1e3e42044f9832b12b622d418b838b071a1bb416081c902e64d9c3a4457d8c5e0cf43d5865300c608941ab8353204e18dc445903b118208fc38d87dd10c227cc46983170da21b14376857d071a16f446581c90cae231c39b868e850f0894036807106ae0b6c99d4063844a237403182870b32066c4f9833d062e17ec43c8361058640da2ccc6c10d8e167448f42878f560d8414387b100c6186c32289050da216647b947b18d8624a2369c3430c4f0d8c3d84063924e189c36984270f82018c00c8017003a4c5a3e0c22511ba27cc18b82e7007a00fc17d833d0da61f0446488a510ce028c34c917c8f830d844f9831705ce00f401f82fb067a40e415e88c48c4f00f401f82e70c4e0d4417d4627808242043698627044a16643e088db11e6194c1b086c71ee61b4447b47c18da6189c112903b0f6223723d5c22511b91b4e3d58927007e0104369914b118a066c19e83510f82188448f47c1844a237448f904711d51ec611f91b08f5f0d1c3e747ab85ce23f42ce891f044a23741a682bd06c2096481c47498b7a407c69b46d38c6218cc461463791ae069c464459d807e010431b859c8c7319143384623849a0d948b145d38c8a3e4a1e5c04513090a1e295889a844b089449483cb10ea202c12c828687970f2c2e9862912521b0c3838599867a066a112c5d3044a0f2c49486c30da241c443a886f10163c347dd8fd50b3216f412c86ec8b3300fc020912312be254c31685988ba724a41e58225007e01044629033124e3ff42de85cd0c72247a1e5c92d092224a40cd83cb0ae30d4c4754491834e247a143c6c5044a1b4414343cb8d8a0894368825906be1c74440880b050f1bb42be85bd050d0cee290891285e318b42ce42d18c2e188430d933512ad0896499822510990aa61ac819a854b23cc0d388f8850f448c491422586e624a4332807100e609641128731034e249c48f85e90d8a173430c912312461b4c321880d200e090c16388c484b30c5c4f94225925a15040fcc54b1232071e28d8912828f0214067814728bd071637382e70965069e364944283370b9c9f04165809e012c3098609056d0156074805482870fcca1d40ab82ca42d202ac3f508c6129a029c033008648ba00ac2e71eb9003e007814301ee005463580cd03a201f403d9084801f00540078003074e18342ff8053028603dc00a8c6b019a413c00a8c7b028603dc635800f00aa03340018c7902be02ac02c8c7524ae43f408f842718d22e0c0d192a518a5050e07b801518d6003c00183a70c1a17fc2b4805398ee035461c84452595005600a80530ad2033412e801480b3183435e805b1e11014e00a800f019a000c1d3860d0d7a17fc22290c52216495c28b904c802b003c07b857f0b0a071463f80fd033603dc0078143038a31fc07e80150d7a042c06680251e66014c64f80d31876071c64d802100b207e464e8257034d016607b8003074e0b4402c41f98806089c7ac82a8838f1ad417481bf0621016635e860d0a2e15fc02c8523171d01662bf89cc80a7009463f8003074e15fc2c290cf109202c41688ca30306273200ac0f718fe003c01d80cd0afe161402c8c3b01a6022464f90cf1092326c029801500a202ac1fa825902bd014e2c280590b020a840e04015800603dc6548397195e014c02b8039193a1f340ea80150e921f943d591df017a07e20e2c00f01ee000c1d3857f0b0216140e28cab038e089402c804f00a230ec0698c9f219e212416887cd12a9071e07b81c51956003c2bf8585020206d461d80d3193e433c0018c57074e15fc755884919460b440ca89cc838b03dc0e3414381ee050c0e28cab038f03540708c3b193e06cc4ec41c5801e03340a1811f24ae03dc00183a70afe1abc0e2810118ae2eb44ea8195194609ec168857705f1071607b8581044a0164035804f00a2) (ReplayFast.packedGroup 6 0x239624288e48cc31054330847491db0134027830c91d7121423c89be91d327c44d3847b1371239623d8a38807700ec5658af8807700ec56484811585238e7198e490cda3932470c039006e00cc6b848dda5864b140b745d98b120fac2ec420185ce0d4c10048db847e0d8c19546a9926e0b9c03d822b1eba0bda2d1c737236d130636a883f10161aa42d184c10dd510ae322823b058e0d7c19f9243118643d4428842a91b301f4841422d845a08cc17c45958bb61652125c2070495235e23085528b23023c2c848d38ab204fc2c748cd81b64bf20b1c0fd02c5232e16382bd1505230636b86d90da223021e7c14f25b9092e33090d9079e03241b882b7049e092c018812526bd23261b190be918f08a417a446387ea118c70648c5910a1c7c329871d0db23ebc8578fa50a3a28044e089df1f62261a461c23b0c8a0b1c9f692f491831eec5ed48bd8d3a17ea45cc22126dd22d637e86570c5e1852457c0b70172009485342638c3e098a456c033006e0b1c12f48a587f6129a221c8651f1e4182131c033006e098a1dbc02f03b2110c1db45c981fa1db43c185c92509200636d83c50c9a103c258880108ad1f0e3e183dd17c9005e00b8fee82d3005c0b448a1802e45c227ec01709f9107600b841c9137005ca0c44bb802e12ea44ac0172719224600b93c28767005c1d9488f802e249224fc017093d223600b894a9117005c7f54879802e479242bc01723d9211600b91ac9073005c84c44b7802e12da41ac01720b1206600b905a902b005c422480d802e3c2a402c0171f89106e00b841a8ff3005c7a247f5802e3cea018c0170061020600b80808fe729ec15e8a288fe33d047c7944e8fcf21347ed47e5826604623e7c04912ed0e7e372839e8f83186453747b98df24d6a3a9c65b0ea51aee35d80148f631c0c83d43dd8a3a0f72197c653065d00260978008885b199421647ab87be20e22d6c34d1539083610685ac8f4b0344942477f8c8a2a4a358c0cf28bd1ab61738cd885eb0b9c17a42f785ce0bda355c6ad0d5e1ac435592b8868b0d1495a476985ce4152196c6fb06591d5e3048a488ea7105499847498d8a1ee2241c64709051d1e37a937a8e6b0b9c8c046c78c5a2bea351c61f23211906362917e8bdf100c75140198dca3f3a006c03924d1002607c810e800f10c40048765014e001c00680188bbb10c407f459d9cde0dfc763442d86ea092c101842d056d166629488aa8ae303e4097912e8a3f1aac35884e888e70d4c27d42319f7a412c118848f0c62196c20a93ad088a03b41d380031e8e3ed416a446d88e611b430a42f985ce0be2216c6e103760c521e3c0171eca3eca1d5c5dd1ed10c6e00b92d6827300cc09c42fb81a21d1a168c7730fea030400683c68553138435f42a58066036c3ab42a1829e4efa12cc3c521cd089603c80770bcd07e606486672051071e36886d717e1069e3618b94833710043d240ff81ae03fa00ac14f0029046e30c86d509da464a039c61f046e0afc130407180de39d41be8e6880df0e24a2d406d81d21dfa031c3e90755010601b90b8807f0b9c17d403d826a046a01dc48508f62b5200ec31105420c4a00dc017009a405200cc03908620f9c8324017854a005c112842d0a961504470851b11c5005e216801b054a007400b93af0a961cd4476851b11dd005e031803d085a0074020908106ba08fc01d88a5003601bc0368019002e01c403983750a9615042a7816f127e14244a4893902ba13b4722403b93e60c5c15286c3085a18cc1a1865900da00ec01f804100e6411481c887510de0ae44058f2b05060c9c30986a30dda16f48118f150e6a15449474063807a0104840835d12b222bc4f98317054a10b432085411741007615282e705a2018c00e8bb90bde10b4456815d0a96250a00ec01d00c7066c19e82a505ce0b44031801b0082230447a88f721024aa4479876910ed0076161835d054a0d0c17382d1003a4114383869d28821f4c40d8927123e19242cc406384ae00f600d81a70551007643c875104b20e2a00dc06312660b9c01e803f05f60d4419e82a50dea0894037806d00e201cc0fc85510a96006c447888b115a225445082370c92103c28f8f9911221674452401b8a9615440fc81c706d2069c112801b00e200742a092010e863f6c2b8401d9276152c0e386e1044a0b9c01e803f05f60d44813803b0032007461284bd19b107e63708369063607e415241c786d21b84173803d007e0bec1a882a50d8e0c6c3a4854b038d1d2611288e3057a231a363c22511ca1d244664571802e01b411280cb05ce00f401f82fb06a2409c2b886c7030a39746d282931ca91b1e6cf8de7052637aa2b8c225207a0a9219dc735275d0a9649681a783360cec15281a700de01b41ab81d10ae21b1c3988919044a409c01e87530f562374462835d057a406c0ab8a668f5701c403985e9044a223445288af111622b42e682bd1cc51d4e0e4889a8e9308943a446c785ce1b1c2fe870c8e93239416188bc8d8f4ec419d46378dc217f48f3457d8c321d4a19dc33b00c60a944a788b9039201bc03681d1044a23a401e803b11b2409c15e84919baa064c6af433b86ae066a16dc2e7230d0a96248822511ba24a4112806d00e20a9416d904311fa0cec44d442d80c624ca19dc52100c624cc2998912854b018c15282c3124e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c038866913e219a441d8aff0a56272c2ad82b113b527c6200854d227d23a61ab8ad6877b053c1ab84ea828f2f9c2a39009028e0ef408e86fd0dce00520a3c14713e20ef40a79143182201c43348bff11d249e452e91ff23e523a637e8014828f4e940388c110a9a0ef40a791430dfa2f9c26a801524f22974474814719c12f9e60883bd029e4efc2234a7d8a4e147453e43bd982a3044603866920c60ef42238be6982b151c7844be7907619b65f3866c9823153433493bc93e30394827441781e612aa093c4d7038101c60da807081a74afc9de8ab480e3151c94b8c070cd24afc0388f0920c6105c41d8127209e034c2a693bc80e31534784819f0cd24ef460383bd252e24ec82984d3036e01c475e893913e130360db8b7380e22dcc7594c0b8cd21d025e2c6fd06aa2f12604c51d0a4e2c4a603c6691807153c3a04bff8dbe1d025e2cbc502dd2ff669781931b39096e6b2825b1c9d2fee9d38a988cdb3be43368eb482c702240b14bf19b56440c6b742d38ab60b4a20bc08d023e0d540b740d395fe14b406981890ab6105a5f7cb831e65105e700802d1c2d0ef683183fd082e0ef25f6c66727fe43aa5f4d3ff09752f9e296893f10512f964da8b5b0a462d425b8c18916e12f6e1b891da94db0d841af8a6c96c309ec79b807703e52bee7c08f850c7129760bb818d1aae29746a844cb89962d8457d81831b89132e5b08afb1bb1108636c87190842132a5ecc879195d2dc60c68d4295732dc455c8d4f0326371255cc18102fa34d2056c0ad1572377a056c189015914ae2958ac897af45d43394bcf8c32187c52245bf8b7e29125afc17d16bd2f36912915c96972c0c7324a5f86b209ec17c4195832a2f346f2419583120652527c0d501c236ca4f6ca5f149e378a4c2c9851489036606c80db1d79252681f89491696374a4b4c96913d92c36200844681a7034c57f852d25162c325e6c18f1bf106560ca8e6e978b495c1754b61832a2bec0be8e1e8cdb19b477a492996c224a40bb8dd2882f111c31d90630896105c1dc4bada67225ac1a6899a830f05c40c38e40970718fc13786148b4316847614b739cca0dfc74f4b71831205dc0c68d3292d303744b44b61831224a64948e2896bf064c0ca8d54969706146ae4b0d9c32383c3368e168b433a4c2d08eb893df19b477740d393de034a4d3c9a720ae39941c28e9e905335f46cd866d1b2d14b65868df08513037c144842f105214b231bc6370e192d1e2a082d8961b38143368e0095932c345648dde968b09d498d46cd8d9a3b0a59dc2c3052d2ce633485810afe4fc449a4b0d831205dc6e64b0b9f160d62581cdf102e238ca57fce811cc92bee0c4818f02ee372a57cc2a3061916fe2df897895c7096c7284ad5882a18ec22540b5811a02d20a3c2c3058e0e240a34acb8ab64e2255dc54b1e11299e0c78aba832f060c0cb8d4e94470d041a7834b14451246248818d031234e24fcd12323f11f0e2ff860d088914ae533866d13f10f761ee87c30a56148c5984ac982fa388a4bbc04512ed2b0e03f8ac28a0f01e403a8506958701ec2834abb831a05dc6aa4ab9832635a2056c18d1a89028605680af01412ad605080b2953b18048444a6f8bfa4fea534ca6f14d206540cb8d3495272ad45044a6f831e06240c68d3c94d3358c0c98dd893f327e40c481771ba127e64fc817d1c4d298e37f82eb11d7152ca0348e98cd223a44758481133d29861fb83d88de718fc22546f18de21a643794a5f831206346a44a5d8cda356a527c1931ad9255e4ab87768b4f19142d34a498c024dd251cc035007200cc6a04977809225da51ad12b2601289601a8037006634da509c6032039283e370831093df03744f749f993f2377a069c9ef01c2034a4fccdd50cda378a2c4c0370b120fac8fd47eb836238ca2e1c5c31af1001e21892db000e1d942e887eb0761048e1f381228bbb38cc6be85dd1d6927ce027808093e336cc8818d7c93db27b46d280cf1abd27be87090dd1b6108a6114822f05f127b606b80d11a611016202850893b7156c75e495d8c361b0c4ae49d9858e0b0c50949b98586283a4d3c2b9134e415a4d4c66326ed269e1c390c685633b3c1c48e7a827704dc09d4095849e025415840d381a6369a1f9c05107e602024c3c55b0ab23bf24c2c5cd0b7e29824bbc0431b4125a606980d91a5d04ee09d812f1c11259e098813f1b8522fe16382c3117d0176024805c92cb1b8418749618a3614a44f5495f8c6251524adc3f709b60524284495980724192359c6b30621255e3c1927292a7470434847ab8e4e1cf23bac45509b21dd43d5494f81b61d2c3ac876d0eca4b4423c80a684e709cc994494b843e4e1a4a4c17302e2352a0a3cd83028e36d24a1c135056924fe21a8193134124ee49d8433085e364a49dcef5086a365a49ccdb308aa3ae2499c21704363a12360c6c11af90e960b783a5006124b60cb8d6e925305f46f24347868e08ec314909b064d249e1638a108f6305a43d8492585ce248e2c0918486370544079831a8f5f08ec3d7491f8c524b1a00bc04b002d24661f685e29227183430284748793115426c87750791242e07783fb25bd1a2607a86890806129a482c5b7211523f67f2838d11f304c409f84c891ef199ca3148f59b4e395c1478e5e91e73a2c6c6825b1d5d23be0e080c90aa5) (ReplayFast.packedGroup 6 0x1edc2128be30a420e1c59e442586a64c5455982e702da469c9918b3d265e2962041c3010f3e020c1c3c63b2371020e21283010f3e0d4c98a8a1505ae514c521834b1aea020c05186d914fe0d8455b87e11d420c5c0b981b7070d24161a9919a90b74c4c18a47b1882a1ec2212c79f1f220c02018c425084600c20b2c80d270500c60b280308f3f2e04180932b0db23c249c28ba315320db4521430195c22e941808b81171a10661a08904882307d4865430186022e92206c85310b63c7c3da839f8ea20d12180cae3190618bc1cf841917422f5448e8b81122e246c124834106be447c2a48a4316a608ec32890610fba1c6c87a887f0f6610442068f1f06560c9c0ab815905be0c043a28a990f3e0af442f93c5252609821cfcb81073e092458a8a4306820d7c11d8c84883f2a6458a932f14850e7e6418ae30dfa495c6439295083e0dc41cf8b53173a50ac1af81f50fe1321e539824915322c541a0823f190b4f7c2a48b5299072b8c3a0916f27722e7c58a842b148532060bb850e98fb05748a74c778b8a110a571cae11746112463b834906e22b8a431c6c32726081c969942b10c61d346404c7797421b0c5ea8c7d069231dc6418b9d0492192c34b4c838d861b949c98207135250ac1258c8110de3c345c0906116a5320682287070c52291263ec34915c531de63b8ba498f30d8ca0288da98ef2e7c5708ba31742186c3228bd50d8642925eac6d117a931d6126942098e719748cb4ab5956a45ca638c65d059a4b52637cdf91cde05c47204c6da0a23992634c64521610d561aa91a886530d7c194871e81cf039ca274c2f985e362a630c35903d60be25e2c59d1da92be60468bc5023d039e79088da8197106494640938126039c0d68af90195317e254908a98b738f46fa81791b0d21c68ed88708c03180428b4c599afe37cc0bc8e34828f051c759484b8a5a212c4144c5597c6148459e46018e02180430484192639314e06782b498a31aec09d8de0989b08bc9784c3b98762c42625c07d00ea12aa624cae909da2b7261ccc391cda39cc1bb8e66988f0ba413f41d983b2507a1fdc3fb20e531168358f532519310e247865b259e4832620c3e307e23b9261fd3e71d3a39cc1c48eb0987b180c3058690987713b458e437ba6863ab41bd8eb2870f0e1c71683851c550e1e1c393908f27058c3c990de987330e4769837f1d8930e61bd83851d911a0e34184a2945b01e484247698b9a1da2472ca2d11ca296261bcd630302387a618c1eb05e930be0c68e6e97ab1b545ea4107820e2e8a616cc2b13a530a609a8c28985713b44e348f581de23d487e4c298282381a47ad07722350a3e60f88f50ab6155c6d4828f1cb1050e0a193631e69309e0fd8f32925b063c4964c258c764e5a611c5570ab235a260fd38b183e397a610c529154523d647a938b0ab23a641478dbe983f155c7304c1d81de442a57fc07928990ac61588afe983330642ab85591ce12f7e17386be954336542ad8d6a930f261c73c85571cf913de55084ed152913be27b84ef17bd306ea2891cc860319741804c199dd2156c7394c178d8a1bb2608c7151e11215e42b8fd2980f34a42ac8cb0980b1914a06850e900b45944024c0385ce469a389c7410e252ffe5c584ed17812dbe30d8645204926561588c04900b3c24402899496d718a4812499596de2b842248bff132a2dbc1af8b6b0fa12b8e1248ae296d71cf45b581771cdd2dae39e8ed516d639ba5ffcb6f17452eb678f874d068d26565b789949447288c5d6449d893a12640404bef80fa46aa5b7cf0916de20160b688048bb308642ec4b6f96de2fbc294834115d52fbe4c7834313a92f9e77f8e7f0aae39ea5e6c40f16ef207ca124b6f8e7a3b7c2ac8e6e96d706f40df93bb1c252d265d2824915c22b8c5d1467f8cf219fa5a0c6010c121a4a59cd11b0d252c3e1b0904127b92c3628e852716652bfe5a4847916ed284e318861304a6284c226849d1e6510d60018435085e30ba57ec12b26952b8e3138a988cff19fc30a4a8b8c9619445458f0716d52ad61fe8b0c94eb1b9c57e425b84b6397252ec63127a527c61ae944093df0d7c1b08a7480e330541ab80708edf0d841ae899c80e319a44f7807083df07bc3b786b093df3c0495f8fd70a150ac64f782b109022c3a4f7c48505610a3674b828d052236b21e4c3e10791259e6ff8d9102f2391a360c6c11be124d67218d8d02f237ea037c06f1d3e0dfc759484b82f2238a168c84b05a21e22476c0fd244122d66cb81931c01226e6b48ae31cbd1be637c939488571874215483b81d62f3235dc13712cd19b631791448adb160445a419b8ada066a295c6b70d75135e316889a878f23b41e344398c3a10e225dc6491fb10ef63648f3e83ff19740ff413981ae04e2180c70109750ac65b7847b1681085674382151d19051e4f78eea824f023c5f7407180e20b940388127028e039489b4147980e01c40aa850b00fe10041738b39097e135c7ad8c67196631f40c4883c824f01c409392bf226d049e15883010cd201c40aa850b18060ff495f8127011a442c55a841927723c22093c07102aa450c3348c03126a151c0938f090dfa0b9c0a34301856201c40aa86692286142c1fe8447180619b2158c07102aa030a0a3c4cf060101c62a38f09028e01c495f83bc80e34afc8278c0720c6)) (q (ReplayFast.packedGroup 6 0x24e32e90b5262a0dac055824d02d251ec448841b03ba0b8c04944838a6a2dfa22bd06110fe1d3429a8a41034e41c2212d32b050d0f0e19e8334878312c4830840f122d0e7e29a8be4850f0c0429f8286868b04f46e342df9aee060471742878602150418080e7050e0e7c1a28ae70e6e4ee416f439f850e2bb40738287073e2b7425886450dfa3e24441887f10823e5c569840f0a1e3204574818328522b943f0832f14e10e7e1808287068b14d456f42df8a422b12157c61f058e174c98f85bd23310a1e180854101ce1bf418082870a6a0b7c157834522de4ee45ae86fb17322e2c5268b2118fa103c197823b0c56208c9ac8bb6855f1bf45ae8b9912622e2c157832f176d0b7e29a84250a6a0e7c1e0865105be4ee41a0835f289e220c43f8f971e3e31f435283c328222c4a16fc6510e6e0b7c5c943c185ce11fc5ab439f8a6a0a1c37e911f08ae19141e0906106be0b7c441887f110e29043db8f1f073d11fe317923088af19145ac8a3724860cbc163861f10a24c7c5aa4425969e0f0632883c08833194416f43c196fe0b7e0ae82de8693462c339809d080e5112197cf0725220b061d08924850f14d41438aa515122a5c1608a94850f14d4143832f16ba2e2c5cc8bbd18fa1cdc41388251fba0d249dc8b2086932e640ae8b5d0caa08fc37d85bb175e3cc419e935c865f14d4143832f2772194c11f873717721b448aa8b92865f14d4143834920c60f041b1823f08320574207832f06823c0a20cc36316262dfc5c79091289d0f06583852116a10d2639b8bb906820f021a2c73717790a1e3bf8535068a2a9454b834102ba1dfc1a486d122aa17e41434345868a2e6411f86fb16ba2e2c2078c7d1046209c4fa8fdd175e13ec19e9360868b0d041b1823f0fba1c6c3d983451f6e31e21e1d16f14810f064f7911f07822a0c2908aac87831b4437d823f0ca645549ee85f116ce2ccc9938a528733103c143434586c64d34794911f10fe057478f834514a90d265478aa9155e16dc63e424b9b22064c6ff4203847e0d7459d415b8dca056a073c0e703ef14fc180415b9352092a073c30103ee0cec0fb83010a6a039c0ad820317850ca678384252159080e575820302ba10645b2865105bf103c1a082878b6e1b2c194420395ee2f2c5b4834106be513c441887f10823c7c1b8820314ae0d6483e8ed50ad605dc735420384860b34a15916303ea3d045f9415b8a6a1e7c29181590a4614d410183710a6a2f9436c83490cba418443f88870e9a1d44822904d02b60d7c3e88177071e0ae41cc945682b74e4c4318bea81cf039c57580e7060214d40ad8ac117c22df45fb8c7d104e3f745d5936082b72e5c0ae815b16ca2aac207832f06820a1a0adc6d902b60b0663e8825110a0d7ca27415b9e4e2a42073c30103ee14d43cf852301ce056629a8b9881cf148c29a8be516fe2a5c1a480e702ee194436c88c9110608fc1b1887f1e3e1a943a3944105be1a9c44387510e9a2204407815902b6189c48f90450bda0b045898a41071e126c84982b926c60e662de844317210b065f5893d12820e341c788fd06320b041cc83c109e2131a1ccc74b00c21d143ec83c307620e6220fc6d1217d039e1b180e6865b3d2c1ec41f7860215040fb8b8903ee0c0429a82038a462dfa0fbc20303ee2f0a157c3c50c9a1b6c2bd84b1081e31f4411882110062104407845b08ae120c43284c7099a19ac23f85c721da1ee437c8771048202fa0fbc32d04062ef45768bb7069207dc1578877108250a45e042af869217ec3618bc083ef186c2d386f516ea243c4868b7b0db61b0c2e2895d0e0e21dc43a88411036202c260936d0cde4d9437582df042213cc87f875d058607da101c4bb177612ec196820315b62b9463b8b0084070cb425d841f04060abc830844310fe17147cb8c7d17e90abe5f98c0f18fa12a47dd420396f22da462f8fba8127080c1578093056d12ee196841f0b16169c25d861b0db20d2429181a70d2d107e29a8300865b0c04196853517162e2420f8523178d107e20f852315dd107e30d83490c4e107c89185bd0a463ff45e4441f8a462a9a196c301083e2eac2298b7d160a304c323853517ee05742078c7d1046209c4018fdd26c20cb45608a6b0cc60dc4783820704860efc9aa82b688a714d42fb441f8602107c57583410a6a16dc8458b96852f0d7c40d87bf047e0b0c9ce942f08a60a5a20fc41f15ce186c322834f02222ba225dc4bb0c3619147c4887f0e9a0d3c29192a915e91e7e2918ade8977148c579441f860214d41af83490db2148c0d393c717250c064e580838106107c9d18300883f0c0404191a1010615445c080830976152c3708375171a2b842588ba10daa05743cf8b6d1802103c1e2850f10462084420880f083d1e7e0ae84b117422d4c207850f10462104a148b9c89772e040418551010616043cf84bb25223c1c1d082da8f3f0d0457044bb8cbe1b742a58b8d09622b8454c815d06ba08fc9b08f030fa617b42078b6d058612ea20fd3791e810c060418ba30a96148c5c6408393962e940418301083e18c48dc879e9057220c43f88870f6e3e5c3a8838f190217b4415441f81060c048dd83012012441c0b6938526461524a0b88830f6e107a48bc87f1f2e4dfc2874425822e4332041c3010f3e020c5e886d906a64c5463487191106) (ReplayFast.packedGroup 6 0x39c37f835120a6092c97681010a96153c041816f280e026439486830c0f00545f3424b86a2039c82992ed0202092a0c9c0e70c0e06940d5854f0aa2020c89a819305ca283a0c9d133275e105c45a81928c0f4bb433e905284971bfc32c863311d5039e125827101ce05ae7b087ff02960be2073c24b04d609dc073835706a24bb44fa82e5020206dc0d886b30c0e182434186f3048a0f74058c1b70a9205ac15880b08d0703d423287570d05092e0738a85049517661588ecf06fa3af225dceed1dd63b9c70a84c30975092e1a8835725da092c17781a314921bcc09483dc84974bb40d581a92266176412590a1285a182451e909d0de60ac2542c19f01ce0d5c4fa867d85ca3032122ce7b031a365a073c35106ae091416680e725da3d840d5814b0bb1039e0cf8157048a09ac166863306ae0d4419e905305ca04040db81b10d66182433e844b150a039c2a383dc950b414c5f382a1127614a45678b4d1e522a12359c6f50d66501a37ac7011e8509161ab8351048a06a40d58fe90bb218cc17790210de917661258a730a5240145754245848a4bb2141d12903810916319819f036a06dc7f481b106a2414c17282ef02020a0c2ec86110c160914a038513061a249492c4a8f80060e9c97593110f852a3642d81b51fd12a267e98f089507418ca414a7f83920b3a42dc85b062124b639e892d185d29aea0a93ea906747d44194a3394660c32533cd8f031a39ca33fc45d0cfd1ec63d88bfc94b31c8c3928a6294af106c2938a6c921b3b7c2ab8eda82f731bc0bd890d1bc9292e798856d257528f62328416916b155c45a41939b32064c7014a33a39608220bcce451b1e05e46fe4a2f96be34f40c08dca94331a4c34a86570bc927d639c905293532dc46ee81931acd26569db80ca92af01c45a349478dce0c4a4a0c9411ab20634712494182ee06046b5493d9e960f52448c89118b124c636890d30ddd176699293f4819f033c2ec491b9cd238ec0b98d84910b3ddc4424917848e41da0c3d2cb209631cc59c417b830e05ec714490f9db6365c0bf8e48921b05d46e947758eea3af246ccdf1031239923baceb91b663ad43ba8e329193180c81848bb9c9605cc6cc4891912205fc0c88dc8912334ec0bd8d528123009c048856d041122162d892588b1308642c444b780ce12da43ecd77031a39722c8c0ef0b21218e33c88f49057160432b86ba904f0ab4a158ad686631c0c19846bb8dce1eec9a3413b8d7604ea3e8c6d10fa20e32412c51d17f60d7456f42b180760d7c158419794ce065c61b48238ab6155c6b581811c491ee631e863b25d51ec60c4818d1a5904ee09d8c51026a37022d5c7b90f623bf41f58ef0844b16ac11247b987da1ee2410c13f18511f86721817f1b191f467878f7e8f730f9c1f78ef68f630fa41f88ef28f3f03a479e477f9c7e37dc0bc8d888ebb157448c42b1856226523a3c3f509551d165868c548df30b6473f46f7834a06ac507411392ae044a37ac1a302963d84349425d8bfe1834001825d074e421a36dc55500760d7485e8a8c8d972fbc75346a58cba4c0a335c5551e1119562948b888c570d7c53845f780ca22ea2e3c2d9100916ee61d80a3147d077678781dc8b6f18ec3d845a786c2077478790be8b172364753457b86be3122287c5270a3a2b1a282c51d173113ce2938b06899b149c28e8b228983149c58844bb89762c242428b628977120485d44a988ee157c0bb818d0312351c9888dce890735ac0c98de088b7149c58c416582da059222bc6f70ca608dc7cd418b8aaa062a212c5290a3a2fd2210c5270a3a2cda20dc52716410f0e12383c287b712c460243c1a2462e421cfc3a107b50dae6a68d6b222e34d20c1c18307120df471081811ac90cbe197818d02ee3542197ce1b0302357a0c1c183031a05dc6a9418383063872187cdd70312063469d4183830235820b4c367075102ae4658a2e81270c0429f80930a820c02049c30f17860c3c5c480ab050e024c258836b081e46cc85a4093861e02ac049828706022f0c0b48b890a424cac1cf8183150a106c1e041838a424cac1cf840f0db212c49ee887f110e3e5c3a8850f1902055c0c18421065d106e24d860b04a6106a210c49b1f5a1414305841ba2a64734a23432f83ba28ca0b4c16915562f741b082c306ce0cba0b4c4b10db205a4207841b14ca0b5c2108abd1432187c1a590611d5a339c43f888710fa3e5c3a882350a1e32040ab838f06b62c2a210c4b10db205a420d8a65081e0d849ee887f110e3e5c3a8850f1902060c1c7441b881e41e4991835b02ae2dda0b4c169265628f21cfc16914790dae2868be4861f148c055c30101560c3a197d07905ae3aca187c535172d056632683c51006210422d92e91e8102c60cf8e75031a06246c88dff01620b945b94093850e024c0ac8bc326562d6c5c4840f0962418443f88871f2e1d442878c8102ae060c85a8a4b154607761b08fc882d30d2c258942315223e241b08237057a20aa0acc52301270a1c18080ab17864cac29a8b691796251c8308883100621040ac873b01262da43288b3508122f2c5b48703065e2fcc1e28f4108b607d405d902a82b3418444187bf14ae0d2c36c865115620d8480c886703ea0c5c5fa8367061a0c3c08b86e517e6110c1e286e9084102ae1808159084a0c041cf84570905))) (q (q (ReplayFast.packedGroup 6 0x1cc4048402b813201d456b808d013e1cf43a083530e162ae41728083037e06ec16c80970d1602c42a988ef08da031c12a932d0056045203ac08d013e0264173807d00ea0d4c0738f5b09c61eac39e8fa11f161c8c129883504ea01ac034806500ce078455c407580ea153c03e409185ce2ae41728f5d1e02025a03ac07d011a0b9c03a81c109ce0aa203ac07d05ce138c7ad8099013e0d643a080ad10c602340de82e70dce0dc45ef84b502020b947ae831300f601d479990770121040619e8ac902020c5c0848ba1174a2a6436888671485040617c831303c6443c110805f26dd02b604f809900fa02341738ab905ca0bbc8948f5b09c6151c0e080ad0dce0dc49968f5c815b44a408081c106e2251c0fa80ad12821474411855911362902080d12903821d0434291290dce0dc44a3805f03ea02b428e850517f629040e3885e815b2e845d28a990da2217c521407d811a027c04c807d06a61eac39e872306a63e2c39e90b3015a245c032880d1e1102b61738ab905ca02b47ae407d811a027c04c808305b2032c03e8725275623d4894811e80fb026404f808d01960b6404183590e160b9c3a08863023e0bbc457807d0aa61d4c7df866d10b101f6457886302021adc25c85111eba01f403a8445075e19dc093411f959204262ad855727a23892080cf2327dd032e04183590e162ae4177912903824eac90c80cb0aa64eb460440cb8382486416c808305ce032c058d3970161032e342859701622654065839d1e4502c64a08527187502b6996809783060cba046c08d013e0b9c04b83530e1629643a081b70362151ca32826e812f023404f854f0e7902360da809f01320b9c05883530e1629643a0810905b2023417282ef020244a488886bf00ce01d4041811f012e04ec056867b265a0914050934a82773094a3292f2815b06dc056865d055a1a44a0385bd0b5e152420d84c108b6110c27940ad94ae306204bc075023e020c0db812d00fa0b641738a590e8219a433c868b0d0a09dc04b940712d2184c2a48bef251e31140b3897704aa0a2c0568c3f0af62ffa056c87d042a299c2ac8c4102d5023616c80b106a6027c38582e714b21d040848099015a3aac9759311036e020c60c813b011a1afc1828827051e18ac552408da5d610f40db811f036201dc755808d1fce15b40c3830c811b047c03c93111d5602343058c3d05f2164c1db8b608277257c22285150aa502b616c8083027602b42ab8aa1031a120a09dc2d90132027c05883530e1606c409d81b7157e020c3d882e714b21d0408486790d161a1404b8969092227b4148821d04b60c3c17186bf04ee28942cb824b23a626a4892805d0ee21e241c086b106d509de33c867f0dea154a125c6cf157e1ec43a0868b09220a4416c8613089a092c18282ac849704ec12a84f7005e12a4125882d08364f8c279425b89220df455f424b88a21ec4021868b0d0a11842498969092227b44d483b5043a0f9451c93cd0e95091637a940682d7393c43e825b006e0b2a084c1090a26092ca0340b1813e02641ac873d0e461ab42898f08813f02640588245037e2b5c04f894905ca3dd204fc099048a2b5c0dd80b101060b644a4816b05ca0bbc51f8821123607247148d6f1c16394c019809f008a03f410b87e510da1e2427a8fc2848b09140589129125109ae0a4895b04ce11d2122c245277209aa13ac4e9096e3d72122c0b101320912135c0b1038202641b38358848b4bb4457892883c70b9c17c831303ae3d5c11085950411039e27384e10d5902c613582e5016206dc7ba40b184d60b9489481b7141e0264135911100ea047c07393b90161039e1ac816d01cd02c61a98083036e0b9c386862f03c6154c25180b10489078e2a484210a1e0d7c0e48e7481cf020c07383dd0a3a078c21281c9156a13b473f4271974a0d7c570426f85ce1aec41586e70cba216a073c11f2622039a135c09905ce09ac1ac9053023e4c443dd80e684d71c343dc90528317070456b8941031613b4212424b8cb6154a073c0e70105064e3728187a6de0be20b5c8bb1cfd059e173802f075d028630882230536076c492820881330d5c04c873d0a960282057d3d5062102861ab8f088133026405080af27aa1bda057c09904ea09f413780a106a202bc172854f01062dcc37f872d0e56164430340af8dfe0b9c494854b0a9e4d3c04182eb0e52164413540a186ae02641a880a101d64f540e8814b14bd02861ab8c1506ae026413a827d04de02bc172816702d6020c0c38553201210545c1846517ce0a840504187810605ac173854904962f9c13881872252064c1ad81c084e3312c2518f230d6e3d72125c52b1e5e18020c9c08302d6064c30a85170cae1adc18981f50a52112432a8b5b0fe22ed20c9c6090b222d020b5cc9902ee32ca0b3c0af05ca026413a8c0c815f02641a882e7125202bc9a7810903263c940c98099125202bc041855302ce05aa0c9cc67031232ca0b3c4151706119413540af83260d5c494809906a20b9c38085130a8e020c0b580af2562318418286be815f02bc2a4854702ce144c125826b85b22f9a125c08d087e44fc79e806b0749064e1ab8f09013224a40da81b70e02144c2a3808306ae09d41378fe711b20d441738a5f0d7e0c141468c2082d7442c60e80e79e5e2f9a04cc19304e205ac0c9826b04ee) (ReplayFast.packedGroup 6 0x158c346811e82cf050c30285810afe177c2ff84370615057e2bf85812465051e58b89511631050e0a1856700060e9c3e193f2828715d429a811f093641320a0c7d700fa0144026857f0b02227c45888a7115617041dd40ed80060b3c0768b14827703d4200888a81cf039c663821b199103b60768d22823f500c084c57f0b022ecc084410b86be2662084c57f0b022ec2082c60d0d7a016c826410190ae3c22076c4311865039e108820f19a9033e45192408197156469340b1816220dc65640c79952062462e40b1828204fc65040af834232b2056d257017102662aa853b050d025e03580650959007600e9129003a06c400584ca803b0074173800b00622aea03ac5cb174100760058075099602442e3854705ce00743188c10803b002c03a84cb0122171c2a3801d05ce22bc8d48f0881230084033811480eb002c173807522224a5c033880480eb1c4439e8194803b002c00e8196806318bc8d1402b86220bd418686e527910076173800b003a29a40db9251141d0076388892c8017002c0d2800b035600ac35a80af0056002c0cf801d0d6a06ac1728310803b1ad435e86b905ce17dc0d48818801700ac00e8031012204142bf85810bbe01345ec82cf039231fc0be800a8063007401586050c1e01d492b809728ee00c447480ed225208a417c82d505fe0c0c15b409780ea00ac00e809124ae000c1d386050c1a17fc173811d27d644a404b8691088a08b451680b8812f04147e985b521fa29740958552812300ac018801c80eb007403a802a811b152c39e4075806204145444031a25220ca00ec07505ca00ac00e803124ae0474419921911d22a3c0e040758056007401886b5023a486418840318e8632c453f9402803b0b9c03a93eb003a0b94015803110663aac54440318056007401887ab0d6a181430785810b0a02347c581b50566216a046c02b003a00c43d583590d6a16042c28a8d151100c630285ff00621a3a00ec07500561ad400e87310f560c4203ec06b00d2421200ec02b0d6a16042c2801d005618142ff868f0d2627dc87b40758056000c1d3860d0bfe01d403e82e5011a1a2c2228b45106502366588c6502e2061464b8eab186901f6015909f00eb00ac00183a70c0a18342bf85ff0b0201d439e925700fa0b94419808d28c2111495d8079017102365478fd30d6a183435e85ff0b02160c87e80ef091e24f47998553003e13a48468155114101f6015860500fa518435a9203044e0c4a03ec02b0d6a0c4401580750e7a495c1a981b7037e00ac00183a70d6a480c1b8807700f6078c846815f09d6032a03ac6050bfe1a3c34989f70aee43da018c5770d2500ae04c8075005600c42a3854d0a9e06ac0d2819f03860cf417387bb0dce46747ad84e322da0c5c9ea913701e601f4048851d0a0a0d7c56f407d97422e941388a8b0fa100c6015846b013200c4a368083035606a40d29133033e01f42a58551141e105c9ea808d0cca0acc8a98c08811b283c89b86e1062a4f5417282e32266105c235946d010644d4046874306a62094048c9350aae05e2046c08321524ec43f38359044a00bc7bd884b0772113c4b386db213901f6015846b013200c4a368083226a06ac0d481a5226617dc0cf874101220b9417781a302960c4418681d109121adc37281f5019a179c04690b506b201f41ec93b90bb212ea03ec28b01061d04768845117da0efc79a88e10b5601f404b80a18b5213fa04bcda309de025c499837d0e9636cc70785c91c65025e6db8e3b056a3842046c02b08d60b9c046407d91c2051c03e8d90812300ac018874108d60264a3681ab0352067c1738091216a476c3868358812300ac018874103560694235819f01224f5489b896701e6427404b80a106a64ee415840a18062025c2a9802b033e06ac04c85f706b2203458540978056067c041874108d606940d5809127aa0264a3686c11436259c2a48f0906a627bc28e89d881230c440c9830c806300c42a593af0e623c22018c02b006244dc07987ff27aa0b941718083226a06ac0d491330bee067c0e1833d01221cf41a9870b012e02842a99399013e19745f440a1862e020c17385490cb64eb4a3092bb05e2050c5f684cd14fa108436c8b0e812f020c89a81ab035206940cf8657215a1b94a3083150b62025c2a99399013f149c52b8c3b02f1025e2a48661181102460158031226e03cc3ff81ab08d644cc0cf809911922d04585856d150500c60159135035606a40d2846b226617dc0cf809905ce283c188830d0d6e1b3c372803105de068c0a58f610912024439e83530e16025c32e8fe717d2518430985530bca23dc79a82f0812f07d4041820903b6025c2a993990a4e028416f809f0fe6155c27688f3146102865368a8706ba2b4204fce450302363a04bc5491bd229f429384210a3a217c51540918056052c7b081a3035606a423582e710e2023691f915c806300ac0d581a506221b9435b830d141e11ac2fb819f0132042c17c936f1eae07b432e862d011a028430a841d0062154a046c65d0056020c0d581a901323f9c309824f00b6154c26b8c0880fb368c70a8eef1b7a3a3c7658ee3026a1ba4067402b813200ac03ac6fd1fe500ae015809900ea2b5c0468ab905ca2b5c55c81bf22524672015c09f00561c9c391809900ea2b5c0468ab9002a020c0dd854b0316)) (q (ReplayFast.packedGroup 6 0x50b413e848904fe07ac01542758b1604a42fb846b226609d42fb846b226605442448741121d053613480050356067c19b80990b1617dc2359133034a06a413b814d04ea0544244827f05d20a1213ac275214229bc13e8488829b162c19b87ff1ec2052c179814d050b316c158877e84ef06ac0cf8337013206940d481290bee11ac899942d04ea0544244827f05d228ba13acc31005509be8628269000a06ac0cf83370132162c0d281a90e82243c13784510a9a44d4142827704e90a167208e131b72362c76f813518a509be158825d1da909a60d5819f066e02642a5854f1812020a12ec3410075001612e826903560694002808d04de152c147426f88d644cc3528633025241d40158151226e122407982851192447c39e41298ffe0a22046c26904ba17da002c08d04d2097400287ff035644cc89b80f3025209bc147d2ab07b909be17387110e7904a65a088c90d2a292c1ee408d84ba0a3c13480050ffe4314148825d0a9209a413786cb011a2d04094429184ba152c8b2428f84d209740d5819f066e0b9c51180310e2109de1a58a3e84eb392c0bf8d9884df09a40cf8a2e800b0974134826f035609dc041800504ea0a2693082f684eb097413b808304d206ac0cf90c504ea0a240bf8377070635da144c377070638ba13ad0c5112209d40a581d1051238e42dd8d52851305fc1bc8d72800b43140028d7f0b763b12002c27d1ec2431417b8115000a0df46c385bb1da509f60a582f684ef09a40d581a5233909d66c0817f1c6d09be134825d274909a600e825d8132168c069425b9ff60a1a129c6d91f1212c47a4424b8d46077c1de420184020a1a122c9d926e502ae46589b9015508b61618926844f1b2437286c6844b3fb48e842218f762632001c0030cfd08760018590842b000c19842118006218a107c003183507ee00188f483c7000c5ef41278006049a0f0c003268d076e0018a62812b000c04a41d980061aa20e2c003078d068600181c4802b000c00a419b80064d420cbc0031039064e00184b2831b000c49b418b80063ed20c4c00322cd061e0019294830b000c1554011800600420c1c0030d59023e001808e82f3000c22f417180060a7a0b5c00305d5059e0018f5c82bf000c8b441438006456a0a0c003226104b600182da823f000c7b2411d80063d6a084c0030c29041e00186be820b186ca1a41019e722e3a07bc0df1b8d03b638c8fd50db22772073c22925e1034e2aa853b0125032e36189d2818f1b4459f40b19e0a0cb2057cc430d2902b61238a12813705cc881407d825629d2007c649001d01d619f88c280e309a40ec405b8086253a003c3e7000d016631487ae801f0d747b5400380ea000c24b800e8007000c04d8075001e18142ff89530d19000e03a807d001e000c1d3860d0d7a17fc35780590e2a449c24b9135089a10d402d80710e8a26b202cc07d00b2003a04dc07d243601d603e800f0c0a15fc2ff8581226611ac2f280ad00ea068c930869080eb01f4007825d00fa003c02c91330afe160423585e524ae01d404d8c62815b01f40078059226615fc2c0846b0bca047492b8741015a01d42c590c51a4e348c2ab80ec815b000c1d387c305da154489f409b801e000c862893f186501f603e800f00060e9c3e185730936047a03ec00f00fa15ac08e407d820a003e00183a70afe16042c2809b001e01a4027805100fa02b43e68caf129a255442a81f324ae16644b140ad801e0244007806700d6026c2858141015e156448e400f80060e9c05887c3015a100404d92650006032c0698caf07d602b41d380b10f861004213809b0c1a17fc2c0858318ae142c096815502920424650800f18d6257c10f800d127a031c1e540d38196000c1d380b10f8616d465840cb80060e9c05887c3015a100404d926500060e9c05887c3015a100404d850b02aa0bdc0568003074e02c43e1809b01ce0bb407786b50d5e034c7848af90196233a069c2d900060e9c3e185bd05da03bc302860d1fa607ec61385450a863aac06992570e7a506a073c003074e02c43e180ad0802109c04d9265000642342859239029221e46318c7b0ae2484468e40b1813602c403ac57f0b0201d40af8527119d02c6056809b05b24afc8469239195e02c469184012892142c2a18155201204740cd91f28163000c217855b162902b600183a701620bb404d85810afe02b403a92170bfe1abc07392570e2a4c447e980f7020215fc2c08b848203026c00540f7a40e274a073c09b0201032e005856e8163026c2c0857f015a01d40af85270a32274c42b8b8f0b822e42056c0ad01362f6465780cb139502b604d8003074e15fc2c085830bbe02b421387c30932257c2da88490aee27dc1ea8c070162039c5ce8b531a3e0e5c00683c501ee163c65640ad813602b42da811d180e041a056c09b242e2c5421a8107197202b204dc09b0286158403e8051009a1f5c48883bb0042007c2bf888f1256170449041438136000c1d387c30286059c923843482cf15fc2c08909120617044804143809601444898003074e1f0c03e8d23189e10bc4c488fa8137050c08e8567028604742b18003074e1f0c0a1811d0e66026c2c0857f0d5e11fc2ef87050aaa04245ec8caf1a4e348c09f842f163a23fc1448b1b162e1b1418c90e88287059c2b0814282cf059c30285ff0286) (q (ReplayFast.packedGroup 6 0x2d60038131027e03ba02dce9f0466021404380611cca08ac742803700ee01fc03d87f91d26011c1058007015e3ad4366805b23de44fc21384410cd2512c1d5865d232e36cc06880b50b0e02c41ca84bf075a234c3af8ec10eaa136c0988e0e816b3b0c75c85a1072e175c42183ac80b73a7c1158233010a02bc3668eb5010e01847328ec300ee01fc03d87f91d26001c228805b095a109c05a8eb9072e41a48ef40b59d3e02140578077000e01847328f3d00b7114411582331d6a021c742803700ee01fc03d87f91d26011c761820b000e412c32d9159016a016c8608e331b66437c3b887e30eb2477c098813f1d7203be707895b1d8102be003890b23ee196c07740879d86001c1f783eb07ca3af475a8eb9121647dc1cd80ae810b3a7c0308e6504563a1401b807700fe01ec3fc8e93008e08cc7618d7d010a021c0de81b7037e383c7198db301f20fbc1f883eb07ca3af47608eb51d72134c0d640f981ae082c03b807f000e1d2c23481390eda3af421392d108a21292043ce6502620bfc707408580c239946be822b1d0a01dc03f807b0ff23a4c0ea820b1d6602146d980870376383a043c20b00ee01fc03d87f9046608ac7428e9303aa01847328d7d1d6602146d980d71d8604c40438ec1253e1e2487180d9836a38ca043c07f00f6001c285408581ae3a4c04292b30ee21eb48b54061800e11aa00ac307002900260048e64800f001c707806100df44a46f84061800e383c2aa810d00c2399446c8269239e03ec3f54061800e0694707405d843e017202dc0d701a235f48608db2800f01bc2aa8569033e1594760805b1be2001c75e83ed0bc638ca003cebd07da04d471984bf09863ae40308d7d01b206040438433014e1d843b5876d0fd20a44243848b1d6a11440918007072a4a1c761406189863ae471980eb035236cc5278061084e10bc144406189863ae426284bf07da04d40a5804526fa11448358eb501f21fd476185891d0a018410f82e91d3d018602281350b1200e41f690ed00c21d6c40487d90dd2122c32083b081f301fc10583d3072a256202dc19f1c6605f409780fd0ad23af42aa810f0eee1df43b687670aca3b041f69299097e130c75c82911d6a10bc4668d7d01d606a452780f900b50a46944906b1b66293c3ce4289a5c23ad2037ce65052215840378ec11d6a14ec144406f9cca09fc2aa85611d820fa40378db301a2002494e8e3280df15847608e650aaa33ac0da84671c6601bc2f18d7d097e130c8cb8eb921f60fd43318f4d2596050456b42919cca0514732827f1d7a037c2aa929c851f4b2c6d942898ab2002471981ad1d720f8c26185e2828b0024719406f827e156413f80d7039e1e5c0378eb50f2a1e0c0198087102e109c0a28e0f01fa400488a84bf1d7206b6230906a828b051409f81cf0f2a1db43cc81bd1d6606ec6d18db324824acc74983031d3e3d5449990db1d8501be1f4920a801300244ed828f0aaa01bc0aa8ceb05ce0474133400980de0a4409b828f00de055413f829b035a383c00487790f2e073c561828885370b9c67584bf107a383c26884dd020d0a469288df0851f06c47078ec10ab204fc037827f036e06d46d980d1039e1e5c3bc80091be20b941bd428981be034475e80171b6506b617f8303035a3acc7498db3055a0a4c4c1427f838623640bb8e33031e3ab4172806f836e01ba13ec2fd1d2509c61f683e107ce3b0475c8eb508de134c835426981a2066e0dd8db2828b0fa41f18eb51d720e6c88640ef99d603bc21f819a81f305140a58df10226383a02dc12f01f20f2c087820b0efa1e043fa83f30fda1fec7618eb5076217548084043810a010c06b803300b6490212ec24915c2272c3dd8082849309745d2824904d22e7c5d0874104fe17345d18b9b0c6a09f2124c269173e0c8c1248ba104ba2e9413887410da23ff457d8ba3058e45bc5214285885604a213bc4cf168d09a613b82690d862e8213fcba10da21b0c38b83230e0a09241388343214a3e9c5a48651173a056c5a9427797460b9c13f8ba504ee00c213fc9cb060206842a68b8d08322d4a13ec2e70e1e09de00589ca84eb07d418b825a84d30d0c124870710de09a412e8ba484d33cac7868343174d09762a783008497187c16387b71036092a10bc54f0a76151c2a68b53171a2e9420c89ca8403080404941298c8a187c19f823b00ea0b1c83f86a3071619cc1c7821707de04f409c40a3934609741348b2d01461cdc5948b2b04ea2cbc2aa828706a64c5453d92c909f62c9a051c129014609a44a28b2c825304a412e40a381462ca453d8269165a45bc51482bf04ba268c2aa82d706963ab41a98286814709742aa80a304d246dc59642758a820972137c6c30da24f1a134c70504ba155404989a284bb2c9426089a282a33c7c3a688bd13e10536005800482531554051c2871345027e2bc85cd108d00ee00281ab033e0cdc04c858b04d2027c18085470a9a04a4862814d02a200ec15888e51b0e38f4051815d1661054671f81811b11053619b9165143d04a60d5819f066e026404f83010a9a09a4002858b034a06a40a6825d02521ffc8ce4129866e04a40759137233904a653787e1214229ca04fc269000a06ac0cf8337013217dc2359133034a06a4137814d04ea09742a68129285a09dc0a8848904fe0ba4896809e84ef) (ReplayFast.packedGroup 6 0x3a14499911908fa3af443684f51d8204741924043805e383c00680431cc9012601e815701760034141403d807a383c017c02f037a00347598b7305260c0c74940438f2a1e0c012403d9be20034732803d0f0a1de48a8403d801a009473240398f0e0092017c00d1cca1e943b88787005e00947074035801a39940ba82e51d5900be017800d006a0c0c5b94035861200be05d802f06e20ab2017ce93001a39943d287710f5a0834742898302ae00347328b0302ea0bbc75640258262438a006c1a51c1e067c0d481ab1c6636cc75980fd004a3a4c149800d0ee21e1c3d687e524e6083474f8df105d23a12006c1a51c1e06a40cf8e3303563acc00680251d2600bc76081531b660a4c25f8007250a293c1338ebc805f36cc14984bf026a130c8718eb90f161e243d48773250a015c52781fd1d7a167c87d4025805e009401e8ec0804b00bc012800d097e0694707819f1c6603f40d4813509863ae4103811907b21e243b98034805f0094145800d034a383c0cf8e3301fa06a46d9802f1d8204d42618eb907ea3af45279306805f01e4003904e804b06a46d9819f1c6600040128ec1005e08242cf803d08020ff41fb8038807b003425f8007225900be0128ec1001a12fc0d28e0f033e38cc07e81a91b660114003802f03a6075c7428037040a51c475c912d011210041fe8ebd1d6a13641cb8fe080733ae475e8eb5072e0f22012c19f1c66069470780fd026a048400684bf034a383c2618eb9033e38cc0d48001000e33ac3b980352266009410482c107a500d66d9845108c2437c5278ebc804b00bc10283d6801b067c71981a91b6602240d28e0f01fa06ac75980251d8200f43c48773001a3af452784d925664a140608eb91d260a2c2288035007222140cf8e33034a383c07e80251d8200f43c48773035236cc0068ebd09b23ae452781ab1d6602249598e93250a0a2c01a84df19d63b0c94f8e85124a22e201cc3f9079a3b0c45c929f1d0900d60cf8e33034a383c07e80251d8200f43c28007001a3af448c81a91b661e243b98089149e030423c845109b23ae43af829122663ad476083d300530e54031400d833e38cc012800d1d8100960cf81ab1d6606a46d9800102a6009401480f3010227cc74982ad05263eac46f402982a60004003802909fa134c797402983523af452781a51c1e067c6d980071d721dd403783e105a20a846f8402588020ff41fb8774801b069470780fd007a1e143bc80070346430c6f84001800e01dc03d81d1016a0004719819d001100060068029004a000403b807f000e010c22080350ab23b042308f3d09a60eac1ec403580520094021843f1d6a00e413f80351b6603446d1805b027a000410580070602490425f83e920023b0426d8e0e808700d46d98001000e010c75e80070aba3b04269913c80870c0413f84bf01a2400407c403580b604f40e18029004a000418b820b00ee001c6758ad70c7e00d475e80490086465c2388127134d012606f8007087a09fc75a855b00720f9c06740438192000402d831700fe33ac0a081430cc62bf41ec4035811610ec3cf818700d900a602d8317005201840424029801a36cc6d18d7d004a109c000805b041601ec03b8007027a026c40b813908a211f475e87470c620eac7b18eb507d60fa476185ef1d810096000805b00ee01fc00380491b4636cc030802508c21292012ce6501a204f40ab820b00f601dc03f8ebd010e010c0598029004a114486f87710eb200d408a8df0808739946be8c6d008500a673280b9016600a41e984bf01de03e62728e0e81df034407e92210f120e1488c8ead04f63a12043c3e70511012603d8077000e01240e88e648093000400384631d7a4b2c6be820b0376383c138846880030004006c0611cc9000607c8e33001a3ae402d8317041601ec03b807f038600046be9051009236cc0778ebd07c211a40438e0e81df01fc03b807b0416016c75c800d01f238cc0008d7d20a201246d980071cb5012606b8033027a03bc0248ebc81df0f8402140498092001c252845121be1dc43ac87cf021900060068077000203bc8b780b881df001c804400184fe016c09e80f91c66003475c8049041601fc003850d0a9247bc75e89db07c2037c07792410f2a1e3c00040f981f2067c732410d87be3b049df8eb481f306dc0e180b580b60c5c5b9400d9d72016c18b800d034a02d471981af16e502d60d28e6504fe016c09e8427062e082c05a80f90ab2276c8ec8ec081f306947328817039e35f43ca876d01f23ad40578ebd09b2066a07cc04900720f7c92040b5834a39940688db3010f06e45b9400d9d72018402d8317084e383c0998e6504fe0024719800d1b6602160df8b72801b383c105800701a20214476927d20021e1422889db1ffe003407f8eb5121635f2042ce0f000e12fc261913d1d8101be0d4893880b7082c03d807700fe3a7c3fc822b046601847328085010e016c05a8eb900de168475e80df1d0a00dc7498047000e09fc4ed9241027e04dc7608df105421aac3668d3f0b3616e45fc406f9d7a08cc043822b1d0a01dc03f807b0ff23a4c1058077221638cc07c8131026e01bc70740f981be00dc023874b0eda136414740b59d3e0184732805b1d7a02d41158e85006e082c1198085010e01dc03f807b0ff23a4c02380df1f861e6c077c27f05a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc378854f28790366059911d172d02e60598b97002e2b7c05c8b93085601ec58940b981662e5c317911c8167005c56f80c1017202cc520833b1732247c07c8b6a8167005c56f83430e0a03645cc80ef0c4202cc5c740ef8172005c56f834306be189c54b82cd04860a045c7895126a62e4205cc01715be0d0c5c980b917320d7c1378b94817303bc5c980b9001f2a5c324800e817303bc38280af848602e2007c61b002e2b7c16180af0f7a214c007867103ea16f4849933f171e49d45c840ef9726005c56f8a4116de2e6406cc11d018102be1a1815080cf1b440578f7e802f005c4e44031919202149924017822a2a5c5ca803117321b449ee887f0e9a019c5cb836d002e04045204067972a00c45cc86d1022a2a5c9ee88830f6e0b9c0868f9114824cbc8d38b1280630b9c0868031172e03bc5bf86df00ce4412018c2e7021a00c406c410d821a272208fc24500490476077853916fd04564e49315021b0d4c5cb87bb012714a404940ff8e0a0d0c0598b8f0c421b4c85280f9815e2a5a077c4bf0e0a19ac04989c881d3468406ccb93172a150412e85510a9e2d445bf811b171e272400584fa819f1a7434c833f231102e605c884c818b1554060c7051e1102e65cb8b930e761d0c1b985390a7a2dfc5a880b9067a0d0c8828ade8173191c5ca80b9034e17ec4ae8877057221048b18865172102ee5cc86450cd22454368873b128a2b7c1af8f7f110621fc443911f0f6e206c78f8751001a290205cc5bd0b8a0f0205ac1f510be2a5a059c0b3015b155405640b3972e02cc54b80b506460a1c4e440b5815e0dc40958fab215a07d41af8b6b172229049a0884e81670c8c5cb83630ca6247c11f862714821c6c30d8f09212621845c985550b7a27242ed8b95034e071c5c886ed04ea213a00cc371003102be32586511722056c5a840ad8b662e5a04dc5bd012f448c4c140919e1a3eea046c2c30001007e00f8164810f007c09d4085803e0c6a041c01f1009020600f889480df007c1d9406d803e127a035c01f091101a600f883880cf007c41a4065803e2052026c01f0101012e00f90ab0dfe1c9c39181830c6221142a782e70cb2012c78e804d1f15012e00f818305ce094412680ad073a12f408f815f06420c7c42d849d009601e49909363077101462ac85571b4d013e6118aa0809b08540b583a28097245c8a9402388d644cc2f340218aae17aa00fc04d0096227400f80210106008c033806b0a122f9a026c0210bed012e03780510043227401080d3013206dc1d440218aaa007c100889c803f14ec2fb8021003e012c026804f00ca1514034816f275501a60368065809e01460438740809f227400585f70f762274033806500d201ac048817b0a8e2372011c087009e008c032806b0a9a12aa027c0230ace013c043806500a2013403585610a6e147c7e884a68047013c0118087113a019c032806b010a12ac04681d100ce0194025804d00d201ac0e0854911b9023601183a9009d02162aa83a9050d013e046892f113a013c042852911e1021644e85290491013e043806500d612ac2a88065010e008c027804b00d21cfc83c82dd055a000414688bf11cd008e0db80230ad217dc011c023113a024404b80851251025e011808d81a62272042c0870e4e1cfa011c367010e2274032801f004601ac37e80990956025c20a84650c76042488f8084810f023444e408586e2095203fc64517ad01ee31d802e80df013c02686e106ea0c52036c6e106d22172031d24310a2174a030c65116d5016e323943880932a4c1a783411601011615e897a80870b0c4c140418a32440a01ed33d210100e6321848126ae3ea201ac7d3110617d2017c6450c3e0b1c11d9243067e01d44288348805b21344c140298436087c338402585ae000200bc621069e4aa2006c64506be0a147c9400988160f6a003cf8314c100060068e65028a00bc6d980091d7a03a40068e65002e35f406b80251ffe0004760803d1c1e04c4022800701fa05cc07f842708c63ae41f191150f1206fc233837b28263b0c01680411be20bbc7424009802e00947ff80011d8200f4707802f1b66003473280091c6617743ae84bf09864a2475c401780023b040068e65002e3af42ae8034802f00bc6d98017097e0004760803d1c1e130c75c92891d6a00943af800708c603142138028806b001c01c8017802e1e343fd80011d820034732803d1c1e04c40048e330eba3af40578eb507d2156427c40258f0a005e0068e65007a383c0178db3004a0362000c035001a39944ed800d005e36cc000801702aa2dcc01781bf1b6500d601e8e0f005e36cc00080351d7a005c0a781551be249cc6f8800d1cca1e143bc804322a238ca021c02f1b6600340d98b72806b00f47078035001a399406f802f1b6606d47198b4b253900d60068e6501be00f4707802f1b66001c0da81bf1c663acc1bf8e9f006a00e4800403d805e066a004c00d001100be0068e65005e051201cc4bf060100be0068e65000e00bc0ba800b1d5900be0178e0f001a399401e80390f2100f6006802f1c1e399409880d1056a0034732802f1c1e04c40688043039e03f40448161009200f402d8e9f05ca3ab419f82e91d0a383c0068e65004a1e2c3d390d104f9016e173802f1c1e03f4006803d1cca03440038ceb062e00944d3878905de) (ReplayFast.packedGroup 6 0xf4444b800d044104ce0a2805b110e1d4443f8f1f1106206c3db88a9001a04ca0a2c05b1106206c443875110fe3c7c42087b7012251f4006814680b7050c02d835f0289016e0a180ed0b7a02444e083d100b5050e048861f0f76151c4cc89e7067e08ec207918a81db187c163863910a23c340768143007a02440a3c7bb1331050e83089c681db050c30f82c70c722144786803d028a03b4a0489b681db19140ad80ec828b153411041438c3e0b1c31c88511e1a2f4c4c141338f762b9208ec81b023902460488133067a050a099c1330b9a1b4412b8645028a260c06c93dd046e050c441824b139905162de89f9026617142de86d10c3e0b1c3228f7b03be051409c8f7f11061edc40d826104760aba0a2c4730265050e09985cd028313ec4e641338266095c33487170e7603642e285bd144604e4137813ba246280a09cd12309fd04ce09982570cd21c5c39d836501b104ce12b86690e2e1cec06c8f1b067a095c33487170e7603642e285bd0c3e191489181111405024630f82c70c720244428412f924a448c783801902b60e8494341298e66275a093c0df1595048e2aa8705089104861af823b067e4fa208ec8831306031c9ee407b9322447c4b9842b00f6028a08ac74101b10436166824327e90406a3e88a881ff0af44c040f9884e0082077c5cd058e18643a481df05ea0c5c1c587df10364d1433a40e98a320972073c6a70991036633482c7004902ee240898c81730dc44c140af985a0c0202dd1d11f4a2802028c6e703c5013e2a789c6804302bc00b863b05ce02e44e989d7223e008438a939b131e04b413b86e10cca0a2c00b82e728ce0974334863b0dfa016c78081971ec2059c11480e726024ccc02789b503de12040288dbe80b725c411d86fb058e187c12e85510a9e152c4da8c2b001e191c207805b19c64b9a010d11f12e20b1c30f82e728ce0974334863b13060b5c8dc8715131e0cf44ab835d06ea3ac42ac8020817318ec8dc82e7013202ce00591a6815f19a400b8717015e1d049dc40af802e0e1c059911f015d02ce31d802f0132263a057c971143a1554143853f0a8e28dc20c800e815b0d7c8e888830f7e19141168a11044a09d47b84067a812271a00bc06300ce2c8400b8b1f015a29e40498ac5163a4b242398b16815b005c58f8093128a2b12049c0670159005e0338b21002e2b144d087bb0e0a024a033c54104ba152c007851d1341018e58d80630cb2019c2a593b10e624022033cb1b0676018e031806714f22c840578b1f002e2b141b080b90166289a05cc06300ce29e459080af1632193c36b8361163e3dfc43f874d0b5a2c72059cf3921ca051a057cb21002e2b148dd8b1a80cf02bc56280670a9602b2057d38500cf019c0078b1b237602ba033cac500ce02b600b8b2080cf2c6c03390f1163d019e58d8a9b0e0a4022031cb1b00c62c7c317806700c6468458f40679642005c8dc8ac480c7018c37182e703260a9a031cb1d0d862c4436a806300ce2c8400b8ac502da4e149918a792782289a033c54b00c702b4007403d8c8a018a00bc0b300ce16f405c8b192246005c53c8b1f0da6186c310803c817302cc0338b1d0b82171401ecb17007a2c6a00bcb1d06be02ec05980670b7a1b448918a79047e194ca3a93dd0fba1c6c43f87b31e3e268400b8b17278a0362059cb1d0da20d7c44090bf017229e2033c35f01d200f458b8067163e188405986d314f1019e58e880b0da20d7c074803d162e305c18b86c500ce1b943f7911f144e46542c680b303be29e417c841110bd03a658e86d116363e047fe8883163e206c2e980d9a23e289a033cb1d06be2c647d288831036019c58d85d31ffa289c88f8b1e81770d044d04067963a202c368803d162e305c18b883f1632192c2d281f51ff6019a05ccb1d0da20d7c4408fa51efe2c64328815b160d02ce58e803d162e1b14368880b01664f2c58c40b3963a00f458b86c50da2202c3768317107e296c0fa807d00cf2c7401e8b170d8a1b4437683170dd60c8c61d825b134100f601e800f00ce02be58f80ad8a46268201ec03d10fe0d7c7d28b190dca0b9c363403d86be3c7c3a68067163e21ac1a38157144e00f499b84230a2d019e1138b1906be3e9443f8f1f002f26841a0835f11fe005c58d8645223e289c11d840d0ba6490c3ee87b30251005e17380d909f5003e007825d00ce02b2007c0670166005c1ac80bb173202e45c98067172e003c05d8b990172019c05740bb80ce2e5c05c8b930c3602cc19e801715be19143138a97017621dc437881b1e1a2dac1af8a411f4a090c9518b908177019c5cb80b9172602cc19e81a70bf502e605c833b173102e60338b97002e2b7c5ca81a70da203fa033cb9501d2272405d825d002e2b7c5cc80b91482019c17393b9162610ac23f8b92817702cc05ac5550015019e5cc80b9148202cc38486d1067a27240338317016a169c54b80bb1726036623f800a816b2e6400b81c9050e096c03e80b480cf02cc4e4801715be0d7c05c8a410e121b4419e891510ce2a5c033888310fe221c3db881b1e3e1d44006838d1726072423f825c81730d5c059c0b3172e02e488f8a40817302cc5cb80b917322e5406c8b930e6246d206cc0b3172e036431d8b13058e02e45cc801715be08ec19f84fb171e17343a4867503be21a417a93d9062e)) (q (ReplayFast.packedGroup 6 0x224045805100aa00547098565079e3b5c003809f1b16060496090f902c5027e04580550aca449a003c08b00aa159404e8db9010e3904286800703d2449c6c5400780aa022c2b2809d1b72014422884550aa63b640d58006813b06a402a408b81163b7c1f68d8b01b610cc23b890d010e39040c092d90ed61fa42438451002a384c3b2878701fa014488a8ed920d6111c00b408b88ee2434028805502960c0441d84eb05ce4f6431f808700aa45740818f2300a2340c29f81a917ca36e422a8ed9124602c2043d1d500a9014602a8d0322ba040c0284055802a384c737808b013a3904043855500aa4a7204ed251036e2f12045c08727b2034a043c0871dbe39bc2ac825c810f39bc0a7809d010e39bc02a8555002a384c94b929d1c81021e12e814f1cde156c0618eda80ab037c76d80dd01ae03440438ead1b1636e42468054810f340c06e80d701a23ab46c58db92596465c21d844102e100560d28e6f017e00542ac8ede802b06ec0d88e411cde022c6dc80a51db200546fc813701f6027c17f8ed507023ab40438edb09b21dc43bd810e814b052405f8555014a0fdc28140bf81b206c472080151bf239bc05f9366802b340c0de8ed5002a167206cce6f01163b7c09f81bd036206ec76a8e411b720bec1498e950606167205fc0d1037636e2052c4e11a06014204fc1bd1789022e89481b102f5015686082570116038c681827304da09e47448179232e1a2414582cd05463b8445280551d2a3b5c76c81d503ca4424805409d82ee444472040578aca44b2016c02d012e26d4323809d0c3a027c5068a0900ae220c40d866f28de260c2de85c50275027e4da809d013e274c05280571106206c3e081050b7a424c4e640a5812225c204fc9d7012f00b4213904d005a27542928533139500b64da802d012e274c2a0825d0282046c4e385450a32003a04bc09713a5026e023897c812f00b44da89d70c8e13ec02b8883255e2732016c2e70059016e0238970805b26d4323809d084e19a401684a304ba274c02d85190a96003a02dc05b0cd21d0438690630c7a27f44c08831058e0e9c076405b8cd21c5c02380570e82220c957809e805b0cf44da809d005a016c2a08a0a80b71024323861d008e015c4be88830c7a0d543fe880310362664a378fb90cde462c16485bd0482025c8fc8439014a1d843b680bf08b100b64da8647013a187404d802d00ae220c40d866f0b8a447c02b88831036011c02d8978813f1c34831863d148900b620486470c3a04a438690630c7a027c4c08a450afa00b204fc6fb01b208ec04f884d13f9026e4da809d020204a4386863d06a6267404d896a8203191c30e804700ae220c40d946f1f7219bc4c182b90b7a1714080896b0c4625e2080c355233103b6213893b26363af2053c51912ea011c4f5409d88f626d204dc84d01b101fe4cf8f411355019e1b886690e2e15340648067285a0ae404d941d131e0d7c03f81890a7e1cfc686409b882a01fe0fb80571106206c3229437002d019e2a4854d008e25d44b58067082a25b428c81f680cf0d7c0ad804712f203242a686670cd21c5c29f83010a32146c4b6897f0dfa0b9c03390eb0e423cd42de93690b7d019e29f80c90cce0dc414581fb00ce07bc3a08dbc80cf1d046c8405780ae19145e9934d0e32260c1ad92e31181015e322806700ae0d7c38f405b8cde4e7404d405780b60d844c1801900ad016e8e8899880af4d347ea84fe808f011c43f8056808f050c023940880af19140a24047808e1d34838869b069a1ed4456904501da050c36c85bd0122187c16386451106220444388411036203c3a88f7d00b60d844c1807f00ae02747f28392813b0b1c30f809101da011c1a681430db21ed43a69045115a221c3a886451106206c7be85bd1082016c1b0898300fe015c440880f20e21a6c47c4057813a015c10c821f04c2097c1c9823d0866029c3b182d2813b0fbc0938393063a1f143e487cb0f423f0c15290c904be08e40f3407fa8fa448c454405b87160e3c10f813d0f8e0b4a023c05b0266051c0239409110621fc3db881b1e3e045403f88b7001a266a03fc05b0602187c16386d900fe1214a0488830f6e206c43f8f1f023a12040808477026218ec37e84150c3e0cf456a809d04ca51a411a89830213199c084413180b60c0430f82c70db201fc242940911061edc40d887f1e3e047431d86690e2e1c4a08ec98b1126003208ac04704ae19a438b811500b6011c180861f058e1b6403f84850902024412b86690e2e047406481f91ef2088c78094591ec204c439f855b17e104c62db89ae823b016c02383010c3e0b1c36c807f090202444e04101912e00344c64047828e016c07680910c8a15540808983023a3df4023853513cd011e32283610db24f7444187bf10f603543db82631102203c1f7885f0426011c16384b102620e447f2925c8263490409f81311f81040608085550db203b4048861f058e14d498a90b5067a055c4f385f300fe1ecc30f83db0bf210a4209840f25ea4324403410182a2220c43f87b70f7e210440d8f1f0202051c04882c70c8a260c1b08299001a2662080c14701da16f404891231332040400641518db20244322810b1efd051e32287db1e1a05167c4814380b604ce04889de80b7050c07685bd00b6220c43f88870f6e206c78f87510266) (ReplayFast.packedGroup 6 0x97c444403d8d3a0b847b686ef023201743c4403b80120b9c01d8027007a011c4e9403d804e00241738547007a02bc27685270166028a01ec54700be271c88f897100be00ec008835f004e016c7d7887f1e3e2204405880f0ca2151c5c385490476048406786a120fe024c7b686a702ae16f42638f23077e00f43d1405f8076009c00482e7008d016e00482e70076009c2a489b5008f149c0598092807b1adc02f403b920a263c00482e70166009c334852700c50046004825d0022152c4eb40118a960684008834b03920b9c00482d917fe00f48d3803b1cd900f6004800a805f271450283c513c500b60048741008900a683391bc804f002412e401793a200b400b402180b62742004c0090089003616b808c80131cdc004800d017d004688f8a4c801b0024094800d0aaa0a1c0d080210a42003a006c353001204a4006854109f6004407c911f07520d6c5d78017149a0d2c07740118e6e002405f400d801215045e040098012011c0068737177200442aa828703422bd4290802080231cdc0238bb9223e026a006c3530021002629a8737008e447c5dc80110012003452a80470e6e2ee4008911f0012003429f8067147500361af870b067a191411d9243085600bc12587dd0f66214448387d3001900261af80110e160cf439b8047177219140148009047601d401e842b005e1f74019890716860e3c1c585cf0ba204f406b925c8013447c023800914aa235446880290e6e2ee45e7835f00220cf42f88645004e3e0457d888310fe221c2de89850f7e206c78f8751224619cc1c7838b142e037c09e894b11b60a5c24a820280530c8c88f8737008e2ee4163809912f9009e36c852f14a100260048737008e447c5dc82c700220cf401380cd0a7e28ea013c0470e6e2ee488f80728013011c39b8bb900220cf488f8bcf0e161554013802900e600240668a510a9a28ea039c15d013500a652288d511a22f3c191833d005201e4033c419013500a61af86450fba1c6c8c5838f071621442078029027a19c433985cf01ed009e1af8645047601d401e9243085600bc3ee918b006621444838b43071e0e2c2078f7d0b9e174406b83448023011c39b8bb9223e026c60184fb223e155437e806706460d0414381a10dce04ac0c681d91eae07cc189802728ca004405b8a2e80cf011c17387150c06155419a8287159a06840454047a23e011c0338737148d019e88f806709f6011c3688a45179e1da47dd4067a23e011c38591b9143a1cdc38591b9223e0cf4023855500ce25ec14381a1284e294c2a680d080cf1c2c8dc911f067a011c2aa8067015a25c2033c70b237202641af91d11106210438591b9223e011c37e812f00ce25e44b794290a7601ea023c53b02d2011c2aa82870e6e2742023c07309f60d4c023407380e6011e04c804680e70b1c1d4835b00e6024411240738c8a0ea41ad91d11106206c7be87b7058e460c4a282e706a6469c18b82f503be01cc048c34b012101ce039825f08662a0206acba90e7502a651180a881a302fc5ab80cd8ca20e6205fc5411779027e54f82bd148d020e7bd91fc810305542024079846a1bf403c8a31144228ec31d809f0bc101e611a86fd047608dc5668a7715b218ec04f4071934a00b44f2406d80d201b4464833480db01b406682e700e24a5c19c8c750102141a038c06917ce15d412e406da156140401f80cd00d20b9c03690791e3a3c6c16a807100f2463c45c808125f615d4041406d86660cd2034d31501aa46dc0688069066a0d9c7ca850104a201b49928403017e00c4061c199005502fe04184a1017e030a06ac0d100d203542b3808281ab15cc07981a3226e0bda068c6e10e060b9c083865900960fec1b790791e3a0cdc8e4872f03b21cd43018685212d01b607a80cd18e901a61b38337252e0d9c20082e705ee00fc0aa822b00da142426a8068819b08bc46340c3800e288c98a82f72252001c51191c9005502fe18f8321009902d639e8a23000d02ae1af896a81530d640034095849e02540c282b2814f14b44148191000d029639c8006813f1054084409d89da1be203bc651078a094a02ac07900ee03cc0788a18808b01149ec835301320152045c52115e901560438055223e022602d89d6810f447c173870d0c5e015e426805280ab447c173870d0c5e014c9ec835327721bf44d6897b00aa21344f2840b132e281c1af9179025e27fa02ad3d906a60b9c386862f132e447c4bd93b9135a01142998a07024214c44df405385ae010c0004045808a0b9c386862f223e014c1b882d70002010c2938a1480a70114173870d0c5e4ee488f837105ae02ac000404585ce1c3431785fd2772447c12e9149008a015c4d789ad12da02444d9404580a6011412e911f00aa00b42a480a680ab0b9c386862f27b20d4c9dc911f140e265c4bd8121137e152402a404580ae0972021c9830086011202bc0b527b101564d6851913c9014e173863680a31a041074015a3924c545194007800e37e400a81131c25001e02a800707fe3b6a003c05100aa005470980871c82001c06680f101ca03ac0008db91b16015c76f813507da022422884551db241ac76b808b0f0a1e247ff877300a602a415d92848117021c72080571dbe0054709813521c5022600a89431c25015e02a800700f2014402b4007813a36e406a80871c82))) (q (q (ReplayFast.packedGroup 6 0xc804405380062992028c0032099013e00188b2808f000c39e404580060352021c00306b101060018aaa807b000c504403b80062bc201cc00313d100de001897e806b000c4f0403380062752017c003140500b600189c2804f000c4d84023800622da010c0031419006e0018be08033000c4fd401780062eea008c0031445002605480038022003c00180090a3a0972001c003223e25c2001c01713ae000c0274017804e000c88f89c702d2263c11d92e506be00d43df89d30da242bc43f8f1f0d421a7400b89830a9a01f400c89b5062e273c328801a802f194c00b401b926215649f24017857a0a5443381f5062e3fea001c003097e447c00880090042005c017801b00a600040118f790aa5008e01182c70059006e317802f002e0084001835b097e447c008800900020e0401989830cba1a4c347803708062dcc04082330aa64124230801a806f00041be835b097e0044004913308d6223424b80851da2235c766403386c203fa017c017010d006e00d8e76805b281c1af89968047447c0558980802f274c004825d09da008400184bf002e18bc31a870b0e82008c8fe85df168e3afc1bc8edc8047002431787410e1618d42fe911f0dfa1b74417818c802f002425f82d9005a000c011835b0752000c00482e70dba197c0ed873104ba13b401086fd0e2a005c74e82e5025e0084004825d09da000c88f86fd1306010c1ae8e31183e39846f6899703f6015c2e14017a23e1544004873106b609748998417002e260c021835d1d7602ec4cb40178aa2197c39886fd006600f400b4023805a1cc4004825d09da0084001835b097e1bf4011911d06a600ec2a8812d0e4a0e7c01b8033007200bc899803d20e500be74e802f05c6020a01ed11f001244cc0d492ef082e4e8201ccfdf23fa1e8c77d40378042000c88f898300860d7475b8ae5078a2632019c665012900be75f83811cf9008e17380090bbe008c34f8e9d04663c5c1718714805b000c004825d09da00841ad84bf00221bf43a0802d0b7a1a14019876f130604bc01780c927ae2fb40fa83bf10b2028402389ea805f12fc008803713d628144e2802f096219344394037800600441af84ff132601dc4c6403380124f6a016c0090e820084001835b005a0d4c78e8069187900b600180090e8209742768021223e004437e876f13061974891869108ee084401689eb140a20044e28a5d008d00b6276835f0272264c03b898d0a324eb44c54021800600440228033005a18bc3438037141600840854037800600cc022802d0d161a1c37e911f00a219ec317801100120d6c12e84ed006e0d4c3b78983224600e44f58a05008e4eb42259153138a101c0ac881104b100e60018033008a00b434380090ede260c891868b0dfa447c028862f002209741af84ff132601dc4c6933300b500de00482e700661c42016c02d0067011488f873105ae4e6c88f8009008a1cc416b82b904ba004437e855100662ee44f3897d1332270430f823b007204bc50040338012447c02287311e023d8425f80330a121b842a88a3505ae1994001835b04ba004437e82e7025e3d9c01e803703c218d48fe8986807b002409684af008a1cc401986fd00060d6c88f82d705ce04bc7b3825d09da1b5421685510dc212fc78085091ec2199400881170376049426488110fee2104430803d053a259461c81f50e160714038805d00fd00f609682e70cca0c5c18186f1056e47f4301824f238e01bc83940378e62447c5078c4d275500ce88f930a8043279c50584b106c2260c891818b216a28042038157103e3f52001c4bf007600240088003223e00844f589e704ba13b436c84bf0e3a21fc78f8881101e25d401e855308a200cc75882c5057a260c4a280c9132636ec19f823b064e41fc3c980e680670044010800904ba000c88f89eb13ce25d415c803327b6264a019c4ed0db21c74443875110fe3c7c440880b101e220c3db833f04760c9c019838e80430044001911f12ea00f4004825d097e00844f28b47058e01044f384ed006e3ac2020c4bf000600445a3800904ba00f477684ed13cd008601e8a6a800701040108003097e00f44e88009168e02bc88f80371d620b1c4b840378012097488f8f011ec2154451a803680bb002407440578aa2025a010c9d70006447c01040418006447c020802113ad0106001911f00ad000e004825d007a12fc4e984ed28f2274c004873104ba13b4317803d097e00442a984510cb6000c16c800904ba447c37e8c19035214646dd91031b1e023c977400380221cc400484bf04ba00f44e984ed0aa6114488f86fd0422119c001845d046a01746dd80411b1d017632d800922ca0cf402e803d097e44d413581c102ae275c3ea832a80bb263c1d4803da23e0d9c01e8971046e02e201ec05d0e2e002401e833d22c900f64c7805d0012097402f88c50db21c7444187b71132221c3a8887f1e3e220440588130e9e447c19389d3096223f427690e700663f0401e838f01c2157a02fc011223e25d402e800904ba1b6438e888313ce13b41b88983057a221c3a888811016203c3db805f071e0d9c4c9803321e5017e88f801112ea0cfc1b3899280bb0dd44eb405b8a32262a023c519136500ee00482d8806f002490c8c18802300ec0088717005900ce0e581cd0d4e1a7426484c70dde00f41c480370066) (ReplayFast.packedGroup 5 0xec19e8069035601b2028c0c1002f005c5df8032802f0144012804b018e18a44e986c3002e4fdc088880b1306192c328853f27962d52025c06f006600ec02c854b0096015a02cc06f00b901069958032807700cc1b3806100b60222012c7bb0065006e00d85550092002c001401b839215540298025013a006a012c1c900a61914368802500ce00ec1af8e751efe0dc4443946b008100960e4855501390036012837106ce014c0068a70804b01641b88053004901661ba805906460024019845318150166322835b00b20dc430d83230022189c508400f8dc2011a000c00f000100963348024801b19a400640878cd2047a018c031000101b60368000800719a4001405580aa0002025c04b000100160028000803b0074000408591920002041c871000102063348afe80ff08c4000407d8316000203dd393000101de33492a680eb18c400040738c5a0002038c6690bd101163498000801f012c007400d8516003200bc05100e1003e02f814c8003274400b8523001e005c0288045000e01cc0b69383216a091c16b800080e700cc29a800a80d30cf419b400180ea000202dd0790065014e334804480a30d341a7897107860d3c019404383ba2f4a009c0130a9600e2019c033131e274c039835f068609bc034805b00a60974021837100ee14ec0284077848626fc166942b22c607d44de884f12a216f484989ba80a3271c02d8371131e274c03986d106be36bc021834304de01a4121805304ba1944a2781111106220430b85ed1006203c29a832900a202c403b80450cba05644e74077a6d64ea4773407380a60974037c54113ad01a6029853f04b9016e029825d0a82275c4c189d3131e0d7420f888310820d0c31386210c36016c4e680530086263c84989d10b7a176c4e78865042e271a02dc05304ba14fc4da405393a601bc02d898306e201dc4c7806f00a60d7c4b040538aaa01bc0238077131e0d0c02d898300863434039805304de01a203bc06f00b6260c2aa898f0686011c021870100ee01a41af826f13a201ce097807303e207fa03bc06f00b602e2037c54b0189016e2aa805b0342271c4c783430d86010c034862700ee188443089cd26823db2021c04300c3150403d404392e2263c02189d706be01845d6887f0a7e42bc4e040438086263c1a1806e80f7152c02d40798342016a03bc23f06c6194c38d4075845a027a039c65d0c66090c638821d021901c63688875110241bc954406f808e001a034c1230041014e28d89e4804b014c0124067869e0d0401d400380060292031c00301690126001804880bf000c069405d8006112202dc0031e11004e001801280af)) (q (ReplayFast.packedGroup 4 0x12001c00d0c060cd4899814b08d601340728f6117b6068c00a80531ec244cc235806b0dee000c0318c311fc601c400b819d018500360a581a3001e44a4006400f82963d84899846b00d6068c00a800f010a0cd400f400f82960b9c00780470dfe059a00ac14b226611ac0358f61188e014c00491d50a01003600c800d18160dd4507400d85ea00640108f61226611ac035804d0dee000c00a800d033a3f8c0408016802b005401590a3001100860f581d7001a0c3200cc2f5226611ac02680e51ec201ac00c937103da003c02a401980320dd41b38047003f0114537800880330c44015800f0105005e471817f1051004e01980170026007c01c4013802e004c00c825d0a1a00ec3dd80470a32154c03f802680331eec00b8035002e14d401c8013004200ec012801900e6008c4c190b500f601f40ab802f080e00a2011c013002e0d9c01e8535007212c401086d90aaa010401b804f0046194c1b082bd27ba220c44088870f7e203c3a8887b0a7e00b45e680bd02ae01a41c5804311fa0c64920929d09e23f02012c0170a6a00e4012853f0059009600b8041006e18942bc801300421b64207906108ae21fc4c18f97237e42d2009c0170a82004a00bc033265625c431480cb002e012c01280330e2e011c0638051270a260c329869702da) (q (ReplayFast.packedGroup 2 0x1c0cf800500122a743794009802228ba003c05f000600fc17b822b0642003c029800903e206548998065226e01ac03b80f3014d000e02f800d001e000c029825d000e012403c8067002a13b45a3818f1cfd0056294801a801f14047ca931502da1eec0308047010e1474180400d803a000e006800300ea) (ReplayFast.packedGroup 1 0x26017c005805f000e0074003805f00060bdc8998065000a0cd400080470061001600182f700be44dc0798321007e08ac899806b00ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30780 : (runProg 6 (evenMask 217) (s30780,get4 s30780 0) p30780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h78 h79 h90 h91 h96 h106 h111 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s30780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z952 91),(R (R Z4895 u78 78) u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1862 68),Z5843,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),(R Z7162 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3883,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1124,Z5252,Z1124,Z1124⟩,⟨Z2038,Z6238,Z2038,Z2038⟩,⟨Z2900,(R Z7488 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z418 65),Z4492,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1374 91),(R Z5584 u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6566 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u46 Z661 46),(R Z4767 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 Z1614 32),(R (R Z5754 u42 42) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6830,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5112 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),Z5974,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),Z7298,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z243,(R Z4018 u78 78),Z243,Z243⟩,⟨Z1160,(R (R (R Z5274 u42 42) u106 106) u124 124),Z1160,Z1160⟩,⟨Z2076,Z6306,Z2076,Z2076⟩,⟨(R u57 Z2921 57),Z7643,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4568 u42 42) u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R (R Z5671 u42 42) u106 106),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u46 Z2357 46),Z6654,(R u46 Z2357 46),(R u46 Z2357 46)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4839 u42 42) u78 78) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1700 65),(R (R (R Z5771 u42 42) u106 106) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6910,Z2623,Z2623⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5149 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1966,Z6054,Z1966,Z1966⟩,⟨Z2806,(R Z7361 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z303 u15 15),Z4134,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1190 32),Z5312,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2191,Z6374,Z2191,Z2191⟩,⟨Z2946,(R Z7681 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z566 4),Z4627,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1503 32),Z5692,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6740,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u79 Z752 79),(R (R Z4856 u78 78) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1770,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1770,Z1770⟩,⟨Z2668,Z7038,Z2668,Z2668⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,(R Z5184 u124 124),Z1098,Z1098⟩,⟨(R u111 Z2008 111),Z6150,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2844 117),Z7429,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4222,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R (R Z5544 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u111 Z2228 111),Z6470,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7768 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4698 u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1562 32),Z5720,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2485 111),Z6782,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3372⟩,⟨⟨Z871,(R Z4874 u78 78),Z871,Z871⟩,⟨(R u4 Z1825 4),Z5816,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2714 u124 124),Z7077,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,(R (R Z4901 u78 78) u124 124),Z966,Z966⟩,⟨(R u53 Z1874 53),Z5855,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),Z7197,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3977 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1128,(R (R Z5258 u42 42) u106 106),Z1128,Z1128⟩,⟨Z2053,Z6254,Z2053,Z2053⟩,⟨Z2904,(R Z7530 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z431 65),(R Z4504 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),Z5654,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2293 u124 124),Z6594,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3197⟩,⟨⟨(R u46 Z665 46),(R Z4783 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u32 Z1623 32),(R (R Z5759 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2576,Z6842,Z2576,Z2576⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3746,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z5129,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z1926 46),Z5990,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2762 53),(R Z7306 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z251,(R Z4031 u78 78),Z251,Z251⟩,⟨Z1172,(R Z5282 u124 124),Z1172,Z1172⟩,⟨Z2080,Z6322,Z2080,Z2080⟩,⟨(R u57 Z2929 57),Z7647,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1470,Z5676,Z1470,Z1470⟩,⟨(R u46 Z2364 46),(R Z6686 u64 64),(R u46 Z2364 46),(R u46 Z2364 46)⟩,(R u111 Z3254 111)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4843 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1724,(R (R Z5775 u42 42) u106 106),Z1724,Z1724⟩,⟨Z2639,Z6941,Z2639,Z2639⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1973,Z6074,Z1973,Z1973⟩,⟨(R u53 Z2810 53),(R Z7387 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z327 79),Z4166,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u32 Z1202 32),Z5525,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2212 u47 47),Z6406,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2977 121),Z7700,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4650,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1510,Z5704,Z1510,Z1510⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6746,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3319⟩,⟨⟨(R u32 Z774 32),(R (R (R Z4860 u42 42) u78 78) u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1788,(R Z5793 u124 124),Z1788,Z1788⟩,⟨Z2674,Z7057,Z2674,Z2674⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R Z5191 u124 124),Z1103,Z1103⟩,⟨Z2013,Z6170,Z2013,Z2013⟩,⟨Z2859,(R Z7443 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z367 68),Z4250,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1328 90),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2239,(R Z6490 u64 64),Z2239,Z2239⟩,⟨Z3072,Z7782,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z639 79),(R Z4722 u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u91 Z1592 91),Z5730,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u111 Z2489 111),Z6787,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3378⟩,⟨⟨(R Z890 u26 26),(R Z4881 u78 78),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1833 4),Z5823,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2718 u124 124),Z7108,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3721,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R (R Z5063 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1887 53),(R Z5867 u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2750 117),(R Z7247 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4002 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,Z5266,Z1137,Z1137⟩,⟨Z2061,Z6270,Z2061,Z2061⟩,⟨Z2908,Z7568,Z2908,Z2908⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4556 u42 42) u106 106),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5663 u42 42) u106 106),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u111 Z2332 111),Z6606,(R u111 Z2332 111),(R u111 Z2332 111)⟩,(R Z3207 u110 110)⟩,⟨⟨Z669,(R Z4817 u78 78),Z669,Z669⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5763 u42 42) u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2600,(R Z6855 u64 64),Z2600,Z2600⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z5135 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z6010,Z1937,Z1937⟩,⟨(R u117 Z2782 117),Z7338,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4040 u78 78) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1178,Z5290,Z1178,Z1178⟩,⟨(R u57 Z2095 57),(R Z6346 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z7655,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4585 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1481,Z5680,Z1481,Z1481⟩,⟨(R u111 Z2429 111),Z6719,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3292⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4847 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R Z1738 u42 42),(R (R Z5779 u42 42) u106 106),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2649,Z6976,Z2649,Z2649⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5162 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R Z6098 u64 64),Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z7405,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4177 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1221,Z5531,Z1221,Z1221⟩,⟨Z2219,Z6426,Z2219,Z2219⟩,⟨(R u57 Z3000 57),(R Z7726 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4672,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u90 Z1531 90),(R (R Z5709 u42 42) u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6767,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3339⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4864 u42 42) u78 78) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1808,Z5798,Z1808,Z1808⟩,⟨Z2679,Z7066,Z2679,Z2679⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,(R (R Z5225 u42 42) u106 106),Z1113,Z1113⟩,⟨Z2022,Z6186,Z2022,Z2022⟩,⟨(R Z2881 u64 64),Z7455,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4396,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1334 90),Z5557,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2250,Z6506,Z2250,Z2250⟩,⟨(R Z3077 u64 64),Z7803,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z653,(R (R (R Z4758 u42 42) u78 78) u106 106),Z653,Z653⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5740 u124 124),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2499,Z6798,Z2499,Z2499⟩,Z3385⟩,⟨⟨(R u90 Z908 90),(R Z4885 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1838 4),(R Z5829 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),(R Z7117 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z5071,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),Z5958,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),(R Z7292 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4009 u42 42) u78 78) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1154,(R (R Z5270 u42 42) u106 106),Z1154,Z1154⟩,⟨Z2068,(R Z6292 u64 64),Z2068,Z2068⟩,⟨(R u57 Z2914 57),Z7618,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4562 u42 42) u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1412 32),(R (R Z5667 u42 42) u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u46 Z2350 46),Z6630,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u79 Z732 79),(R (R Z4823 u78 78) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1680,(R (R Z5767 u42 42) u106 106),Z1680,Z1680⟩,⟨Z2609,(R Z6877 u64 64),Z2609,Z2609⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1030 53),Z5141,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1947,Z6034,Z1947,Z1947⟩,⟨(R u117 Z2786 117),Z7348,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4046 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,Z5302,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),(R Z7672 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4598,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1498 u89 89),Z5687,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u111 Z2433 111),Z6736,(R u111 Z2433 111),(R u111 Z2433 111)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u79 Z748 79),(R Z4852 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1762 u106 106),(R (R (R Z5783 u42 42) u106 106) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2662,(R Z7000 u64 64),Z2662,Z2662⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1077,Z5174,Z1077,Z1077⟩,⟨(R Z2001 u47 47),Z6122,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2834 117),Z7418,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4186,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1232 u96 96),(R Z5539 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2223,Z6456,Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z7753 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z605,(R Z4682 u124 124),Z605,Z605⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5714 u42 42) u106 106) u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2467 46),Z6774,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3353⟩,⟨⟨(R u65 Z843 65),(R Z4868 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z5806,Z1816,Z1816⟩,⟨Z2692,Z7072,Z2692,Z2692⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R (R Z5248 u42 42) u106 106),Z1118,Z1118⟩,⟨Z2032,Z6214,Z2032,Z2032⟩,⟨Z2893,Z7477,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z389 1),Z4414,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 (R Z1338 u89 89) 90),Z5568,(R u90 (R Z1338 u89 89) 90),(R u90 (R Z1338 u89 89) 90)⟩,⟨(R Z2264 u42 42),Z6538,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7817 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z657,(R Z4763 u78 78),Z657,Z657⟩,⟨(R u32 Z1608 32),(R Z5750 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6824,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3413⟩,⟨⟨Z940,(R (R Z4891 u78 78) u124 124),Z940,Z940⟩,⟨(R u68 Z1854 68),Z5838,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z7136 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z954 91),(R Z4896 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1863 68),Z5845,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),(R Z7166 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z175,Z3884,Z175,Z175⟩,⟨Z1125,Z5254,Z1125,Z1125⟩,⟨Z2040,Z6242,Z2040,Z2040⟩,⟨Z2901,Z7502,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z422 65),Z4496,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1375 91),(R Z5585 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2290 u106 106),(R Z6568 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u46 Z662 46),(R (R (R Z4774 u42 42) u78 78) u106 106),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u32 Z1617 32),(R (R Z5755 u42 42) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6833,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z5113,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z5978,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),Z7301,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z248,(R Z4023 u78 78),Z248,Z248⟩,⟨Z1161,(R (R Z5275 u42 42) u106 106),Z1161,Z1161⟩,⟨Z2077,Z6310,Z2077,Z2077⟩,⟨(R u57 Z2922 57),Z7644,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z523,(R (R Z4570 u42 42) u106 106),Z523,Z523⟩,⟨Z1447,Z5672,Z1447,Z1447⟩,⟨(R u46 Z2358 46),Z6666,(R u46 Z2358 46),(R u46 Z2358 46)⟩,(R u111 Z3243 111)⟩,⟨⟨(R u79 Z737 79),(R Z4840 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1703 65),(R (R Z5772 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z6916 u64 64),Z2634,Z2634⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3794,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5150 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1969,Z6058,Z1969,Z1969⟩,⟨(R u53 Z2807 53),Z7364,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4142,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1191 32),Z5521,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2198,Z6378,Z2198,Z2198⟩,⟨(R u57 Z2947 57),(R Z7687 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4634,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1504 32),(R Z5695 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2438 111),Z6741,(R u111 Z2438 111),(R u111 Z2438 111)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z758,(R Z4857 u78 78),Z758,Z758⟩,⟨Z1776,(R (R Z5788 u42 42) u106 106),Z1776,Z1776⟩,⟨Z2670,Z7048,Z2670,Z2670⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3859,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1099,Z5186,Z1099,Z1099⟩,⟨Z2010,Z6162,Z2010,Z2010⟩,⟨(R u117 Z2845 117),Z7432,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4226,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 Z1325 90),(R (R Z5545 u42 42) u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u111 Z2232 111),Z6473,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z3039 121),(R Z7775 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4704,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1568,Z5721,Z1568,Z1568⟩,⟨(R u111 Z2486 111),Z6783,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3373⟩,⟨⟨(R Z885 u26 26),(R Z4875 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1827 4),Z5819,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,Z7080,Z2715,Z2715⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R (R Z4902 u78 78) u124 124),Z970,Z970⟩,⟨(R u53 Z1879 53),Z5856,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R Z7201 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3978 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨Z2056,Z6258,Z2056,Z2056⟩,⟨Z2905,Z7533,Z2905,Z2905⟩⟩,⟨⟨(R Z436 u89 89),Z4520,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1385 91),Z5655,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6598 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3199⟩,⟨⟨Z666,(R Z4814 u78 78),Z666,Z666⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5760 u42 42) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2581,(R Z6847 u64 64),Z2581,Z2581⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z5130,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1928,Z5998,Z1928,Z1928⟩,⟨(R u53 Z2763 53),Z7332,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z254,(R Z4032 u78 78),Z254,Z254⟩,⟨Z1174,Z5283,Z1174,Z1174⟩,⟨Z2081,Z6326,Z2081,Z2081⟩,⟨(R u121 Z2930 121),Z7650,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1471,(R Z5677 u124 124),Z1471,Z1471⟩,⟨(R u46 Z2368 46),(R Z6710 u64 64),(R u46 Z2368 46),(R u46 Z2368 46)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4844 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R Z1734 u42 42),(R (R (R Z5776 u42 42) u106 106) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,(R Z6945 u64 64),Z2646,Z2646⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5155 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1974 u110 110),Z6078,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2817 53),(R Z7391 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z330,Z4170,Z330,Z330⟩,⟨Z1205,Z5528,Z1205,Z1205⟩,⟨(R Z2214 u47 47),Z6410,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z7704 u64 64),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4652,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1514 32),(R Z5706 u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6747 u64 64),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3327⟩,⟨⟨(R u32 Z777 32),(R (R (R Z4861 u42 42) u78 78) u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1789,Z5794,Z1789,Z1789⟩,⟨Z2675,Z7058,Z2675,Z2675⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,Z5192,Z1104,Z1104⟩,⟨(R u111 Z2014 111),Z6174,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2871,Z7444,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4382 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1329 90),(R (R Z5549 u42 42) u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2242,(R Z6492 u64 64),Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R Z7786 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4754 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u79 Z1593 79),Z5733,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 Z2490 111),Z6788,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3380⟩,⟨⟨(R u90 Z895 90),(R Z4882 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1834 4),(R Z5825 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z7109,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z5065,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),Z5871,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),(R Z7256 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4003 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,Z5267,Z1146,Z1146⟩,⟨Z2062,Z6274,Z2062,Z2062⟩,⟨Z2909,(R Z7577 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4558 u42 42) u106 106),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5664 u42 42) u106 106),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u111 Z2334 111),Z6610,(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u46 Z670 46),(R Z4818 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5764 u42 42) u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2602,(R Z6862 u64 64),Z2602,Z2602⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),Z5136,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1939 46),Z6022,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2783 117),(R Z7342 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4041 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1179,Z5294,Z1179,Z1179⟩,⟨(R u121 Z2121 121),(R Z6348 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),(R Z7659 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4586 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1487,Z5683,Z1487,Z1487⟩,⟨(R u111 Z2430 111),Z6732,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3293⟩,⟨⟨(R u79 Z745 79),(R Z4848 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1744,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1744,Z1744⟩,⟨Z2658,(R Z6981 u64 64),Z2658,Z2658⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3827,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),Z5168,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1981,Z6102,Z1981,Z1981⟩,⟨(R u53 Z2821 53),(R Z7410 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4178 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1224,(R (R Z5532 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u111 Z2220 111),Z6442,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3001 57),Z7736,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4674,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u90 Z1533 90),(R (R Z5710 u42 42) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u111 Z2448 111),Z6768,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3341⟩,⟨⟨Z811,(R (R (R (R Z4865 u42 42) u78 78) u106 106) u124 124),Z811,Z811⟩,⟨Z1813,(R Z5799 u124 124),Z1813,Z1813⟩,⟨Z2680,(R Z7067 u64 64),Z2680,Z2680⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,Z5228,Z1114,Z1114⟩,⟨(R u111 Z2023 111),Z6202,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2883 u64 64),Z7456,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4398,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 (R Z1335 u89 89) 90),Z5562,(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨Z2252,Z6514,Z2252,Z2252⟩,⟨(R Z3078 u64 64),Z7806,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z654,(R Z4759 u78 78),Z654,Z654⟩,⟨(R u91 Z1597 91),Z5742,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2500,Z6818,Z2500,Z2500⟩,Z3386⟩,⟨⟨Z913,(R (R Z4886 u78 78) u124 124),Z913,Z913⟩,⟨(R u68 Z1848 68),Z5830,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z7118,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z5072,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z5962,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z7295,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,(R (R (R Z4010 u42 42) u78 78) u106 106),Z225,Z225⟩,⟨Z1156,(R (R Z5271 u42 42) u106 106),Z1156,Z1156⟩,⟨Z2070,Z6294,Z2070,Z2070⟩,⟨(R u57 Z2917 57),Z7633,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4563 u42 42) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1413 32),(R (R Z5668 u42 42) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u46 Z2351 46),Z6634,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z733 79),(R Z4824 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1689 65),(R (R Z5768 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,(R Z6883 u64 64),Z2610,Z2610⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3783,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5145 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z6042,Z1954,Z1954⟩,⟨(R u117 Z2787 117),(R Z7352 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z281,(R Z4048 u78 78),Z281,Z281⟩,⟨Z1183,Z5306,Z1183,Z1183⟩,⟨(R u121 Z2128 121),Z6362,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),Z7673,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4622,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1499 u89 89),Z5688,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6737,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4853 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1763 u106 106),(R (R Z5784 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,Z7004,Z2665,Z2665⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3832,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1088,Z5176,Z1088,Z1088⟩,⟨(R Z2003 u47 47),Z6138,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2835 117),Z7424,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4198,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1233 u96 96),Z5540,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2224,Z6458,Z2224,Z2224⟩,⟨(R u57 Z3013 57),(R Z7758 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z607,Z4686,Z607,Z607⟩,⟨Z1553,(R (R Z5715 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u46 Z2469 46),Z6777,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3355⟩,⟨⟨(R u65 Z849 65),(R Z4870 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z5808 u124 124),Z1817,Z1817⟩,⟨Z2693,Z7073,Z2693,Z2693⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,Z5249,Z1119,Z1119⟩,⟨Z2033,Z6226,Z2033,Z2033⟩,⟨Z2894,(R Z7478 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z392 1),Z4472,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R Z1339 u89 89) 90),Z5570,(R u90 (R Z1339 u89 89) 90),(R u90 (R Z1339 u89 89) 90)⟩,⟨(R Z2266 u42 42),Z6542,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7825,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z658,(R Z4764 u78 78),Z658,Z658⟩,⟨(R u32 Z1609 32),(R Z5751 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6827,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3415⟩,⟨⟨(R Z941 u27 27),(R Z4892 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),Z5839,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),Z7139,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z958 91),(R Z4897 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),Z5849,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R Z7172 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3885,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1126,Z5256,Z1126,Z1126⟩,⟨Z2044,Z6246,Z2044,Z2044⟩,⟨Z2902,(R Z7511 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z424 65),(R Z4502 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1376 91),Z5586,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6570,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3158⟩,⟨⟨Z663,(R Z4780 u78 78),Z663,Z663⟩,⟨(R u32 Z1618 32),(R (R Z5756 u42 42) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z5114,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),Z5982,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),Z7302,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z249,(R Z4026 u78 78),Z249,Z249⟩,⟨Z1163,(R (R Z5276 u42 42) u106 106),Z1163,Z1163⟩,⟨Z2078,Z6314,Z2078,Z2078⟩,⟨(R u57 Z2927 57),Z7645,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4572 u42 42) u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1450,Z5673,Z1450,Z1450⟩,⟨(R u46 Z2362 46),(R Z6670 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4841 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1706,(R (R Z5773 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2635,Z6934,Z2635,Z2635⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3799,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5151 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1971 u110 110),Z6062,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2808 53),Z7365,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4150 u42 42) u106 106),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u32 Z1196 32),(R (R Z5522 u42 42) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2199,Z6394,Z2199,Z2199⟩,⟨(R u57 Z2948 57),Z7692,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4642,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1508,Z5697,Z1508,Z1508⟩,⟨(R u111 Z2439 111),Z6742,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3317⟩,⟨⟨(R u32 Z772 32),(R Z4858 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1782,Z5789,Z1782,Z1782⟩,⟨Z2671,Z7053,Z2671,Z2671⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,Z5188,Z1100,Z1100⟩,⟨(R u111 Z2011 111),(R Z6166 u64 64),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2847 117),(R Z7433 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4238,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u90 Z1326 90),(R (R Z5546 u42 42) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u111 Z2233 111),Z6486,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7780,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4714,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 Z1590 91),Z5723,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 Z2487 111),Z6784,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3375⟩,⟨⟨Z887,(R Z4879 u78 78),Z887,Z887⟩,⟨(R u4 Z1828 4),Z5821,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),(R Z7081 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z4903 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1883 53),(R Z5861 u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2747 117),Z7228,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3982 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,Z5264,Z1134,Z1134⟩,⟨Z2058,Z6262,Z2058,Z2058⟩,⟨Z2906,Z7537,Z2906,Z2906⟩⟩,⟨⟨Z440,Z4549,Z440,Z440⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5661,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2295,(R Z6600 u64 64),Z2295,Z2295⟩,(R Z3205 u110 110)⟩,⟨⟨(R u46 Z667 46),(R Z4815 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5761 u42 42) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2582,Z6850,Z2582,Z2582⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z5131,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u46 Z1933 46),Z6002,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2780 117),Z7333,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z264,(R Z4034 u78 78),Z264,Z264⟩,⟨Z1176,Z5288,Z1176,Z1176⟩,⟨Z2082,Z6330,Z2082,Z2082⟩,⟨(R u121 Z2931 121),(R Z7651 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,(R (R Z4582 u42 42) u106 106),Z546,Z546⟩,⟨Z1472,Z5678,Z1472,Z1472⟩,⟨(R u46 (R Z2374 u42 42) 46),Z6713,(R u46 (R Z2374 u42 42) 46),(R u46 (R Z2374 u42 42) 46)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u79 Z742 79),(R Z4845 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1735,(R (R Z5777 u42 42) u106 106),Z1735,Z1735⟩,⟨Z2647,(R Z6970 u64 64),Z2647,Z2647⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3808,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5156 u42 42) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1975 u110 110),Z6082,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2818 53),(R Z7397 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,Z4174,Z334,Z334⟩,⟨Z1212,(R Z5529 u124 124),Z1212,Z1212⟩,⟨(R Z2215 u47 47),Z6414,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z7717 u64 64),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4656,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1515 32),Z5707,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6749,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3331⟩,⟨⟨(R u32 Z778 32),(R (R (R Z4862 u42 42) u78 78) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1799,Z5796,Z1799,Z1799⟩,⟨Z2677,Z7062,Z2677,Z2677⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,Z5223,Z1105,Z1105⟩,⟨(R u111 Z2018 111),Z6178,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2878,Z7448,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z372 68),Z4390,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1330 90),(R (R Z5550 u42 42) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2248,Z6494,Z2248,Z2248⟩,⟨(R Z3074 u64 64),(R Z7790 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4756 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1594,Z5734,Z1594,Z1594⟩,⟨Z2497,Z6791,Z2497,Z2497⟩,Z3382⟩,⟨⟨(R u90 Z899 90),(R Z4883 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1836 4),Z5826,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z7113,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z5066,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z5895,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),(R Z7264 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4006 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R (R Z5268 u42 42) u106 106),Z1151,Z1151⟩,⟨Z2065,Z6286,Z2065,Z2065⟩,⟨Z2910,(R Z7596 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4559 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5665 u42 42) u106 106),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u111 Z2336 111),Z6622,(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u46 Z671 46),(R Z4819 u78 78),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1659,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1659,Z1659⟩,⟨Z2607,Z6869,Z2607,Z2607⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z5137,Z1023,Z1023⟩,⟨(R u46 Z1942 46),(R Z6026 u64 64),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2784 117),Z7343,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z277,(R Z4042 u78 78),Z277,Z277⟩,⟨Z1180,(R Z5295 u124 124),Z1180,Z1180⟩,⟨(R u121 Z2123 121),Z6350,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),(R Z7666 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4587 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1495 u89 89),Z5685,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6733,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3298⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R (R Z4849 u42 42) u78 78) u106 106),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R Z1760 u106 106),(R (R Z5781 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,Z6986,Z2660,Z2660⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1070,(R Z5169 u124 124),Z1070,Z1070⟩,⟨Z1984,Z6106,Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z7411,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4179 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),Z5535,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2221 111),Z6450,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3002 57),(R Z7740 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4676,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1535,(R (R Z5712 u42 42) u106 106),Z1535,Z1535⟩,⟨Z2454,Z6769,Z2454,Z2454⟩,Z3351⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4866 u42 42) u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z5801,Z1814,Z1814⟩,⟨Z2681,Z7070,Z2681,Z2681⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,Z5231,Z1116,Z1116⟩,⟨Z2026,Z6206,Z2026,Z2026⟩,⟨(R Z2885 u64 64),(R Z7460 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4406,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 (R Z1336 u89 89) 90),(R Z5563 u124 124),(R u90 (R Z1336 u89 89) 90),(R u90 (R Z1336 u89 89) 90)⟩,⟨Z2259,Z6526,Z2259,Z2259⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7807 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z655,(R Z4760 u78 78),Z655,Z655⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5746,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R Z2506 u110 110),Z6819,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3390⟩,⟨⟨Z917,(R Z4887 u78 78),Z917,Z917⟩,⟨(R u68 Z1851 68),(R Z5835 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z7128,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R (R Z5105 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z5966,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),Z7296,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,(R (R (R Z4012 u42 42) u78 78) u106 106),Z228,Z228⟩,⟨Z1157,(R (R Z5272 u42 42) u106 106),Z1157,Z1157⟩,⟨Z2072,Z6298,Z2072,Z2072⟩,⟨(R u57 Z2918 57),Z7638,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4564 u42 42) u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R Z1418 u26 26) u27 27),(R (R (R Z5669 u42 42) u106 106) u124 124),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u46 Z2352 46),Z6646,(R u46 Z2352 46),(R u46 Z2352 46)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u79 Z734 79),(R Z4825 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1694 65),(R (R Z5769 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6886,Z2611,Z2611⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1033 53),Z5146,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨(R u117 Z2788 117),Z7353,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z291,Z4122,Z291,Z291⟩,⟨(R u32 Z1184 32),Z5308,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2131 u106 106),Z6366,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2942 121),(R Z7677 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4625,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1500,Z5689,Z1500,Z1500⟩,⟨(R u111 Z2435 111),Z6738,(R u111 Z2435 111),(R u111 Z2435 111)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4854 u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1764 u106 106),(R (R Z5785 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R Z7008 u64 64),Z2666,Z2666⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3837,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1093,Z5177,Z1093,Z1093⟩,⟨(R u111 Z2005 111),Z6142,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2836 117),Z7425,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4214 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1234 u96 96),(R (R Z5542 u42 42) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2225,Z6462,Z2225,Z2225⟩,⟨(R u121 Z3036 121),Z7761,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z609,Z4691,Z609,Z609⟩,⟨(R u32 Z1555 32),(R (R Z5716 u42 42) u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2472,(R Z6778 u64 64),Z2472,Z2472⟩,Z3357⟩,⟨⟨(R Z859 u89 89),(R Z4871 u78 78),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1818,Z5812,Z1818,Z1818⟩,⟨Z2699,Z7075,Z2699,Z2699⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1122,Z5250,Z1122,Z1122⟩,⟨Z2035,(R Z6232 u64 64),Z2035,Z2035⟩,⟨Z2895,Z7481,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4474 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1372 91),Z5571,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2267,Z6546,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7835,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4765 u78 78) u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u32 Z1611 32),Z5752,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3417⟩,⟨⟨(R Z942 u27 27),(R Z4893 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1859 68),Z5841,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z7140,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z961 91),(R Z4900 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,(R Z5854 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2743 117),Z7191,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3886,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1127,Z5257,Z1127,Z1127⟩,⟨Z2052,Z6250,Z2052,Z2052⟩,⟨Z2903,Z7513,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z428 65),(R Z4503 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1377 91),(R (R Z5653 u42 42) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6578,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3180 u64 64)⟩,⟨⟨Z664,(R (R Z4781 u78 78) u124 124),Z664,Z664⟩,⟨(R u32 Z1620 32),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2560,Z6839,Z2560,Z2560⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R Z5128 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z7305,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z250,(R Z4028 u78 78),Z250,Z250⟩,⟨Z1165,Z5277,Z1165,Z1165⟩,⟨Z2079,Z6318,Z2079,Z2079⟩,⟨(R u57 Z2928 57),Z7646,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4574 u42 42) u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1469,Z5674,Z1469,Z1469⟩,⟨(R u46 Z2363 46),Z6682,(R u46 Z2363 46),(R u46 Z2363 46)⟩,(R u111 Z3247 111)⟩,⟨⟨(R u79 Z739 79),(R Z4842 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1712,(R (R Z5774 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2636,Z6940,Z2636,Z2636⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5153 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1972 u110 110),Z6070,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2809 53),(R Z7369 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4162,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u32 Z1197 32),Z5524,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2210 u47 47),Z6402,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2951 57),(R Z7696 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4644,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,Z5701,Z1509,Z1509⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6743,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3318⟩,⟨⟨Z773,(R (R (R Z4859 u42 42) u78 78) u106 106),Z773,Z773⟩,⟨Z1787,Z5792,Z1787,Z1787⟩,⟨Z2673,Z7056,Z2673,Z2673⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1102,Z5189,Z1102,Z1102⟩,⟨(R u111 Z2012 111),(R Z6168 u64 64),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2848 117),Z7439,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4240,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1327 90),(R (R Z5547 u42 42) u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u111 Z2234 111),(R Z6489 u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7781 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4718,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5728,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u111 Z2488 111),Z6786,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3376⟩,⟨⟨(R Z888 u26 26),(R (R Z4880 u78 78) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1831 4),Z5822,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2717 u124 124),Z7095,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z5061,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R Z5866 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R Z7237 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3984 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z5265 u124 124),Z1135,Z1135⟩,⟨Z2059,Z6266,Z2059,Z2059⟩,⟨Z2907,(R Z7538 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z462 u42 42),Z4551,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5662,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2321 u47 47),Z6602,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3206⟩,⟨⟨(R u46 Z668 46),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5762 u42 42) u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2597,Z6851,Z2597,Z2597⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z5134,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u46 Z1935 46),Z6006,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2781 117),Z7334,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z270,(R (R Z4038 u78 78) u124 124),Z270,Z270⟩,⟨Z1177,(R Z5289 u124 124),Z1177,Z1177⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z7654,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4584 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,Z5679,Z1473,Z1473⟩,⟨(R u111 Z2428 111),Z6716,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3259⟩,⟨⟨(R u79 Z743 79),(R (R Z4846 u78 78) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u42 42),(R (R Z5778 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2648,Z6972,Z2648,Z2648⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z5158,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1976 u110 110),Z6094,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2819 53),Z7402,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4175,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1218,Z5530,Z1218,Z1218⟩,⟨(R u111 Z2216 111),Z6418,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z2999,(R Z7722 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z587 68),Z4670,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1516 32),(R (R Z5708 u42 42) u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6764,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3337⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4863 u42 42) u78 78) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1803,Z5797,Z1803,Z1803⟩,⟨Z2678,Z7063,Z2678,Z2678⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1110,Z5224,Z1110,Z1110⟩,⟨(R u111 Z2021 111),Z6182,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2880 u64 64),(R Z7452 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4394,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1331 90),Z5551,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2249,Z6502,Z2249,Z2249⟩,⟨(R Z3075 u64 64),(R Z7796 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4757 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u79 Z1595 79),Z5737,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2498,(R Z6792 u64 64),Z2498,Z2498⟩,Z3384⟩,⟨⟨(R u90 Z901 90),(R Z4884 u78 78),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1837 4),Z5827,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z7116,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5070 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z5954,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z7282 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),(R Z4007 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,(R (R Z5269 u42 42) u106 106),Z1153,Z1153⟩,⟨Z2066,(R Z6290 u64 64),Z2066,Z2066⟩,⟨Z2911,(R Z7604 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z493,(R (R Z4561 u42 42) u106 106),Z493,Z493⟩,⟨Z1394,(R (R Z5666 u42 42) u106 106),Z1394,Z1394⟩,⟨(R Z2346 u110 110),(R Z6626 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3211⟩,⟨⟨(R u46 Z672 46),(R Z4822 u78 78),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u1 Z1663 1),(R (R Z5766 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z6873 u64 64),Z2608,Z2608⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5138 u42 42) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u46 Z1944 46),Z6030,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u117 Z2785 117),Z7344,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4043 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1181,Z5297,Z1181,Z1181⟩,⟨(R u121 Z2125 121),Z6354,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z7668,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4588 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1496 u89 89),Z5686,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u111 Z2432 111),Z6734,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3304⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4850 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1761,(R (R Z5782 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2661,(R Z6991 u64 64),Z2661,Z2661⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,Z5170,Z1076,Z1076⟩,⟨(R Z1998 u47 47),Z6110,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2833 117),Z7417,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4182,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1230 u96 96),Z5538,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2222 111),Z6454,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3010 57),(R Z7747 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,Z4678,Z599,Z599⟩,⟨(R u90 Z1544 90),(R (R Z5713 u42 42) u106 106),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u46 Z2465 46),Z6773,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3352⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4867 u42 42) u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R Z5804 u124 124),Z1815,Z1815⟩,⟨Z2689,Z7071,Z2689,Z2689⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,(R Z5232 u124 124),Z1117,Z1117⟩,⟨Z2030,Z6210,Z2030,Z2030⟩,⟨Z2890,(R Z7473 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z387,(R Z4410 u124 124),Z387,Z387⟩,⟨(R u90 (R Z1337 u89 89) 90),Z5564,(R u90 (R Z1337 u89 89) 90),(R u90 (R Z1337 u89 89) 90)⟩,⟨Z2261,(R Z6530 u64 64),Z2261,Z2261⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7810,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4761 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u32 Z1607 32),Z5749,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2507,Z6820,Z2507,Z2507⟩,Z3412⟩,⟨⟨(R Z938 u27 27),(R Z4888 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),Z5837,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z7131,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z5108,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1911 117),Z5970,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2757 53),Z7297,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z242,(R Z4016 u78 78),Z242,Z242⟩,⟨Z1158,(R (R Z5273 u42 42) u106 106),Z1158,Z1158⟩,⟨Z2073,Z6302,Z2073,Z2073⟩,⟨(R u57 Z2920 57),(R Z7642 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4566 u42 42) u106 106),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R (R Z5670 u42 42) u106 106),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u46 Z2356 46),(R Z6650 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4838 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u65 Z1698 65),(R (R Z5770 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6889,Z2613,Z2613⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5148 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,Z6050,Z1963,Z1963⟩,⟨(R u117 Z2789 117),Z7356,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4124,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1186,Z5309,Z1186,Z1186⟩,⟨Z2189,Z6370,Z2189,Z2189⟩,⟨(R u121 (R Z2945 u89 89) 121),Z7680,(R u121 (R Z2945 u89 89) 121),(R u121 (R Z2945 u89 89) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4626,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1502 32),(R Z5690 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6739,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4855 u78 78),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1765,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1765,Z1765⟩,⟨Z2667,Z7022,Z2667,Z2667⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1097,Z5182,Z1097,Z1097⟩,⟨Z2007,Z6146,Z2007,Z2007⟩,⟨(R u117 Z2843 117),Z7428,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4220,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R (R Z5543 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u111 Z2226 111),Z6466,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3037 121),(R Z7762 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z619,Z4694,Z619,Z619⟩,⟨(R u32 Z1557 32),Z5719,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6781,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3359⟩,⟨⟨Z864,(R (R Z4873 u78 78) u124 124),Z864,Z864⟩,⟨(R u4 Z1822 4),(R Z5815 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2713 u124 124),Z7076,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1123,Z5251,Z1123,Z1123⟩,⟨Z2036,Z6234,Z2036,Z2036⟩,⟨Z2899,(R Z7482 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4475 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),Z5576,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2268 u42 42),Z6562,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7836 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z660,(R Z4766 u78 78),Z660,Z660⟩,⟨(R u32 Z1612 32),(R (R Z5753 u42 42) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6829,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3418⟩,⟨⟨(R u91 Z948 91),(R Z4894 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1860 68),Z5842,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z7144 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30780 ok30780)
