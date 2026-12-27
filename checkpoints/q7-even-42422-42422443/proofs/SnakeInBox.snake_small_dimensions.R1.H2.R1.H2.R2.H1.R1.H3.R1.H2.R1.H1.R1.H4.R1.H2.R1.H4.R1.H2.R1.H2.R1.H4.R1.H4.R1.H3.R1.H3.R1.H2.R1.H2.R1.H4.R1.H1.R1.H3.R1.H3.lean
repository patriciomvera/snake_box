import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s34345 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522863) (lf 972874287273410608) (lf 90117)) (node (lf 88521290481808) (lf 117656670568534) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161600707) (lf 963869282344288308) (lf 14161600707) (lf 14161600707)) (node (lf 108807751456828358694338600) (lf 1022420481854636088) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646737) (lf 3424613) (lf 8560118003799113007142) (lf 1646737)) (node (lf 12550758539) (lf 9150368773764572102686) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784527) (lf 1026938369496236108) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 828750301762093068) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 86870479208478) (lf 1153035866970128452) (lf 5570207763)) (node (lf 12550824083) (lf 1035923578652311596) (lf 12550824083) (lf 12550824083)) (node (lf 16443285653) (lf 1144040757645852762) (lf 16443285653) (lf 16443285653)) (node (lf 2023655) (lf 8560145012202737745934) (lf 2023655) (lf 2023655))) (node (node (lf 12550660251) (lf 1026919680147488820) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 810743597954924590) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 846759199962005526) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195139) (lf 972865490509299734) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3350935) (lf 882809991307231294) (lf 1204359)) (node (lf 8412526037914533249156) (lf 9060712538) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 98964368916532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 1130525564877914172) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3482023) (lf 7969840213335401267248) (lf 11476885643)) (node (lf 34637770743823) (lf 9150422816960100646942) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439662223) (lf 1117019159478976588) (lf 122609439662223) (lf 122609439662223)) (node (lf 974931) (lf 1153022669072302092) (lf 974931) (lf 974931))) (node (node (lf 1243022085866012676) (lf 117656670355500) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101716973740197) (lf 102260621656108) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1117019159747559526) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238713) (lf 828750302298963988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12684894357) (lf 102263507599418) (lf 12684894357) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 95665833738286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 23623090264) (lf 124805711134758) (lf 23623090264) (lf 23623090264)) (node (lf 3260685) (lf 8191201127926667378710) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1613957) (lf 3293511) (lf 999913477223727184) (lf 1613957)) (node (lf 15503581351) (lf 1144040758250029158) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 927843785336537146) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1022431477910601798) (lf 1958059) (lf 1958059))) (node (node (lf 113811198713999) (lf 3391869) (lf 7010609525898806263864) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 927828392979054622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965261) (lf 1144027563506221134) (lf 7583965261) (lf 7583965261)) (node (lf 2056371) (lf 8559964868217642598414) (lf 2056371) (lf 2056371))) (node (node (lf 10671546515) (lf 837765197128482862) (lf 10671546515) (lf 10671546515)) (node (lf 12819308711) (lf 113255738097708) (lf 12819308711) (lf 12819308711)) (node (lf 5973401673) (lf 1022435872064864268) (lf 5973401673) (lf 5973401673)) (node (lf 2089211) (lf 1153018271562596372) (lf 2089211) (lf 2089211))) (node (node (lf 34636696838159) (lf 117656670355532) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341791) (lf 1116988373153300526) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132933) (lf 1022413883442593828) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211543) (lf 936836693758705690) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598033) (lf 3277145) (lf 8560118002699601379364) (lf 598033)) (node (lf 15637749927) (lf 86866519228446) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 1035930177198932026) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 140754334498910) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 783713205641134110) (lf 8191246184813662093372) (lf 5436219409)) (node (lf 97318457376912) (lf 1035914783230836766) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 117656066408534) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 140748226936846) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780629) (lf 1116988374160179246) (lf 10805780629) (lf 10805780629)) (node (lf 1107986675349635222) (lf 125351842578476) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12765696388194831515674) (lf 124805308383252) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358953151) (lf 1153040261795479572) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 87421577519247) (lf 113258758094926) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 9150422829054728552500) (lf 17114325167) (lf 17114325167)) (node (lf 135805324288167) (lf 1022431475763118118) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309861) (lf 1153043560733065242) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 846777895753318456) (lf 155659)) (node (lf 11476967587) (lf 117656804884566) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 963869284625989684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899593) (lf 855787289937690684) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793767374980) (lf 3211625) (lf 1153035864956862502) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 7600869293167915466782) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364581849158054887438) (lf 117656066375756) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722499121) (lf 936836692819181580) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 1144001175697211422) (lf 1153035867104346182) (lf 12013707411)) (node (lf 29140480991253) (lf 837768490630152236) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 136347764326490) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 1153035863346249742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102815008776331) (lf 1116991672560844852) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665754) (lf 7600896323561772761134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 1022435872735952918) (lf 69825364418591) (lf 69825364418591)) (node (lf 3514795) (lf 1153012774138593302) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3522881) (lf 140750240350270) (lf 1597579)) (node (lf 56628003282983) (lf 125353251962980) (lf 56628003282983) (lf 56628003282983)) (node (lf 118211393151171) (lf 1144013269855338548) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 140754334220348) (lf 811083) (lf 811083))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 7674701315354766327856) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 963857187447865374) (lf 97318524510375) (lf 97318524510375)) (node (lf 8191291231262545068174) (lf 139646433361996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 679987) (lf 7674701295563557027852) (lf 679987) (lf 679987))) (node (node (lf 12147925139) (lf 125353251864620) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 1116994970222805036) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1144050653250650224) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956054201) (lf 936836693356052500) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1548449) (lf 1035930177937129530) (lf 1548449) (lf 1548449)) (node (lf 8389107771) (lf 8412643134799017001006) (lf 8389107771) (lf 8389107771)) (node (lf 827491) (lf 124807187529788) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 1153025968278323222) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3359055) (lf 140751985180760) (lf 319495)) (node (lf 3288670247) (lf 9060712560) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 8486466146488078221370) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 999913473130086480) (lf 2056363) (lf 2056363))) (node (node (lf 113811198828687) (lf 3506557) (lf 1153025970560024632) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 963857189192777758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027440328) (lf 9150621001731984375886) (lf 14027440328) (lf 14027440328)) (node (lf 9224480056518695862450) (lf 7674539167076483022862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7895918115861830975622) (lf 927837189810274350) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16577405095) (lf 1026938369496236076) (lf 16577405095) (lf 16577405095)) (node (lf 12691900403601495359512) (lf 1022401787338113038) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436586065756220) (lf 1153022669609173012) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10551960982613777399830) (lf 8926396492) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 1035923579323858990) (lf 8523341855) (lf 8523341855)) (node (lf 128108474179749) (lf 1022424878559035428) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 6936768489915630878746) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760605869320014184452) (lf 3440987) (lf 8560136017098110894116) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 1026907583170314270) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 1144016568390123578) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 7674485122781442850828) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940559) (lf 86870344695838) (lf 1153035866433257532) (lf 14026940559)) (node (lf 97318457376912) (lf 1116979577060458526) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564352149) (lf 9150621006130030886998) (lf 14564352149) (lf 14564352149)) (node (lf 8121147479) (lf 7674593210272011567118) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942553) (lf 1144009971790233646) (lf 14563942553) (lf 14563942553)) (node (lf 3825639465) (lf 126451354222636) (lf 3825639465) (lf 3825639465)) (node (lf 6376087631) (lf 1022418280415428628) (lf 6376087631) (lf 6376087631)) (node (lf 140203773386943) (lf 6493947550754970746902) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606218076303) (lf 113258624057422) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228358201) (lf 963869282075770932) (lf 4228358201) (lf 4228358201)) (node (lf 9076870068535266394310) (lf 846773493613166640) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 846766900637040676) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3277113) (lf 1044936279357980728) (lf 548883)) (node (lf 55528894341157) (lf 126452763508826) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 1116991671688183860) (lf 15369543875) (lf 15369543875)) (node (lf 1049465172316979368) (lf 936852083230507068) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812062219) (lf 3391851) (lf 7231952435987167510576) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 810734802667208734) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609573945543) (lf 136347495645260) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488510795824) (lf 7674584201973245181964) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 102263507337260) (lf 1153049061244076102) (lf 14161207443)) (node (lf 33538661720085) (lf 1026919677798285356) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 9371981942711529554020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956299993) (lf 1153049057485979662) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12684894363) (lf 1144013270459334708) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559987) (lf 837765195719196718) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699579551) (lf 1022408385213284378) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211529) (lf 7674638250666331865110) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 1044942876427747396) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 1144039658604183652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7896134315035445444742) (lf 1035930175722324026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 140754334236734) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3408249) (lf 7674737344151785357360) (lf 1171471)) (node (lf 97318524477583) (lf 1116979577060163614) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 963883575995449422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007251) (lf 1153049057351761932) (lf 2007251) (lf 2007251))) (node (node (lf 1482901) (lf 7516553223) (lf 1482901) (lf 1482901)) (node (lf 9002857885867424759972) (lf 117653516156972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 138001326563388) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 6936714443421567451156) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 846764701211852940) (lf 102263641997370) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094074925) (lf 9371873826633658515502) (lf 4094074925) (lf 4094074925)) (node (lf 1876195) (lf 124808529707088) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 8191291199919214952470) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1368199) (lf 3490127) (lf 6789194542823244169252) (lf 1368199)) (node (lf 3825541157) (lf 1144050653720461432) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 9371909862027747311674) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 140752723771472) (lf 7584194661) (lf 7584194661))) (node (node (lf 7600842271574581174406) (lf 3408255) (lf 1153043562746331192) (lf 7600842271574581174406)) (node (lf 3288719401) (lf 1035914782559649822) (lf 3288719401) (lf 3288719401)) (node (lf 114912791167120) (lf 113258020077646) (lf 114912791167120) (lf 114912791167120)) (node (lf 8121131061) (lf 792721504877281294) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893719) (lf 95666572050478) (lf 5972893719) (lf 5972893719)) (node (lf 12013854871) (lf 1144031961552699436) (lf 12013854871) (lf 12013854871)) (node (lf 136903762043081) (lf 1022421578547707918) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975227967) (lf 8191201126827155750932) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 105014166282395) (lf 9060712524) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216607263) (lf 95665834033198) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003056068993060733092) (lf 1044959919126413348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277083) (lf 7010609509406131847194) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384583) (lf 3318163) (lf 1153025969217847332) (lf 1384583)) (node (lf 1400875) (lf 86869740453918) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 113255738097740) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 7674512144379207122956) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 963857190602063902) (lf 1153049060572987452) (lf 11879587985)) (node (lf 1482931) (lf 9372062969021915398174) (lf 1482931) (lf 1482931)) (node (lf 1777861) (lf 117656066588758) (lf 1777861) (lf 1777861)) (node (lf 17114800375) (lf 7674638246268285353998) (lf 17114800375) (lf 17114800375))) (node (node (lf 50029859659787) (lf 927840488210939956) (lf 50029859659787) (lf 50029859659787)) (node (lf 12416622761) (lf 8322416684) (lf 12416622761) (lf 12416622761)) (node (lf 8523604055) (lf 1130511268542185492) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 747685509140365334) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122608365592719) (lf 113258758373454) (lf 122608365592719) (lf 122608365592719)) (node (lf 1441185969646010416) (lf 1116991671688069172) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1908841) (lf 936845486160740400) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 828753601639153702) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 972880884343177276) (lf 1204357)) (node (lf 125906229436579) (lf 7516930055) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883331) (lf 9150620987438333214772) (lf 56630687883331) (lf 56630687883331)) (node (lf 909421) (lf 1022435875286089788) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3375473) (lf 7010609521500759752752) (lf 13624254603)) (node (lf 26941189349391) (lf 7896044219945569435678) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439695047) (lf 1117018059967332428) (lf 122609439695047) (lf 122609439695047)) (node (lf 958563) (lf 7674638245168773726220) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 5100634119) (lf 1153049061915164752) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1144013269854748716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 1144039658134405220) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956283625) (lf 1153006176934510612) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12684845197) (lf 927843786745823290) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029098) (lf 927837185985052718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139652943757470) (lf 1022431474957811738) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326217) (lf 1153022669743390742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 565253) (lf 3162439) (lf 999907979665588294) (lf 565253)) (node (lf 15503532199) (lf 1117019160351539302) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 1144016568389828666) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 1022439174357893188) (lf 1941675) (lf 1941675))) (node (node (lf 81605370651179753903570950) (lf 3539321) (lf 1153035865627951152) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 927828390697353246) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434573) (lf 963883578277150798) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 720658413281001486) (lf 2023635) (lf 2023635))) (node (node (lf 10256777027746147745798) (lf 9060712492) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424645268) (lf 7516815404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 846753702403866636) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 1153011674492731412) (lf 1024123) (lf 1024123))) (node (node (lf 52228882915351) (lf 102263642095674) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107381) (lf 963865986091106350) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 138004279853160) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1153049058022850582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598023) (lf 3424599) (lf 1153018272636338212) (lf 598023)) (node (lf 7046897705) (lf 139647037456508) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 102262903619642) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 140752723837016) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473615) (lf 3539327) (lf 7674728343549600366652) (lf 3288473615)) (node (lf 62125695672337) (lf 1144001175227154462) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586579) (lf 1026938369496268886) (lf 6107586579) (lf 6107586579)) (node (lf 16712114405) (lf 936836692953399310) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893333) (lf 95666438012974) (lf 10268893333) (lf 10268893333)) (node (lf 16577257623) (lf 136347495645228) (lf 16577257623) (lf 16577257623)) (node (lf 1117012018962432152) (lf 1022431474152505358) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902398014) (lf 8191246162823429537812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122606352326807) (lf 139647037456460) (lf 122606352326807) (lf 122606352326807)) (node (lf 105015911243935) (lf 837768491838160948) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563847118798918) (lf 846767996055027750) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178789) (lf 7674701303260138422298) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384581) (lf 3473761) (lf 6789194543922755797030) (lf 1384581)) (node (lf 11745452195) (lf 7895990176750040891422) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386380) (lf 1117005965339246668) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735087) (lf 1153003977374351372) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 1026907585385365534) (lf 1153035866567475262) (lf 1204243)) (node (lf 1532083) (lf 927837185984806956) (lf 1532083) (lf 1532083)) (node (lf 14564237461) (lf 125351842578522) (lf 14564237461) (lf 14564237461)) (node (lf 17114783975) (lf 7674692289463813898254) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404224882845061103626) (lf 98964972716084) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622809) (lf 6862999539014284247086) (lf 16711622809) (lf 16711622809)) (node (lf 8523603999) (lf 1022439171136667668) (lf 8523603999) (lf 8523603999)) (node (lf 17249059064) (lf 855771900197453846) (lf 17249059064) (lf 17249059064))) (node (node (lf 8191210140627843072142) (lf 117656804606038) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175925887434800) (lf 8486430114392524308532) (lf 175925887434800) (lf 175925887434800)) (node (lf 66528037642343) (lf 140749300326448) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 846773497706807344) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 999895885037682736) (lf 90119)) (node (lf 1335331) (lf 117656804786262) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 8412679166894570913844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751488355205353373736) (lf 1022424879901212728) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1384601) (lf 3457381) (lf 1153024869840420902) (lf 1384601)) (node (lf 26941055131661) (lf 783713204902936606) (lf 26941055131661) (lf 26941055131661)) (node (lf 43435743043599) (lf 1035945568885194828) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718415) (lf 846764700271607820) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 1116979577932939294) (lf 1153040265016705092) (lf 1812127763)) (node (lf 1482805) (lf 1116988373152940076) (lf 1482805) (lf 1482805)) (node (lf 1098997070428668052) (lf 136347495825498) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023639) (lf 1153025967741452302) (lf 2023639) (lf 2023639))) (node (node (lf 12550627475) (lf 1035926879268028468) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 9150395804158429397038) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909873183) (lf 1022424877619511318) (lf 52232909873183) (lf 52232909873183)) (node (lf 3260675) (lf 999887088273571862) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3375425) (lf 891817190561988670) (lf 1335431)) (node (lf 1026919682161262724) (lf 139646903238746) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768226848774) (lf 1144013269855240244) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007727) (lf 1044938474623098940) (lf 1007727) (lf 1007727))) (node (node (lf 13624369291) (lf 3506545) (lf 8191201142220318539824) (lf 13624369291)) (node (lf 34637770711055) (lf 837756400431480862) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 126452159529036) (lf 131405532684431) (lf 131405532684431)) (node (lf 974899) (lf 7674692288364302270476) (lf 974899) (lf 974899))) (node (node (lf 1243022086067363844) (lf 117656804573228) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101716973740181) (lf 1026922976333217836) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 9372063008604333998182) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641107641) (lf 846764700808478740) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319061) (lf 102263641817146) (lf 1319061) (lf 1319061)) (node (lf 1548349) (lf 1144009971320061998) (lf 1548349) (lf 1548349)) (node (lf 23623090256) (lf 124806382223408) (lf 23623090256) (lf 23623090256)) (node (lf 3293453) (lf 1153024868766679062) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1044949473497514064) (lf 1105927)) (node (lf 8486285992611741450374) (lf 8322416645) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 927843786141843514) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 1022435875957178438) (lf 1859787) (lf 1859787))) (node (node (lf 96217938911371) (lf 3416479) (lf 7674692312553558081592) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 9371873817837565493278) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965257) (lf 8486529207877977800782) (lf 7583965257) (lf 7583965257)) (node (lf 1859795) (lf 1153003977508569102) (lf 1859795) (lf 1859795))) (node (node (lf 118208171532435) (lf 837765197262700590) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819308695) (lf 1026933971449659436) (lf 12819308695) (lf 12819308695)) (node (lf 8120901719) (lf 1022439170599796748) (lf 8120901719) (lf 8120901719)) (node (lf 2056379) (lf 7010591491709087449108) (lf 2056379) (lf 2056379))) (node (node (lf 52228882882575) (lf 117656804573260) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341883) (lf 95665833852974) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132901) (lf 1022418281489170468) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227927) (lf 999887088542007322) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335897) (lf 3342681) (lf 7010609514903689986084) (lf 335897)) (node (lf 11879653541) (lf 927828389891768350) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 9371981919621785370682) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 140753059471464) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 810734803271188510) (lf 1153030368875036732) (lf 9731956877)) (node (lf 11879694504) (lf 9150620975343705309214) (lf 11879694504) (lf 11879694504)) (node (lf 14430134419) (lf 1144031961552732246) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 7674584203072756809742) (lf 2007221) (lf 2007221))) (node (node (lf 12416393365) (lf 95665833492485) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287171734) (lf 1117018059967332396) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584825607806998102042) (lf 1022407285298987028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358887647) (lf 1153043560330412052) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105014032031895) (lf 1026933973664432206) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325151) (lf 837768495059386420) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 1022439172344627238) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326245) (lf 1153049058291286042) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 855785095008075832) (lf 286731)) (node (lf 12013838499) (lf 1144031962022789206) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 9371909858729212428340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 882808887701962812) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1138699) (lf 3309929) (lf 1153040263003439142) (lf 1138699)) (node (lf 33538393350157) (lf 7896017198347805163550) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465358) (lf 1144031961552699468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 972865489838211084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 1144001175831429150) (lf 8191327255104513048646) (lf 14161191059)) (node (lf 33538930286629) (lf 98961147199532) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 1144050653250650202) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 8191327224318187470862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 837756402512576650) (lf 1116991671687872519) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550600218) (lf 7896044228741662457902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364353055) (lf 1022439171270885398) (lf 69825364353055) (lf 69825364353055)) (node (lf 3547567) (lf 6789194535126662774806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3547567) (lf 891820489096872004) (lf 1335443)) (node (lf 56628003266595) (lf 1117018060839911524) (lf 56628003266595) (lf 56628003266595)) (node (lf 127007486173379) (lf 927843783054819386) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 1022424880303865918) (lf 811051) (lf 811051))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 1153025970023153712) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 86867459014686) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781587041621250719886) (lf 136347764326476) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111830139851395718072385586) (lf 1153025967607234572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220755) (lf 125353386082348) (lf 1220755) (lf 1220755)) (node (lf 134702591025317) (lf 102262903357484) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 139646433460336) (lf 135804653068487) (lf 135804653068487)) (node (lf 136904835801273) (lf 999887088139354132) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220749) (lf 102262098051077) (lf 1220749) (lf 1220749)) (node (lf 33539064504365) (lf 8486430111093989425198) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 124807321747518) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 7674737329858134196246) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3408207) (lf 1044957170078908510) (lf 581639)) (node (lf 3825541159) (lf 139646903238768) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 963872582355566650) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 1022439175163199568) (lf 1663147) (lf 1663147))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 7674728341350577111096) (lf 6420178585566483398790)) (node (lf 1450033) (lf 9150548917749667250206) (lf 1450033) (lf 1450033)) (node (lf 114912791167120) (lf 1035941172315209806) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007157) (lf 8559982882616152113166) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 963865986695086126) (lf 1253401) (lf 1253401)) (node (lf 16577405079) (lf 1035945568885194796) (lf 16577405079) (lf 16577405079)) (node (lf 14564384969) (lf 124805308334094) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065690684) (lf 7010609506107596963860) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10551960982613777399822) (lf 9060614220) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576082975) (lf 1035923580129165358) (lf 34638576082975) (lf 34638576082975)) (node (lf 130307497435301) (lf 936838889090973732) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162395) (lf 7010555466210603302938) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1106053) (lf 3473755) (lf 1153024869706203172) (lf 1106053)) (node (lf 15637815465) (lf 1035914782559272990) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 1116994970491748410) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 1152999579327774732) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715085) (lf 86870478913566) (lf 8191327249606954909756) (lf 10805715085)) (node (lf 11879645328) (lf 86869741010974) (lf 11879645328) (lf 11879645328)) (node (lf 1728709) (lf 1035945570361720918) (lf 1728709) (lf 1728709)) (node (lf 8523800679) (lf 1153012773601722382) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 837768495663366196) (lf 14564139161) (lf 14564139161)) (node (lf 3825639449) (lf 126452159529004) (lf 3825639449) (lf 3825639449)) (node (lf 8523604059) (lf 846758100450377748) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106334) (lf 7674539171474529533974) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122608365592731) (lf 113258758275150) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228358193) (lf 98962086920244) (lf 4228358193) (lf 4228358193)) (node (lf 9076870068535266394278) (lf 1022420481317765168) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 936838893184614436) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548899) (lf 3309881) (lf 140749837697080) (lf 548899)) (node (lf 88253503491431971867082756) (lf 126452897726554) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 98964368736308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 1022431477239513148) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9597722763) (lf 3457387) (lf 7674674293757002055728) (lf 9597722763)) (node (lf 1433647) (lf 9371756724247253647390) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 8322236492) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488242360368) (lf 1153011673955860492) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013756563) (lf 102263641554988) (lf 8191327260602071187536) (lf 12013756563)) (node (lf 64325524299797) (lf 98963563118636) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038389123694614) (lf 1144039658134306916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956299961) (lf 720658413683654676) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1319067) (lf 102263507484730) (lf 1319067) (lf 1319067)) (node (lf 105016045559963) (lf 9150422825756193669166) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699514015) (lf 846761398985261082) (lf 140202699514015) (lf 140202699514015)) (node (lf 3227913) (lf 7969786155846221561878) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3260741) (lf 140750643003460) (lf 106501)) (node (lf 10847144907794660253702) (lf 1144039658738401380) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486430125394151096454) (lf 102262098198586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 1022425980218163268) (lf 1941731) (lf 1941731))) (node (node (lf 25840603766799) (lf 3424633) (lf 1153030368069730352) (lf 25840603766799)) (node (lf 105015240155279) (lf 86869740716062) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 8412679181188222074958) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 720657313769357326) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 9060614188) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 6040420396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 1022398488668962828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9187586568371679461560) (lf 7010501419716539875348) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302559) (lf 1116994971095728186) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 963865983809404974) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 124809066578008) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 1153035863883120662) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3539279) (lf 6936768495413189017636) (lf 1630343)) (node (lf 7046766629) (lf 1144050653250650119) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 1035930175722438714) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 140754334384208) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842271574514024582) (lf 3441023) (lf 7674701321951836094524) (lf 7600842271574514024582)) (node (lf 7583703087) (lf 86868935524382) (lf 7583703087) (lf 7583703087)) (node (lf 14027391120) (lf 1144027563506401358) (lf 14027391120) (lf 14027391120)) (node (lf 8389566565) (lf 846764700405825550) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 1026916381478387758) (lf 3825410069) (lf 3825410069)) (node (lf 12819161239) (lf 125351037190188) (lf 12819161239) (lf 12819161239)) (node (lf 136903762043033) (lf 1022424877082640398) (lf 136903762043033) (lf 136903762043033)) (node (lf 69826438225983) (lf 8560136008302017871892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 122606352326811) (lf 139646433067013) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325103) (lf 1144009971320356910) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 140752723410980) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408159) (lf 7674692296060883664922) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646727) (lf 3375457) (lf 1153035864822644772) (lf 1646727)) (node (lf 3154485291) (lf 1144001175226777630) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 1026933971449659468) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 1153002877862707212) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027071633) (lf 963857190736281630) (lf 1153029269497610302) (lf 14027071633)) (node (lf 12550840499) (lf 1144001175227432990) (lf 12550840499) (lf 12550840499)) (node (lf 2007257) (lf 1144031961552912470) (lf 2007257) (lf 2007257)) (node (lf 16712130791) (lf 1153018271159943182) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 927840488345157684) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 139646433361964) (lf 12416622745) (lf 12416622745)) (node (lf 6376054815) (lf 1022425976996937748) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 792721505414152214) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7010483411371519295630) (lf 1144027563976278094) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 175926021685304) (lf 98964368621620) (lf 175926021685304) (lf 175926021685304)) (node (lf 62129454243941) (lf 1022431476434206768) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440941) (lf 1044926383753330726) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 999902482107449404) (lf 1335429)) (node (lf 125906229469349) (lf 9060614234) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 1035926878664048692) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 1130522266342981692) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3408241) (lf 7231970450385677025328) (lf 10403045515)) (node (lf 34637904994343) (lf 837756398149779486) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 125352647884876) (lf 113813078204559) (lf 113813078204559)) (node (lf 958547) (lf 8560081960708442816524) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 9060319276) (lf 1153043564893814872) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 102259682132012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 1117019159479058534) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956283609) (lf 738678309751390228) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269901) (lf 927843786880041018) (lf 1269901) (lf 1269901)) (node (lf 9224227824150620029082) (lf 963865983540887598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943691934) (lf 1044959918455324698) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178765) (lf 7305757412386998288406) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155205) (lf 3211591) (lf 1044943975939375174) (lf 1155205)) (node (lf 11745419427) (lf 126452763689062) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 7896134307331279798330) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 1044959921273897028) (lf 1958115) (lf 1958115))) (node (node (lf 81605370723237347941498886) (lf 3187075) (lf 1153040263674527792) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 8486430102297896402974) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 9371909873022863589454) (lf 5436465225) (lf 5436465225)) (node (lf 2023603) (lf 6493929531958414721038) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044749778950) (lf 139646903238700) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819308723) (lf 136347495530540) (lf 12819308723) (lf 12819308723)) (node (lf 9076798002144061472918) (lf 1022420478901846028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 6789194534027151147028) (lf 1040507) (lf 1040507))) (node (node (lf 34636696870927) (lf 1144016568860000314) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685099188) (lf 9371909855430677545006) (lf 12685099188) (lf 12685099188)) (node (lf 57731139018789) (lf 17181728928) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 792721505682587674) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204805) (lf 3473751) (lf 7010591500505180471332) (lf 204805)) (node (lf 11342766245) (lf 783713199668428830) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1144016568389943354) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 140754334449752) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957263) (lf 9060614149) (lf 1153029269363392572) (lf 5435957263)) (node (lf 7583703081) (lf 8486529181489698734110) (lf 7583703081) (lf 7583703081)) (node (lf 1761491) (lf 1035945568885227606) (lf 1761491) (lf 1761491)) (node (lf 2040053) (lf 972865489972428814) (lf 2040053) (lf 2040053))) (node (node (lf 10805780631) (lf 95666572230702) (lf 10805780631) (lf 10805780631)) (node (lf 855785096216887446) (lf 8322236460) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696389844703002698) (lf 1022439170734014478) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544365527102) (lf 1153030366190682132) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014166282383) (lf 963883578881130574) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866543) (lf 7600896326860307644468) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 1022424878693253158) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 8560145018799807512602) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646725) (lf 3490145) (lf 6936768496512700645414) (lf 1646725)) (node (lf 12550791339) (lf 783713202621235230) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 113258019799116) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 720660612170072076) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 1035914784640122910) (lf 1153040264614051902) (lf 1543675923)) (node (lf 1466531) (lf 963865983540641836) (lf 1466531) (lf 1466531)) (node (lf 16443449493) (lf 1144039658134208602) (lf 16443449493) (lf 16443449493)) (node (lf 17114783959) (lf 8560136005003482988558) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404368998033136959498) (lf 98965106933812) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614280873) (lf 7600869301964008489006) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232909938767) (lf 1044959918052671508) (lf 52232909938767) (lf 52232909938767)) (node (lf 2105598) (lf 882793497961725974) (lf 2105598) (lf 2105598))) (node (node (lf 8191210140077751713934) (lf 1026938371710943318) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4765294659) (lf 927840486801653812) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 140752723509296) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408175) (lf 855780696961564720) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 1044931881311469616) (lf 155655)) (node (lf 2617548835) (lf 1117010364258517078) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 963869283820683316) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 936849884207251512) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1646745) (lf 3424615) (lf 1153025969352065062) (lf 1646745)) (node (lf 24741897609229) (lf 9371729702649489375262) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104501263) (lf 117655261069388) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 855771899526365196) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 86870345089054) (lf 1153049061109858372) (lf 10134659219)) (node (lf 33538661834789) (lf 95665833492524) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 8322416730) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1153029266276384782) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 1035926879402246196) (lf 12550627467) (lf 12550627467)) (node (lf 34638576050203) (lf 810743598760230958) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 1022425977131155478) (lf 69825364451359) (lf 69825364451359)) (node (lf 3416479) (lf 1044923084547358742) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3408193) (lf 936853186835775550) (lf 1597575)) (node (lf 1026919682362613892) (lf 139647037456474) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98531217821735768159698950) (lf 1116991671956865076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909387) (lf 1044959920737026108) (lf 909387) (lf 909387))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 8560136023695180660784) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 9371783745845017919518) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606491791) (lf 1144040757645852748) (lf 131406606491791) (lf 131406606491791)) (node (lf 811091) (lf 8560136003903971360780) (lf 811091) (lf 811091))) (node (node (lf 10268876947) (lf 8926216236) (lf 10268876947) (lf 10268876947)) (node (lf 103915996995749) (lf 1035930175722176556) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631495) (lf 1144040757646032998) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956185305) (lf 855771900063236116) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684894349) (lf 1026922978548154426) (lf 12684894349) (lf 12684894349)) (node (lf 4094124085) (lf 7896134300734210031662) (lf 4094124085) (lf 4094124085)) (node (lf 193520355442768) (lf 124806919094328) (lf 193520355442768) (lf 193520355442768)) (node (lf 3326221) (lf 7674701301061115166742) (lf 3326221) (lf 3326221)))) (node (node (node (lf 122887) (lf 3391821) (lf 140751448309840) (lf 122887)) (node (lf 1384489) (lf 8926494832) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 9371873833230728282170) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 1022439174492110918) (lf 1859755) (lf 1859755))) (node (node (lf 113810124955787) (lf 3441021) (lf 8560136028093227171896) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 963857187716382750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965201) (lf 9150611994532729618510) (lf 7583965201) (lf 7583965201)) (node (lf 1859763) (lf 720660612304289806) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 95666437718062) (lf 14429642899) (lf 14429642899)) (node (lf 16577454265) (lf 113258019799084) (lf 16577454265) (lf 16577454265)) (node (lf 5973401625) (lf 140752723214348) (lf 5973401625) (lf 5973401625)) (node (lf 1711436586065756268) (lf 7674674278363839266836) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 52231030431767) (lf 125353251864652) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228243487) (lf 1144009971320176686) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644037) (lf 846766896543399972) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277079) (lf 1044923084815794202) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598041) (lf 3359067) (lf 7674692301558441803812) (lf 598041)) (node (lf 12416524453) (lf 963857187447603230) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1116994970223247418) (lf 1663051) (lf 1663051)) (node (lf 1941732) (lf 720654015100207116) (lf 1941732) (lf 1941732))) (node (node (lf 10805715087) (lf 810734803405406238) (lf 8191291220809935880252) (lf 10805715087)) (node (lf 97318457376912) (lf 1035914784036143134) (lf 97318457376912) (lf 97318457376912)) (node (lf 1777875) (lf 9371972927815693402198) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 1153011674090078222) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877013) (lf 95666438111278) (lf 14563877013) (lf 14563877013)) (node (lf 1107989973884518550) (lf 125352647884844) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1826911) (lf 1022408384810631188) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 1153049057888632852) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606218076311) (lf 1035941172919189582) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200551768223) (lf 9371783757939645825076) (lf 140200551768223) (lf 140200551768223)) (node (lf 131407143297191) (lf 1044959919260631078) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 792723705108496420) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 882806692772347960) (lf 548875)) (node (lf 8338730055520019054755) (lf 1144031962157006934) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 1026919677798596660) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425608) (lf 1022424880169648188) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1006739467) (lf 3342697) (lf 1153049059096592422) (lf 1006739467)) (node (lf 33538124849165) (lf 810734801861902366) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644899552838074382) (lf 126450683035724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992464) (lf 1044923083876270092) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 95666437472300) (lf 1153040265150922822) (lf 10403111059)) (node (lf 33538930286613) (lf 927840484519739436) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641372183) (lf 139646433460314) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466033208) (lf 1153040261392826382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805797013) (lf 98964972994612) (lf 10805797013) (lf 10805797013)) (node (lf 94905178115550791936065562) (lf 837765194242801710) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699579599) (lf 140754333909014) (lf 140202699579599) (lf 140202699579599)) (node (lf 3383707) (lf 6936768487716607623190) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3178821) (lf 936856485370658884) (lf 1597587)) (node (lf 10846892702916925472774) (lf 1117018059967332359) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023044291) (lf 963872580610654266) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 936853182742134846) (lf 614443) (lf 614443))) (node (node (lf 9887797121270329483268) (lf 3252619) (lf 7674728336952530599984) (lf 9887797121270329483268)) (node (lf 97318524510351) (lf 1035914782559535134) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297806) (lf 1144050653250650188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023669) (lf 1153035863212032012) (lf 2023669) (lf 2023669))) (node (node (lf 12147925139) (lf 126452763508780) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 1144016568389681196) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 1144050653250683000) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812360920) (lf 1044923084413141012) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1548437) (lf 102263507779642) (lf 1548437) (lf 1548437)) (node (lf 68723570860085) (lf 927837188266770478) (lf 68723570860085) (lf 68723570860085)) (node (lf 811075) (lf 124807724400708) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 8191246163922941165590) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1171591) (lf 3440975) (lf 140752387833950) (lf 1171591)) (node (lf 7046766631) (lf 139647037456496) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 9150548933142830039098) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023323630321834) (lf 1044959922079203408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600770206283894702214) (lf 3359103) (lf 8560226100085774745656) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 963857189998084126) (lf 3288719405) (lf 3288719405)) (node (lf 114912791167120) (lf 9371981930616901648462) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389599349) (lf 1153006176531857422) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 963865986829303854) (lf 1677910037) (lf 1677910037)) (node (lf 12819259559) (lf 117655261069356) (lf 12819259559) (lf 12819259559)) (node (lf 16711885015) (lf 846754801915494414) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675347516) (lf 7231970434992514236436) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88521357615255) (lf 136348368306252) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705583) (lf 9371981913024715604014) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705543946405) (lf 1022431475628900388) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195163) (lf 1153018271965249562) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1187975) (lf 3490139) (lf 7674701308757696561188) (lf 1187975)) (node (lf 15637881001) (lf 86868935147550) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 1144016568390221882) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 720657313635139596) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456909) (lf 927828393583034398) (lf 1153040264479834172) (lf 11879456909)) (node (lf 1466419) (lf 1144001175227334686) (lf 1466419) (lf 1466419)) (node (lf 1728661) (lf 9371981935014948159574) (lf 1728661) (lf 1728661)) (node (lf 8523800663) (lf 6936768483318561112078) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 98964972601396) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 1144040757645852716) (lf 8120639541) (lf 8120639541)) (node (lf 6376087583) (lf 1022420479438716948) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099734106302) (lf 8559982887014198624278) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606218043535) (lf 1117005966212005966) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228325425) (lf 1026919677798481972) (lf 4228325425) (lf 4228325425)) (node (lf 9076843046387410583718) (lf 1130506872374657072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309863) (lf 1044925284241702948) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 855787294031331388) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 7516930053) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1144013269855060020) (lf 1630279) (lf 1630279)) (node (lf 1117020816129196200) (lf 1130517868296405052) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10403029131) (lf 3506539) (lf 8560118009296671146032) (lf 10403029131)) (node (lf 26941189349415) (lf 837756397210255390) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609573945487) (lf 139646433181772) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312604388730732592) (lf 7674593209172499939340) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161240211) (lf 5100634117) (lf 1153040265822011472) (lf 14161240211)) (node (lf 64324987297813) (lf 1116991671687872556) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110882003) (lf 1117018060235931748) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905775456473) (lf 1153003977911222292) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12684845205) (lf 102259682131975) (lf 12684845205) (lf 12684845205)) (node (lf 103916399648923) (lf 837765196524503086) (lf 103916399648923) (lf 103916399648923)) (node (lf 139652943757518) (lf 1022424877887946778) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260681) (lf 1153018271696814102) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3293509) (lf 936857584882286662) (lf 172037)) (node (lf 10847144907794593103878) (lf 126452763590758) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 1116994970222952506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 1022431477776384068) (lf 2056429) (lf 2056429))) (node (node (lf 43433863667727) (lf 3449251) (lf 8191291214212866113584) (lf 43433863667727)) (node (lf 131404458762415) (lf 1144001175227039774) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523156041) (lf 8486466157483194499150) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056439) (lf 8191020979543525720078) (lf 2056439) (lf 2056439))) (node (node (lf 10256524826167014998022) (lf 136348368306220) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9002839869819446395028) (lf 125351037075500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 124805308317708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 7674584206371291693076) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 17044242358287) (lf 1116994971229945914) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107757) (lf 8486466139891008454702) (lf 8389107757) (lf 8389107757)) (node (lf 1859779) (lf 124809469231198) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 1153040261929697302) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204807) (lf 3244369) (lf 7674638258362913259556) (lf 204807)) (node (lf 3825606697) (lf 1144050653854679160) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 102262098313274) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 1022439175700070488) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3473791) (lf 8560145037491505184828) (lf 1187857)) (node (lf 3288703017) (lf 1116979577060278302) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 1117005965608026190) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 855771899660582926) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 1035923580733145134) (lf 5972893717) (lf 5972893717)) (node (lf 16577454247) (lf 126450683035692) (lf 16577454247) (lf 16577454247)) (node (lf 16711885001) (lf 1022425976594284558) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529118) (lf 1153024868632461332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521357582479) (lf 139646903238732) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325087) (lf 1116988373421981742) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 140754334023716) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8560136011600552755226) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187973) (lf 3408225) (lf 1153040262869221412) (lf 1187973)) (node (lf 3959791659) (lf 6862972508620426952734) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 1035941170838618188) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 720658413146783756) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027202705) (lf 86870344810526) (lf 1153030369009254462) (lf 14027202705)) (node (lf 12148170915) (lf 810743593928343596) (lf 12148170915) (lf 12148170915)) (node (lf 1777813) (lf 9372062999808240975958) (lf 1777813) (lf 1777813)) (node (lf 16712130775) (lf 7674674275065304383502) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738707987) (lf 963869285229969460) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622837) (lf 1144050653250650156) (lf 16711622837) (lf 16711622837)) (node (lf 8523604047) (lf 936830092997951508) (lf 8523604047) (lf 8523604047)) (node (lf 17249059064) (lf 828750302433181718) (lf 17249059064) (lf 17249059064))) (node (node (lf 8191075032088930599054) (lf 1144027564110495822) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926021685296) (lf 1144013269854945332) (lf 175926021685296) (lf 175926021685296)) (node (lf 66527500755045) (lf 936845487771353136) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457325) (lf 140748629737510) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1044938478381236284) (lf 1597573)) (node (lf 810740302977712260) (lf 136348368306266) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98530627489893313900199942) (lf 9371981916323250487348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 999902478013808700) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3441009) (lf 7305757426680649449520) (lf 11476787339)) (node (lf 26941189316623) (lf 8486340030305348829214) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439694991) (lf 1144039658134208588) (lf 122609439694991) (lf 122609439694991)) (node (lf 958515) (lf 1153018271025725452) (lf 958515) (lf 958515))) (node (node (lf 1243006692703223812) (lf 113258623778860) (lf 1153049062452035672) (lf 1243006692703223812)) (node (lf 93091568025198314593222676) (lf 927843783054671916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881943) (lf 126452159610982) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956283577) (lf 747685509006147604) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1548443) (lf 963872583764852794) (lf 1548443) (lf 1548443)) (node (lf 9224227824150619963546) (lf 95665028431918) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376071249) (lf 140754333941786) (lf 6376071249) (lf 6376071249)) (node (lf 3195149) (lf 7674692293861860409366) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3227975) (lf 140750777221190) (lf 1220741)) (node (lf 127005338427555) (lf 126452897906790) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 927843783860142138) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 140752723673156) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723245044590043142) (lf 3219847) (lf 1153043562209460272) (lf 81605370723245044590043142)) (node (lf 131404458745999) (lf 927828392173748254) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965263) (lf 113257214591054) (lf 7583965263) (lf 7583965263)) (node (lf 2056419) (lf 7674521152677973508110) (lf 2056419) (lf 2056419))) (node (node (lf 10256777031044682629126) (lf 810743599364210734) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416606375) (lf 8322121772) (lf 12416606375) (lf 12416606375)) (node (lf 9076798001593970114710) (lf 1022424876948422668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 6936768486617095995412) (lf 1007707) (lf 1007707))) (node (node (lf 52228882915343) (lf 1144016568994218042) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564735) (lf 1035923578652672046) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 17181925536) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 846764701211131930) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204817) (lf 3178841) (lf 7674674287159932289060) (lf 204817)) (node (lf 11879653543) (lf 810734797835304990) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1035930176393625658) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 1044959923018727518) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 86870344433694) (lf 7674737350748855124028) (lf 3288473613)) (node (lf 7583703057) (lf 9150611968144450551838) (lf 7583703057) (lf 7583703057)) (node (lf 1728707) (lf 117655261102166) (lf 1728707) (lf 1728707)) (node (lf 16712114357) (lf 999887087736700942) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393367) (lf 1116988374025961518) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287270054) (lf 139646433181740) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12765696389844703002650) (lf 140752723230734) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 115457101795695841518534718) (lf 8191291198819703324692) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122606352326799) (lf 963883579015348302) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551866527) (lf 837768492777685044) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777095) (lf 1022425978204897318) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227941) (lf 1153025968546758682) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253521) (lf 3514795) (lf 8560081975002093977638) (lf 1253521)) (node (lf 11745452171) (lf 8486285987109820284958) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784583) (lf 1144027563506122828) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 1153006176397639692) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 1035914784774340638) (lf 1153043563148984382) (lf 1812111379)) (node (lf 1466515) (lf 95663551791148) (lf 1466515) (lf 1466515)) (node (lf 2007237) (lf 126451354222682) (lf 2007237) (lf 2007237)) (node (lf 2089207) (lf 1153024868229808142) (lf 2089207) (lf 2089207))) (node (node (lf 10671579283) (lf 1026919680013271092) (lf 10671579283) (lf 10671579283)) (node (lf 136901614280857) (lf 810743596478529582) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364451415) (lf 140754333892628) (lf 69825364451415) (lf 69825364451415)) (node (lf 2105592) (lf 891800697216483350) (lf 2105592) (lf 2105592))) (node (node (lf 10805829785) (lf 1035945570965700694) (lf 10805829785) (lf 10805829785)) (node (lf 13356277955) (lf 9150512901047276126260) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 140754334122032) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457327) (lf 882802294725836848) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548871) (lf 3375413) (lf 140749300826160) (lf 548871)) (node (lf 11208532131) (lf 117656670666838) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 9150548929844295155764) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835915977) (lf 1022431476971077688) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1646761) (lf 3457383) (lf 1153030367398641702) (lf 1646761)) (node (lf 33538393350181) (lf 6862999530218191224862) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 1117010363385823308) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 882793497290637324) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 86870479306782) (lf 8191291226307494019142) (lf 10403094675)) (node (lf 33538661834773) (lf 1144009971319816236) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232775721031) (lf 139646433362010) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 1153030365788028942) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 102815008776339) (lf 98964972896308) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665770) (lf 837765193303277614) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418639) (lf 1022431474689376278) (lf 69825364418639) (lf 69825364418639)) (node (lf 3482023) (lf 140748227002390) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3473729) (lf 1044939577892864062) (lf 1204363)) (node (lf 1368103) (lf 1035953267547095140) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 9372062981116543303732) (lf 118211393167559) (lf 118211393167559)) (node (lf 909355) (lf 140752723607612) (lf 909355) (lf 909355))) (node (node (lf 9887652990688889487364) (lf 3359091) (lf 1153024870511509552) (lf 9887652990688889487364)) (node (lf 91277957943850287122169870) (lf 927828389892030494) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297862) (lf 8322416716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 1153024868095590412) (lf 811059) (lf 811059))) (node (node (lf 99516071190675) (lf 9060433964) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 102262098051116) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631447) (lf 136347764326512) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956185273) (lf 882793497827508244) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319053) (lf 1035930177802911802) (lf 1319053) (lf 1319053)) (node (lf 4094124077) (lf 927837186790375470) (lf 4094124077) (lf 4094124077)) (node (lf 23623041104) (lf 103364831240252) (lf 23623041104) (lf 23623041104)) (node (lf 3162383) (lf 8560145016600784257046) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3457357) (lf 1044953871544025176) (lf 188423)) (node (lf 2751782949) (lf 8322416647) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 963872580879171642) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 1022435876628267088) (lf 2056395) (lf 2056395))) (node (node (lf 113811198697611) (lf 3473789) (lf 1153024871048380472) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 8486466131094915432478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901283135817486237712) (lf 1035941171509903438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 6493947546356924235790) (lf 1728691) (lf 1728691))) (node (node (lf 14429708439) (lf 927837189676056622) (lf 14429708439) (lf 14429708439)) (node (lf 12416508055) (lf 117653784674348) (lf 12416508055) (lf 12416508055)) (node (lf 8120901657) (lf 140754333827084) (lf 8120901657) (lf 8120901657)) (node (lf 14020088513050675347516) (lf 8560117993903508357140) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 52231030431759) (lf 126452763508812) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341871) (lf 1026916380069101614) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 1022420480512458788) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293463) (lf 140748227035162) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598057) (lf 3391835) (lf 8191201135623248773156) (lf 598057)) (node (lf 15637749925) (lf 86867458752542) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 102262903799866) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 6493893502061884063756) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 837756401169678366) (lf 8560226102284798001212) (lf 11879456911)) (node (lf 11879694480) (lf 9371981904228622581790) (lf 11879694480) (lf 11879694480)) (node (lf 14564352197) (lf 1035945569556414550) (lf 14564352197) (lf 14564352197)) (node (lf 8121147495) (lf 7305658328797149446158) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 95666572329006) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 1144039658134208556) (lf 1515577) (lf 1515577)) (node (lf 6376087639) (lf 1022413882368851988) (lf 6376087639) (lf 6376087639)) (node (lf 141304358756543) (lf 720660612841160726) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014032031887) (lf 1035941173053407310) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196232862) (lf 927840484519936052) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805189808295) (lf 140754334040102) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 828752502127525924) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3178809) (lf 936849888300892216) (lf 286739)) (node (lf 1351717) (lf 125353251864666) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 98963563429940) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1117020816129425576) (lf 891816086956720188) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1812045835) (lf 3359083) (lf 6936804530807277813808) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 9150395795362336374814) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300559) (lf 7516930124) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 140748226920460) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 95666571690028) (lf 1153043563685855302) (lf 12013723795)) (node (lf 31339638464533) (lf 98962086723628) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1035953266943115364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956300009) (lf 1153043559927758862) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10805797005) (lf 1144013270325116980) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124557991190806554) (lf 8486340039101441851438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976598687) (lf 124805308432410) (lf 122609976598687) (lf 122609976598687)) (node (lf 3178761) (lf 7010555464011580047382) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3195205) (lf 999906880153960516) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 125353252061284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 102260621803578) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 1022431477373730878) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 79174300680324) (lf 3375481) (lf 1153029268558086192) (lf 79174300680324)) (node (lf 105015240155303) (lf 86868935409694) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125265038) (lf 139646433460300) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007267) (lf 1153043559793541132) (lf 2007267) (lf 2007267))) (node (node (lf 12147957909) (lf 8926396460) (lf 12147957909) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 113254932774956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 15235022971) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812360888) (lf 140748226986004) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1548429) (lf 102262098051079) (lf 1548429) (lf 1548429)) (node (lf 68723570860077) (lf 927837189072076846) (lf 68723570860077) (lf 68723570860077)) (node (lf 811043) (lf 124807858618438) (lf 811043) (lf 811043)) (node (lf 3293455) (lf 1153030366324899862) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1237127) (lf 3457359) (lf 140753058922600) (lf 1237127)) (node (lf 3288670245) (lf 136348368339064) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 963872583160873018) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 140751447810128) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 1153035866164822072) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 9371909846634584522782) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027440272) (lf 1117005965339525198) (lf 14027440272) (lf 14027440272)) (node (lf 8121131109) (lf 747685508603494414) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 95666437832750) (lf 3825410071) (lf 3825410071)) (node (lf 12819259543) (lf 117656066375724) (lf 12819259543) (lf 12819259543)) (node (lf 14564384921) (lf 1022420479036063758) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 7674692292762348781588) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615247) (lf 8926494796) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705567) (lf 1116988373153480750) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229124) (lf 1022435873675477028) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244315) (lf 7674674281662374150170) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1253511) (lf 3539291) (lf 8191210142822503530532) (lf 1253511)) (node (lf 8560118009301034123428) (lf 1116979577059901470) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893197963) (lf 963883575726948428) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 6493920523659648335884) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940557) (lf 927828393717252126) (lf 1153043563014766652) (lf 14026940557)) (node (lf 3959857203) (lf 1116979577328959518) (lf 3959857203) (lf 3959857203)) (node (lf 14161584277) (lf 1117010363386036310) (lf 14161584277) (lf 14161584277)) (node (lf 7986798679) (lf 7010555459613533536270) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029859659795) (lf 98965106819124) (lf 50029859659795) (lf 50029859659795)) (node (lf 11511308765289616048152) (lf 136347495825452) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376054863) (lf 1022424877485293588) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099733975230) (lf 1153006177068728342) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365592727) (lf 113258624155726) (lf 122608365592727) (lf 122608365592727)) (node (lf 4094107697) (lf 98963563315252) (lf 4094107697) (lf 4094107697)) (node (lf 9076870067985174806694) (lf 1022424879364341808) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326247) (lf 140748495519780) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 936852087324147772) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 8926396506) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 1026919679409291316) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020815994978472) (lf 972880880249536572) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11476770955) (lf 3285391) (lf 1153022671488221232) (lf 11476770955)) (node (lf 34637904994347) (lf 7600896314765679738910) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967695) (lf 1035953265466703948) (lf 131405666967695) (lf 131405666967695)) (node (lf 974965) (lf 6936768482219049484300) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 8926101548) (lf 1153043564356943952) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 98964368425004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748119) (lf 9372063007504822370404) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 720660612706942996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269909) (lf 102263641702458) (lf 1269909) (lf 1269909)) (node (lf 105015911276699) (lf 9371783754641110941742) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609909481630) (lf 1022425977399590938) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293449) (lf 7674674279463350894614) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3342661) (lf 972886381901316166) (lf 303109)) (node (lf 11745435815) (lf 126452897808486) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093574) (lf 102262903504954) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 1022435875822960708) (lf 1941707) (lf 1941707))) (node (node (lf 81604190059559036492267526) (lf 3473785) (lf 8560226095687728234544) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 7896134291938117009438) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465229) (lf 963883577471844430) (lf 5436465229) (lf 5436465229)) (node (lf 2023651) (lf 1153002877996924942) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 8926494764) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857884217955877012) (lf 126450682921004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 1022413881831981068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 8191093040436098662420) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636696870935) (lf 102263507877946) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570810925) (lf 963865985285799982) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859747) (lf 127558583844968) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 1153043560464629782) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335879) (lf 3408215) (lf 8560081973902582349860) (lf 335879)) (node (lf 7046832169) (lf 139646903238780) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 1116994970223067194) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 1044959922616074328) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 3506559) (lf 1153025970828460092) (lf 1140973581)) (node (lf 7583703085) (lf 86869740830750) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 1144027563506499662) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 882793497424855054) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 1035923580867362862) (lf 5973155865) (lf 5973155865)) (node (lf 16577454231) (lf 7516930092) (lf 16577454231) (lf 16577454231)) (node (lf 16711884953) (lf 936826794463068174) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902529086) (lf 1153025968144105492) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282391) (lf 139646433067015) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114325179) (lf 1144009971320455214) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 1022413883576811558) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522847) (lf 1153024869035114522) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253509) (lf 3440993) (lf 1153049058962374692) (lf 1253509)) (node (lf 3959808043) (lf 7600842271570151194654) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386436) (lf 113257214492748) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 6493929530858903093260) (lf 8523735119) (lf 8523735119))) (node (node (lf 7674638256168252850316) (lf 86870479028254) (lf 8191291221909447508030) (lf 7674638256168252850316)) (node (lf 12148170899) (lf 95662612267052) (lf 12148170899) (lf 12148170899)) (node (lf 16443449541) (lf 1144031961553010774) (lf 16443449541) (lf 16443449541)) (node (lf 2040055) (lf 1153022669206519822) (lf 2040055) (lf 2040055))) (node (node (lf 50031738707979) (lf 963869285364187188) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622825) (lf 139646433460268) (lf 16711622825) (lf 16711622825)) (node (lf 6375989279) (lf 1022431474555158548) (lf 6375989279) (lf 6375989279)) (node (lf 17249059064) (lf 846764700942696470) (lf 17249059064) (lf 17249059064))) (node (node (lf 8191210140627843104910) (lf 117656670388310) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926021652528) (lf 8412643138097551884340) (lf 175926021652528) (lf 175926021652528)) (node (lf 57731273498665) (lf 1044959919931719728) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522861) (lf 828759099197292592) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 140750106132540) (lf 1138823)) (node (lf 1026913085091496068) (lf 8926494810) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 1116991671688364084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 1022439173821022268) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3457393) (lf 7674692308155511570480) (lf 13624270987)) (node (lf 34637904994319) (lf 837756399626174494) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606491847) (lf 126451354222668) (lf 131406606491847) (lf 131406606491847)) (node (lf 974947) (lf 7674674273965792755724) (lf 974947) (lf 974947))) (node (node (lf 10182836929063844724740) (lf 113258757996588) (lf 1153049062854688862) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 963872580610506796) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415303) (lf 1144040757645934694) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 792721505279934484) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805747853) (lf 963872583899070522) (lf 10805747853) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 1116988373153185838) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520355442768) (lf 124805576917028) (lf 193520355442768) (lf 193520355442768)) (node (lf 3244301) (lf 7969840199041750106134) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3260743) (lf 972891879459455056) (lf 1351813)) (node (lf 15503515811) (lf 1144040758115811430) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 8486430117691059191866) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 140754334285892) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723245044522893318) (lf 3375485) (lf 1153049059767681072) (lf 81605370723245044522893318)) (node (lf 7010555477762724118670) (lf 9150512888952648220702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465169) (lf 113258019897422) (lf 5436465169) (lf 5436465169)) (node (lf 2056403) (lf 8191029986742780477454) (lf 2056403) (lf 2056403))) (node (node (lf 118207768879251) (lf 810743599498428462) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416606359) (lf 139646433067052) (lf 12416606359) (lf 12416606359)) (node (lf 1777753) (lf 1022431474018287628) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 7674638249566820237332) (lf 1007675) (lf 1007675))) (node (node (lf 52231030431771) (lf 113258623778892) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 95665028546606) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 1022408385884373028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162391) (lf 855771900465889306) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335889) (lf 3211609) (lf 7969822192339821985828) (lf 335889)) (node (lf 12416524455) (lf 837756396002181150) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 9150620990736868098106) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 140752723886174) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 783713205506916382) (lf 7969885255928744820796) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 1026907584781385758) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728659) (lf 1117010363385856086) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 1044923084010487822) (lf 2007269) (lf 2007269))) (node (node (lf 14563877015) (lf 1116988373152940039) (lf 14563877015) (lf 14563877015)) (node (lf 1107989974287270038) (lf 1035953265466703916) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12765696389844702937114) (lf 140754333843470) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358953183) (lf 1153035863748902932) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 122608365609119) (lf 113258623877198) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 837768494254080052) (lf 12819226783) (lf 12819226783)) (node (lf 135805324288199) (lf 936839988602601510) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260709) (lf 1153035864151556122) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384593) (lf 3391845) (lf 1153018272770555942) (lf 1384593)) (node (lf 12550758563) (lf 783713204097630238) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 117653784674380) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 792721504743063564) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 86870344990750) (lf 1153049060707205182) (lf 3422724115)) (node (lf 12550824099) (lf 1026916379263352876) (lf 12550824099) (lf 12550824099)) (node (lf 1613973) (lf 126452159529050) (lf 1613973) (lf 1613973)) (node (lf 16577781975) (lf 7674701296663068655630) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579275) (lf 1026919677798285319) (lf 10671579275) (lf 10671579275)) (node (lf 1116994424494424216) (lf 8486313017503677579310) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909938719) (lf 124805308399638) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162371) (lf 936836693490270230) (lf 3162371) (lf 3162371))) (node (node (lf 10805829777) (lf 1035945571099918422) (lf 10805829777) (lf 10805829777)) (node (lf 13624729795) (lf 927840487606960180) (lf 13624729795) (lf 13624729795)) (node (lf 108807456308923179341512744) (lf 846777891659677752) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506479) (lf 936845490254381104) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p34345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a633091df0ea9470626e84df006146663a183dd0ee50b9e60882e70ad6309a29dc2f923350b9e29d86410e860f5c2b2912285c70b9c03f82e28a7747a48e08c070a76309c2b28743182215fc54783dd0ee61aec8cc51e9a382301c29d8c270d062ff42bd8c10a38330448e08a8f0a76309c37d85650e86160c5fe868307ae1dca8e0c2f90a76309c3a183dd2331466e381814706c914ee8f487432382466a29ac53b0d7214d28f5c46f08da00c28f4c579151d479e39d874523cb46ac8f1c73b0dd619c43ab45db8b56176a8e0d1c10b0a30428f0c5b30cfe10bc37f85eea3bf46ac3a551dd87b61db28edc3e10ed947662d985b70485223e3c6888f0c5d21b63c4886ca3af197c8eac5810e76474c3a288bf0f1a2194466915aa3a7160423586770e761a5c34d8755099e156a8e8c8c310cd133e2678866a39f0b5c34751cd85f20e828e5c6a10ea947262da85b7006146e639d87550eb61bac1e391b91831471e37685870ea9211e4508846a38b1a3c8e1c8c11186226a8e0c3d5151d46fe26d8538a37b11a439d91bb91a21e1443388cd0f1a22fc3a2869b0ab546e61208b82a36f1cec3ab51b585ae1a428d9c2f90e860f5413d9198a363032413d83d9058946be13d82c4a35b1c0c0a3835ea357465446651a9876a2c52400c6c70a791e2e3c588008f0f1cec3c351a7916a22123a9c7530c5d469620d85da8ffb03b4174478784e60f1c3ae88d50f0e1ff416682a4a3470f541cc51a18c3e18b434882990915467e316848a8eab1cec3aa519d82d60dfa8cdc2f9233306041d0519790ca465646788bea32722843fe5191912e1e528c7c2fd0d9204441af518d87fa10ca19cc03f04b6081c110432f865e1acc19c410982160424364518b85e60e628c4c7030291461e178835ea24f1c04893503f8a2a146c3645035a06a40dc21f903ea30b46147fb82592009461612a8257202140d6220844b2069460e103821ea24b1b8c199503ba24a40c42229042a05740ac81d843d206140ae22184492055449622684492059126624c9124a30305ac231852a8003003400084088a57014412f80888a4b14ac29286c8a2ff114c24884d0a2fb014c22b8088a2f7413c8bcc68b208945de79787671e5545d68018767200d45ce2d987410df21b223edc8bd0fb545c60b38200907322ec41c516f8e7245b42af838910ca1a743a6c78d117e1d328b6c739102a20743c68789117e21b42ae855f0d3618743a6516b879602d40e551698d5215828b3c4610111206640c874d117e1e3440a88a7070e18ac35548198c36187c3558387115622d440c51658d0e12c28b1c8cf102945868a3859ea287233c43944cf8f0a2342264c4c90102133a89ec14703f544ee25b846708f144ae214803099cf12dc2d14817816207ca311cb690c4634722e7c5b10b9d1d4638186c88c47198468f86230f1a22fc39d912a8c47205c5708d1f102a219446691430ea2188c68e877b076a43ba3a8c56b19f9188e68f881715c234748a1873b0c46331c33b875b0eaa0ef4350913d0ef60f0c1e38e6118ba2f2417c913a8c470e8c8a1873b0c461a843768ce7028e1d443ad83bd227a07ec06483c7179144f60b6855d19f91d463768ce7028e1a8c39d86270cf21d445e4838707be032462e818103f5188e67e873b0eaa18943ac83bd0ab644f426b8c5d0c46339a8a1c73b0aca33f48ad8cc70b1e339c37684d72285456e39d867708d61d54350855aa2871d54312855a902f450c68f88171a39455646c83f510531e2c414514982e60e3a8a3d12f10e5205e2bc873b229231741e7915b0f1a22fc8ae88d10f0a205c8aa869d0752451a8afc74b0c3e0e1a8aac3a922a9457639d87590eb61a5c30c8744a2b70f3c39d8815119a1d643ad86a30c4e0e3c0b98cfca29315e439d914922b6457445f878d119a1d6c33c83d31791457639d912d16d1456636a866122b1456e39d915704f62f245b486790eb623343c688bf225945661db8746a2af1d0c17c8398a2931d0c8a451439a3e0f241d18d1f0af2450c3a18d1d19fa31740b9914ca287347c39d91570f1a22fc68e83a322861d2a8abc8cd10ca347c8ab8c5d0af21cec3ac875b05f21a843128679179209ec1e983a102da158c67e5157874615e439d8d1d22ae22fc3c68815119a1d643ad86a30c4e0e1a8abc3a30e76454c4688785102e455434e9147a28e0e1a8aad1430e8d454e39d9152a29b1cec8a6878d117e451440b878511a2454e3ac875b0d2e18643a3514587121a748a2515191a2453e4618816a29b1cec40a88cd07121a8c3ac514b85de0e1a8a4c3bd07a22f2417c827b0731451e13a8b68a28b0e2c30f8746a28719845b4514188ba185289fc73b10ca219c3c68785117e23443a286190ea944f63a1873b0eaa0be431286790abe2f240b6913b84f60e8289cc5f10e15224639d875911a21e1443384690cc62244352855a91231cec33c82730eae18bc468875391862242311c6a90c4e188c3a983a9070d1d4e33b8cc70b1e19e45e480c90c4a188c1de8753028e07ec0b6855ea26f150c37491358da20db438651338e7a05cc1c55131859a19e41e383f10eae208c897c8cf119944b6330912b876a1d2a894c3d30731449e2d98681048217ba892c3ff0871448e37e8772a24315bc233841b090d183e03e808305d5183630680870c1d) (ReplayFast.packedGroup 6 0x1d722afc73d0abd158e39e85628ab71cf42ad455d8e7a15722b0c73d0ac116f62d485bc8b7f16a42df52a9809a4aa2915c04d245548463a09210a313013c8c4518d80a646328d8c6872361471e33b91c6a3171d0c8c5449980a612628c1c25b2305090e0288242886b014c21a443980a610e2219c053086510c60298430886f014c21b476f8e821dba3b6c7410ed91dc63a087708ed71d043b547738e821dca891c7412245087e01f821e87431d0c1d0420d8b6e0832201c5b50805033e02680ce81a7013406945ef8b6617ba0a4c04f0291034602680d08197013406540cd809a0332057c03b015d17462d885d08bdb16cc2f645eb8b6617aa2f4c5b30bd1087601f821c844b00fc1124221807e0882111c03f0445104e020841287331d0c1cc439b8e860e6a1cec74307390e7e3a1839ea2b31ce48ac45d38b62174a247c04d091d4a9639c92a4a53f1ce494f4f59807e3d628ecc05123b14ae61d7817322da44ca749c28b050e3a4a3bfc77f00294ade065809d013f027c326411b80d2046c3da8790a56b4ad416982d716094ad65e882cd16e14ace21a85b508021b22958c6c9022e4aaa957c645050209fc36492ad89c2138c01852ab8c8a190c05291c883df07bc1ae448f81d2123c954c09f01990aae15582a906b94a9e13d83d305894a9639e873f18b14a8e32e8211051d4a8617c83d523354a7e39e873b1a194a760298534a537119c25b848aa5331bac3768cea9ebb3c0c14e908486f30de47ae52978dea1b6c2a68730a52b19e43388bca8e6f136c28147358e6a1ab439b529388de03140524f5d86ee02227acc0710046088275acf5d1d6a11fc7ac52178db61554396474d8e721d32460c5a71093212446048cd8e72233240ad21710294a4636986590e8f1ce43a3528f876a0ea4488528d87924792405c80b0feb22843fa528ba0d63d5418790c6a51300f401d83a303611d2639c8748a29709dc8a552878db61cba8cac4d70afa1572466c747232a2332427c8a1109d4a162be8754a50700f401d8019002e062c0d8474d8e9a2052940c8cb10520fc28f2c73923ca1d1a3f9c2110fe549fe01e803f05e60ee419b527d8dba49f23f9c6d70b5219741668273076216f41478881116a1fca93ec03d007e0bc493e47f9919e1fe293ec375066949ee1088dc6a4f3091c6f2525ba4b601a293bc2ad05660e8293ad163104549ce01e80410a0614fc2cf4885910a22d4426527180ea01e4170526f8a9a14ca441c8a1110549b633885d88f2722b43c9806890ab2154034526b8da619642d483350666083c1d185bd0e8e49a644088b51189499e0ae8088a4cb0abc12152638a3214840fc485d90ba1efe45d87bea4c3221c435524982ce4922454c8c311521aaa92fc50b13b91e563ca80688f6b22f43da525d80d2029c92dc79d0f21496607d81369977159c2b4856b1975495e929925599c615bc66052538ae215d4658524d87864932928c04f00a20d92927c6d7115722d445586aa8f4f22ec3d3524d877e2f5a3cec8bd0f3907be0f78360a49705a4924c0f10111244e1da83a91225491e0798088a48b1e7445e87c08f2b1e5408e88970f7121563c988ad10a91f7645687dc946728c45198088a48703a4044524182d6022291fc14f02ae144291ec38b103e158a91dc36506ba04340ae8148a47303cc100808509a147763a0868523b9207e40f882b10dd48de3a086f90cfa1db28a1c5a310cb450c432475b8e7a15ac3ad523581e2080290ad2150ed9216645a885890a321f442852339056207a918c45f0a69221e4508886a45f0b34153475b87861d6a466c8cd102a1d5e39d87570d460e1a910d163117d487e34782cb058145a639f83c102e630641c4862d22d1477e26b85670ab546a639f81730ada157a8d2c0f509a644a604382ea98330f048994849918621d23c6c8bf0f0b233c424453b8b564692173c2e717fa19dc8ef42e7a352219c3c288d110ca1e3445f8c2524422e0c13d873b05ce1d0c29d8c1922a60e8c17c912898330ef41e48a8f019230628d4c73b23520b9c917921f0c4a19dc5fe8c110ab61a8426b8759180e0f242c78a8ea45f2fc461282e723763042916c6eb0ce21d52915c0e7019948a620d85d8a39721ec8e5522784d20dfa60cc6670ce20b241208c18a3bf1cec61291df162948961da82cd07e9488e22e8088a443309417383c70cf21cec3ad8c1123762fc23e5c8bb0f9546468c88068a43f1cec29d521d84ce1852409c8711025486e26b8510a433178c30952178f1a1fc2900c66b2401485635d8398a42719ac3aa4893912618ba908c6fb0ed5483e3c288c0a41b12e4348520b85f246b28ddc73d08d2197c8dd51df8cc20ed48ef853aa4131d0c13d83db0d0a1dcc35d83a0a40f032425652018e7a21ec90091caa40b06048f6520390460fd2900c8650eaa1e3434b88bf0e8946e646788648a770b9c8dc853aa3971cf42af855d0c4a472a29dc2e70eb61d541de83c90dda2a3c29d8c06a3ff1cec3ad51fd885e449a8fdc6770eb546a63be8c2505ce41340d491a921dd47e639c8661076a0b343a591f787ea47d646088c3104921ee39c88cd11a21e343c288bf10ce47d23c4c78910f547d62af855d0c3a1a6c3a251f389b614da8f8c281031247328f7c181239b0f543a191cca3471d0c17c91a2a3db1d0c17c83d50735)) (q (ReplayFast.packedGroup 6 0x1bc429f9330a72b21bc91986fd0eda0ef49ca8c6727474c845b85395a37221cc43688c910de48cc2d0853f22624cc66258c3326fe4b0436d87310daa0dd45ef47d7a37221cc43787d70b1a4e7c4599395237221cc43688c92662168c34e939d27430ea41e09332a73b4e74620539f82e631042d1939d896e30ca9cdc68327331bf41eb876ca72f19041d05131875244c29caccd118ce45ac5e853318e920ea46208b91078a4cc29c9c2f90d914e4629f9304a6e31b749b8538f8dca4d629c6c6e30d914e0e437886d2466235c9c1538b8cfe1bfc21785e8a713118c30b538784221b5c2de53858c5a0e3a9c0d385239605cc61991bb27014e16634935d19514e0e1e791ff0eb2189c351838ea70331a49168623085e449c5c8937b87a24dea9bfcc65266e30ca9bec3ad114d4dee33c91fea5ab0bc496a537983260e6a9bbc42f224e2f429bac36706bd22ce37e868511654dce17d8242a6e30dd43985345a68a0e329b7c6e10d914db60b9838ca6d71d243a283a30cc20e64322827f05024da449791c10dbe1b229a8c3d705f21bf49a8876ca697197c9a553698cb219845b053678d0a0f6c3b953658772462a9a0cbef096e2fea99fd3410abe163499f534987724d22957c2f3255e462a9b1c13122494d860ce83a0a6bf40a41c98fc6a6bb11a48d4535b8daa4b1a9acc74523561d629abd2af073d4c4e33f9312a6ab1b842e753538c52156a9a8c641074206741cc534f8de21dba9a6c55b0aba11a40b98c32a5b3197c96c534b8cc22ce29a4c2f307354d1e43d8758a68b18b42af510d8cf644329a1c6e30262140a9a0c55f0aba11a426b8c84a67f11ac2348c76a67b05cc1c7862d23514cee36a8748a67302d433d82a68d571aac45f53378d9a4b1a99ac46b016a19ec2455333a2da0e22998c46b016a157c0e587d710dd233e342827b119d4cbe0408200a65b18b42b1532ba32e157a994c07d09a54c9e1798332a64b162c1e491faa64718743a25321874e09d41c5531f85e61b2242ac8490b41131e42a84c6a63b0db418d531b8dca1b3498653198cb21b4c3a2531784fe4c5614091c0a62710bc25353118df219f43b5530f8cc20ed43a3530da27e156c30e86250e8a46ac3aa40c181820b12985c5430b414c2643a8873241e44bc3a286190ea94c1e897855b0c4a1d52982c5f10e594c0e2f884150bd14c0629f8708a5ff46ac3a352fd8416087297dc3fd08614be696384b7256f4adc46452f78cfa1be422a84630bd14bd61308616a5e7411481e847f1dc14bc68e8855aa5df10244108068a5db412481e850b1f0d4bae04d80caa5d31b6c2aa8730a5cf483c45852e584da1842971c6cf0bea1c2a970c3b9073d4b7e36d872ca5bb143c42c8868a5b709ec1cc40d38136034a96cd1970e8d4b5e3c087a8a5ab1b7419952d381f604e43df8782a5a31b7c2e752cf813648aa966c09b01994b2e34286f10ed54b26234888ca4231a1490852c78cbe1d12962d1970e9122d625b88b4a5871b34960c65f24ee4afe8cb8744a57b213c43552bb8d06484295cc54322354ade3c4859ea4ef135c936c4690ab549ae1358610a4cb11ac2ad525988d2157a924c0e50111479e32f91e6a47b150c384523b84ee0e3a914c26b0c29485637891e98d061daa426c84d10b2143a8efc0e701a14436139888a895318fc254508ba116175c88651db87fa10d28dec73924d5468639f923ca32b19ec8d0515f8e7247a240cc7391031456e39c915ea29709d495c5149809a4ada8a2d251247544c639c9144a25b1cec89851218dde48a2467c74124291e1e33c87869187194c8de48bd8b02456a45dc73f229122d6339912091671d048ed48ad8e8649da453c73f229522860239258913f16ac936489780a2499244ac2692491224e39d9194911b1cf48ef487f8e7244b243ec0ed05d50e2e39f838a8bb316ac2ec4215806e085210bc037042d084e01b8212881700e4205440980721022206c039081902ae01980aa814f00cc05340a9806602a2056c033015904e60238138826f011c09b413d808e04f209dc047027504d60238134823f00d408f40b7808a02da05dc045017502e602280b8817f011405f40bd808a02f2117c049045d08c60248230845b01241164235809208d2091c0350245103e01c840e846701241194121806a048208ec0350239107e025841e8843012c210441d80961072212c04b0849108e02584228eb31cec3ac48459186211241fc8c310fd1aae46786aa802b225c00a4833912e20ca3f5c8970fd51f7e44b87de8f43225c3d047ad912e1eb241ec897107d20c645688308fd322b43f447c3915a1f0a3dbc8ad0f6d20ae456883c901b20ac40647f790561fda3ebc82b0fad1f5643e87d49117228444948819142227a438c8b51165202645a8808906f22d44404821904220da431c8211119210e4108862905f2084421480590e2222a3f6c87110091f9643887ec8fc321c43f04781917a1e023e6c8bd105d1e6645e87cc8eff22ec3bf479791761f92355c8a70d5518be44a862e80d31e6403447918f2e01a23c7c79100d11e0e3c78068802b1e0c00a47818f020052433c585079e05cc1c486a90e760e2c31686a30c4e1d7446888c310ce158a8fdc73b23f50e1e39f8386871f1cfc1c743898e7e0e221c6c73f07191d1639c87448e971ce43a5475d8e76) (ReplayFast.packedGroup 6 0x1a0ca3584aea1a342e485990af034e064c26284c107f63a747e68409011e20c43cf80a8973f48e49188b9f02d2517c040808708c60804a2c946905d242f25cfd23924622e7c342911f0ee20b5ca3290bc973f445c88d84c121a2518c1698b9f0a862e6a88fd11709820a4ca3481a728dd434607882e90352068c134826b04c643bc1978f6321a2447c186870717e151be88b911b1d5e12f426280ad0f3e1e6c0d481a303261edc3d390ef1ec63f8405d815501fa3c3c08f80e5061a45c4868546d88ae10daa35c1db0ee151a634283e50ee1447657d8b031602150c2fc911ca8cf44642ce911ca8cb0b8c078860f07ca0802a31d0bd2176167485c5239a4721bf48f4546190421ef2a2fc1690ab151760aa941aa8af068c7a05239a472515637e876ea4730f8c91c544fa89e159c2b78ba6a89f2ecc2b48ba4a4634aec37d876f28aa513c91c80f303ae13442299230a89f513c16b82d324224aeca2b911715f215a457e5457a89e0b5c16992112576515aa2dd16310460fcaa2cd1170d16447aa2ad455289e0b5c169921125764114a2bc4bd15f1515695d84c8a8a7021c03f84d0a8a31cac30a544fa576132490882e325761bec3b790b9200e12f426284c1034e502e74e81a31e82502c0a681531f2a51361a19096a8172cbc0d481a30326429c7a08fcd076203f4047940b023d4fd632993f4a897110c3c95449810e0ba2a23c6530daa0ecc3a3544585e24fba400c703028e20048cd54438e021a0412085ea904f2204413436384a200dc023814f23210d6e1b186bb06b5510613684630e56185aa1fc15501f6142c09c543d8e0e0dbaa1dc36f0bea085aa1cc5590db61bcc364543789ce13dc3645407829a501aa1ac2c905c94f9e07193e6a86704743db87aa8227044c364543189261342a17c0fb023950b61058220865b099c0158109065a50ae2e38220a853172430b47a380ca018403382130fc21eec3d18009823e0024053542180ca0184005800f2841509e03f8610a84b0d2c19f86c8a8470d443645421814e4e9c08e541f8412087aa0ec0e90999506e07e811ca83302ec055d40d0155505e248852d0861505645094138f8250463da811c8fb308c43cb87d8a81f1ecc3cb8230a8070234a01540d8f3a1ea2a05d3a70151502608f93b7026d02ee04680baa80f070c07d80b927b74f6c3d554038172500c3d45405820605ec09b87c30f9d500e3ce80a8a803024c07180cc8eaf44bc8b18756a7ff1b1435b8360a7fb1cfc9fe888b103623543ab53fd8d3e1a9c9fdd1b727f345441c3512ba55a4f34299814322554fde1318220a7eb47143a253f38dc604c4199833727e3099410f53ef8dee0d729f6c0f122e1488e02092229ae300d401c8d70a7d71d0c584874327d62f8e5f183a7162d4fae3a193e987620e9459553e7812602ba9f2c8710e154f3e2be931a96534f3c59453e38dc6470428153e18c3246da710c6a3070d3856710859d1c294f7e0818134a7bb024405c53db8f8604d29ecc4df0d914f5e1248232a7ab1c042f753d388963932402c2050461180e3c888050c054f4613482e096530ea459453cf876a0e9c63553cda55a14da9e5c11700610a9e13b82a6a3b711448ed53c9840a084a9e3c2b301ce0b82584c3b507520ecc58453c5882a144a9e1c6610e954f063a182f90ea14efe8d5874aa73f0be49cf5249a4920b129dec0e501a14eee33f823f0bdd4ee608f93b78f6a1f0276ac1b51da90c6e404831aa76b12dc64253b385f20d7a1c7c38f1a0a4dac5df937916ad4ec613d9364a75f094c8c853ad8d9a1d229d5c2f907ae4e5c9cc439b87360e7435d86410ed94ea617c83d707354e9e3d087b8a74b0bbc1d28388a74301f4174539f87a609ec1d04861a322218242ec85d0a914e063728758919f0f6c467486190c215229b8c6f726e14dae17c83d326c14d363768758a67f09041b24b3982e64e82448c3c922b91f5e32f874a8c5b04340a4438f8fae2ce44488c6702e60f048d4855d0c5a189423586a10d52135c1c78cd119e248cc2c688d90eba34aa448cb390fae4dac3bd8d2b07920be465384690ab6157c350816d274e0f4c5b8889117a12ce63eb81b316724cfc2cc93810b354cfe59c87d7269a4cfc34d84d702e6312c619858d258e21249cf4b398fae0be49b593a502da2ce41de83c9078a0e8413d8bd296731f5c9b593a502da2ce28fcc6a10c4a156a59cc2f90ef64e9c1e9934b167211a42ad86a123f21a6c9ac51f996e647e45e94b39967247e45ce53a7a05206a41cd53a58abe11a48e58ca8a6d70be43a187d70dfa0f5c928936b02da0e84320864504fe0a049cc877d0db61b2426a91c10ab611a44e45379878a47e29b5d33f0faf21bc919936b0fae319c9bbc17307824e8a3ebd36b10da4ddc3eb877b0ece21bc41482f926c22f4495a82e3078a0fd47fd83a326f14d8613d936125b54dae43688c910de48cc43f936b272a2c9a9b5c86d26ee1f5c464887f0ef61d9c3af87410efa0be492886db26d61b5436993a50d9213b458983b925ab0dd496a53a58b622d829bbc8d703661d3c1e485990b36457491691ff1a3a19e49bb515d91ae23248ae537f8d2e1d123ebc86d11921f5c9bf539582e60f04898537f9a5621fc5b953319b761b223ebd1b910e621b446481b326a21f5c2cb8683272a05cc633937f0b42))) (q (q (ReplayFast.packedGroup 6 0x3c14a798eb680b3015c0248eeb00963c1c0278d5f1aba0d641a883471dee01642908531252e3c3436f833912be3b941918f1080b33bdc0248eeb00963c1c8ed8f0525d21b6c36f83391dca257c78883230b763c344bf84fb00b1257e130895ea5d3012c78391db1dee01247758d5f2566021c22a845725d23c34a758a2d9e223c1477285d11459257e22b861286471b7c36d8a2d0e0e3c144c5850100b30c3c75b405780923bac0258f071abe3574371805706a214c202bc6e300923bac0258f071abe3574191805702ba057ca778ef71e1a178c3838f1080af0c8c02c80570dc60124775804b1e0e013c6af835906a20d1c9598ef70bc63c4438385591e190c8e02c80570dc60124775804b1e0e013c6af835306b20d4478192b3048248dc4af405980ae1b8c18180491dd6012c783800500aa357c6ae870506463adc08f87bd108653c40258f0700aa016428285210a923c32191c6e329e21b8c2988323252d015e098804b1e0e115c78884551e1a0c0c0248eeb000a015402b8eb7023e1eec4098347287a3bda90cc261243128b638385bb145953ce18785bb12fd53c6027835906a20d1c39785e32565294e0248eeb00963c1c2f182411e221c1c4afca53078e257a298c5290a621b22a77c085086a10041ac9422a9db4624a1154eb840e0872a74c2ff04fe0e62a73c5d304ce173aa72c7130e3a1b22a71c04f009a07eaa70c4d70ac5537e1eb9122a9bb099411254db8b661bfc9c6c4db2719536637684d72619535e2b1886d11ae471a96cd2d924ed535697f8754a9a7135ca6651218b564482a68c1c11da5533e0ad8148a32f465c2b054cd8e8a465c93254cb8d06164c8cc54c9a61e470c8e754c78dd2150ca62c74525ce1c22a61c6fd2725530625e86530e8a52fe46494bd8f12168aa5dc5d90e12105429f8532a9733ffc81283ed201d52de46388810d194a163769284a96b1bdc9c954b38be21a32a58c5fb0e114e4e3a19392a95f090c1ae54ad8cd2473a401c58f028e14d216fc25701ba029c16f879d100552ae2b685a0a9531c2ca53c8711139529616b828ea39f195c8e754a384ce0892a50d265293f21b4464874aa93b05cc9d2549ba4ea0fc2a4cc7410dfa525e17886c8a92b0b5c1f854938cd61954a48c4c10d19523e13a8386a91b17c4165868ea9171c0436453158d8e518c98a839ea903520446a53e5a7ca234aa44c4db0ab120fe41f88b0a90f05a4a42c0f30401520e89791b6918719ac2b588c30ea904a617b812906655206440868ea8ff1ae439951878dee0dd48c3547d82624b52a3dc6d5075a1d1a957c743255d51e61f18148a8ef132426980e9096151d6087811128e71c7c38a86c8827f00ac013813f279951c6151822ca8df1cac38b83470bd551ae088810f0d911ec641787b09057036c054879f105611fc20e5469a8161e0aa33c15f0a420522a32c0fb023d518e17f827f073d516621e83fb023a518420454518bae08c2a0cc5d7045e108c41787eea8171efc3cb8135045a06cca02c29301954e8601980df0f054c4623084d2a597118ca2852398dc2174a09dc06700c611fc0e0841d027648c641787c8895f0fec20444a9895212ba3f6c67d0ee50ffe3c887ed05bd02ae05583ff2099447e204911d90421e9288dc6152117020c2ac43ffa4620ffc16988b30dfa47a43b783e3211615dc845856f14f1434637e83e30edd39e607a84d29ce701f42ac43ff8b4e0ffa5cfc0832741169e45982e287ff401c055d231262248e41ff86f1242a4b2c3b785a70102035407880eb01ca10dc5cf84bd098202ac73c8e7321172e942b98a769cf33c3c85e8eaf05a60b5c0469418815748c491c83ff242a4b2c378876f0b4e03c40729311010210dc5cf84c1097a03ac06a81b303a239e47f090bd1d5e0b5c787809101564f7273cc3ff0de21dbc9189239242a4b2c2d380f101ca4c440408437173e130425e80eb01aa513c739c2d328152e7e88b8f09217244241698485174a15cc2868a7703ae3eca2d3c3ff0de21dac333876f24722e7c29f8169040206cc0e881d703b6422c73c8f091fbe02447d981a70352068c2d38ead1ebe21e40a688811ce615bc2b494049ce7035c05c8e730f5219543ce86911cfb0b5c0534e79897a131426081a70352068c7398efd1d6e3b347358ec301fa053404780a90f3e1e6c3db87cb21a139ce73994031cf939ce9ee80910f561ea43db879d0f3202a473c8ea71ce6040c0a690d1823e0e940bc508ba22e3f847db8f0f097a131426093dd020602443d587a90f6e1e743cc80a902f23abc0d2819f21de3d8c1d28120973f0ffc96592152472422ca318b9f05a6445c867c4bd09822e62845c2e904d209ac39a4b9fa4720ffc96592152462518c169944e87ff22cc868923924624c441ff808100fe03c430a946305a60b5c88e43ffa1a22e7c91c9231262251641ff94652236447c174922904d20974a3390cf097a13042ce908b18e9433e88a9109219e422428387070bae33a2a32c20122e206a4041861505d2519ca31868b21d20fbc86743ffa62210dc21a868300520ffc3b884ad03b6032aa2cd23921a248c49888085010e080417481a3223e47a488d86ad0d72476c281511fa4724344a3182d3173e48c4a2750d1973e48e4918816928be0204043843b08b61154100946905d24344169944f2237) (ReplayFast.packedGroup 6 0x47c79e559f80ce091401582210b72172484d83fb0819467622b84348b9b05ac271c4630ab10cae6f68deb05fa138c26f86c90056091419582210b9a426c2dc86d9214a093483d8341213250ac7c6806700c603e4013919d2142567c84e95c9027204d428481b30382428c7fc8eed01ca572e25080ccab9300ac12282210db257163e087b500c603e4ae295c7823a3cf2ae2c24502c60dfaacfc3fb0a1604e4304c7c10f9a1032271c4e31bd637b426f832a89c737ac6f682fd048a00ac11085c70d92138c30481671ff11826a158f8d00ce018c12280f9005a0dfc302872b0c12428421a909d0a160c8aa15c2451bd637b4acf908f068e0d2c83d824d048e4294a159052ab3f567c6f58ded0496094412c907b20a642941ac95c4aa7f1b8ca9f55c5aa7e51aaae0c72328d5567e082959f021e4492acfd59f214a57041228deb1bda0d1c380907b2856091c82955c1ab824294acfc24d04b2567aae0c303020a3cf40338063048a03e46f58ded2b8251ac37086dd0c26115c230845d213a427c84d811f0f7220cc25784751d2e570e0d38ff8ab83041408795bf8d5a0d2c199542b822200aca35832b28554dbe178936eab7705a4add55bd81f605342829414ab7703940ee8200ab731edc08e55b7831e3f22adac0df08ea02a2ad9c08f015156c637d858d2aa1569e21f841cab4709b4044557d9ff205a4acd8fc92afa3e34ad195a7036a56bead58eecab5b05a4ad5c0e50401569ead18ff92b4e035407980e501d6427c7768e972b56500c23d84810b2e428aad5c4752b5313c484d55a7ab463fe4ad2c1690401568e7fc81b32b363f24abe8f8d0206068c79e9515829a5452abec4f51ff255f4ad0c1a71d2d567e847834720f555f6acd8fc91e7a03f47fc8deb1bda13c427984e52136567c0d981d903aa428c77680d72b42427c22f957908f64f743d587b72afa04743648153067e423aad0c0d708ea1204a01559f82d237ac6f6814928d655f41a5845f08aa423c84f909d02a6567623a9458ab37064c7fc462d839a18b2accc08d01ae02e2acbc45f2b2b1254a0e5593a8d60522ac8c34f06ae1b22a8ac11d0f661efca8a558f88aa10c2ac6c50d0839562e1a2833b0d915626133917c9217242c4848088ab0f09b41bf55858f6e048aac1c45f0ab1512e025944aab0300640108088aaff005c00f808886570cac19086c8aabb0794aae557d8dee1c0ca2f548980fa0204a44557ba8d654f2abcc45f2aef03cc26555758dea1bcc21a557386420882ab8c26d0c25026633f85ea812f025c04c864caabb1474aae556f8b92104aab6c2a3016d55ae12d94eaaad311fc05c5567836a0a7405b5565836a4f723cac0350f29558e01a815508961e52ab0c3fb0bae107aaafc1e725d555760af862caab7136c29e5559807603ac044555781ea0baaaaac45f09a5554e3e6883aaaa31a0c3b9554f874a55361df88a6aa971b343a35549878609d43ab52bb8b1a4aea251c49b09461932aa3c2ad056e1932aa2c1e50c59550e07e9541861e047aa14c45d285154fe2e38338aa7b057c28e8148aa7700dc0a88047089e4ebaa9cc52702220522a9bc49d255154d621b8439010200a40675533894210c2a98c169265f4cbca2f552f848e081410b552d89424b32a95c4db0a9a1b6c2815529829a03ec0dc9414aa4f114425092faa2cf03d48b3552588c21332a91c039088e4642a90c091016d547e04d91c8aa0f0dd46ae5435809e01449ff4dc3809a01b4a1a4d69aa0e370c70083111ad154763458db0aa3711d406f80acaa330c340a9811eaa2f0534a8ac0fb02695416440886a994317cc6505279aa0a38ec2228e4c9b7f36fc93c8dd0aa27003c109551186224f22a87c7b90239543607180930195542e04780a6a7ef16c42db93f6aa13038406c8d58aa0f541c6b6830b1ac5541e186830f1b8d36fe129824d1b7d541622684491c69540ea81878e80131e4c3c7879f0f6a0022a81c7b50245359631d8643094e35946bc54f18f72047a6f2c3291ab9375e04980ce9af735ec6fb82491bc935ee12b824d1bad35ce22a94f09acf1f1409b4d658b6635ec6bb8d671aca1a2c6b9950188fa175c66354ff80fe01f41bf54fd810a021c1bf54fb81ae46426aec5b10b6e3572a7cc493086553de02580471b0953d635b86c30b6616d429c8537092210caa79c56709ae1572a78c5b30b6a146421a54ef86ce0fc2a37c459082550f622c9218a84723448a78388a5d316c42d9807300e2184290cc0ef09a53576132822094a736946cf830f1ac128b67228e550a16362a4c5c5b10b6625fe04280830c21257e34185932245217693a83f48bcf19ac37291b68bcb115c90c432386fe1c1442e813880af011c02b8ec280b318c431c82c480af012c0248f071dd601642f185e50bce0c8c02b872d28de1cba02bcd5d1abe0124775804b1e0e01642f383230bc6015c4af897f1e1a0d4411c943729d617424bfc0491dd60d1c77b805906a63c0c91b8a5292bf015c0248eeb068e3bdc6ae8d5f00963c1c02c85e70646178c78883391dca257c7868a2d0e0e262c1878eb709de508a4afc0491dd6015c19c8ee51aba357c0258f0700b2179c19185e31e220d44364943709d2257a191c04b1e0e012477580590bc63c442f380571abe357435986df068e0ce477b8ee506463c34a1b84fb12bf)) (q (ReplayFast.packedGroup 6 0xa4c09b8fc921461f1c3e087c50fca1ed441e95d120f608cc11685d5002610cc84e847d2b4d550602395a10f821f143da8035024a464409d80f9089a55021aac035008e04ec09280f92b520d54ad091910f8211343da9541a14a099c13690532a82423a1aacff901be3a5cadb95a9107a1fac23d83552b95574609d825f04b6423caa19052ab9703e4a0a435581b63bb409d807f024a009c0d981b706aa032c84c909d05260ae4ad3907b002608b2ad4c0f92a1d568607c8138ab3f0814116556987f610f4204413b825604eaaacc45501111716048956882131c5c391810886ab06cc0dc81b52ab104ee09280f90042006479e813b214a0d542e290a1089e56a4ae58ff902b6568484f80f30112114cacf909cab9b06ecab455a1ab523fe40ad95cb027642942e290a1089e0d5479e812501f2008400c8795023a012c02280030f72427477687a101ca0224228909b2b6a5682ae5c0d52b52008400c95cb0112056c7fc55cb810a0354ad4814104023fe2ae4c50721463fe4ae1c1d90401570629693d8ab5304ec85285c52142113c1aa8f3d024a03e40168f8d008e1e549f185050a12142c851909d27b34f64229909f01be036c7fc8e971dda50ae25081dd28014f8e08e87b30f7e04e29ecc431092254cc84f80db1dd9496e088810f285517162e28ff8a463175c119519da14e182638d871128d517161aa813b214a3cf42e2909f0c123e3402395cd089a049407c8794a23f11540b4851927c518260b4802d1bd637b4088810f0c12427422a942a8c1304ec85285c5213e11340b483551e7a049407c80210032012c88f909b08b61824044511f809604347e4844d006a04940d38e971057023c06f925b2b690d5679e814b00ca05340aa81531ff23e34850908f021a3f24ae18e97011e0d5484d8531213a0fec09f909f0b8b117c8ce45319bd637b422a8521065657042ac4355821e37ac6f6845b286e0cae38b85230ab104fe23a911f2b6904eeae1853102761c64853413b9e7a572474b8531027642840aa832b01f204743dc86ad024a17141aa95812142037c06b8ff9213e3bb40ad813f27b24272195c12501f210ec230832b0f29171607c8155023a1ee4ae4812501aa0d56a91909b0b8a185a09dd5c9024a03e4010801908c61c7c27b909b06aa3e340a6813b01120354918879486ab118cae4812501f2008400c815f011203541aa8795087a42742e6c5210ab10d560868fc9011e0064231802102be022403281531ff2423c8ce835501ca173484f8eed0a0a148484e83fb105514c679e8deb1bda14c40a6815502a63e34850908f28ea572ca3545319d2e3cf407c8021003200b408e853101aa037c06b8ff9213e3bb4230919d011242840ad93d9213a124cae8813ea7b33e343d987bf287d04fe0138021003200b42498431019a077409f45319d2e03e479e95c9024a009c0108019005600b46f58ded0f2a10ecad495630882427c84e91c127b237ac6f686bb0bbe10d421985310a4a11ec2498f8d21463bb40469406ab533cf4ae480f9024a1e5485095a9087648c62229231213d574e21d85b9080e104c84d55d18bbe10caae4c0472b923e32ae7c4632b89573606f95a0ab97148c2e655c9805a012c024909d20f6051422b85e30869567e0258794aab33bb4ae590a2a85714849f1d439086948c67fc919d82d203ccac0460981aa1e521aac07d2ab203cc74b8475213d0cb60138021003200ac9f1432b81be427a09dc1691ff1049e9188420824b00ac122806728563e34195908f04a2096482990a5024a115c231845d213a428484d81271e7a467418182210b721822093d42b1f1a0cac8478259214a049422b909d08c64284285845d21360fec230909f01020944829824b20f6019c03180f9004e37ac6f6832d06aa04e484c87c5027620f4776841d08f611f406690a303ba3fe2092c32b211e0964852825120a6092c83d942b1f1a019c031805f048a03e4015802d1bd637b4acf810702160cb47e486ad0bc2522c14986f70e060d543098435213216e42e4909d036e426c1fd81350f821f143e687ad0816548477681251d2e11d410e909f024e03a4ac04125804200640718125011118261fd8609287d57160b49558ab3f0cacacf82f72249567e015832b211e094482982450439522e015824305fa522a9ecc2fd0d914dbeabe90a090bf1524a08885ea33b0fec0338063233a51942dc87b9106610328cec50b00ce018ca3287b30f721ef441c883310861524382959e8bcb05acac3432b9bda37ac1959053048e41ec1a482fd004e00ac00c8021005a094c85293d90bc6467495686c90e4217949b780f928563e3403185052b8a04e29ecc32b20a6091c83d834904a6429417e8deb1bda572439093d8ab9342741959053048e41ec1a48253214a0bf4a158f8d00ce018c12280f9004e008400c802b1bd637b4ae4816b08c6173428292ad02721b243e284f7107a426c1fd84210baa184c9b79586ab9342741959053048e41ec1a48253214a0bf4a158f8d00c603e40138021003200ac6f58ded2142142c09c87c10f8a1ed43e6883d23821b2436f959f21361404ae3559f80ce09141fd841d084210242ea84b70c26118484f432ba8563e3403180f9005a0cac38083490dee1c0c83d824d214a1734850919d213a142c09c87c10f6a1f34acf83030652) (q (ReplayFast.packedGroup 6 0x48c2ae6c0db2b99522e8ec948a8b9b1b942e655678122559a965c26d2595446e231911aa98315dca6055c18df65702acdc1512b3554be0a9952ea48f013c923554382a6550a2e2c0db0b8955862249560aa23091ca88540381ae500a257c441095d57660a89464871f15941c752e38dce4b8aae3c6f92b8d56de07695b68443099c110432d82d2560a096c12d065955ce1329572a853099ca14556f88ba55ba9e4c247279154b60f4952ca88b0dd4a2251218ce64482a0bc453282d4eee38093ba8177035c05d55d784c6087a9a5c65326954da6329936891430534450489f8dd6227a44bc25d112d015e0228056abab0f8c4af47ed8df21fb297dc45125f54636228918ca30700fc8c155d38d0e032416440a38226028c0c5542f87ae455a17bc2f7285d526e1df949b2a9d4cd62c19334aba348cc4658748ab9707fc0fe8088ab93458c1c353fb8c32187c9fd55c78b221fb2ae0c67d0fda14b42f7524184d24902adbc26305d556a6131821cab43112c0708782a23b1b7c2e8450188a6124421b40ad81be11d4207911d015913be27785010d91566e285810302714b360f092ccab1b011c0a88792a6ab08749aa821eaafb081410a42bb84fa0aec04f55758d0e12aa110c5c9044120c601c88310f26001c204554181ce4baaa10c6410c9612c23d1d4210f4554be1878122aa2b1edca0d516784d6459aa7cc0a301421932a28c0f309a550ee07780aea85f0bd40185419812e02baa07c02f043d11de32f846908ed491e0ad9246a63f1d0c98f536f8d0a0f943b652e787660db494892e725c5496e0c281832391467616b930f2227470c348510b85a61a3a852c6b10d721cc2739d56502064f6a163c0811ce50afe1638641057d42861ea9348a13b16ac334888ea13734b46928bd71a3241ee30294429e17231c44185be9d2f0be496d4ded81ca4b3241dc65328f5173636694d48a633c2c889847f22150cae07d951484b711141fd847d2b1904ee0a6942e824b4624a9c86c8821314b40a440619bd637b409d8087010604247c680610a0a0494850919d0ab1049603081091f1a04ec041807f024a572484e412580c200b4092813b010e141421a82390276021c01680610a0a10d43808114824b00b40848f8d0276021c0308505086a175419581051e7a049407c826104ce09b483d9053211e0814187940f023d018619581091f1a041479e80350276021c09280f9005a096c84e80610b9a4294130826704da14c483d9053211e4284024830f023e1ee48c895c12146167484f921928a63a5c24980d71dd917362e690a104b64274030832b02123e340828f3d006a04ec03f8087024a03e4016811d10be1ee4383908f04be41ec02491912b82428c2ce84d3213d173612d909d02123e3409d8083010e00b46f58ded24b501860848f8d021e04ec0418087005a37ac6f68061214a113c22490a1213614842ac9575286d018601681091f1a018419581051e7a04347e4813b00fe03e4013826104ce09b483d9053211e0c3c08f87b90f421f7ca9795d32b6620ea298c1091f1a043c088813b0106021c6f58ded28e6173212dc1091f1a043c088813b0106021c6f58ded04b6110421e84432142426c852947309ee1564291946a84b704247c681051e7a04ec298907b04be423c12d9053061e0984852832b021a3f2409295430f661ee43dd88390fbe204ca0c90a326de04ec03f802708f6121477694f9019950660848f8d1ff20764a28536f88461074009943a8a635064847832b02123e340828f3d021a3f2409d853104ce414caa1813b0a62099c829820526de3bb403f802729f2032c14981250f661e5c1164531a6de3bb409d807f004e53e4066847b214a175c2988422a8334dbc7768027027601fca7c80cb0526033423d812504ca09b482990a5040a5062a7cc1091f1a07547fc536f82123e34a7c8ff903b2428c242936ea9f33fe4a28c13b2823020c03f8200a7c70d5420e536f80960cac0848f8d020a3cf401a810d1f9204ec09285310846175c852826704da414c847936f23221ee4aa1536f827601fc01380d7107702bc74b453182123e3419581051e7a03e41aad41110750cae0848f8d020a3cf40868fc90276020c03f8087024a009c6f58ded00ca01740aa81532142423c12f853106560994136907b213a51ac82990a50bae081439185590a0a050c28e90a306aa3bb40de8091090a02e43d8842286ab0334065847b05265062084c13b0106021c6f58ded06aa14149b7814d029e054479e908f214204242ac53d98f5654829b7c3550a0a4f649b741158862026421a4113822a044a9ecd3d92b363f226ebc08d1bad4f661aa85092146142c84e802d0276021c28284312a663bb423d93d901f206d49ed93dc86ab3fe41aa81a31e790d561aa90a102a203e49f15231854648c21aac355211e053c7fc813b010601fc07c8201036604dc3e087b50346571a6ebc0d701510d567fc8133027601fc1aa909922e20744013802b00320084abe92ad03460bf408b43558276097c83d826520a6081413690a506aa021c092802d1bae1f1c3f2823128a251c42ea909d29f23bb26ebc0f9027204f40a681b71e7a041c7e44355a13e0d540a68f3d03463fe21aac35502563cf21aacff9027601fc043812501f200b41aa954101be036c74b8eed2802375c0d981cf03ba) (ReplayFast.packedGroup 6 0x502607d9408ae2f453cb8ac277070d483632a920cadeb1bfcb7a571382763d52b88c56b1a0916f641f85bcae1f0ff42095385a29e47449c25139a2724e2ab86c4bd0d215c2e26086550d215c26335868cae0f195459e5705897a329ab81c57519cd4f8645888af241e44bc9f057018ad64d629c2d3850ac559ae32f966aa9631b3ca5856ff897a130463956fd89822f9a2dec6cf0cb616f28d0c5430b3d219e433915123415bee91988d9103a21b426b857d0eba18942b156f98c960b0ab7bc56b24d95bd6217853cade715d425e859eade3105424354838c920b1297fd3fb25fd22a63a683868c3722a430d862129061d12b77c80906315bb6b0e85eea3330e743209198add7194c3a246ab8b521aac98c56e98852100a18dc31b1189581e23393038d1a4c0c2435353918a22fc45591b926a5216eb03885a847b09e411e56e784ee5b62b16c4672c5922a639c88a91156234446293e091271b9490944cf9126133c94256e58b66183473146a78e021a9a1e8c3d1236d5b8e167868eadc3481cb6fc64b05895b7605882c8adb709f416456d98cf6119c447566988d659a2b6bc76d0ede5b563418596ada708ec1ae53e1a7c21d12b25c5ab2c955b462fa9386a6eb3a5ca7482428dc304cc9ba421b8dc2086c19a55d1875a5742b67c2ef0d5651eab66c6fd2d755b2ea7c81b0ad930f2c91056c781ca0332b62c20b0d91592617d9648a29b0f0c8a656c3a1da43c438390c6ad831bec36456bfaa921fc2896c36d0dca44b2b5ec3250d915aee3be876ead7300fc01e8336abdf0564af756b7878e5ad210dc21b0432090a89ec3df22794e0e0b98585270615728dac65723695ad633c91b6ad670f7cafa56b18cd6194c97f5483a90622fa896c3b122595abe1dc8e96aba3574445350a183024282170c25d05c15ab62d5846b2c955aae0d48e28a8930204a2456a98b221dbab53c7492d4b47d41f956a387c65a8637e876cad3f43bc77e81c31f455a763b383a0a93b0f04a4e569b87820e1a8ccc6fb0b22466296dc2f307724b6ab4cc3e32245595e07d814d2cad5a5e1f296958b265542288c1330a2122e645c83f8a5b70f6c96d412f85e204bc1b98332ad2719f42f4569185a65882b40c6fb0d0a5a02b47c88110f15a361df88a5914a20a4b32568b85a65a2ab40c5912d015a2e3378690ad13010401f85d2ad0f0f74b3e56858aca58eab41c6852d030f943b9429187820efc54241898cc24c3c16682730522231a0c3c6b705f20f548e6818924a2061c8e4567f82ba489ab3ec181269159ee59f82cd174518ae8b1862aacf32f141208d008d4f19fc2f4462b8c561a9c1c356778266089c1b2548d8be259da11ec23d29191b7637b86dd06ea1ccab3bc3670e6552b6a568d00881716ec20556758db21ccaa3fc6b128fd4b8617992e0ace70f641ce4b6d96ce17cc5b656718d661aec399566fac762efab36d5d5199d59ae233888aacd319ec445566780a2014c2f7566585a60fd2b31c16d0ab959865c082cd1625597e5ab82cd177d59760b6939eacb70f1499c5659878a525698791f52929595e9dc8134acab03f408f56538bf21b9c385565185f20f5c9cb94dea92b0ed4a4a560f87ae583ab20c5ab2c8157ae17d95ea903f207c9d2564f87be4cfa1c5c3bf04ee0e2ab26c8872241592e339888eac930bf401845ed8e0217b2b23c24106b9591634384a685231fd41485643877e4262b20c6ef115558fe33e86f90bd558f616b83f4ac771a141f0912288e311c43485633ac662a8c1df8a82ac7300b40c556378226062ab1acaa3074e29c2b19c3c1078a2e52b18c0ed015d58be8018fbb03723dcab16c663111558ae76b81c31ef558a67698f770386406ab13caeb05a62a0a906c66d241958961ed827b073934862fd8d20ac471bd429b48b9905222e2b10c66f0d1d587e30286f38de617aa74bc3d31d2d585e578836d15252c1eb0b8b0716e55876029842d0061586e17c91ad2542097c121561984d60baab0bc2d7059a2f4a99fc701267d34462fc8d10ac2b013c02681f8960f0b4c583522b858248ac164561380520332a73d4e70c2a173ab08c1810739583e8ab86412245583632b8290ac17039c1755609a9be19048f75607910e176a903c687240d581613d83d90741580e1e485850eb158061e4858523fd4bc694284d70afa4bc446855ffa39e57f64478898abf741c41468eaaabf3220c44085bd050e1a3aafbc15d029157d6120870128860d742f883670e15523634082c1291a17aaaf9c5f10d1d57c613d918aa9030b4ca4055ef820a0522af6c5fb221557ae13c823b041957a632c86d30b79442e337910aa65711a49959318a7cb4f942f355e784da185aa40c66b0ca2179c2fd9480abc70e9432895e3102a523aaf2c3b1059a09cc951542fa7321904a1755e3842209d4a52521f8d02510c12085f1243d572645f86272b9146862c2817323fe1d6431386250d424682af0d1272886577e22b8430abbb45648d5937aa2ab19e4169915523fd52a6a54868eabb71fdc46552ffa5fe46da910d47b24424df2a47c2ef0756523aa1cc5b3287144ae2c7912aa6af1d0c9ab40a38c8e028a88fcd73223d217e0aa885e9b8701c46e154a18ad25282959c0532565526e1d2949a815b1114056519d8ca64672885c653221539ce0da8e72aa930e9caa45231849a))))) (q (q (q (ReplayFast.packedGroup 6 0x48ba693c04f00a614f268dc9eb13d200c2681d2d7017133be36d93c0999f551c8a44c6580a6556256acc6515aa15e46854c658ad615b45784c1f8aba340a5e7c2272db92dbe235888d24c214ea59cc8d1229e2ba61e1948e902b553c40a95e48abb15742b585690ace34a4667923b19dd15765b7855d183e349c1db9159117e46e43be8bcf1672319457493792f213196bca83dd28a92ce6693877d18ca0eec59c90ef2f2a2ba25e7cd292f125e2c1e18c648abb349c5b7855d18ca346c96d9687179e4de45744d1b9a525e2c1da97888abb2dbc693966d2f26349c5b7966d077a0ebc13a8d1b15d20f2c0b98bcf22da5d342ae4d1b9a4e2dbcb3683bd075e09d4330978d117e46e4bca87ed1a365ab466786830efa1dc2b36c3af04ea452c57497892f1a22fc8dc9163070e1aa4932966caf1334a4bc491ab2f195e562c8859319de57a46675793878634a2bc8c8b3179d5dee1d78275079a19e446656fb8dda5beaba6c86d119221bc919977b2f1a0e8c8ab974caf1b5e343a5577b84e209ec5b78c650cc20ebcbbd5553aaa61082bc7c46b2bd24af4246578d8cc22dbabc5d78b078e2f3abc5c3c923662ba2bc4d1ff0eb2478c8fd86790dda346c6678bcf23fa33babc3c45308695e1616582beaf071a743a3453b8dde14eabaac6eb0eb9031623780c5096157fe32b95fe8c571cfc3a388c7117e18acbaa474d8e9a0e32bc0c0ef26214fe62d985b10c25233646697810d3a4fe2bc0d1b70d2e2332bbfd23704855df63298746aef71d1c34e838caef321b446b886f24665d6abbbc267043d0bfe17f827f07415dd684c8e9705c514ee339853aaee709841ad5771812a00c2bb7c679078e1d72ae4c27527f70e9c1c352ff8d521a8434d83a907864fec97f95c90e8d5db6893824109420afabb5c6e3007e00f419a525599764952bb4c4c10caa5a2a9e4d65724351f6610287d927912ce60b98b38aecf17d491e536da3865c6a2aec17326da1aa42ae523b8efa4aea912c4d702e6158a3e9c3cb0aee1f4a8b5c6a90ac51f4e0b9846b22d61f4c8e8914f0ac61aa491d51f5a61e47d4912523d8dd248f2bb2c3a31d2d5d8e22b84328cbb16a432e56e78e7e5b9aa5dc6e729755d76bae85a2aec309c48e642e181ce0ac41704ded839e37b2bafc57719815d764249318ae7f19ac37288c7118a22fc4408871225e1a3c38583ed0bcd0f4633c83d0ad672204b9f53078d961accb59510da3724c1a32ec65d22195d6e1e18e20aeb319e41e391feaeaf46ac8ff53bbadea10bc98993bb028a47aa710d1ff0eb2189c710449b8c96126c1645677acee144abaac2772cd12ce62ae86a916715d4e0428200a77303ec0a693b8aea316048fd485b90b6144aba7c5f315c55d361d48c64ae9719ac8ff5735ae6a4b1aba4c57f24ed5d1e16983a9077e5d168fb9290ae87164c8f45741897a5a2ab26d64d10d54e564649394ac8f1acc3569646ae7f0fbc34754c58dce194c2fc94c4a6432e7c91a485da6420e9c166885cae7b19dc2c08754ae5f194cb4883a92d1934562fc85f31a2952fe36d8730a57f224c8b0c4c122c145762538ce788aa10d2629c57719cd269e4d38c5298c3483c9634c5d8346140a618c65f0d421a5c95f926c953b46ec8ae875910da1a84b7b49a79862269c54e856d18c23174b9784c1297d530636a94c0ac6f53e4b1b573b81e20baab9cd3a702755cd68e1968aae5b026c0c556e18b1647eaad1c4612b455b361b686d10e1548562c99214a2bf150c89a515585ae4832631c57118931bb49094b8f878e4552592c6f70e65269e6308b8f18c6269c62486ed0ae23174592866b187f0ed48af4b8f98c22e3c61f8c5f87c65b3261fcb8f18be269c62485430aca164c61f8c532bd246e49e6c8730b412e3e62e8653279a5b841f28b8f2e5e231c440968b098230c2b70c6530de21dccaa88685187e2e3c25e968b1136483cb9753cd934e31242c98c3f18a6135ca5083b5164926a63728754934f318461889a72e5a318a4d3c9a723ae314a4d3cc3f0b1e269c4d495d50e06051c6318803171e30c426d85370a9a317c37296b711a2483c99b8c609007051c381858f0d0e03241ef913d03f25b84b9a823b046e5cdc9e688030a6e028421386c7058a22541af573782d2022422a845f09515cd61ef858f1002466cae9842904fa5922b70c0c90d0e03cc07896e0ae5b1bec2c883e32aa230fc62e8c310992195423385910df6554461f84bd2d022e3cb96968b1132314c3c2873d0ad243dc724848b0542223ab99c4db0a9a14dab98c69b0e895cbe43f8b24ae5b3174335866f18c65a045c7572b8de21dcab94c08d016d5c9e22d8041009a039c920411b82aa03f408d567384f60604b3943378dc60cdab92c367264d5bbe8ac83b704225bbc4625327877204c43719326ae47083c88e55e989ae15ec9325269abd249a498c572181f61e52b8fc4691115219e1e78866ada31974b6856e58b625b92b56c73d2d5952061e39480ab9b0244ae6556781b2559aa6cc56b29b15aa637d96a8830f19140c353878cba4e1aab9c20b2ae551a6024946886470544191569388d211e22dec5f50b7a4b8a41fc65d0bea4e1c41f92e2a9631be4b4942a7a8060a9aa53c0c922c9194632885fb2962529cb8d571d90ea167ab8dc66d097a1a323ffc8510ffd5c6657285f915d5) (ReplayFast.packedGroup 6 0x16c42db803f2a0e0224ac4843b1c6a1e3c07095d71bdd5ece1268e3d1c754f5e9eb824704925e6e6e488071bdd4f5e06a8081068638ac02487e70b6216cc3c7979b1c7655c4a83872b1b9238dc102844b28e238d40748d52882f376c02487e70f8200d435b86c50d7a16cc3578d83029a03eca8b81390a0a5eec6f782492f7e5ef404080d52f664acc3c78d531c660a7420b93d6af7f053407d81390a0a1adc36286bd0b661abc042816b256638dca1f8e32af671adc36286bd0b661abc04080d501d24accbd9878eaf7b06cc1008dacaf7706cc9f68dacaf7309a41a091d9068e0ac47158d831aa60704a8b57b7809209343c753ff8092011c6ed83471b0538f62d885b31c7a1c9c3064b6d844e4ffc07883670d6e1b145b653ff86ce056c9ff57b581be035c71a8d53009a459abd9ce35087e38cabcdc43b2f36110cbd8ce5f1c655ebe0a78e72af5b069470657aba56638cabd4c17f23911b5e36b86d516c95e9e2fa85f3183d5e9634791c32ef95e8ebb5898ea66705cc2b69332915309d44545619a84e5862bced79f1c814f4ebce8dae9caf395c227844d1c8d395e9e98e56af4316c42da946eaf3f39342eb8de0af3b36842eb8db69e1719643698f0b26315e6e224844f1c6d5e661349556af2f398c71e85bb1ba5345e32286c51a2d5e560ed917097cb0ecc1d48be4af271b0c35785029c2734ec70684751c255e4669a8da30512367abc6c0e522e15e2e37392e6af1309841214837a70e20dc4629158aec710fc3ca551d96ee0e9c636524980fe01d492452e585860f9a940c15b1ba12db65b6835c846f08dc1374189876a062272fc5b30b6a148421a4e59a5024a4268bd25b073d344635b86c50b6616dc1af889727fd2db66e8836086330bbc1d683188eef1dec3bb498b80f601cc35b86c30d8a1af435781a303264ac23bbcd170d6e1b0c36286bd0b6216cc357877725d218344c592e50e56509c03d84611b76396472882010b3a397c0c981d903ba069c0d192b08eef345c3bb8e631a220ddc5b682d71bf60bac0788dba9a2f1adc3628d171316509c3bd978b06ba0d846e88dbaa9231adc36186c50d7a1abc0eb81d12561509e2d885b30102509a9e5c669292149ee33494c89a4716cc2da97629a2316cc6884b6d8b6216cc5b64d178eee1dec35b85b30d5e1cbc7318d119a2217ec2f98d229a2316c42d98d111a2d347e3458dfa9a271adc36282b305620d7240acda91b4a0fbc6d148078b6216dcaeb47f39b6e54746d147778eee1fcc3bd86b70b6216cc35788150c1a099cbc447f38eee1fcc611880718d21b1435783b906611dde3f98c230b62344c2d98d1f06ea1dda3f9c3030fe635743bd85b11a262dcc1088dd28fe71dec4038c690b62344c35b86c5102a17c4bc5835d07a62f4c3f98b72900f16c42d986b70d8a1abc403877b102a18344c5978b0e620d741b084630c2236ec03f8dd183ae080240ac5b11a2616cc68f86b70d5e5e32403c80705960d9cbc885b11a2620541ba8c2316e6202e17786d704ea0844951880b063120562d88d130b66347c3bbcc1f0bea1dda403c5b11a2616cc68f88070c1a307c2fa8dd0900f49ec1b397910b62344c5268a4b0c761b0c32286c50b6e16d41ba950718461b5c1778b73102a09d41088bd30632201c8b1948f071a0ef41e0816d05820b145768d9f068e030c0d093ca9ba316c468997931aba308c6e8821116e55e4e1ba87778eee5b9293dd7910b62344c2d98d1f24f60dd460f85f50c1a3892bc8c3a716e549ee2d88d131aba308c1d2927b16e5547e086951eaf1b1cbc60f85f51cc5492631d864524924762bc5c6b70b6216cc357860d04c25e26398974d88c61842b9fc45f09a15c762d8971cab1311849fc4281ab12482c140571d89b61b7c9e056dd81e24f42921c45f24855ace7f78e8f0512401ab56c6612a9559b62ba922cac370b4c8555589a416061c67752a1a17241cc1448eac99df136c677520b80ee00f402092a107aa482c12f90a12a560dfa917c2cd05ae2562140d2a107aa482c12f870305f249440a390a1030253f4a7f9605074248bcae58281019e07caa62c54d0e594f3e1d4874a8ea359243a8516189ae4f3a887cf09090a44224dec6cd298926e688b910f08fe3c3a035c06b1371265e26d899680d701ac4d149978e0614f2035c99700d6014c026853f137a12a44cd8569096e143a4dec06b0a7e12cc28785670ad6267c4de89138df6136c693450fa9525c72035c53f0aca143c4cd89b91346265c618806b0d0645844de406b8a1e266c4dc89a3132e15940288021003e01ac01191bb122622fc8dc9277133e163428d96ed137a556691689a69227197c489874aa9534744907926d0d364b1a8b0c6670eaa45844d8450f8aca14fcaac89b929521a6c34b854d2c36267c2cf887710e62164897850f238e106cac454a98aca14fca54561b897a26c2ac4c9bd0df2269aaacc9b52ab21b344dc55598aca14fc4dc94a9a5f2265a4d4c67713511be633e86f92ccd529e22a845f094d4f969039787294d4b6e36686530cd61b9496d93e507d20faca5453e5a5b61b34329866b0dca179c9f296b311a94b6e32986cd2e7e552a930c03f2b113aa601684309d2b3a5475483411d3d48ee08f800f042d48be0a3858f07aa473417f82812c364ab4b7a51498ae215ac66e4d2984e6)) (q (ReplayFast.packedGroup 6 0x4466193d3068e369439987071989004600284b30c86105431d80b109562c7427f8d6109e234f46db8db31a5e036c02286b70b661abc0088ccb27a617d466a83470e6500460aa8035087e1b4c98c8f0b118a094cab180690022040407f882f083e5904ad34d3d8b6216d4699c45d08252c7658e8004968b0ebc3a34b1d8c86105431d80b1096612ac06d80450082191436285b10b6e16d40d384f1032606a40d180a5073e104c039808708ba262c0188b0d81f21b142d885b7043e4fcc58e8b451b8e373c58695631ad20d1c6df4b459a7a386471282532ac52c766998d6d1ac60a345868b45075a2c7269ec311161b2f6c5ff83af1619347e7318d1f1ca1344e6a08d3f0b3a350a688c7770d6e1b0c2d9918d0a7a32ec9294b6d9c9611fc7224a2d945a2db428385091b092db6721850d1b1118b60ad862c866712042428e408427503405341e188aa397a0e2cc93186e05cc5594095820604da002c005012a35ba0bdc5b30b6a5e1a04ac1a31b59001600280951c060954128979a800b05ec71a80951c06054c0028d8301f6078408f81c501c234446f741e1812a380c2d885b7060646020e2c0fb008e38d404a8e0302a600d42d985b50f661ee43df9191087610fc71984350a0a04e2002c17b1c6a02547018153006a013c6ae81c50f722db40028d53008a1e3c3ed81e11b920c3caa1811f1b2a03e40078213066634f4146819d1c190cce2db85b500765dc20f0c0951c06054c0e287b902321b14357957106060ccc08f80fd033a3652002c1c50f72013c04a8e0302a616c42db80051b9200fca8f8d9501fa047c1818222800b07143dc81e11bde05ec71a8b6d1aba013c04a8e0302a600d41879543023e3654002800f2a3e1e3c01d87db1a7a0a2410941e1812a380c4038dc92a8636540f08d132a812db604a8e0301aa038406d80df1bde354c69e8dad16da024c0ea8ddb0562032a0e2c17b038a3742715c25d056247626e8c17b1c6a357404a8e0302a600d435b86af2322012c02480451c66376c6a98dd1010e115422b91d91c6e38ec39982b10e0e37bc3458c1e9ba300d40bd8e351aba02547018153232201146a9804b1c6616cc2da84331cbe128471b859d1c71357621d844b087e5ec471b417b812a380c0a98119006a1b143578d5d1c7a365407e817b06060cd408f88070f661ee46f787a727fe354c02280d9232216c41f68dad1c5603cca028dd11b06559c8c18ddaa80b05a40ad9404a7ff025408c86c50d5e05ec19a88071bde380c2d885b701d20fb46d68e2b03b60804041821e82f736b471e8d9501fa0254701815327fe047c3d987cb0c76190c2d985b70b6a03cca258b6d1bb60974688824302b6344c1008d53036607640a39699012205ec71c93e51975512eab88dc91c7a365407e80951c06054c9ff811f0f721e846f7944b1a7a5626144943ea89737bc04a8e03034a512aab8c5b10b6e088aa25c3ef1c1950fe04780dd014d4ffe04a8e030b6216dc8c0c30f0446372271ec1931b5935762d885b3048a096471d84610c21025604a8dac9a471ed409d425f84ae512a068c08d014d02560c98094817b0accaaf409581a21e746ca825f1a7a02f404a8dee817b037405e950a812b5e6404a425f9b2a36b412f8def1a465eb407e80d10f6a047c18183111aba3722691c167012a03bc01d80d10fb605540a68e371b06117c29592471bb609946e481a51c1a0a1ca88425f812a00ec07e80d10f6a09a412f811f02aa053471b8d8308be491a12fc5b70b62575c6e483112f5902566d680951bde03440e2879d04be069c69e425f817a542cab840bd8b6216dc14497b4812b03443ed80bd1bb6025469e8dad100e097c6e44095812a06946d640958b6e16c4aeb8dc91a4602f406887b50c76191470683112c6202546ca80fd023e05346d68d832dba0d0c1644d239c7a348c6d64e3d84d216c42db821e9a4703443ed80bd1bb637249f38d3d04bf06a4706828d2a21071671a80db01be354c9f38d3c817b071471a825f23b202f407080db1bde0ac46a941c5887638f205ec0bd068e360c0a6825f23b20d049ff80350c7619148c887c52f72545cbdf82c5036656ac6d640bd84be476414983411c560d1c6c185b10b6e07143e287ad230237bc1588d53038202f423d847f2bae38cc6e48d2304a638ea8c0c3411c5616c41278dc906720c9c1f58e0c838b0d0471583471b06097c8ec863b0c8a5ee4a8b8def058a07140db824f04ae38e46d68d951b9238ec072952d007e38cc8c0943f1c6d03463e080d1068e0d046c18e2b2a2e06dc6d6957183263652a7ac26d0e565622a02c43b0d6e1b1435e85b30d5e38dc22094f52f5538f62d885b31c6a112c93c8e370e5655c220bc1d5040103466ed87e70b6216dc20b834301a238f471d824d280a5eec116550781be1e3aa02ce2b0d6e18ec3b983c70eed4f5e0f092ea81a30d0c71587e70d861b1435e85b10b6616d4068806302aa36b471b911f03b254f4719802727ae38ec39584632ae14f5e91885d71aa608cc072940481a30d0c71587e7006a16c42db93d72f66541c71d80d12f770814bdad3f11b910346a388231045a354c2eb829303da03442508e32aa0f4f5c1a18e2b02ba013c02487e704da541c6e4820528e208b46a98293053607b40658def002e024cabf8d3d08765ed43c7550784da) (q (ReplayFast.packedGroup 6 0x193c32c86532d1228a200cc019002e006c00e8d870daa35e468d94d31401362e13d807500f20bccb0282eb03d20b126bcc6d5288e23243c48d7913b612f4a508d8989aa49ca6bcd2d91af1361e4b889751b0b135ca504d83874659ca6bfc999135a267432984d7251e52826a0c3a91a8235e64df89c11392135c6bbc6532941350632f8469279e22fc46491b90f1249dc2ad8a0109aa35026b7d63b0aca242c47a8041007a54ac4788d63920a242c6b1887f11b9358e48588bf237249dc4744d558ca61d2a6a8c6b90df615642814d41898249ca485c1b300ee01d41008d5107b601dc03a807900f6355448583a307c207e4178819d2ed60d9c6b78d41136624d450e83c1229535066b18d409adf26dc50f83c102e63efa6a0c6cd1a81358e02088c911961e2441485a126160fcc29f83c12686136c4ce4d5d837a06d47c14d5b9dba06e475c4d5988ea375a6aac3db03660eec9414d539fce0c4480443db87b60be49b04d51a6d6010401e952b036601dc03a82011aa226744db89ad0ca6006400b818b13424a243a588bf23724b244c94d518366010401e952b0032005c0c583c100ee01d40d982010032052401e803b003a010403d963b07c2165c7428f2520423de46a7814d01f654cc24a90232b3a40926a7cfbf1daa3de26a5c5690aee23d26a4c98f05e25e8a6a1c64b0591350699b930f122d34fe1dd81b09a5f0bc4bb549f38cb2198449449098d9a531a454c6611151162e04680d704265ca20fcc58b011224244f981f91a5d34ce064868707be0b1415f864b04824f92697c0c9003a15946978241086a134c2544d2f81920f7c2b295d3057e192c73c920683f324244f980c907be15940a3913d032607e24f9c58b011234bc2c580890aca58ec4f98569144534be2b5857513bd344e17582be99ab4c0428149098b1602242b2963b1212288c2bc88f492171b8c17896b89213162c044856b0aca58ec2b689088b171594b1d804d00a6162c66a89f522ca265c51283df0ada242a66ac0530aca58ec2c5805119aa242c1ef88010ade2832688c051009e1b1c35c8364932f0144026864b0c7e0b222c5c9970b1615d44ee857d13c1162e0298051009e1594381853d0d8e0d941ef8d110b0a162c4f04d1191de160447b499780a60144026804f0aca1a1ca1082c907be265c68885890b0a27e2688c8f30afa23da66ac583144933160748cc499931144b874cc588a650c2661c033008a53ea659c1bb2a412fe61e483c1172d13ee27484fb0d912fde1878f5296db00142029792824f049c4504b1d87f61072516c05d0269262e9d395b2912f110c8c840bd81ce02f2408c5b10b661842116c00b04590cce136922282fb012c0248ddc828709148ec8dbe802320441b74005912e0014bd084f100222c740c981a703460ccc042808708a2395c072804d00821adc31d86450b6e16d40be82010062076c0ea81dd01864a4ca7b8773145a47646888de31a26392c72a8d8b1cba35e4126803301be05549694011912e004400280410d6e18ec32186450d8a5e846ac8193034e06a41998bf71a9202946a7839f00e60204042898b1aaa12ac8e4820103ae07640a18d511ab61dcc1c18cbb08fa30f258ecd3d0009225e00280111a9616c42da8d332f42225a498c3c3134d225e27f8db71b6211346b093e71a6a037c498889702a605546d297271b65225e44b8d9f1c56368410280491b6e094c01b80410f1e1ed458e941b1b1d2c767158da101ce01342db85b50136547c0188d7f01f251a2498cdb127ce34d406f8d611b6e113444b8d9f04a600dc02680410fe65e444988b1d2a3e17dc6bf4b1d926234d46b08d8f2a161e7c3c9815509e236ca44bcdb7112e3694bd086b70d5e13c46d987330e0e201c3f98c1e912f16c42db93f088271b0c36281d5039e045a0bec04d0d861b14100817d03aa045a199c5b10b6a104a034c1d52bdd0046002801100d2001444b85b308f646341998b6d016216c42da81a70826262c04080852b852c360a6940882fb05f41004897800a11ec22c957680d316cc23d918d1b5e11fc0344011800a16c42da8011161a225c6d74b0d800a16c42da946f161905f60be97a8961b00142d885b51a66068c0d380b117ee190c31d84ab163a036c02280410b6216d42098073010e116c4c5819303524aac68b8b0c97ef16c42da8896963b16c42da8e41112f11442094011800a004403481a31a7a5e8472684430c86105431d80b1095619142d98d77112e38bc58e8bf72f3a378416482a317552fde1a38d8703820caa58ece2f0c86105431d80b10956381c58e83ed1be52c767038d771c9a010435b86c50b6216cc35788071b9a0cd41878bf917ee25ccbcf85f504ba2ff4399845b2495225e6bb86430c7602c425586c50b6616dc3578b1d112e5e746598e07100e373419a830f17f132ce2d989e701e201040d3949122e12c767268045016237cca848257163a17dc1a18d86963b13c47038e4d0d6e16c42d986af1c8e1ccc3838cc92f4e33123d7c161040117de0a6972082031f943d740ff81e645c2034d7a11b61004620a80450162001435b863b0c861b0c2d885b30966036c21f84ab163a13c46d98d3d1b6e13fc0088d611afe14e40aa850b2e4232cc2fb8cb480232c7400284b30c86105431d80b1095634f46db84f11b661adc2d885b30d5e) (ReplayFast.packedGroup 6 0x25b491e86e30e1522be03b807b11f51cde1ce8285003201dc03a807900f607e4a2189c7245a1acc4e7470b8e6e2702365c3671a5d0e762df82850d9617d42f8839d28862842384c65123564cda365c39d003216fc37282850d961c2432889de8e130e7400c85bf0dca0a1403b807500f201ec0fc86cb245a1d641de80191422224c1e189a08d971b3c46986b310e248f449289f709b623c2359c8d1241e4c621cec5bf003215ac1ce86b313de26a446b87892e051ace35983bd07a62372359c6b3073a0a142df86cf00321b942dc803d008201e403d86cb11f217c430988af0e121c2c29f8367116e591c28148b780321b9436395f4915f00642b585bf0dca0a1403b803d008201ec45b88af110644349c384d511da140c47dd1fd0ab123e646e86b3003215ac1ce88f92dee21b446b922d288623ea47cc0190b7e1b9414284d5288623e4478922d11f523c646a88d3110621c447848fb9262006247cc5bf050a00642fa893091bb1acc00c82850b7e15ac1ce86e50eb2235446988d1110621c48e8914f2dee135435488f10be217d4a2188dc91e31b3c01e8041270e1c2429f850311db1b8c4c648ddab92269a365c6cb003215ac23488d123a259742af46cb803215ac91686ca912709ec9cf82f923fa090438095d322891b2e1ce80190ad611a414285bf0d9e1b949cf82f902da157c43488712bea28ea359c937073b00642b582850b7e1b3c8eb92c1237648b41ce891d125a47f4490439d850a00642b5932b02da52a445885bf0dca1b3c8dd922d227e475c234839d13ca1acc4769443260e17c448146b3a3524e7c4cc439d850a00642b5932b02da196c2df86e50d9e5c041de91bb245a4c6c960839d0d664e7c36583af10ce47f447d46cb803248b48fe89a68d6700642df86e52c0623c21cec285265605b426a8019237648b42df86cf25820e7497f89a723fa26721cec0c900ee00f4020807b04f658141ce86b30a0606a42ac858f03ed16fe1428019139a293c3699319117e44bc2df84b713da28742b592c1245a28148fe8a388b7f00643a7877900320a1452789cd263222fc8dc88c711061b4c32d803d007e1b2c2df8f39080e28742b592c12396143c07e885e8d9700641428935149e273498c88c90f1222fc8dc821113121b8c50e856b1b125bda142c8dd00321d3c39d8075007600fc020807b0d9628ac4e686df0ba61dd43278c1f09a60a1449a46cb80321b9446e874f00ea00ec01f804100f61b2c36f85d30eea193c26988f9139e245c4e486cd261e19ac9fa88c5117e0b2c438912f25421c242ce889291f31cec01d803f008223e44818a45050b19ac2608ead20e64404727868d08e60a14afe49038dca00f402086cd266e231445f887123721c2491e853f0a06135426d96f713ed23e649b892f266e19ac26094b68d97237400c807900f627143658613145e1b3499b88c5117e21c4897923d0ca227ec8fe89e291eb15ac44948dd8be21b2e020803f223a28ac4e28a2f266e22fc897807700ea01e403d81f9003248b4a218a268ca315d44d4459f8be217ec2fa8a012716188a00cc01913aa006451186510032292c2cf8a5114ae1b34365807700ea01e403d8469258e231445f88712372237435081f90ab523764c786e3007a0104384870b0a7e0d9c28186c72f45194600c8a4b0b3e294452b86cd0d9601dc03a807900f6288c23492c7118a22fc43891b90ca21b7c0fc8a310c2e156ca2186a125ce28fa365c07700ea00fc020807900f617c42fd911d1465194600c859f14a21b3403b8075007a010403c807b03f2156c26a86a119a9167e00c8041007a54ac5058a2324fa263c4ea92c910da23249ad8a568abb16a49274019921600642ae859f2d2e240c485855d0032167cb4b865109b623d447885671ac5194601e804111ba242c2ae80190b3e5a5c28186cb0dc61b7c47188f9120a19643a288c510e2194489b88f091bb157400c807700f61564328c3e12b61167e03b803d008201ec3568d508abb006401f80410b3e237450784db0ca228144f68a1d2bd221ac436888111924c64515911d0ba617c4327971b0ab919462cf8a0f09b619444ed89df0ace4b0c4df4651941e1ae432885652d06352a328c59f11ba283c26a86c709b6010400c8d410d9a1ae4485803f0ca244742e985f10c9e1d14a66936d142d350636696b92ed60e8c1b38749118a22fc43891b924ca27dc386c5430dd21c32507c8dd0b3e00644858077007a010403d85030a7e1564b40890311da1b346a592f911d123762cf801912161ab436586e30dbe2374b4096830aca194450289ed1456287432c94d28ca32374b4185652d02194450789e313f627cca694651a63223243c486512616276a328c65900ee01ec2ac807906fe194449294d31241194601f865112f227dc108836d0a86417a328c3b50cb253346c386a90ca1237648188f511da238c47c8d4b0cb2533435488dd0ca30db4b77459f8032242c48289ef149e5a0450385430dd215bc522803f008212f4328859f145e21e488e86df0ba622042f8864f2e35006634286f11ade0f94b4b80192d05287e8a192c88033010401e952b0032281c50f89ef148a273c964886b1102455449b40198032277c50b8d4124fa25e26a0c4bd0cda1b548ce892480331b6c6bc8565008200f4a958d411afe360c6c580189af3)))) (q (q (ReplayFast.packedGroup 6 0x644a28653003a511c46388812e81006e78890ff0546423200bc0770032005c4a389e90cde27bc32f801d288e0b4c463888109821a4200bc01700322564336801d12ca1b5425c919d1219005e00d84b700ea006403c82e500f601dc2668017019e007401d803d059e0a84144829d1cd100f6331827300ea006403c82e50cf6119c03d8077099a007401e803f1bea3cfc82a8df1062a0c443a9962d1136231c34887471489006e497801b126d0a7601e803b007e39c47488e99061e0a7c14e8e948543291432f801d0daa1ce433d807500f601dc2668483002e0064067803f1b963b8c05a88ff258e231c45f966b2dce0a844d683dd20d90a5632a829f05424834b6c88988037195400e87390daa1d1425c86550cf6119c03a807b00ee133424180170032033c00e801b00f2231c45f884f11021a4434685f10e7612246ab84152db252c414a82431dd11cee25c8655007a00fc14f8299053a5b646ef8e2d1aea372c1a0830f1c0901de03b8483852e292c52b801912d20074a2388c71102442c2f8803f0082120c88e8a3089070a5c00c896914ae511c46387f52bca24ea03bc4830bce01da241c077003248bc4974077abaa120c00c8965120a0f1400b8075019601e4174801d00ee00f401f82011e3e3fec76891751fca070c1878f7306863fda241c01d07661ceca2388cb10520fd400e873b288e232c41484830de20ecc00c807500f20ba403b803d007e0ef4b4a82011e3e3f9418783f88e77120c378801d07661b5400c8959119a526c39d89ad078a532c47f48cd803201d403c82e9003a01dc01e803f2baa080478f830f1fc91cee1f8882518c22722241c01d003201d403c82e900ee0dfc241873b183d120e03c807706fe007400c807505d2120c4ae873b86da1cea241c01d288e22fc8b1807900ee0dfc00c807505d2553c241873b8efa425a241c683003a0db44d9877d2731007614b898f0e7657544c38019127a0b4c03a807905d219bc4c686530e720a5c4c7803d002e0074020807b019e25c426884bd2d163bc485c8df111361df4a958975086215bc85890b509061d9c3a982a121511cee14b898f0e76238c00c8075130e24f4169807905d201dc10091750ada25e239dc019127a238c1e28075130e0b4c03c82e900ee08047fd46b3a14e3a7414690588bcf006491782d31219167e00c827704ea2432239c59f218a0c447a3429788e6006403a803f00f20a5c17486b320b10a5e14b8a4505a6179a239c297148a179c1698297119a49f44c68937119a1acc14b8a450bce19e439d801900ea00ec020807904e6195c10882e5145e42bc74e8df90db220dc44d89cf08e61d4a466c297149e24dc3728297148a179c33c9481225a5adc517898d11aa1b8c4408837807e0104b4485d10c9e57ca359c74f0ef5184eac2879e8bcf006414b89648b3f0c2c5fb42978b3e006401e8041052e184c45f912f128a318c4e0952b139a1b942f383d1079a23a490589928c270a5c2cf86530cd64c6430988d51102006401f8041128a271488e85f12dc6245a309c041007a0a5c2cf96eb0d9a2734a9586970c26484a14bc59f0ca61d3c03a803b007e01ec26984c1106e1dd48398ead052e231c99b874b051a24d214bc07500f6167c269803b09821d3c41b87751d5a01048808473007e41cc727866b0d66194c39d80191102222c34686910be216ec88e8a2b12a60a5c2f348378b3e19ac3598c630982194c00c803d008254ac4a5927d12ea1b54b9a46b38982194c00c803f008223544688881241e1a3434886b30be244744a982cf1251167e2cf89870daa00644ac867913924b1c45f912f22c61cdc4d688cd14021bb441b48cd8032256401e80412a560a0460f88cd11fd167e46e8c1f0d9a1b94371801912b219e44e4874f007e01049638903117e17c4897911d0eaa194451485710b3e27a246ec01912b219e44e4803d008254ac500839d142d233637283d0916f1bb42b894d4915f0ebc46648378ae21d5239bc3cd26f91c2e371927e8d9f484c2e9d1ab2dd516fe8b1912f0af20f3c710428586ce39620fcc56b2ef25bda00cc285003200f4020952b0b7e281c37686cf0ba624dc142927d131a01e403b807500f607e400c874f007e2ce410889b7273e0f4c0c089050b320f2483745d38b7e00640208285007a54ac50386ed0d9e235444086db007e28bc522911d0ba619ac2f8864f0d1e0b5c49b46cf80f201dc03a807b03f200643aa866b148916fe0208285007a54ac2df892f0ca61b3c93e874b07463a5c58446cf80f201dc03a807b03f2006445f912f245a24b43678c4912411b3e00e95e100f201dc03a807b03f2006450086ed0eb20ef41e18893135916fe1428041007a54ac03c807700ea01ec0fc80190d9e16fc91689fd189228d22dfc041050a00f4a9586cf24fa006401f88d511a222049079159130619c42df897d223a17c48e789868b7f1984142927d0da64a44bb285be8d9f1984142927d00f201dc03a807b03f2006483d94430be21b3c46a88d1241e45644c3897d0cd61b4cafc92908d9f1b3c41b8987189225d2367ca29189227ea2fbc0470bed1ace36992c68c2715c42b589f68b7f45643a383af12d50e7623492f0850b006401e804100f201ec14285b90b7e1b3c1ce87370be2184c48b89cf0d6619444df88af261e49a4462821110e2) (ReplayFast.packedGroup 6 0x12c2062c5690ada15ac2b38565145e1c044fa867f2cce126c5dd8a8523c210bc0a3823f018a26ec29e449b8e0219fcb339443224e09048fe842b159e0f7c69980c90936133425649f58ad215b42b58cbb158627d45d883df028e449c1208681267e10b44ea80c32db528be5e68ced14822b9c4018ccc945b1c1451685f10d9a0bc4517836716ba253ca649495118a19b433783bd10e233045e295f523fa1ba46714a2f945e19bca648b5c945f1c0417885d50ca62f14b3c835d077a0f4c62d83a90e8e232c414963d16b928b668586cd0be2340493d8b5c945717c430294ad1a0d28a632982d323ee1d2a513c2cf2c41288e39e971e943b194c9df8c62942f52cc3964a1187520f0c8db8a0f91a2453c505d20f0e921a748ad49938772264a503c30113592816b7c9574940317247f749fd87660ea45ec49fb820606dc0bc47dfaa220c443ef87b912b127de0da81030f4e1efc5169520909b1bbc20d86730af611ac26b884d090d005e00b924293e7005c92d49ef802e52424f6c0171a2d27a600b95ca93cb005c6324751802e1d424f1c0172775200e00b880293bf005cb9b49db802e5bb24eac0172c91061e00b8186939f005cb0e49cd802e491a17bc01705ed272600b9166938f005c98b49c5802e4c524e0c017225526fe00b93569377005c95649b7802e4ac24d9c01725550de600b8378912b005c44a49ad802e47aa4d4c0172381269600b91c88a57005c29549a1802e45f2018c0170061022600b80888fb30a243ec499d97360b34598428785160a1c74849999d4e0a248354993802e345c4a2498f8e825b024c6c18107ba46621ccc017262e1b1c98a839902da0ef49a34989858e55524c3d7572ef9260e459977e92fb3b840e08f8692f3053c09a49758ace534a4b8c65f2e6923c60b388f092db15ecbc7485d877e21724b5c56b153925a636a96ee8d571b4c35542e589720b92408c4611021202e1d5880a86331b5418c49658cc22d124aec0e52f291f6612387d889371a1c24d4959829a51924aac0fd2a311cee074873a92a710f458e407588de01d24a7c3b52d59224e1e988929297091cacf44e189c25ba24a3c0d72e512516371931e92831b8ca4c43318dc60cc2355c7390d5524f639e935292771b8c8de49378daa574249ac73d2cd124c632b94a48147190c051483180a2370a00cc56b2619003600b846304d6492a001c47510621e7c0548003001a0062497c1c3029a03ec28688cd1acd24b6b1a83a9076a297a0e3d029209a071c7704929a41e453c177947b0c3e0e1a492c6fd028e15342c891f29243005c36d818723e20604a5a82ff238104be32283a082230d941ae81112bed04a600b86f70dc60dd41dc967d025e04a48c392af029124763bd904c922f014c02786f50a9a46fa488c6310c6e12aa486c1c11efd1ab635686b10a71242e2858530920b3eb423f8fb0920701bc036820091ff014c02690411dba11fc81c48fba5924af445a48f9869e1b2219ac6e3066923c6a7f820091db0574a9c942491bb0bc446e48e9851650fa471c5750ad22b6246fc0172b452376381938c919b1eb441e80b9001a1072442c3fb087a103241bc1d902491d4e01980d70f051cee24980cc8e17136c37a926e8d971d0c17994da8cc71c0c2998539028e166a2f3c08100fe18522ecc5d9110a121a2cfc35b26e60d7a266c0170c1e459a244c7130e3a044a241c45f1cf1102601a80331cd90c563368881109e12e4b0342e588ce19b424342a18dea1b6ca62429d89824b242b391b910e6468214bc275074e5a6a142d02907da404a03dc447081101e601b93ae80ef054409b407584fa031c05240418c3a1d2a01fc393021a0d9201ed1b922c645a201dc01701124904135872e80170a8ca38800b017d007600b804f24cd006601c8475088a4bba00bc01d007a006403b89410752005c178976b06ce49f44ae8075007e254c01d8e58807f007403a803d003201dc4a083a9002e00fc02092390c9e00ec2cf80792a9501d601e801900ee250403a8017007e01041e088df24fa01ec4a992390c621df4b51407b803a01dc00c8017007a250493e895d05e25dac1b380750782237caea894707521b8c32c9291118a21c4971895522e61354a50894e80ef01ec01e8077122101ee03b801700f649f449a407b80f6007400b803f0082193c91c89f280f700741df83a904ee005caa588bf1196458c414838705da5dac1b383f280ef00741da803d002e01dc03d83bf134a4a4493e88c713662204af689ac80f701dc166801d076a00f400b807b134a1b2c72c407b80ee09cc166801d076a198400b80792a964a4493e8a2a80f3005c45f88cb22c620a41c383f105da0d9cbb5407780f20efc03b4079802e1b8c166801d076a198401e89ad0cde20dc44d920f0e9501de00b82cd003a0ed4330807700f21d1c46582f1105253bcbb54079802e0074366927d183d01de01f8041002e1b8c2e885f1059a00741da807680eb00f400e80170dc60a5c00c803f008225a44dd83a9077e24ec16680751462174452585f100ef19bc41b94c911361a74b8b4075852e00644b4803d13760efc00e83a9002e0c0c1428d48807b1c2c00b403b803248bc2f3892e803b005c93e801d139e00644b2807500f62914269877d09820b4c85c401d803249c200bc017139e005c03b89bf1392)) (q (ReplayFast.packedGroup 6 0x2d446798ced04ea427218ec6c7060f1b741ba85f112750c1626d84cf183a0c1418386ed17d231146004307860a307426d830718022fac2b88c0f18c61304a5e88d6860f136c2678c1d060a15ac18e88c3060e301218ec4d5221a22fc4b78bef0ca61d2c1d1839913f90c1e26a84cf0ad6443445f80190da616fc60e8305060e197c1ce88c30e9619c433c83a3063a26041cc8b08863b2e0483d8622860f30445f888c3183d0c1626785bf253e136c36384d50daa0c1461f8bcd19be32442b8865f258e4d6446288bf077a44bc3aa86210cf222ac5e082ef26c2315a182c4cf253e139426d84dd0d721b1c26a86b1060a0c1c37586ed063a15ac6188c8314a2320218eccdb14a23362183c6d500320c1c2b88309191e4b1c46288bf225e48b43aa86210cf222ac1778cab19f241ec5df43098ba6318a183c6d5003231fc32f92c7118e22fc66e8881225e458c335921309820f442b285790aea1a4439b8ac519620b2c6998bb2860b133c98c88bf225e0c1463188c71102196427284db0d721ac41838c7f09822ed2183c4d509b6133c98c88bf237244bc1828c630cd65bdc51d89c3077a58043ad8aa9124230b2182c4cf263222fc8dc8c1d09ca13ac26d84ed0d721b1c26a86b1060a1bb466e96f719090c1698c88bf225e231442c85b90daa006435582ef18ca1ccc1b383d10ae248b418e87550cce19e465585e90bd6105419c8513060a16640d9832b07663d347a985bb1e610c16183830506123d42183cf37060e419a18ed319117e44bc2b8922d0cb21b549ac86ab05de0064462885910120e8c0d4819d19460c7445b86670cf232ac2f484150a260cac0d981b70b323f0a655cbbd26d6269a1e8c3d1188d328e1848f2d0b763c9a632d319118e220c2f8938716ad29463028a50983b133c2df84e5183a31863bd9370988b15ac6184c1d89b6135460f8c1d187f1a5c3768bcd19bd30763358c1d19be2d642b88c3e983b15ac88688c3117e21fc59d4bcd8ad64c34a6c8c31190d227e1dc89c48abb0bbc2ae44cf89b61ac426a86b909ca16fc60e8bcd19121bb4653921311aa221c649866b25e218748868899195613ac27684cf1742329c3bd93052d21133e6498ca70cd6133c978846b18f631144e8936b186e07140ba88bb07be328c3bd872d21f63d5c87985f10a8a516444f4c45878e2e849b583c3186d30762b8856b19c12f3635884d50d72136c27285bf179a49b443691b911ae189c439922d077a307468886b90d8e4a1463191c70cf2188c6688bd1048222ec0884c1d99e22fde26085a2979b33846848d050dda1954260921311aa22045dad7090be229463bd872c8b7f16fc26a86c709b629442b88bb511ae1e249854bb5a38e1b942b8922d0eaa1d6433c83bd176a288465f8cff17864d8462c83cf11762b5a5dac6e50ae2150c5d8d10d279929463728a0919c232242b596f710da235c313973d14a248b41de8cb90cf233ac5dc9361189e4e0c45d8acc8b7f1b9426d86c70d9a2ec45da8c7f13f2197c99b88bf225e19441e88cb1188e5adc1d483c3176647942df8cdb158a22ee12088ba976b1b3437285430ae24c242d043d1976a2b141e8936b17652ed60c096052d6e2eca5d8c6cd0dca135400c4b4b8b2a495495c4b458e061c048ed4b39811e05e258ec0fb2a312ade06b950a950b00cc06e919094fb0394a964a5781be56ca528c6e50ad61d52527c1bb0b1524a61d68928949756c4b4a8148948b0b5c1668b9c947f16c436c86c893eb1bb437589f5050233ac37586ed13ea0a0451f8697169629149cf91f5176929160c089f58dd62b944fa939f14fa28fc34b91f514d529064658829118e2204169910b291a0fc24fac6ed0dd62b1c47e86e513ea27cc6774a3f8dda1bac51f8281078e46cc5da4a3f8dd60f1c9b58a7c947715ac313875923fe21b48fc4a398a3a28d60ec95ee9467077c91a48bb8cfe4f5421580c907be0b2413e827913aa00c40a0964e87131aa41c446278ad6235cba588c90c4e22ec8fd875923fe1a5c30c86790e8a2f4466891fd19e122ee2b588d72699189e2b588d7269a15ac46b91ff11ae23242b586190c4e4dfc3ac46278ad6235c5188ceb0eb215ac46b8a31252a28f433b8ccb10062b94313881d0d4622ec519974b18cd28ce9b59294946319c4baa4a2f84ea19ac16b96bf2c1927d6571828119d11dde1df877693c711a48cb92c6926f1a74bbe4777875218aa062c5650ace15b42b480c50e8258ec3bb85b30cfa1fb4b4c94df077a278c55b8a77152e2b0449b88dd1511278e2b2867d2d3215b42b3846f159a15b42b385652c7619f4b4c846f14f2537c54c853315911dde2b280c50ad215b42b387770d06537c4d395d52c7629f4570853315c91ddeb1d8cb517562aec14089a7198e332c299c3bf075228a2062c5330ace15ac676856d15ce0a044d380c50aca0efc6928937183a26ec3bc8ae7028e1ddc46e81311b1a0cac6be49bb828e229e38197328a6703142b4856d0ad614cc65d8ac3050231141df8cd7075228a46694533818a15ac2b3856508de33cc645865509825a2c44d920f0a6621fc67b453388de2d42109d599011a084a266c3f524ea229a237c7010cfe599c8f0842f271608fc24d89bb08de4c4c25880e92621126e9c591e104c208fc21787010cfe599c4f185332dea05140af89ad002e) (q (ReplayFast.packedGroup 6 0x1b8632e86e08d4719749b58b228cbb1974382877d0d451aaea2d93a48cbb2d4c3aa8b4916ca0ea49b4865d09ae52849e78b43117e164c355475596ca0ea49b4865d0aca16442c68b5314d22d0c0b983c108d645ba351c8b315fe1a8c5b1884916460f5c91b8b6105c618343aa8b5e90932d944598aff077e1a8c5b183a90d9a1a7e40c88250d3d206690787488d472d844598aff0dfa0b4c17186a307ae2c8c5b283a926d2429cb469691077617c43adc6e306ea1cba351c8b315fe1a8c37e876d0c8222cc57f83c5077e29a48f78b228eab17e416990be8dc30f5c59141c98392234490786e10e9507260e48a690ae21bb4495922d238e5dbc5af8b4311762bfa370c65f166907265b286ed0ae20f243ac88d1241e072459193cf0c3228420e4c6ed0ae20f243ac88d70f1207249858b62839307243708b64839315c41e486ed0eb2235c3ea88d910521bdc0e48aff171e2d82370c3b30bd62c420e4c2f91d2e0f4c9cf83a302da0fcc37081c88dd30bbc1d283868dcf28ec1e483c314d20a04591465d96c62d9437383a90766197459146e796c21ba459186e716921bc49b38aff16ca4da42a686db0e96231c5208881077a5a2cad884bd16851ba65b08b650dd258ec57f47378b4621243a546e9877e28a2373cb5316ca4da426b94a10e962d0c45f86830dce537c59146e796c22d943788533007a2bfcb418a688d5700f453446a385262d84171961a8d3f59945b0465d962217ac5b1465b8326401a2f5c375264d17a620280048ac315845348281169253645a940198ac22344907892b0dca1b345a994d900321d245a484d50e06264c2e9c3b3162115862bc81b326f648b457f831d16bd1576178837506690cc61078367066113b65b984c1167d11c6335827505ae0f0c1d39549145e4ff444c847087a322fc9e7431d8d0209ec1e98241273e224c915809b0591004e0098230862702149944307835e06a4747903308ea4112182c26704da0cd2062c3050626174ca8e80c5060e0c142e98caf259221bc919886910b221ac4408567062631b418e84e509da1ae4358855d07a230a45bb82751832318469687790a864f247b043d18b7221c41e8954f0e0a158484d455d818a0c1c18285d3195e4b24434831318da0c7494f84d51a3217a42ae8c288bd3031418383050ba632bc964886f24660c4c63685e915e6306413a8b768bd30c142e98caf1a32196c0628307259221bc414886b0fea0c4c63684ed0d8e2ddc13a85eb17ae0efc166828f0bd20fc2310c367066917ae26e84db253e0c1406283070ba632bc68c8b770bd60c4c63682750cb64b2443587f514b213b436380c907be188419b95eb035e067403a89a88c43083c8c19785051d17ae964886b08d2335c47d865d1a4a57845eb45d3860a0314189830709aa139418e85d28bd30d9c10783348ba7159c2f485d317ca0e622e9cc3913fa2fd436a82ef0ba517a62b385e910fe0ed446483990f1231849858cac8bd32cfc59683a907310c1e182929f063a0314686831318b6325432f93cf118a22fc8b185e9182a21c4463888109ca13b436385eb1a020c1c67d8b5d0c42342c51586dc8c43150c4de8d06860f1b4c18397671a1517ae182929f063a0314686831318b6325432f93cf118a22fc8b185e9182a21c446387f509ca13ac26d84ed0d721b1c358862119f61b4c18387791a162d2c2a1923d0cfe440c2f885bb0bd6460c83a46219a1a0ea45288b5d1a16341c13a8a2d2e4624c22f4c87107521b1c26a86d505de553c35588192c822f1467d83bd1a0257d483d8d0a8ba724f43a445bf8caa4f2a2b0cd2b0ef613043348655142d0e6632f949f25910c4e9b5830507320c4c65789d91746271c8f78ab526f22cfa1ccd36b060a34345128bc5138e47bc56c937916b90c4e062830509b613b435c86c70ace4b2443688c90732013c028806d14b249441b0865f266e0f5452a859922e20dd4795899125820c4c3a54399818a4b24435888126d60c141cc8bd72ed234aa267c3d512410f468af8d2c87330314964886d1192159c32f89c709b61d2c1d189c52346064c2cc891c818b0c74182929f09b613546458ce319ee283432f839918161b540628c51138e0f4443688c9258d0f46234926d0ac215b40b691cd159d031636a82ef075a1d1c462893d115616ac062439989b60c146718c8b08d233dc32f8a0d253e137426f84d5073222fc8dc926d0ac2159465d856d018a05b456785d50b56227c1e88c51177619d413b888e873b111c206439989b621fc5a8431d8732136c18284d509be137418e8c8b19c633dc32f8a0d0d3e1a5c61892c713c6159465d856d018a231c45f816d159e17548b183d1073a2eea1e8d3e507be192c4d6823b2ba50e7633a954f14465d846284399860a1ba41cc8d0b195a0e746964399860a0e646578d0d2592159c8dc887317ee34aa1ccc6ef063a1a8c18284e50d721ac43bd873106ce0e646808a5119f625a45ae43998dde159c39883670d4630c46528a51073232721cec56718610e664b48b3e863b0c1427284db07320c746718c150dd23184685439999ee30a43748c611a590c7626d84e5060a0c745fa8c8b0dd23184656431d8d2e0c1494f84e509b613b426a865f08d24b1c61889e3117e159c0b68c0b141a227c628831d19ea1b9c062431d8d721ac418e8ce514a2) (ReplayFast.packedGroup 6 0x496264831302621b8c181819b243230c421d845f0d7e1b1c35c86c309be03143418cc72e8647a43b681250aca1254827825700ae45dc65d8ccd81b23b82663d21908be330636e877c997700d42fb8f6702363e0265acf650d6a3ee2487c2d705a6243a658d57f287530fe1b8801c8f7704c43718303187e1a2c3dd8cb10326069c0d493630d8e30a47a28fcf1d3e430c07e88ab11d132c63dd8c3f0d16403c3dd813120261b8c3bd877d0de21ccc27884e52aaa01fc655c941194716dc31986c526aa0cd2287c5670a1d225e025889698a340346488f748f7730fc34581310dc60c0c628815302461ee43d087bb0326069c0d493630d8e30a416b83ef1d4650fc7e94c458d160b2c75690e911d21b9a3ddcc5102a60c0c09187bb102630fc12b8ca3188a45e2651cc5102a60c0c09187b90f4230fc6518c1d033a32ac7478fc701ba0b5ca854cab82a60c0c09187bb1026095c6224ca382621b8c0d78c310d8e4d8a64ece751d0e324622485f698f325043bd4c6581d22b3a630c3ef202d314661f868b02621b8c63081a926c61b1c6288c2981e630a2630c6e31e5e35843be877b0de21ccc272894098b71e7473e4c5187de3d3a614c4d3159e30a2304c609029130fe6029011180a04c41818255187e053c8278f2d02761eec4098c458efa1c141b74c3f980a1b8c6db83ed204e3e146dc904f0efa1dec37887330aae1534304947898634864a1e8c2988be140a60ec2f126c5302e0478b60980b0bc40d4936286af075c37188dd06ae270a600c6fd05e20d72455c79f0f6e048244fcf2d0bee3e123bcc8ab113d1ad6ade85588a7b22849db813a8a6f1154290815f0ab1109e2138c0b1b79109e6058c1d084e1d04323863d1cc2167436b86a31cb6129c25694a702d213d4278805301ca073c0ea8d7d1c7e35c40448d9d1b1a0914023814d1056069c6a34427884e5aac3a08779084e06a470a854d1c35109e6058537084e1d0c6004537828e30fc60283a30d6a1afc29e853708aa109c69386c10e86068c61493eb066e09944f48c01925a30c46008e6098530e8c3608c28986309fc7304c29a24a4faa602c7410ef65aaa213c6470c7a129c21384ad186230a43608c04987f1d0435a97330ef130c635f86b502b605a429b4c298c8e18f4ad584ac983b394c605c7410ef530160ed80e5235a14ac8cd4c018e822fde2b6975e90571114415413f888a0fec09f4be588fe17143d889528153037c3c187930f4e1e7cacc84b701512f36145858a978301240228ece97772eec5e08257049242025e0cbbb20f2093484a4bbb8496096412a907c976b093412c8ff097673fcc1259010971f0c34188905a970351844424b73983e130425e8c7896cf353c0dd81b71d7123e628b88f896cb2d946ae8d5a96cb3b147b381c31f852d8e0ed93bc925f10fc23e892e96c35ce40534b5f82a61e525a9cf451e9e0fbc79f476b8de248543b585910cfa10da5a5c1b5065528ae2428a2a8ed71dac0ef876c96933bcc23f90b2968726e4240847d1e0d266675b847f1eb51ace3598e9313312cd67a48eb71e325ebc78a4b2d8b1644ea591c73f04ee19bcafe968a96231984139873908d619ec588888b10d6231c932869b261d2c46352869929991e3625e866d08d6121c3c696ea95ff2274b8d4acf88b2134a562c4d725ba57a255ac3af04ea1984bc1838694d305cc8dc9163265a44ca52cc5f92975295637185b30e02525a46fc16701e6237a457c275115d29461f692a294831b8cb5e4a2f8cc25dea516c4db0a96140a00bc04d002d28ae06b892e9453190c31d84aa944b009c0a080ca942f11fcae687b1083d028604d80a10589283e0a9830f2475002601a8008941b1724a07956e93c703940ee95330942584a3d2c82f0f4927662e49182886310c497d84dd0a05270ea3594ce8583142c07d885e807f3a5c9cf82f904f60f8437e868506ba0d9416082c9007e05740738a4b259926f639c96ce903f0f048d48173103d13361df83a50999264e91f83f293235bcc8a386509303054c789496f92de15ac2b88b4692df2d742b38b5092d34294281492b81ce0222490c5c929452476027805106b5230e028826101111b861058222850f0a1c37048ab8ad615c4600489f982a159c6054873851a21262dd801890334e743aac4c1097a30aa373cfcd1fbe1a2c7f146e1a0ca0a2475146d78dae15e42b9856d19c51b5e36b8ad90ace2b3a36bc5710ad62b12351ccbb24ad09fe2ba856b0af22ae20e4c61d0d36156a00ccb5316ca19745b38019077a189c436856b03922c8c8e5816d0d462c44179827f25c11a8e00c83bd0cba2d9c51d88d10daa0ecc40c461b8d2e1d220e4c1c916c9174e2bc974a8ac3418c860830f1e9504a6a2291830ab900665b2865d16ce24ac00c8b6303922c8c0948b1107661b5c40c88d10ac1072632e8b6707520f0c0e48b49141e19745b386e716a500665b2865d16ce1b9436680191646284497f83c30ce219e430d93e116be2bfc17695f480331b3432e8b670ac200644688a69103242842e942f585ea087a34fc567247a1a2c8d0465d8cba2c8c370869f16220bcc9b2827f877209fc9f9469f96ca0ecc3518aff0eaa29a41e28b650dae1a7a3aacb5316ca197459181812d0e2c441d986d70e9222fc8dc87550b22164c5a495e916851d5632e96511645)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16625e6d03b1d1e404c819904502a6092c00143079d1e0c1c52b9044966b3f1c07e81210f661e9ca908ee095f3328c63c4a45a5aa1df24ccc0d701be3bc24b4c13b024605547c9493b84b2000a49cc26304d20cba486c7b30f721e9c3d09599121312e46eb45e99cde399c74d8e991cee036c2f4475b9cfe037c7ff47158eb61c523ecc4c1097a2a9a2f0c5e11db11d6e06f80db1cc91c5674480d71db11b06098843385e210ca34fc99916691a567e38ee1036a3e1a349c6f70eb5185e7ff90051ee617a622685f68bc3243481244a38e82052451686fd231d11de5b985fb2dfd10ce1318269066903be22c80ee88633b447b981c3200510461b091830c0a086a18fc6950c321a4a04fc6530d9a5e92004c09f06ea0022104c2d705a62bf2077c0ef196102b622e83fd199218142194009815a082400485f1018a22cc26d92b50ca60b5c1698b0312122bea056c2f1063e027c104800902621b8c0d481a718520cdca14850308c65104965945f0b72536c71f8d471c52394c14580ac863f0bc418f809f04121044004431f863e00240989343080a50a41788337074611da18fc009013e082418f82f1082305ac2318559259636f4a6d431f8012027c1368131268634f422e91412bce1a042e084a30d820c7c21884112d95128e9a18009013e09b48a085d5285208240988303066e06bc52a82411a8e37543ec8de6813f17a4272809e85871a1415d82c30946507a04fcc1d0352027a10cc2d705a62c0a04fc5e9041200240988219183a082404f92b50ca60e8c00485f12dca1d2c46388bf110244bc4a08dbd0bc1184616b82d315f11786b728b072926318c46e899c8bbf29141698af68b7f130425e8b2e813f307400485e9041204c4278819d013e08662ab92971b7a0bc438a8463060a50e451f8610813f0bc423182cb0dc60cd418293f90c2e18542e1821922e61a046de94db0d9215642f085df00de057c04f81170062100c236869e886310c430685bf228110c6340843088231aec36086170c2a104434087a3012e0bda493d0c31d3e0a2c49347bb85ae1eea493cf451d3e3bd466a8f968f771eec1f78f551d4e3e8c66a8efc8f773d247cc8ea119aa3bda3d1c6812ccd1a7e35185952099181e80f83ef202517a6104800902621b8c2f4873112d21aec19a8305141917a610485e90d8e136c9b183a3018a22cc95a865305ae1d2c16988c511922c0c57e8afb10e21e24366869e8bd304c4004934328521e8a2dfc07108220bda218c6bb08ba599c17b83fd08224bd42f7420980120824192c7270ef90826004865d183a0e8c004877b0e821eec192877d0e1e17a426d8209256a0b5c1698af715fa0e6457d4209983a1eec192877b0e820024098877d0e1e17a426d84df09ba1b0c13383a30be20b2c371868505760b5c49384a3043e0064104893b058610c459e8b5b16d62d3c2df95052591128e2e18219013e00c2218c6070c0a17bc33284a308610aee342874100a2081c8c180310b8609f415d83e1058911de95a86530e96231c42382d705a62bdc57e84c108ed249e491891b12720e64493409f84fa027c16147bb82621e8e17883348cbb1c943be4009859604c418187bb00122f3432e86e70f4633343458f5f1d5a03f406e81210f721e84622950b064e4a82666c3031d623d9406e80fd02421ee43d0950b11d20a2483b832721e11e8e0d387a2987f1994a0c45e98dc64d0c2f486c89863014c2288088979b064c3d14a2d8e8251e43b0946a9157237416347dd8dc604b42f4946a8f4700248bd865d8f76046e1ba877c801300240d4811a8a5f048c4ac81551f69046e32e81310f76002408d8cbb1e5e0c9c16583030a5e413c12b8ee11fde3a3cb5980d9011a029c3cf87b70fba544c090465d835e0022297c16b06e2005a08dc52f01d2035400481af0f760c9c181865d006a067466087a304ae015c7e39049089e046a3d1cfc51fda3a3476f80fd051222ac55b465d82623304797452f801206bc26487bb064e0c0c3d184d308a628b4618865d02461ee416e852e945b1eec004832709a6116488e8131035e3c6c7368f2d1e4e212614488488cbb3a3406e865c8f4704c4371815d187e1164281812d145a0314aea8148827303ec09c465d9fda3e14746824f05121e8c2fb452f986200d412b8897206e336c7be40cfad06033a004c1310dc6132400480f3185203143dd95d522e1049616b865c8013132418987bb026204940d8800908be13c426980d501d214bc65d8bcd1e5e336412b8f87192240ca5e6c343038e40a4770901f1d1e0a7c5e64cbb8e521df2297c45f092255742978f2f2056336412b85f71f0d14be3bd87290b1a1562004c125099204c41818cc10a5e00246639343159e035407484091e5e32ec6694cc78d7247a406240098a5e3304098812509921eec1818cc7018a4d0c56780d501d23cbc827825700ae407c8248e8f02aa113c14580088a5f3304098812509920c0c24a852f08123cbc66c8ccd197533667c2901d1dbe3a3406c8cd899bf0a2c068452f826206c418986e32a8a136c297934305e25e846de86c89977095c65d8edb1d72336e22785f69977095c0228cbb089e3a2c80c8f8119b30a2c66ac08d16c1334e82590471f0a3b7c28481c31619331e3418343224532ee61881230f72464454280d91cc930c60aa814d1f01) (ReplayFast.packedGroup 6 0x31840cc8fc1077624e41c89024840b131430b41238e821394183401180221c44394854d0e4a1b6c3a0853f001213d427284f109060c1c88e8f29201e410c7f5902d061e16ec5f68c03182e143c606411b8ea61e9c05d40118aae1c4439485550e4a1b6c3828741001213d427284f1060e12cc81d801102360c4c80882531fcd046e26284b32076227c49d86e7193a17dc1ab4011835e066c076811b025a048c7898f1b1e463c5c78e82051e42053c081830b00220dbc049940b101d048e373812286af000c7bd431384a209647f64307a7ee098cb62821c8587011c602412d80a2097404441238246354c186830f1fd1048e01a81230f6a13142fb889f2f6e3dc2008c12d1e263c847968f1b1782053c2268079002104b606d8eb282430e4c1dd411b848a2cd409040098586046c094812d0586046c09480090ef504a6072815b082d00263be87410586046c00086e30de21f740048313099203a49888a4b06861cca004c12900123ffc0948001001204c4181830708220d5c78f4411833a51f21abd00102aa048c3dc87a11f76104473f4307826206bc96a42c38606002409480010dc604c408d83070a060d5c0c981a71e8242e474e8fcd12d2037c3dc87a10585140e26480e9159e1254663850286af04b4183c00102360c1c074931119810c1e3be8131060e06a496a43078efa046c0948001001204c418193e7060e1d6c7ff8f1f12d21ee43d08fbb1cfe0b0e26095b2823704c4371811b058622ac0ad83571852132435f86c70d721b0c26f80c5106e47a21abc8ab0586046c0c981a7025200040048131060642ec6fe90b91e8237ec7798fcd1d3a0554091890d03760d5c85545e98bd23f2c0e08f6891570b0c08d81310dc622ac1898c29099203cc35c80c52e860802455c2c30236064c0948009115625f67798fcd036a3e52455c2c30236069c0948001001204c418190b91e823bcc74e890d12d117a60dd81b51f1d10462608a568587046c3be81a928f90aee02f89990bd1046e08d812d8252290208dc2bb09920c4c00081310dc622ac281812d0d72136c062811b28f2292a08dc11b0efa1b8c00081311156140c06284dd0d861ae436386bf025a0aec094947f066a4c44182806d05861042455c2bb09d65e8463c42bb801204a4803811b0efa1b8c000813112fa140c06284dd0d861ae4363812d025200249b18733066a06bc45582070576460c302978891571b8c28186c70d72136c096830306c20d74a3c814b1ffe3c7c09187b90f4222aa4bec0090252401c202800509d631e22d3c97d205114be40c84771fc643fc1c190f0825304a4134973b025209a4b0581292f322ecc00081310dc614bc28185a7018914be1718405000a13ac09486e3188a0a4c202800509d62ed4098812905e22ecc00086e3060614bc36489412b1623745a28349195655d43438d4299571a8c2ca91171e1e3abc0e38908988b0d0ca1283470c7a1924164452f9afa351c6af8e530b9e14ba5dac13105e22ed2602c0451d712ed60d795b7066d2ece08d812895f3433c40c84c1097a5bfcba38c7a863f17dc18f80451d7904a660281288867037c06b8f08863f00d4a814129a34a04a40988bb3063e10ccb05431f9e5e0b8c149830315f104a600086e30efa1dec37887330be20024094831f11461e24171868507c25cac155c5650b4504a600086e30efa1dec378873305c61a14b0c860f0be21d040989327254a2ed48c387dd1496206417881290aba0aac83d85c30c9a119425e84c1165e31d413a85ab0cd257fa5dac77b07c20b8a5d9c1af2b6e0cba49cc1b72a2d079e04d81e7031522ae73f8ffd1ab23b42373c153029a3dd2090cbb517650006272800902621b8c000845f185239e40908cbb200d0486000845f0dc604c400484e5185239e40909006860f067496a412188be134c03f813109ca13c43bd865d195500062728009188a32ec49c88ab1272311465d83070326069c278800902620c0c7a08e9d0dce03f409087b90f4220cc00090b892730c1c0d4813101e224e41754cb1888a1032651d0a72172425c8578f411d3a3f344aa80df08ea262a309cf3f216e42b484986131f21311660283068d831b0483f40d19d5a03447844c1daa36029c0468f04925701344954bcd81aa1c54026808891574b2c6fe8a54860f22ac65d83071481000685f90af089a11d400095b491570c1c00488ab0cba401a520c009200d02beabf80ae91570c1c2788009026222ac5204b3580a20222520c75b1ffe3ff481d8ff71e3e46145208e7e915706bc60e43078c1e2cd465d83072c321cac2718dbd11b91b0622697b6860f2cd465d86c110fa0c1c1758e8f1b7a2f3435b871711552f3665d8dbd09e21394371933106424474827901f206621cc7f74b35860e307257cd0131d1e411477081530b9e048a520c1530005242625e84c12805184e12c8c908b9f1ecc3dc87a70f42242405d43078d8221f4098819d0b9e32ec0988f2f1976067427883031f8e03f409087b90f420c1a2e7c87d09e2173c32e8f2f0cba0c0c7479013206641147e3808f02a6184cada45cf89e2139465185cf1e5e139463c493b9e5240ec7908f131cda3cb4793814f1275173e65182eb01aa0204b05887d05c60a4c30786e306062be41788335166a06cc5e68ff5055e460c0e385cf0c6a290481f85590de2)) (q (ReplayFast.packedGroup 6 0x5a40fb932e88070aec49383ef0c1109be0d4800284730f5c9d9423785ae0b4c57a41f7800605a41378591019607dc97b86f92c7e08e44f441f7800605a413785910196164c3b381d3014a1df42aa8403089a07fc26881b30a7e00241ad891d23da55ac4f48237099e068c5a98837065607dc5848f9c899f00243b044739dda3e347e48b4b1e79113600180a504de1d9c0b4877d0aaa07fc102440380120eec48e84ce84df575413742c39612130459e8c371936578c5f9426f8586000c3be855508061c442a687250db6029423981a7086e07fc2689683001209bc0ed83dd09ea13c4105860916124ad415dc2bb0c2509be3b986412c221dcc318968303fe13443a0853f001213d427284f125a211343b0826e8c133d3c86e90e71f3a439477c8ea3088628aa239c00300120644b2883ba88071df43888143ad060b8a052c00302d21d0402780a502861d9c3af851d2a7a043c1ae84030aaa182410092352491100e001816902861474052932e859f1a2c23941e194be0eb45384143814a013c00181690e820024100923500fe035407980e501d613d427984e509e206a43be865d0a9a1824a6785b70b6207844f68a2924f258ec07c948b043a050c4078d650a1e2d7c1678e06814b000c0ec81d70fda07540e6804f0e821df436d854d0aaa1c44b9595510c8218fc31d843709ca13c40d386c9080602944ea426f906e07dc58490c321a60fb484f420b8f262064867812385a61332060d4fd0ab1000e65d8002812700c44d484028007000c00480930ece1d7c060956b024654f4087835c8247002400180930a3a030414c86db02be032caae875f09e21d9cab5820b043a048c0f68593057e514c13792d10c724734a5c83bb0ec31e4c40c90cf0d230b4c1d2964284df002411140c18006057c049851d0196030212ed68f0d21032e39284e2818313d400180930ebe1d8c28e84f10ece057c02787410efa1b6c2aa825d2a7a55eca9c8027021e19140f093ef0b2e09bc06580890182522a065c07f046e55540658a2884df190c7158483095509762c985550db614740af804f0e82133c12e843709ca58fc1a8943884bb05042c981ed223a1474aae815f009e1d0429f800929620974137808909ca132407b81af11561b241a882bf15f2243480b8b0903ed09be027800904de514c1a884e50d9226cc0d788aa84bb55740af804f0012097404480ed1a7d097688e800900fe09740f786c5187e34fa14cc15f0ab2021cab5821d005651e4105c20b0dfa0d72049c65d0dc200240498003053255acb1f87610eca057c3a0947909be043c3ee877d0db6155430483072566190ca3b87f28fbb0f8c14c46e18a9a1df214cc0930fda0a6439287dc8533024c00484f12ad61df4388972b0c624b44370835c85070a0c14c858a8127024c3be4837909a20dc7a7830f20c9243680b884d906e0c341858f3488e711cc83444a38ca6195cb83417f8ca652dc44f412b9a2a348468740938006057c36d854d0e2213c4095972b0c76128c27a804f099e15542a687ed2aa210dcb95863b0c7e1b6c3a0800901261394364840313aa05fc69f41f797fe306c609884d1811024eaa88093033607da095c5550a9a1b6c001815f00121d9451694790c8607840959477094e36c45298792915735a43c98db0913f1b54bbe4837a0ba3d1418890c2901f012c02480451dcd1f76231921c882f0874a1684168dcf1b9c789814f1e411e4e25e96fc8d13183c344475ba04a403c1f49016805300a4b1c4689858e44a42ac461785a6433a2ddd63f069a45ca2cfc1b91efd143e0028d371bd637dc4398dc0859f0b3c3ec441188222b742fc8ada882317ecba742cf8d121d5486782cf09822cf4b648b0a86af1bf42cf4117822e2692071c2d7162d033e0db8fbc8127038c04980cf28010b0e33e9698840b04b41ad41958d0612b4254846d0869046e6a78b671d8a07047b340a79d7a1a2c760400380061df2008c257049e095420890608007081427883570a1e00443948725230a046c001903b205611242648cc509223e147468edf08f6412c046940709ea3cb2001c7250e52081427883570a1e00448c2811b032a000c7ba8f850d163dfcaaa84c901d211ec1618eb9014e13d44c04003a30a17dc001814f09ea3c82001c5f7008e000c2dd9555099203a423d80a709ea3aca2ddc4f51e51065608d80391d023a3473a868b193a011c0a78e891cda1e4caaa84c90f5603a423d8e652aca39ec0ca83ef1d05046e7438f7b20624034023814f0d1640b4aaa84c901d211ec76b808d014e40ac248902f2c5602e462d87a8814f0234019879302361e7c16780a68a1f035407080dd2aaa3a221abc4f509e2081400887290aaa1c94004850f06ae3cec8488f8b212a1b9c09d8449008e1ee42fb8079082241421abc5550022081428784f10e521c9400483571e3e3ff47b98c912009143e06a84d30eb50d5e2088356840b06ac102450387de4362226c6e10446105e2db86c888230914a758bba86af094412c90568627432c7cb90cd0892095c2fb420589e200443948725230a08147fb8f2120220b746284205840a004438885550e4a1b6c3a0800909ca48643f983130d91081627880110e521c942599185207610441ab80e10409104678f868b1e590d5e259889f0d16185a189cfff1efe3ca409d87b30f7e) (ReplayFast.packedGroup 6 0x11b427045d98ce6176238ac6ff13b506fe8558fcd037e42f2388ceef1d7606dc7634195832a43e235dc7d920891a464db839102351a261f380750ea118fe13f8bf68c170f145fc460983020eea303c14703e90f661ec83ba83c7078c14290068bf7190c31d84ac8b9f163c25445bb81be262a297cf0f28063aba051c0a31ebd140e34396df2ae90e5e1e383c3170d032e065839689cb16d42d986430c7645721aed56b25fa0d72268d04b20061a2c8204473a712185491c863514a9105e7dd8fc50d163f0217ac2d305ae2bea112c26305ea0892203cfc71f0e06e4826439b81d24baa1cbcca119310d5e23194e70c190c862319228863f03acad241eb9686443c4dc41e981b6038477941e79f0e41340e18ee0824b037406f90b8814b1dbc3b886bb272d00ee32991132ef9000600080030155000601d81970001028e1958fb2802322cc12140018022000406080a30076000c0ce88b3014a18fa05ed2d10821028e00887648053413c23b9044802300a422f921901460044001803b0de200a405e96d70ed21b6c3a0812526221994a139636824b000c01d86f1017a028cb6b874106ad004601480bd0de200ec00180a32dae182caab87410e56155c22f83570022000407983bb0c7d02f60018029017a11cc37886db0e5e5e643a0955500fe000427284f106760c7c51f84170a1e5e5c09240f786563d0205ec39b014700a42c984c8805302f43a0803b014607a419083570e3e1bc4001802903ce36ec08940298e8200ec37880a301ee07a43b4835700521c7c2cb826f03d500a638f85b10c0a044c0f3802886af0e5c272947325d227ca190c193007507ae33296368053165c014963719ce24420f4c0a30e56000c01d955d246e5dcc2fd40f78de2028c01d800303d648dc9b7872b2aba0c8401d80a303d6155c0f481d30e56118caae80f711860d6a190c26b06ad02f60cd803a8147000c20383210076165c27280a304de02f468f40a38db61bc43a081130d920e5c0514473833a00ea051c6f10db61cbc90b87690b2e079c051802909560d0408a440786420e6e37880032dad0c8601d819b007607a41cd86f1000607ac3b6863b0b264dbcaae87410db61cbc27284f106421b24ab98181033a00041b387150b760b8c3598f091d5a0234281439b873600ec00186f103a606440b48a331a3e1da43a092170db61cbcad6831f09ba50bc1a08115080e165a1cdc0030076074c14cc6f12dad082e5488a5d075e2a1a0d8c1b1217d07de35786c50d8626da0d8d07f0bae42ca0cac68b21fd03b60768f6b1d9207047ec40ed81da134475e40ed837606d47d2403b8076000c2e780ed00760b1cad28001018211cc001863e81db00ec239898909e213d4000859301da06c41f18003246e446c14c40ed8076000406084730006262427884f502d2069c0ec81dd09c61a246518609086614bc345819521e100ee1cd800309ea11cc10581b1007622cca86403b8736165c2aa84f508e6082c0d892190aae1bc42798001000609bc0fb860701da00ec03880ae8c0f1a5482293ab0d221a2c303872b209d1a4685384c113fa2aca1cdc55509ea11cc10581b12432155c37884f30002000c90a936f0ec2000c822879307c6000c9b79045219e0e6c3488754841713c427a81a709e6139461485570de211cc0018741041656942cb96d72b5a48d406a826f03ee0c7c39587bb194514be8748fb31d5a3f7c7af828b18150c7eac5872e841713cc27a84e51852069c2aa86f109e211cc001921503fe07640ee81df0ed64dbc1cd820b1f6644048848ead1ebe1c4421e84330bee0914174420b8002082a14cc0c100060e6c18f911d27ce0a640f9431f863e14bc88c4765a8be4bdc16182c70002000c06095a503b2077c2fd476181da1ff4038803a8e2343a487c83eb2171197615991de8c7f181c8034321947e4474190826525f918e655885f91559184e7e38f87036e40a2304ce9d1d621a2c75645fb91660d5a2e7c8b3014916fe24e8cce8b77433c3aa87932dfe0b4c40585be8ab3039c01d45039f663d7c5b08eac89a306dc77f4473800600049d583ba889b45ec8034407814612aa201c669134d0cbe05184ac8573230c15c80f6863f11dc3ad431387da3fe217ad12505ea0cba08bc6c50d86045a17bc2f722490b3e7c2904b03723f120fbc15f03ed0b0e043908a825704ac32988c10e950aee8158da516be3582143c26b125503060b580c084df35cc51441f78e82052437e946a81c72504a7f40cb8bf617e464b40a5973e51242ac401984d6582a001ccbb0dc2000a008d5812afe062a001c26f03ee029400181690012032c22686db040248d406a80f301ca03ac071963f2ad613d427284f1032644741618b53057620dc1898011050e140c0a980191616101c18f42c3ac7e55ac0ca85bb08e61a2c77d90691faa4354752829f0512293a0cac4c109a22c2c1da8bf281c7000c0b481f7089a080407580e501e60354036807f246a1c442aa86db019609bc0528741001213d427284f1032626dc97e911d059e06542b2876705860aec41b828701c65d7400c42c3a5fa4ea4201892d16120b0c1e084c1186d100e1ab829308e61a2c77d8f5320d2431475285cf2a5d0b3e21b859708060be416744d187660ec459e44cf935a12aa167c7930eaa0e941679053211e0c3c79e444d8006))) (q (q (ReplayFast.packedGroup 6 0x39aa08ac52b022907860f0820a876f0bc48924313a09a1674822411f82aa047a183c307202a0c4c80443ab8e261c740ae959283c307841d583b715450e5618896568727135c23594d687232204b85437d8e321c3c364437b84820d6a1abc6e3292d0c9e366938e83df460c0f74321a29e483c55a412b86fa04aa183c30707d60fa47fb4307a0160fbc7fd4301a59221b431342ff861e0a2458542bd9f5e3ee42eb8f88856f198413a874c814715e405142b5809a014c25442ad847e00c214fc29f0ada15dc65e429f95a615a455e420d87ba5aa2102c3e1230d07ee32f84b70e6d07c61e183c714e907263a581c90e91010697f83c30ad628ecbbc88d10ab6483c02041c7a2c606661df971482570dec0444121a3a61d2445f91b9225e22f2074c5a10f12189a065c8d11475028e2b58ad2805300a419380e9100e16c4051854d0efa5b9495d84771ca1028e2d885b30ef6394405180cb2dc9028e7288005080a1adc2d885b30d5e15442a980a324d609bcbcb96fe817b4aa4aa340a3809a1562014c0e9005202f4051851b0a32152c2a7800902420134073849d125604b413182e3055a031c1dd87430256060c1ca820d286e024a095c04d115a0bfc18084f10125048601480a30a3202f40748327033a002417195750c96265c1dd82ff140e0e82051c029017a56c43bd80e90146167c193854b0a9e0024090804d01ce24ac09682630256026caa082ad0776060c1ca820d09a210a4018412b81d2167cad8877b024200241ab82e301d1048600484db0a9a03a425481c70a3e10bc190904f0642104436f8427060e13c42e840bd81d2028c2cf8029074614fc05e85650a3a146c28c858d0ef60b8c15982b50a9a002419081210d2a413c31c880f09820a7a05ec0e90146167c01483270a9a00243be82e30d0e0acc15784a9095a4784290851f0c6e191c19083bb03ce0e4482794370179028e01480e9057a028a065c4c10195028e014858f064e173c29080a30fe606440fd40a381d200241ec40298a9a1df419380e90052146c051812b0cba0adc3b6859a825703a419380290146167c28d851d0a9a153c004877d0a9604ac0cc82e307760e4c8ee85a70a5d04ae2cf877d0d2a1f647d986b5035a3d7a051c51d0a9a153c0748009244e152c05180e703e20812051c0090c1206cc28c851d0a9a153c0748009244e1df409581a1014613145b987710d3e0cac7cc412b81d200241ec81f2805300242a6877d01d200a4239812b24220b8a239d2cf23be0d5e1dd82f9115904ae014854d0efa03a42cf854f0a9a152c193853f035a06bc27987dd0a4204ac3dd81eb06ae09fc56192bf157d00a62a68c5f00120c9c30481b30a9a03a4004877d05960e8c29f80290342179c0ea80a308e61e4c5b987710dca22e489a45e781d200240a381fb07b30f6417140298a9a1df430380e90a9e152c4958263050e1534278911d00510ade15b91de8b3f05a491a452f8b3609fc88b8f0f12123aba095c5230b3623e43dd812a88e7130425e8c7c856b0ad415785ee88db194c8e28d54889b194c90044098df61dba1abc1c703d609fc2974327890603a215ec0c905c50a7e32992b70e9503a637080e9035236ea074c1a901d10a6e7ae829b053e3baa15cc8550e950a1621f8a1683eb07d414281b703763b0a142cecd03823dba0facf031f5206d47ee41bf8bd21c42074c19d0dc206bc074412b84fe3982074c54d0256118c26d854f09e20c9c095854d01d213d40df828503ea1832142c1bf0256153434480e909ea0a140fa859e850b1bfc2a784630d76411420390070d2a146430b8285057a0ae42f741bf8256153434480e909e2136c27985230a6e06fc1ab86350d92002417c83ba837f13cc28e84db0936148c204851d0d7636f436488f905f206fc89386170c1643e2074c12b0a9a1a2434884c908c6134c2f384db0dfe13c423692bb00da03a427984f508e636f4226876488e704ac231854d09ea11cc348c54d0256136c231851d09a6132424d85e683eb411426081f48d1306cc09584630a9a13d40a384738a9e3cbc35a8f86864f09b4ac3832708e503a607495548c630fec21e842089a326b4b22444d8d221a22204c51d09a107d63738409208a401c79790131d1e3f1c7c38a5704aa011c3cf882b0f6e40ccaa18a00825706a422684c9271611ecaaa80e901aa1dac0d984f109e61b842a6845f243212cc1d1853f0a0a067400481f50c6214dc09587b08ed71134264938b0dc211ecaaa80e901aa13c42a784f30a9a117c27a92190a0a067400486310ed614dc3dd84110f611dae22f88050ed518c6aaa807f09b6117c968911d0c6218d431b92fd207e1b2428f947689a313443b747bb8a3a148c6de87ba889b1b840d4844c901f5c64577480b914223343e247b19d6244448828f1112a602343d880b8900b101cacb869483eb555426480e90b1e07d23fec30316191fce93184a88fbb079c13f8f630d6a3eda3ddc8f9038d1dc61b687928ed7104465a459fa712183413091e089a31bec3a088f8882f105c268868b0b3d1d9608d84950926556a13fc8e304fe2b0a3b0c66b130d044636381108eab076c4f747538cae289a238c65508e11d46329971a8bf701143a94247848e2012137c26f0bf504e60a6813884731bf411c45e58e56179238fc26714191386123957c88db) (ReplayFast.packedGroup 6 0x13be00284ee8aab00144a24097800a025a089c00502251496002958a8a1f00149c644e5800a51aa241c0052725109e0028940882f0014a5a4413800a51d2202c005286d0f4600293c0874300148c7439f800a1492194c0050c990bfe00286c8859f001467742c18cc2197c59f42bb87f6108201ec3a900790ace00294c284df5934af44223a2422ef20b1c1630652489a109cad1063a29ea0fbc6d50da62fb201ec03d07a107be52c89a6817b477c00280e7017906be1678b65278e105cb1741ab800a56420c3c0050e4223b20bec0d7042504461d4914c80830ea402040a98d720442022c045015105ee377885a828715ec562412d8cc222ba08bc251141d020e22082c0800b19140a1806f025a1b0c35b8005010601cca2f8d2703261b140d4839f034618ec08b8a3310610016002812c8287050c0d1812c8287050c096808302fa061c0d4877d02f5061eb0c814282fb069c096417b900e07ba0a1c12d028627b408bc1a701061b142d885b30c1a045c19b817c828706a409641178d8a16c42db8117044504b66dd80830ef9045e3199124810706ac04181170e5250d208bc083022e50d2095c3af1151045e0c38143034e045c0d594f5010601c42d885b7043e07ba08bc18703561914362814303260e7c0fb808300da01c41754083828605ec0798645010605a422f81a3034e045c09694872e7e0b8c3aa95d2822f04ac0a181a3030e16dc36291250b62069c11189ed0106045c392817c822f04ac0a181a3030e1b1489281ae810704ac0a1817b01e6109c40897812a4a020c0c981a3022e5212095c14302f603cc0c381ab08be1ca409581ae82f7061c4f68143035605a435b863b0d8a064c0d181a703ee09bc89288071ad248d43aa817b0ee6215470f854d0ef109be0a18555112907de0a181a3034e09bc2db85b10d8a4494111885503ed09be394872b0c6607ba002c6c30d5e00142028c5c83ef1b148928005080a37ac6b68dc71a76384c17f8e0083571abc0a18005080a1b0c62e417b8d6e1af40d541178d6e190c32285b72526269408b89c1082607640bd41ab83ba07640fb41878352050e0d584f50356061c24188ab030e201c0a181ab05c60e84159826f05750e866d58da507d236a20d7c9ed035d07be00285b11c4e398c6a288731ba506be42a8e26830f06ac6dd81430e5220520bec50f10aa21220a1c1ad0356050c24185b30b6a06ac0a1854d19ce117c31d864328ee06bc0ce8dbb0356050c2a688ab0d6e18ec32286bd0b6605f43b39597058a155c264955509a6164c03f87dd03ed05f62cc86b70d8a16c40f786c5066a061c1dd414383561adc2a6817d117200041d084e51b6a050c14f43a1915a1adc35788ab0e5e05f440386c5066a067442642bb8d8a0cd437f417d8b6616d40d586b70d5e22ac456872f0a9a339c2d88897033a22e400083a1230635ec0be88bb09ca35946da82bb1b3236446cb95011b350aee002840501fa0aea45dc6c50ece4fba1d0c6b70d5e22ac456872f117206ac2a68001033a19143628335077621341d083dd09ca0a7c6da48b9915a1adc35788ab0ef61cba456c1ab0e4a36ea455c1ab0e5236ea0d5c8ab0356586421348ab915606ac40a484d8c8a1b141dd969d0ef51bfe6d88a530dfd06ae0d58b6d1bca36ec39381ad000a16c442648ab835a2db20d5c1ab16d9212600285b11a76371c4248e248c67001420286330b6e09949aa48979b6203846d1485596124fa45f1484d9b3e36a469a88731b6d20de3438a0489a701cc03684d2872f0e5c5d183bf187112beaec9461095d1a7e366869e90571254264480f81e645fa067d015019e3dda3ecd2ed0fb12016a4594ec8fe700a400047dd829200ac08794ae8fb340d47978ee11f0e4bcc405903c8f77093444b47a38f4642e23d8c29b215641fc1518ef28f4742cc77990af17ca3f323c9c5e32f111e368e892648e9b40643a6901a8433086460f4771963215ac587476b971e3ccc1858f428ecb15a43c6474d8b3a405a11bc2372cc11c46a95918d0e151c3e453877c8e0343ac2858fa08dff1e4c9a044ad8b2a12b2373c07100de0dfc48e46578ace130450f425d85ae195c12e85a28dc3469c30e8afe8aa31b1c26a841b0dde21648d385508d771aec63784c1196d1aee25e93b48d6b09d439f964a8d3f17e4b7591c30ea11a4636d93048d1317c420a94b1134d197625b97048c8f135c2b3893c8c73141c2868f9e8c6f4e7c5db4635859a2d3230bc2272c3d10ae0178434855b1b6c39940998e021a9c04c842b055914be17c852e8c130b34139828e8c0f0b8c855453b8ce6106c4278887091a2f3c29d45ef8db626a4a5a4511a6e2461c29f85108bcf160423585e68bd31c043d188ba8a5f449c297933e8bcf5de48b584d08bb31b94b5a45cf903606622cdc6d90e59156687090df0a123e6a2a9c24128891546b3b853a8a9f21b446487d68a5f04cc9e2447787aa0be40c384770dee494228fd0ed1f46142487743158caa0c5228cc41b0bb1027e2fc809e89e71b544de44d18786508c8ff44c5877e4882256c6a321dd04be23b86c5025d05ee31d817b0961024e4d68092832b0654855449d81ae39ca23bc6db296a11ce17c89c7074110be132821c8853555cbcc826b0e650c4e1899048884f1abc35b873288230e9ca8543d99a220de2105c08f0122)) (q (ReplayFast.packedGroup 6 0x3bcc0ed849c834b067ca2e8f40829f401c1ca81b3001613f47ca814f1de6076c4bc87c10f6a1e6424e8e9d034a067c85389551e811276855800b1f2a023c3e8414f872a002c7ca814f09fa091403f8087036620c474e8979093a1f043e2847b0f3a330c2658dd7096a42e2418c00b1f2a06cc0d2819f214e3d0418696568fa317bc41841e3872a0d9c00581e28e3f42cc5a4847d03ba42f21cad097072a401a360d0b9287a42ba27cc4f91e810e560d4800b1f2a099482c81b3214e068c1ca8f4089fb002c7ca810301f620547e643e99e8210ec22f845908a642ec85790b302aa0fec242850727c5002e00581931f99002e0ad81290016075c9408081290a42e41f481a31e8237f4a088343212e054c77980eb1d3a023406a803501fa21240de90bd2a721f4405d829310b61e7cada8ab7215e06a485386b32a321c7c27e87b5217e0014360485b83463d040058343212e054ca8a47d183463d043e8800a9093056c094800b03ae4a04040948521720fa40d18f4101aa3bcc9ee87d18f561edc424883087d33bcc23d8481169242f4084852d1d51002e0948ef32156068c7a080b110e606cc0e681d9028e3f3485e80fd012206a4853838307d2216c0bc909700be1f3c3e883470fd21eb483f82bf00160a8c8f6856f171521ce85581a31e82056c10080d501d63a7404681931f9a03f4418885b83760e0c1f48179212e1f441a387ad2ada41fa426c461118521264aa944c8eef3f3407e90a71d3a21243db965512aa0c0c84b81e128c61dda424c79f0f9e1042418c1a9214d20560c68f40900b124497d47dd9f2a14243624777a14e0c0c188842f20b10d8e07d8363061e53c2219c26d1341034621980d10866307231fc9051d7d09fe31f827e8d33002460f4663878a5992328c6850ed908b63d38797045a02da2f7c38313f510462088b38808b023401980448b9f1a1c340918c8ac7150c60f44b18cc21c04aed828e894f013c94e43898962319425342dba2c605cc1e0838914d10a861d482770eee1a6434e89350b9d02b623586610d6a22fc4b2409f9b1a2c340988d7c813719a404f403f85ae02b459f803f2baa0b5c16582d315ee02b459f803f054205b416d8b1b2d0200ec5978b3d09460ea404d42dbad0200ec8d8962516662cbc1d184d71aee2cf2150c2d705a62bdc0568b3f007e5a0401d83e50d0a0b2c1508b1b235e46c459980b1165e135c336857b08d6158c435884f097a122a150c2d705a62bdc0568b3f007e5a0401d8b3d09460ea4aea8b2f01373614599403f85ae0b4c57b80ad167e1a1416588b305422c6c953803f273e026c11d891b0bde1df2150c2d714c219441e082d705424e940b98b3285430b5c91988cb288e2cf2056c2d705b62c6c0048b0b074a02b45308867166502b616b82db16360f0c150803b12360b4c57b880307be2cbc26484bd0aea02b487b465180122c2a16dc2a100760b5c1698af7167a128c0048b0b0daa0ecc140831d14c24a3459b42a185ae318c468920f00122cf4a238b0a815b0b5c59782d315ee00ecb408b3f0aea19b416e82db09922ccc23584db0ef602b459d865111aa213c24384150cc614fc4c840ad8076136c48a89190e0a153415091150cc614b40568fb322020544223886081331a9c02980988d771b3437296b08c2f07948c345d9874e58f201dc7dd17d2322436a85d91916185c4028aa903022cc435d803b17351aee904859318de321435d866d233920165f486d516624dac5cd8773878a47d230bcbe919120ecc3b9861715520f841dd88048c2f1a14b4c95d50aca321435d86530e6d176664485d9185a010463f45d999122fa4598881515522cc48ac88bf225e231c8c987f526d647bc5cd899d04e219041e385d92d6e19e4af28c8713ea0a9430b8c80902b456445f912f0cc21b541d9857907925b84aee928d18de2e6c4498c82902315ac5d8403b852620443788c890ee600ec3ee8be88077321433782d307661b54a23803b11961aec41494cb15520f141fa4811902a20443be942e902b20446438c850cde0b4c1d18c890efa1b3401d939b0d7520461498772900f0f5c8144773985a2e6c1df8c8907521dcc640899d2e891dce6448b9b185a1dcc6448c870d9a30b41df91f516611dce5cd899d100e1dcc1b3837529362fa2403c3a90be23214885889b229e483c49b81988ee71b6459288070ee6322a403c001190920163ee8be9102230b41778805100e32249998c7e90231f745f48805190a201c59882d72ee9201e1e083c5185a3a5c5cd480587622cc23eec00919091dce33c83cd025a2cc2311d22d0c451d5637a86db0e8f136c17f4331919620a446387f5051e0cc41f8472f87524b142ad47258ca625d214dc29b21550c6e17786d5075a0c6c41d47018cc21d1a37fc66d111d1b261da930f05ae47da362c15101f65052361c3c9078e296a35ed6571ec51adeac790e28d5f094c835464d8836050a31cd60f033a5942104c2092cbd15662ac86390e0119165e182d31a09146666882d3175d0e6e377851883cf0e6c0f34005800a20122f7c0050bdd0eae00283aa86fb00141be4357800a0d5a321c00529c918ee00295928b7f00142df40e3800a038a319c0051385183600288ec8b6f001446e4489800a12222dac005284916ce002898e89f7001427d45b1800a58da2abc00529f1) (q (ReplayFast.packedGroup 6 0x1a0411e827d085a1c544ea8145267d017e770805f0366240a02fcee100be3bf40278ec303420cac75b406ba56a002a02fc0af1dc2068c73580531e0e0144775804f1d86008c75b814f1dca017c03582211e22175c2f68985076628f2035c04f1d8601447758eb7029e3b940118071043e3adc0278ec3060625643dc80511dd6053c772814d1dc2014c783807100ae1724788824d08862a14b9d800a80bf013c76180511dd639ac0a78ee100da01c4035830300be0a2c175800a80d7013c76180511dd6053c772813d1eb1017e0298f071e0a10f40278ec3029a39ac03589590f661ee43de88390f4220cc42180d100be3c3428584af0a920aec2de888480bf014c78383fb087a013c761806b1dee0144775806f2af211ec20e956100be3c420a7c28d0fbd04f6782804f1d86053407d80531e0e047e2dc80f797020472057c06f00da01c403980ae80d7013c76180f7023e04f40358eb6827b04c408f80f7009e014c4bb870309b613d429c411f804601c4181811f043a3b92092c3ef0015047e187830b1d6e06b477e40f7809e01441b3835b1d86014c783850d1e1e3b8405cc1df12050216174800a80d74ee409c405f8a0a142c786872b2b05005e22581570f21002e32d8017200e01ac005805f12fa03943d7406ba00e06a47a090070016017c32d897d1f2a3f340db90ab12ba425c8538b1d0f661efc09c8505200e002c7ca805f0cb63f340dc90bd12fa039400b95ad040242ec042959b13c642ca02fd00700163e5402f90bb01ee142c85980b9217a064c7e68125023e01ac3d4412581ee141405c90bd002e165a08fc4a1029d01ae80381a71d3a06a485381931f9a01ac7a084fd00be42ec3da8799023e0e9459c40f780d63d04803805f2176002c3628f94817301ac7a0805f2176401c00587dc80d7068c803405fa00e05a400b9485200e069c74e81931f9a068c7a081a9214e017c84b89550f721e843d987cb09fa0494208405fa00e069c0d4819300163e5400b81a31e8205348b880d50eed00de2ee849f28d9005e80381b300163e5400b90bd03a607740ef8fcd1de642ac04880370f561ea43e187992a2e3d042f781a1214d00de0d9800b1f2a005c85e81dd03a63f340ef90ab00d600dc83f805f21763bcc15180912a4202fc06a81e908f65cfc85c405f9de60a8c28281510a164f7c85987c70f8a1f943d6952100be07a411990b90baa140201bc05101ee27a401b829300d6002c7ca8017217a074c7e6810303ba3bcc0d980b92176054428590b308a642e40f493db2a4102e600b90bd03be077401b88b300d6141422f84550a06165201bc051002e42f40ef90ab03ba3bcc0e98fcd01ee02e485d8037048617540d8845f08b6115409e4037817242ec028806b0a0a002c7ca8017217a074c7e6810303ba3bcc02380f7036600bc101820720b200dc11f8ce7216627a4048845f08b642e485785c507f64b5a09ed0b3217242bc1fd82848173005c85e81d31f9a002c7ca81030366054405c87c5026902e6035850500163e5428590b3017242fc00b90bd03a63f340ef81dd01ee06cc3d6814f027a114c85c81e92a76416410381a4827b077c09e81a5930616520a7cef308f612449ee81e9217104f6017823f086902e622b87930bc610aa035c017217a074c7e681b300163e54081806b217601dc3e0813d2172077477987c50f5a02440f480b9096e0e5209ec017217a077c85581dd1de604f40d28051029d06960d281b181ee27a20d2c13d0366002c7ca8017217a074c7e6810300d642ec03b87c5107a07747798091008e03dc21d846108b2114c85790b300720fec4a982bb002a11ec2ea81b1040600442ca413d8366002c7ca8017217a074c7e6810300d642ec03b87c5107a1eb43e087b503ba3bcc048804701ee04f421d846108b2114c85790b300720fec15d80150baa06c410182430526251c0d28e9c827b005c85e858f2aed01ae0058f95002e42f40e98fcd0206077c85581dd1de603dc0d98dfd0a7e05a40fe81d1096603cc0448b3520fe0afc151894d13ee04f42d2851b0a2a1ecc48e919b05020d5c3e3887706ce0bb4035893f0fca20241c1813b12960c5a0e8c1b3002e42f40e981dd03fa03dc0e8805313d1074600b90bd03ba42e40f4800b1f2a074c77981b321661e8c38f843f101613e200bc00b1f2a03dc0d981db217605a40e88ef3009a039400b89e5011242e4859845b0a1a42bc12d882f0f922284a2b41d183b642ec0058f9501ee074428690b300a611544f441d1816207440ed90bb0366078c0fec45f08b611543d141e381ee27a40e8800b1f2a3f3408181b300a642cc24281e30f8a04f20f1c7ad107a56642e289530d823a720e8c815039e3bcc0e890b9090207a40ed90bb00163e5407b81b3029a03ec49790b300a61154ae28e9d27b656620e8c1d12156073c77981db217605a42b2800b1f2a03dc079845f13ca2cd404490b320fe0afc28682a3100225320edc1db1f9a06340fe81e283b7002c7ca85090366040c03b87c10f3a1ed43cc81a51d3a023c24e817903b63bcc55b81a9074e429a0f1c1d12156073c779800b1f2a142429f856501ee3d0407d859d217203cc1f48089166a129c0a7d07f057e0a8c4a640f7829e03dc7ca414f829e078c7e640f7829e3f340d99007031a03da1cac79d0f6a1e640d28e9d1bae) (ReplayFast.packedGroup 6 0xad6171800a83e70df422b87190bc614a495941e385a6002a057d4031a51000e00180ae8337000c46f41438006133a049c003012504be00184728237000c09740b980060bda044c00306650036001800c810b000c4f440738006200a038c00313bd01be00189d480db000cae7405f80062722029c003138901460019222809f000c4df404d80060de2018c0031129009600180308047000c0444021a9e6157c234803a803f15142d0401b8ae21d3c63186228007134c001801b003e0134036805300a201c4175800b121e0b5c41b82bf0286247a00fca49149a008400f8023004a013c68d8a1b02420ed4499404f949a01bc0368051009a013c15a856500be47842c78a371202080450d922d03c61a5202fc2b5149a280c2cc8a1b008245844d88c1f0087060423b401b8006017c00d804300e627ac18d890080e702ac05c808500e502e62c6859111dd0216037806d04021644000806f00da0804029804f0172164c7d490f524be43ea039c0010df2014c028804d062601cc08d88ef11fa23cc34184ab0cd2021447b846511c223ac446883710d60b2c1c8411b809a013c2c981f307ca046a039c06f00a60134027807100e6066c0cb8bcd0fb1010e037806d036608040218021003e0134027818b0d29017e001801b00a6013402f82bb009a014c0a1c1eb01724bca08dc0851291010e37e83d70235006e1de801b0086344421386e680870ef4378811a80371be40298051009a013c03880730616010c38286150036256c4ab85f900be0af48889119038211fc47095d51291006e03886f900e6010c38286150616013418a801b00be0a8c0a14315877e26c2021c31506160ef418b835b00860f04470404392c21bc43b6868312924d3c2b286f912ae5aa44a6804312a10d6e1858315077e0c5e1de86f91286269c4da86f1269e1db42b2868313360f1447396a91346010c4cf401b877a1be418b83cb003617e44f3831b11f9006e1de8051009a006a18dc59305690c5e37c8051009a250c4d385f900350c561858315128602144d8431586160efc4b3430b877a01b4028804d00e2344a174c19303e90aee87c847f21e9050e026805f00a60144843847f2111000e001877a82370be4928400380061d8c3b382bb00de01b4185814304020c54037806d0402014c026804f122e00242cb84ab132e0c5c174811a862f239447588e10daa13044b842e98c96008400f82e8862b008400f804d009e240408d838f0315050e185800305761d9c2c8891d0e3a57543af86f900da013c039814313d627844f389dd0ca6461c1ec84830b561bbc26b897309e6266a0a1c30b0006159415d87670b22247438e836703661d7c37c806d00a6013c03981431436284c4fc8315230e0f64241841b12f6268c7d5832b0635050e37c804f028628dc4ff8725230e1b544c24143809e19cc0a18a03097a461c4bb86d5233a248a0a1c7050087106c377867308d6010c5b795e9028621ac43685450a82213c44388c9090e448498c84bd097e093446d8602862b12f450d430b80061d7c3b38741123a01bc038837f1a220d5a174c18b033a455a173c8992e150aee0018a490ef61be43b38a3d14420aec17389072baa16444f88a0911f62742173c06f00da013402781b30402178215dc4c113a10a8633f93d480071dec02680530952000c1508903057618e44cd42bb809e013402984a911de2d94010801f0702062a150c04d00a612a400189f10ef6244c4ee960913362784150816d29e621bc436923311920aec0c9961485770ef489840038ef6014c02782bb05ce15bc001853513f1000e0018a1a85cf1dec15d82e7143612f417480010fe626348728a210752268a174c053220e0134027863f0a6a14c428589f885cf23dc2bb806f00da080447f42bb8ad21dec029804d05ce0ba4298800300a6013c15d8a0285d31dec1738053009e14fc29a8a0300a60134027853f0a6a28243bd86f913fe18fc25e869f220e020c75a81a320810b9e0268053009e18fc28282e7097a0004485910685cf1be451b88fb13950aee37d955a85430f8ca71408580da01c414982d301090a36336970c850b11ac34e86a90ad21cba12ec56924c9001628b800484b70b8c583800a848730d46268c6b0732315a11fc635176d08f68ed8388846724a4458913684431ba41b7421f909e0c5445a89a6843319b423384b9091508364fe8bf283fb12f4336825c83a33094052cc1103fa309c0528be10efa0744547820d180e4aecb408bfd183e2e0c32982a0841b074454780a517c20ea40fe8c27183e14cc6aa8b83117e0f948dc895f2bd22ff20e8c0a517c20ea40fe8c2702e607443be85830afe2ff495d8c0683fb07f45c180a517c21df41d483c310ce2a3c1ef83bb21ad07f60528be1145e2c520f4c54f2e9102963be80a517060b9c61388cf23ba0e8c37d8c11184a301c1cc8bf0814b029461383c7184a304451d88d1241e21fc58a40a58efa30940f48a8f041a0f740c08c0718222c5405285671622164c5fe41e98efa0f1440381b305261df460f82d32642002a0f1c16d10f5076e0b9856d03a345b48b4886d2729004e22185d7002610820d8c3c9078230e20d6d14f052d069636883b12639025e7d381b51e0101d604b807483430864005414f81d6080209ec54d000103461f08552815f1c0c90f8241224e))))) (q (q (q (ReplayFast.packedGroup 6 0x388c30085ff0e0a0b64b3f8de882970454705814506960cfc69884ee822b05141a18e0902ba045c6ec810d1c2e16bc2d685ab0b52111c08a8d6b020a057c12682491c4637a42068835105a1f9441c82350546353414384571c1e108428385051c3a07b40a44115821a385c22381450686382408b8dd900aa16bc2d58115106a20843f287bd046208d41248293054637a46a680e727ae08ba0a2c1171bb2043470b85af0b5637fc12582310fce1f340a581451c15052e6ff81171bb2092c2d785ab04621f9c3ed81591ad607346e283b7021a385c3f788630296248471141cd8b5e16a4187821682b3043470b8dff0b5e16ac08b8dd9049608c43f788630296388c3f3879d02b2057c705845d1b4e06340cf8d931a7200cc0e6826b04ce37a4ac48dc4839b16bc2d581171bb2092c11887e50092043470b8023139a035400b8e1082bf16bc2d581171bb208c43f387cd021a385c0a2c5ad0b520e7208bc10106a638241a38dff06b20d440868e17076e051444481171c16052c711826108ba0fb46f48da702b603c4011414b8b5616a43838259089e180208bc10d068e0edc6b58dff1c2e16b42d48447081a20d441087e10f7a045cab58dc4828b35ac6ff8e171a6216b42d487b50fb61f3408b8dc506721b7c17f84eb073a382a08ac5ad0b521032086cda7020235ac0af80551a62043496a83b705e216dc196834706960d6c3168e111bb210140ea8d93009205147058d4d01fa111406d8794821b34c40a58e23001a37a40868821022a382c27b84e70b6a06ac6ff83ed1c1104360a58e23020235ac69885a90f7a1f8c2158d930c5a145c0868e0b09ee24842da8dc5022e37fa086c10d039a519c707862d0a0a16b42d58115087a554a0a5c411020235ac20e8e0b022a20b441087bd085620e46c9814b0c5910ae02a941a883b34c42d785ab09ee139c2da8dff04b208c46ec835106b20bfa208c1011ad6015469885a90fce1fbc3da87db0f9a20bc08a8e0b09ee139c2da8dff022e37144908e23029618b4117d41b1b25052e2d685ab0a0a1484707844308410516124824d1bd2003471141158b5a16a42068cb10876514470841018346369a02acda700aa385c0aa810080ab01546c0814d0203068c6b54065811e018e0cf8d3880bb024402dc18d1b25015602e80630b5e16ac02a81b3039a075c0ea8d931c123534048805b1bb208c4080956c80b734c41a3835106b2051202ac05b00aa018c2d785ad0b5604546a6806501f204340828d931ad602440a987811bfe1f9c1a382311bb101960328063029634c42d785ad0b56533ca3391890a0a383c21088410fca08c4117411580ca018c0a58d310b5a16ac0728115299e519c8c485051c1e108442087e5082208be6ec834706a205166ff84fb02a635aa08ac06500c6052c2d785ad0b5600b40138145144a041406682931ad611ec0a98dff068e0d2c6ec822f0fde20bc20f8e0f08aa10cc08a44118b5e16ac11844038db6183494b440180122f62164c66b0cda335a141c4670cda1954423884f1102222c23c929b05060a32061c36b07e501be3408241224e0bdc164842d018601ba1fbca552886449c17b85e90802577a1f7c5230dee560a1f4d32311190f9605a82d30cda12f4146857711321fe43c2919f2cb50f7614688990e7a11ac37f43d190460afa1e5c77b04b5005600a950e848715fc912404f87a21c0c26a9663009d087e84c8767214507f6b1d821f18ce159410f8c590cae313c2c68c4303fa2caa10fd68507ba206410f824318963104b4083cb153d090e1f2968107d20f2c2d1824318790fa654b8a9b0cda52a444d91b514bd0f9610f8c3b0cda311ca54889b236a2c7a1eec21f2c7616346258c47071f13042d18243a95221d210fc21f0cbe090c62a838f153613041d985730e6d090e1cc83b507b9087e34283e52baa090c378972b0aca087c6208c3d07320ecc0048bda843f0fa41cc87d718aa087c46343e987660ed41c783dd8cae2c9a1c7cc5500122f72121d5d5071e14145948242871f4cdc1c788bf23724b2461e43cb98a607ec43a83b529522c821c7c6cd0a860e3a052c6d50d9a1a6405243918efa22ca1c7c56f25f107be1c88b951722194c1c786cd09b62e343a288c7118a22fc443888110e244bc47a8b9707962e242c681ef0936100a1e5c6cd0eca1a7c344875083df1bec2c6849b03dd0e3e5c88b8d00122de45ca8b9307962e5c2b583dd17160e3c32991d50daa2e24367858f0dd611bc4d343dd97260f2c5cb8b9118c623448e88b8d25922e1a1ecc2d705690f3e1d98760871f2e4c5c683cb172e0e3c5cb8b9512d62e1a1e5c74107962e241c895b10b1a0e5626d839487232e345c5839117210f2e5c883cb14ea2e54a60800916f10f2e5c884bd0cda2e342b4846b079616443858415172a121c3b2884b0d361e321e5cb91171a2e2c26b800916f22e5432983b329410e5636d81ab114d0e4632b8b86871f182c0f843898d42156a1c1c4c10ada168c432935c86f71954260968b297a228a1bcd4430e4e0dea1b7ca7f151a553c54f435b85e21b8caf795bf0c750cce381835686374524683856719e50c5e0ad9484862b48fc1fb41ad87820afc36488250d3a06b2189d3830d520f3c99e430b875e09d425842f7828e593a175c3c107e624a441242bf8782176215ec6d5116d) (ReplayFast.packedGroup 6 0x3c863815702b650ac02880570f2a091412c89a121e1004e00790c721da055c0318fd7203e056c0ec805b21c614b40288109146a00b407c8f55282e43a400e847521b6004c018879480b7003c86390ed02ae1104019804b00b646443dc80631fae407ca0d805f83463d5202dc0631fae023c00790c7203e056c12a82590062429c878805b00be43a2031c193203d003e1a390830686435c0318efd001e3f5c0dd80910546407c0ec806d016e1eac3f4806700ae38a430680651d4e067c7aa80fd00d243c411687b328ba48c487690e30e4614da036c0d927da429a034cf55033609b403690e921da036cab14067a03e0764714860d0dc6056c12690f1030e561a032c2a303761b8c4a387ab0fd2252c83594dd085e171c10190f1049a51c2007c0631dfa015c80f81d91c521834371815b0c5a55740c6818f0a5a0d1c8768f551d4e438c84181550882003c122824d06fe1c84878400f81ae17ec3ca8797001e51c2031c129203d016e09f90da8063431c128803120d501462258051282e43a2024c04721e2436c285815100b6429c80f81a30091016e221803301ba095c3c7878310c21f3441c88850bea18c2024c0490a1643c42218f5501f6016c9f68269064606cc3fe405b8a7e5b0c04140498a7e059c0b096c301063d52018d0c70496096484189d921e1004e02580572a4e438a003d0e91d4e059c0788833000e43c4219808900ce438a003c833107a1eb43f590e91d4e037c018800720d6094c02d804921da3d54a9d8fa30686063486b8fd7011e018c86d845121c6573477e80690a0a0d1c009908280c71e84ada40078be23a9c874803100c601940034063906643a4753803121c6018c22d8067a1b611d4ab44063a1c617c401880631eaa01960b186f7242d018e87690e91d4e037c01981550f76420c1a090d700ba1eb4ae682e11df901760c98fd6800f20cc06f8f550876115422890ed21b6055423a840f00f616e400395232306093484140499066037c018843b00b643b40aa953b00f23e8c02483472105016e21d845508b6438c86d83fb08ea102a02ac5c32eed0146220844721c60ff486d402781f254fc1318e2901e20034876844700a23d5401390c702ce0d0421990d721c60d2408984e51fae3e8c28581b70ffa0c8a028c00d21da03c4a9f82631c52058408281070216498402f8fa31fae522c87190e905620abc2858efd03ea2f92013c367004e00b405c956a8073055401a844b2a0d00762dd941a802b04046b5805b1c2e00e46d380151a72063c0318d92802b016c70b81011ad601446d380f300ca00e400e8d8101f6019c02380550b5e16b42d5813b002a1ecc045808d1072353439d805d019901960d9801d1b0204046b580fb00b6385c01c80770f8200746c081011a4635aa01cc50500a200e4705801d00ca3602033c0391c1600d427f8d6a80cb14242858e1d100a383a031c01d1b02011c02a85af020600d42d680150122353408e87b31072022c2d5853d2a5206cc70e96c72856017623d84251c1d01460288e1700b700e42788e0a80a300746c08da700a203ec081805b1ad501466d3805100ca068c6b5805d003a360402385af0b5a069c69c808f0f021f0409c405d806a00cc0318d6a80a301746d3801d1b0201446a681b500cb064c6c9405d9b4e38440338d6b003a360402e810300b501767088da700ce35ac02e8d4d00a203bc0c680651b25014600e8d810a12014470e40ef803a360402385af0b5a01dc3e0810d0f0101767088da700ce35ac02e80ef021b00cc03140ef81b600e4705801d1b02011c02a85af0b5a1e0407787c108f611fc09b8e0f0a0a4bea02ec06700ba35aa033c0391c1600746c08047006a03ec2ce8e1d00ce141428580511c1e353497d80db08f603bc04680911a72063c6c940ef8b5e16b468140678b3a387400e8d8101f600d422580470b5e16b42d588a1024e1f047078781034e34e4046808f1a9a29f46c940518072382c00e8d810a0a142ca938e0e8073014470b85a90b5a00e41ce4051807216b42d4840d01de384422f8da702d203cc011824500ce35ac224843d00a2388c70787e7033649843ed8dff039a3712077c0390b5a16a46584067807216b42d480671c4611242064067807216b42d4840d02ca16bc2d48067088a10f47088e0f00be37a46d3805101e61f9c93087db1b8a08541448062807300e46d340518b56111c2228449087a385c7088e231c1e05a4079884d24c237641238dc4807320843de801d1b0200e409d8d6a807320b401c801d1b02011c2d785ad033e063469c8d93011e040c3bf401d822e37640a2815d022a382c00e8245049a09247118de900a203c46d3401d829635ac01a81151c1605140ae81171bb201240868e1700aa16bc2d685ab04621fbc3cb87e5105e03bc13281591bd20074708844b27421e4469c80d501b630c46d38d4d1c1e0754a00847b083d007622c80f5003905660a280ef04ca16bc2d581171bb208c43cb814b1ad600d408a8e0b0092043470b80552b42384422c89cd1b4d03be2d785ab022e376411887e70fb60454705814502ba043470b85a91b8a13840ac844b089e3844711805f04da37a407782891a7105662d785ab022e376411887e70fb616a46e284e1028a0cfc0a583370fde218c3f28d6b006a0454705815d009201543c880d50112)) (q (ReplayFast.packedGroup 6 0x19b48da40f783fa07ba077c70116ad03ae225958c81cf05ac39584e281bf0a3412f971a81b73f6c7ec868b1f95036631e948281af31642b48c42806f1a1c01b40d58de2000496f40cd8792174a05cc3c9147502de3be923681531b6c32186f706fa1cca04ec0d919bd02461b883730045023e7ab831120e1012602482f7224e09e413e82fd139d022e2b484bd0b45022626d85b281070becb69407b8c160a4455240798db60bfa03bc077197a159c65b40778ade15a466e4075807616242be8aaa80df0aec781406d80da01bc2c28589168d01be5ae857f16a101b65398a670afa2992035c58f08dd01a651d88d1229e189c436831280cf1bb426b910d117e1d2c30c861d25e10196378859a80c70b8c035405f87762154003405d8ede164cb6b405b8dc614941db4055874a0baa028c2f5047d012e1d4975a804f1294013404987be01ba023c2f107ed00de2ab8074806b0f240f8403187a614ba016c6b90aa1009e07385be803b1ac435f86c70d72136c319835e8027136c054400f8ed61582003d01f005643b40078fa30026147c28590e3000e3bf4a158026800f00ac876800f1f46004c28590e30a3e001c06d880f21d1004e003800f1f4600740168efd01ae06d40098ea6805b064c00e800f1f463f5c0dc90ef034e009e0038ea701be20ac874401d801e01447d14007801e3e8c0138f5501f6053408e802b21da003c7d1801d0a16438c282802d21d21674877844b004e3d540a68035008e38a43dc9191000e431c1b1824b04aa09648359083214e43c410385e30f2600dc02a849905520ca2003c00f1f46011c0138f55006a053401590ed005a43a422587b923221ecc3df801d0a16438c282859d21de407c003800b04ae43c402f9516803b00ac876901f003a3bf40078fa3004e3d5407d805b0f661efc02e8076805b0074015800f1f46009c7aa8049203e00b440790e2805b00c401590ed001e3e8c0138f5501f6053402384410f2a407c079802d21b600ac876800f1f46142c22080271eaa03ec0a6885f01ee17f4a9290f08063003c01590ed1f46012c871850b08f6009c7aa8031203e03cc07d814d008e1e5401690db06aa254a025c01d0056003c7d180271eaa1244024c51f2d3e14f2018c01d005643b40138f55001e3e8c2a0844121c614f4248969e803b00ac876801d21de1674874803108761104025941c806300ac876801d21de16748748031091e407c007851f009211ec249849721c614d4031842312a6175411e90da80c7003c7d180271eaa03ec0a683548093009c7aa800f1f4637b4a948fd6806300ac876801d001e147c7d180271eaa03ec0a681b3282601da016c4590061007601590ed003a10ec225959521d1007601690e3009243a480f81dd032603947eb81a71d4e018c00e80271eaa003c7d185f70063091401881670045018e0729752809300ac876800f1f46125480f81dd28025654753845908c20122016d01f09420394a1581dd14fa5b1ca9b8ea7277a3f5c04e802d08a65652016c00f1f46009c7aa80fb029a011c71490e9003a173c1948cc90b82172c0168794803b003c7d180271eaa053486d84750039017e0078fa308ae278c77e805d836a017202dc00f1f46009cb89402b801e3e8c01590ef00c63f5c0dc80668057018c80f8fd70056016c874816900be0192033c02706563d5202fc00f1f46009c7aa80fb029a011c0d981b5036e3bf486b950d16c628cc4ae8ea70942002c86380df21c60954bb1402b852600ac02f901e80cb009c7aa800f06563e8a02fc05f001e3e8c0138f5501f60534add8efd00ca06cc0e98fd728665482032c0271eaa003c7d1859f2b4a002c07582d519aa3a9a02fc05f203d00ae02d90e9001e3e8c0138f5501f60534023901f00be00ac3ca405f80b643a406a80db2b4a077477e402b888a00aa003c1a7000d016e80f845f28a10146013853d1ea900b635790f0804f068c80f4013831e3f5a007d01f001e43bc00990ed005a0c5c0a380268097124c8714027802643b400790ef004e00b62ce90e8804f0c5c3168fd7002607540eb8efd21ae068c0d981a71d4e035c7aa80fd0122009c3d587cf19660efc0bc4027a1da3d540aa95b88027004c0a3831f0026051c01381931fae3a9c04780130a42438c282800f21de11f427890db12a61e94ada402b89e2436a013d48721d1004e0ad800f0c5a004c0a481d500be43448778119004e03ac015807105864b5437b83770ef24a1c133928a8057434425640279fae3bf486881b31d4e035c0ff84ad01fa3bf423d807127ba0b0c3d583770f6e04740a990c6802718b47eb815b001e43bc71481051eaa009c0a0835b0026039451288b30dad004e753802d1dfa06f4009959908f6121435b40139d4e3bf406b802b0f561ea4009879d218e542c9f6842f0d65009e0a0831e80271edc07c81530239003e714901f03b2056ca9c800f218e004c51c953d1eaa00b407c810f02a6447c871804b00a243a421f802700b60c7c7534027a18e092c12a825904a200c484190a721e241ac01390da80b7037c3ca40518a3a560c1f78413250d004e80f81d90026014475380df062e43a2028c1a7203d004e876901f00263a9c0cf80631fae3d5407e800f218e055c02890e3009611043ca825504a200c4853906b21b6047c112405180c63f5c07e901f01d6) (q (ReplayFast.packedGroup 6 0x16dc02f402594c200dc532802514e6003c029c04f073100de01b8a6d004a29cc007804f0e9623243c480530116298a029ca6d004a29cc341858d004a29ccb1d94df14b614cc52f40378ca629b2012c03714c2009453391d714c6015402d8a6b0dd62844b8e8a5e804b00940298a62804b299c2b5802480b700dc9c585f10c0a29b496d8a6e80ab19ac5364025806e4da401286790ce2296c8fe8a6a804b00dc02785cd004a29ba029c04f0242299a01bca6714ca013c3a7806d00cd00965338041059e297a007c00f2baa2d040278b570ca612f439b800f024e1df4aea8b410ade24945a3400f801e1df4093400f806e2c3c36a8053119620a4463888714ce1bf43a0804f16ae198c57e868507c258ec36d813d004a0acc59083bb00aa0f0480a836728220d740d1800e804b1b1c3588b57022a004c26f84dd168e165c1138241047600945aa827d018e1bbc33482c50bb610a420a8142806f1bf43a086e305e2109c1ba812700b62bf41f0820501a258ec0418c01074254f4a9c85272bde2c944bf8597066a170c0f980370b92024a02dcb570a6602645904053809e5df45ab404f80a601ec1d983b50746075c02d8b0b16662cec59f86e305e61b3437294d90ad644fc027803a80b701ec0e09327076a01ec0e081d700a60e8c1b3805b269259f49d8816d03c6026c36181cc83c7078c2b583ca83c746ec92c886d11924b1c3668b752eb22c0a0e6c65f01362d6436686e50e120c9c8f393e1168225bc89c8b5480b71d0c09880c500b507060eb807b074648140e64053838201ec1d983b5161e2c4c0eb8b190ee211340b683a30db6014c20b41df818a105a0ebc09900f507462b6838e839b0ecc1da8b0f16162c6452e84690792161444891bb0eb221b41c441c18bd601ee42a83b5075201ea0dfc3c503dd06f68e8920f2e6209720ddc7292912038c3ba41b7875219e40d58a11117e186a0d8c1a31e29057e1e58063020e0b8c005805102be08da0d5c277079a19e43ab41a5a3a2483c0e441a180122a220cfcc5505de303a0cec67d246e1c9c379409987b602643be935081330f5c04c819ba8aa0b3c0cd418587ae046a04cc63901320f5c171811b07ae1d040c08193033a0c1c0c1c71d0c19026631c82cf008608e40cd872707ae1bf41bb811b0b2e0be41b28185030602640ce937483370f5c9d596a103025b520b1c00917fd04ee0f38406814f1df409d405d9866008461c8c370ca6029c0cd8c2f00ba00ec0b191d5185501760108c390dda30dc0048bd90daa19ac329857d00b9066e54a8021187230dc0048bd90daa15e44fe81b10ec1029e61b8021187230d437286cd185e15ac367405d93fa5352010cc37014e2a54010803b00ba30d43668543185e061ea55887523a2483c1f44145916607ba010cc2f00421d040a295b1077a16dc61b86cd17b227f41b696a6828b30bc61b80a7152a15b426d8c2b0d9a1bec3a089951636198443f83b5299a1cdc46288c911961a8435484d9097e12ec40488710f1220a4a55854706ae2f641b681a52d9a0fe412b8794814f029c617405d80ba30ca010c0211869029e0108c37186a1b3461995d51856029c392803a814f30dc3669681028a07ba010c021186501766178021801204f436d8c3700ba1bc43a08bd913fa1b54a2388bf1192232c8dc87891052022c61595d5152a15b433185a303de58ec2c6803b0042223431280a70e6617c4a648b1a814f12cc1b3872707560fcc1fc81bb036e1a2c053978d1f0901763788c37185e04f40c3803b033630ac02e83bd297e0d9c0048bd913fa5a94a23419b986e194c6c2800913f9061e0558c37257616446158a952982100204dcb5d26d62f1413982cd1a1a0ed4330809b182a0ee49028ad9078a0bcc198894f0bd6342a094c12901372d7404d830302cb1dec02f409b9a1a0ecc0b288c711021fd433086d526d62f14af2860919f6083c683809b0ea61b642f884170ba2010c273947f15b20d9cb2c409b9a1a0ecc6838b5d05ae342c3be809b07b234040bcc27b23de0c720b5c211076609d4a478a51063105968ac8d0c82c7163c4dd41618eea001a0afc6d529b1008e231816b00450576398819b0e59056e5e88bbf0da619644ba40ed9a0a329c6788cd111f6347206dc1fd1865025e07681bf0d16025c06d8ecb036e029a06dc1c103763db204bc1bf01da1a2c04b80da82b3037492e41558e9a33142ac415383be45c20a6c6bd1f6d052eb7891be8293002402f4145add6231c440884f0ca615a425e94cd232a1a9449a41418daa0f1c1e7413f8ef6018a09dc2e3034104e6235881e81bf0b7406f411f84ea0e9c1e181f914761aa408f4137874e15b416d83d08253341c0048c14824f22cc083411fa2a24fea06fc4bd0916121c06f93d880f700245934035806a01ea08ec3a9229e483c0cc869d0e91034e2d380d30c25046614b9275057d045e334909d05cd04563818746821f145c0d5410d874a05cc1e086aa821700fc005410785c60824005410385c6078a07ec6ef0c99000e57780fd014a2b5407e8af115de194c3a288bf225e231c4408309159619ac91697592e962b8c54083bd000503f6004877d15de194c0e880fd097a2afc34188b327322a042628aa081fb2bbc0e89447118e22043be86532d1603f2080d017234a3fe207ec8b3150103ee33b85e681f3) (ReplayFast.packedGroup 6 0x3401e80010eda1a0c91b8bab00ae4dc45bd40578dde2ebc177883b0daa191c5d3404d801a00f400086f10eda1a0c3338641269e15943289237009a12f45d78ba71756194c032805711361844347405780de2eba026c00d007a0004378876d0d06199c320934f0aca194491b804d0ca6015c5d38bab00ca1a3444d806fa41e0694a2383a323162dea032c5f10be601945d440578d22194c3a8889d1136469c0de8222809b2f2c5d78bc308d61a441cd403d8de21db43418651246e2f245d68bbf02b62f1c07e826f0db24e42006c6f10ca2066c01e81ef009a4d3c2c8876d0d061d3c02b807101a2310c06984bd016a4ef4784800d00dd01c637886510eda1a0c9a785910336013401e80570cce1594329807101362a6c23584bd037a212c09e814a80af015c54f403da69e1644378876d0d061594328874f007a01c4068809b14fe2b4c5888a6c807b00f4038c04d269e1644378876d0d06194402bc0d3277a0ba201ec03d269e164437886510e9e03442998a7a807b1bc4328934f0aca1db434185910336015c01e406f82ba203c356403d80de05cc01e96331fba40a4002812880df1d3c068809b03c2069443a808a80af01348c3403d8ca600f2026d34f0b221d04201403980fe4e7c6334033832640a2002d029031a21547ab8005074653a4019803921920c34814818f000a013cad495fb162d00e61d18005006653a40278269043a023c58b887d2bf500ce16595f10c0d0016042800b00e23aac06e8033009a40a400290fb02ce45c407f80e521f2015c781809d0f3e1e6c3ce87a7011a024423d806f012a00e40758f571f52041408440959c62093c12b824920e243fc842953f0bc651b419e839e8123015c00580dd006602ec16887b1007203ac1a381b0811b43e40269029000a43ec2ce90fc810b002c0388eab05160134814800521f6059c0d981ff010a43f404681d5039e3ea47ee850902a223a49228094811b3c0c0be858b090212143d890f921ea114c295408583663aac019800521f6059c00581d303ba07647ee80571e06082c7d4858b02a20b443d88159087614aa038c1a72051013609290c8806b013c9d6402bae964e0460f4027804e02f2014c4c1097a31ea011c0a31a0e15b45764005800a03cc22f804d1976008c002845f28be03cc04880c08047521c002400da57655e2002c005004654c465d8029001a0dd40af4029800a32ec01180712a621c5cb6b400d8352008c002953106ea32ec0158e9710a900160b48023246a01c4ad68085000a03642db400582d2008c91a8cbb00160214371830304020034038853f0052038c00283b9006a03a2002c169246a002cad69411029e00ac1f5800b02d238c487f8eab1e060a2c046809d05be013c3cf829b15d61edc00281f51f5206344ac8f5681c7102428a869301c500a60058029032a0fac01540858046153447840239976008c04280c18502017a042c02303fe152c04840238352003465d81b30346008c042816905860b1c4f280f101820584004853f009e039c67884d71a0903c606085ed0d4e0d1c2ca814c81cf013c6958d0525322042042c7171976003490b81ff0099020692681ef078e31b203fcd2b078e2f42011ccbb00e248dc00095d5035203b4027802a801b068403892cb246e09b401180e501ce00342f285b70d9638c406c81ff006901c60a98071010201fca7f808501e101c6038816904020f8c0d4816082a71ca403881a9005501c60dd8070829b0c0c351814c80e305a40e6820102a606dc4ae837101220f7c03889e508be07acb6e800b009e1462074c209079615ac07441cd83fe06dc078c0f10dc625741ba833b068a0d04a9894890aaa143c044863d0c924b920dbc1b703771ca40dd95a507c61dd20dbc3a3036e53fc42a854d285e3a5c0af41b782d208041d181b683931224b9641c7841a0e9402e40d181a22bca0e0c02514e106de9028854834309b40dd802282871df4005412b8cc2013c18586090d3a071c3f841298322001a08dc04f000d023e047800681a30344b13811b11022bac541866f2e162aca08dc81b01a22a0c575809902362a8a093c3950ef9046e004954f1521034604c8aa30e7e2bac55988b3098258ec2b283e10efa031c2c6811501362b942d5828310f2168a063caeb159a2acc32b8ad6817316dc548409b8172026455e809b15822ae4b7588bf225e02e4561827f089a23d451d816d157e0ef408d409b957a026c56040b9952e2b0405c8a770a662af205cc0b91586031c2cb963a818f02e456187411582013c54b80c7077a0efc53b85b72c762a2455c85650daa0bbc02a87492466231c45f91b9268a0e140688abd0ca6045455d85ab0cd2288c553411591660904ae0837881a32a5c06380b915860efc1c88a76818f02e45618a970e82031c56082ef0daa04ac53140cb86da0fca063c5b7151102e654b8ac100822ae204dc6d50341024e027856b034a0104468955881071d3c01a807b153606dc53d407b809e0694065406d94f20c7456340378cbe0ae2012c037004a013c036856d034a21d446885a3017213b2036c025006e013c094806d11a2483c5ab8009113e2c3a036c0cd16ad016e46588d922a500de01b8025001e013c0ed8099163e07a402e405590de232c0e44037801e0094027803703b62c9c0e8805c806f0b3c04c877d0e82)))) (q (q (ReplayFast.packedGroup 6 0x12c15b800e802f0074027803702da01a445f916319ba005c60f877d00ca31541c5804b11662efa032c01d009e01a446288710d9a5c94386401786ea005c9938c54802f0074027803702da01a4465882911921e2445f916307162efc02580172cde0794102404b803a341c18d8110807303bc00e4037803a013c025809918aa01a4032920f003a013c03488bf22c6209443a8016803f00741908b56802f2b4c66e8573003a013c50a8a1907820fcc1fa8c8f04aa013c32f80370e6e007c985844b01c2005c409803880cb012caea80772baa32f400e804f03f6323a025c01d009e341c3bd831b00d222fc89791630096019462a4069803a1f5c6474065a73e041a02bc74900390136057818880730954110827504ee0ffa019ccf30132312a017c04f003900b69b5825a803b00cc575802d009a319c682801d005e34ac3a0803917a21f4c668858d00a3049c95d403987c200b2017cd05009a319c0198aeb005e219a019c02d07c600b41ef813e805b0144019802d183e00e400e877d00ae5aa47188d2b2702236441485b701963082028c033005a0134633801d0efa0e9402b8c211c6216da019c04d18ce2bac1e0802d0efa34140268c6715d605cc0198fdc805b01346338d05005a01440328aeb078205cc7df81a91fa10196032801d0a9a136c00e8591028e588a032c051009a319c695877b0786001c0d4902880a30134633802f874e2dc2016c01d00a22bac02b802d2baa1644ae3802e80af0134633801d07860efc695968117a1014600e84db009a319c1e08d0500a201a46954051809a319c682801d2b62109c66881391841013604c8057184201440b6804d15d634ac3bd83c916e20ec4003819126bd015e028804d15d61d0c00e86e307720bcc02b8d2b0ef60f2401984db0a4a4d8a02bc2f30dc6022400e4051813201c2026c2810039011e9cf80628073341401c856919a100e601c97111a5500e668295d50ada2baa016c77b00650076682801d005a33c42be857f00a234aa00ec03918ce00b400e816d19e234140238d2b2baa2bac1e0804d18424e9440e886d29c211a4653404d808e34ac026877d00ad01360238d2b0072007401695d50e821bf4371811302621a0c2d8864f03162bac6828c6725aa15741d1820f05b62dc43f88275051e0b2c95a83e10141011e682803918ce00740b68cf107865bec9d140399a0a00e457580991a560f24678857f0ef6166487e83d3027d00e60c0801c805b00740b68cf119a200b4695858707263412016c09919a200740b68cf118ce00e4682857b08d65384435886910de21b4438923311ae011c69586fd07c600b461082ef074a553c89b838d17a2307c138936f0d0a58ec29d81e506f23472016c3e3003a33c4213802d1a3a1fb430b80b6808f1bb433b83c30eb900e66338aeb19a233c4682846b048621bc9199376803b341401c8d2b003a0f8caea8047246e03b2023c0391a560074aea8cd107c633c42b384d70e821df40378065230e51140238133044e013468e40658efa019401c8d2b2baa33441f1807f01da19742648241033a0eec3ad407f807234acb1d877d2baa0f8c0ec837901d901be3be80391a560074aea8cd117a20194633806f1842553c40e886d2bd233c2037c0391a5657546688bd10cf601946338277077e0f8c67884d7288a089c95a82a50ff6474412e406580720264695401d807234ac57580650efa00740b9818518cd00765758cf10ace135c01c8d2b013200746338c2107820bbc1d29385104a0fd403783bb1fa101be1f092b4803b01943be8375007234ac2138aeb0132319c1e08b7110ba2f441f0801d1f7d019601c8d2b00af22cc031403999e21d3c2b8877b00722bac682859900ca3f8201ccd050e9e01c463381b319e21bb42b880390eb2236441488d310b21dec02b847b09ae01bc14983df01923f74781817502ee02fc5b8805f0f560e9c28887c31326158c09a921a80e34e7c09f406580ca33c426b805700721bb45218a4702e605c40b78c67273e2f445b892b50cf25dbc3c388d511b2089c8c988291a5206d405985132436105422082a11a3a08a420c822b0efe0c543c1406580ae00e467886ed10ae21648e888d314625dbc3ae8d1d17a218949cf85e929c2319c0b98aea80af33c43768cd10b0e00e433b875d00e22f4402b806511aa213c32e848680e30a4c037c74f027d00e63a783c3007101962338ca680af33c420a841b224e3472028d5d515d5013620d867302f500f63a7804f01a100be0cb8710802311a42358c7c801b1bc432882b500220034378865100a100463788651007a040c37886510eda1a0c006803d0022015c9b8804d0cce4d3c2b2802f00ca43d40378b6f054625b2037ccd1009e0e6463b4065883633445fd804f0132015462092332a9900be3788651020d004691b9535087210dc0178087289200443d840578de21db4320805723de1bc432892370e82017c1ab82f10d260dd4a2284e9060a086cba64057801a0a62026d237001a0134000803d0de21944171800b059a2da2026d3710132017a01ec00d007a0004378876d0cce4d3c2b28651246e01340f7805700de01c4348806480e312f45e58b7f075a1a440bf406f80ae1bc4328800d007a00049a78565246e1b8c39685f100ca0f645804065897a0e6c370912080af1bc4328804d03de) (ReplayFast.packedGroup 6 0x1d0403c86f12aa20d0409e947e80df12f4336884f11024c0a036c391014d01a63b3835e80cf51fc054405780ca015c07f406580ca000c02bc00700ae019a032c00700ae06cc032813a80cf0f540a4406587a6052202bc77d0e520c94003870f0dba015c3bd95d501320f8400180ff10aa0eec17a81552c51014e029901480af1decaea80ff000602643a0877d0e26554402b8431039258ba02bc0f507c24f42029d4d11eed0146378813d297d011602f936b07b100f63bd8148803330f42998ba6802701742998b988007001c0098033003202640018a93288e231443886d5008a2bc43be803c808b006436d84170132031201ed6172ca62b9c18e825a8007006404c87430026194c019804f0cd6000c17c8755008a5df445b88bf151644bc36b8013028200f2022c013000600643a182f90eaa00cc02786d5143a2a2a01ed22d189201b2001c013009e194c33580030b9a006435d83c725b617e42b582128033004c32980330032013c54386d5008a2a9433588b7007a2a62022c019008a012e07b805c808b004c0198019150e511c46388810cde0b4cb85805c808700cc02f403d8032004c0278aa5153615ac0908093010647f404d40398b165a4a00cc1c10066006401bc38102c900be13a804f059a04ac107802e80330064003402f919620a445f9163070e0fc4176862080330e0400c800907750066009866105ae013c9e188c711020a3404d88cb10520e040a4877d0de21b6c3a080192822068cb1e973b1e7a0ef419595b10c663e3200cc013009e0b5c1c081490efa04f47fc8013009e4f0c16b88c704ea1fd4498877d2c1a232c41486f10e820b8cb1d8013009e40641fc810106ce055c12884c3008a0064769401381a2004c57786e5018e00e401791b7077a00dcb5b8a83063a2b949d88a7115220db441f803c806f03440098aef0dca00e401791b707862a8a017c0c7005e2a8c3a180b900862a0c0688013006e2bba021c04b00862a42025c02f2d5e2a8a021ca71005e2a8c18e8ae511aa220c063801315de5b4401ed71d15bd00e606380d10cf219dc3388a83013647f45724037a25a29c2009c007002603445598a7108e20b3c551401395661b6c5388acd15ae034408f846906022a8c97883bd078e105c338801315060904572402f91a2453c0178a9100670024003402f81a22ba40e0401f85020264019802f003d00ce04c8bd7005e026409f402fa142026402780070ca619ac3bd83d915ea0af457d402797aa2f0c5dc829d1741006601380192cea1992016c007256a0b5c012402b8ece0ef47c6802b043e070c0dc807d1dda557c7e4402b8366428c7c68ff9038656ba010c4bd0aee122a00ec04f03b5006e1498102802f013c6aa400f809e552a003c02f0036005c007801d005600b40038c690e8216dc01981e90041001e0168131005e0ee4003402d8056006c00b802d078a00dc63480db03dd00de00b83c5003602649b58bd2805b00ac00d802d17be0264611402d8056006c01b8c690ef600b201bc01d0daa00e4465882911921e24015802f002e003c01b85050ada52ac1f983f50b460dac1b4836d01c2112c04c89ab135e218201cc02f00ad00de04c801d0daa00bc00b800f135626bc625856d034a061c0f4933b104a21d41f983f50b4615042a288bf06d203848dc95e9098d00ae0178017001e076c00e4007948a001a00dc017001e161400e83c9153a005c00d800f005e219c02e401b80562344907801d001e005c2c291bb009e00dc00e804f00722e7433c8017001e16140d9802500ae006c2f580a4807300740278017001e16140d9817907a6327c9d886710036009201bc69700ad00ae00b800f0b0a1d3c1e4802b0db6077a00fc04305c62c1c0a1401b803a1984a6a86d517dd005e00b801b003e008e2c8892518bd007e00b801b003e008c140877500bd00c602781608047005c26d8303003e1dd400d8505028e027c199401f802e007c1ba877b252d007e00d80170502059200dc01700361594011829f0e820144ad8401b803a003c00b84db005e0154919801b077a01ec57683d7084e0f841b7401b803a003c0d288d10036026c0908aed0df6212c02a923309b6109c54686d52676231c4238099153e553c53f86510efa04545708673015a2abc94d865f1659006e007801d2b622bb4020922d2eb22a7c570889314fd005e007801d00362b242b38017153e007c5768067075e29b200fc01b15920074007803d07322aba00bc01b1592007400785670132005c576401b8036575403b801d003e32dc02781fb0075007e007801b2baa0074027839918ee0074007804f2696361200dc00f0636007400d8cf3008201ec62583c7030218da00dc00f003a014c007831b003a32a400bc04f00cd003e007801d0e06013c00d8c55003e005c68383e3124a1644b5d401f801e006c62a8ad30782136c00f88d1006216dc2138d070ef64c948f18e31197a33f48fe83e68063003c00d8c55003a013c607819f0daa00e445f9163052e2d5a00dc01d0e06136c167971d0502155460f877d19f2303cbc58cfd063a041a00bc069117e44bc0d58bbf009201cc67e966d1979003e66e801d009e01a446288bf10b221c48978017181e44dc60f86db001e315420b84d50132341c18d86ed00365adc0188bbe801f00dc00e804f02da005c60786d505de)) (q (ReplayFast.packedGroup 6 0x33ac67086b50071005e96488b519fd0056aea8cb90cae32fa009c3e32baa448cb1d87ed0cce004c6658c43175e09dc39f86550016146408b40138fda004c62789a711f63162009c4670fda19540098bb919d616ac59140138fda15bc72490f700262f2c47d8bc280271cfc233865504ee0a543178851043100465918e4f1c5a1d9c7244005abaa001407b400f80460002005c46708d232fa002c0d706f5000e0028003195e001c04c800b2baa31ec6498009038e017400782cb167a0eec2518275002a0f72007c003000a32bc00380990016575400481c7099200a41dd803f213d002e0028003000232ba001c00b001e0044001400f80260014007805d078a4dac5d1400b8026001400e88cb105223243c488bf23723254007805d13a6275c0278011000652ac2b683f507e6168c12a815701c2112c00b803b00162fd41b68860802f53cc0b6939f079500460098005001e01748d983ca8017004c007805d077200c437a800a801f003c0098005002e0e040278011072e2e8c64a8567003a047402a88bf0ff648cc8dc8199111a57a459f967b0d3a189415381888023005c001800f0026001464a84d7003a22fc8dc888d0c3a18a400885e9194a1bbc279803317e9003e0098005002e000c007803b0dea007446388bf109e46e40a3802100e60f7c0248c7d194a19cc64a80c5002215a436d854d237e157c20a918d02da123462e8816804300140098ba30a66001a00ec013000a013c160874a802f004c002801d1929003e0098005167e004c0078003000a32b4366804f04ea1c0445f916318323252007c013000a32b4366804f002e0efc010803b04662fd459f800f0e0100860028013004232940358c7d002e3254009804f000a0efc65686cd058218aa010c017077e06cc0098005195a1b340278675192a00d408e88bf0ff6458c0cc8b3f050a013200bc013000a2e8c0098005192a004c0028cad002e00ec0278567034a21d498540178026001465686cd009201cc6528c7d192a02b459f4013800e000404c805d0ca6013caea801700265a0401d8c7109ae159c9e78055118a1fdc406923311661df4010800917cd008639c86d505de590463a907b18e605ac59740178ca6013c00b869b0daa0024a508bea802f5bac46388810ca600fc1464005800e00840158003000a005c01683c9000a013c2bc8760805b00240fb4017802e00b41e48002805b005c1de802103021b7c09791b3082e177c1718142802f005c0018021005700ac8d982e280571d3c3bd810a802f0014015974b11a2483c00b402b83660084b8e8074804301741e1802100ba0014027805b24665d6c50588d080431594010803b00ba00142b5857500563234338812d166500ae2378c70804315c402e80050dda1d64468832100822cca002c74f027e1d3c3bd8033000a000c8d9805e800b1d3c003877b00660f2406688d91052008402e803f008e0f4c00283f48043001c2bc81b30cd600cc5f9838105de0e940e284d0801b1d8c3b4800c801f04c4017400b89b61552000c0010efa002c34193990085002e019800b00020e043be805e8017000c000800701321df40058c43116600840f7400b80da1df404c8653009e003c46588290cc60512000c0330016001c0008003004a06b401280990006012c04c802b0daa1dca015cbdb00430f9430e86190c3e0b4c05a965b0ffe0082005c00701320004005802b03fa0172015c741001658ec00185970eaa0bb408c8b5b00061d04005963b0b2e1d54176811907062cf2005c099000658cc005802b175e048c0b1402b8132002c0168009005500b695a80990016160c09b8009162e0e9416d92028017316462181ef097a0b4c1f293350c3e214c3c593388003001c0018009000217c4005800d0e3200b4028805300ae304cb978b7c80af04dc00e8b1680a70f0417783a50246046457e93331609014600185f10016003438c802d00a217c4005800d0e3200b4004800300a6304c09b8b1680a7002c3788741001a1c6400185f1005a1a0cb95856500120264177811916b60e9400183c102e60b6ca4e8823103a0fd43ea82cb039602c402c83bb0b623f42016d5b10132014c62c802d189d014e0018099009e014c0f7910b104e198a029c04f2b621a0cb95800d01321bc43a0802505ae014c4d3866908d9014e1bc976d0c1e18ea005c5f1077a0f8404c800b009e014c0f788a52215014e0018051835a0092005c00300120f84005802b026e2c5c0918b048017002c028876701321d0462c802d024e313a016c65700b900ae3228bc3099a304a005c3e10012026400183670e4e0b8c1dd811b00160b4c32281ef021a2e12000c09900120eec015858d00021bc402b802d2ce201a439a402d80ae00ac00480990d061bc43a0837700c21d9c38e800310aa00b4b9d960b00a500b60168065022602840c540658006033c07f978d012d00b6001802d21320f040df40618056163406a405780561d0402b83430306003202bc02b0b1a000437882ac8057002404c86f10e8255448f4963b00ae0b8c016885500560d0c03082ad0e36043a030c061299e3fe202bc0990fe601c437891e92aa21a0c3a0805706860d3c0334057800601dc38e805706ee019419781a916c9019600181c912ba01940d74077ace20d82015c09900060b8c0168855005501c63789551069a) (q (ReplayFast.packedGroup 4 0x24001800102ca000c04c80050ef60114012400581321dec0228b768007003c002800d0016000a007d5d5001a1dec03195d500210016007800500231dec8d98148801f003400282c9001e00240d98bd7175e2e1400f801312c60e94177808117865d442c080fb11aa234446c884f1102453c41483870c3e0a3406180de801f0014149800d027d0016006809900090036004800f001a004400991b3001a0592009c01f03dd00463bd801a801f002401b800d8006575426484c100120264027801101561df43789683001a0b5c1dd82e3213d003600880ab0efa1bc4b4184c10ca6013c3a588c711025a2caea800d1376513a006c01101561df437896830982194c027874b118e2204b45884f108e575404c81b3001e26ec00640118982013c329874b11921e24155400fa276162c10c400d8982194c027874b118e2204b45801907322e92002c0010006003caea802909920054009800b0aca1bf432a8005002e009c5e18021001a0074037886a800b000c00795d50052132400980050016159432a801080432ee49648bc2803b2ee447d8bca80230efc00840178006003caea802909920054009800b0aca06cc0fe801700061954b8d85f12886575401480f916b62d3c47d8b6a802f0a4c32a889b11324744422878505ca086420a9127002e) (ReplayFast.packedGroup 1 0x1c001800500021d3c9b5813e8007000c00080250e9e00243bd8044800b00043a7803c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34345 : (runProg 6 (evenMask 217) (s34345,get4 s34345 0) p34345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34345 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,(R Z7429 u16 16),(R u1 Z4 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4606 u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1700 65),(R Z5382 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2690,Z6494,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z170 68),Z3778,Z7586,(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z4934,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1986,(R Z5674 u102 102),Z1986,Z1986⟩,⟨(R u117 Z2845 117),(R Z6782 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4108 u120 120),(R Z7807 u64 64),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R Z5068 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2182 106),(R Z5831 u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7007,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4292,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1447,(R Z5204 u120 120),Z1447,Z1447⟩,⟨Z2415,Z6193,Z2415,Z2415⟩,⟨Z3319,(R Z7197 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7453 u16 16),(R u65 Z25 65)⟩,⟨Z914,(R (R Z4644 u109 109) u126 126),Z914,Z914⟩,⟨Z1789,(R (R Z5413 u120 120) u126 126),Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6560,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3830,Z7647,(R u65 Z218 65)⟩,⟨Z1143,Z4976,Z1143,Z1143⟩,⟨Z2021,(R Z5699 u102 102),Z2021,Z2021⟩,⟨(R u57 Z2921 57),(R Z6838 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4154 u86 86),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1316,(R (R Z5107 u86 86) u109 109),Z1316,Z1316⟩,⟨Z2224,(R Z5866 u126 126),Z2224,Z2224⟩,⟨Z3093,(R Z7071 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z690 78),(R Z4390 u109 109),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1499,(R (R Z5256 u102 102) u126 126),Z1499,Z1499⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R Z6298 u16 16),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3376,Z7254,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,(R Z7476 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z961 91),Z4708,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),(R Z5538 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),Z6630,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z317,Z3874,Z7688,Z317⟩,⟨Z1177,(R Z5010 u126 126),Z1177,Z1177⟩,⟨(R u48 Z2044 48),(R Z5731 u109 109),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2941 121),Z6915,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4198,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1372 91),(R (R Z5140 u86 86) u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u48 Z2247 48),Z6010,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7117 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z722,(R Z4478 u102 102),Z722,Z722⟩,⟨(R u32 Z1556 32),(R Z5289 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2598,Z6354,Z2598,Z2598⟩,⟨Z3424,(R Z7301 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,Z7520,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z4909 u86 86) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),(R Z5579 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2762 53),(R Z6708 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4056,Z7751,(R u4 Z353 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5047 u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2123 121),(R (R Z5794 u109 109) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4244,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1391 91),(R (R Z5179 u86 86) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2320 u46 46),(R Z6110 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3244,(R Z7166 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z742,(R Z4524 u109 109),Z742,Z742⟩,⟨(R u91 Z1597 91),Z5337,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2648,Z6426,Z2648,Z2648⟩,⟨Z3495,(R Z7396 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R Z7434 u16 16),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4616 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),(R Z5388 u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2706,Z6533,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z174 68),Z3794,(R Z7622 u64 64),(R u68 Z174 68)⟩,⟨Z1088,Z4941,Z1088,Z1088⟩,⟨Z2000,(R (R Z5678 u102 102) u126 126),Z2000,Z2000⟩,⟨Z2875,(R Z6787 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z421 65),Z4118,(R Z7822 u64 64),(R u65 Z421 65)⟩,⟨Z1296,(R Z5074 u86 86),Z1296,Z1296⟩,⟨Z2196,(R (R Z5835 u109 109) u126 126),Z2196,Z2196⟩,⟨(R Z3073 u64 64),(R Z7026 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z639,Z4302,Z639,Z639⟩,⟨Z1470,Z5224,Z1470,Z1470⟩,⟨Z2420,Z6214,Z2420,Z2420⟩,⟨Z3337,(R Z7226 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R (R Z7460 u16 16) u64 64),(R u65 Z30 65)⟩,⟨Z924,(R Z4678 u120 120),Z924,Z924⟩,⟨Z1802,(R Z5417 u126 126),Z1802,Z1802⟩,⟨(R u53 Z2731 53),(R Z6568 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3835,Z7654,(R Z250 u14 14)⟩,⟨Z1156,(R Z4993 u102 102),Z1156,Z1156⟩,⟨Z2025,(R (R Z5704 u102 102) u120 120),Z2025,Z2025⟩,⟨(R u57 Z2928 57),Z6850,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4166 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,(R Z5112 u86 86),Z1328,Z1328⟩,⟨Z2230,(R Z5870 u120 120),Z2230,Z2230⟩,⟨Z3097,(R Z7076 u16 16),Z3097,Z3097⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4404,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u32 Z1504 32),Z5262,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6310 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R Z7264 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3680,(R (R Z7482 u16 16) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4716 u120 120) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z5554,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),Z6661,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z327,Z3878,(R Z7704 u64 64),Z327⟩,⟨Z1181,(R Z5025 u120 120),Z1181,Z1181⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z5744,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z2945 121),Z6926,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z541,Z4212,Z541,Z541⟩,⟨(R u91 Z1376 91),(R Z5159 u86 86),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2266 u42 42),Z6038,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7127 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4498 u102 102) u120 120),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u32 Z1563 32),(R Z5303 u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2602,Z6370,Z2602,Z2602⟩,⟨Z3430,Z7333,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3737,Z7529,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z4915 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R Z5583 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),Z6725,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4074 u102 102),(R Z7758 u64 64),(R u68 Z367 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5051 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2166 106),Z5808,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3002 57),Z6965,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4250,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1405 32),(R (R Z5183 u86 86) u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u48 Z2403 48),Z6126,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3257,Z7176,Z3257,Z3257⟩⟩,⟨⟨Z746,(R Z4538 u120 120),Z746,Z746⟩,⟨(R u32 Z1607 32),(R Z5354 u102 102),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2660,Z6453,Z2660,Z2660⟩,⟨Z3501,(R Z7401 u16 16),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R Z7442 u16 16),(R u1 Z16 1)⟩,⟨Z882,(R Z4630 u109 109),Z882,Z882⟩,⟨(R u106 Z1746 106),(R Z5394 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2715 u120 120),Z6545,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3803,Z7635,(R u1 Z186 1)⟩,⟨Z1100,(R Z4950 u126 126),Z1100,Z1100⟩,⟨Z2008,(R (R Z5684 u102 102) u109 109),Z2008,Z2008⟩,⟨(R Z2883 u64 64),Z6800,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4134 u86 86),(R Z7832 u64 64),(R u65 Z428 65)⟩,⟨Z1305,(R Z5082 u86 86),Z1305,Z1305⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨Z3084,(R Z7036 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z681 78),Z4312,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1474,(R Z5231 u120 120),Z1474,Z1474⟩,⟨Z2446,Z6242,Z2446,Z2446⟩,⟨Z3352,Z7232,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7466 u16 16),(R u65 Z34 65)⟩,⟨(R Z941 u27 27),Z4690,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1813,(R Z5527 u102 102),Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R Z6600 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3859,Z7667,Z281⟩,⟨Z1161,(R Z4999 u102 102),Z1161,Z1161⟩,⟨Z2029,(R Z5717 u109 109),Z2029,Z2029⟩,⟨(R u121 Z2933 121),(R Z6883 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z4175 u86 86) u120 120),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1336,(R (R Z5129 u86 86) u102 102),Z1336,Z1336⟩,⟨Z2235,Z5914,Z2235,Z2235⟩,⟨Z3101,Z7085,Z3101,Z3101⟩⟩,⟨⟨(R u78 Z699 78),(R Z4408 u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1511 32),Z5267,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6326 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,Z7280,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3686,Z7501,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z4726,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z5558,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),(R Z6670 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z332,Z3882,(R Z7731 u64 64),Z332⟩,⟨(R u32 Z1187 32),(R Z5031 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5748 u120 120) u126 126),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2950 57),(R Z6934 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4224 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1381 91),(R Z5164 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z6066,Z2276,Z2276⟩,⟨Z3229,Z7134,Z3229,Z3229⟩⟩,⟨⟨Z734,(R (R Z4508 u102 102) u126 126),Z734,Z734⟩,⟨Z1573,(R (R Z5308 u120 120) u126 126),Z1573,Z1573⟩,⟨Z2610,Z6394,Z2610,Z2610⟩,⟨Z3446,Z7353,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3756,(R Z7538 u64 64),(R u68 Z162 68)⟩,⟨Z1023,(R (R Z4919 u86 86) u126 126),Z1023,Z1023⟩,⟨Z1928,(R (R Z5655 u102 102) u109 109),Z1928,Z1928⟩,⟨(R u53 Z2817 53),Z6742,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4086,(R Z7768 u64 64),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5055,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z5812 u120 120) u126 126),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z3026 121),Z6976,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z614,Z4270,Z614,Z614⟩,⟨(R u91 Z1422 91),(R (R (R Z5188 u86 86) u120 120) u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u48 Z2407 48),Z6140,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3261,(R Z7189 u16 16),Z3261,Z3261⟩⟩,⟨⟨Z751,(R Z4548 u126 126),Z751,Z751⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5360 u102 102),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2666,Z6469,Z2666,Z2666⟩,⟨Z3527,(R Z7412 u16 16),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z7448 u16 16),(R u65 Z21 65)⟩,⟨Z899,(R (R Z4635 u109 109) u120 120),Z899,Z899⟩,⟨Z1779,Z5409,Z1779,Z1779⟩,⟨(R u53 Z2721 53),Z6550,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3826,Z7643,(R u65 Z208 65)⟩,⟨Z1132,Z4970,Z1132,Z1132⟩,⟨Z2014,(R Z5695 u102 102),Z2014,Z2014⟩,⟨(R u57 Z2916 57),Z6823,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z440,(R (R Z4143 u86 86) u102 102),(R Z7842 u64 64),Z440⟩,⟨Z1310,(R Z5087 u86 86),Z1310,Z1310⟩,⟨Z2220,(R Z5862 u126 126),Z2220,Z2220⟩,⟨Z3089,(R Z7067 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z686 78),Z4378,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1495,(R Z5247 u102 102),Z1495,Z1495⟩,⟨(R (R Z2450 u109 109) u112 112),Z6270,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3359,(R Z7247 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R Z7471 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z952 91),Z4698,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1817,(R Z5531 u102 102),Z1817,Z1817⟩,⟨(R u117 Z2741 117),Z6618,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z303,Z3864,(R Z7677 u64 64),Z303⟩,⟨Z1172,(R Z5004 u109 109),Z1172,Z1172⟩,⟨Z2033,(R Z5723 u126 126),Z2033,Z2033⟩,⟨(R u121 Z2937 121),(R Z6902 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4184 u86 86) u126 126),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1340,(R (R (R Z5134 u86 86) u102 102) u120 120),Z1340,Z1340⟩,⟨Z2239,Z5989,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7094 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z718,(R Z4416 u126 126),Z718,Z718⟩,⟨(R u78 Z1532 78),(R Z5283 u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2560,(R Z6344 u16 16),Z2560,Z2560⟩,⟨Z3417,(R Z7292 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3719,(R Z7511 u64 64),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),(R Z4732 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),(R (R Z5564 u109 109) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),(R Z6686 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3886,Z7742,(R u4 Z340 4)⟩,⟨Z1198,(R Z5035 u109 109),Z1198,Z1198⟩,⟨(R u57 Z2102 57),(R Z5790 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2974 121),(R Z6940 u16 16),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4238 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1387 91),(R (R Z5169 u86 86) u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2293 u112 112),Z6078,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3234 u64 64),Z7155,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z738,(R Z4512 u102 102),Z738,Z738⟩,⟨Z1593,(R Z5328 u102 102),Z1593,Z1593⟩,⟨Z2634,Z6409,Z2634,Z2634⟩,⟨Z3488,Z7364,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3761,Z7567,(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),Z4928,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u46 46),(R Z5660 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2821 53),(R Z6763 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z387,Z4098,(R Z7786 u64 64),Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5062 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2177 106),(R (R Z5824 u109 109) u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3036 121),Z6995,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4282 u109 109),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1430 91),Z5194,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u48 Z2411 48),Z6158,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z7193 u16 16),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z756,(R Z4592 u109 109),Z756,Z756⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5368,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2671,(R Z6489 u64 64),Z2671,Z2671⟩,⟨Z3536,(R Z7424 u16 16),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R Z7431 u16 16),(R u1 Z8 1)⟩,⟨Z811,(R Z4608 u120 120),Z811,Z811⟩,⟨Z1706,Z5384,Z1706,Z1706⟩,⟨Z2692,Z6502,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z171 68),Z3780,(R Z7596 u64 64),(R u68 Z171 68)⟩,⟨Z1079,(R Z4935 u126 126),Z1079,Z1079⟩,⟨Z1990,(R Z5675 u102 102),Z1990,Z1990⟩,⟨(R u117 Z2846 117),(R Z6783 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4110,(R Z7811 u64 64),(R u1 Z398 1)⟩,⟨Z1288,(R Z5070 u86 86),Z1288,Z1288⟩,⟨(R u106 Z2186 106),(R (R Z5832 u109 109) u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7008 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4294,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1450,Z5205,Z1450,Z1450⟩,⟨Z2416,Z6202,Z2416,Z2416⟩,⟨Z3323,(R Z7199 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7454 u16 16),(R u65 Z26 65)⟩,⟨(R Z915 u86 86),(R Z4646 u109 109),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1790,(R Z5414 u120 120),Z1790,Z1790⟩,⟨(R u53 Z2727 53),Z6561,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3831,Z7649,(R u65 Z219 65)⟩,⟨Z1146,(R Z4977 u126 126),Z1146,Z1146⟩,⟨Z2022,(R (R Z5700 u102 102) u126 126),Z2022,Z2022⟩,⟨(R u57 Z2922 57),Z6842,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4156 u86 86),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1317,(R Z5109 u86 86),Z1317,Z1317⟩,⟨Z2225,Z5867,Z2225,Z2225⟩,⟨Z3094,(R Z7072 u16 16),Z3094,Z3094⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4392 u109 109),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1500,(R Z5257 u102 102),Z1500,Z1500⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R Z6302 u16 16),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3378,(R Z7256 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7477 u16 16),Z88⟩,⟨Z966,(R (R Z4713 u120 120) u126 126),Z966,Z966⟩,⟨(R u4 Z1828 4),(R Z5540 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),Z6634,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z321,Z3875,Z7691,Z321⟩,⟨Z1178,Z5011,Z1178,Z1178⟩,⟨(R u48 Z2047 48),Z5738,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2942 121),(R Z6916 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z532,Z4200,Z532,Z532⟩,⟨(R u91 Z1373 91),(R Z5142 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u48 Z2248 48),Z6018,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7119,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z723,(R Z4480 u102 102),Z723,Z723⟩,⟨(R u32 Z1557 32),(R (R Z5290 u109 109) u126 126),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2599,Z6358,Z2599,Z2599⟩,⟨Z3425,(R Z7304 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3732,Z7522,(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R Z4910 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z5580,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),(R Z6710 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4058,(R Z7753 u64 64),(R u68 Z361 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5048,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R Z5795 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6953,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4245 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1392 91),(R Z5180 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2321,Z6114,Z2321,Z2321⟩,⟨Z3245,(R Z7171 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z743,Z4530,Z743,Z743⟩,⟨(R u91 Z1598 91),(R Z5338 u126 126),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z6438,Z2649,Z2649⟩,⟨Z3496,(R Z7397 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,(R Z7435 u16 16),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4618,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5389,Z1735,Z1735⟩,⟨Z2707,Z6537,Z2707,Z2707⟩⟩,⟨⟨Z175,Z3799,(R Z7626 u64 64),Z175⟩,⟨Z1090,Z4943,Z1090,Z1090⟩,⟨Z2001,(R Z5679 u102 102),Z2001,Z2001⟩,⟨Z2878,(R Z6788 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),Z4120,Z7824,(R u65 Z422 65)⟩,⟨Z1299,(R (R Z5076 u86 86) u102 102),Z1299,Z1299⟩,⟨Z2198,(R Z5836 u109 109),Z2198,Z2198⟩,⟨(R Z3074 u64 64),Z7028,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),Z4303,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1471,Z5226,Z1471,Z1471⟩,⟨Z2421,Z6222,Z2421,Z2421⟩,⟨Z3339,Z7227,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7461 u16 16),(R u65 Z31 65)⟩,⟨Z930,Z4682,Z930,Z930⟩,⟨Z1803,(R Z5521 u102 102),Z1803,Z1803⟩,⟨(R u53 Z2732 53),Z6570,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z251,Z3837,(R Z7659 u64 64),Z251⟩,⟨Z1157,(R (R Z4994 u102 102) u109 109),Z1157,Z1157⟩,⟨Z2026,(R (R Z5705 u102 102) u126 126),Z2026,Z2026⟩,⟨(R u57 Z2929 57),(R Z6855 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4168 u86 86),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1329,(R (R Z5113 u86 86) u126 126),Z1329,Z1329⟩,⟨Z2232,(R (R Z5871 u120 120) u126 126),Z2232,Z2232⟩,⟨Z3098,(R Z7079 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4405 u120 120),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1505,Z5263,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6314 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,Z7272,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3682,(R Z7486 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R Z4718 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R Z5555 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),Z6662,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z328,Z3879,Z7706,Z328⟩,⟨Z1182,Z5026,Z1182,Z1182⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5745 u126 126),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z2946,Z6930,Z2946,Z2946⟩⟩,⟨⟨Z546,Z4218,Z546,Z546⟩,⟨(R u91 Z1377 91),(R Z5160 u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2270 106),(R Z6042 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7128,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4500 u102 102) u120 120),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1567,(R Z5305 u126 126),Z1567,Z1567⟩,⟨Z2605,Z6377,Z2605,Z2605⟩,⟨Z3441,Z7334,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3738,(R Z7530 u64 64),(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),(R Z4916 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),(R Z5584 u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),(R Z6730 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4076 u102 102),Z7760,(R u68 Z371 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5052 u120 120) u126 126),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5809 u126 126),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u57 Z3010 57),(R Z6970 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4258,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1406 32),(R (R Z5185 u86 86) u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 Z2404 48),Z6129,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3258,Z7182,Z3258,Z3258⟩⟩,⟨⟨Z747,(R Z4540 u120 120),Z747,Z747⟩,⟨(R u32 Z1608 32),(R (R Z5355 u102 102) u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2661,Z6454,Z2661,Z2661⟩,⟨Z3503,(R Z7405 u16 16),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3586,(R (R Z7443 u16 16) u64 64),(R u1 Z17 1)⟩,⟨Z885,(R Z4632 u109 109),Z885,Z885⟩,⟨(R Z1761 u102 102),(R (R Z5395 u109 109) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2716,Z6546,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z202 65),Z3806,Z7637,(R u65 Z202 65)⟩,⟨Z1129,Z4951,Z1129,Z1129⟩,⟨Z2010,(R (R (R Z5685 u102 102) u109 109) u126 126),Z2010,Z2010⟩,⟨(R Z2884 u64 64),(R Z6805 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4136 u86 86),Z7834,(R u65 Z430 65)⟩,⟨Z1307,(R (R Z5084 u86 86) u120 120),Z1307,Z1307⟩,⟨Z2215,(R Z5859 u120 120),Z2215,Z2215⟩,⟨Z3085,(R Z7038 u16 16),Z3085,Z3085⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4374 u102 102),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1476,Z5232,Z1476,Z1476⟩,⟨Z2447,Z6253,Z2447,Z2447⟩,⟨Z3353,Z7233,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R (R Z7467 u16 16) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z942 u27 27),Z4692,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1814,(R (R Z5528 u102 102) u120 120),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z6602,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z289,Z3860,(R Z7672 u64 64),Z289⟩,⟨Z1163,(R (R Z5000 u102 102) u126 126),Z1163,Z1163⟩,⟨Z2030,Z5719,Z2030,Z2030⟩,⟨(R u121 Z2934 121),(R Z6886 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z493,(R (R Z4176 u86 86) u120 120),Z493,Z493⟩,⟨Z1337,(R (R (R Z5130 u86 86) u102 102) u109 109),Z1337,Z1337⟩,⟨Z2236,Z5958,Z2236,Z2236⟩,⟨Z3102,Z7086,Z3102,Z3102⟩⟩,⟨⟨Z705,Z4410,Z705,Z705⟩,⟨(R u32 Z1513 32),(R Z5277 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6330 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z7282 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3688,Z7502,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),Z4727,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),(R Z5561 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),(R Z6672 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z333,Z3883,Z7735,Z333⟩,⟨(R u32 Z1191 32),(R (R Z5032 u109 109) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z5749 u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z2951 57),(R Z6936 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4230,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1384 91),(R (R Z5166 u86 86) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2278,Z6070,Z2278,Z2278⟩,⟨Z3231,Z7135,Z3231,Z3231⟩⟩,⟨⟨Z735,(R Z4509 u102 102),Z735,Z735⟩,⟨(R u91 Z1590 91),(R Z5309 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2611,(R Z6398 u64 64),Z2611,Z2611⟩,⟨Z3462,Z7356,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3758,(R Z7556 u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R Z4920 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R Z5657 u102 102),Z1931,Z1931⟩,⟨(R u53 Z2818 53),(R Z6747 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4088,(R Z7775 u64 64),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),(R Z5056 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z5813 u120 120),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u121 Z3027 121),(R Z6981 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z615,Z4272,Z615,Z615⟩,⟨(R u91 Z1423 91),(R (R Z5189 u86 86) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u48 Z2408 48),Z6142,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3263,(R Z7190 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z752,Z4550,Z752,Z752⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5361 u102 102) u126 126),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2667,Z6470,Z2667,Z2667⟩,⟨Z3530,(R Z7421 u16 16),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z7450 u16 16),(R u65 Z22 65)⟩,⟨Z905,(R (R Z4636 u109 109) u120 120),Z905,Z905⟩,⟨Z1782,(R Z5410 u126 126),Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z6552,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,Z7644,(R u65 Z212 65)⟩,⟨Z1134,(R Z4971 u109 109),Z1134,Z1134⟩,⟨Z2016,(R (R Z5696 u102 102) u126 126),Z2016,Z2016⟩,⟨(R u57 Z2917 57),Z6827,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4144 u86 86) u102 102),(R Z7847 u64 64),(R Z461 u14 14)⟩,⟨Z1311,(R (R Z5103 u86 86) u102 102),Z1311,Z1311⟩,⟨Z2221,(R Z5863 u120 120),Z2221,Z2221⟩,⟨Z3090,(R Z7068 u16 16),Z3090,Z3090⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4380,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1496,(R Z5249 u102 102),Z1496,Z1496⟩,⟨(R (R Z2451 u109 109) u112 112),Z6286,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3372,Z7250,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,(R Z7472 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z954 91),(R Z4702 u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1818,Z5533,Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z6622,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z304,Z3866,(R Z7681 u64 64),Z304⟩,⟨Z1174,Z5007,Z1174,Z1174⟩,⟨(R u48 Z2035 48),Z5724,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2938 121),Z6905,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4186 u86 86),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1368 91),(R (R Z5135 u86 86) u102 102),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2240,Z5990,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7107,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z719,Z4418,Z719,Z719⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),Z5284,(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2576,(R (R Z6346 u16 16) u64 64),Z2576,Z2576⟩,⟨Z3418,(R Z7295 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3721,Z7513,(R u4 Z149 4)⟩,⟨(R u68 Z999 68),(R Z4904 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z5565 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R Z6688 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3958 u120 120),(R Z7747 u64 64),(R u4 Z341 4)⟩,⟨(R u32 Z1200 32),Z5042,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5791 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6941 u16 16),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4240 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1388 91),(R (R (R Z5170 u86 86) u109 109) u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2316 u46 46),Z6090,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7157 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z739,Z4518,Z739,Z739⟩,⟨Z1594,Z5329,Z1594,Z1594⟩,⟨Z2639,Z6418,Z2639,Z2639⟩,⟨Z3489,Z7368,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3762,Z7568,(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R Z4929 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R (R Z5661 u102 102) u126 126),Z1977,Z1977⟩,⟨(R u53 Z2822 53),(R Z6764 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4102,(R Z7790 u64 64),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5064 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2178 106),(R Z5827 u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3037 121),Z6999,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4284 u109 109),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1435,Z5197,Z1435,Z1435⟩,⟨Z2412,Z6162,Z2412,Z2412⟩,⟨(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R Z7194 u16 16),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z757,Z4598,Z757,Z757⟩,⟨(R u1 Z1663 1),(R Z5369 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z6490 u64 64),Z2677,Z2677⟩,⟨Z3538,(R Z7425 u16 16),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R Z7432 u16 16),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4610,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5386 u120 120),Z1712,Z1712⟩,⟨Z2694,Z6509,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z172 68),Z3787,(R Z7604 u64 64),(R u68 Z172 68)⟩,⟨Z1082,Z4936,Z1082,Z1082⟩,⟨Z1995,(R (R Z5676 u102 102) u120 120),Z1995,Z1995⟩,⟨(R u117 Z2847 117),(R Z6784 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4114 u126 126),(R Z7817 u64 64),(R u65 Z415 65)⟩,⟨Z1293,(R (R Z5071 u86 86) u126 126),Z1293,Z1293⟩,⟨Z2189,(R (R (R Z5833 u109 109) u120 120) u126 126),Z2189,Z2189⟩,⟨Z3052,(R Z7015 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z633 78),Z4296,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1461,(R Z5206 u126 126),Z1461,Z1461⟩,⟨Z2417,Z6206,Z2417,Z2417⟩,⟨Z3331,(R Z7200 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7455 u16 16),(R u65 Z27 65)⟩,⟨(R Z916 u86 86),(R Z4648 u109 109),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1791,(R Z5415 u126 126),Z1791,Z1791⟩,⟨(R u53 Z2728 53),Z6562,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z225,Z3832,Z7650,Z225⟩,⟨Z1151,Z4978,Z1151,Z1151⟩,⟨Z2023,(R Z5701 u102 102),Z2023,Z2023⟩,⟨(R u57 Z2926 57),Z6846,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4158 u86 86) u109 109),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1319,(R Z5110 u86 86),Z1319,Z1319⟩,⟨Z2226,(R Z5868 u126 126),Z2226,Z2226⟩,⟨Z3095,(R Z7073 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R u78 Z692 78),Z4398,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1501 32),Z5259,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z6306 u16 16),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3380,Z7259,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3672,(R (R Z7478 u16 16) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R (R Z4714 u120 120) u126 126),Z970,Z970⟩,⟨(R u4 Z1831 4),Z5541,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),Z6642,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z322,Z3876,Z7695,Z322⟩,⟨Z1179,(R Z5021 u109 109),Z1179,Z1179⟩,⟨(R u48 Z2050 48),Z5740,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2943 121),(R Z6917 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4206 u102 102),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1374 91),(R (R Z5146 u86 86) u126 126),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u48 Z2249 48),(R Z6026 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7122,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z724,(R Z4490 u102 102),Z724,Z724⟩,⟨(R u32 Z1561 32),(R Z5291 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2600,Z6361,Z2600,Z2600⟩,⟨Z3427,(R Z7305 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3733,Z7525,(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R Z4912 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R Z5581 u120 120),Z1871,Z1871⟩,⟨(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R Z6716 u16 16),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u68 Z365 68),Z4060,Z7756,(R u68 Z365 68)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5049 u126 126),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z5806,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z3000 57),(R Z6958 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4246 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1393 91),(R (R Z5181 u86 86) u126 126),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨Z3246,(R Z7172 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z744,Z4534,Z744,Z744⟩,⟨Z1599,Z5339,Z1599,Z1599⟩,⟨Z2658,Z6442,Z2658,Z2658⟩,⟨Z3498,(R Z7399 u16 16),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R Z7436 u16 16),(R u1 Z14 1)⟩,⟨Z859,Z4620,Z859,Z859⟩,⟨(R Z1736 u42 42),(R Z5391 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2713 u120 120),Z6538,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3800,(R Z7632 u64 64),(R u1 Z176 1)⟩,⟨Z1093,(R Z4948 u120 120),Z1093,Z1093⟩,⟨Z2003,(R (R Z5682 u102 102) u109 109),Z2003,Z2003⟩,⟨(R Z2880 u64 64),(R Z6791 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4122 u86 86),(R Z7826 u64 64),(R u65 Z424 65)⟩,⟨Z1300,(R Z5077 u86 86),Z1300,Z1300⟩,⟨Z2207,(R (R Z5837 u109 109) u126 126),Z2207,Z2207⟩,⟨(R Z3075 u64 64),(R Z7030 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4306 u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1472,(R Z5227 u109 109),Z1472,Z1472⟩,⟨Z2444,(R Z6232 u64 64),Z2444,Z2444⟩,⟨Z3341,Z7228,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7462 u16 16),(R u65 Z32 65)⟩,⟨(R Z938 u27 27),Z4683,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1805,(R Z5523 u102 102),Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z6577,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3854,Z7661,(R Z254 u14 14)⟩,⟨Z1158,(R Z4997 u102 102),Z1158,Z1158⟩,⟨Z2027,(R Z5706 u102 102),Z2027,Z2027⟩,⟨(R u121 Z2930 121),(R Z6873 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4170 u86 86),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1334,(R Z5114 u86 86),Z1334,Z1334⟩,⟨Z2233,(R Z5872 u126 126),Z2233,Z2233⟩,⟨Z3099,(R Z7080 u16 16),Z3099,Z3099⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4406 u120 120),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1507,(R Z5264 u120 120),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6318 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,Z7275,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3683,(R (R Z7487 u16 16) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R Z4720 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z5556,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2752 117),Z6666,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z329,Z3880,Z7721,Z329⟩,⟨(R u32 Z1184 32),(R Z5027 u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2079 u102 102) u120 120),Z5746,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z2947 57),(R Z6931 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4220,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1378 91),(R (R Z5161 u86 86) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2271 106),Z6061,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3183 u46 46),Z7129,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z732,(R Z4502 u102 102),Z732,Z732⟩,⟨Z1568,Z5306,Z1568,Z1568⟩,⟨Z2606,Z6378,Z2606,Z2606⟩,⟨Z3443,(R Z7342 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3739,Z7533,(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R (R Z4917 u86 86) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),(R Z5586 u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),(R Z6733 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4078,(R Z7762 u64 64),(R u68 Z372 68)⟩,⟨Z1235,(R Z5053 u120 120),Z1235,Z1235⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5810,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u57 Z3011 57),Z6972,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,(R Z4266 u102 102),Z599,Z599⟩,⟨(R u32 Z1407 32),(R Z5186 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u48 Z2405 48),Z6130,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3259,Z7186,Z3259,Z3259⟩⟩,⟨⟨Z749,Z4542,Z749,Z749⟩,⟨(R u32 Z1611 32),(R Z5357 u102 102),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2663,Z6456,Z2663,Z2663⟩,⟨Z3505,(R Z7409 u16 16),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7444 u16 16),(R u1 Z18 1)⟩,⟨Z887,(R (R Z4633 u109 109) u120 120),Z887,Z887⟩,⟨Z1765,(R Z5396 u109 109),Z1765,Z1765⟩,⟨(R Z2717 u120 120),Z6548,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3808,Z7641,(R u65 Z206 65)⟩,⟨Z1130,(R Z4967 u102 102),Z1130,Z1130⟩,⟨Z2012,(R (R Z5686 u102 102) u109 109),Z2012,Z2012⟩,⟨(R Z2885 u64 64),Z6812,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4141 u86 86) u102 102),(R Z7836 u64 64),(R u65 Z431 65)⟩,⟨Z1308,(R Z5085 u86 86),Z1308,Z1308⟩,⟨Z2216,(R Z5860 u126 126),Z2216,Z2216⟩,⟨Z3086,(R Z7052 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z684 78),(R Z4375 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1479,(R Z5233 u126 126),Z1479,Z1479⟩,⟨(R (R Z2448 u109 109) u112 112),Z6262,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3355,(R Z7237 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,(R Z7468 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z943 u27 27),(R Z4694 u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1815,(R Z5529 u102 102),Z1815,Z1815⟩,⟨(R u117 Z2739 117),Z6606,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z301,Z3861,Z7675,Z301⟩,⟨Z1164,(R Z5001 u102 102),Z1164,Z1164⟩,⟨Z2031,Z5720,Z2031,Z2031⟩,⟨(R u121 Z2935 121),Z6898,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4178 u86 86),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1338,(R (R Z5132 u86 86) u102 102),Z1338,Z1338⟩,⟨Z2237,(R Z5970 u16 16),Z2237,Z2237⟩,⟨Z3103,Z7089,Z3103,Z3103⟩⟩,⟨⟨Z716,Z4412,Z716,Z716⟩,⟨(R u32 Z1515 32),Z5280,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6338 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R Z7286 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3691,Z7506,(R u4 Z145 4)⟩,⟨(R u4 Z987 4),Z4728,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),(R (R Z5562 u109 109) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),Z6678,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,Z3884,Z7739,Z334⟩,⟨(R u32 Z1193 32),(R Z5033 u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2083,(R Z5750 u126 126),Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z6937 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4234,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1385 91),(R (R Z5167 u86 86) u109 109),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2282 106),Z6074,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3232 u64 64),(R Z7136 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z736,(R Z4510 u102 102),Z736,Z736⟩,⟨(R u91 Z1591 91),(R Z5310 u126 126),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,(R Z6400 u64 64),Z2613,Z2613⟩,⟨Z3465,Z7360,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3759,(R Z7560 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),Z4923,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R Z5658 u102 102),Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z6749 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4090 u109 109),(R Z7781 u64 64),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),(R Z5057 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z5815,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u121 Z3028 121),Z6986,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z618,Z4278,Z618,Z618⟩,⟨(R u91 Z1424 91),(R Z5191 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u48 Z2409 48),Z6145,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u126 126),(R Z7191 u16 16),(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z753,Z4552,Z753,Z753⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5362 u102 102),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2668,Z6471,Z2668,Z2668⟩,⟨Z3531,(R (R Z7422 u16 16) u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7451 u16 16),(R u65 Z23 65)⟩,⟨(R Z911 u86 86),(R Z4638 u109 109),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1787,Z5411,Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z6557,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3828,Z7645,(R u65 Z213 65)⟩,⟨Z1135,Z4974,Z1135,Z1135⟩,⟨Z2018,(R Z5697 u102 102),Z2018,Z2018⟩,⟨(R u57 Z2918 57),(R Z6828 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4146 u86 86),(R Z7848 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨Z1314,(R Z5104 u86 86),Z1314,Z1314⟩,⟨Z2222,(R (R Z5864 u120 120) u126 126),Z2222,Z2222⟩,⟨Z3091,(R Z7069 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4386,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1497,(R (R Z5254 u102 102) u120 120),Z1497,Z1497⟩,⟨(R u48 Z2459 48),(R Z6292 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3373,Z7251,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,(R (R Z7473 u16 16) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R Z4704 u126 126),Z956,Z956⟩,⟨(R u4 Z1822 4),(R Z5534 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),(R Z6626 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z306,Z3868,(R Z7686 u64 64),Z306⟩,⟨Z1175,(R Z5008 u120 120),Z1175,Z1175⟩,⟨(R u48 Z2038 48),(R (R Z5728 u109 109) u120 120),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2939 121),Z6911,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4190,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1369 91),(R (R (R Z5136 u86 86) u102 102) u126 126),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7108,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z720,Z4420,Z720,Z720⟩,⟨Z1553,(R Z5287 u109 109),Z1553,Z1553⟩,⟨Z2582,(R (R Z6348 u16 16) u64 64),Z2582,Z2582⟩,⟨Z3420,(R Z7297 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,Z7516,(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z4905 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z5577 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z6702,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4050 u86 86),Z7748,(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),Z5044,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5792 u109 109) u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2976 121),(R Z6943 u16 16),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4242,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1389 91),(R (R Z5171 u86 86) u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2318 u46 46),(R Z6098 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3237,Z7160,Z3237,Z3237⟩⟩,⟨⟨Z740,Z4520,Z740,Z740⟩,⟨Z1595,(R Z5332 u109 109),Z1595,Z1595⟩,⟨Z2645,Z6422,Z2645,Z2645⟩,⟨Z3491,(R Z7369 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,Z7576,(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),Z4932,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1982,(R Z5662 u102 102),Z1982,Z1982⟩,⟨(R u117 Z2843 117),(R Z6778 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4104,(R Z7795 u64 64),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5065 u86 86) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z5828 u109 109) u120 120),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7000 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4290,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1436,(R Z5200 u109 109),Z1436,Z1436⟩,⟨Z2413,(R Z6168 u64 64),Z2413,Z2413⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R Z7195 u16 16),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z785 78),Z4602,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1689 65),Z5370,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,(R Z6492 u64 64),Z2681,Z2681⟩,⟨Z3540,(R Z7426 u16 16),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3563,(R (R Z7433 u16 16) u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z4614 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5387,Z1724,Z1724⟩,⟨Z2700,Z6510,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z173 68),Z3789,(R Z7617 u64 64),(R u68 Z173 68)⟩,⟨Z1087,Z4938,Z1087,Z1087⟩,⟨Z1998,(R Z5677 u102 102),Z1998,Z1998⟩,⟨(R u117 Z2848 117),(R Z6785 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4116 u126 126),Z7820,(R u65 Z418 65)⟩,⟨Z1294,(R Z5072 u86 86),Z1294,Z1294⟩,⟨Z2194,(R (R Z5834 u109 109) u120 120),Z2194,Z2194⟩,⟨Z3072,(R Z7021 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z637,(R Z4298 u120 120),Z637,Z637⟩,⟨Z1469,(R Z5223 u102 102),Z1469,Z1469⟩,⟨Z2418,Z6210,Z2418,Z2418⟩,⟨Z3335,(R (R Z7201 u16 16) u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7459 u16 16),(R u65 Z28 65)⟩,⟨Z917,Z4674,Z917,Z917⟩,⟨Z1796,Z5416,Z1796,Z1796⟩,⟨(R u53 Z2729 53),(R Z6566 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3833,(R Z7651 u64 64),(R Z249 u14 14)⟩,⟨Z1153,(R Z4991 u102 102),Z1153,Z1153⟩,⟨Z2024,(R (R (R Z5703 u102 102) u120 120) u126 126),Z2024,Z2024⟩,⟨(R u57 Z2927 57),(R Z6847 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z469,(R (R Z4160 u86 86) u109 109),Z469,Z469⟩,⟨Z1325,(R (R Z5111 u86 86) u120 120),Z1325,Z1325⟩,⟨Z2228,(R (R Z5869 u120 120) u126 126),Z2228,Z2228⟩,⟨Z3096,(R Z7074 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4402,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1502 32),(R Z5260 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R Z6309 u16 16),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3382,Z7263,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3675,(R Z7481 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4715 u120 120) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z5551 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),Z6654,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z323,Z3877,(R Z7696 u64 64),Z323⟩,⟨Z1180,Z5024,Z1180,Z1180⟩,⟨Z2053,(R Z5743 u120 120),Z2053,Z2053⟩,⟨(R u121 Z2944 121),Z6920,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4210,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1375 91),(R (R Z5157 u86 86) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u48 Z2261 48),(R Z6028 u64 64),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3180 u64 64),Z7126,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z725,(R Z4494 u102 102),Z725,Z725⟩,⟨(R u32 Z1562 32),(R Z5299 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2601,Z6362,Z2601,Z2601⟩,⟨Z3428,(R (R Z7306 u16 16) u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3735,Z7528,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R (R Z4913 u86 86) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R (R Z5582 u120 120) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,Z6719,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),Z4068,Z7757,(R u68 Z366 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5050,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2164 106),(R Z5807 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3001 57),Z6964,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4248 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R Z5182 u86 86),Z1394,Z1394⟩,⟨(R u48 Z2402 48),Z6122,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3247,(R Z7173 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z745,Z4536,Z745,Z745⟩,⟨(R Z1603 u96 96),(R Z5352 u102 102),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2659,(R Z6448 u64 64),Z2659,Z2659⟩,⟨Z3500,(R Z7400 u16 16),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R Z7438 u16 16),(R u1 Z15 1)⟩,⟨Z864,(R Z4626 u109 109),Z864,Z864⟩,⟨(R Z1738 u42 42),(R (R Z5393 u109 109) u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2714 u120 120),Z6541,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3801,Z7633,(R u1 Z180 1)⟩,⟨Z1098,Z4949,Z1098,Z1098⟩,⟨Z2007,(R (R (R Z5683 u102 102) u109 109) u120 120),Z2007,Z2007⟩,⟨(R Z2881 u64 64),(R (R Z6792 u16 16) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4124 u86 86),(R Z7831 u64 64),(R u65 Z427 65)⟩,⟨Z1302,(R (R Z5080 u86 86) u109 109),Z1302,Z1302⟩,⟨Z2210,(R Z5855 u126 126),Z2210,Z2210⟩,⟨Z3083,(R Z7035 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z680 78),Z4310,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1473,Z5230,Z1473,Z1473⟩,⟨Z2445,(R Z6234 u16 16),Z2445,Z2445⟩,⟨Z3351,Z7229,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R Z7465 u16 16),(R u65 Z33 65)⟩,⟨Z940,(R Z4686 u126 126),Z940,Z940⟩,⟨Z1808,(R (R Z5524 u102 102) u109 109),Z1808,Z1808⟩,⟨(R u53 Z2736 53),Z6578,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z3858,(R Z7666 u64 64),(R (R Z277 u86 86) u102 102)⟩,⟨Z1160,(R (R Z4998 u102 102) u120 120),Z1160,Z1160⟩,⟨Z2028,(R (R Z5707 u102 102) u126 126),Z2028,Z2028⟩,⟨(R u121 Z2932 121),(R Z6882 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4174 u86 86) u120 120),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1335,(R (R Z5127 u86 86) u102 102),Z1335,Z1335⟩,⟨Z2234,(R Z5895 u16 16),Z2234,Z2234⟩,⟨Z3100,(R (R Z7081 u16 16) u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4407 u120 120),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1509,(R Z5266 u126 126),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6322 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3388,(R Z7277 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3684,(R (R Z7488 u16 16) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R Z4722 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R Z5557 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R Z6669 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z330,Z3881,(R Z7722 u64 64),Z330⟩,⟨Z1186,Z5028,Z1186,Z1186⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z5747 u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z2948 57),(R Z6933 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4222 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1379 91),(R (R Z5163 u86 86) u126 126),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2272 106),Z6062,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3211,Z7131,Z3211,Z3211⟩⟩,⟨⟨Z733,(R (R Z4506 u102 102) u126 126),Z733,Z733⟩,⟨Z1569,(R Z5307 u120 120),Z1569,Z1569⟩,⟨Z2607,Z6382,Z2607,Z2607⟩,⟨Z3445,Z7347,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3741,Z7536,(R u68 Z161 68)⟩,⟨Z1018,(R Z4918 u86 86),Z1018,Z1018⟩,⟨(R u117 Z1913 117),(R Z5654 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2810 53),Z6736,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4080,(R Z7767 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5054 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2171 106),(R Z5811 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3013 57),Z6973,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z612,(R Z4268 u102 102),Z612,Z612⟩,⟨(R Z1418 u27 27),(R (R Z5187 u86 86) u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u48 Z2406 48),Z6138,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3260,(R Z7187 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z750,(R Z4546 u126 126),Z750,Z750⟩,⟨(R u32 Z1617 32),(R (R Z5359 u102 102) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2665,Z6462,Z2665,Z2665⟩,⟨Z3506,(R (R Z7410 u16 16) u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7447 u16 16),(R u65 Z20 65)⟩,⟨Z888,(R (R Z4634 u109 109) u120 120),Z888,Z888⟩,⟨Z1773,(R Z5406 u126 126),Z1773,Z1773⟩,⟨(R Z2718 u120 120),Z6549,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R Z7642 u64 64),(R u65 Z207 65)⟩,⟨Z1131,Z4968,Z1131,Z1131⟩,⟨Z2013,(R Z5693 u102 102),Z2013,Z2013⟩,⟨(R u57 Z2914 57),Z6819,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z436,(R (R Z4142 u86 86) u102 102),(R Z7841 u64 64),Z436⟩,⟨Z1309,(R (R Z5086 u86 86) u126 126),Z1309,Z1309⟩,⟨Z2219,Z5861,Z2219,Z2219⟩,⟨Z3088,(R Z7053 u16 16),Z3088,Z3088⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4376 u102 102),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1485,Z5234,Z1485,Z1485⟩,⟨(R (R Z2449 u109 109) u112 112),Z6266,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3357,Z7242,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R Z7469 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z948 91),(R Z4696 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1816,(R (R Z5530 u102 102) u126 126),Z1816,Z1816⟩,⟨(R u117 Z2740 117),Z6610,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z302,Z3862,Z7676,Z302⟩,⟨Z1165,Z5003,Z1165,Z1165⟩,⟨(R u48 Z2032 48),(R Z5721 u120 120),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2936 121),(R Z6900 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z515,(R (R Z4182 u86 86) u126 126),Z515,Z515⟩,⟨Z1339,(R (R Z5133 u86 86) u102 102),Z1339,Z1339⟩,⟨Z2238,Z5982,Z2238,Z2238⟩,⟨Z3104,Z7092,Z3104,Z3104⟩⟩,⟨⟨Z717,(R Z4414 u126 126),Z717,Z717⟩,⟨Z1518,(R Z5281 u120 120),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6342 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,(R Z7291 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3718,Z7510,(R u4 Z146 4)⟩,⟨(R u4 Z989 4),(R Z4730 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R Z5563 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z6682,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R Z7740 u64 64),(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),(R (R Z5034 u109 109) u126 126),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2095 57),(R Z5752 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2955 57),(R Z6938 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4236,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1386 91),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2284 106),Z6077,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3233 u64 64),(R Z7144 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z737,(R Z4511 u102 102),Z737,Z737⟩,⟨(R u91 Z1592 91),(R Z5312 u126 126),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,Z6402,Z2623,Z2623⟩,⟨Z3467,(R Z7361 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3760,(R Z7566 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),Z4926,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u46 46),(R (R Z5659 u102 102) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2820 53),Z6752,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z384,(R Z4092 u109 109),Z7784,Z384⟩,⟨(R u121 Z1271 121),(R (R Z5061 u86 86) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2176 106),(R Z5816 u126 126),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6991 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z619,Z4280,Z619,Z619⟩,⟨(R u91 Z1429 91),(R (R Z5192 u86 86) u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u48 Z2410 48),Z6146,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u126 126),(R Z7192 u16 16),(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z755,(R Z4590 u109 109),Z755,Z755⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5367,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2670,Z6486,Z2670,Z2670⟩,⟨Z3534,(R Z7423 u16 16),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R (R Z7452 u16 16) u64 64),(R u65 Z24 65)⟩,⟨(R Z913 u86 86),(R (R Z4642 u109 109) u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1788,(R Z5412 u120 120),Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z6558,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3829,Z7646,(R u65 Z214 65)⟩,⟨Z1137,(R Z4975 u120 120),Z1137,Z1137⟩,⟨Z2020,(R (R Z5698 u102 102) u120 120),Z2020,Z2020⟩,⟨(R u57 Z2920 57),Z6833,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4148 u86 86),(R Z7852 u64 64),(R Z464 u42 42)⟩,⟨Z1315,(R Z5106 u86 86),Z1315,Z1315⟩,⟨Z2223,(R Z5865 u120 120),Z2223,Z2223⟩,⟨Z3092,(R Z7070 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R u78 Z689 78),Z4388,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1498,(R Z5255 u102 102),Z1498,Z1498⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6294 u16 16),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3375,Z7252,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R Z7474 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z958 91),Z4706,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),Z5537,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R Z6628 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z307,Z3873,(R Z7687 u64 64),Z307⟩,⟨Z1176,Z5009,Z1176,Z1176⟩,⟨(R u48 Z2039 48),(R (R Z5730 u109 109) u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2940 121),Z6914,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z523,Z4192,Z523,Z523⟩,⟨(R u91 Z1370 91),(R (R Z5137 u86 86) u102 102),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2242,Z6006,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7112,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z721,(R Z4470 u102 102),Z721,Z721⟩,⟨(R u32 Z1555 32),(R (R Z5288 u109 109) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2585,Z6350,Z2585,Z2585⟩,⟨Z3422,(R Z7298 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,Z7517,(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R Z4907 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z5578,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),(R Z6706 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4054,Z7749,(R u4 Z347 4)⟩,⟨Z1205,(R Z5045 u126 126),Z1205,Z1205⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5793 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6944 u16 16),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4243,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1390 91),(R Z5178 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2319 u46 46),(R Z6100 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3243,(R Z7162 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z741,(R Z4522 u109 109),Z741,Z741⟩,⟨(R u91 Z1596 91),(R Z5336 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2647,Z6425,Z2647,Z2647⟩,⟨Z3493,(R Z7387 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3776,(R Z7577 u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R Z4933 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,(R (R Z5672 u102 102) u109 109),Z1984,Z1984⟩,⟨(R u117 Z2844 117),(R Z6781 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4106 u120 120),(R Z7796 u64 64),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R Z5067 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z5830 u109 109) u126 126),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u121 Z3039 121),Z7003,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4291,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1446 u96 96),Z5203,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2414,(R Z6174 u16 16),Z2414,Z2414⟩,⟨Z3317,(R Z7196 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z786 78),Z4604,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1698 65),(R Z5371 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2689,Z6493,Z2689,Z2689⟩,⟨Z3542,(R Z7428 u16 16),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34345 ok34345)
