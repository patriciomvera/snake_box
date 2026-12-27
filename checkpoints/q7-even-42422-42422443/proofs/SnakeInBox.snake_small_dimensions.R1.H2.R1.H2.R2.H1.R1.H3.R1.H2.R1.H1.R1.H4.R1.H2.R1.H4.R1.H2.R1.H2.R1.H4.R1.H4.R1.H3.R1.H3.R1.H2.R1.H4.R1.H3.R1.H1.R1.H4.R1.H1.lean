import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s30707 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 7231844337501482516506) (lf 90117)) (node (lf 88859811120682653817520134) (lf 131951999451188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966939791) (lf 1144040757645852726) (lf 14966939791) (lf 14966939791)) (node (lf 1958119) (lf 1044959921273897028) (lf 1958119) (lf 1958119))) (node (node (lf 1646745) (lf 10604290168) (lf 1153025968949411872) (lf 1646745)) (node (lf 105015240155279) (lf 95665565057068) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415303) (lf 981902374564741206) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 1153009474932572172) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 125353251864630) (lf 7305793455477668479024) (lf 5570207763)) (node (lf 1564735) (lf 95665565106222) (lf 1564735) (lf 1564735)) (node (lf 6376071249) (lf 140754333827084) (lf 6376071249) (lf 6376071249)) (node (lf 3211529) (lf 7674701296663068655630) (lf 3211529) (lf 3211529))) (node (node (lf 14832377997) (lf 119855693889626) (lf 8560289168072744091736) (lf 14832377997)) (node (lf 5436416069) (lf 139646432919604) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404873) (lf 1022413883174158368) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424567) (lf 936856480001851412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3449251) (lf 7305766421785276301338) (lf 1204359)) (node (lf 7046766629) (lf 119857371365434) (lf 7046766629) (lf 7046766629)) (node (lf 16174948557) (lf 1035945568885194810) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347153) (lf 1022439175700070488) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624270987) (lf 8926494764) (lf 6789194542823244169252) (lf 13624270987)) (node (lf 62125695688721) (lf 119852807667756) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120901705) (lf 1026940570130219098) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164280) (lf 7674728317161321299980) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256777027746147745798) (lf 112159246352442) (lf 1153049059767681072) (lf 10256777027746147745798)) (node (lf 17248542905) (lf 1026916379263451182) (lf 17248542905) (lf 17248542905)) (node (lf 1892579) (lf 140754333843470) (lf 1892579) (lf 1892579)) (node (lf 3326223) (lf 936831191234035732) (lf 3326223) (lf 3326223))) (node (node (lf 122608365592731) (lf 126452763689062) (lf 122608365592731) (lf 122608365592731)) (node (lf 1663051) (lf 1035953265466703924) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 1022424878559035428) (lf 909387) (lf 909387)) (node (lf 3195205) (lf 7674539171474529533974) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 3506559) (lf 7010501426313609642016) (lf 1613957)) (node (lf 3154485291) (lf 1080981568917209174) (lf 3154485291) (lf 3154485291)) (node (lf 14430134467) (lf 126452159529018) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 693631310173995020) (lf 974947) (lf 974947))) (node (node (lf 1215997189231337478) (lf 1035923580867362862) (lf 1153035864822644772) (lf 1215997189231337478)) (node (lf 12013813906) (lf 963882476215304236) (lf 12013813906) (lf 12013813906)) (node (lf 9224371956933029675210) (lf 125352648048740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69826975096895) (lf 6051207674188580175886) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3825410069) (lf 139647037456442) (lf 8560226103384309628990) (lf 3825410069)) (node (lf 5570601027) (lf 981880384600621102) (lf 5570601027) (lf 5570601027)) (node (lf 8707908163813707907236) (lf 17181728788) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277083) (lf 936836688792256532) (lf 3277083) (lf 3277083))) (node (node (lf 1319057) (lf 139647037456508) (lf 1319057) (lf 1319057)) (node (lf 51132458688525) (lf 119852807700534) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859755) (lf 140748629237798) (lf 1859755) (lf 1859755)) (node (lf 3424599) (lf 8117306065240637866006) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598033) (lf 10604306490) (lf 7674638256163890004000) (lf 598033)) (node (lf 26941189349391) (lf 126454441377894) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 8855419052257054507084) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 5903651734897633214476) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 131950321729588) (lf 1153030367398641702) (lf 3288604689)) (node (lf 1515577) (lf 1080990361923141676) (lf 1515577) (lf 1515577)) (node (lf 8523604059) (lf 1022399588180606988) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106302) (lf 1153009475066789902) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1270064576834265098) (lf 981902375571374166) (lf 1153043563551637572) (lf 1270064576834265098)) (node (lf 15369576645) (lf 112155286749236) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 1022407285701640218) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 140748628738068) (lf 3440941) (lf 3440941))) (node (node (lf 88255274378863047984037892) (lf 918829992099020846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 1080981565829988406) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 1022431476971077688) (lf 16175177957) (lf 16175177957)) (node (lf 3391845) (lf 7674701301061115166742) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286727) (lf 3457393) (lf 7674584209669826576410) (lf 286727)) (node (lf 783718705347707014) (lf 10603675702) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1071971074081079438) (lf 8322482230) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958063) (lf 1022438074980466758) (lf 1958063) (lf 1958063))) (node (node (lf 1006739467) (lf 10604306556) (lf 1153029267484344352) (lf 1006739467)) (node (lf 105015105904783) (lf 3892740140) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609976533143) (lf 9371972927815693402198) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 6789194529629104635916) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422773267) (lf 131948911968263) (lf 1153029268558086192) (lf 3422773267)) (node (lf 69823216672815) (lf 918829986595913774) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241853473) (lf 1022407284896333838) (lf 6241853473) (lf 6241853473)) (node (lf 3326217) (lf 1153030365788028942) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615255) (lf 1144034160575987719) (lf 1153043565162250332) (lf 88521357615255)) (node (lf 7047094345) (lf 1080976068271767604) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110461640) (lf 1022425977802244128) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277113) (lf 936857579513495572) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3375485) (lf 7674728324857902694426) (lf 1597579)) (node (lf 11342766245) (lf 10604183610) (lf 11342766245) (lf 11342766245)) (node (lf 132505178579145) (lf 1144031961552699450) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 1044959922884509788) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1155085) (lf 95666437537838) (lf 1153018272636338212) (lf 1155085)) (node (lf 11216124826914795094032) (lf 8053506092) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384921) (lf 1035947769384976474) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 1153035863212032012) (lf 1040507) (lf 1040507))) (node (node (lf 118208171532435) (lf 119855827861562) (lf 7674728341350577111096) (lf 118208171532435)) (node (lf 1515697) (lf 95665833590830) (lf 1515697) (lf 1515697)) (node (lf 57731139018789) (lf 124805575901204) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 720660604922314772) (lf 3277077) (lf 3277077))) (node (node (lf 122608365592719) (lf 131950456045680) (lf 122608365592719) (lf 122608365592719)) (node (lf 1679563) (lf 1144039658134208564) (lf 1679563) (lf 1679563)) (node (lf 614443) (lf 1022439172210409508) (lf 614443) (lf 614443)) (node (lf 3162439) (lf 6125039690877872898070) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 8926461959) (lf 1153011675298037792) (lf 319495)) (node (lf 3959775243) (lf 1026940572411920474) (lf 3959775243) (lf 3959775243)) (node (lf 14832836819) (lf 1144046255204073530) (lf 14832836819) (lf 14832836819)) (node (lf 811059) (lf 882782497342128140) (lf 811059) (lf 811059))) (node (node (lf 96217938911371) (lf 95666572296238) (lf 1153049058962374692) (lf 96217938911371)) (node (lf 93091568007182266614972436) (lf 1144026463994478636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956382669815962) (lf 1080990362728530022) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902398014) (lf 7674521152677973508110) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5973155865) (lf 1035940073541779532) (lf 1153040264614051902) (lf 5973155865)) (node (lf 14161600707) (lf 1026916380605972526) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1022408384944848918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 1044923081459761172) (lf 3277089) (lf 3277089))) (node (node (lf 87650737709102135901454371) (lf 10603675692) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 51132458639373) (lf 8053538870) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023323630321834) (lf 1022421580829409328) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359067) (lf 8117315072439892623382) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187975) (lf 117658348478550) (lf 7231952427191074488352) (lf 1187975)) (node (lf 61027123601455) (lf 131951999549552) (lf 61027123601455) (lf 61027123601455)) (node (lf 48934106488855) (lf 8486529206778466173004) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 1153006176397639692) (lf 1859763) (lf 1859763))) (node (node (lf 10805715087) (lf 139646903238708) (lf 1153042462026727462) (lf 10805715087)) (node (lf 66524279136281) (lf 131949717749804) (lf 66524279136281) (lf 66524279136281)) (node (lf 140202699612375) (lf 1022408384273760268) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249067249) (lf 1153011674090078222) (lf 17249067249) (lf 17249067249))) (node (node (lf 14698111123) (lf 1080981567239487574) (lf 1153040265150922822) (lf 14698111123)) (node (lf 12027664485213765386246) (lf 131948911968308) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454243913) (lf 1022421579353014298) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522863) (lf 990888681219162132) (lf 3522863) (lf 3522863))) (node (node (lf 1026913085091496068) (lf 1035923582410866734) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8117504253868195217548) (lf 1026940568519524406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1044959920468590648) (lf 1957999) (lf 1957999)) (node (lf 3359079) (lf 1153029266813255702) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 1153012774407028762) (lf 548875)) (node (lf 1035923583015338118) (lf 125354929586230) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 981896874993221690) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 140754334302278) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2885902347) (lf 95666437472300) (lf 8560226086891635212320) (lf 2885902347)) (node (lf 8781442908838841073806) (lf 126450682724396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 9371981935014948159574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 8191147079233580695564) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 9060679734) (lf 8191291214212866113584) (lf 12013756563)) (node (lf 17114325151) (lf 1035923578652377134) (lf 17114325151) (lf 17114325151)) (node (lf 1585318752055656480) (lf 1022424877082640398) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3260685) (lf 1153043559927758862) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282383) (lf 1080989263820882020) (lf 105014166282383) (lf 105014166282383)) (node (lf 14564270279) (lf 1080981565829988404) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 1022439171941974048) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3440955) (lf 140751447654420) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 8560226083593100328986) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 981896879556739148) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 119855089664058) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014896) (lf 140752723886174) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9887797121270128132100) (lf 918829990421299246) (lf 1153022670682914852) (lf 9887797121270128132100)) (node (lf 11879702673) (lf 117653516009516) (lf 11879702673) (lf 11879702673)) (node (lf 52232909840411) (lf 9372026973210245202010) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056411) (lf 1153049057351761932) (lf 2056411) (lf 2056411))) (node (node (lf 963857191877664902) (lf 126450682773511) (lf 1153040264211398712) (lf 963857191877664902)) (node (lf 2105521) (lf 9371864819434403758126) (lf 2105521) (lf 2105521)) (node (lf 107598678076771388835266596) (lf 124807320944660) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 1044919782924828692) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104910) (lf 1144046255808168048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 131949449314356) (lf 1663171) (lf 1663171)) (node (lf 2056429) (lf 1022418281623388198) (lf 2056429) (lf 2056429)) (node (lf 3293511) (lf 7231844335302459260950) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 95668115906606) (lf 7231871362397781671968) (lf 1368199)) (node (lf 24741897609229) (lf 119857371643994) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443482329) (lf 8043744298613848326220) (lf 16443482329) (lf 16443482329)) (node (lf 2056437) (lf 5903633720499123699724) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 1144009971924451374) (lf 7674674288259443916838) (lf 1187857)) (node (lf 34638441930775) (lf 1144031961552699436) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725718605901) (lf 1144040757646032998) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358953183) (lf 1153006176531857422) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14563942553) (lf 112159246712908) (lf 8560289153779092930622) (lf 14563942553)) (node (lf 11953832472922519257092) (lf 1035923580129165358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 1022425977131155478) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 882795691481792532) (lf 3227941) (lf 3227941))) (node (node (lf 11476983971) (lf 125354929586220) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114897932) (lf 981896874993221686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 1022438073504071728) (lf 7584194637) (lf 7584194637)) (node (lf 3490139) (lf 7674638250666331865110) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187973) (lf 125354929856612) (lf 8560118000500578123808) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 139648580960380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151174) (lf 1035940072535146572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 6789122472035066576908) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026940557) (lf 112159246352438) (lf 7674674293757002055728) (lf 14026940557)) (node (lf 11511308765289616048152) (lf 139646433460268) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114587351) (lf 1022424876948422668) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 7231916388498450808846) (lf 3227907) (lf 3227907))) (node (node (lf 981871590588432522) (lf 117656804884566) (lf 1153049061244076102) (lf 981871590588432522)) (node (lf 14430036163) (lf 112155286782004) (lf 14430036163) (lf 14430036163)) (node (lf 62129454227529) (lf 1022435873004388378) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309873) (lf 972878680487821332) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 1144009973467955246) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 119855089664054) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 1044959920871243838) (lf 8523735143) (lf 8523735143)) (node (lf 3539303) (lf 1153035863883120662) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 7674674281662374150170) (lf 1138821)) (node (lf 3825541159) (lf 10604216374) (lf 3825541159) (lf 3825541159)) (node (lf 62127843418129) (lf 112158239719482) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 1044959922079203408) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476770955) (lf 112159112134700) (lf 8560280130087163756576) (lf 11476770955)) (node (lf 1450033) (lf 139646432870444) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 117656066654294) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 8117396131735627300876) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836929063844724740) (lf 139646903238710) (lf 1153040263674527792) (lf 10182836929063844724740)) (node (lf 1564833) (lf 1144009971319881774) (lf 1564833) (lf 1564833)) (node (lf 827491) (lf 1022438071222370318) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 792716001010696212) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031895) (lf 1144039658604183652) (lf 105014032031895) (lf 105014032031895)) (node (lf 15638012101) (lf 1080983764853276724) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 1022408385884373028) (lf 893003) (lf 893003)) (node (lf 3162431) (lf 140752387293204) (lf 3162431) (lf 3162431)))) (node (node (node (lf 303109) (lf 3383707) (lf 1153043560733065242) (lf 303109)) (node (lf 15637815465) (lf 1144026466142371916) (lf 15637815465) (lf 15637815465)) (node (lf 1794259) (lf 125352647884858) (lf 1794259) (lf 1794259)) (node (lf 9445818463007429755056) (lf 5903597691702104670220) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 918813498284261508) (lf 963865986829303854) (lf 7969876235535350530084) (lf 918813498284261508)) (node (lf 1080961229026295952) (lf 131948912001068) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 104576584825608357357895706) (lf 1035953266674679908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1711436586065756252) (lf 936826793187508238) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2214797335) (lf 8926494778) (lf 1153049060304551992) (lf 2214797335)) (node (lf 17248493729) (lf 963865985822670894) (lf 17248493729) (lf 17248493729)) (node (lf 128108474179749) (lf 124809065988116) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 792721498568917012) (lf 3326231) (lf 3326231))) (node (node (lf 158331889188880) (lf 139647037456504) (lf 158331889188880) (lf 158331889188880)) (node (lf 1679437) (lf 139646433427508) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 1022431475763118118) (lf 2056431) (lf 2056431)) (node (lf 3490125) (lf 1153009475603660822) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335879) (lf 10604290102) (lf 1153012774809681952) (lf 335879)) (node (lf 11068532857727317475340) (lf 125354929750116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134155184308434) (lf 963882478765523020) (lf 134155184308434) (lf 134155184308434)) (node (lf 2056439) (lf 7305586270103599759372) (lf 2056439) (lf 2056439))) (node (node (lf 5435957263) (lf 119855693643828) (lf 7969849215037097885734) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 1080989262411497516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853197) (lf 139646433460344) (lf 14832853197) (lf 14832853197)) (node (lf 141304358756543) (lf 6789122473134578204686) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 50031738707987) (lf 1144026464464650316) (lf 1153030369411907652) (lf 50031738707987)) (node (lf 13758931139) (lf 9372026949020989390894) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394278) (lf 1022439171270885398) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227943) (lf 792724797103849492) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 139648580960300) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 1144026463994478646) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 140754334122032) (lf 7315693613) (lf 7315693613)) (node (lf 3408225) (lf 7674674279463350894614) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253521) (lf 131951999451141) (lf 7969849211738563002400) (lf 1253521)) (node (lf 97318524510375) (lf 981880382318559276) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311441748119) (lf 112158508515404) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 7674566187574735667212) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252850316) (lf 117656804573238) (lf 7674701315354766327856) (lf 7674638256168252850316)) (node (lf 11585104751532957909018) (lf 981880382318608430) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144036915530088606) (lf 1022438071088152588) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3514795) (lf 1153018271159943182) (lf 3514795) (lf 3514795))) (node (node (lf 1269901) (lf 1026940570868416602) (lf 8560289163674697580624) (lf 1269901)) (node (lf 4899528773) (lf 126450682773556) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 140752723329050) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 990896377800671252) (lf 3473717) (lf 3473717))) (node (node (lf 30239724199971) (lf 117658348077108) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027382927) (lf 1144039658134208566) (lf 14027382927) (lf 14027382927)) (node (lf 17114734831) (lf 1022431477776384068) (lf 17114734831) (lf 17114734831)) (node (lf 3391851) (lf 1153042460952985622) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 7674566195271317061658) (lf 155653)) (node (lf 88859811120685952419553286) (lf 10604183604) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966907023) (lf 131949449314358) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 140752723673156) (lf 16040911023) (lf 16040911023))) (node (node (lf 1646761) (lf 10604183559) (lf 7305793446681575456800) (lf 1646761)) (node (lf 131403519221903) (lf 95665833492524) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441649815) (lf 981902374833176662) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7231862344203410636812) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 126452763508790) (lf 7674728336952530599984) (lf 1812127763)) (node (lf 34638576148527) (lf 95665833541678) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376071201) (lf 124804099375118) (lf 6376071201) (lf 6376071201)) (node (lf 3227913) (lf 1153025967741452302) (lf 3227913) (lf 3227913))) (node (node (lf 1810593) (lf 119855828107354) (lf 1153043564893814872) (lf 1810593)) (node (lf 5973286981) (lf 963882476215304244) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 1022418281220735008) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473719) (lf 972885277557686292) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335431) (lf 3473785) (lf 8191210137324945391642) (lf 1335431)) (node (lf 3825606697) (lf 125354929586234) (lf 3825606697) (lf 3825606697)) (node (lf 14027432081) (lf 1080981565829988410) (lf 14027432081) (lf 14027432081)) (node (lf 141303419347121) (lf 1044959922616074328) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11476885643) (lf 9060712492) (lf 7674638258362913259556) (lf 11476885643)) (node (lf 62125695672361) (lf 125351036895276) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120901657) (lf 9371972930014716657754) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466033208) (lf 1153029266142167052) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84023517546404981246148614) (lf 117656670355514) (lf 7674701319752812838968) (lf 84023517546404981246148614)) (node (lf 12819243169) (lf 1035923578652409902) (lf 12819243169) (lf 12819243169)) (node (lf 1859779) (lf 124804636262420) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 990874387567788052) (lf 3178773) (lf 3178773))) (node (node (lf 105014031999119) (lf 126452897906790) (lf 105014031999119) (lf 105014031999119)) (node (lf 6107537483) (lf 1080989262411497524) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 1022425978070679588) (lf 909355) (lf 909355)) (node (lf 3227973) (lf 8559982887014198624278) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3539327) (lf 7231862355198526914592) (lf 1105927)) (node (lf 3959791659) (lf 117658348355670) (lf 3959791659) (lf 3959791659)) (node (lf 14430134419) (lf 1144040757645852730) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 720652908340871180) (lf 974931) (lf 974931))) (node (node (lf 96217938927759) (lf 1080959577006932014) (lf 1153040262869221412) (lf 96217938927759)) (node (lf 31339638464533) (lf 1080976068271767596) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 1144039658134372452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69826438225983) (lf 6124994650483552600078) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972893717) (lf 981896877879017548) (lf 1153035866567475262) (lf 5972893717)) (node (lf 5033746499) (lf 9371927869829187059758) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 17181925396) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 972865486348091412) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 95668115193900) (lf 1335331) (lf 1335331)) (node (lf 51132727140421) (lf 125351036928054) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056395) (lf 140752723427366) (lf 2056395) (lf 2056395)) (node (lf 3490135) (lf 8560027923010472411158) (lf 3490135) (lf 3490135)))) (node (node (node (lf 598041) (lf 112160790339660) (lf 8117360113933724549152) (lf 598041)) (node (lf 34637904994343) (lf 126454441410662) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106587207) (lf 981896877006602316) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056403) (lf 6493947545257412608012) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 8926462004) (lf 8560226090190170095654) (lf 5436088337)) (node (lf 31339772813353) (lf 126452159529004) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523604055) (lf 1022401787203895308) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 6493992582353198022670) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671579283) (lf 1026938371710943318) (lf 1153049061109858372) (lf 10671579283)) (node (lf 15369609413) (lf 117653515976756) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243941) (lf 1022408385213284378) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457325) (lf 828759092217905172) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414891845003001860) (lf 963865988372807726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793800333) (lf 117655797940278) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 1022435875017654328) (lf 16175177933) (lf 16175177933)) (node (lf 3424613) (lf 1153025968278323222) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 8191093043734633545754) (lf 548871)) (node (lf 8486285992611741450374) (lf 112160789856310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978771065159822) (lf 139646433427510) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1974385) (lf 1022439174492110918) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 139648581017726) (lf 7674737335355692335136) (lf 1812045835)) (node (lf 105015105872015) (lf 112155286732844) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804116066455) (lf 8855473100950141190230) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 7231916387398939181068) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 131950455947318) (lf 8560181059691454447664) (lf 10403111059)) (node (lf 1432213954964668462) (lf 963865983540707374) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 6241787937) (lf 1022408384407977998) (lf 6241787937) (lf 6241787937)) (node (lf 3178765) (lf 1153035863346249742) (lf 3178765) (lf 3178765))) (node (node (lf 88521357615247) (lf 1144034161180262490) (lf 1153049062720471132) (lf 88521357615247)) (node (lf 7047159881) (lf 112158239719476) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461608) (lf 1022431475360464928) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309881) (lf 1044943972181000212) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335443) (lf 3391869) (lf 8560172040397571784730) (lf 1335443)) (node (lf 11879653543) (lf 10604216378) (lf 11879653543) (lf 11879653543)) (node (lf 132505178579089) (lf 1035947767908483130) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 140752723869788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887652990688889487364) (lf 95666571755566) (lf 7674674287159932289060) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 8321941548) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311374549144) (lf 9371981937213971415130) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007707) (lf 1153040261258608652) (lf 1007707) (lf 1007707))) (node (node (lf 711652314142883974) (lf 125353251864634) (lf 1153030368606601272) (lf 711652314142883974)) (node (lf 1515681) (lf 1144009971319914542) (lf 1515681) (lf 1515681)) (node (lf 64328208785445) (lf 124805710135316) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293461) (lf 891797393312530452) (lf 3293461) (lf 3293461))) (node (node (lf 7010483411371519295630) (lf 1144046255204073477) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13758980291) (lf 1080990361923141684) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 1044959919126413348) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211591) (lf 6493974572352735019030) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 139647037456389) (lf 6494001599448057430048) (lf 581639)) (node (lf 11745452195) (lf 1035947771666677850) (lf 11745452195) (lf 11745452195)) (node (lf 14564352197) (lf 8322482234) (lf 14564352197) (lf 14564352197)) (node (lf 679987) (lf 936825693675880460) (lf 679987) (lf 679987))) (node (node (lf 11745222795) (lf 95666438111278) (lf 6789194543922755797030) (lf 11745222795)) (node (lf 11363716796102272647188) (lf 981902372551442476) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810525) (lf 9372026979807314968678) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 8117243010447808053262) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805780631) (lf 1080976069681348684) (lf 8191345265104976052286) (lf 10805780631)) (node (lf 8338874188302428700867) (lf 9371972905825460846638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 1022413882503069718) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457315) (lf 140748226035732) (lf 3457315) (lf 3457315))) (node (node (lf 11208532131) (lf 112160789856300) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114947140) (lf 8321974326) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1022424879364341808) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 1153012774138593302) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253511) (lf 119857371717722) (lf 7674674284960909033504) (lf 1253511)) (node (lf 25841409253391) (lf 1144046257351671920) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232641470535) (lf 1026932873280389196) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 6051252709085342334988) (lf 1728691) (lf 1728691))) (node (node (lf 11879456911) (lf 139647037456436) (lf 1153043561538371622) (lf 11879456911)) (node (lf 11511025036863824265240) (lf 1144046255204073516) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114587355) (lf 1022413881831981068) (lf 17114587355) (lf 17114587355)) (node (lf 17249059056) (lf 6789149494732342476814) (lf 17249059056) (lf 17249059056))) (node (node (lf 14698111115) (lf 1080981567373705302) (lf 8560280150977884684358) (lf 14698111115)) (node (lf 12027736542807803314182) (lf 8053506100) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454243881) (lf 1022424877887946778) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178801) (lf 1044931877552914452) (lf 3178801) (lf 3178801))) (node (node (lf 1026913085091496068) (lf 1080959578684653614) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707800064226900869260) (lf 1035947767908483126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 140752723574840) (lf 7584211047) (lf 7584211047)) (node (lf 3408231) (lf 7674737329858134196246) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 6789194537325686030362) (lf 286739)) (node (lf 1384489) (lf 126454441230390) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 1026932871938015290) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 1022435876628267088) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033385995) (lf 8925904940) (lf 1153035864554209312) (lf 5033385995)) (node (lf 8781505959783715651726) (lf 131948911951916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 1080981566367072342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 8560081960708442816524) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 8926494774) (lf 8560226095687728234544) (lf 14161240211)) (node (lf 140200551768223) (lf 1080959575597170734) (lf 140200551768223) (lf 140200551768223)) (node (lf 1585318752055590944) (lf 1022425976594284558) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3293453) (lf 1153049057485979662) (lf 3293453) (lf 3293453))) (node (node (lf 122606352326799) (lf 125353252028516) (lf 122606352326799) (lf 122606352326799)) (node (lf 15638012103) (lf 117655797940276) (lf 15638012103) (lf 15638012103)) (node (lf 1080992018976014504) (lf 1044959918857977888) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473723) (lf 140751984590868) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3506557) (lf 1153035864151556122) (lf 1089541)) (node (lf 12416524453) (lf 1080976071359070284) (lf 12416524453) (lf 12416524453)) (node (lf 5839151123) (lf 1144034160575987770) (lf 5839151123) (lf 5839151123)) (node (lf 8892402629997261095088) (lf 140754334498910) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9887797121270329483268) (lf 918829990555516974) (lf 7674701308757696561188) (lf 9887797121270329483268)) (node (lf 16174686383) (lf 119852807700524) (lf 16174686383) (lf 16174686383)) (node (lf 50033349713947) (lf 119855089909850) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366109) (lf 720654007852498958) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 963857191810515078) (lf 126452897726522) (lf 8560280143281303289912) (lf 963857191810515078)) (node (lf 2105505) (lf 8043744282121173909550) (lf 2105505) (lf 2105505)) (node (lf 130307766132933) (lf 124807723646996) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227927) (lf 140747823333396) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843072142) (lf 8926494840) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1794251) (lf 131949717749812) (lf 1794251) (lf 1794251)) (node (lf 1941707) (lf 1022421580158320678) (lf 1941707) (lf 1941707)) (node (lf 3342663) (lf 7674566193072293806102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 95668115922990) (lf 7305658338692754096160) (lf 1630343)) (node (lf 26941055082509) (lf 1144034162723766362) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443449541) (lf 8486466156383682871372) (lf 16443449541) (lf 16443449541)) (node (lf 2007267) (lf 6051207673089068548108) (lf 2007267) (lf 2007267))) (node (node (lf 1140973581) (lf 8925921332) (lf 8560118003799113007142) (lf 1140973581)) (node (lf 31339772698647) (lf 1026940568519524396) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369933) (lf 131949717815408) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953151) (lf 6051252710184853962766) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14564139161) (lf 112158508154885) (lf 1153043563148984382) (lf 14564139161)) (node (lf 97926681079912863791333380) (lf 9371981913024715604014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1022431474689376278) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260709) (lf 936838887815544852) (lf 3260709) (lf 3260709))) (node (node (lf 12013854883) (lf 131951999451180) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 1026932871938015286) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 1022439173015715888) (lf 7584194605) (lf 7584194605)) (node (lf 3539291) (lf 8117360108436166410262) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253509) (lf 125354929872996) (lf 1153022670414479392) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 95661135872044) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 103367511432038939215151126) (lf 1035940072803582028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 7010483400919983849484) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879587985) (lf 117653515976709) (lf 8117396151526836600880) (lf 11879587985)) (node (lf 12416516248) (lf 95661135921198) (lf 12416516248) (lf 12416516248)) (node (lf 14967038111) (lf 1022425976460066828) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 7674638246268285353998) (lf 3293443) (lf 3293443))) (node (node (lf 10805797005) (lf 1144031961552699399) (lf 1153040265822011472) (lf 10805797005)) (node (lf 15503909063) (lf 117653516009524) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227497) (lf 1022438072027676698) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375413) (lf 1044936275599491092) (lf 3375413) (lf 3375413))) (node (node (lf 30239724216359) (lf 10603642932) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966989003) (lf 1144034160575987766) (lf 14966989003) (lf 14966989003)) (node (lf 7449927727) (lf 140750239850558) (lf 7449927727) (lf 7449927727)) (node (lf 3211625) (lf 1153040261929697302) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 8191183115727181119514) (lf 1204357)) (node (lf 7046766631) (lf 139648580960310) (lf 7046766631) (lf 7046766631)) (node (lf 7583965257) (lf 112158508154938) (lf 7583965257) (lf 7583965257)) (node (lf 141303419363561) (lf 140751447810128) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13624254603) (lf 131950321729580) (lf 1153042461624074272) (lf 13624254603)) (node (lf 26941189365777) (lf 3892756524) (lf 26941189365777) (lf 26941189365777)) (node (lf 5973401673) (lf 1144031961552978006) (lf 5973401673) (lf 5973401673)) (node (lf 139654554501334) (lf 1153022669072302092) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1243022086067363844) (lf 139646432886791) (lf 8191345257408394657840) (lf 1243022086067363844)) (node (lf 2105535) (lf 918829986595946542) (lf 2105535) (lf 2105535)) (node (lf 843875) (lf 1022439170734014478) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 828744798566531092) (lf 3244303) (lf 3244303))) (node (node (lf 122606218076311) (lf 1144039658738401380) (lf 122606218076311) (lf 122606218076311)) (node (lf 14564335817) (lf 119854821228596) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 1022413883442593828) (lf 892971) (lf 892971)) (node (lf 3350935) (lf 140753058463764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 565253) (lf 3408255) (lf 1153049058291286042) (lf 565253)) (node (lf 15637881001) (lf 981902377114878038) (lf 15637881001) (lf 15637881001)) (node (lf 1728707) (lf 1144039658134208570) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 6493893502061884063756) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 981880385338818606) (lf 8560172045895129923620) (lf 1171471)) (node (lf 3691421747) (lf 8053538860) (lf 3691421747) (lf 3691421747)) (node (lf 104576584816600607743361050) (lf 1035953266943115364) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1711436586065690716) (lf 1044913185855012878) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3825410071) (lf 9060712506) (lf 1153030369009254462) (lf 3825410071)) (node (lf 17248428193) (lf 963865986091106350) (lf 17248428193) (lf 17248428193)) (node (lf 130307497435301) (lf 124809334456340) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162395) (lf 828750296124751892) (lf 3162395) (lf 3162395))) (node (node (lf 10805829785) (lf 139646433460229) (lf 10805829785) (lf 10805829785)) (node (lf 44535388921869) (lf 139646433460276) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958091) (lf 1022438072832983078) (lf 1958091) (lf 1958091)) (node (lf 3244369) (lf 6493992586751244533782) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598023) (lf 10603642887) (lf 6789194540624220913696) (lf 598023)) (node (lf 1433647) (lf 125354929782884) (lf 1433647) (lf 1433647)) (node (lf 134154915823812) (lf 9371909871923351961676) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023651) (lf 7674521151578461880332) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 119855827861556) (lf 8191210143922015158310) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 125352379449388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810637) (lf 127558583541864) (lf 1810637) (lf 1810637)) (node (lf 140204310257855) (lf 7010483402019495477262) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50031738707979) (lf 1144026463994478599) (lf 8560226106682844512324) (lf 50031738707979)) (node (lf 15369543875) (lf 95665834098734) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 1044959918186889238) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 936839987327189012) (lf 3309863) (lf 3309863))) (node (node (lf 29140078370853) (lf 95668115243054) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 981902372551442486) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 1022421581366280248) (lf 8389501005) (lf 8389501005)) (node (lf 3490145) (lf 8117396137233185439766) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384593) (lf 131951999623280) (lf 8117423164328507850784) (lf 1384593)) (node (lf 97318524510351) (lf 1026916379263352876) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110881991) (lf 1144026463994839116) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 8117288045344570212364) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 119855693643830) (lf 8117423173124600873008) (lf 1204243)) (node (lf 11585104751532957843482) (lf 1026916379263402030) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6376104025) (lf 1022439170599796748) (lf 6376104025) (lf 6376104025)) (node (lf 3547567) (lf 7674674275065304383502) (lf 3547567) (lf 3547567))) (node (node (lf 14832328845) (lf 1035947770123173978) (lf 1153043564356943952) (lf 14832328845)) (node (lf 5436416071) (lf 131948912001076) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 140754333941786) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522869) (lf 999903577189629972) (lf 3522869) (lf 3522869))) (node (node (lf 56628540203047) (lf 119857371365428) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040845521) (lf 1080990361923141686) (lf 16040845521) (lf 16040845521)) (node (lf 1974511) (lf 1022435875822960708) (lf 1974511) (lf 1974511)) (node (lf 3457387) (lf 1153043560464629782) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 8560009910810986151962) (lf 90119)) (node (lf 96218610196643) (lf 10604216372) (lf 96218610196643) (lf 96218610196643)) (node (lf 1071978771065159878) (lf 131949717749814) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2089199) (lf 1022431477910601798) (lf 2089199) (lf 2089199))) (node (node (lf 7379454317793767374980) (lf 10604306552) (lf 7674728328156437577760) (lf 7379454317793767374980)) (node (lf 105015105904807) (lf 1144009971319816236) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804250415255) (lf 9371927891819419615318) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 7674584201973245181964) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 126452897726518) (lf 8117450194722365145136) (lf 3422740499)) (node (lf 69823216705591) (lf 1144009971319865390) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376005665) (lf 1022399588314824718) (lf 6376005665) (lf 6376005665)) (node (lf 3260681) (lf 8117450176030667472910) (lf 3260681) (lf 3260681))) (node (node (lf 1810573) (lf 119855828140122) (lf 1153049062452035672) (lf 1810573)) (node (lf 7047028805) (lf 981896874993221684) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 1022421579755667488) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522871) (lf 1044942872669356052) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3187075) (lf 8560145018799807512602) (lf 1204363)) (node (lf 7046832169) (lf 126454441230394) (lf 7046832169) (lf 7046832169)) (node (lf 16174948553) (lf 117655797940282) (lf 16174948553) (lf 16174948553)) (node (lf 132507057660081) (lf 140752723837016) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624369291) (lf 139646903238700) (lf 8117360116132747804708) (lf 13624369291)) (node (lf 62125695672337) (lf 126450682740780) (lf 62125695672337) (lf 62125695672337)) (node (lf 12691900403601495359512) (lf 8855473103149164445786) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543862660726840) (lf 1153030365653811212) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10256777044238889312262) (lf 117656804573242) (lf 7969849224932702535736) (lf 10256777044238889312262)) (node (lf 17248542897) (lf 1080959575597203502) (lf 17248542897) (lf 17248542897)) (node (lf 1859747) (lf 124804904730644) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 1044917583901540372) (lf 3195157) (lf 3195157))) (node (node (lf 122606218043535) (lf 1144040758250029158) (lf 122606218043535) (lf 122606218043535)) (node (lf 6107521091) (lf 125352379449396) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 1022431475628900388) (lf 811083) (lf 811083)) (node (lf 3260741) (lf 1153006177068728342) (lf 3260741) (lf 3260741)))) (node (node (node (lf 122887) (lf 95666437472263) (lf 7674584212968361459744) (lf 122887)) (node (lf 3959808043) (lf 117658348388438) (lf 3959808043) (lf 3959808043)) (node (lf 14698569923) (lf 131949449314362) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 738667307118788620) (lf 974899) (lf 974899))) (node (node (lf 10671497359) (lf 1080959577141149742) (lf 8560280132286187012132) (lf 10671497359)) (node (lf 11363716797751741530148) (lf 112158239719468) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029609626) (lf 1144039658134405220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902529118) (lf 6493929531958414721038) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825475609) (lf 981896878013235276) (lf 8117540274411494113342) (lf 3825475609)) (node (lf 5570650179) (lf 8486529190285791756334) (lf 5570650179) (lf 5570650179)) (node (lf 9003074083391570215076) (lf 1022401787874983958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 990879885126008852) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 10603626540) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 126450682773558) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 140754334040102) (lf 2056363) (lf 2056363)) (node (lf 3211609) (lf 7305658333195195957270) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598057) (lf 117658348462166) (lf 8560081971703559094304) (lf 598057)) (node (lf 26941189316623) (lf 1144040759793533030) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775721031) (lf 981896877275037772) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 7674539165976971395084) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 8053489671) (lf 1153035864956862502) (lf 5436219409)) (node (lf 66524279136309) (lf 1144040757645852716) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451415) (lf 1022405085738827788) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099197104318) (lf 6789140487533087719438) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671579275) (lf 1026938371845161046) (lf 8560226107782356140102) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 119852807667764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1022413882771505178) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 882802288551657492) (lf 3522861) (lf 3522861))) (node (node (lf 88255274414894044227608580) (lf 981880386882322478) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 130305886822541) (lf 117656066375734) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 1022438074040942648) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 7674728322658879438870) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3539313) (lf 1153011674895384602) (lf 155659)) (node (lf 1035920284480454790) (lf 117658348077110) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071978771065127054) (lf 139646433460278) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129722499121) (lf 1044959921408114758) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812062219) (lf 139648580960263) (lf 8560181050895361425440) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 119852807651372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571270) (lf 1035945570093285462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 7674638245168773726220) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 8926462006) (lf 1153030368069730352) (lf 12013723795)) (node (lf 12819226783) (lf 981880382318624814) (lf 12819226783) (lf 12819226783)) (node (lf 5973352481) (lf 1022413881966198798) (lf 5973352481) (lf 5973352481)) (node (lf 3195149) (lf 1153040261392826382) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282395) (lf 1035953267547095140) (lf 1153049062854688862) (lf 105014166282395)) (node (lf 13490512069) (lf 1144026463994478644) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 1022435873407041568) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 140750776483860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1153029267081691162) (lf 1597587)) (node (lf 12416524455) (lf 139648580960314) (lf 12416524455) (lf 12416524455)) (node (lf 1080978823225868432) (lf 1080983764853276730) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419117745) (lf 140754334482524) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9887797105876965343236) (lf 95666437570606) (lf 8117396144929766834212) (lf 9887797105876965343236)) (node (lf 11879702697) (lf 139646432886828) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 1080983765390327898) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 1153042460281896972) (lf 1007675) (lf 1007675))) (node (node (lf 7895918115861830975622) (lf 126450682773509) (lf 8560226100085774745656) (lf 7895918115861830975622)) (node (lf 2105529) (lf 7896125293534955274286) (lf 2105529) (lf 2105529)) (node (lf 107598678076773038304280644) (lf 124806381305876) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 936833390257324052) (lf 3326229) (lf 3326229))) (node (node (lf 8191075032088930599054) (lf 1144046255673950320) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14698520779) (lf 126451891093556) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 140752723410980) (lf 1958125) (lf 1958125)) (node (lf 3227975) (lf 6789122477532624715798) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1171591) (lf 10603560965) (lf 6789149504627947126816) (lf 1171591)) (node (lf 11745452171) (lf 1080983767940464730) (lf 11745452171) (lf 11745452171)) (node (lf 14832787653) (lf 139646433427514) (lf 14832787653) (lf 14832787653)) (node (lf 111830139851395718072385586) (lf 1044912086343385100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11745353871) (lf 95666572329006) (lf 8560081975002093977638) (lf 11745353871)) (node (lf 31339772796951) (lf 1026938369496236076) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241869901) (lf 126452159676518) (lf 6241869901) (lf 6241869901)) (node (lf 115457101795695841518534718) (lf 8559964868217642598414) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416393367) (lf 1080976069815566412) (lf 8560280146579838173246) (lf 12416393367)) (node (lf 1613893) (lf 8855473078959908634670) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1022418280549646358) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522851) (lf 792723697592205332) (lf 3522851) (lf 3522851))) (node (node (lf 11476967587) (lf 117658348077100) (lf 11476967587) (lf 11476967587)) (node (lf 100344237589254090412032012) (lf 139646432919606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194661) (lf 1022425978875985968) (lf 7584194661) (lf 7584194661)) (node (lf 3440987) (lf 6789194535126662774806) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384583) (lf 119857371365383) (lf 7969822190140798730272) (lf 1384583)) (node (lf 34637770711055) (lf 10604216440) (lf 34637770711055) (lf 34637770711055)) (node (lf 47834326425623) (lf 1026932873548824652) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056518695862450) (lf 6125039685380314759180) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940559) (lf 8925954102) (lf 1153049059096592422) (lf 14026940559)) (node (lf 94300641405253634983526424) (lf 8322482220) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14967070879) (lf 1022418279878557708) (lf 14967070879) (lf 14967070879)) (node (lf 3162371) (lf 7305658328797149446158) (lf 3162371) (lf 3162371))) (node (node (lf 120407194820755) (lf 117656670634070) (lf 1153042464174211142) (lf 120407194820755)) (node (lf 98531217821732469624815622) (lf 8321941556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 1022425977399590938) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211569) (lf 140749299908628) (lf 3211569) (lf 3211569))) (node (node (lf 125355399856260) (lf 95668115800110) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898132620) (lf 1080983764853276726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 1022424880303865918) (lf 8523751535) (lf 8523751535)) (node (lf 3424615) (lf 1153030366324899862) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3473779) (lf 8560081968405024210970) (lf 548883)) (node (lf 2751782949) (lf 131951999451190) (lf 2751782949) (lf 2751782949)) (node (lf 7583965261) (lf 1035940071326974010) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510795824) (lf 1022438075651555408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722763) (lf 8925921324) (lf 1153040262600785952) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 8053489708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061472918) (lf 1080981566635507798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 1153018271025725452) (lf 17114783975) (lf 17114783975))) (node (node (lf 945853788618670227) (lf 9060712502) (lf 1153035865627951152) (lf 945853788618670227)) (node (lf 1564857) (lf 95665565122606) (lf 1564857) (lf 1564857)) (node (lf 1585317652275527712) (lf 1022431474152505358) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3326221) (lf 693636807732150292) (lf 3326221) (lf 3326221))) (node (node (lf 122608365609119) (lf 125353252061284) (lf 122608365609119) (lf 122608365609119)) (node (lf 14027399365) (lf 1144031961552699444) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 140752723378208) (lf 909421) (lf 909421)) (node (lf 3506491) (lf 999920069864292372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3539325) (lf 1153040262198132762) (lf 106501)) (node (lf 15637749925) (lf 112160790216780) (lf 15637749925) (lf 15637749925)) (node (lf 6107586579) (lf 1035953265466703930) (lf 6107586579) (lf 6107586579)) (node (lf 9445818464107209818288) (lf 140753059471464) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13758472331) (lf 963865983540641797) (lf 1153025969217847332) (lf 13758472331)) (node (lf 16174686377) (lf 125351036928044) (lf 16174686377) (lf 16174686377)) (node (lf 104576584825608357357961290) (lf 1144034160576233562) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020088513050675347548) (lf 882783596853755918) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1253401) (lf 131950455947322) (lf 1153042463234687032) (lf 1253401)) (node (lf 12416589985) (lf 8486466139891008454702) (lf 12416589985) (lf 12416589985)) (node (lf 130307766132901) (lf 124807857881108) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277079) (lf 738678302235164692) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140077751713934) (lf 9060712568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663115) (lf 1144046255204073524) (lf 1663115) (lf 1663115)) (node (lf 1941675) (lf 1022424878693253158) (lf 1941675) (lf 1941675)) (node (lf 3375437) (lf 8117288050842128351254) (lf 3375437) (lf 3375437)))) (node (node (node (lf 139271) (lf 10604290100) (lf 7674593220167616217120) (lf 139271)) (node (lf 11068532859376786292772) (lf 1035953269224816740) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1098999269854691524) (lf 8855401037858544992332) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007251) (lf 6493929530858903093260) (lf 2007251) (lf 2007251))) (node (node (lf 2214731791) (lf 8925954100) (lf 1153022670817132582) (lf 2214731791)) (node (lf 34638307680279) (lf 1144034160575987756) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853197) (lf 1144046255204139120) (lf 14832853197) (lf 14832853197)) (node (lf 141304358887647) (lf 6125039686479826386958) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 972878685320454294) (lf 112159112527948) (lf 1153049060707205182) (lf 972878685320454294)) (node (lf 11953940559313576148996) (lf 1080959576134516782) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805189808295) (lf 1022435872735952918) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309861) (lf 1044925280483049492) (lf 3309861) (lf 3309861))) (node (node (lf 12013887651) (lf 10604183596) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 1035940071326974006) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 1044959919931719728) (lf 8389501029) (lf 8389501029)) (node (lf 3318163) (lf 8191147084731138834454) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384581) (lf 126454441484390) (lf 7231979448788838760480) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 95661404307500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511405016791359471638) (lf 1080976068808933452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121131061) (lf 7231844329804901122060) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027071633) (lf 117656670355510) (lf 8560118009296671146032) (lf 14027071633)) (node (lf 34638576115739) (lf 95661404356654) (lf 34638576115739) (lf 34638576115739)) (node (lf 140202699579551) (lf 1022431474018287628) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326211) (lf 8117360104038119899150) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 1144031962157006934) (lf 8560280156475442823248) (lf 1319067)) (node (lf 8486466154191170060422) (lf 119852807700532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 1022439171539320858) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391797) (lf 140749836845076) (lf 3391797) (lf 3391797))) (node (node (lf 56628003282983) (lf 10603675700) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027415695) (lf 1035953265466703926) (lf 14027415695) (lf 14027415695)) (node (lf 8523735087) (lf 140752723623998) (lf 8523735087) (lf 8523735087)) (node (lf 3260777) (lf 8191345243114743496726) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 8560117997202043240474) (lf 1335429)) (node (lf 3288670245) (lf 112160789856314) (lf 3288670245) (lf 3288670245)) (node (lf 7583965201) (lf 1144026463994478650) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074449) (lf 140752723771472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403045515) (lf 131948911886343) (lf 1153043561135718432) (lf 10403045515)) (node (lf 62125695688749) (lf 112155286749228) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120901719) (lf 1144031961553010774) (lf 8120901719) (lf 8120901719)) (node (lf 66527500640313) (lf 7674701295563557027852) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 139647037456438) (lf 1153042462697816112) (lf 1237015)) (node (lf 12819308721) (lf 963865983540740142) (lf 12819308721) (lf 12819308721)) (node (lf 811043) (lf 1044959917650018318) (lf 811043) (lf 811043)) (node (lf 3260687) (lf 855766396733407252) (lf 3260687) (lf 3260687))) (node (node (lf 105014032031887) (lf 126452763656294) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638077641) (lf 119855089664052) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 1022418281489170468) (lf 909411) (lf 909411)) (node (lf 3547567) (lf 5903651740395191353366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3441023) (lf 6493992592248802672672) (lf 1155205)) (node (lf 8560118009301034123428) (lf 1026938373388664918) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728659) (lf 1080990361923141690) (lf 1728659) (lf 1728659)) (node (lf 958547) (lf 7674485122781442850828) (lf 958547) (lf 958547))) (node (node (lf 1215980696489771014) (lf 1026916381478387758) (lf 1153029267752779812) (lf 1215980696489771014)) (node (lf 3959857203) (lf 8321974316) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825607806998102042) (lf 9371981942711529554020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347548) (lf 140747017977870) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893719) (lf 139646903238714) (lf 8117504245614475083838) (lf 5972893719)) (node (lf 1153025970560958624) (lf 9371909855430677545006) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 9003074085041039229124) (lf 124809468690452) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195163) (lf 855771894291628052) (lf 3195163) (lf 3195163))) (node (node (lf 1319071) (lf 139646903238780) (lf 1319071) (lf 1319071)) (node (lf 51132458688581) (lf 112155286782006) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958059) (lf 1022439172344627238) (lf 1958059) (lf 1958059)) (node (lf 3359063) (lf 6789140491931134230550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 204817) (lf 10604306486) (lf 7010555469509138186272) (lf 204817)) (node (lf 26941189349415) (lf 1144039660281905252) (lf 26941189349415) (lf 26941189349415)) (node (lf 134155184259268) (lf 8412697194487219961932) (lf 134155184259268) (lf 134155184259268)) (node (lf 2023635) (lf 8559964867118130970636) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 125353251864628) (lf 1153025969352065062) (lf 3288473613)) (node (lf 93696104703966975552176150) (lf 125352647884844) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826911) (lf 1022395190134030348) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 7674566188674247294990) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1270064574753816586) (lf 1144026464598868044) (lf 1153035866970128452) (lf 1270064574753816586)) (node (lf 13758963909) (lf 1144009971320422446) (lf 13758963909) (lf 13758963909)) (node (lf 9076843046387410583718) (lf 140752723296278) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326247) (lf 990883183660941332) (lf 3326247) (lf 3326247))) (node (node (lf 55528894341157) (lf 95668115259438) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306960662733) (lf 1026938369496236086) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389500973) (lf 1022424879901212728) (lf 8389500973) (lf 8389500973)) (node (lf 3514795) (lf 8560117995003019984918) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646737) (lf 131951999451143) (lf 8191210140623480274976) (lf 1646737)) (node (lf 105015240155303) (lf 1035923578652311596) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804653084887) (lf 1144026463994871884) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007269) (lf 8191075021639542636556) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 119852807667719) (lf 8191210149419573297200) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 1035923578652360750) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6376104017) (lf 1044959917515800588) (lf 6376104017) (lf 6376104017)) (node (lf 3383707) (lf 8560117990604973473806) (lf 3383707) (lf 3383707))) (node (node (lf 1810587) (lf 1080983766262743130) (lf 1153049061915164752) (lf 1810587)) (node (lf 5973286983) (lf 8053538868) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 1022407286104293408) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359031) (lf 1044939574134423572) (lf 3359031) (lf 3359031))) (node (node (lf 88858040197222780681601030) (lf 125354929586228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966988943) (lf 126451891093558) (lf 14966988943) (lf 14966988943)) (node (lf 16175194287) (lf 1022438074846249028) (lf 16175194287) (lf 16175194287)) (node (lf 3506539) (lf 1153049058022850582) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 1153009475872096282) (lf 155655)) (node (lf 127005338427555) (lf 139648580960308) (lf 127005338427555) (lf 127005338427555)) (node (lf 999913480043151502) (lf 1144046255204073526) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718383) (lf 1022435875957178438) (lf 17114718383) (lf 17114718383))) (node (node (lf 1138699) (lf 10604290172) (lf 8560172043696106668064) (lf 1138699)) (node (lf 96218744414351) (lf 3624304684) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 8486529212276024311894) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 6789149493632830849036) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 131950321729590) (lf 8560172052492199690288) (lf 5570224147)) (node (lf 69823216705583) (lf 95661404373038) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241853521) (lf 1022405085873045518) (lf 6241853521) (lf 6241853521)) (node (lf 3293449) (lf 1153029266276384782) (lf 3293449) (lf 3293449))) (node (node (lf 120957017735308) (lf 1144034161046044762) (lf 8560289170271767347292) (lf 120957017735308)) (node (lf 5973352521) (lf 1026932871938015284) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 1022424878290599968) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227961) (lf 140750642249748) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1153025968546758682) (lf 1335435)) (node (lf 7046897705) (lf 131951999451194) (lf 7046897705) (lf 7046897705)) (node (lf 16174948497) (lf 117656066375738) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314385) (lf 140754334449752) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7453250302387237781643) (lf 95666437521454) (lf 8560081973902582349860) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 131948911968300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384969) (lf 1035947769116541018) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 8560226075896518934540) (lf 1024123) (lf 1024123))) (node (node (lf 118208171548823) (lf 119855693643834) (lf 1153025970560024632) (lf 118208171548823)) (node (lf 17248542881) (lf 95665565155374) (lf 17248542881) (lf 17248542881)) (node (lf 1876069) (lf 124805307432980) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 140747554865172) (lf 3227925) (lf 3227925))) (node (node (lf 122608365592727) (lf 131950321827952) (lf 122608365592727) (lf 122608365592727)) (node (lf 6107521035) (lf 125352647884852) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 1022435873675477028) (lf 811051) (lf 811051)) (node (lf 3342661) (lf 6051252714582900473878) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 9060139013) (lf 8560027928508030550048) (lf 188423)) (node (lf 3154468875) (lf 1144031963700510806) (lf 3154468875) (lf 3154468875)) (node (lf 14698569875) (lf 131949717749818) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 792710503452540940) (lf 811091) (lf 811091))) (node (node (lf 11745239183) (lf 95666438078510) (lf 1153042461892509732) (lf 11745239183)) (node (lf 11363716797751741530132) (lf 112158508154924) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224362949183415074970) (lf 1080990362460094566) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529086) (lf 6789077437138304417806) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972959257) (lf 1026932874152804428) (lf 8191327250706466537534) (lf 5972959257)) (node (lf 13356277955) (lf 8855464071760653877294) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1022405086409916438) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 999887084514967572) (lf 3244321) (lf 3244321))) (node (node (lf 2886000675) (lf 10603642924) (lf 2886000675) (lf 2886000675)) (node (lf 51132727140365) (lf 131948912001078) (lf 51132727140365) (lf 51132727140365)) (node (lf 1663147) (lf 1022418282294476848) (lf 1663147) (lf 1663147)) (node (lf 3277145) (lf 7674593214670058078230) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869320014184452) (lf 117658348077063) (lf 1153018272367902752) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 131951999516784) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232775720983) (lf 9371927886321861476428) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 8559982881516640485388) (lf 1859795) (lf 1859795))) (node (node (lf 9731956877) (lf 8926494772) (lf 1153040263003439142) (lf 9731956877)) (node (lf 66524279136297) (lf 131949449314348) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967070935) (lf 1022407284762116108) (lf 14967070935) (lf 14967070935)) (node (lf 9408965512754617893054) (lf 7674584203072756809742) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698143899) (lf 1035945571099918422) (lf 1153035867104346182) (lf 14698143899)) (node (lf 1630279) (lf 125351036895284) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1022418280818081818) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 936845484885409812) (lf 3457327) (lf 3457327))) (node (node (lf 92370051022980) (lf 1026916383156109358) (lf 92370051022980) (lf 92370051022980)) (node (lf 8707854109071898132676) (lf 1144031961552699446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957302001868) (lf 999900278990553144) (lf 131957302001868) (lf 131957302001868)) (node (lf 3539301) (lf 8560172038198548529174) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 6789149501329412243482) (lf 286731)) (node (lf 1035923583082487942) (lf 119857371365430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1071978770662473870) (lf 963882476215304250) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129454063665) (lf 140752723689542) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5033287691) (lf 139648581034110) (lf 1153030366995988512) (lf 5033287691)) (node (lf 8781505959783715651750) (lf 125351036878892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191327264458147414166) (lf 1035945570361720918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 8117360102938608271372) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 8053506055) (lf 8117504237917893689392) (lf 14161207443)) (node (lf 17114325167) (lf 1026916379263418414) (lf 17114325167) (lf 17114325167)) (node (lf 1585318752055656528) (lf 1022418280012775438) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3244301) (lf 1153042460416114702) (lf 3244301) (lf 3244301))) (node (node (lf 122606352326811) (lf 1035953267681312868) (lf 122606352326811) (lf 122606352326811)) (node (lf 14027399367) (lf 981902372551442484) (lf 14027399367) (lf 14027399367)) (node (lf 1049465172316979368) (lf 1022438072430329888) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391803) (lf 1044949469739221012) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3441021) (lf 1153030366593335322) (lf 1597603)) (node (lf 15637749927) (lf 963882481047224396) (lf 15637749927) (lf 15637749927)) (node (lf 1728595) (lf 119854821228602) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 1044959923018727518) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 81000834017446539126980612) (lf 95666571788334) (lf 8560118002699601379364) (lf 81000834017446539126980612)) (node (lf 132503030849705) (lf 112155286781996) (lf 132503030849705) (lf 132503030849705)) (node (lf 52233044189211) (lf 1080983765658763354) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089211) (lf 1153043559793541132) (lf 2089211) (lf 2089211))) (node (node (lf 963853893275631750) (lf 126452763508794) (lf 1153035866164822072) (lf 963853893275631750)) (node (lf 1450145) (lf 918829989548884014) (lf 1450145) (lf 1450145)) (node (lf 107598678076773038304280612) (lf 124806918242324) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 999883785980035092) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 1144046255204073479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758980235) (lf 1144040757645852724) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 1022413883576811558) (lf 1941731) (lf 1941731)) (node (lf 3260743) (lf 7010483406417541988374) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 10604306476) (lf 7010510433512864399392) (lf 1237127)) (node (lf 95668988559498) (lf 119857371611226) (lf 95668988559498) (lf 95668988559498)) (node (lf 14832836805) (lf 139646433460282) (lf 14832836805) (lf 14832836805)) (node (lf 2023669) (lf 140746883760140) (lf 2023669) (lf 2023669))) (node (node (lf 6420178585566483398790) (lf 1144009971790233646) (lf 1153018272770555942) (lf 6420178585566483398790)) (node (lf 34638441930791) (lf 117656066375724) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389369947) (lf 1144040757646000230) (lf 8389369947) (lf 8389369947)) (node (lf 141304358953199) (lf 1153003977508569102) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14563877015) (lf 112159112495180) (lf 1153042463637340222) (lf 14563877015)) (node (lf 55530505183301) (lf 1035923579860729902) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214755541699262988326) (lf 1022424877619511318) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195173) (lf 828752495148040212) (lf 3195173) (lf 3195173))) (node (node (lf 12013838499) (lf 119857371365420) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939109294114947084) (lf 963882476215304246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389533805) (lf 1022431476434206768) (lf 8389533805) (lf 8389533805)) (node (lf 3473755) (lf 7231916392896497319958) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646727) (lf 119857371734106) (lf 8117396142730743578656) (lf 1646727)) (node (lf 61026049777679) (lf 139648580960376) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641372183) (lf 9371972922318135263308) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 6493974566855176880140) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 112159112134710) (lf 7231952435987167510576) (lf 11879456909)) (node (lf 11511308765289750265880) (lf 139646433427500) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 140202699612319) (lf 1022421578413490188) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195139) (lf 1153012773601722382) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820747) (lf 117656804851798) (lf 1153043563685855302) (lf 120407194820747)) (node (lf 12027736550504451858438) (lf 139646432886836) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66528037642341) (lf 1022431474957811738) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260721) (lf 936849882931986452) (lf 3260721) (lf 3260721))) (node (node (lf 125355601207428) (lf 95668115832878) (lf 125355601207428) (lf 125355601207428)) (node (lf 8707854107422429315212) (lf 119854821228598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 1022431477373730878) (lf 7584210991) (lf 7584210991)) (node (lf 3457383) (lf 8560226081394077073430) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 1153018271965249562) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 10604183606) (lf 3288670247) (lf 3288670247)) (node (lf 5436448785) (lf 1080976068271767610) (lf 5436448785) (lf 5436448785)) (node (lf 13577312605488242360368) (lf 1022439175163199568) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403029131) (lf 8925954092) (lf 8191345248612301635616) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 8321925164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 9372026971011221946454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 7674674273965792755724) (lf 17114783959) (lf 17114783959))) (node (node (lf 1243006692703223812) (lf 139646432886789) (lf 8191327243009885143088) (lf 1243006692703223812)) (node (lf 1564849) (lf 95665833558062) (lf 1564849) (lf 1564849)) (node (lf 1859683) (lf 1022435872199081998) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 720658405899026452) (lf 3162383) (lf 3162383))) (node (node (lf 87421577519247) (lf 125353386279012) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564270277) (lf 1035947767908483124) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 140754333990944) (lf 893027) (lf 893027)) (node (lf 3522875) (lf 140752253059092) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3359103) (lf 1153042461221421082) (lf 172037)) (node (lf 12416589993) (lf 112160790249548) (lf 12416589993) (lf 12416589993)) (node (lf 1761491) (lf 125352379449402) (lf 1761491) (lf 1761491)) (node (lf 9445818464106941382832) (lf 140754334580840) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13758505101) (lf 963865983540641799) (lf 7674728330355460833316) (lf 13758505101)) (node (lf 16174686353) (lf 126450682773548) (lf 16174686353) (lf 16174686353)) (node (lf 104576584825608357357961242) (lf 1144034160576266330) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1711436586065756268) (lf 891790796242714638) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677910037) (lf 8926462010) (lf 1153043562746331192) (lf 1677910037)) (node (lf 17248493745) (lf 8855401021365870575662) (lf 17248493745) (lf 17248493745)) (node (lf 134705812644037) (lf 124808529051668) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293463) (lf 747685501624123412) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 139646903238776) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 8322482228) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 1022425978204897318) (lf 1958115) (lf 1958115)) (node (lf 3457357) (lf 8560009908611962896406) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204807) (lf 10603642885) (lf 8560036935707285307424) (lf 204807)) (node (lf 11068532859376786292748) (lf 1080989265498603620) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120960776290500) (lf 963882478497087564) (lf 120960776290500) (lf 120960776290500)) (node (lf 2007219) (lf 6789077436038792790028) (lf 2007219) (lf 2007219))) (node (node (lf 3288473615) (lf 112159112134708) (lf 7674701309857208188966) (lf 3288473615)) (node (lf 34638307581975) (lf 1035953265466703916) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810651) (lf 1144046255204171888) (lf 1810651) (lf 1810651)) (node (lf 141304358887615) (lf 6493974567954688507918) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1269787) (lf 112159246745676) (lf 8560181070686570725444) (lf 1269787)) (node (lf 11953940561512800755716) (lf 1080959576402952238) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266394310) (lf 1022438071759241238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 140748494503956) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 10604216364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301381) (lf 112158508154934) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 140752723509296) (lf 7315693645) (lf 7315693645)) (node (lf 3375457) (lf 1153018271696814102) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646725) (lf 126454441500774) (lf 7674701306558673305632) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 963865983540641836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110882003) (lf 9372026965513663807564) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 7305631306099873546252) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027202705) (lf 117653515976711) (lf 1153022671488221232) (lf 14027202705)) (node (lf 11585104751532957909034) (lf 963865983540690990) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587295) (lf 1022435872064864268) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 8560081961807954444302) (lf 3416479) (lf 3416479))) (node (node (lf 14832378011) (lf 1026940570734198874) (lf 1153042464845299792) (lf 14832378011)) (node (lf 1646665) (lf 125351036928052) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 1044959918455324698) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 936853181466918932) (lf 3424565) (lf 3424565))) (node (node (lf 56628540153895) (lf 112160789856308) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966988999) (lf 125352647884854) (lf 14966988999) (lf 14966988999)) (node (lf 16175194343) (lf 1022425980218163268) (lf 16175194343) (lf 16175194343)) (node (lf 3359083) (lf 8560280124589605617686) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1153022670011826202) (lf 1138823)) (node (lf 3825541157) (lf 117658348077114) (lf 3825541157) (lf 3825541157)) (node (lf 12396716465226405969936) (lf 981902372551442490) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363537) (lf 999917871176597592) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11476787339) (lf 8926461996) (lf 1153049058693939232) (lf 11476787339)) (node (lf 62125695688745) (lf 117653515976748) (lf 62125695688745) (lf 62125695688745)) (node (lf 5973401625) (lf 8486529214475047567450) (lf 5973401625) (lf 5973401625)) (node (lf 13872496543863466164312) (lf 1153025967607234572) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256632912558071889926) (lf 112159112134714) (lf 1153043562209460272) (lf 10256632912558071889926)) (node (lf 12819308705) (lf 981880382318657582) (lf 12819308705) (lf 12819308705)) (node (lf 1876195) (lf 140752723230734) (lf 1876195) (lf 1876195)) (node (lf 3293455) (lf 891795194289242132) (lf 3293455) (lf 3293455))) (node (node (lf 122606218076303) (lf 126452897874022) (lf 122606218076303) (lf 122606218076303)) (node (lf 15638143177) (lf 1144034160575987764) (lf 15638143177) (lf 15638143177)) (node (lf 1007727) (lf 1022421580024102948) (lf 1007727) (lf 1007727)) (node (lf 3178821) (lf 7305604289999667413014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1351813) (lf 3473791) (lf 6789140497428692369440) (lf 1351813)) (node (lf 1400875) (lf 1035945572643422294) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 126451891093562) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 1152999579327774732) (lf 958515) (lf 958515))) (node (node (lf 9961448974183116652550) (lf 1035923580733145134) (lf 8560226089090658467876) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 139646432919596) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 9372026978707803340900) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089087) (lf 5903633721598635327502) (lf 2089087) (lf 2089087))) (node (node (lf 2214797333) (lf 139646432919559) (lf 8191291221909447508030) (lf 2214797333)) (node (lf 4765294659) (lf 981880384332185646) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 127558583386132) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244315) (lf 882793492458504212) (lf 3244315) (lf 3244315))) (node (node (lf 10805829785) (lf 139646433460231) (lf 10805829785) (lf 10805829785)) (node (lf 42336231399437) (lf 117653516009526) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859787) (lf 1044959919260631078) (lf 1859787) (lf 1859787)) (node (lf 3408215) (lf 7674584207470803320854) (lf 3408215) (lf 3408215)))) (node (node (node (lf 335889) (lf 10604290106) (lf 7231916398394055458848) (lf 335889)) (node (lf 34637904994347) (lf 1080990365010231398) (lf 34637904994347) (lf 34637904994347)) (node (lf 134155184308420) (lf 8486484170782192386124) (lf 134155184308420) (lf 134155184308420)) (node (lf 2023603) (lf 1153003977374351372) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 125351036878855) (lf 7674728331454972461094) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 1144039658134208556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376087639) (lf 124803965157388) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099734106334) (lf 8560009904213916385294) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1270064576834265106) (lf 981902375437156438) (lf 1153040265016705092) (lf 1270064576834265106)) (node (lf 125907840344261) (lf 1144009971320455214) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1022405086678351898) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391789) (lf 1044926379994693652) (lf 3391789) (lf 3391789))) (node (node (lf 88253503491431971867082756) (lf 95668115292206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301325) (lf 1035945568885194806) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 1022425979412856888) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 1153022669743390742) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384601) (lf 131951999639664) (lf 8560145022098342395936) (lf 1384601)) (node (lf 97318524477583) (lf 1080959575597105196) (lf 97318524477583) (lf 97318524477583)) (node (lf 122610110881943) (lf 8855419057754612645974) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 8560009903114404757516) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 119855827861558) (lf 1153025970023153712) (lf 1812111379)) (node (lf 94905178124557991190806554) (lf 1080959575597154350) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376103969) (lf 140752723214348) (lf 6376103969) (lf 6376103969)) (node (lf 3178761) (lf 1153022669206519822) (lf 3178761) (lf 3178761))) (node (node (lf 1319053) (lf 1080983766396960858) (lf 1153042465382170712) (lf 1319053)) (node (lf 7047028807) (lf 8321974324) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659657) (lf 1022408385615937568) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408183) (lf 140750239547412) (lf 3408183) (lf 3408183))) (node (node (lf 88859811084653856798556166) (lf 126454441230388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730767) (lf 126452159529014) (lf 16040730767) (lf 16040730767)) (node (lf 17114718439) (lf 1022439174357893188) (lf 17114718439) (lf 17114718439)) (node (lf 3539307) (lf 6789122479731647971354) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p30707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25e64bc89770109497e3a78700a4bb1e3c3bf47058e0a045c4008728a4b71c0c40c87ba8ea320643a852559332266c042525381da0212926c1530109492e159833ca41b0adc15a808488bf17f4149445788ae195422f51fd8d6218141d986e70cba13028fdc6b1098a130c2dd924ca3ef1abc34a85ff0dc120de35683050fb518863108b7c8f8320843e046218c422eda3fdc0f701091fbe3ce87968c43188454a46c790161fba310c621107220a435685cb24a648342698b8a8c471ab418291f68c43280c3c682430d5a18842d885ad0d8e2ee427b86e50602188a363d1fd04861e34356862385ee0afc5b546218b9616d42d985ad24962ee43548b7d24aa2e6c3638bb10c42178c31185e117162a545db8ba50746090c268851924a620c4414880b10721fec41b85ab0bea2c048fd8a03019a102c14984dd06021b22363d24b17721aa42e586c7106e20e4414925b0d8e20dc41c882924ba2e9428c883f10161fec9258bb90bda49545cd8b7d0d52172c1d185ab04862a5292ed25517362df42f28b8b176e134492946c7a4962ee492e85ed0d5247ec363525da3fa2df292dd20d1715496641b878d24af1aa4363864505ed495621c85b30b6249542768a02a497492c5cd84eb24962e6c2d985b10872495626b84c0a4a346ec414524d8cba1b9a925cb7d249a2edc929882f1042204c9288b8b0bca2e9428c867724aa492c35685b10b5a1b9c33f869716d62e4c15f84310c9949561888a02a4a32df49268bb724a620a441c87c907464942929c6ad0b961aea928c6ad0b6216b45018311249e2e4c27a86970dcd493e21884df096949362678bb6a49713dc5015249905a1f62923c6890be21b12909c7cb242549162108408a4870ea41f35241875a10e426a84c68e77209439d523f8e9247c68f880668f0f1d1c40c8786a47b08d42c8478b8faa1e2a91dc43108e548e62f1862ea46f17b436252358bfa18d2919c7fb0b5548c62fe828ea45f1a5c36f46f78dee20aa901c6ab0746176c90146fd8dfa20a435b522d819a102a915c36307cd48a641c87c8a4271aac25c84b70b42484a365c6a90d9547062fc86e48fb71a3436447cb8d4e20dc41d86fd0dee20a43e591c08df31be43ed5227821604ca912c5ed0d1a1b1290dc5dd24361b1224ac43b087a00c2247c4950cba123a911c5f50d521a3418486c6a4430ed41d880308d6b1aa435a8769243f1aa434485f10d8d154628d8550a43b148430083730d32157a90dc7690d75486611782290a7d485e2908525041546568ca86c48fef1bf43fb85aa8fa31be43e843af905a1f2a1d5c3af075600c290ac7ed1079484e32186c4a423148c2928030a41b17945db920d1749483e41887b790161eda906c6770d6d482e3099209905620b44025207888e200a902c3a30d52480e41d86f70f9620dc37e882909a21ad431e84b4a4031aa436351ff817610228fec30516d51da68f988368df71bec3b447ed90421fb23fcc7f90b5547ee3468b6aa3f316ac3e7880b0ff547de15f82f685ff091415f82fe8d8b1aa436251f58f9247ce41c88288ecf202c3b3478985de019c3c491f190021c128f7c04101360f5405c41e9807e08a40f451ed8e4a47ae413874482c310fc261415f82c200340af51e981b606e28f3c65f0cd612328f2c47708fa19b28f1d1e320b6089c83251e38446089483841e9839607a28efd1df210e0e0484851e19b120dec6c55083a10642341bc9086a1070dfc1c29082a3bf0e241c29084a3bb18041d485c8a3b700440008350a3a701448e951d980a208b404251d784460baa8eac3ad0b91474e106802f06e9474602983930109473e84f860f21253d1e7a586d91e8d473629086af0d2a19b28e5c39d0c4e16423a7c8270e9d471e11491c6a393003c00081df0bb2078a8e3c051039608328e2c0510456083a8e1c011000a000403383690dfe1ea641287a88f2b1a9c3c687950dfa1be441487d1238312dc25c863d0b321af28dfc607061e1b828dec39d0109165e2cb86bd10521bf43c6880f05ee169c32645978b2e166c32682f7102620843c8416f8c12103a0b6c16d02de00c28ddc8390f1946e635482bf0d1a0bfc8d086c6a36f46b42874445888a13228dac371006146ce0668292a33b146433d85d92339465e35884d7232d46be35884d9232d32965708ca51991465e0b384ed0766131229ec51f0a79463e39988190e35329665286fd1052332c35491a51755329652f8ccb0f1a1f2441b8cc9235e463c27084e3194a322c3588167232d463e6658a5f1992463c3468bfaa31f46bc35486c90d8a0c042fa8b4d019a463c65286b102ce0ecc0d881830989463e35486c50b42133c25a8431187a463c64551af8d5213742768ca5099e13cc645868b086246ba8d8c0cd036146be36285a1096946b622387d6a3571ac421f84e7076613028d4c6b1087e139c1d984c8a34f147c1b18544a34b19e42ee86b6a3471aa436486cb0c76165435b51a190761e3e416878ea33f0af417b519d83ba14c28cdc3990b21466635487c90f961bf437b882910761ad42ca86c4a32f0ecc21f84c8a32b16ac41d87f9905a1fe28c9c6710bb61ada8c8c2bf05f9463e32584f30bea2d3406685a30b3e463c17f8157037a0c340d8518f860a2fea223c839106d111622284470061162e1228243150116262c480830b15) (ReplayFast.packedGroup 6 0x4b9639786f4a5c719f429e522b8bca48aa158c2b1055a0212970c4cd07461ffa96fc4d309ae462296ec4d508721302960c4cd25814b6e18786070dc94b6626992d78bb61af2927c5e5249d4b5633892c58bb6134496292d3a3ea1af2968c49d23054b3e23d84aaa59b1be428752c588621344960c3a309694a4e34b84f1105949fe11c858ca4b3042c095524f8cfa48ce1b1853ca4371c043b882aaa40b176c26986b48887123c2468443025546e624e869ea33f08e42c844078b76101a873d0e70a9245a28c8d1370d3a460a41cc34706e920b630286de904f1f4425a482584d61ff2410c5650d3d207e01a92928b2f1a9c2cb409f809a027a40cc6a7243511163588444902f173c9024815860a46e2407c51b2589202e356919e9013011c93f427d80a209f2400c6a924b11ffe355924e85ff0c0c17f47db8d521f6a3fac38323b5153e28d854e85f71ab417d452d8a3214b22a5c51b0a95078601c81e083c700e40f141df8072077a1a9c03b06a50d4601d835086ab00ec1aa40af806a02ba058c035016102ae01a80aa815b00d405640b3806a02ca091c047024504860238120824b011c092411f808e047a08cc037023102fe02280be817b011405e40c1808a03020ffc04903fd0806024820083fb01240fe411b806e046a1abc03b06ad079601c81e4840701241014117806e045a3f4c6ad23210dae025836a86db012c1b6436980960da21b7c04b06dd1b2635486c88a9b146c2a6475f905a1d7a3f0c82d0fc11d2e41c874a8fbb20e43f447bd90721ef23bec8390ef91e9640087a48ea720043a9471190021c423d7c8010fe91dbe400876e8e3b200438e47ad90021eba378c8190de11e8e40c87a28eb320643ac473390321cca393c8190e4d1e7640c87ac8e0f1e7438347858f3a1e123bdc79d0ef51d963ce87648f871f743e147b98fba1ee23fec80b2465072640581c88fc7202c40447d59042207a3bbc8210eed1e9e41087e28f371e6c3d347b38f361eca3b8c7d50ee11d6e3ea875a8eab1f543aa46ef904e1bba3d0c8270f411cf6413873c814320940504799904a1e623abc8250ead193640b864c8e9b2054326474b901e19322d5c7ff0b551c263fe85aa83931d2c0e447078e9a0722033c70900cd1c0638380668dff1c0403346f58dfe019a00bc6f5002d1bce37980168de31bc400b46ef8dde005a3cbc7970f3a210c36642f78d5a0bda17cc6ad05f10bf635682fc8d7b1a9c35e46bb8d4e1aea8c9c6a723251b3635486cc89731aac25c44bd8d5612f225ac6ab096912de35584b689771aac25d452f8a3214ba298c5190a6147ae02791eaa5231abc948528d8a424a32959c42125654abe2f192aea3831abc8e051fd89d647f2917c6af245d486628f9218a44f013c91341618d6205828e5c23b239546fe35791be84130144104420b80a2082a106c05104190846028821086eb014c1ba46e38d5e1b8a370c6af0dc11b9635786e48dbf1abc36f46e78d5e1b9a107c051041d131635884c489871ac426144c98d621322260c6b10981131e35884c683af14940eb434b8a460d2a2afc5210abd04b6027812c825f013c0974133809e04ca098c04f0261033e02680ce817300f405c412b809e04aa29fc51f0a7d150e28f85428abb14842ae455b8a42156a2acc5210ab1155e290855683cf00fc0f341ef807e07ba0f5c03f03d507b601f81ec86cb01041b251a58d4e46922a0c51f0a81151628f8544a5771a9c96052b18d4e4aea920c6b12481485e01f92b08ddb014490b40a18dda005a04fc0cf013e02842e452cba242446434e90f686930dd429183490cd94b263368115258d1106220844300614b1e2e085bf014e4842962c5f10a994b0e026805105214b0635586ad18614afe2ec81dd04a94af62708a50a5771aac3548cb6a573014c24752b79e06099486e52b58bea17c45a852b38bf60ea420552b180da008c0f552af8bf6108431a52618bf6498237ec6a70df94ab692384470fbd4aae18383031231225644a88910606225a953c51b0be61a4495352a9848a4a9618392a4a4931454415d24910554a9e0fd854ca54b17d48f9c6a723e54a8e33b85d50d6f1a9c35b478190421e0416d52a18ef21d8e4058762a163077485846b98d4e1ae28cfc245233d4a7e2fb8630a4b310c427284b6a3e71adc8f992588f1b139436246fd8dfa1e3294ec6ad048a0c0c17b529b8486188a94cc2c50fcb1f944058778a52f1d9c3c94813904210bc4095295842a36fa940d28100cd4a4e033928101654a462fc86e0a51f17ec318528d8bee15623e4c7c910721f5c287528b8bfa0acc318528990161f9290dc4cf09c2486a38bc045104a1c5c05e470390321c0c033525ba4b6019a92fc06724be077a943c7e3104220ba942c14d010909f613e820aa50711ec24181b28e5f209439747cf8d8e1f3a408c82d10221932382c70500cd49be93787328e4b209c3925281a4d21c0293fc0fd024147ae0a7812a8e1b06e48f5870ca4fb0c245944e37979638dc606527b857a0afc5b6527990421e0293bc67b24eb2084409c8130c991dd64168774a4e71d0c938c8250e2d49be40c8746a4db1b1c3c9526b86063032934c8270e1903ce0a880f30109499e1828e37860e2c5a708c04d00a610226e2ce371b8a1524708526581ea0212931c70d104e1cc2930c4270c69)) (q (ReplayFast.packedGroup 6 0x12c784805700b6118424184a51e19121e243848b0cd9474e040807f23a55256116820ca927012c784850d0a063c2c1fb8f10a923072c0f3548f845608e42ae53bf88624efaa46c545046a14f2a23c673288d522e3469200a9130eb4260548788b60f8c22c47418e3a1d02a42c68b086218e2a41d3270d8918e626793308c6f18e42d68636a9031a14267849d28ff1af497f869ea8fb0aec349874aa8f7152c34f836709321232a3cc373270651bc24b855f23d608bc0158208a8ef0d9c2088404a8eb1f74414547390621f8c3085471887e1232a37c3730d3212323c6c68b0f1951b620885610c2151ae2b7869ea3bb14848ee5469869a14b2a33c7d50d3d51963f788432401469e33e91a68fc31f8434f5463a402168c17b54618d421f54403545f8afa17dc317545d8bf248baa2dc23503dd516615d874aa8af1f4441986baa3eb47d425b54558bda174420a8610a8a7090c17b54518ac20a64309544f8ac2493a1dbc3ad076e0d92a26d3c31079512e3f086a0a467136c1b1923308ae11741cf9449886e12aaa23c56f0a591f863f0881c902f17b427088170d8951163f18612a88719e435b5207a40e1b12a20c549231550fe21f933ea87b4a9c0fd87f10f0a0b7aa1dc42d01da103aa1cc26d03f950de16181de821f043c086866ca86b0da4390c7b30e4150ce12582070c060a3aa18d4250de90fc607e811887d30fc42d983e8a85f0464175942d8f161caaa02c379067e045ca028350a85715240ff5429800a02b2a13c14d045a0bca3aec54903fe0dbc3d9875ca84b1cbc08f5423806a037c37a542181b600d402380fd0e09507e2da85c707d91fd63fa80aca83b0e7c2c785450b221ce62f0858e881b1ecc39c4407880e1032a0dc5ff0dcd506628691828e2b0d443cd8714a82f1644a0ac07f0955504e07b842ca82301e425550e7a1ce4612a07c3df085950361e9842ca817047c00981fca81310e426b816709854b761d692dc8dcb181c18986e4a80f16b42dd83eca80b1e6c396540382a212aaa00c60f23190d4e2b183528e2f023438b53cb8b9e4f2a9ffc37f0e050f4e1e983e10b914ff610f8039008e04ec8f853fb828603f4234812285db071402e805f0eb61e2c3aa820105da15940f153f98896114c33653f7826e03f408b93f701794f1607393c4a7ef1c9c38d53f5822219b29f9c0fd022d4f9607e93e4a7e3073c0f5470b81561c5c38545398a72164a9f7c06300c201940ef87550e561c4c08c800d01554fae0318061001e004c9f553ed8e1e02aa9f5c0ab27d34e4408b53e781fe045a9f2c80927c71cc49f0c725022d4f7e00680aca7bb1d5439553db85a6071410053d581124f529ecd2690e314e6e08c939b02414f5e04480bea7ab02f49ea87188e7f040c0ae81210e661cfa9ead2690159495e35693d50ffa1e4c41f9256a7ab190432493d3a4024f468d082f6a79f0ecc27684c8a75711049d5848d236b04a48da53cd846207aa9e5d20b0d794f2611981eaa6cb133c2709364a78f04e49da81030e361ccc09053c5812a02e29e1c7d50d414cee272933aa783138459953bf8d0a127426f8470a77b1d2c40d53bba50e14b29dcc64505ed4ede06b80d520c14ed604680bca767038c06c8ed6a7631ccc08f4f51806e00ec01c8f50a75f0e1c70c53ad8b2a1af29d5c441092120e61c68838a7531f5441e53a7838a077a1afc53d06be20e29d2c4db08b14e8e2ee86baa7431da435d539f829604c29cec11927371c9439853998bea1b329cbc777058d4e5611091f0a72719c435c53918e221ca29c7c6810d914e362ed86ba825b042c096538b8c86168425a538985760b6a9c3c84110661b2c36485950c761af29c2c68126e14e0e300869906e6155a9c0c39f0b254dfe0ee867b0a5d4df62fa86caa6f71a0c93a537983ba0b12561c5db15854dde2ea85dd15b14dd62088408a6e7181437253718d7a1da436453358c024cd29b7c5a509694db633c936aa68f181c9a3536b8bba1af29b4c68d0d0e33529acc2bf26b146668cc92129587177456153678a361a4493a53658f961b229b1c5610ab14d8633c86b8a6bf1d2c414523fa47e06e29aec1fb21b94d6e30286e0a6b30aec5bd5357829e04c29aac59d0d894d4e21b8458a6a347d425c534f8c0a1b9a9a6c07908594d2e34b86e6a6930ecc2605347861e1b9a9a2c7250dfd4d0e1219341857a0bf299fc3ad09b2131a92dd25b083d4cf63e888410d914cee340867126614ce641d86f70d794cde2ea86770d794cd61b98404a6671a542ff86dea663466425a85990b421af43b486c4a65f1f643eb86f7088e4cb635e85950d894cae22384b50b421b12994c4990d3d4c9e3b486b6a64b073c0f3532389aa10e4990c36308b94b369668832a63f17fc34a8391073e155a98ec5ff0d2a157c2ab822f0b254c6e21b8454a6331eac3d08352a62f20cc35e531583a60822989c3af09694c461a8879b00cd4c3e339852ca61b1a7c985c7dd10354c2626d83e6a60f425484784691f710d7e2f2835f0a794c16408883aa6071f443265301813a033a97fc6f710394bf611d858ca5f719cc2b286a0a5f308ec2c852f785260a54125820ca5eb1dc438052f384361c0a919c5e524654bc684f90950d3a41ca977c7010ee20aa28c8d19123194bb61d9843925d7135c26052e9844e086440752e78246) (ReplayFast.packedGroup 6 0x50ae10d942aa5f7087ca1b451d8d064bea0e4c51d03911c1e28e8706ab0f053cac3559582a254a229cc2350a71564e11d954ca74f08549d354478b9a511aa2fc5e128bd4f5e06993d6a76f03649db53b381ca4eca974c68925d12b0e2e78ac2a6ef173c9bb480f8d12203a404c137101109f6115827c85ff1ab417f405b808a016aa0dc6952835564630480cd052d519618294650c454ce699c948aab1f1fbc41a86b8ab1b0eb426c84c4ab1716542cd93d2a49b3014623830316ad08de11b924cab130d9401480b8ab0f12140975585870e039437a55838cfa150a177c69d05dd157634c855cab0300ac097557f89e6123a9f7c60908111e8e01d87a30e06002c1a845bd8b7a171c20753eb84ca0224aaf93d9017d4f569f593eea63b0b0c08d51bd87924f523a8d31d0b11018e03180610ea11dbe3b78748814b08e48de40a3814a028c2e455178cfa545aabec0f5085955ee2fd83a90bc61722abcc5db074613441e552658296499292ec2bf05be497417b52918d2e4a42abbc27b01d6027aabad2090c291f169da81030f895046938872f017a003408f429580fa5042146c2950b7a0a32ab9c51b0bd61fdaab8c8430d9555be2e79442aadb19c4a41556b848a2052ab4c15d0e761c8aa6bc0fd29ad4fce09b93f2aacf1ba49485565a4d25502a8bc5e10a7d1d76067825b0eb94fd6a8b83748227044c9fa5563878e557e044955eaac316248d3c5e5234d557e06980acaabb00ec1c091f0aab70e440425559806a038ca8fc1392a3d555e1c2923ea7ef02249fb55558f160bc2aa9c04b0e0955461aa879f0f520da2aa7c40d06d94f8639a87ad06d11f168c7811e894b12949f087c4aa9b054c179554b867e0da2aa4c39306e95096a1281b8aa8f54c408c55458e760572aa1c0df078a02b20c4c1890255550604580acaa7f1a5c278934eaa7b0dec1b4553b84760212263c439098d535e09b93e329ad54e606993d4aa6f022406980bcaa6b1784318553383721e1c17755318e4a1d140dc552f82a64762096c197025954b621c84c2aa57223c4458084aa530e6c25553ff80964ffaa93c01b00420212a92c1cf0581006600c801f0109544e0cd9512a85b50b408d4715802a00341e487150159548e1e480acaa4301e403e9448aa3f011c91f551d80960cfc988475180ca094c9f581e10ea21d4c38787290156003408b551b8476163aa8cc8392a2f18042ac5515827e4f9a04dc09901361722a89c47f0259544613680be845308a4a48550f8e8e06e2a86c07f02611c1601b8704aa1700dc0a183870e09542619f854906d5541e0ce9300825b053c0965505886e125a1fac3f507fe1722a81c39b085954061bc833f06d20d443d087aaa99b101c1d48405280e1824a6642838ce21ada13dc27b05061722a02c0ff280953fe0cd812ca9fb11a409054fb81fe0b0c08c54f980fe02042a98590a9ab0864a6a4539873214e2a7bc0490e031c04a7ac78b05d553ce08591eaa9e3082c01380ce83c708540e281e2a9df04dc9f254ed8206041498184baa37b03dc8de54eb811a02faa74c03b23e1539e71185031c5d539604e9210a78f03549e354e39ae214346b754e181aa3452a6fc60f1b1553760a18d8ca9b70f1406f80b2a9b304dca6bc0fd023d535616782ea98e3158c6384ba18a3e14845d08ba50ace2e8aa62c1152421530ea618e010702386294ad4c5252a36aaa69c6290b1153460a3813f1a71533e07394cd812a033aa65c0db2993022c05554c78a3e14949e654b5a96a2eb2a62c22104363662a61c389070a37e292fc1c524bd52fea5f86fea983036c0718cf4a97f1c9408d54bd9c32143471154bba976375410b8dbea977089410d8daea9470e44a514e219c42384c2818e169c4314342828e20a97334e42868d36a96f1cd409054b58ac62ec25d5c56517555096a1287429acf147c29293c89a4b359c6b082c31a4952ce2948d86a96304e409054af8096011c6a854ad81c2486aa55c65b0cce124c1fb8490a953031420554a78a3e1494a52c23503d512de26f8431096d528e290852308f60dd2a50d2690155527e7128e1d0a1a3652a4ec3d7292f0e541b254939b5634fc1618de8a81f0e5407883db08594bd6377876c9a4303c4a0748e5a5ea0a9a46fc13f043650823e3cd831afa0b0c69347af9c1638842348d5882d7147c290808100fe16320b4c16b02d200c22aac5ed0d024802243c4e3183d016e023805b1d9d08b62d685b50525016e68f8d2100923bbc0258f09045a1554243810f00b6526c786405b91be149c0248eef284e3bfc68f8d2100963c241168555090e043c2a98f130a8e016c02c869d0af61ebc3e39497292604ba46fc0491dde509c77f804b1e1208b42a98f1303d23ba446f88e51e19474e0e982c091bf01247778d1f1a42012c784822d0aaa121c087949a890f012c78480491dde08b42a98f130aaa348468f86570cfa509c0f48eff1dd2239478693f91e0e14a4a4c88de845b0124777804b1e12348468f822d041a00ac0e9949d090e474c097549d80963c240248eef045a0834015949b1e1a471c774867d284e3bfc4728f130726163aa4dc14f090604ba116c0491dde471c774804b1e12020c03f822d1e1a120c1ba802d025d08b60248eef045a3bfc1178f1311cb1a74472949985863af2a49c14b029e3b84a498f0ca92f))) (q (q (ReplayFast.packedGroup 6 0x5b1612282f6ad231a64b4856c389c232bab60c72727e55afe06280f8ad7b17ec20453218cfa4c82b5dc0cd03555ae632392c0ad6f06f418684f32361180e0f88602ad6b10542e88614ad6717b4308560581b648fa563c5d1158d17de2fb960485cf1a1c34f82e70d4551a631983e70ac251a2173c69d0a22143c071838905cd5ac68d584aaad5f0384155876f8ede06e2994c67d249e0d8c2b0932908a95ab60ab96ab87661322a96c4d72a594dc627084cf26e11bce01c86f303c50b7e024804705bd180e2b08602ad5319cc15f82e503ba514cb53d6790f21566633a959885cf0ba4173923ead4b191c25986ad0486174c3fe546b8ce651aab4cc0e1247d582e1cb845ca8cb1824b4a4755a8ca0c1415f86872c161f5493c87772d324f4c54b82e50cea566416382c505b60b6410d87550e564fca3aac1c50ea95a8e24e850ea8cb5a6434382bf27a6090c94d94650fde17c4421883709c61384b5192bd19062d04b318ca8ad474a6c3f78843106e5a8626e92ecad3f0e2c381569d8b4212f2b4dc5c705215a6634386710c455a5e27092c0ad2b0334148569382c600c23aac75b0eaa07fc28e81e0acc70c34b31569186e6125ab47c5fb0bc6108431783310c655a06121968e8c470afc182958b0d6e188cb40568f8bda5192301c6990c061562b46c07b00f20bcab45c5f70ab555ae2fa956aad134e0c512568782ca03240d8568582c604a40d756838b8a0a4a9c4c2e527115a06ac593268c4720a42d191bb0c4559fe122967d85ee494435e563f8bee58fab3dc6e92525572e2ff86952b9559e63bb82c4acef4dbcb3ac5cf0d7947e628d85f323f159ce03c82b8a6bf14649af9336ace3013c02681aaacdf010401e83eeacdb4e5c417566b84865192b34c1fb0f2249e416c566389e60334b31536f905e20a493a922926dd4f3e0b393ceacc320c441786c70faa5982b33c167235159960878132acc718249c1837302de16f420383a905260e741599412acc3575c16795dca8a3092ca28565f8ace0bfc93692a6acbb0a3411792f6ac7f1784b1f53398bda4ce2b2dc43f09ce46a40b396588fc315bc3f09446acb31a641b9946f2caf53cc24b565583f65772b29c2e5226959462b3854aac9f1a0491b56198d561b1441e96191075593629085891c69592e15e82caac930b8419e5235856648d2b23c2bd0d024f4e18385f5048a4f4ab22d2750f9a12d2b21c0cd0c1248b42e38292ac8346ec3ef563f8afa18c2b1ec4ed236158ee159828ca4df49bc092563989b246aab1bc5f52ad958d62f0853cac671774ab644c582ce1312b18c565101d58be2b2937e8aa317c42a852a584861774952562d857a4d7ca2155b38bba566aad7c1e72b5e56cab15d3770d7958a634b866c898b0ecc262562783b20b12262c4ed09895896275934eac4717d499356218afa4e0ab0fc0cd0519587626e91b0ac3707ec2a85619a4ea0ebc9b756178bf61084319533d89ca4cf44005615a4e20302b09c5f5240158462238554ac1f17b42e79326ac1b03340d9560b8f2220f4a315609817609daac7d58f101502be04480d3015d581e2f18041007a580a371c4f50dc558162be8632ab1b13bc0b3958cac0710841d483eaac0306ac36c81acabb703f409b95daa5cb4b940904313862657fe27b934eabfb06dc0c354598d0e5162afdc5ff0aad57e62088406abe71a5c30395f2abef13dca0d55f389ea57caafac041007e1512af9c3130dcd57c60348030abdf0eb41f6537b8a364deaaf6c77b106957ae2df866ca8a3081ca2855e9807a061aaf3c3890e055796304840aabc70144029855eab8317acae055e187460f3aaefc839080957762f585670d061532aedd39d023d576607f8118abaf159c34186a0abab2c749c18b22ab9f146cae745a9876648b2061c0c301f10bee25d85a905f5574e07180db221e0f6c74755d1810201fc2c955cf8d1e49d29b1c7670fc609c430981f126c51bce3aa86f2ab9b17fc34a8558ab9707c42ac43bb87761852636c5d10b9a31b2ae4c02d02e1571e0898170ab8b02dc1f451d58bc64752946c6992519570e07780b8a61707ec98555c18ace184aadfc56f19990f965318a1903f627ba1eac3d507ca1722adec5ad0b760f9aaddc5ef0c2556e62b081d90a7d1f763ee8802ab6f159c65e55b5809e01340d951e7a3ce47ac24b55b38b2214faad8d48d0b2214f2ad7d5ab01060e640f3853ea6171a0c2f585670a9a4c2c35055ad8ba6095a8cdc53f23361512ad5c545291a079a916c60924594c4e3c6843109ca4c4c41d55a98fee200a3c1c245057e07ec16c82710ece1e0aa28c603051e51442ac55a78ac2184aad2c0c5080d14be2ea86770a5d4d461d184d126a24cdaad1c241257d568633d856f2b315186a308612ab3f090414e91a5257e56763b28834a64f4c9c900559ba88649444055453857a514aaccc2e50d0e1a82a76c43529d95036078940ca75713cc9d553398b9e4ce2a7ac21f29e912960a184a4aa3b0de4a8e542f828250ba919c67d24650d260298348a8cb1a34a3242ef82920bba8dec0d3237955b6340956c890f1384243542182725082a0ec23b2839505e1cf9416a87b1a44a1e435f8bca0d7a991c67d2645522e2f6948aa63b050498e5265809e4992a7dc14129f5565e06c93b4aa130e14a8454fd827a53f2a1bc13f022d) (ReplayFast.packedGroup 6 0x1a4c5214bb18b8e16d4b374ae7844652b2533cae7195a299c5aac4d72355299e5338ae72be632b2533ca6719aa324c2718ae7195a4b7463a8cd30dd64b7a533cae7195a299c2758ae72a5a32b2533cae7195a059c5334ae795ce138426f8cd514ce5b1c6494ae795ce2ec466984cf26da20a49148679188a2d546018cd5290a484c64981572d6e299a601c4cf26da20bc33c8c02988b133c9b6882f0bba19e46018cd525523112601ca670d560c4427b941b198e54fc6498c032e5f0aec21895cea52f17cc94b572d84860c1cb95c5f50c7d5ca626892d6ae4f181420755e587525792b92c38f06e9492e187924aae470af433c967cabd7135c21c934889931ac4af584c8abc31a44b3453d18a421a641b986012d2219b42af810f23a51bf641486ba87a31bf417e43cd87a216641e652018a42147c2c751f38bb61344af0463fa3e6480431f93d0a403480431d91f2a9170c14a4557218b9e1adaa31c68d28c55c7e2eb867709a21af21adc35b0cfa079cad595830b6617842c8839306954a5e181929d03f64a5c138571da8a61fbc41a91a4ad4f0af440586792d4d5c6e11d82f2ad3b111c914843109ca5a743c6571989ba520ab8bc43109ca1a2c998482584de2092b8ac09700615c4e9c18a0c881b4944b6242cd88e248ec1b582cd081a047a91cc6e9247111d634286a30d3e0b3423a46f18e4e1bc402b8118ae230f9c1fb834aa12f426c36c9096a3731a148dc570f8d0651eab86c5c707cd5c1e884852921510a0e97f828288eb11d42b083672bf558c6b83816c8a3b20c441786c70faa58c4167851c986330c43aa8bf0ae17096406e82548a5f087c2975709ae12144c07080db04ad5c2607280df04ad5c1e3aa8bfea65748a49955705980a1d5462353a98d02593c9d4946aae074e0c0b657018bea1b12b7fc2430fd15bf658a8305164d4ee636586c90b464ee29cec0fd026e4e72b7dd3cf19655a4e2b19154abf3158c53055f389da299aae3c5ed0d95136626c9348ab1b158cb67556789ee20b2aa3c13f2a8d188e3468622aa770c3cab3547f90561ae2a3cc60128f151d6288850f028a038c380544d8622559a9c3c5b308094d962fe82b30c654ce634185cf0ace51fa98bc5cf2bba51d435e52d393de0a744eb522f8d025134b274cc18ace158c66051b5ac9e10548db4c438c0a1012620c405187f0e441ba4c3da5de088c11286a09857176c26686430c764b4c9604c21899a480c9c386c90fa2190cb4b4c158146571a5e2d39127e52de624e917e956f1f2c90993650d961f4431d8595262d28960858931813a05c2496c39d2a7505b60b68a248b53143c1b395f885cf138c345923682db31040b684d3099e30548d78c2a82db05b461082e7093a30fa173cc4105ce310c0b68c210d16138c498892d156e143c288841101c616a440d8c3f0ce21a7c3518389044e2c8e0a2923e8b530b9c621816d18421a2c2719229088e1b142d085f50ffe2c8c2d48c2a956f2de499742e798820b9c2ee8ab685cf0c4461f867102da308461e86bd05ce137426f8c2b269e19749e742e7987e05b46108671093a20bc3ea88330df22f1461e8931125a0b9a61ec4d3099e3054ac68c2a855f136c994416d855e13cc620816d187a5b1c6218c3f178a1a342e78671236a305496e922f185620a42708447246d46d633885cf178a10548c984d310624ce43f18301061218543088b23053215842b780cd051a08b461a91c7126719f429f416d89e605b4a2e8c42925f1ba4416416d978a1a342fd82af125e24ccaf9883b2402488c3628301164603348da82b325ee0a34102816d09c230aaaf9cc412cce30ac26786f7266e30d4a328c1516f24b5aa32c5e107520d8c2109308a567133c99b4b798cf22de2917c6bd099e4b7461542af855e30f42f685ef188657cc59142af8bd20abc59185f5188613d4374922e855f0abc06685e9061a0acc97b42afadf6055caf98c43019a13cc9598c150bd216844978933055e5a4ca328293040a0c040b68c2b09c2133425c83af10761f6c5e2416d819a13cc1d9816d06e205bab49c0cd09e624bc499824d049616f41b89692adf717a44978933236b13cc06682b3061a0a4c14681b503a209348da85bcadf3101420480cd09f11946300864f0ca215648ee82798456074413c8208a4bf085492f540b8e661d64a0556f7872e010402680eb046d5bd61d4842107cd4c0e35592e108624c0ab3cd36d03ba59e44175239884217ec91c52878a5e4a1c99b56f3a502532ab78d1ed02355bbe07e8704addb0e8c3fe562f8bb258bab26c51f2c99475635891d485df089c177548589c25212277c6e909dd17de2f085f68aa31a242a856038bc6580a636c5cf18d916a627685a8a6ff17649bf56eb873e4be2a18c04928611d7610d875ca9ef00e4a7b56e980f6164a1e7c3a3099a0f3a94cc5d926fe077494c56e78afa493ab72c565197d59a615f9669253913be18884ef238157ee34a95faadc70c0c4f845a78f9a1f4c93a87ef0b4e0bf29a4c4eb26915b861879624adbf1ba48e056dd883648fab6dc3af0ffd5b66025804708e95b5e18189eaa8bb1ba4a2e56d58afa1502b69c7d90a1d5b46928929cad9f17ac30856cd86062c12b65c30f2a7d5b26087812aad8f0c44a9f46e38d2e0c44371529d857e4a729dec519277a51aa9cdc0fd2735)) (q (ReplayFast.packedGroup 6 0x7b42a68b532dca0b3c6ce8df50a421534bc78b52a437148429282110a3e07b42a68b531b325b3490d81dd157d486e61d830316952d6628f8b530a9a297418096e5140e28b4b718b5913b207746ce82e514dd37d6bc68b0496b316dc2e08521238e531c147491b8c26245e90497208ec316dc2e0851f0a425e8414782b30b11153e6f482cf1b7d15365b7854f16321534556824105321484600851f17f24afc3b087a72c5e302a2a7c54d05660cc49a2454d9bea2d642908c01122e246c28f8bf92dca149460686770a9a302c2b286831bd2375490d81f10422096c19992a31b2620c4417814501c21b1c3ea8c3d0a9e0df434f454d981a1484600851f17f2158c90d854d0d06302a90dcdf51baa2d4c18085b70b820a3c6df8263163115362908c010bd6147c5fc856303e21534bc187ea9beb303428f8bf90cee16dc5a983010b825e841478b190a4230042f9856116b20ccc9518831105e1b1c3ea8df50c4e302c341869f0a9a098c6e7850d1b0137d6290851f0b112d665a983010a4214946fa821116b22c626facb53060216dc2e085af051e5e84318934496a7147c5a98bf9181a19dc6fa85211802302c2b2868324361624313831b06664a8c6c28def105e1434a33521b8a422d4c600851f17f21594bba8df58a422d4c600851f17f2302c2b2964d1bea0c6428f8b5317f2302c2908c010aca5a542db85af0c165ddc31a97a12e86084c11a97470a3e2fe433985211802159448b891b2dca375c6f58dad1b86365471280e1028a30342ea92a310624a24296838329ee077490d57478a422d4c60086830a3e2fe4339856509321a7c40e86f725463032b4ac3171be94d162908c010a3e2fe4ba38c0a96a72d4c18b83311be934c6290852504560832667c11b00960dfc9a24b5396a616dc2e08ccf061a46ca667ca07199e5b9428f8525187607b455f81dd1b3a0b946264ccf96a65b9428f852503da333c665831b1a61333e5a98ccf1be20c6cb4a4ccf8a3e2d4cbd08ccf2f4d5a56b7296952f3d5e9e4ec964114b9332e2d785612516332a65ec2432cf92d4ebd28cbd150a147c5a585b70b5e2cac582978d2c82367c2b08b53063618c2bd2c51f0a4a07b2bd1c1a302295e36bc68b4aaf431484292822f04195e7e28f85af251631346618aef19965902bced767017d5e2e06a94eb2ecf49c4ba0c74303715a561728de8999f16dc2e09694997b333c65e85210a4a096c108978b1b85333e290852504b6084466781fb2f3d333e65e852102d932f666782bf0a42147cb6287930fde1b1c41a92a7197a4a8c6684ccf8a42149412d82112f3a370cbb3825b0a3e14840fd8ccf197a5aa4ba047878f0e06e2bcec5210a4a096c108979d2f3f0c6c6d9579d8a3e14840fd8cbd19a21754acd8baeadcb0cb4b72578f86065e2e0b681fb16551e0e34885f306061e0ab72d78b1c6a5254b72831506525e2cbc08b5316b3370cbc78df496a7147c2908b5316b2158c5a54ccf999e302c0fd8b5cadcb16dc2e08329062a0a3aadbcd911a7a33eca108d58a75f5e7c7024e23af3a3622665d5b70a3e148453396e519950e2e711838b0712384a711d3af1c45527628f852329395e7e70c85491b715e766bf85491b255e6e1c2838b1bf55e666d081e31b695256290852529295e5e6fb85291b455e5648e89a503f62342bc9ce351c0614a46d65791a966364ab66d6cd170138462db85bf1c215e3e1318dd6af1b0774542578b8a4208ec28f858f01020bcabc4c76504b159069bf964128a55e1e11d9742aecf147c290976715bd5e1667883c71bf15e0e37b92a2af0316dc2d78329065a18c2bbec51f0a4208ecbbe577fa90e0d92bbec3990b1d5dee6728d8104a635f2af8c5250a4601c4af8428385061a826b2cd611aca094c6715779905e46926edc21f0446366a105c5210a4a0ad4159820a9a63367c6ed82c31a615dde2db85af0c625dd618d8df08557088c07082aaaee70f6c1b257719c12142c702576f8a42148c2418374aedb36642948db4aed7176c26986baaed3199c329845aaecf2bbc2b28ae4a96752cc6be5765899a32dabb1d42d05d55d86161942e8d1f1a3c2a6575f89be4b12baec37508095d6e26784d318cd5d6611a9380aeaf0af416257559b5a375c1298cfeaea736b46f582c31a815d4611786ecae9f147c290807d00f61632adbc5212b6e15bc2b18cceab6f147c29095b719855d363078dd6a9bf364ca6f8d80a5430af433d824303ba4afc95082c4ae970e5c22c56f39b0e33c46b580db027e5bcaba4c00d286d5d1e2b2964ca9cb042ca72530d8d0619cc2b2930d0a995d1615d82d8ae870e74900574197722ea42b28baeae7f036c9e1c13f0371494e1cd9252a42b4f0c4174551a48e48542a8573da0923a041299066ae77426c8bb850523115ce684d917f0a1a45dab9bd1152182094c75457358a1614248b9533b88624ceab99c5db0ce2159ca3992d6ae63193c32a8cc6ae4f19c499c56d38ac258d2a44c43f291159be1d99726abe718141d4840ea95b133ca5696d2aab7491c0b654ad875e1bdc960863d2e514c261b19308a48b17ec029804d07524912410c68310414b7e2ff86952bc5479e2fd85b307e618ba66ac39107361012669c4e309c231fa663c04f00a6125a656c4e31481324e32f91e698eb11942348ffa988b014caad4c038d0e) (q (ReplayFast.packedGroup 6 0x16fc2044db3873216dc2df8daf08110c7e12d9751063e36e4132826d1b9e0c8c6f7431f87320c7c6d7c51f0a42372a18fcdc904b65d443938daf04ce36cc18f8db11a564c74a538d989b931c9c132826d1bda18ac6e48df5063e371a6fac7270a3e1494696931d294a366a6f6c51f073214842c692fd24fe08d46e38d9b263a34b26eec51f0a46362c1ca8d4f06ca33941dc95389b9718ac93f4db586ce02ec2db85bf26e9368628f85230732136c1b24d878cce147c29186532e960d926b5ce352e9a38726a8d49d008216dc2df86670cd214840298839258e102c24481149a9f147c29183952ee534ce70e8e310a0238923d7c7af1a6611942338d509a67381c2378d549a23013c08581de99e3199c28f85230ca60e64bbf4ccb87225dba009c0131a651d3e09c81032849153e397974086df18b4a0943398c4e1622193c5210a465c92009c01306723774111821f1b96531c6d04013864e0ce46ee81410026353c07e94ab0232519c07e80471bf20ce46ee8141006e148429187230e521cbc8f8837729860dec6fb837508c2048c16997a11b69004e1938df9067237740a08037009e0dbc2a7872927f6004c68880450dfe49a4bd28da1058653ec08c8d6b01f6077c678955f2f0a37f20efc5250a4600f4b8a40138a3e149490d854f0e52332c6e583271bf24fec1b7804f067237740a08037058653ec08c8d6b000e004ca7286ff007a1d3c678825303bd332e02783391bba0504a638da1058653ec08c8d6b01f653940cb80730255153e19394670a9d1bb6115827f0dd9153e1938df906de0ce46ee8141006e16dc2d791f1009601240228df71b6a34442a7808307220e4c3768dfb1c0209fc34e8dcb0c66183c533454f806e0c9c6fc836f067237740a091f1008a34440258df72ede100c6fd85011bfd0dbe1bb838706f637d46fd432786de35ac07f83391bba0504a5581190e4a1d141938d871996153c6e54ccb8672531c1b78d6b01fe37740a094ab02321cac3c587290ea6534c29082f1199634c47018e012f3218b45d5c56f17550c9e91a83271b420dbc6b580ff067237740a094ab02321ca43888dcb02fe33c412994f6864f0dbc6b580ff067237740a094ab02321cac3c5851f298e07a46e58db523ae0b3c6f683271c0553de04580dd015552ae19c8ddd0a3e1494161921b83da36821b7d21b06de361a90dd21b01b652aa90dc3391bba050490d81b8a9a7147c2908213044e088c7008dcb0c560e742c6521b867237743b697a51b41472e40e869e8edb1d14392931c867314843b683291b960ce46c3813f0a9e1d1c90d8e012396380a90dc3291b96089419c8d8701c204fcb1780370e661c0c90d94f686730ce41b7c6670ca60dbaa55c17919e14f261409506867352ac6c3833924d235aca698cf127920cd46e553c981ba4f24a6454d382fe534ab17c049292a36d2a69cd87295735ac19c87252a291db601b86670cd214942918df90eda52546da804928ce0ca46e582172956361c09f94d31bda58bc12d82651a220134b7196e5007a039c04a80312f46033ab72d6e3295652546da83291b96085c024876d006e33c49e496f2adc70ca46e594951b6a00dc024833928ce085ca558d87027e37e43b694d31bda58bc1328d11009a096c39285250a46541c04e8071006203eca1b562f9bf258bc3b692eea9a7085c02482632c5e4bba9e4c51f0a4a094c9e48da0a98b16fc2d7818507ce4f126fec17d1bf952ae0bf8cf10672519c9348175030635ac6fe97852a81519e6fc93fb81be038c678817f1b0d1db61bb876c8673525419c436f82ee117219cc731006e36d402483391a9e04dca3394f70dfe0dbca628df886df36d419c8d4f026e519c01b80490e6253dc37f836f27f633c406e80db29550dbe3d5839b071e0e746fd8df71c0211a42a4836ea98b039407194ab9b960cd46c353fb807a36d419c8d4f026e519c01b80490e6253dc37f865b0cce19a433085210ca6534c6fd94ab069237dc9fd82d71bda0c746e580e101ae361c688804d012a05cca6254d39b6a0ce46a7813728ce00dc024873129ee1bfc0a994d32d2b118425554d381fa04dc09182d71bda0c74a698dcaa9ef353c290852306ee1db4bc38e0106fe37dc1ba846110111db628f85210ed90ce619c8ded29ee0c746e554f7867237b4a7b94d381c2534aa7bcdb5042e0ce46f68db5009200dc28f852129ee1bfc1bb921b2a363802a7bc13f29a70c7c6c3476daa36530a19ccdb529a636d43b694f71b96085c19c8df901ca0aa4b17c51f0a42182c30785891c010ce67018db529ee372c10b8049006e14848e58e01243658bc37f80e1067158be09f83398672361aa7bc3371c05534e7018263066e372aa33c2170436372c6658e00a68b012410d86fea46b0cec701521b86ee5e6c1bf8df5aede37da665c51f0a42534c7014629847218a42c64b5984320b4c0fe416582ca48423b7c145054f03843b782a696a703540708d0c841716dc2d7820b16a65d443184b538b5e4a2c91a822f2e851d862b2856314cd153e07081b88a9b37d42a68b5306025b942db85c116b207c414783310ec2332c2a74b5996a60c046fa8b590b6e170490d8d312365486e6fa8b53060216dc2e0828f06621d846658dbe9beb149428f81ed0a9a2d4c29082111bea366490d83032f1a5b326fac5250a3e) (ReplayFast.packedGroup 6 0x148c1f194d129720d941c684651aa205eca71414d8f8e004c0c0949d001e06dca4f850d029a038419b8dce829b003c28687c700260604a4e838b070e11940a38d39006e1bfc03387250f6605346a894e31ae205ec67a4d719c0a50dca1080151aa60db4a1393ae9abf5d240564d39801e004c0c0949d297134ceab286fe975700dc01a8cde88cb525444e414d88c2003c0a38013293a3814025846508d2385c6a9814d29fe35bc6a88d36870f0e1c00947c78302004c6998bab001e1f1ca4e838b1abe35f47098d3919ee038c0bd870501fe35c26bec50d030a33d26afc0130a3e148c333865303024e941b2838d293a003c0258e070a1a38126a8c0ff0e0934ce6998225044e08846e394c71b3934ce6f48223043e3754a638daa99e3012c69a4bab801e1f1c0098181293a0e2c2908e21297a52e45d58de3044e33c47038839091250846aa4cf1844e003c06d80350a3e149402586ff0e4a4c740f68da69757003c0098181293a52f4a5c8e2101b600d43e3838b008214346f08227175633c4702804b0dfe1c942db85bf27e6354c02794e5081133c600780130a4220e424494211aa52eae00780130302527471080db0152538c5d08e05080635425d0c0ff2aa52e5e07080db19d5227602580491b6d1f1e0a381451bc51d7607194e08c5316dc2df80cf080b06a42024387871a36d2058c52117422eac6e5400f801e0ccc05840bf85a2535a007c0b1017e004c683800f07321304bbe8db3070d130628f85210c510e1e00980b1017e341c00783992402360c6c082231b1603946938141006e148c28f839906ca013402085bf0b5e149411782351afe35f43e38049070e363422783ed012a00c407d81190e521cac8f894f523c20b4cbb78d46870f01246c080e51a4e00dc24c838719e234cc92f400faf4a35f444e800f0dda35fc0e2852107f2388c6c98d8906fe03b46a7949d009a01042df86670ca61164b7b87c707fa3644260818702ca2e5c04e84df0eb9003e1ca8d4f293a5e946be86670ca65dec0078458913b364c6c583891a4e363c67280df113a357c0a081431b065bdc6c64d5faf4a35f43768d7f0092364c110803900821bfc3928d8527ce357a6c2c6ed1afe03ac02685250a460274a7280311a8e03eca1882d72792361244ecd8b1b1e339406f8d271b260e24bd28d7d044200e402680410b6e16bca6f86332ef622746ee94e50e32351a6eec89d19ca349c6af94c90e1e061c381844f29b9363e6938d8b1bba04d409b81431a8e36341cb844f1b1e13f4255847f1b21377602685230a4a010404a803101f6349c6c58d932f4a35f433386531bba03946c086ed1afe07146f6825b1bea37dc08c87230eae50ac6c4838d2ede521c9e24df7866e1f1a6fac6670cd205e408a4ded809a148c2928041012a00c407386670cd2033c6f68165022937b62db85bf0a42069409495de9bbb364cbd28d7d0442362c1c48ddd009a148c2928041012a00c407d87051a4d3776333851f0a46194c02580471b12351c1c6976f2efd0606333865308b102c605f81811b29003e693851f0a460d941dc8ce50082377439487110ea602cc05880dd001e360497d96f71b053776693804d27e6351ca7281869b67353c1ca8daf1a6633946c080dd0a3e148c1b283b92f0e349c6c1814101661c3c393811b294e1f1a699c51f0a4a5294bbd4181802606046998d4f089e361c020865b0cce147c29295951a3e0fe4b1c83fd009a125ca72832f065607b47188e2b2eaa5d4c6bc84af151934ce1cb844f1b0e01042df85af07da16dc2df86670cd2149429194031a3e013404a803102e60454bb7847f080906060098181073236d20c0cdb31a3e06046994dcb8a4252d45d041818806372c0bb81811c1e38747128e3519fe35e46a0804b01be03fca858227044a37ac19a8dd69b97389470e85071c5536d6333851f0a46194c9d283649b67004c3338653293a116238fc3050a990c7e16994d6841704dc9cd40bf8026147c29180bf041636241c6836507720c7c6a7953919c90c7e28f8523071a0d942908839017616dc2df86670ca6102ca5184891a8e521c1dc8ce52abe1c3cb608d268417004c28f852304160e546a7836507720c7ca9c8cf2863f0e546a7949d017601040ba80530cb6199c33486610ca61164bb792c882cb058c0b2420b802602ec2db85bf081216dc2df86670a3e148c329838d08160d94a5193a4817f004c6da8ddd041602fc2df83670b6e47fa05fc51f0a460e541b283b92a72353c0228cfd06fe0c7c67580d7044a02fc38f81898296042c0c4471f9a9e338466f8719826e5bba05fc0d7072a353c0208ce3017e33849da871b0e4e1c6205fcce3011a089406b837f01ea011405d804f24ca052c96380fb19be1c140a08ced23b208cc6748ce704ca071405f942b0eb61c7a39fc4af08de1cfa18fcd4f067633fa105c3670732082c06980d71b66353c6d78cea8417147c291839906ca0ee41b3820b0e1e1c6caaf8db31a9e36bc6758dcb017e023418f4dcb84b60994ba88ce89b6702ec6e44719a7e6337a105c3670176082c044808d1b92353c18fc17519c5082e05d83671b660c7c28f852307320d941dc80bf0e3e1c643b89269015a37246a78ceb1b96189c30582a90416085c6744dcb8e4e147c1cc85210b1a4bf411a8ced19ce4c7466f4dc98b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1172048c0bb009a00f404a921101f6004c37680ef0a4a147c9e6805500ba018402f80d1001e00ec32d85b70a2e0ff41fc818102b638346ad8dbf1aee36ac66d833f0502071469f86e71be2153436086c30406046439187290f521cec050875306d2024c04891c903c611ac27287fd0a56057c17a874c8407149428f93cd0652524a0adc5250026147c9e6809501760ff41fc80d102b61bb4007865b0b6e14846b18d611a8a35b4a8481c5050215243d886e71ad205b43ad854d060e50aa0adc5250026147c9e680ef012a013401e921101f60ff41fc81810cd2194c32d866709921bb402f80d1001e0d342db8521071a0a04373815b0a9a033c12d83ed2eda14a4bcb95091b3e15243d8816d0eb60c1410143ed8a3e1384524428183460a04067438d8cce19a408a415b819a1494009851f279a03bc04a804d007a484407d83fd07f2060433486530cb6199c26486ed001e0d342db86e70a9a056c69a8db71b465e5c1f687530e5253ec1c643ed83c60b0c1c6c3291bbd056e026803d012a484407d80130dda149428f93cd00aa0184007833f02b634ac1c687230f52138c1b4438d8dda149428f93cd1b3253ec1948db082b7003c19f85210a9254240b687ab02b6367c18383051621056e007803b0a3e14840e285290dde056c64f41818cd2194c32d86670992004c3768055001e00ec28f85211b7a36a46ba8e0b1c5e071419f85290a92542464f87ab0dde056c61a40ef873a36ba05dc095009a00f490886670cd2047408a4015a7c20482009c0e1172e2d4c0718dcf07fa374c27f8dd107be4f12007c013001e03bc00a8b971a9e060200ac00f017604fc00a81b8829b08941138221029a371a19cc51f0a420ce200ac7450026005405d800f0e4a54542278d8707720e2c9f9838d1a9e0fb46888d530a16355a1f6c013002a113c0078d6f0a1635ca1c6c013002a113c0078cf919c6338427f951319f50e2e93487251abd0606077800f01c603846e740bb80260054227800f1a7602eca5184ff1a7902ee0098015089e003c69a8181017634fc0098015001e113c6a78cdf2f0e34bc0a2838b1a0634ec27f83fd1a790e2e00780ef0026005469680e1089e361c1dc870d2abd02ee00980151a9e337c007844f01de34b40708d8707720e2c6979495017634ac07693eb1a050e2e0778013002a34b41128d4f19be00d4007844f01c234ec6c383b9028a4ffc38784ff2abe34f41fe8d0281770dfc0778013002a34b41128d4f19be003c227804b01c2361c1dc81b70082054c05d8d03009a494c1198d2904a6207c0c3813929ca348a05dc013002a0e5c0a9804123b234ac2a48cdf089e03bc6968d87077216dc2e085210176557c13282910e1e23043ac8085285608cc0e28d2881df03bc0098015089e361c1dc800f07160e3467c80db07da382423285231ae50fb60098015089e03bc67c85af1b0e16fc1f683b907f254e468c4465801e004c00a844f01de0e3467c80db072e16bc6c385bf07da36bc714838b027e00dc1dc837f08ca3464aaf870f24d24ffc9a282271b7652546f244658026005422783970b5e361c2df80ef07da36bc1c68e2919f20e2c0078041009a1bb4a728dbb11be355a1c6c013002a0e5c2d7844f1b0e16fc07783ed1b5e003c0db804109fe0e3402683f90dda531c94a846507fa53947178e0b06fe56da232c013002a0e5c2d7844f1b0e16fc07783ed1b5e0e3437694c7252a0fe400784ff071604fc1fe8e2f1aea33ec70580db06fe2e821c6c465071a1222314c0db0a475454260d3912a8112260098015089e03bcafe800e88cb003c27f838b002600542278d870b7e03bc1dc83970b6e346c67d955f0e1e103c393976f27e635621c6c38b002600541cb85af089e361c2df80ef07da36bc07b800f0082528ca89838d19ba34746898d0506fe5084113821b1a1e54bc685438d8716004c00a83970b5e113c6c385bf01de0fb46d783b9001e0354a9c94af19fa33cc670837f0e32086c6988ce8871716bc0098015089e361c2df80ef07da0ee40078d3b19be13fc69e83fd2a72340a077c013002a113c0078d4f01de060669d850b1a6d03be0bc8013002a113c00780ef0302142c68c8d732a2a1c8c93895968303003c0098d4f01de1d7409f81790a4a147c9e68015089e0e5c70a8da51a2a35bc27f80451c2e3874a5184c12ee23864110837f1aa103be007813f02f203bc0098d4f002a113c1cb80410cce19a402680950dda484407d8115029e5dbc042889d2ee2084c11c81810e0a0dec1bf8e188303003c09f8013002a01340208095242203ec08b872b0f165bdc292851f279a353c07181811b4a0b0c6f0438786f647c219bc37f23e1060607780131a9e0054227800f00be038c3ae8e151bc2025437682eb09fe36e41678e171bde528c1408628802b06040098da1002905366b38d9a802b00543e3814d0a3e14949e6949529750536a4a9294802b05340098181293a0e2c00785211c420cdc67b8015107212246aa9421297100563e383371756053467b800f00260604a4e8e1301c60e2c2328e07002a0ee40098181293a003ca6894b90dfe49a4056800d0e0900560078013030252747108e1301c6147c291836501025344a5c8067284235443d987051aaa538c00a94ff08c254f219bc00f00260604a4e814d1c26038c3e3838b0a3e) (ReplayFast.packedGroup 6 0x20dc49b425187da056c00d86bf0d5201c401e803f008201dc2488993129e19f42a2846b0dd6172c533842d04a2227a248c01b0d020fb40ad86bf00e200f401f804100ee124433e854508d61bac24485cb085a132c24b89551132252c338936b0bda4f2c417882905321f5422397370d3e1404b2744978d5200f401f8041092e13244d382518bda105475490c122ba386c30883bf04a256a2264c681008219c48c9882f10521f54914869f2372126422d842f087210dcb4b895e892f228444d91930bda1054a39449389c2593a1f6c01b007e01042b0958307da264a248c01b07db24043aa892a82b7006c35f803d0082056cb0186ea82b7006c01f91a702b615841f68493132a15bc24889a68927006c23a815a8923178c945447587da158401f91a70d7e00f4020960308ea1244267933b0926258c4c893830ace2632249c5610ade15944b49383194912464be856f12ed11d626a831287db158401f91a700e600f40208077132626cc33b96030ec226749c1896d0956521422b84d51301056e01e80412c0601d403b803f234e164c039804102b626cc26d8457231612ac26791ab1301056e01f807500ee469c2c990c91f36006c340815b134e26442ea828311c1056e01f90c91f36056c0b283ec82b7006c2f686810b9e0a0c00d86bf2ada137496e815a87db01cc03a82f322710a0e33882c30505006e01f807500ee006c4db83ed135a124423a8959234e26642c98673092626f447486eb1f364324161921525451226039804100ee1222249c01b092626da23ac01b08ea23a2249c687123112460398071007e010403a80770ac215bcac1925488eb006c1f689ad136e26f4338803f0082134cb3a882f0faa11d4ac185612b32246223ac9b7135a0ee4038807500ee26642c9856f085a1bac20a917c87db006c2fe88e9137a11d41f68959066a13444c343ed8a9a0fb426789868913115ca24845c88eb006c4db846b133219cc452891905760b94b3c446b807e010433e84658bc215121f6c4d51762475219ac4d7062701cc02080772d62115a095c51924ed006e1a4831311020d24189801b086e2194342849d087221ac26f86ab085e010419a8457099654ec443887b0ce24ce4b3a8875105e4dbc3e087d508ea216200dc041066a115c26583490626116c337867d10e2221c2ea86bd105e1f5400d8865093a1a14a3583ec80370c4c039801b09e204ac248433580e601dc19a434980e6010403b864f0691115624e86850d450fb6a9d887a871b1a54a9d43558b9e1aea1a4c65d0d2e12ac22d4335ad9612aa193c3c52abd0bd6335845c8503193c32e845c84fb08841c29420846f411484885292109080e0a28f7083c71a549a341df89ee1b920c0c6712901059648988e705ca26ca0b1c5dd1979057e270894282b723a427088d881e7014402685c70b760a5a077c27f045603ac15c40bba5f64f74a7d40918c1e0e24977405f8bda1754ab6405580aa061402ec00f069a199c329845c80ab003c1a686670ca6116c02a80df00ba387406f80131b16037419d8dce80bb003c02e805501ba034c68683f91b9a0cfc6a5806107fa374c23783690f561c949f98d2c80bb017402a80d300be0fe419d8d1e80bf017c0778d310122347468985491a15017e077839b1a620cd402f80918736196c333940307fa125a02fc00f0a3e14846828d1d1a16343c169890517ea240c29480f30462342202ec05501ba034c0098d071b020ff41fc801301de1bb47118d931b12351c007834d0cb6199c28f85211b22125c2378c87298e52ca02ac05519e6338402e805f08c24f9466f405f801e0d3432d86670cd21984290865306920e4422d405599c2337c07e805508de003c19f801480ab015467a80e519d6004c1978ce480ab33ec02a83fd19b9015666f800f067e338403080d901ae33d467580ef19fa015429494c719cd015600783550f361cb49f9401782060052009c06101b60354009805f2982337407786ed19fa33a41fc8cf30a92005c670800f07f233cc19f83fd19be33ec237954f1011005e06d805f002653040778cfd01aa33743768ce907f233cc2a48055009a539400b4055801e147c290803f131a14a4673401781b6017c671801301aa33743768ce9298203bc67e83f919e61524068800f0cb616dc28f8521298e339c2948017050233bc0b68a55034a1b9c38f8bf4802f017c06d801301aa33743768ce919ce071400794c101de33f466f80ff07f233cc19f80550076021c00b87b32a11017e007834d00be53143ae405f801e035404880bb1a260cfc00980ef1a3a149428f93cd1a1214a401e806101a2017c02781190736053c042835504561e7c68587a92a110466007834d2ed1017e06a8d13001e004c0778d1d0a5206dc32d86670a3e14842928d0500be01bc1cd8d17092611a464385491a1628f413e81650355017e06a8d05001e0cfc00980ef1a3a14a4030805f1a2e11a4aa8405f81aa341400785290026017c068851f0a4234c468595090a921ec44c7875b046e4f6c687401580ba018400a40bb801e004c07780d501223474292851f279a342429480d1064e0e3c1fb80bb1a4218b468f40bb80a6003c1a686670ca602ecbb78454817700f40db865b0cce147c6828491046e343c6988d0b05a628440d6816303bd0246048865302f6024e007834d0cce)) (q (ReplayFast.packedGroup 6 0xd406986f48d87036c0718ea88d8301f403d859086df0e6c1b7455581b6550228bc3810712455a26ac037006a390a235c7d524f21a1c172959905b21584ae543bd882a4b8426f92290fae5a8a1a4c5d304820a7412a431384860af40ee867b0bb220c4417882925121d8c3bb91bb233a0954b85975705960bf41c2822302823542162c2bb05ca11d2134c0392729032e12680cb014d059600d804f250901de06c80c0805b120ca4d802d06e901c616894d8807f00ec1e28381262100ce33c967e803b19e4b3a401b84d200fc019801d137a26b4ab78033003a09a401f89ad0036233c452829d127a09142f788310ec61f8c95f82c5133101060be911c803b010400e801b00e20c4c4654071808201c4134801b10a2173c42c807310bd01d62e780738606566a020c041007e299c134807300ea01dc0b283112d8e241c179896909560b9424e912482cb00fc43d4041807e21ec1808040803b00fc1a4801d062221ea00ec1650b9e0d24134801b077a00741888850803b173c18086792b3617bc00d801d00ea082447682e50d0e4c2ca30816d0ac257321dec3010036231cacd893686930d24aff934f09ba5894a9f83bd02c90efe9fa8408877b09a433c86a7007e21ec42c886510d6300c15d84cf086259da0b2c887007e269c00d88cb04d20c4427b941b122626cc0b289a10cea4c2a134c855006623a4038c31100830d24aff403f807e010413480710036231c49b8993253a49b436140718066006c039807100ea01dc172868708d622f449583032cd2263492a8695289a21c2134c46b120100fe01f826910b20d24a264269807e0efc0208033127a2294134898709ae145c4454269848a00cc4de85d50d4e581c4ac84d12e3e0ef41349722877f006c454403f808219ec00d801d00ea0aec104803f118e0b941df929911210efe019801b119e15842b295cd117d00fe03a807305e6010415d867b0a4e00fc42489b3126e1754122929d06065c8c44f87930f220efc0ee92890ec61ddc29882cb2d4e0964b85838502820b8c38a8704807f00cc01f89bd127a1754955959a807f00fc49c83032d52228201fc6e905ca00fc85885d500362254acd88968083224c47386ed11c6234c00d88a70bba09042aa88d50d0e239c353801b114e010494e82bf06061e44b3e86e509961464409845c84d320c413484d48aab193c01988e9289a2152244c245252d11d633d937887831a1498143bf932624dcb20889e86270a7445042c58cfa00fc02095f50a86172cad3405f878e440a019c05f0066239c4d986811272097e15e93d282bf0b0c7b6405f8066006c465403d860e1b02019c01b007a00cc414844700be22c491188ee80bf136c02f4033807a017c26580332cea19e426d88d6807b017c26580330b9e00f441886ba807b01c403b80330c160ee4216803d082a1afc3758ea9008245741df803f2182386c2f6805f0996057c2e786a900361f8c3fe86110c2a15842949583132622f412f855482bf173c9d0405f8066182c35f807100ee017c1dc842d0dd6134c20a917680bf0b140198489129e19f44a3805f0626057a162c0330bda00f402083e90822122433784750b9e245c30840338066238433c82c525b220a4223801b1186488c48343bd8bb614640ee83c1233a0ef49b688310ec61c343fe43bd877a0f24bc485aa8783176c3ef87e70f4e1fdc3b2882f04b20f049b6403388d61c6416285db00664aa444b892b0a3217d42ed86a904821adc952883111aa4a243b187fd03ba4674386c3bf04b100ce16285db003600cc42288a7112222f4456870d234a07741218623057a20c441792890ec61ddc3ea919d26fe0954b85975705960d3c1138141187a1e2238fc6810d451c6633b86790dc91c3600d8681118d1bbe34584e329050b1616286ef2c0e2262377c2c511351b06122972a858b177400d86ef0d1a0b1446188e1061217d433c9326858b006c01f80410dda1c3436091a505760b9441788290eee1f5422382c52b32488c0ee85612b0622f2386c03d0082580c4a746ef920e1bb400d960711624a9448f46c1807a010436046ed8ce219e447146e588d62372361c03f008217842a086c30ac24a9c4ce46c3807e0104b6a46c1ac06235a2ebc2bb0255153691b852b8ed259d228bc167037a57a226ac763257d13262f6861287db011c38c42518d16138c362415b87461344989401b82b609441f6801b11de1d5448f449785ca0aec1624335808e4b9a128c25107da006c19a88fb0eaa249a248c1dd250d094624b849104a20fb4339801b0d0213242b084d502ca1a8226ac25109aa208a264c517092e006c12883ed09c2124426686730d02146435480330a565a5c99587cd0fa21f5c40d87c124ea210492389a10992127491d93bf23721a8c28796d905aa0dec2ba88ed057a51d2295c01b07da094421884c90a56153492389a08a9b20fc26ad28909a914ae1f682510aca268228bc497003609441f684e109221a04364883f10764a241d792e109aa15842b284c9134113569bf88e68993006c9c189230eaa23d224bc8a10923094400d84e10bae0fb4340867326e20c04248885f0eaa2162248c25126a2055c00d9203248e0fb433992c509221d5447a80cd09e606f40d8449182da598c49143ed84a2056c00d894f1366134c99b8829088e0cd44c084e1121a) (ReplayFast.packedGroup 6 0x132c15e85970d7a0c04418882f105220cc3f187770256573c93a92290df2227c2ce92e11312262c5f98ca3195621045a18a53037a11cc65884150c2a51443088225092a126c26e96868937143c28980e1093e126c91f48ef902e10f408284d7099615645cf4817820a06ec21e84d7196e136c63e92e1189e1f4c3f78c0d14e206f494e8b5f061a205c06681ab15e2239e0ab96fe902f4b843e687c109be047491d849d19b120062e884152d9d15662ed945725c110f6082843717ce135c082843709b6316c64e81bb256211342658b950bb610dc32e842f0cf20aec21e8c9126ce20bc35e443d8576180464d9193103e20bc64487d52b321584ac182290ab106ee082843709b6135c40b8c5b190a32746158817086e0414217843d09b6316c26b8c85193a0e8c2ed863b099613745238801167a033435e8829245212ec0ab830d036206d40dd812e9003205c21b81051002136c62d8c9d17ce176c2658c2910830c0c01948178d260414606810509b6135c3498bf30d26137c6158bd89003041426b8bbb173e136c0828b8d020a10dc61587bd89be2e522b6c68717cd041621b84db09ae15b440081050d162e0c4208b8e820b20042b68105089a10dc217865509b6135c2658b9317362e2c3de815b102e19dc2f88a67174a11cc5d648018ada041426b92b1086e10bc26d84cb0cf220043de8c8118c6138c96c882f1052111c362859d24ea0af4617452b8a560b9a420c4e11855200631d868b19021ef62709331290a30ac62b456d89ae10dc26d81050d4a15b463c46a589c61384641456d89ae10bc082856d0fa25a5c659456d9082312c41b8c0888e715f4b1a410589ae041426d842f086e0b5427186810892113426588e7107e20f441d88410d8e1f043ea83af0df21274288850f08e211ccb6c80e306f604e43de88ef10024b044a988f524b615b497486a491eb57742b388a90d4923be24e865518ca46d465788ed237215842b29635194123b633a8b9c8f7b1a0424e85110a1e11c423980e30f7923a609c81b891cf132c618868109c61b142d09247093a4cac25a87d70f9a144428787c101c64efc23987bd86f604e40dc87430e8a1ea4392836b27e60cfc7c142d5984e1d545f2410589ae4ac421b88e711d2113432a84db09ae132c0828671107a20ec3ea86f7266e4b5cb3a8c5d18c25b4c8dc41058ce21a04224844d085e132c27181050d8a20a49d641058f7a19c4340849d09c65b64239932f08e21b1436485110a1e16542ce813906f6038c35e874b105e0b5408287d529ae047c8dc86a31f061cd411394e891d3307c3aa8bda91cf19c4340842f0159238eb05845891c3137c65a48df84a6532a378d6cd060a0c2457a400981b61d3a003c0ff2ec100160058009000e001437893ec8e771ceca8743bb8ba21f8c1dd87fc91bb037caa048d98d02138436248d78b421674b2248d582060572365c4e111961b2436587d1271514be113852e8123089404848cf860e4e62465c4e110824e3c46788cb1811233e2708841271e20cc26788ce91a72d3c0b6880b17590be632582f8919f1b2436587db0c76165435e8c089197138442087da918f052438048c3818a0212460c427295122fe09288bda31e54da04dc09b017122c614e95ba915b1aacb7648a985a61d3a453c5cf27420b9a452c3a326252286b4d93ee913f00e401b964a8a6300e401d867b0a61226e16995da8037006c9294899803631120b4c01b02d1029600d80a4912f006c9d5444180361102158c01b0561225600d92c89127006c9064891803648821d5c01b0755125600d8494888b006c222488b803647621e1c01b23a100c600d8030810b006c042405f8786017c88783c52209017e1e4805e87873a3c74683c31d15221e10b82231dd52206b7e8309060e2f223cdd5990d6b1e6c40d451d8baa19cc99b851d0d6921ee357962890eb0a54a8148738cce197433186552cc91fee00d839b0ff521c609d811e8de300dc378438780960e1a39dc2d70e750e2e06d838a80670af4019466b8cd6324a435c4e118411bce02486f2903f19dc40f471580961c521dec4cd0779219633c975690bf19c498b4859860657821f8c13707e121561bc954a81970ed4065402d872200b2428c0d529d52126275966e908b178ca3446f3838a1bca40fc6a726bd204e355936e8fcf1aaca7647e18d3251e23e3c67b25311ec633987e08f5719e4ac7479b8cea516231cc0e12ba5166e01d951c815b138431c403f878a1e8c38780ad000a004401f438781c60e1a2aac3c50aa914b609b80fd08de0da4a5b43e78dee1e3c15e94430b360bda1d6c04d00a6101c447879b09f2014c02683b3081218042fd85e927de1db4434885310fe21dc173883f25121f8c3d5886307ce0d3444485cf075a21cc2b186770a591eae20a85d10c2a0a74427479b911e0134029840709ba46ac3cd886310de22246159203248e1b1443b85e90f4f1a64af1479b875248ac029804d081218043b683e7069a4914447840709ba21cc43f8877110a4ab4a234789899e27023b6c5ad0b6610221d6c3ad24551d760a381450d451d3643784cf111102ee0e280ba8e77098c10b940a8e2f1c5c391472d88fe4d5a393ca1d09a628aa2c1c583253d1c6600d892c8e2b0dfc134470d806a34ca376c1410eda47a21b4c71d0f5a02f400883688dcb))) (q (q (ReplayFast.packedGroup 6 0x1c8a448c89101b6038c74648919cde037c830416f912205ba699cd331dae034c7374d679ace35a406f80d91c7135a673c80d31db9359e06d80e301aa38f256cc49508ba045456c4d63a9ae43c416890f89ac33e947f895971d9d357e83090651f560e241f64b53808a00dc7288fb71f6a3eb4ab1814116a5356e77d8ec900e23c026acd5630712011c09d82272501355e72580892f393556790850b1e45354e7e984ff1fa9353e0a281391e35352e6a5911b0a0a443a6a5c50b09fe44426a2c46f2a0134fe02680e7010934ee06a8f0a9a734edc9d98ef29a6b3da47b3850b1e7134ce06d80d51c7532f68328f6b197a3a4a698d20f2af118661cf84aa8c2f18642ca86169a5b142c88a4d2ba1fa13fc82e491b8b9e19c448d4adf9d023d2c56f8fb8902f133c40b4d29a54619dc9dd4cefa1563a5c1298f6f1d2e3bec6778fd89a471054abc42f1828250b41784d1d81ae3b724d0c3ed1f663e8409f89a09a37164496f80849a33179c04d4cf59e423e040238cf49a2f392c7908f81006a011c09c95569a1b3c947268f8502720f1468691c71a11344e6898f8e9a2b45d427f91788e2b1c547c44d13997a3a9a667c037044a038409f8cce9a23067c4984d0f81c203948484d0d9f1e3d247928f5f1efa039439d40b384a602ca685c1390e7534260708f251eaa3e147c58139043a166a683cf311c9a3d5475d88df27b24ed267cce7f01ba33e2682c0d701ba38e2670d6150e851c2e0708e4d1eaa3aec67082530e15048e07e81229a073c8c7bc873b1eb933e68238fb71cfe087412993d507d933de1bf83ec99eb04e401d955699e713c42554cef81122b7a675d7670179338675d80891c99337676f80d718c9336e7cd8c451ff932f609f96f12e7d0cde0258336995f038406e8e709957394473a8ca1870a0fb2085c10b025d327e08d83ed0e5615dcaaa4c9384ce5e723c3c1450f0e5352648c0f10859321e09f95310235320e1678c8182825d8a632cf4907da3eda630c5e32de9317694582b304592d4e5a9870e929f03f49f147bd929e1ef2622c4ab08c253ba61ec391090630d60a784aa98430c141838b0c87d716bc2df83ea98071bd45e2d2712a6d2ec602480451da92eae025804920a52e8610f822321492e765ce8ba1044a085c8694ba1973a432c10d90f4973b0864113822321992e5e73682191ce12e3e1e980b896a7089caf34af784fe08ac1044ae196e62e541838af685d30ba416d813d0d451e6e28d85670f352b7e5e280aa95bb05043824adb870200fa56cc35900612b5e3ae923e875701349e2809507560d2c0184ad38ace5c3a566c679240918fe121863e956b46ec22382bf060a518a189c83125120c4c9bf4aa38bba5cb254dc437094e116a547c6ab082a0e8c30a8805075e5ae43fc401b809a006a0e6c1cd03cd29ee113803702824ffa0a1c143028e052479d4a75808e504405e80010de91c66076804d02a61c62539c0fd29612746353962c92c7258c55c49bd942a0b9453349b780fe59ca4d9c02b004a093a4d6c9690b91269e30496f892c729fc553885915c125663048958920f009c4b14905920a241a4d0cfd11fd63f9479080e100960de46a8499d9ff60b4489b4999a0363cbc161900a932b0af415f8b6e9327264c27084e31595264e56a84df15a1264689190b31eee43e474e90d7131f094c05d498d96c20afc5b8498986060c1c5ec4907920e2afa0dfcc2909be30ca0aac1bf02a9261e075808493030b443e248a99eea3d2c7998f6111523c9a4bed07322621434897497781d203ac19e496d87521804204496983aa093c4b1c0250581257e028822f0109256606692f692ab073c0f649538b6616b40268053081d253e27084e3171d1ef63de8b9e929750648bd47e588ea1f948ce494780fa020c15c4943a02e40cc307903a927b033411649399272294c26f8a469273138c2708a3a926f14142819172925b1054624490794ea0c2454d4905920a241a495c03b007200d47414927860a27c2491c3070606286a156c22903de0ab4147491f8ac6590248cd65b02d9245e83f852920e9244e5ba82bb178124365e682bb1701241e556830315092416183830514e512e61d184cd09711ace2cc863d0d6612d22cec59d1569240e46587d12d2d167656e859d15be2a8c54789018cf2188a47dc15711eb135c477c3b3098d1fb618387aa83c3071410a81e127ba4fca2cec7ed11ea16743748add15b619c4477962b105e1f543e08ad9093a46e4b93856115ae57ec34a8367277e589456948ef95ba132c26788ef26922b4a47ad53f159916762ce84f713a123be267843915a516769998ad7156a1674af58ad2913f055c263482b8c1246ca40bc51310561aea2cec59d0dd22b7456d8ad9099e4ddc33886830bd6159cb3a8181106220bc56686c70faa1a5c21b947a8b3b4b6c53d859d0fdb0c444e8459d8a8e47045518ad90b122b6c181856722a9165e2b1937e88c71a143f687d526f6152c231869e893f17ccb0d449b85ca1a1c35144738ba2105430c444d81024d3221ec1e908e6471a0ddce8121120f14849412b8eda18d2082c817087a06ec082842f09b6135c265812b18ce2f6460e84df171a0afc33c88130d7104ae40b843d020a135c477867902565d7c619412b89ae041421e881711de19e42ed81bb2562113432e842f0caa) (ReplayFast.packedGroup 6 0x34e6285860f070e45aa38ac7151ea5327e07080e31a6a358c7e847a381c2038c88946d781c234e2176c33707b6114c225844f05da1b5ca0d8839016e1e8a4b4c8392be51b5e1a6800f0d5e1b5c369830f07aa21ee4b4866c85db0d3400786af10f50a161968337016a1abc1a6800f08a6112c14286d10cda1b541ea81d5049e0d8c4aa86d906b20f6c1cb8cf303aa0e5c305807f00d612a42c9803102220cc48f1832505c60a1c20e82ec864b478c1924bb19bca3d02142c337069a003c229844b0d5e0a1443dc87b2a7e1b5c1ea830f12d10a1619b836308a60e5c225844f0c1612ac03f81530b260d8c03f81ef026a01ac1ac80b507b602dc142941b10721e8e0bc81af29990c9664f8d5f1e710b8e3d18d38850b0c94142428998ca3692142d1e3069a003c357860b0dae1b4c1ea866d03aa093c142803105120bb45d880fb1bca0b8c9d987049a9f4ff47a64cf7a7e61c8c392872f0e8a06e407180d51ab50cde67b8d4e801b21347148e2101c206e43a28725001a0cdc14f979c801b003404681171e2938a671480fd02063cc43078f2c9c5321340708e1b8a9e52c26a7d3c5069a003c229839708961abc05c91ef2b12009c18d8e1b0da2241c336484d827e353a19bc0e103725e743a28749053a099c392884d066e545478e4e25827249bc0dc4e219d92183c7664e1baa7e506c1cb860b095620e403f95af0b5a103a640cfad1e2e3ebc7d38fa9059e0b0c6404cf7852a0c6ca9f4c6598ca422c7d98f4119ee4242701c5ad1b9b0c6c3734c9f9b9a3ecc7a0909120d6411409d82c3193d373614c860f1bca37347db9047200a41fc68ec2d1000d31963078c648f47039468e40118f46380c0084e19844a08741118df5215d38568f492732a6d072e0f3802f03964fd2709c08923d25e743a2829d294121468f183ed10a2382609d8f3a90a30fb4023860b007e3d04a8180ed01563aca008c03b0e061c3c1e4952300224c42055c089006a1c0c428870f053a02aa6a2c0d101c2039406b80dd1c7239d47288e792a060ee41fe83f91cfa351473b4e079caa3f4c7e791bd1d8915ce737905f1f56477c2b990609c071c3ca144dff9bfe441c1bc910a9bff0e141bf91009be310446f88d8507da37fc72a4e0181a210b44484def9bea37ba6ffc3ed007e3f3a632cc6506f642326fec41101be357a6fdc95503da37e6292866c9bef42ec7f380392a3d37d61099491173937c61c08389220d37be10f8227214d33d667a8f8e9bdb00ec91f4de9a2523f648968385044a0fb2650cfbf217e328485b4de59e72183c7a44de3882231943078d5e9bbf142c8794dd59bba05e46ea4ddd9ec6183c7b94dd59b9a368c6e8860f0a1644ca6e8c0e31f9a428487a9013008e08841c48d509b9b416c307907085e3087c1784dcba3c63d0482282f185860bc26dfc60f0712089c7a683ed1f7536f6071860f071236f42858fd29b7b087c1f68d3484fb3f647b7912d225242ac13e8e968ea705143a94dbb920e05c23a9cfbf1ea63a1485b90bf008e03f406d8385044e1c120f2c21f05864c74394875303ca4e9c29490de9aaf359c6ab8eb891370b0c44d485190a21b926dcd1df07da3eca176d519281e422c7d98f4120d64244822905506fe4fcc1f682c305a60bb43954db7809601247e24db5809201147614dafa15a08848994d719ca200fc7d84d59843e089c8234bc5808e36ba48bc917208108ae028822b01090b8e20891df07120deca8c908c84d309a47a284d51d663c5c7218f3b1ab23d22134c0d901c63aca02cc41b16a6016417182691fba08847de4269a7e61ca45e28efd04d23b925e2cbc50a163a62171c21f044e0b8ca6b8fc296a700dc1f68b5305863f6c7638e572ac601149404b5387da00dc7298ec11f820f1c022838b0dfd1c462088d6716a64fcc39487111b6a35c48378e712ac63b626dad0991dbe558c73f4b538822359c5a98ebe9b6700dc8f883ed008a3b2a233c46708d2447c6d8c4032219252ea9b93b51cc524de49b894a9b5f011475f4dab808a3b226d4c6052bfe30526d3c6050dd5368601b94be8407050c1014b598e461cbc6d08b591ca239c40388e729b4b3ce482590650436357a04ec09d033a05c26cdc39f1a361baa5cbd53f09551e967a58fb920b235fc840470181e64fba08dcd6709aa2ec408d8f171e823cec79f8f3702760b4c1c082190e01046e6d1811b0e522e5c3d290551f66226c8354b979f6241a444d90508f4b1e9438883812aba366c5cb4d3b81c634ea6d1c141027e04dc7d6498199d63ca479d8f1713023cf26d0cedb1d7e01c476c4d879ece444c88190f11b0e3f422b9c13b007d15ae2bc85730ad632e256fcee11d02022456f4d9f9d4e3a846c38e5a930f01344c34d9b878a476caa14d99a76a3be26c9ce8921de0e041e283569b1f006405c4d859ece3dac7238f631b0a3d926c4c89120c2417c8ef905b1e72478c6c48e6e9b1b051401f4d89828200fa6c3c22719412d663918851a4e24f5a2aac1c516b10c9e19388511e163c1c2aa8e3e864f40cc7348ed1064e40b26c2c145044e0e1401f4d6d9e82477c79d8f171c863d2479f813b1ad935fe16b94d6866f409419b90209afb3cb41c38f2a9aef249c58c4d739ae645f41bf91669ae70e241bd91709ae30e2411383ec9adb089c01f4d699df254e474a4bc5978a)) (q (ReplayFast.packedGroup 6 0xe2c9f98e5c8f6332f487a90a705863daa31cc65f00ca5a6431c465f806e00e401a8e448c73354c31c923f07da00e47a646398c72036c27f8e9089ab0b8c4fe85cd0f6234a4536431f8c16162426a91e30d9e019442880cd041e075418f8c810cbe1c0c1f6870f1c8602cc79a48518c16162417186cfa08e41c48328f49058633e232fc0dd195e0a947358e431ce60b441618a868ae7477c36785730c1e421473c8fb301ba21422b8c34b0636002c1988dbf0c16506c2c483972a7e20e425581351302327c0dc865f1a2a15c46a5465f8c16162432f860f1a952606305858923c60dd463280dd083a39e248bc0292b9122662b1856f17f91b5e005860b1132136c22783310dae1e8ea9f88748daf06bc305941b0b121b5c305858905c61e8c6da8f7d1e623dcc7298f249133002c0c3465f8cbe345238ac5050a16106c7ca83ed1fe915ce8f188910ae6416a36bc2e30d9f477c83290871cfe3edc68788508cbf1414285918685db101c1c882ec876f0edc975440baf225dec2ce435788160d5a1a5c60b0636195c227834a8caf506c33e95830a8a505c2d6934a8697182c18d941b0cfa0d2c32b958308ba10dca0b46578c16506c8d3867d0a3e1abc9fc953f0d9e21d441c9417270e14fa2b8c749044a183c38a85698e8a1c943a3803727e64ffc7f5440b8816145c307913f09fe44f228bd15109fe4532205d07f0c1e41da1bad1e3176241846fe8e6e86af34ac87d434ba83619f432f953f1c06505c29f432584660bca175cd091ed50b8e32b8a590ace2952156c391259d08de1d48408840b147c33e958323ca1862005c00b1bc6072e27880e782a612ac060c08305e5002e0bc800a812b0dec28b40658ae215dc2b48cb880c336bc10f8227218900c66d9850b0dfe0fb46d5400b9bc61b5436886d901821abc3058331030a00c4728960100c2020403f8079026a0174005950307ee50341dc80b5049e07340e88f51234e15542af89e70b262e740328093247e36dc6ff409381c203547718ef70a523bc2032cb9d063e420c48b8cdd190215bc2b18e5517f9002e0c2805d026a01e403f80810c16024c0f7859300ca1b5c0dc87450e4a34641dc800b1b0e358c205822319e9002e0dc87450f423d446ea841b0a1602545d0800b247d024e254807900fe0204305851f0cfa024ca0b80e70a6a07348ee809a81cf19f4293813500f2182c8d3854501721db404394f901ce1b5c0dc8ceb0e8a1c943d081cb1ac63ae20e5c41b0a1610541ab8f0481cf1554171831f1bd232040738d5f29ae106c72d40e793023aca049c53d0a86072c3b640619bc61b645cb803101820cc40c286d50d5e0184049808306ee0e7c98f837503de083c36b884d1ea215545ce923e812733cc6f1406185ea147c33e923308ba4794a9084ab1b72026a018cde30db20cc40c286d501821abc0188093010201fc09a83fd0db24f140c286d50c1638ac1478229234e164c2018060812b375420d850b06a22e84882860f1bed0196192841d046e4184152859c80c34f148d38185040a019403091df1bfe106c2058cf51ac6328439582f105861e2c2bb82eb1fde0b448a040939bc61b64198860b0d5e030436a818500624f1407382f5172e48cc71582ad051e024c32a8115012a226469f83771b3608169e283b9030a57ec1a5409581060814255847b0755024e1988de30daa1b6406081850d5e00c49e28b971c560a3c91982ad0772039c04a804d05ea024c56c91e5040a081c255861911320ddc1a5cda5069615ac6de8e6301c2268467a4e639e824214801908b1b4650126ded061193e361a6d2c41d1baa0c940a2850b174236943078d0907da3fda6d2cdbd1b490d2e88991651f1e40c484880e11c32012c6d18d5080630bd4146822d052601442e085c70132092c24a811500620d2c23d82952e22026a72dce5b22463f8416990d69cb7396c7ec82cf1f8d396e16882d721a1395e2678a189cab0b4416b904c93fb296c52c8a4914aa133cb9349e78b3a296c4fe89e71422288c2e980729ca70b443a74e5189ee533a32bc56f2bf10bd632b82f49c8f00ac0b84b9787362e5a71fc15305e6020c5cb4e3b899a134c5284e39882a142c4f08a1d13ee1eac51b4e2b8b6a5c326acc60b0b1235642b590709c5304e40a28fd89c4302346754de98446085c8264de5928e26dc2554de38182061418d8dbf85024d3a6decd871bbe36f46df4db987221db26dbc5711a1236d69e187450e4a4fcca8a8fa29b4b441c8858f6b280a40526b1d51527e63e821bac39f07360b8c1ba4d5f9b460ec200bc46f002d356e8348f3b1aab0e041f64d35827655749fe904292ab3d947b18f590432557218fd05b1f56412c18f8f3886eb0dd45d84555808e36d2205cdd51bd23dba1ead02b0c1e40a21d8c70507da03fc7ce4375a3be478c19bcde31b710bb6302840b050b101c1d8837483ab011c6db40c1872e0bb4060815319e5030619b80b5069a003c35782ed0daa0f54229844b0da219b40ea844f049e096c1b189550db20a141ac83db072e213419880c1009a0a1c01880fb109a327c0dc87430e8a1d5c39281171a6a3554681850b1ea63dbc2aa8f5a9a6b3d647b18f4d0aaa3c62060c25b0db2182c14686d700a200c40dc80fb0e861d14938872f0e4a045c6aa812108c212ac03f8d350b26030475d860f1d71) (q (ReplayFast.packedGroup 6 0x3df21c3cd591e92415c83f8c8320e10dd620a8b870ade2e2a1abd5471eee3dbc3c38f5a869702540e782eb01660c847a98f6f1c96094c3b743378f620cdc1a583211f0a37746c68e4c86972ec45d58add20e10cde80283d51cce363480e4325acea4cdc3388ba486434f0c18fd1ed2a2902ce059900904a63992185c1cb1b7d0bd689690bf05863e3a0e7c1cf1e81072e00281cb2a7e00141cb8c3485d73d9c87882c321450b062e785d3158d09f666095bf1975085e0f2829d0b3a15bc54a41e595f615bc58041cfa0d60b0c82241cb869a003c22986af0da6043c18891ea81674064796900903ca40c2051c13f1aa100c60a295328017012c02480451dd90016002800b02a60c92006d4c704624c94336400b8166182c0e584db0062112422886af0016001436c86d101461b540be8331045237ec04a851f0cda073c99289072b56020c03d807f042608d42da82ad09560cdc147846109ea2134067800d042d072e357800b000a02cc36c86d10146061c11481cb0cfa09f429a83208397072c0f684f509d20a260138e4684fb0bd402e86d50da21abc305867d0a7a493c22e811323ca16cc018843b08723444204839127e9028e1a6844f0896114c0078187014619b210bcdf11b0d02ce18d8005016654fc0e5c1cb010607ba059c60b0166001418d941b04fa493c10b427d873e48f210bc60b283619f429e85ad0b661b9c34b887519aa12ac03f81e7005e5d72107c037007600d4724420583ce4fc46fc40b3800a0e5c18d953f0166072e255807f03dd02ce00580050c1614e422783310636506ca9f8839238e2e741b188750166213404a83570d7e06e43a187990396345472d856906163d9c0e9c2631eb5072e5ce87148167025414440a382265492002c20f0396001204ac3b706e90166032809522ca0de48ad400580b2182c107800509ee00c48d386d707ee57ec1dc83310da21b6400583fd014602cc6a2884d010f0b8c0dc808705d502ce32f8d590d9e046c5e28d05063e1c3c0e980b32abe3b4a0e9ccab1c85028e26d845307b20c8202cc60b041e001427b8031234e1b5c1fb95fb0662002c17187b0807f0ff4699403189e221d2002c331041e1b5436886d900161abc30580050dae147c33e91a700621124227817d0cda01646a2803f03a638a41028403014508160e98e29037238a432f87450e9249a43928d6300c635f472588df1ea5074e7a0907720d641147d99003023f088c68e403f8cbe182c01f884d023e0ab4a7c840309ee155420d923f082a0a8c4e5411f909a197c0dc8749023e074c111821d1f79074e426865f070e10547cf8f1f0c52396208fc84d03721d14392804727e65b74031c223043a3d3a01fc41b023600fc0318103023e40fc10e8d5a823f011c1118d3507621cd479e82d1023d046e6d18e091e2d018e7d682231ae10166448805920c23d9c85190f100bf0b0c64340599122182c36b867d0a8a16d48d38527073e016403f81350b22017c0dc87430e8a1d24938872f0f42364c031855f051e100c27b8555129638e44aa80711d89018e0dc87450e4a1d240e9841b058203ec08b8d4f1e31017e82d903d1f56417c79c821f1aa901662788618807f39847ff9001044600fa018c60b041e001436b91a70cfa147c29383310daa1b4436c800b0d5e061c08980310a8a0bd422e85b3040a10e409a8d11045a359c02c805f00c6028e0518cf7190e3f641618fbe81473ae46ab82671eed018e09a860b081253e42aa80a300c6221c11182171c263a1a051c50b1a05018e20d8b531b41017e6b3805f1cf241ac8228fb31e82018c11183ec80bf359c09a860b081253e408d8de91902356c02f8e4315b63cfa02fc3ed05860e0482140599ace1b6402f805903721d1439287a10146364c27b8e071c720b4450540a39ece145c8784059a0b641747d580bf1e7100c636b867d0a660c82002c331041e002c02c803109b605f42b983b7079200143d887111c32028c2018db51a0d00161e480051b0e36146f882271ba1028e49580951bee00fca8f8e5c80630cc4005820f00b20fa42b983c9076e182cac185e712561b5436c86af00ba061c051834b000a1c44af584f702e203ec13e84030e16045c39487250836142c030803084fb0014388892b2bf6343408b87290a16018469c4005844a183c13e8d170ea6367c17882c304a600142bb8da086970f241db8d870f6237c41138dde810f0e2c3a240598662002c1a583c9076e113c0c3820f0da2114c357834d001e044caf584f71a2205c4043873b0ea21c443858059190d1d463078cef19d638f477386ed1d711cee6758ef50a163bca388cf8f1a2644b416190be8daf0e7c2c9875100fe0ab2190d5eb0d5e01746d48186841f083c71f8321041d0cde1ba91df066e2ec231cc60b0b1218e2134c71104d118e670c856b0ae243d21e4c3c91c5115c670c8dee879304e40a28fcd0c1e3f72008c3c90021145e9f9931d1f7d0276089809c876f038444843759122039406e8e7886970dd48f18bb10d9e183c73c906b1f6603746e5857707d90c7e2b580650e05083e1a5831b0dae05f418d8dbf06960c6c305800b0ae20cc41cd941b0b1212641a6844b2a7e0edc41c8875095657cc1dc807f026a4d3c33f831f09aa03341078b9d03aa18e43d880e10a2e06e43a2838b1e4a1cec7af438b8e4a) (ReplayFast.packedGroup 6 0x27609f81451ee9024e0b68a9114fa566c5714087839a1722030c6d11ff900fe04981790126182c030803f013a136c1fe819f010d027603084db012600fc1fe806107d20d3400786af08a613ac0bb86db013905de0028093007e067c275806107fa501c1f4924f080657ec1a684990dc219fc26a403f80c2024c30584f709b600fc22585ff0d2a021c1fb86d70abe08a48d3408788961a542ff85210d5e1b5c1f485e50a6e57bc60a403f80c2136c27b83b90126544c26e80050d5e1264305827b02ee0e6caca83f7052a0cdc25595fb00ba04d40a9860509d6072c36d8289041a07ac13481a7007e57ec043851484d30f642298c1483971b8433f8281069a13520bbc06107d20d340078093072e501c35783a908a60d640bb86db0396044c8e983be82ef09ec03083e9072e12ac0a98359000a024c0bb951323ee30fc1344177a80605dc1cb83e884f7493c03042699ace09ec2b5873b0836142c134427ba2aa3ff47cd80bf227104460e6853b0b91018627b82950c1621d404986af00c21b6c187930109d60bac088827b08921144336427b89ee0184187860b10ea13ac13d8301000a13a4367427b82ea024a030c4f7066e0a5430588750126544c00286af23ee505c2b4860509d61b8448b864f0cba196c61f954d067a05f414088e305720d941ba840104f609fc29d865f03aa046c6b983870d8613a4030923e86eb10243b685c706ea466a2b4c0050126500c0bb83970ad10e1e84d909f070e3a0484d83c721251cee756909b1ff23e5c6b994208e5b43fc7eb90cf1afe3db2367c6cf22ed04460888dba8d9f38e484d45e7a0e63ee4169905888970e7c2c882352ac10e460e88208849f04dc0a08fde81331b3c89040938132137400286af0932182c92084f70c0a0ea426d844b016a02dc19b93572a9a0e44aca83f707fa503c1f0805d050217249ad91bf049e07340d381d1234e157c36b851513fa0b8c0498db51f350e463058099248213dc26d80b90dae0cdc002954d26ae0e4434a86db05c6455489c8ffd23160b4472b8a0e8723001404c860b09b602e436b8337089602dc1d4860526b646fc0d38e5108120e44a0185e68e2b17ac2f789e88897026426d8605000a112c0c347118ca619a43338894807f00fc387c0e11a091c2e7588f9b213e18a481d46dd827205147ef46d39ffa3f5c368c60f1fe11b3e86785492219195e16b82d3224d18e67f18fcb059e3f7a30cc03b007242da2f3c5e7276615622f3d09320663e4469d83208ae713a4299456985024d6a1c3c38718f2159c639438781f6133c1c343eb9e1e54e4756432792ae13344c241a7861e0ae208bce951d62183c75440998132069c0c1844f0892114419b860b10ea001427b8117030a181420183eb282e0c5c19480ef26ae083c0ea811b0f4a35cc36188a9247e36d4190821b044e403a08bc4f70132069c0c1844f0c1621d4002818526ae15a46b380050c160c5c194811b1bca096c08b81b90e861d149389269064d045e08d8d671ada401c07f8b59022d15c6037806b095515a6a0b8545862e47da0d3c00501320cdc3058875089211440c18185034e181420183eb282e02542ac43eba3ee1a548e6855f05164c520d3c0990306182c43a8185012a11242288337000a069c9ab82c10ab20e7ca0b8569239a0c0418793250a8a1054b9b83ea8ab3250c1db8321098f15647b641a78132060c0028337098e053c0d382f385e60cf2263c09903060c440d540998c160014263832f066e061cae193c51bca009c04c83170c0e0a5c8fb820c8897500c1cb82810895131e3058875098e193c32e88e328061b6c00284ab02a60cf22b4d1f725f20cf22accf9b0c1e3e4228acfb91e8e41cc82c889b2091131e2ac805d09ba0014357829526b61b7418c8187237e026c2d984c709d214548bb4559800a559a2aac1391d5a384c7874545946e27dc50e959b13c114ce8bb911d0c1e462a293d7072241145e7688e131cd1018e0dc874324e20c849da80631d6e3ad41bc923e8a2b0c0471c909689d338ec51b84cf1461112e18c86e088373fc47c88d7307d90fae56f8f91064240ca1eac0a31ed90ede8e790668397072c2288449089e0fac33641cb80ba072a1d8c5eb02d902ce30286af05da027c06785b30052335461f80b28717133c2ac40b9875248aa04bc09701710e1e2b38c5e86eb471c14b4357829e042a1a5c5711c32428411090f4866f020ca0a432584fa173c92486ba861720e414042f58472261a059c60501650baea518dc883cb284c2b18a1083a719d440891ca839f15bc2b38c688237213408d41cba7f20fa200cd527003205c2002c333065a001202cc13f247d001602c800509ee1cb207dc4cf09a6318a02cc31b000a0164a9f80fa825b04fc0a28f6e81f7053c25580832b02079a02cc31b00b102cea1d8c4280b3072c305941b00b2195c2c440598c160c2c26d87a30616072cac184db18da001461e84cb2836053c24c934f2a7e101cac384ab026204b401580fb0106033410680590166073c8969141217e3e3c871821f059e50ba0e7c27d03ca0c942f7883110661f8c37c86150a2a03841ab40b3839e0bd40c283310ad60254175834b0166264419081d280b3560c02c84db06ea06141988639012a0cdc04a860f1b123614282832113310dd61ba838701c6551c7b98f5f0f0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc08b957c816f044c0bc853304fe044c0308005042e182c2b98c3d016e4f1420340b7987a1214254839f016e48cc4af85890abe16e4ade84532d9115ce23081610c161cb49e284e90e1914ce0898061073e182c078940f19220f843718413873e12a433e86e484ff044c0308005042e182c230847f02f209fc39693c50ea21c3213fc11308ee01841cf860b1922045e99086e28227182c10b800500c2044c08b872d235609fa1ecc413247d09fe274973a822f1b8c21b84a9030e48cca8196590d81044e8d5860b00c20e7c23e847b022e085c00284a9030e072c23f86e30cfa13a471681128397501c91985930b1208bc2af411788fe018400282170c161b8c1fe81cb095248cc3a84061822e05fc08b84a7000a085c24c806108fe30f40bc83d9086e130c30584610da63242030c117095210dc2538005042e182c0bc806109864e0c38c924f192215ca030c4a9094e001403081170952129c00282170c161d4c6484117822e30f423f8437000a085c13f81750382130c3cc8533299a13a23ccc4a7086e11fc2618c3d0c161264230957d0da74e0c1dc924f13fa0b8c8c691712076462ca8084af0ad2294213fc1170952085c92c8186849f07b41718eb1213e44e47cd86ed2191045e25484a7000a045c195827f0a6605d4127427f822e12a42538005042e182c3a9957c822f001413f811707b30f641db84ff0a65045e002827f08f614cc08b83b71ae61b4c26394210a1645f41128d2c84ff001410b91ab0952129c9c18719249e13a413f47879f3231147fd4753a49e4e0c38c4751a35613a2396c0b90dc51c661718cda8e1b426c7fc9037278e3c3a372c0b312be4872371c589270208bc90e4113822624c40e546e18ce24f2a368c0df15b5080e09f82028ad317546944559932a243229bc303124d13d62fd88c089ab174c4584045808a1b92224c1971449048e09b8122859b192c166443b8bde4d8a1adc43b06b5106e27993d0880719cc9de436581b61c32048c0e501210a3e2f59732850339a4129900c84ff3ab484d8f97223a462c06d82251ff2072c1f683f906fe45b20afd0a90da2057c87b427d8b7e16dc3a98710842f0a04195828f009a0a040a984a7042e08ec461421785020a3c19686e3062a085c25381530a660edc03084ff07b1085e253843702a60b8430584610e3203b41fc9503003613cc066938311160ee49908213042e065c1b2827f04fa4474070840284fb13fc13e8f9884ff423ca80908884fb13fc09f911f22de4584070859a842f129c24c8cdb0e5a541413e82170cfe55bc33c882f10521f548dd86a306ea09fc2b188d280c3131c62284dd08fe01847eb428f85020cac140828f062a1b3a147c28108360a0419683150c160a3c279968d2a060ee41dac3b509fe112a20dc179062a1452147c1eb229e3ab47cb909b223a3c3c09f8568839707ac0e542818a6e05fc1404061898e0f64622847f00c10a0614084f5051e106c84d87510805106e14784f5050210dc29b860b09aa112420d80e50ab20cf40d481a3278a02e4b48858889ab0a3c37082818a6e05fc27a828f05023e5c88e903701d2426a140c60b0a6e13d4279940f050213541fc95050edf068c19e44d58c1614dc2538c9109ea0a3ca0784f3077206b424183bf09fe41cc7a5814109a9017e7c8912f00be430227ac60b1b4e13d23a9c483081d1d4607080e3221d170e2dc85c3081d13d6375869709ea37323a4c4f3035914de0de8536849f131c1278c451fe11cee8338e951eda18a480b46e189e6101c24181ac8a6f0a3c0c34515835611fc0d8428f8a2a062c002819d0679030e061895f051d14560bc8175000a1b6c0f584f308c2046c370851503721d1439284ff0a6d1c3e33897208dc33ab47cb8f0f1ff222f440446db83320cf20e5d09b03964472153c1b9054e1d0c11192711d364f5c77f46d7a1fe3f5c16890f68da33f5c1058f6c800b182c00286ea869737d41a546cfa50615ee2798406815f02bc14e93d68ad30224649455589fe45ea29dc08d11a914de7cc93f31ff514567a58ee11d024fdc7dc40bf9e9641cc7dc80bf210113567a59007211e5014844444b9dc254e474044499a5a419a20dd0931f2203a481944039f2e426c1909036823f3e5c89a911d1ff2453c81b811f218d093e2638943022e093c9f383c701be13021ecd17b2802447a1dfd0391f3244dc8b78141280a0ed4a079160876b3c44a9c8eae872f23bc27c4387871215ea1bac88106ea31341818c0a86eb22045ae427f974a330c61b825f1691073e0e7827e86cb503c0c3435990f62e3a185c67523710bb6903861485d717342e9859c852b281c4e28a0513ea2a8c4ed427f98e231aa106c231242e1fea059c39f2b62162201fc39f233d00a61068029000a00fc999860b0166136c43a82ed25b6533a059c20d0052001401f9333052a20b4059827f07b60a0213fc30b299909ee06c80e51df103a60708320805302cc26d8005005209ec01f92db041a0a54074427b800a00fc05993330c0a1b7c4b482808053001401f92db041a4ccc01440b38c1621d405940e9a602061a059c03f000a4ccc10692db105a196c3058295016500a6302959505da03a40678029076a3102134c0dd01be4452106c005007e0c449b941eb8e1e34ca0e5c5551ff1069e09f81391e4d05de1c2837f22b1) (ReplayFast.packedGroup 6 0x4e0c05b847f0e3102de9c1840709061c6205ac43f25d5019e8728067043645f2059d73b01261554849409389fa142c84e4067a2ce424c096804b0d8648fa032c5cf24160d52030c5cf2aea0d5200cc4a901260184033860b000a0e6c19891ab01ee08ac90e8179062e0cbc194941300ca13cc00c82890472493c12740658c160e6c07b822b243a504c21b9321007e083432f871902360e6c0d9878719b602fc1fc856b00ca075491f84ff01b63ab2049c06100ce182c002839b282611fca448179065e0cc41dc8449076a0faa033c17d00c3019c0308005062e0cbc19884a90c160e6ca0980f704564874059847709e6024a059c60b073603dc115921d282606bc21b8093a64200fc38c4067800a053c027839b056201841988317065e0ca40a7804f0ff608c42428483291e02941cd80f7045611fc30591a92526504c1d483b908220a640c380b507c2503c2a082eb00ce533c1df82950e2a054430a92092add019e2a082eb0152120c23f848508f24a4c20885152d0a0ffc1d580b703ae08fc2e283590cde019cad689050b3a5a4c049406785d61d8c3b28831101a5c8430a81170bde044a031c5ed0bd62992030c60b000a0e6c26d9412800b001403380630666182c32985210b5e018422780b329be004ca61831b065a003c01d865b0b6e034423f847b295e0f241a5923e81a31b9c375406780c205f403340a78a6e0c244ef4067814e0014334860b073601846908667022a136c03340a7800a018c18d83390c160e6c0308d2108220cb432d85b70a3e1484265804f08fe053c37380a701a25adc0b040d18a42149410840a78a3e14940f6865b0cc208f400d827c80cf0e6c2df85c1085a03b405395f080c70184002818300c605f402a84611af236540f28d5c80c700140318d6b00c2060c305839b001e00ec22785b70b7e118423f8ccb28760ee46eb8e351b2a350470780e1029a05dc09f806680c701840be806281570fe438840638c160184002852102d60e7cba7895f0a3e5d64b7581851bd6370c6d68d791a825d5405d400580c2060c002400ba56e098c1338eee800b01840be800500c2061405595930396002c230811b01f1002e005860b0156018422784a9073e118426d842d01da03443608373243a08a4ac9811b00b6083c057815f00c6145a005c60b015612a403084510016121423f8c3d03d603b42e196c883d7182c371844f0bca108c20941cb890a0184228800b187a11fc21b83b7034734046bd8d971a86036c19040f985c61054192400b80c20614005405f834e49c43978d61024220240818f32801702ac1cf800b0952017c057cf4b188a3ee202fc0ab2b2602ac005805f0c16018422784a9073e0cf40d481eb015d017e1cf8061089e182c25481af062a017c07080af84fe085c08d8461039606e417187430e5e0da41e28fe9188a3e1a005c0ab00c230f422795930016419c803908f1e9641cc740908901fe012c0a0822301ba0de4382400b8156564c005405f8c160a7c80b8f6d1c020c82005c39f00c2053c227860b08a230f423f8479009e0cf40d181eb015e0a8c07c895f010a002c109823500bd02be1dc80ae8547540c36085c308350a7e1dc873a81db03b4a81405f813a197c0f5805f07b202be04e8d69015e0a8c14f82a6815f083c02d81b9247e1d14934836d06f23c1c0578ea286db40bcaa08ea4815f1d0c3a2927124d202ba13fc3b90397046c230827f20ce3a0406e81ca84ff09fc7eb8e95202e036c0f2427f81c20db413f81b886db03847938fa50a46397a13fc7430e5e2024090827f020639021b4ce4f1012397a192c09505c6072c0dc87430e8a1cbc93483251e4e09fc727432590123e9446e8e5e85c702547f8909303ca40ca0e5cf4b1d02401c0e58fb8844b4fbc23d95e4815701840c1860b06d20db49c1950301da03441718061089e1144002839b1a421044265849908c205f410b83ad187a02ac1928224876f043c335866c85c7182c1b4836d27060014a8180ed01a2018422784a908a20e6c6908461075a0edc61e82e304490ede1cd8718875b540c03d843707364b8cac185ad0b6216cc99291e50cda1204a1d436d89b601821b4c061030a001403084c702fa060c4a183b7012a0c821a9c80906d21cd2033c04b0dfe019c3d087b306a502ae11280ab1d2a443488483ad1df10896758917122c60eb478940ab841e05dc11280ab06da04fc7278f871d7a0eb642a8089017b1c8405e436d80b61c0c8e186f50e361ea405e88551e0d02ae02d8f8d1d4a3c2409f80aa86a70cfc1a9836c84ff1d0c3a2872f24d24f7c0904217aa0603b43a441e58272040c70d41cb9012498caa041c18752310a0b0c2eb03961aec418882925121f8c0b081c1156a5acc0b685631445072e50c8a7114565a044eb41c194ca2974503859713b1058650889f303ca4dfc4e34151a57a29c208fc29d157d045e5fb8b17181a2db45558bcb17fe0c1c48f411396a22ca45af8a830bd659aa05bc665135901860308005042e147c290860b05c65932030c0b702ea182c10b8061016e044c002815102fe0cac08b81c10e5a1b8c1cf895f02c210dc305867d08ba14e4274911d1d5a3e5c81b90c7226a263c87441178c16085c0028061073e02dc0a8817f06560c6423f847d08f6070408981cb25260eb404291ab046a13a408f4113873e)) (q (ReplayFast.packedGroup 6 0x4e0098d8101ba33923d9c00f2992536c6b747b18026362c0728d808f4b1e946ed821d1b39161e71b858724f91e966ed8dc68f4701240238d488f331824450479780de01a42164787af265d542ce41eb8b6e16bc0f5476980de01b490047538ea6360c09d8d468ea704e40a28d4c8c73053c61e95290811186611596bc880310042fd83fd2aee18d2246d1430a1a45221dbc03b007218641db850d21710b4631c82d109190f0e1128a70872f16241cb859307860e744b6447f94ce12745204209942a5b5c51341d18b6a074410441eb88fe07aa3a8cb15093a2c2a3a7c74f0d0e1a34537474f942e1a0450d41eb83d630d2060c637047617e48fb80c10e71195e86e86571fc5030604080c08e9326f450047398c6e1ce431a474185d631f239dc00500511cbe4f58a5f10b2289a396c9c913b2271c3aa89d48e4328e451a8a1d0eaa282a2c1ca67142a29ac3aa8a26891b0b5c86a438f886e0e3c1ca848d0c9e2a6a228c67d08b5047e08f8b2a84eb17d413a421188a23aaa104c2090b06084238cc37d07064562388c4a902a915565af855516511c36211924e84071a04346868917f9050e10181430e1914ee5e3853b180d1c368368141028a3d0a385ca9909c22a32373c5670ade2d12043d45b046a1794043425983ba176412c449b893a126a372d1b9030220742cc96da8dc7589c499412d860e04b4b624061853a0182369c43109be204a367cc2f2e5e2f22361c49d2e4d057e0af8cc88d83159c40046b3893a1a7e33a849a8cdf1aa42fa8241232919ae34086710a991946328853e8ccb0dec92d4629956a2daa1e0c673078102e6927946d0171073e0268053039d148e2b385228b8b146c2f988ac8b77251c8cf45b1a7464e4c9c68ac48b5b19c45dc867919b1095e2e9829d0482095a2d3c243048a29fa2cbc245060e495a2c3d2670435042e0d9810b036115ce338869e8a770c1c29d456b8d021a2c612455f96da1d545db4555962e1d545ad45498eaa2aaa2a1c76927251506340961283a70af40e9453b860a2c4a29ccc570eaa2f3a29bc7dd2b8114ce18896de88d719f4b1a42fb857611aa17cc2f905f5148eb2a87dd09a914563ee8610897b145425e45178ade4dfa28ac6ad0b4d140640e86f7098d13d60f8961e898f4a8c35b85dd0b39130e2b3891a890f19e44e84481857e207a23ec1ab07fa06ba23dc43123e90a36a13828c80cf0c1c033880a88f31a342fa8797253911de2d985bb0c5d117606987c488b3086411190ce889308cc0f3442b889210aa228ce810a1a3aa2224c93707d510ae49b90948847161c2c280848827401c281903887ff10842fd9535292d0fae84e850121250f8607f95692bb10f66069853b0e824ed21e8c2d110e102be0578912879319e415e83d08007504453a86f50e36000c9d843bf800248fa1dbc03b0072410a1dad17f1ff211a48b643ad81c61d3a0dfc487037d0eae11481cd2b210d66125860905250a261ac828886db0db4535439780fa5ba21b6ca15060a289a07cc0f914d50da606a8cea86b30d6428184fb20f50d668a284ff20f10d2e6bb89de864b251ca09405f8bba017a175cc1b18f21d545eb42e38ce24e12153cb4b161e2c843aa8b48844b089453642a388721162144d07d228e14248a5426784ce5ce211ec23d05110a7e215842901090a2684d917f0a06462213fc439072e130a133d735212a141c849423d847a099a13ec0d51c41099e84e85092305093e97087d1119508f627d84ff212908ae2d985bb0c69089651587551431086e5af926b189d05462fd842102a24aba10bcb3113123072107cfed1ffa15247e5420da2de46342a490ea83cb17740f241eb873e0e6c31941e584860f420ebcbb3099e2e620eacecf04ca3f2a0e7c5fb081d072e0e5906301ba39ea0e5c0e101b63a3a0d1ccb3186232da0bbc39f073618da0b5c00f070a0de47064161801e33ec6c88d3d1aea385c1e2862882bf0b9442c4151aaee1022096c7ef2ae1046e0268053080d045e8b6944121d10456b6282f70486270a089c5fb046d03e6513830713d503be8a990810a0a450a076c6bb0d661ae2068d203248d02fe2f19616817713d42d99260816f4cac3eb40af857e0af45b24067a342233a02fc5d50b3900fe2708a4c804f133c2708027007e1f5c31e863b265500fe267947f004f1384267850e801b33b46718cdf19ce02ec6744005800a0034198860b0652531cb26975301610066aaf93d927ad00360028331062e0cbc1948019001a01344bb84a709520ac402f93c500ce4c040c380050662006400684a7009a12a41588329062e25dc03380cf004e0cbc30580ef243a00fc02f93c5130e08c42279583049d019e00c800506620cbc27980b300320034279800506620cbc18b832912ee182c077921d007e129c02684a90562017c9e28987046205f422781af0cbe560c2418d7300ce10540e7870a80bf136c02f9301299e061a02fc4f3016500360028331062e0cbc194801908c21b3c05b84a70952003423f84e709d2017c7fc8f0f213644d48bb914f05a20364712405f82fa061408d80af1ace06e402f8742801b001419884a9086e129c19783170d9e101c241848106e602cc305803f065e0cc40be8185089e114438c81a3001a150a05bc019000a0cbc18b86cf0662182c1d48225128e26dc26d872d0172) (ReplayFast.packedGroup 6 0x448410990ff005a3be40c480f1029506261c4837f0dbd052e06d90cf009248fa044c19f223d00b606d90cf00924484044826d2a221c6c3ac943903fe0b5c2a380991fae00b488c81472d3d050639f911e81eb001c7eb80fd1ed9001e0a581bd24b23db4003814101e9001e00380f5865643da003cf6d202e03fc0de8189222a0b84003837707360e7488c92cb094a11849cf4007a02e1da439187a9037a062488a80f50296013c04282ef2212001ca86846109060b3e42a910c800f0bbc884814b009e062488a80f5010a405c3b4872b0f160b847b680ff037a44641c18007273e118425292cb12be0b3c86742ef829606f41ed8130800f001c17790a9046a44821edc45307b6060c88f911909f644721edd01708a6118488c814b009e062488a80f5010a0b847b680ff07b61294965823512be42a48678007059f0b3c18c90fe88a7052c0278189222a03d404281bd2a1a12140de8dd908a6043a0aed017223e12bc0ae4769a7ce3db20c4cf6d0312405c07f832b21ee05040bf81831d2a44741e393e911b91d860c1911c8dbf1b7c88a475381e2419a389c0db01aa3a54388d3c51df11c2e0b98e948dfb4fcc7b646ed82f23a52373d11d0a12446236fc3f922191b467b6866da7861d1439293f28cd3038c06a911500363be21f0c37b1b610f6e1be839587ee4432078c13f1ed9026e6ec80f107b60e5404d85e12b1108e611c8235215208ec87b8145011a3db416184cd07c1199e340919886bb0d741f446619d5e3a042818eaa8877090414e843a8a2b17bc2b385152ca90e46300921d071e48641c8465b942e07ec4f646539dde0b4c767410f821e47aa31fc5cf13ba566c4f945378a6e59522b1c5670ac630da2e4c5dd0b12567412a45c1911e214c4278aa310c116fe02792b88b6f0d8c26d931a8a7317ac26143ab875608a4118961e89df19c4340960e8183303c060853918b5030662c8a2f037a16dc5c18c0f288620bc3ea8311170619e45e784ef165a315c17295990ac2030462a95d72bee314a060c3110dd214cc62e83fd018116de2ee8ac089df01cc18187ab0b9e133c62a84ef18a116ce184868d2c4516beac58ab50df9087e341821e875b1f4437c87c3096e144428783ad2475165e15e85968b3f19e4b3691a48b2f19e4b36956e8b13177435b45718ae21d845a6856f169d15c65a486e7168d15b615f8af2827b04f49f24477873e11dc66a434b8696248c51642e3860e0b8a060d24b061e0acc060451f8482147a04fc373266a110c20385b300f2027a292c687271101862f780608a4315842b397028a3f146c2f9870880eb2f8c6128b3900ea2e4a200d611100500360068400810f00340434151801a0542088c00d0221026e006809a88170034abb43ff801a55ea1fac00d07e9043e006810e87a700341e9409f801a027a1c7c00d0b910e06006866c86df17742ed8ac886b7299c19cccb117da1d5461642e9ac623342166cad302d90aae51089e5141e1e0c52542798bd6594210fc51b0ace074a102ca0714de0b9450d41ed8d021a820f5c681242907a6093871083a3138c968416b8bea165a096c5f5025905861ff8636829b09e40e8411987360e3a058c0e11a1502ae32282cc81471a1c174405d8ba22a3a02ac6810ad900beb0c859f11ad004e017835a801f177431f4007843e001a006c05d03060034009806f023201ac25584db014602ac27880510ed20dbca5d85c10b6e4b0c279879700a605ac027805500da003c1a6851f030a05f4102978108161e8c14a40ab9c220032051c4610ed2014c0b5804f00aa01346ae8d1f1c1e0d4c6a0403b89b61e5a009c76900a60144027865b0cce147c2908cc70ae21ebc4b7896512ce1594a738e22801b060c00694c70026061419881ea80270ca4006c00d0076028c007834d0cb616dc2df86670a3e16bc058863325d606140be8013029a5e9420587a5125e0464055816b0f46203438587531ac902ae32d8661199602aa0a6c32d007502c632d85b71b9a1baa006c03b06721ec4290851f0b12182c051800f069a194c0c2817d294e04640b0839f283a4804117800d2ef6359419085051a6d00363d287b1001e1ecc00687130ee202c43e286d11b9e0aac6f040b1801e362c6938d8302821b4201dc0b1030a004c007803b0a3e365471a8d410f0e0e140a681e91b86012402c40b1814602c42df86672f0e5d0c11a92eb030a16dc32d86df1c625d4cbaa870a816338c470e85051b29028e0c180a3066202c405194c7030a07ae6ca8deb1b5a35043768cfe81630ca4051c1830a3e14940f683810232028c1968185002605f4a5184dd001e0d3432d85b70cce19a4330851f0b5e194c3d2840b016218cc0f583fd112902c637584db0e7605f40c2816b0932003c26b87a301622e245cc8bb319fa0f14a5647a39a4a1d4e3fd832119e1028e0c2801302fa528c0b5851f0f0e07a4a5d889d01450e0608c94a3001e00ec32d86670cd2198428f85210ca60e7c2c492012a3607ac1098235045e01543a987a3030a05f444a83fd07021bfc93487b3247e5dea3d9c7b300190c9e19384cf09a625123fdc00f00761fea1c0c00f06f20e04702480d9c5e36446e98e0b199e34f2102c65b0cce198428f865304091fee3e2923e8fbb136c21647c5827e05146974787801e0d3428f8786814736546a080a31af1))) (q (q (ReplayFast.packedGroup 6 0x405c0228f6d0a1a4454a8a872324e20ff46cc4059a86a4ed200bc17d0069005600a9119002e3be402c9017033e447c0de850320cd016600b8ef900e244540de906700b23a5406d8015223201ec7eb813902060fe4886854f29f901c600a9119037a143483340598112005488c81bd20ce01c400b8ef900b21cd43d6809b07f20b3c884405980f601647eb408980f63f5c00a9119002e119c77c40718a1a445200ac1bd20ce005488a807b1fae04e4038874501c606e2038c725002e3be40de9067002a4454282911f033e022480b4015837a419c03d8fd70272005c77c80150036054c7b690f7013243fc4a7807081333db400b8ef90352447c1fc80171df201ec7eb80151bb24434237880904161cdc161875b215208a40f781e7039a433c22c81c305a6080404c853507e901ee7b680171df2069488f81bd20ce01ec07a8503223103d60de9067002a053c334407b80f606f49e1906680f706f483380171df2065c18f9016802f005c80b80f51fae066c88f81bd20ce05f403d40f5837a419c06a86d0811b153c404405990123db2016c13904f9005e7b681bd20ce04fc13e401580b20054b24802c802b005488c8017202e06340d09067008b140c88f4015802e405c3768015005a0cdc2418fd700b204ec0224059802e05d480b4045802a0cdc2418461002e405c83380db024a067470a8ef8806b142488e4017802a00b400b9067028a00d474a8045223e01641fc850522290226a8a8f6c80b3419c04583691df1011602280351d2a005c833801504260fe40d291151fae0f84aac4045802e419c01681451df209f48334035830a00d400b801520ce0fdc0b09114806b005c833911f030a01ea00bc02d000e03d47eb80351df2064c0c890ff07a21cc439e808901ea055c00b8760806b00b40038fd702760b840bf8e95006a447c0ca86d708b900d60038fd70ec212bc1ec4015802a419c044802d221a00548338045202e001c7eb813b006a447c046805922390236045873e806b00b4886801520ce011480b80071fae040c01a87350e3a064c77c80d32769016600a818320cd00d60038fd702760f4409090ff08de065488f4015842600b488680151d2a0164025815d01b600d45914059802a3a5406d8035008a00b40a29017221a084c88e80591df254e49da871b27fe08e48904059802a3a5406d8045202e022c0168145221a01647eb873f1ca6447c0d490fe80b306940a34015802a1c440c2910d01aa058488a809b22120de401681450096084c6f64045808a00b4170910d00b23f5c09d808d1fae05cc0c5818d031e3a5477c86d7223e11bc45f404580b244340bd8e950282419c022815d86fa0de488c844f2211050674a8fd7005a0b840a0911f0342052e36b94d71ed9050606d8fd708de04940ce8ef92a6e1c6c3998a731ed904960168fd705c21b5c7124059800e00b417086da802b00b41708015000e016436d901680b3001c833802d05c2016404bc3211ed90166003906701aa1dbc77c4015802a447402c9067028e00b41709067011a405c04b8ef903520cf204bc0d51fae1c5c37e408da0ce3f5c01682e100fe020c373808d223e067c0d08ef90dae0354b4a8e24811b419c03dc4ff223901660168fd70276443417080591df201ec80b818d031e1b5c88f846f024a1cd438e95370e1501ee02c8ef91fae005488e83b9221a00b4081807b032a43fc1e8873124d2557c044c17f1d2901ee77c808d005a3f5c09d814080b300b47eb813b002a44741dc910d05c2064c0c8818b223e1b5c80b846f02060494398873d09fa445400b8e9501364424a028f6c802f405c045815c802b4434025802d0426005c74a803500b2419c0038fd70276005488a826906f647c437a80450e6a49c480b959702063be41e8819121fd0056016805920ce001c7eb813b002e3a541dc910d07ae44241bc833f008a405c081807b01a63be40c9911f08de0052022c02d000e3f5c09d82e10426062c0c68ef90dae034ca08804480b3005c74a803507724434025802d0426051406d8089222a0f5c884837900b23db2044d10d00960dec1b29423202e49c4a9b850501123be200bc3b9221a00b41ef83e3222a442400b809720cd005e886833f005a001c7eb813b00f609ec0c9818b223e005c80b4097828a038c03dc2130b3500b687b81bd20ce025c88a80e3047600b40a5807b010601fc44590cf0092084c0b0817b07aa405a0b0c50b2239025e87b8233047600b404d85272212052c0de9067224201ec041807f1116433c04b842d07720584886833f263254220b0d0f7005a026c04181bd20ce025c690911d07ee051e27f911e812f08cc11d9109029642a401c807b010601fc44590cf0092448410992af012e1c4c9e290171df24ed438d879d0e06542409c8147221a3f5c61e91188137503c2fd809a829744841c4838506fe4454884910d281e0d1c0b0402da1ee06f48338233215200e403d808300fe222c86780490476448474a802d0ea6052c88f81a91df2061c1c4837f072a44520c3c0db0426300a0a5d0f7037a419c11d91210a0644640a58385221206242278186831300b40de90671d2a036c0cc86d11fad052e10990f700f6020c03f888b219e012411990a9007206f48338e9501b61d4c91f402d837a419c74a8233215200e403d808300fe222c86781c50476) (ReplayFast.packedGroup 6 0x10c49e78b9880cb1ab418884f70a66007453395ff0cfe1974afb96c7180a2f845fd8b690ce2127428d82bd279e2fb426784df08620eb4326405d80ba0c4427b8533003a299caff867f0cba193cafb96c7279e0194338807518462f1c6168ab909be10c49ac84cf00fd01d6533867100ea025c5b48a9303ae0afc0b1830315fd025e33882bd05ca2fb45f08aa7099e137c218807f9026162203ac5a714ce19c44b185dd0b1220c441787d50d46126424e8b37191602c49d280c080cb0c4427b853314ce57dc5ab8c47180a057c5d9405d862213dc29993732bfe197432795f72d8e0334032833b2c1a06c4085835700b901960668074803b0c4427b95f72d8e0074066806500eb256403f81bd0215019627b83112d8e57dc9b98033019a00a4aff865d0c9e14cc19d810b00bb1134af9883908b500ce066922d2c860a1419d808102150076b6384f7062257fc32e864f2bee00742e98033053a01740b680f10a6e312c03a816d053a17bc03280610ac2158c208841501aa306203ac4cb099e4d24617405d8066007427b83112bfe193cafb96c700ba025c64c807517c9025e14e80e3191a12245f1405d803a00cc14e96c7005213dc18893732bfe19fc32795f70a66017404b80e301ca122494e8ca70fde47f441a84cb2745039627b96c7062257dcaff864f01c619749e78bee81c70a742f785d30ce2130c48d85890ac215bc41888290fc646ecb5a8615253a2f542088bf501ab0d7c0e0409789ee14cc18895f726e657fc33f96c700520074019805d0cba5bec03a93cf17e101d601996c700520c44afb84f7060601d4af580e280bb0a7426f805d012e0c0c8a390fd093a0cec8e28ccd03f6035204bcbff181212742b391170b76460202ec29d048217bc26f805d0862174c267835500ca20c441487630ece48a48dd834904ae12dc25a929d011654e40ac85a5074a226413984870de500ce00e85d32d8e13dc18893732bfe19fc32e95f70a6600cc0728b2716722c545a7858b012e20c441486c70fc646ec07e87e90ac215c40ab924f2d56044c59740e58ba6039459a81231621039633880f5093a1d4458e810f057e4dacb30816280672ca458b8b3b16a22d6c356812516050076b6383112bfe57dc00e803301ca2a0a092c79b279e10c45a040e5ad8e0c44afb85cf01ca2d3c59a8123893a2bf4090d44325fe1a7a072c3112bfe19fc32e96c701ca2a0207ec5eb0a962004308836701fa2cba089c38b167d03962f585cf0ace19c407a84a3093a128445a88b7021e217c9e586bd03ee20c447287e301ca1842087c4cb099e4d2459940f58ace5c9c2b984cb099e20749a486f72ade2be2019c029162e2c4458a875101ea5c9a00ec3112bee007455280331551025eab7809680675b1c18895f72bfe19740788033155503f620881c08067159c2f780290b9e19c407a885f2cea1b84b93804904c607d441782a1093a128401987d511e6231caeb40f58cba193c26584cf09a64d249d28bd081e305b45df8bcb1792159c24e85cf2e4e060426593491781007618895ff0cfe57dc00e80f102da159cb2a81fb0d8e208c55e85cf10be15cc283851481e30074b63802909ee0c44aff865d2bee091418182bf00ea06f49e782890996038c2e786712cf9038e6478ca9093a137c8a34075857e0c0c12285ef2cbe159cb2a81fb02ae50f43f8811d0df658240da401dad8e0c44aff865d2bee4f3c95d8aed0b9e022403a867900e605b461786cf099e20bc00e40d5a09e436c28190d88163171463f8acb0a462f6a04dc4df25a9026626b889e81132edc03dc08900f62e6a044c089177202645808a030136077a04cc0b101122ee404c8a0281632df40448bb90136280c1888b6b060613dc8a9408996fa133c54a80892745026e5be8097812e2eda04cc4df2d8e2e4a04bca030132025c37481bd0622299c04d8b0109ee46c204dc07b1736133c1aa882923764a745b5409980f62e6c267809717721bac2708099171610841d4809b160200f4183812d0b32232c3258826813701ec5cd8bb909c21884159830d2d6e4d94b0f89a703e2154c1b385511759026603d8b9b1772025c1d185db071605ac5c996b71601025e0ab807b1736133c04b8a670dd22ee427087cb106e2daa04bc07b1736133c30583550dd620a491491bb096e0be45c983012a7d0226314882880f7465c501407189ae47ea02dc223044e184a023c48d21010116087848526ad010620686b68007011c06c8002806b00d477f832b1dc200d477f80511dde013c767831506523c0c0588006806b01440278ecf0ca6010402280351d790116011806d29320112020cebd0082008c03682c3008b079c7744041809e3b3c022805b0e52010202dc0531e123c2c1bd8051009e194c4238ecf1dde086409d805b23e2107420b890b022623c2022c04f1d9e014c78484691e1a1184035952880830fc475e4035a73a048a00bc21905a60cd200ac04925e5001e00380150656419a003c01520ce001c7eb83190295005600a8035202e34b402040159eda011474a80db01e201c477c83fd07f2447c88680151fae03f42378e1a802b005401a9017002e53cc88c4071808a3a540788e14808b00d40bc9016806b03c404b80e301b6035488a8e951df2026c1fc91091eda4f1488683b92809005e00b81850069005e74a80db002e)) (q (ReplayFast.packedGroup 6 0x1a0c2b286a1041e1f9c876813b002d000e976806b00da01a403784ed2a55000601480150002000c08d84dd10fe26a44d881bd2ce2057c49a815712fe133c3e588371215000e00a80290002046c26e89b1060221fc1868935118a11e44854001824a013402780350016000400180231f723fc469d807724e21d0c0d381b88047002c0008003024a013401a806b00a6013c0378023005a15ec18688b909564c1a016c05300a2013402788530f320c742f3885c804734ec67088e88007014c028804d037a0c8c3cc88528003002c092802902361374026803500d601a4029805100da01bc011800121c24394001952b037a068482c802d2021000e06c837b1b8217bc18086a92b8e20fc41d87670d8e000c00382610c1e183440787f90686023c05e836a80070c0414c832304e2416412380368003008c092804d006a014c028804f04ca001c191831d0002423c84985e720e60dec10c813b00050006092804d006a014c0218d3b027206e41b48743000250440f982d3247e44ac1bd912e80470494026803500a60144021804f1fe23f2c7f681d501b20dec0038323063a3ee47ef86dd04320efc1b4400b81e6008c0928029009a0054034805100da002c46840f380460134092801500d2014403680f30017002c15c800681e717b40118125009a00d40278853037a22bcb38815711560c1440a8fe32102092401bc13906d100a600a812500a60134203803709e200a4029804f0c0a13dc0b5886910c610548b38ff108d245ca01bc11b09ee21fa011c053009a1c0200ac125025605ec00a8023077200dc94891c109ba13ac27b814d10d100de02680532d7a03cc1d9814b006e250445785f510c215ec0ad8924806f013402996bd01e6046c26e806b00d201b403780372a5626e42bd92d512e900de18383051155008e00a812b0046014c02692452d7a257407988b3060e2482011c12b024a470492284f710c50056092812b02f6008c0b081470c1601ac02980510086013402780351fc6450c86e913b01b20dec20f8f7f0f7600dc09b80150e06455410c971b224d051e948806b00de051c4b08983095612748a44147a5be01440c0814702fe19c44cf88c926ba24420c0c053009a171cb5e417fa382137494892df028e014486e92c511f222e40fd8966804705ec353812b024a014c028804d00464914b5e895d07420ecc07985db131623444dc86712e5200d46f990dd104a20c2011c12b024a450c029913b009a00d406c805121ba013c7f1817b0c16010c011806d02fe517c7bf8037026e0604332821503ce42d20c0c0532276013c7f1837b009a00d406c852d22a6060438d93b5204e134c435914f097e25ec56688da8303013cb608fe282ff014c89d837b009a00d406c805121ba013c7f19217216a08541f68f7e82f704ac092804d00a6046cb5e80f3119a05fc0bd89c109ee22220bfc04d00a65af41d989850d5603cc46683a1248a255c08d84dd006a01ac0348051009e01b40378fe3228637cc86e913b01b209bc135837b1146363c2ef8e9f0e120f1c3e884b508620d4c7bf417b860e24ea0bac2410b8904ae0268053024a17ec18b812a82e7190c21886c9240603020b5c053009a08da0a6c88510c64b5443741258236053409284f711090586029804d1091049609286ea82bf06f40b39670824b0534092811b09ba1ba44dc8053009a4914b5e89510766260c9018c2b10d61b1418085f502b223220a6c1250236053437586d50ce21374029804d09d613c420483a9064e057cb3a88330df24b7c0b089490d8603020b0c415051e5a8c4b3415f929a25fc96a896a829b049408d831b248a05320aec92911fe55ac45d414d82b21ba40a681590dd217020acc051009a58ea0a6c67109ba013402781bd0356055c0b3832702b205344a0866712510566338895d0cce25120a6c04f009a06f40d58167064e055c33884dd0bb64b5c41492292376053417182ff1239053646892131175049608d89b5029a01ac0348051009e01b403789a90dd64b7c36c86d51a36268c092856721c63fbc8a082d71229053649d86e913821d5448a414b931624a418388ba828f014402685fd052d050615e812c824b014c0268415046e255a091c87f248a218a089c06b00d201b403788852a561d5442e410f835a21a2085d21d09f103f696686ba818f1a4424f4045a5a629a200dd383073e487411786990c02578c21b9691029e021400d84072b4a031c3f0401b886e5a440a793830d321804af1839f243a08bc042842700364e042e1867d0836011207ac3f5050e0532078c6630caa4e0c90e86012ba211341d485e5081e0e3c143839081372c7458f809b1635039624e84df08621a7c6f386b481c74b8435583a3048247e206ac49d09be4b8426687cd24521f043eb85a9277d02c6338858923262a7204bd6d10d71021e15e856c80cb0ea4032407f8cea19cc5d34075809a014c08d95f30f2d01969278087234d01763498033899e1b4a00ec4f70a660074032935906225b1cafb937300ba00cc53395ff0cfe197432780970d4e19c403a816d18462dec28d849d05ca01fcbbc896280eb4f3c03a4065803a13dc2998065178d025e27b831126e60cccb6395f700ba00cc00e95ff0cfe14cc5ab8c47249a301466482450be607ec94e925d0f2604743b39609036501fe3ea92750d3e) (q (ReplayFast.packedGroup 6 0x2f608080ff097501ee33c867100f502ae374924a8137026c05e8b1e81372bd40558b1d164e127434284ad165201ac04d856101a2493c59040d1899e137c21892b3103e20cc15d83ac817b2c9c57a80ab163a12745948b070d3e277c40e86f7232646bc58d40b7899e03b2055c0ab1651027e2ff86af0d3213c41b9801b0fc2110c078809e815702ac59285cf164e19c421b80b7163e133c35e8831105e20a436387d5088e124c595801d09e202f43f083b0817b1a5c00e84f10fc20b3205bc0b72c722c6a05bcb2701562c942698415051e2462055c0ab2cf62caa055cb270ce21a040558b1f09c202b421780bd164202dc41e92030faa0abc58d40bd95ea2c9c0558b1f09c21184959882f10521f5422392472baa1584acc8b06816f5884aad40ab887e4f3c4ef40a593ea1d544f9408fad2e2fa2042c23b02c901de6698cb109be325a027c371009d01d612185c880df19e4377401b86e6006a036c685006501ae26786710dc901a60ab824507910006000870c80b70004211405380020a7a028c00102dd013e0008168809b000405240438002225a01dc001088100de00082b0806b0004449402d80021252014c0010889008e0008084803f007c506953f06020c3c01a401f8046285c33885cf0d4e215c42d86050d7a20c4016801f0052284c4ee941b0d2a0c0421d89c6806b18fc504402d942e19c42e786bd10661be44149229105e1f543e0868509ba13ac50791b9093a00cc3ff84b70ace15dc28886a302120e943ae80aa8053285c353885710b6181400f81e31425008e267802309d6283a011c4d3099e282c96e8a0e803f19c42e786bd105e1f5441887e30d8e146c2f5856710be5c9c34195c12bae007c02d861102920e84ac287fd0eae09740e381fc803f17ac2b3827928ee1842005c5ed05d9000e267883b075e1bdc0764001803e002c00092ed09da21a2000c003003e002c4b7868112e219c435f800108220134027896109c2133c056866b265e46644b5851302ae06dc01684f90356491418081728017008c0148023136a000c345801f0016260c056867900f500a697684ed1109008e00184e30d16007c03580012a521afc034805300a201b4037849d006a4bb427683fb0052008c21693230dd6164c2ad90e710ed008e97684ed0002108401180030d7e044a014c0030002104428780290fae17b422386c910fe010c4304035893a000c271868b0002104401a850f00521f643eb85a10bea17b41d784470ffe1b2445d897f0602056201ac035093a000c271801f00d60004a9486bf00d201b40378327248a1bac4bf8e2703a24ea41fd806512f100d600084cf064e108424e800309c6007c03580012a521afc37589a91c4e07449d483fb00ca265a010c4e1016e143a00fc01f0076000a00fc01f25da007c001804d009e00840de81ad2b6a055c180830d02ba13842678ab68043014c027801f091e12640018001082201a4028804d00de00d4010842d0752487420785e910ee1a243a680288043000c01a8053009e007c247849900021044028921d248a0c9c28791ad004100d6270886e8043000c0008411248e25eca568948803f008400f8037006a58e427981708087000c180830702b2214a01ac4f3006a222201bc4f3006d00ee48a893b0eaa26d201bc4dd0006222401a83b9287e1d34091866b110900d626e800300a2218c273921d10de034443b402d809a013c0874029a36e1b12011c93b09a6248200bc68b2679000e00b80010052000c011879712ba073c26683b31315008e001801700461e244c5402380524b72001c00100061084011400380a600a402685bd12a6005c4dc800300020144027879712ba18b430f8627005a073c14889a5076623444c585f301aa25d42df973109325e54986899b0a7a113c7e494ef1eb900b602980510c4e5a2a014c01713721374000841100d601a4029804f00da01bc01189c10ce249144ae92d909a620cc37c850f093212744ba957f2a55008e00b86eb0005005e0018053009a4b7c374807510920074278887710fe21a444488850e9a1b0a00ac5dd0241002e4c1843112dd000e00180010016014c0268849084200749498863111221a41c5886e80170054005801d1111002e949800b003a21a2005c001002e118403595290015005e230800100d654a42678053009e008c7f68ff318ea127400b4023899e008c237846923064b7c357805300a201b4037860509d60c9c4bd924521ce01942c6402380a645a427d849d22de005e27589828017014c02783b48007000c4c589c1099e002c035802312ea005c4dc891d11d65c6cb2940238002000c4c589c10016008c267805322da013c7fc8e2d0822137c2349189295a25741fd80648047133c035806f1372008c4ba84ab16f1008e036806f002e164c2c7861d0f4d005e02980510aba045c4d2400b91d60004034806f0fba270433c800b0006262c00b80010822136c235895d069a34c496c4017938219e42b089b909b6257496c882f0faa566448e401580760002005c003131627042678001082201ac0298051009a01b44cd85d5266e20c43f1800b12ba49144d8958d134a18041cb855a801727044c584cf13364cdc4149229105e1f5441887b70a32212c02680350822014c028804f00da01bc1d1957923e64b841a780d312ea48744dc89a50b1e) (ReplayFast.packedGroup 6 0x6649df41d5a5464bfc091419587ce20ec9dc92512345034e0078a9500b22a040698829088e007c911801d15dd034eab78aec801f07541ba81950bda02240eb800f01a6026a0ebcc092cd6312a0cac1d506ea174c66c8b5d189a566c04440d38d5209042f7829d0ba6469433c959f10624c9c2e487630ece1f8c320868903b6095c13a84d50c2a0654aaf80d3070d0756305801d0389074e0e98c9b184a3264044890117c501c6275807083a7007452141d1875e1bdc05b41cf8182282c35989f6838f1bdc8d289d2838b016453341ad806e0cf20cfc2ab13f60b94527419d89a6133c5e84181829646920a9c49d00b211fa071c5df01c504a615d91a50b3e20bca778180817b19e433b8b76815b2ef450e80ad232e3042056c0ad018202f460e8c1b02a6304c33b9484815b287460c8153182602f460e8c1b09e604a460886770d1a133c056851d085e067a094d1ab2cb6132c094415382a630620b8c4e1099e15320a9cb7118362abc8d2882f0eee1f5409295990d3e07642b0849d2a2e03042908c16819719f40c640bd803a2872030cc4d189202f45e6403ba56213740a9823d08561384265841114e227642e7835500c2061441489f1140e28b40658243079212c4ab98a6502364874103803a82a74a4c5298a51020b27ec5108901141d02f65c08c4f0b9e182c33c80bd0996136c08284d72cea30746198831105e06741d187b70faa0f2c34f95a1069a12642288c3a817b0b9415d81ad189e02f424c869f103a1bdcab740bd989e173c34382e50cf2115c1a680bd183a0d8c0b88c3a817b313c33c97212bda115c1a68c4f0b9e1a1c33c893f2e420494418882f10520a0c11087b70faa48a42b7869f187619f41518c3307461344abc80bd0832542a011c39f02a6008a0e1c1bd038313cc11e41b7813627c44ee89db120227ba0d6cc4f157e167c5c0401f835a007c55341ad835a01aa00fc06b2cf6007a035c1b71542135c0db8aa100d646ac54f41b7938e2ab42708aab099e01ac54f8437155613cc08d8aa5248e20ec90186f7153a4cdc06c859c80d72ab40db806b154106de8cb89c680d72aac26797170cf22a1a00fcaab00d6007c553406b80d657ac550406b953e137c0db806b153906de55592d5155101ae54f8aa9155601ac2b09238836b182c37541ad803e2aaa00cceaf00323c420d4ca5114a628840a48a0e834f2f9c26f8bf2834303342bd419f823605b20cec92d1839066e28c83c083331efc3e083af107a1ffc2d08250832f13940c941758bbe05d209dd37f011d041e0fd816c81af45248a985032101031e2f9824504b61a9c50a820910f221f450082bf03f61a4433c880b24ba1cbc24487930f2204ec11187670d8e4d9c13b92a7018e041c06b846d06fe4b920cac2410ec60eec12b40a18bea09040ee85d90a321aa415d868d06121b3441f883d10864a2445687fd24f2175c298937f233a0d1416f8435070a0d443cf80a103f21c1a0c9c305253646843ed41918d52111c9aa874a82f705ec559418f8bda1004308418d8faa1ddcacc95b90249053641f85d32889027e02c86710b9e027c529818d0d7a20cc37c814d147210541478a652cb6291cb5096a2831b05342698a38829b22345038a2d2ade4c8c396831314b9027e04f814d00b2283c3aa8a20829b17b43a780590ce2173c269872125ba13740c6409f80b219c42e786bd1052111cb2784dd25da2884a458a0e80b328a4536807b0b9e027c35e8829088e0164537948b142d027e536860b099e134c5278a35145210e499f8157029901665368059099e063a02cc19108c2182c536807b0b9e1af441491bb10621b1c3b38a290d4e5b2ca9f89ed013e1c54180824514c2285cab9865b018e4a9c17f827104ee0dfc1a182a100b10646536807b1486173c35e8829245257ac52792e1146a27543028a290d5e220c0328089062629620c7d5eb149d0636a41822483175c1466b41718ade05c20c4c3e70efe14920a6ca67011227542e7814c830f1d5404741838c8e19240174181a4f20b720bfd2e109be1f220bdc755154104a628e816c80a316e4b4140438252182402882930906122c1268042811f2fdc0bd808f17f105ee00e8a10811f2f0c0bd8bd3011e19e45b3417b942246bc5f484e1099e167455193a3161e051c4148bdd088e598c9238bf4811f284496c8829088e48a48cb8be9011e5214270842f17ba491c279811b17e905ce06e82a882b7056c27193c082e3512c987416f905e20f4996416b973e2fcc1728cb482d35d6cbb28c7c82c32d745a18b31167a4b545af415f8952129c01a415d995a29aa0adcb4309be2cf20acc28b29e1053612183c8829720bc3ea883309be1a1424e869f075904e6279813882930c1415f868d0b5d051e3458431265620a435d85950b324c4a09cc373003655fa09bc0050479044e38c915f06f245a2024c04b00924382053c0a7022504ae2c3821a803f007400f40f3810603ca092c675092d048e33988208237006ca3741178d5a074a088c11103dd0156342805482270d2c504830713b9043e4ce9152821b0b4432b410985d23332053c0a70695040608691d281e70d840f3958281e3152455e40ed8d020c1c2a1961281b3179433e8363291a493c26d946524860e742c840d587ae504a069d2690fe5034650381dd13b102861d283a70141))))) (q (q (q (ReplayFast.packedGroup 6 0x5c00d8037008a19c4b908833001613b4279802709ba0a6401c8645057a0afc5ca8b9f093a133c1d640398ce213cc03a82432e4213b402680250072322401d8ca2809b19c45ca806d173d00e6338972110621d8c01c81d910661be441787d50fc613b427984dd03b601344b98c85099e5c248d380c100aa105423988170aee2b5a026c82f0faa19c42768685093a00cc0b586a2808b002c00b8a6719ae19c45758bb50b1213cc2768c97196200ee267814a806f002c00d803b09e6002c00b8a67008a13b4026803714ce0d6c99d8be0809b133c19c404580161374015403b8016005c00d804d09e617b426e803b0b9e55b4022403b8076018e0788aec807717b40eb829909ba17b401d86c5107e1f8c031856f2d6a01bc056924f187101be14c85ed00761b1441f87e300c6159c2b785d32d6a1d8c3aa824304aa0764084874117ee1794328404d89ba0a642b084f3009a018e031964f107e20f43f187d50992174c567830b152d018e57680e703a501362f685cf12360116044806f03a500ee346868b17c900de26e81491846051c2768c2c805730145748193188d009633b8024804f173c2e98af08037006c0e2402583ba01d200dc0170016137414c872d0b061d3c1e185d3013e006c33886b7095a05c4267810b1436281c102814b03e204a200dc0630b9e14e4ab68a64802f0cc4949829906620c5c8fb801d004e1afc006800b0652006c0158025002d00ae500853913fd0096342849d0d7e003433880250d4644c440e873b038d00963a482e50a72284a00dc6bf001a19c48fb86af09ba0cbc14c929101560adc8e284eb005604340cf92270266074401289b3103a033c1ff801b039e0b9496289f88057283450789c713e6133c0c04027803a009c15981c4804f0074198831723ee0a644f68a1714c21224514401b9dfe41cc86a901f224e0274136978a80170cc418b93730015005e5208539147d002e18b83310036005c00582b3029a006697689388017005c00d800b06620c5c1978873244e4d5c098823d0856035c226818507720ea41ee96ab1272029c12d86091c66102c00c400b802e006c1988329062e0cbc14c802b021e286450a8a1b141a009c2e7868b0126002a015c93902ba0114256809e804f286450d88a71419005e1978317005606bc0ab81b300360cc41948027056605f405984c50bf60fe4210862b0c4a005c8e280f50cb2155a00bd68b021a005c01b8e37016220a401d820d02b606fc3de9647034d00ee6008bdf2d3a2faa01bcfe329ae3dfa00bc1d306ea302c07d801717dd009e01b832f062e00ac0d781b300360cc40be80b30736009c2554037865e0c5c01581af066200da015c01b06620cbc0158357006f05f411e402b86620c5c19781b1005604d40a7823d030a009c198832f085618ac159831701ae0ca41fc83750cc24bc48c880db23d2140c3a391311f2645a453d918480570cbc18b81b1003600dc097802b15ee0cbc18b81b1007603344a3403b80360cc41948317065e261c17a84ab042608c411e842b030a0354330865f022500de198832f006a17ec21284770855009e06689b6803702d41988329062e0cbc00d8027006e001401f91530076129c0d680f8807712a401bc02706620cbc11e842b006e136c226403786620cbc215803b023200da01dc331065e0c5c06b842b047a009c00d80b5065203ac026817d01f200ec8c881c481d726dc013c01b06620c5c19782b302be029c06b401b86620c5c197801b02fa06bc0938027006a04640af842a804f0cbc18b801b02fa06bc09381b10662136c06680eb128e0c9415c82f5085603bc1188499000a113c1ba812b0a76560c02f81210de1006e1978331047a001424c80b502be299c059841101ee540c00d8ca501b20ce40c5802703aa32fa07dc0fb1966133463c403f807e29aa0a6c0a722a500360068a70824727d451184911391039e2f6814d05cd0116522800d09c629c2006c1230d8e003453480e713de28640a8804526660c6ca0d404582461f8c0068a6901ce27bc2f784eb09e229b45288a4502a6296c2e6856f008a184a0a9c00d14d229b409187e301ce27bc0a9856109aa275a0a9c00d14d20ef49278a3682a3298cb2a8a6c824728ac3c980e713de4a7450c40e7ad96039c51b800d14d2291453683bd2bd62942073c0e72d962912073c0e714a2048c32e96e08247039c26c8a5081cf28ac50282bd08621aac2308607001a29a43578a6d02a61a14201806514b500360fa8a4514321a4c51582bf2bd6294421886ab14da12740cd8a630a36003452d86730e96206c091400d833605444f780e70bf21abc2f086e925160acc187800d2cb9066e0a8838d13dd05460fa8a4514321a4c51582bf2bd6294421880e709ba1aac35786e914da12740fb8a5b0a3219cc0cd864d146e1f0c2f183a908e20d9c0a841f78dd217840fb85452c7d07de3748a2b14320c0c12d95eb03ea29145288a6307ca17cc0fb8317238a43720fbd2af251e28dc2b092e10f9e1a3a0fac4f101cf29b4073849d03e9039eaf58a5128ba28145368a190d3e206c17286750d56291426f843101ca51f40738e1e83eb517452241f39576065404441e789ae09fa05bc7d3106a02da05ac3b30169044e0be814303620fe402481132c0a4bc4839904905e23d2a0f1c5f308c5077e0a593928333) (ReplayFast.packedGroup 6 0xaa067d2af0055031e2be802a817b161401540b58b0200aa059c627005502c630d802a815717ec01540a98bc200aa04fc60b0859025e213802a8127109401540918dd200aa03fc429005501de31a802a80eb18cc015406f8c6200aa036c637005501ae33a86711605019e26786ca80af2d2c0ee8b0480ab19040c1404d8cfa16da01fc67100fd0036112800c804708ec011403d85ca039201cc14515cd00ae01f802b2d8e00f2015c03d007e00e40158a670dd619c4026806b135626bc5da8c07099e019cacc869f094631249b08097106220bc00487b70eee001c02a8aeb058a04940488253079e015a035c02b086e00e403584cf272501ae4148447007213849238ca500d313cc08d4067805619c401c881d0faa1bdc959919300ae13840b7404d94ce1a049b48c06807f00f401c84ad009a00fc21b84dd0236297c34b802b268e27ac0638a26809b00ac01c81d11076133c01e804d14d60db4365404d944e00ac01c80b70fde54fc1878a15253a27aa01ec04d1482289c0158039099e137c2188a670d0a4b54519803d14ae120450a40558056015402f404d803a0132032c4cf03bd015e63b803d197d013601c802b0d4e013464b843100ae31dc01e8cbf0a3219dc9598829176a51f4603405780720e2c015404d807212b403b802b099e015cb8b804d24062f8441b8c22809b00e401584cf00ae5c5c060803d172201346114057807212b403b802b0cf219dc02b863b007200ac267863d265620a4bb5403980ca57ac01c40658b06465c01cc03906b5006626e801880af2e2401e8ba280ab00f4561404d8056017c33c8057009a015202bc6b700550156015805f057a19e402a81e500ae32fc00e8a5680af090c417877710621d8c15e867903ba0c4c12c82cb2e16015c26093e680ab2bac00e89d2809b00ac33c86bf0c46023c035802b0cf2188c4848312807b469c927823506c617941d484db01b248ac1f793210c02073433183d2805729a40158301188e00f4188830d19ae2d5c23c8c048057299c015953f031500f601e8a692d86007466b40458afe03ca01ed19714d100ae01e8cd7192a138c015403d803a29a201dc15703cd00e600e8a4c806f1a0434581d2806b1ba494840319776157c5bf402781be0f143fa401b80120cf200bc4052d79004e6628af103ba2eea005ca2d140e276433c81e48013005c00d801300120acc00584dd004e2d6c0a08088804f0acc26e802715020c1c0f940278566137455181931629005e009868100360024159801700161374013829500ce06da013c0130036002415980170016009c2aa868104be157a013c681004e00c412f803d01da176c02f84cf15164c8c54640318ce213cc53b948509da29e2013c67109ba1624414844723764ee42798aa30ce21d54276802596165214610401b8026002400584dd0566026c2fa802509e6006a012c9c9145258cc515401b8566026c2fa84dd0ad61b1441e87d50036312c5bf8c27093a1a7c5e5401b8566026c2fa84dd0ad61b1441d86f7003602f4263401ba8ca5dac056401380360024159801700160a642d68013098e20c43b18027006a00944ec8aef15a22a6434282bd006613b456a40258532005c00482b30036004c2d684c710621d8c01a8829237600c494e8b6f0532005c00482b30036004c2d684c710621d8c01a802700160af40128cc314ba3224342803309da328a01acabf170230ecad1809a804f005c00d80130b5a002c14c802709e628b2013c027006a01d427980d0806b13cc52e4031960a2a140128b4a8027006c00482b3002e002c14c85ad002628b46268abf01361624120882f0b921f540ec84f3185246e42b095168027002400d80170b5a0adc159833106520c5c19782990026057cb10803100ea0764a8b862b00b6011c0f480a680632a1457284891559009e27989d88027002400d82b3002e002c00989d9052a27c427c81e70bba01a2009c00b002e002400d85ad0bc20ad415984dd066213b42fd946502d2058404b8031004e069401a945f0c5e5af40099548806b17ec15a862b07ee545c235822902225a2c6e28c00804f51942d8882f0b5a137415984ed02c2025c1b786a706620ca40138411084a03f401a849902a9009e2fd85e128be009c3174031a8ca13b40b485b1105e16b404b86a707e6479ca2f80278ac230044ca8c0b03c62f9a00dc0170016003466c801b093a009a00dc01700120acc006800b06620c5c018801b025637ca018c00d004f13cc64e401b89da005c66c8685189e2eec15e8675196e10c4981811718fa1584b474009802e002c26e8331065e0a6400d8037008a009c66c8c4f17761ab415e84f309da327465b8685093a0ef4218821f080631f46688cc5075218040048d9700c9002662786ad17760af42188685093a100c66283bd18fa17945788009006210449844031a89e185a004c685057a090c40388050f821f543c7875f24761a7c17e80092b59009e00d8037008a002c00b84f309da009c5778ad515a219c4267972102962a62013c00b003613b42798017006e011401384dd06620ca419782990072074c65a800f099e074405b838b019a31342d6808906aa1f643b2824300ea0af4ad6970903b600cc05495390d26112c0188efe8073002c00d84ed09e600dc02280170ce25c8401c8c290d0a15640198c328073)) (q (ReplayFast.packedGroup 6 0x5160658a988283032c577413d81962a1209dc0cb15a904d60658ad08267032c5724131819630ea097c0cb191104b60658b4a824f032c5d44123861a002a038c0cd00e1048615d82e50d0e1ddc93c8125058e0b6c0f082d88237177400f411985ca1a1c0fd9744822b0a74121808705ed044e1218245150501fe03f835c8183127434286710a021a8a04cc4132069024604880cb189e2d5466c800b003a32dc1d185d1086e01a466886c10bd6146c356880501321fe2056c01d196e05a40bf40918016032c64e9197003a032c0488cb68133090c5784091877a336200ec091003a032c63e401d801600740568099001602445c68679057a55bc41491bb15920794a298157022a030404880990b9e2e34056956f0016044c41491bb1592514c08a82bd0cf207940ab81bd2c7a319c02e8bd882270244180830d022504560488216813302b4048809917190306b5b80c0813302445ec836f1592256c63d80d1105e0c4c04c8c6e8227566c5984091815a0bac0488901022604445c2411389c202440568837107607441754091812202b41758b610cf2002c0de8113033a2f449b087ed2e2e13844148b090182111cb31924717a9044e005811309c6599c060411385d6002c0b38195025a0c04b1e8b088223465c00540fb815603ea086ceab04a6430a083c1d309c62382082c447156a488c04d40eb8a520f3206ec00900e903666148be706062cf2068c07b0d6d032e00e800a814b2d74acd8c4c813b01ec35c4091815a0af44c64071851a06aa02cc6810d0e2f3201dc1bd001500a6005801d03690036014800c806b03740708e80806706bc005402981a6155414e80f0801b2bc414e8b5e8017002c019800d011219e40148a2900b2285c4ea82bd03ca00d48d2815703a601c402e8a4e805302244ea830f060200348d28829237600a2019c00b001a19c401989f313ea271415f858904860794414815723760bdc94e830113b65b2c03889f900ba27ea019c00d0ce2002c01d80911412007c15e91a503ca055ca9f8a0d0d0a00cc0388a0e8123002c01d8091013a54fc052409d813a003418189c30bba048424e953f13c5024600686710016032cab791a52326131c004809101a203644e540cb80165b2c05282bb001a00ec3388831105e1edc3bb87d5024a566424d81d90ac2273443381e50626055c51e8071021a493cac18a3b039e0d3469140a5801a19c4065409d801a19c404e96cb014a032e4e48a1f01734694053d2ff09350296006867107ce207424d971d1399027617282bb001a19c404e811507ce06243c8881d0eee1a7c24d813d058d027617282bb0d0e003404d89c9234a20bc93c82fb020e0b6201dc00d06020c5c187803b0122001c18a8319014a1a1c15d82e520e6027407081b90e8a1c9405389c9234a167c41793f30f01029e17282bb001a19c408a81890f224fcc9cb40a5801a282400f95b313b900ee1878301001a19c4b90882f10521f548dd803b2b320aec17d8567022a05b201dca0928a6007a014c0891452202c4f6400b801a00a450380a514360aec0058157235200a450d80a5001a281c15d803b00150296014800d1436281c52984cf13b24db441787d50eee20c43db8009014a001c5378125058a56640ec8a5d0ac20034ac1810d234e0d3430795791471029601489d9001a294c2678a0726da20bc3bb87d5036a00a450d8a0714de0494162959903b229742b0810c813302a4065404fa372158405f40298d7e044402781a9014a00a4027800d0cf21ae441787d501322824b2d8a1f093628a204cc0a5001a2404014804f0cf21ae441491bb088e0eccb2d8a0d04a2168c04c9340809f013c00684cb014a029c4e48727234a4b7499188311052288c9448447233a0d3426e8a09244a03aa053c04f001a134c0528679057a029c4e588fb03c9029e15e800d120219e40539240809f003408881048053044400680a5022617c401484cb009e046443689cf09d217748d28313106229243f180b882330034052804f057a240433c88f5014f055c0f2801e809f003401481130d1217c408880a50cf2272451087270bba5c6496e40298226003405286790d7e1ae44148447243e029c089800d014a19e435c8829088e491c08c83b30d6213742f882510d12146c3048029071e172c0278a1f139a0af424381e5085e5ab2027cb55023100a61d9800d0cf21ae44148447248e13748dd823f0496093401481572682287c027800d0cf21ae44148447248e13741d9824b049a00a42da882f1412046c3278a290a3a0634511411b887e595ca38411982221afc0d44113801a044c0524111801a029433c84cf09c252140e8883b248e0444089c16d1202284a088c00d0cf21ae4418928902262404b89800d0ac2045c08880c6822f04ec00f4113801a287cb4481130ac2048a089c00d01be04463358058814b029404440db81b6023a087c1d9021902e605c836301d500ae0c8881a802f005c0154035806a00aa030c60b00c10436a8b802a8217186401540fda46200aa07dc73900550006000802a81f34d9401540f7adce00aa02dc05b005503d6115802a81e7117c01540ef88ca00aa029c053005502ee05d802a81db05dc01540bf817e00aa075cc610055039e21e802a81cb519401540dfac4200aa06dc8450055035e2fb802a81ab4a3401540d1ac7e) (ReplayFast.packedGroup 6 0x1a0400480cf003a133427081bd022201cc24e824f033210c4452802106020d9c99585f508220cf440d80f503aa0b84035845480e70b5400040718002074c625824f060a3022015c6810cea0aec015869e80c310c42d085a5260a1e32029c00103a6065c60440458ce207ac8c94013985e188c5f74001808a00040298071003a002c0aa8061000a0544004814f002602a4071815d01560334186965d01f101c600280e5002501868cb814c80a7002c002800102be004c072841102aa12748cb80ac808b001400081550012057c00980d70822127407b8111015900060028013015219f4022804d06c6136c254948d0002014cae2404580e6022c0b0815f029e004c00e85df00ea01140ae812b00e20544030814a80e3001406f40618a3617cc08c87850b550116002815f002601841a6804501be0542030c005002619f400480ef01ce018400280130cfa03bc054948d0399011600281610d0e004c05480450ac201c49714045808a022e0a7824302a5011600e807500e600245aa8169011617cc022408b829e177c28d81610fee1fe43da87eb0796152c953841106ce05740d0800a80eb0e8c5aa814c80e300140a7801306c600742ef834d001202a40558b5500ea4aec0a6816908220e8c1e587b90a3e0116022815c80c3002c18680fc802701c40aa8013038a00140b0815f0d0e052c172867b0576053c2ec8519038e06e416287e50f8e1de43b985610aea15943b1877d2376054406a81f105ba0b64095815300c2096c35682432542040c3a582592e160724154834101164bd2038c1c500e200140b0814f0296057c162877323761de43b182bb05ca1f1c2ba867b0a32054c03086ad04864a74950947d04b205cc219808b2a8a1daa039c6ad02a501c60b0814b0cf6053c28c86ab086251f43b982c502bd01860a581532686053a02bc005015202ac04980bd01b901160058029837a0c3406684f3005206ca021c135034a4d0c0cf403f824e023c09888410259003e007817e80530d64021401b89c22f2c04d8abd187202845bf400da4f6044c17b400580ae00140068c4b15da5a04604400d8052015c002800b037a00fc00e841500c215842b38009000e01c40068109061a03c4a19801b008a1124b468933013e08b49e2973680c300fc00e84150582015c3408029000a002c0de9455031e201c40183010faa111c00d964f09260b8426e86a1281223b201fc02900ae001400581bd09b646bc030803f0012001c0388073245e0b8419e830d001901ce0148057000a002c0de84dd026e1a92038c057000a15bc090406180c220f402b800500621f5492785610cfa179426d86810cea46e49948437031a2f92030c00b235e015c00284930345015e002815f029619d40b082e5057601840aa8455103a024402b87752c4e469a030c00b2cce10dc002806100d20542030c00502a6053495d815f0296058417286750bd61e6caeb8823103a1e3c0a796a52dfd015e002800b0122057c0a986ad02960af40e291af029a146433a868508621d2c3ef8517029d003e0b5817100e605da002c00b037a003c014800500ae0b842f686710b9e002418a870f2ada001c41784dd0faa07b438f85770af21264251850307d608f40be8185013206bc0d880351e9603fca1383f900921c1202bc01b060213ba002c00f0e1e20bc3ea86710052002406582e12bae1154005800500ae0524b31819e80af001401480610012032c0ef800f0e1e20bc3ea867105c2575c22a831524f2002c0de859729de015c0f2815700e1015e00f8133026a1a1cacc860305b9001601480610012001c2e780d3000a007c039813c800b00a4030800901960b8400380d30b2e003c387882f0eee21940ef87d50ce2115441491bb001606f4a2981e5054a0a7402b825301b20c8433e80051d0206149a940d3828a0a740c540cb801e1c3c41491bb105e001c00581bd067a0c04186811f022a032c0a2400f8112034c00781d30222066c03d819d057a173ca21805d0359003e03d800b2cce034c0cd800b033a173c26786bd105246ec00796b7035a239c0a0400f81a6003c0a040d3830e00742698029001601ec29581d3000a034c0e1817d2d6d061e01485ed0b9e002c0de807b09b61bbc0e980050381032e3ea806128a6032c00f40a5814a0222090c1871871032ead08675024102b606580ac820f032c083405981960162052c0cb0149036606580d880c3032c03040578196015a006c0cb0019006606580188063032c01840138196004a0d3c0cb034d056e065815a837f032c0df4109819604220fec0cb0b5907e606582e88347032c0d141f78196155208fc0cb023d04ae065812a83eb032c15341f381960dd20b4c0cb02d1079e0658ae083c7032c48241e181961ef20efc0cb0ab1076e065899283b3032c49c41d781961bc20eac0cb134d073e0658abe838f032c4df41c5819633120dcc0cb137506de065869a836b032c5b741ad8196302a0d5c0cb163106a60658c00834b032c614419f81962e520cec0cb1899066e0658cb48317032c582418381962f9a0c0c0cb179905fe0658c3282ef032c5cf417181962d0a0b7c0cb190905ae0658bf282c3032c606415f819633620aec0cb16bd05560658c9c82a7032c6274151819633420a7c0cb15e105360658cb68297032c5dd414981962eba0a3c0cb1701))) (q (q (ReplayFast.packedGroup 5 0x3c09d4039899e009c21b92bb0012027441792790072050400f814500d200a4099813d03c6046201cc4cf013a20bc414843708c200240348029007206740c08147013601640b682e503f604a201cc1df0bba1f543bb807b099e090c0f2816303e600e40d481ab0a3617cc9bd84b30fed00e600281df0bba075c172959908ea04942b0810f007d003e01385dd001d009e21b80270072007400480290bb6134c35d882903e6078c01d8069232620a422386710406176c26984e107460154923866f02da1d54588403b984204145e04039886e136c9908005001202fc002800700be03444189289105201ec19684db004e0c0400480b1016600e40bc96b70752041406d4039800a001c05980b10ac207a426d81bd001201fca0f83e901860d340828569011d009e013803900760414414403b800a5dac00e807b01ca131a01cc0090051000e270800300cd009e00480351052111c0148026806b046c068402780ce2fbc2a08b0c8047001412680c901e500862679198802f055c0b3813b03ca05fa003c03b000a005c18a8009019e00740048007060200842ed84d300f61af44148447105e1f5493c802300160c34013809b006a16cc14d80a5028e077c24d82e5014614942cf808d20e500d65e485410301009e0b1864503be584c0434023860201ec091801f020a073c09e81df0081005e002801700120cf401180970016009c0be818508fa509c0b2961f042608cc003803503c63dfc840813f2d5d00d600380352e7a0a041908f5704a6393a013c0050016002419e80170046025c2088021019e00742ed84d300f61af441887b70156009ca13808502ca587c03782330152431c003914f21d2462c0f1826304a603ac0fa4027800a002c00480230042033c00e84d308fa05e40e5909b1f2e19b47fc40238016001400480170042008c03c80c52d7e02ec0858185055a099a011c005001202ac03b893d067a01b411d80fb0152158417080cf003a008c0428047027207cc060804501b1005e004808101060bcc00280090156024c03b806d07261db40768267030a02d41cc80f500ae020c0f7837700fa033c00e8315002e050c4be8159000a00240038223012a0edc02481bb042200e437f8253021a5cdc93487a1004e42f2010c00b0222068c0028009019e00740de800109c2008427980290256232c48187d1085e18f4321864b097201a495a806b11b200c40fc81f7107e20f4003909d02ea1b1c3bb87d501c21d74b57832125d20874164406b800a0024014800109c2033c00e8903085e190c03492b50d9a20ec3c78c4b0112514c5764021800a008400480cf00e20072010c0050002) (ReplayFast.packedGroup 4 0x5c2678795013a11ec0214021800e006c196815725da0034019807b0042004c057817b03ca16245e08b75014e307a010c00d006e13840104033801a00dc35480310072068c3528033057a064c0298be50cea10c403084bc806700f45e5401b8036002a014c005001a02a433e853f0702031c0db401b800e0ccc019811d2a5a006c00681b1005200ec00081df001e06d400ac1ad02d601940c1400f800207f40068015099e02dc0e8809d0ef6207402e81d3026a067c1728687058a1a8434f800f025d0056000800d02ee05bc09d819b093a005201dc03b019a009a01ed2bb001a00c40d18c27007a312a013c025004d00ee006803704b617d4183830903c604ac40c8bc08053002483e902321fa03a47bd4025801a026c0fb8195120201ec0124027811200c433880270d6e58dc414810515e5009e2ee811b0eaa2a2200dc00d03b20784b0e8107037e056cb238001034e0c0c0c4400d96aa0032007c0050152158434e86e2801b002c0078027000e0034014801d003600e2014c00509b601349278363095202ccae2805a803700042708009099a0e8c2ef802910760ebcb4b86430c8e006a01cc063000100a600080090d9600a4095401b8cde00a40fb400d801200a400084e1025607dc00d937d23420032013c1a3001f002401380390052)) (q (ReplayFast.packedGroup 3 0x3403d8011178252145df4011800a002c00481bd002e137403d800d006e046ca4185f5004e008c0668359005a20ac2e380512c3e0eac2d18035105e1ddc41887632512007c055801b057a0f240ab96bb020218e40148143011e045c23a81dd233a0c4c29782592e160e14025890f11ee23f400881988037003404480310ce2465c00d80210eaa2d94a428b6280430224338800d16e652145ba401ba32e077c00781b4803304ac03d81f3001a20bc41487d5088e11540f380d9006e5c040124017801a006c0ab8021000207f40ef80170066059c00c4033801a06fc0f281da802f00840ef800103fa006c0ab800d0016) (q (ReplayFast.packedGroup 2 0x77c00780148007005c00684dd0016002400d8037000a004403d89010026074c5588c1f05ca1624001812909ea0062009d485002602e40bd4011801a00e40d18193184e312c24e843100550016002800d006e005c26e800b0012006c00881a317ca2f2c604843124f619d40178191099a206c027801c8023) (ReplayFast.packedGroup 0 0xe0c6c003832d0016465c00b84dd0016006c00680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30707 : (runProg 6 (evenMask 217) (s30707,get4 s30707 0) p30707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h74 h78 h91 h94 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30707 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7299,(R u1 Z4 1)⟩,⟨Z941,(R (R Z4948 u15 15) u90 90),Z941,Z941⟩,⟨(R u103 Z2018 103),(R Z5502 u91 91),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6622,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4110 u15 15) u124 124),(R Z7460 u64 64),(R u68 Z172 68)⟩,⟨Z1163,(R (R Z5070 u86 86) u124 124),Z1163,Z1163⟩,⟨Z2223,(R Z5793 u124 124),Z2223,Z2223⟩,⟨(R u57 Z3000 57),(R Z6792 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4346 u91 91),Z7660,(R u1 Z396 1)⟩,⟨Z1553,(R (R Z5205 u90 90) u124 124),Z1553,Z1553⟩,⟨(R u48 Z2459 48),(R Z6028 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3352,Z7003,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z693 78),(R Z4638 u124 124),Z7846,(R u78 Z693 78)⟩,⟨(R u4 Z1831 4),(R (R Z5339 u90 90) u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2698,Z6302,Z2698,Z2698⟩,⟨Z3575,(R Z7146 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,Z7363,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R (R Z4971 u15 15) u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2059 103),(R Z5554 u93 93),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2899,Z6678,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4182 u86 86) u126 126),Z7501,(R u65 Z214 65)⟩,⟨Z1192,(R (R Z5094 u86 86) u91 91),Z1192,Z1192⟩,⟨(R u48 Z2259 48),(R Z5826 u126 126),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3074 u64 64),Z6857,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4376 u93 93),(R Z7687 u64 64),(R Z515 u15 15)⟩,⟨(R u96 Z1639 96),(R Z5229 u93 93),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6100 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3390,(R Z7047 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z747,(R Z4702 u126 126),Z747,Z747⟩,⟨Z1871,(R Z5403 u90 90),Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z6370,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3633,Z7182,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,Z7402,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5025 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2123 121),(R (R Z5579 u93 93) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),(R Z6732 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4236,(R Z7556 u64 64),(R (R Z306 u15 15) u39 39)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5129 u86 86),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2342,(R (R Z5860 u124 124) u126 126),Z2342,Z2342⟩,⟨Z3230,Z6903,Z3230,Z3230⟩⟩,⟨⟨(R u4 Z560 4),(R Z4420 u93 93),Z7785,(R u4 Z560 4)⟩,⟨(R u1 Z1668 1),(R Z5290 u126 126),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2609,(R (R Z6166 u64 64) u74 74),Z2609,Z2609⟩,⟨Z3446,(R Z7076 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4732 u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1933,(R (R Z5423 u91 91) u93 93),Z1933,Z1933⟩,⟨(R u117 Z2748 117),(R Z6445 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3719,Z7211,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4068 u15 15) u93 93),Z7428,(R u4 Z154 4)⟩,⟨Z1132,(R (R Z5048 u15 15) u124 124),Z1132,Z1132⟩,⟨Z2189,Z5683,Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z6764,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4298 u90 90),(R Z7617 u64 64),(R u4 Z351 4)⟩,⟨Z1394,(R Z5183 u86 86),Z1394,Z1394⟩,⟨(R u48 Z2404 48),Z5962,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3259,(R Z6945 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4592,(R Z7816 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u106 Z1752 106),(R (R Z5315 u90 90) u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2666,Z6238,Z2666,Z2666⟩,⟨Z3530,(R (R Z7106 u64 64) u74 74),Z3530,Z3530⟩⟩,⟨⟨Z887,(R Z4925 u15 15),Z887,Z887⟩,⟨Z1966,(R Z5477 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2780 117),Z6510,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3776,Z7259,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3829,Z7314,(R u1 Z10 1)⟩,⟨(R Z964 u91 91),(R (R (R Z4952 u15 15) u91 91) u93 93),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2026 103),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6638,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4116 u15 15) u126 126),(R Z7467 u64 64),(R u1 Z176 1)⟩,⟨Z1169,(R (R (R Z5074 u86 86) u90 90) u93 93),Z1169,Z1169⟩,⟨Z2233,Z5806,Z2233,Z2233⟩,⟨(R u57 Z3010 57),Z6818,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4355 u91 91),(R Z7666 u64 64),(R u1 Z404 1)⟩,⟨Z1571,(R Z5210 u91 91),Z1571,Z1571⟩,⟨(R u48 Z2467 48),Z6046,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3359,(R Z7021 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z732,Z4647,(R Z7850 u64 64),Z732⟩,⟨(R u4 Z1837 4),(R Z5359 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2713 u124 124),Z6322,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3585,(R Z7152 u74 74),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,Z7371,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4976 u15 15) u93 93) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2068,(R Z5558 u93 93),Z2068,Z2068⟩,⟨Z2903,Z6694,Z2903,Z2903⟩⟩,⟨⟨Z228,(R Z4194 u91 91),(R Z7511 u64 64),Z228⟩,⟨(R Z1207 u32 32),(R (R (R Z5099 u86 86) u91 91) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2272 106),(R Z5830 u126 126),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6873 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z532,(R Z4392 u93 93),Z7706,Z532⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5233 u93 93) u126 126),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2576,(R Z6114 u74 74),Z2576,Z2576⟩,⟨Z3417,(R Z7053 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z751,(R Z4716 u126 126),Z751,Z751⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5407 u90 90),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2735 53),Z6390,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3642,Z7189,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3963 u124 124),(R Z7410 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5030 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2163 106),(R Z5583 u93 93),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2927 57),(R Z6740 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z321,(R Z4244 u124 124),(R Z7566 u64 64),Z321⟩,⟨Z1312,(R Z5137 u86 86),Z1312,Z1312⟩,⟨Z2347,(R Z5864 u126 126),Z2347,Z2347⟩,⟨(R Z3234 u64 64),Z6911,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4496,(R Z7790 u64 64),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R Z5300 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6182,Z2623,Z2623⟩,⟨Z3472,(R Z7080 u74 74),Z3472,Z3472⟩⟩,⟨⟨Z833,(R (R (R Z4907 u15 15) u86 86) u93 93),Z833,Z833⟩,⟨Z1942,(R (R (R Z5428 u91 91) u93 93) u124 124),Z1942,Z1942⟩,⟨(R u117 Z2752 117),Z6458,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3733,Z7223,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4088 u15 15),Z7436,(R u68 Z160 68)⟩,⟨Z1138,(R (R Z5052 u15 15) u126 126),Z1138,Z1138⟩,⟨Z2198,Z5693,Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R Z6778 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4310 u90 90),(R Z7629 u64 64),(R u68 Z365 68)⟩,⟨Z1404,(R (R Z5188 u86 86) u126 126),Z1404,Z1404⟩,⟨Z2439,Z5978,Z2439,Z2439⟩,⟨(R u96 Z3299 96),(R Z6958 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u78 Z632 78),Z4606,(R Z7826 u64 64),(R u78 Z632 78)⟩,⟨(R Z1787 u39 39),(R (R Z5323 u90 90) u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2672,Z6258,Z2672,Z2672⟩,⟨Z3543,(R Z7114 u74 74),Z3543,Z3543⟩⟩,⟨⟨(R Z913 u86 86),(R Z4932 u15 15),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1972,(R Z5482 u91 91),Z1972,Z1972⟩,⟨Z2806,Z6526,Z2806,Z2806⟩,⟨Z3784,(R Z7271 u64 64),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R Z7331 u64 64),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R (R Z4960 u15 15) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2030,(R Z5524 u93 93),Z2030,Z2030⟩,⟨(R Z2880 u64 64),(R Z6652 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4122 u86 86),Z7477,(R u1 Z192 1)⟩,⟨Z1178,(R (R Z5083 u86 86) u90 90),Z1178,Z1178⟩,⟨Z2238,Z5810,Z2238,Z2238⟩,⟨(R u57 Z3014 57),Z6826,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4360 u91 91) u124 124),Z7675,(R u65 Z430 65)⟩,⟨(R u96 Z1589 96),(R Z5217 u91 91),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6070,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3376,(R Z7035 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z739,Z4678,Z739,Z739⟩,⟨(R u68 Z1853 68),(R Z5386 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2717 u124 124),Z6338,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3593,(R (R Z7162 u64 64) u74 74),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,Z7386,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4994 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2095 57),(R (R Z5564 u93 93) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2907,(R Z6706 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z253 u14 14),Z4206,(R Z7521 u64 64),(R Z253 u14 14)⟩,⟨(R u96 Z1216 96),(R (R Z5106 u86 86) u93 93),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2310,Z5834,Z2310,Z2310⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6883 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4403 u93 93),(R Z7726 u64 64),(R Z544 u91 91)⟩,⟨(R u96 (R u94 Z1647 94) 96),Z5257,(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,⟨Z2585,(R Z6134 u74 74),Z2585,Z2585⟩,⟨Z3424,(R Z7066 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z755,Z4720,Z755,Z755⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5412 u90 90) u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2739 117),Z6406,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3649,Z7194,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4054 u15 15),Z7415,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R (R Z5034 u15 15) u126 126),Z1082,Z1082⟩,⟨(R u106 Z2174 106),Z5672,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2931 121),Z6749,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z334,Z4252,Z7582,Z334⟩,⟨Z1347,(R Z5164 u86 86),Z1347,Z1347⟩,⟨Z2356,(R Z5868 u126 126),Z2356,Z2356⟩,⟨Z3243,(R Z6931 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u68 Z590 68),(R Z4504 u124 124),Z7794,(R u68 Z590 68)⟩,⟨(R Z1734 u42 42),(R Z5305 u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,Z6206,Z2639,Z2639⟩,⟨Z3491,(R Z7087 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4915 u15 15) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1950,(R Z5446 u91 91),Z1950,Z1950⟩,⟨(R u53 Z2756 53),Z6478,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3739,Z7232,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4098 u15 15),Z7442,(R u68 Z164 68)⟩,⟨Z1151,(R (R Z5056 u15 15) u126 126),Z1151,Z1151⟩,⟨Z2210,(R Z5699 u124 124),Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z6782,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4324 u91 91),Z7637,(R u68 Z373 68)⟩,⟨(R Z1420 u32 32),(R (R Z5192 u86 86) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u103 Z2444 103),Z5998,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3321,Z6974,Z3321,Z3321⟩⟩,⟨⟨(R Z651 u93 93),(R Z4616 u126 126),(R Z7832 u64 64),(R Z651 u93 93)⟩,⟨(R u103 Z1802 103),(R (R Z5328 u90 90) u93 93),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2678,Z6274,Z2678,Z2678⟩,⟨Z3550,(R Z7123 u74 74),Z3550,Z3550⟩⟩,⟨⟨Z917,(R Z4936 u15 15),Z917,Z917⟩,⟨Z1976,(R (R Z5486 u91 91) u126 126),Z1976,Z1976⟩,⟨(R u53 Z2817 53),Z6594,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3792,(R Z7282 u64 64),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7347,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4964 u15 15) u91 91) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2046,(R (R Z5529 u93 93) u124 124),Z2046,Z2046⟩,⟨(R Z2885 u64 64),Z6666,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4142 u86 86),Z7484,(R u65 Z207 65)⟩,⟨Z1182,(R (R Z5087 u86 86) u90 90),Z1182,Z1182⟩,⟨Z2242,(R (R Z5814 u124 124) u126 126),Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z6835,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4366 u91 91),(R Z7681 u64 64),(R Z464 u42 42)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5221 u91 91),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6086,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R Z7041 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z743,Z4690,Z743,Z743⟩,⟨(R u68 Z1860 68),(R Z5393 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),Z6350,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3606,(R (R Z7171 u64 64) u74 74),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3881,(R Z7396 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5001 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5575 u93 93) u126 126),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2911,Z6716,Z2911,Z2911⟩⟩,⟨⟨(R Z277 u86 86),Z4220,Z7541,(R Z277 u86 86)⟩,⟨(R Z1231 u86 86),(R (R Z5111 u86 86) u93 93),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2319,(R Z5854 u124 124),Z2319,Z2319⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6895 u74 74),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4414 u93 93) u126 126),(R Z7732 u64 64),(R u4 Z551 4)⟩,⟨(R u96 Z1651 96),(R Z5282 u124 124),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2602,(R Z6150 u74 74),Z2602,Z2602⟩,⟨Z3430,(R Z7070 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4728 u124 124),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1924,(R (R Z5416 u90 90) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z6426,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3677,(R Z7201 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4062 u15 15) u91 91),(R Z7422 u64 64),(R u4 Z146 4)⟩,⟨(R Z1101 u30 30),(R (R Z5044 u15 15) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z5678 u126 126),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 Z2935 121),Z6757,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4282 u90 90),Z7600,(R u4 Z341 4)⟩,⟨Z1363,(R Z5179 u86 86),Z1363,Z1363⟩,⟨(R u78 Z2383 78),(R (R Z5872 u124 124) u126 126),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3247,Z6935,Z3247,Z3247⟩⟩,⟨⟨Z618,Z4510,(R Z7802 u64 64),Z618⟩,⟨(R u106 Z1743 106),Z5309,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2661,Z6222,Z2661,Z2661⟩,⟨Z3501,(R Z7095 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z864,(R (R Z4920 u15 15) u86 86),Z864,Z864⟩,⟨Z1962,(R Z5453 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2760 53),(R Z6492 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3759,Z7242,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4105 u15 15),Z7456,(R u68 Z168 68)⟩,⟨Z1156,(R Z5065 u86 86),Z1156,Z1156⟩,⟨Z2219,(R (R Z5705 u124 124) u126 126),Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z6787,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z384,(R Z4336 u91 91),Z7654,Z384⟩,⟨(R Z1470 u30 30),(R Z5200 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2450 u112 112),Z6014,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3337,(R Z6981 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4628,Z7840,(R u94 (R u78 Z686 78) 94)⟩,⟨(R u4 Z1822 4),(R (R Z5335 u90 90) u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,(R Z6290 u64 64),Z2684,Z2684⟩,⟨Z3568,(R Z7141 u74 74),Z3568,Z3568⟩⟩,⟨⟨Z928,(R (R Z4943 u15 15) u90 90),Z928,Z928⟩,⟨(R u103 Z2010 103),(R Z5498 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2834 117),Z6606,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3803,(R Z7289 u64 64),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,Z7301,(R u1 Z5 1)⟩,⟨Z942,(R (R (R Z4949 u15 15) u90 90) u124 124),Z942,Z942⟩,⟨(R u103 Z2021 103),(R (R Z5503 u91 91) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2845 117),(R Z6626 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4111 u15 15) u124 124),Z7461,(R u68 Z173 68)⟩,⟨Z1165,(R (R Z5071 u86 86) u126 126),Z1165,Z1165⟩,⟨Z2224,(R Z5794 u126 126),Z2224,Z2224⟩,⟨(R u57 Z3001 57),Z6798,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4350 u91 91),Z7661,(R u1 Z398 1)⟩,⟨Z1564,(R (R Z5206 u90 90) u126 126),Z1564,Z1564⟩,⟨(R u48 Z2461 48),(R Z6030 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3353,(R Z7008 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4640 u124 124),(R Z7847 u64 64),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u4 Z1833 4),(R Z5354 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2699,Z6306,Z2699,Z2699⟩,⟨Z3577,(R Z7147 u74 74),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,Z7367,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R (R Z4973 u15 15) u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2060 103),(R Z5555 u93 93),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2900,Z6682,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4184 u86 86) u126 126),Z7506,(R u65 Z218 65)⟩,⟨Z1195,(R (R Z5096 u86 86) u91 91),Z1195,Z1195⟩,⟨(R u48 Z2261 48),Z5827,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3075 u64 64),(R Z6862 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z517,(R Z4386 u93 93),Z7699,Z517⟩,⟨(R u96 Z1640 96),(R Z5230 u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6102 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,(R Z7049 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z748,(R Z4704 u126 126),Z748,Z748⟩,⟨(R u53 Z1879 53),(R Z5404 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z6374,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3635,Z7186,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z7403,Z88⟩,⟨(R u53 Z1032 53),(R (R Z5026 u15 15) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2125 121),(R Z5580 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z6733 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z315,Z4238,(R Z7560 u64 64),Z315⟩,⟨Z1302,(R Z5134 u86 86),Z1302,Z1302⟩,⟨Z2344,(R Z5861 u124 124),Z2344,Z2344⟩,⟨Z3231,Z6904,Z3231,Z3231⟩⟩,⟨⟨(R u4 Z561 4),Z4482,(R Z7786 u64 64),(R u4 Z561 4)⟩,⟨(R u1 Z1672 1),Z5291,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,(R (R Z6168 u64 64) u74 74),Z2610,Z2610⟩,⟨Z3469,(R Z7077 u74 74),Z3469,Z3469⟩⟩,⟨⟨Z811,(R (R Z4904 u15 15) u86 86),Z811,Z811⟩,⟨Z1935,(R (R Z5425 u91 91) u93 93),Z1935,Z1935⟩,⟨(R u117 Z2749 117),(R Z6446 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3722,Z7213,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4076 u15 15),Z7430,(R u4 Z156 4)⟩,⟨Z1134,(R (R Z5049 u15 15) u126 126),Z1134,Z1134⟩,⟨Z2191,(R Z5684 u124 124),Z2191,Z2191⟩,⟨(R u121 Z2940 121),Z6767,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4302 u90 90) u124 124),Z7621,(R u4 Z352 4)⟩,⟨Z1396,(R (R Z5185 u86 86) u126 126),Z1396,Z1396⟩,⟨(R u48 Z2407 48),Z5966,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3260,Z6947,Z3260,Z3260⟩⟩,⟨⟨(R u78 Z626 78),Z4598,(R Z7817 u64 64),(R u78 Z626 78)⟩,⟨(R u106 Z1755 106),(R (R Z5318 u90 90) u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2667,Z6242,Z2667,Z2667⟩,⟨Z3531,(R Z7107 u74 74),Z3531,Z3531⟩⟩,⟨⟨Z888,(R Z4928 u15 15),Z888,Z888⟩,⟨Z1968,(R (R Z5478 u91 91) u124 124),Z1968,Z1968⟩,⟨(R u117 Z2782 117),Z6514,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3778,(R Z7264 u64 64),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,Z7317,(R u1 Z11 1)⟩,⟨Z966,(R (R Z4954 u15 15) u91 91),Z966,Z966⟩,⟨(R u103 Z2027 103),(R (R Z5507 u91 91) u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2859,Z6642,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z180 1),(R Z4118 u15 15),Z7468,(R u1 Z180 1)⟩,⟨Z1172,(R (R Z5076 u86 86) u90 90),Z1172,Z1172⟩,⟨Z2235,Z5807,Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z6821,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4356 u91 91),Z7671,(R u65 Z424 65)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5213 u91 91),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u48 Z2469 48),Z6050,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3372,(R Z7026 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z733,Z4648,(R Z7851 u64 64),Z733⟩,⟨(R u4 Z1838 4),(R (R Z5360 u90 90) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2714 u124 124),Z6326,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3586,(R Z7156 u74 74),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,Z7375,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4977 u15 15) u93 93) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2072,(R Z5561 u93 93),Z2072,Z2072⟩,⟨Z2904,(R Z6698 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z249 u14 14),(R Z4196 u91 91),Z7516,(R Z249 u14 14)⟩,⟨(R Z1208 u32 32),(R (R (R Z5100 u86 86) u91 91) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z5831,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6877 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4398 u93 93),(R Z7717 u64 64),(R Z540 u91 91)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5234 u93 93),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2580,(R Z6118 u74 74),Z2580,Z2580⟩,⟨Z3418,(R Z7061 u74 74),Z3418,Z3418⟩⟩,⟨⟨Z752,Z4717,Z752,Z752⟩,⟨(R u117 Z1903 117),(R Z5408 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z6394,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3644,Z7190,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3970,Z7411,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5031 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2164 106),(R (R (R Z5584 u93 93) u124 124) u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2928 57),(R Z6742 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4246 u126 126),Z7567,(R u103 Z323 103)⟩,⟨(R Z1313 u30 30),(R Z5157 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2348,Z5865,Z2348,Z2348⟩,⟨(R Z3235 u64 64),Z6913,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4498,Z7791,(R u68 Z577 68)⟩,⟨Z1706,Z5302,Z1706,Z1706⟩,⟨Z2634,Z6186,Z2634,Z2634⟩,⟨Z3483,(R (R Z7081 u64 64) u74 74),Z3483,Z3483⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4909 u15 15) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1945,(R (R (R Z5429 u91 91) u93 93) u126 126),Z1945,Z1945⟩,⟨Z2753,Z6462,Z2753,Z2753⟩,⟨Z3735,(R Z7226 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4090 u15 15),Z7438,(R u68 Z161 68)⟩,⟨Z1141,(R Z5053 u15 15),Z1141,Z1141⟩,⟨Z2200,(R Z5695 u124 124),Z2200,Z2200⟩,⟨(R u121 Z2944 121),Z6779,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4312 u90 90),(R Z7631 u64 64),(R u68 Z366 68)⟩,⟨(R Z1415 u32 32),(R Z5189 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u103 Z2441 103),Z5982,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),Z6960,(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z634 78),Z4608,Z7828,(R u78 Z634 78)⟩,⟨(R Z1788 u39 39),(R (R (R Z5324 u90 90) u91 91) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2673,Z6262,Z2673,Z2673⟩,⟨Z3545,(R Z7116 u74 74),Z3545,Z3545⟩⟩,⟨⟨(R Z914 u90 90),(R Z4933 u15 15),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1973,(R Z5483 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2807 53),(R Z6530 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3786,Z7272,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,Z7332,(R u1 Z15 1)⟩,⟨Z970,(R (R Z4961 u15 15) u91 91),Z970,Z970⟩,⟨Z2042,(R Z5526 u93 93),Z2042,Z2042⟩,⟨(R Z2881 u64 64),Z6654,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4126 u86 86) u90 90),(R Z7478 u64 64),(R u1 Z193 1)⟩,⟨Z1179,(R (R Z5084 u86 86) u90 90),Z1179,Z1179⟩,⟨Z2239,(R Z5811 u124 124),Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z6827,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4362 u91 91) u126 126),Z7676,(R u65 Z431 65)⟩,⟨Z1599,(R Z5218 u91 91),Z1599,Z1599⟩,⟨(R (R u48 Z2478 48) u64 64),Z6074,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3378,(R Z7036 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z740,(R Z4682 u124 124),Z740,Z740⟩,⟨(R u68 Z1854 68),(R (R Z5387 u90 90) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2718 u124 124),Z6342,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3594,(R (R Z7166 u64 64) u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3878,(R Z7387 u64 64),Z35⟩,⟨(R u68 Z1010 68),(R Z4998 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2099 57),(R Z5565 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2908,(R Z6708 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z254 u14 14),Z4208,Z7533,(R Z254 u14 14)⟩,⟨(R u96 Z1217 96),(R (R Z5107 u86 86) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2313,(R (R Z5835 u124 124) u126 126),Z2313,Z2313⟩,⟨Z3175,(R Z6886 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R Z545 u91 91),(R Z4404 u93 93),Z7728,(R Z545 u91 91)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z5277,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨Z2598,(R Z6138 u74 74),Z2598,Z2598⟩,⟨Z3425,(R (R Z7067 u64 64) u74 74),Z3425,Z3425⟩⟩,⟨⟨Z756,(R (R Z4722 u124 124) u126 126),Z756,Z756⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5413 u90 90) u126 126),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2740 117),Z6414,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3651,Z7196,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4056 u15 15),Z7416,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z5035 u15 15),Z1088,Z1088⟩,⟨(R u106 Z2176 106),Z5675,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2932 121),Z6750,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4254 u90 90) u91 91),Z7586,(R u4 Z335 4)⟩,⟨Z1349,(R Z5166 u86 86),Z1349,Z1349⟩,⟨(R u48 Z2362 48),(R (R Z5869 u124 124) u126 126),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3244,Z6932,Z3244,Z3244⟩⟩,⟨⟨(R u68 Z592 68),(R Z4505 u126 126),(R Z7795 u64 64),(R u68 Z592 68)⟩,⟨Z1735,Z5306,Z1735,Z1735⟩,⟨Z2649,Z6210,Z2649,Z2649⟩,⟨Z3493,(R Z7089 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4917 u15 15) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z5448 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2757 53),Z6482,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3741,Z7234,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4100 u15 15),(R Z7443 u64 64),(R u68 Z165 68)⟩,⟨Z1152,(R (R Z5058 u86 86) u91 91),Z1152,Z1152⟩,⟨Z2212,(R Z5700 u126 126),Z2212,Z2212⟩,⟨(R u57 Z2948 57),Z6784,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4333 u91 91),Z7639,(R u68 Z377 68)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R Z5193 u90 90) u91 91),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨(R u103 Z2445 103),Z6002,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3325,Z6976,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z680 78),Z4619,(R Z7836 u64 64),(R u78 Z680 78)⟩,⟨(R u103 Z1808 103),(R (R Z5331 u90 90) u93 93),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2679,Z6278,Z2679,Z2679⟩,⟨Z3563,(R Z7126 u74 74),Z3563,Z3563⟩⟩,⟨⟨Z922,(R (R (R Z4937 u15 15) u90 90) u91 91),Z922,Z922⟩,⟨(R u103 Z2005 103),(R Z5487 u91 91),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2819 53),(R Z6597 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3794,(R Z7286 u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,Z7350,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z4965 u15 15) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u48 Z2047 48),(R (R Z5530 u93 93) u126 126),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2890,(R Z6669 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z208 65),(R Z4174 u86 86),(R Z7485 u64 64),(R u65 Z208 65)⟩,⟨Z1185,(R (R (R Z5088 u86 86) u91 91) u93 93),Z1185,Z1185⟩,⟨(R u48 Z2247 48),(R Z5815 u124 124),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6838 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4367 u91 91),Z7682,(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 (R u94 Z1636 94) 96),(R Z5223 u93 93),(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6090,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,(R Z7042 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z744,Z4692,Z744,Z744⟩,⟨(R u68 Z1862 68),(R (R Z5394 u90 90) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),Z6354,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3613,(R (R Z7172 u64 64) u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3882,(R Z7397 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5021 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5576 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2914 57),Z6719,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,Z4224,Z7544,Z281⟩,⟨(R u57 Z1239 57),(R (R (R Z5112 u86 86) u93 93) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2320,(R Z5855 u126 126),Z2320,Z2320⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6899 u74 74),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4416 u93 93) u126 126),(R Z7781 u64 64),(R u4 Z554 4)⟩,⟨(R u96 Z1652 96),(R Z5283 u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2605,(R Z6154 u74 74),Z2605,Z2605⟩,⟨Z3441,(R Z7071 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z785 78),(R Z4729 u126 126),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1928,(R (R Z5417 u90 90) u126 126),Z1928,Z1928⟩,⟨(R u117 Z2744 117),Z6434,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3691,Z7203,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4063 u15 15) u91 91),Z7423,(R u4 Z147 4)⟩,⟨Z1129,(R (R Z5045 u15 15) u126 126),Z1129,Z1129⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5679,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2936 121),Z6758,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4284 u90 90),Z7602,(R u4 Z345 4)⟩,⟨Z1364,(R (R Z5180 u86 86) u124 124),Z1364,Z1364⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5947,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3256,Z6937,Z3256,Z3256⟩⟩,⟨⟨Z619,Z4511,Z7806,Z619⟩,⟨(R u106 Z1746 106),(R (R Z5310 u124 124) u126 126),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2662,Z6226,Z2662,Z2662⟩,⟨Z3505,(R Z7101 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z875,(R (R Z4921 u15 15) u90 90),Z875,Z875⟩,⟨Z1963,(R Z5473 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z6498,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3762,Z7244,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4106 u15 15),Z7457,(R u68 Z169 68)⟩,⟨Z1158,(R Z5067 u86 86),Z1158,Z1158⟩,⟨Z2220,(R Z5706 u124 124),Z2220,Z2220⟩,⟨(R u57 Z2955 57),Z6789,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,(R Z4338 u91 91),Z7656,Z387⟩,⟨(R Z1471 u30 30),(R Z5202 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2455 48),Z6018,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3339,Z6986,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z687 78),Z4632,(R Z7841 u64 64),(R u78 Z687 78)⟩,⟨(R u4 Z1825 4),(R (R Z5336 u90 90) u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,(R Z6292 u64 64),Z2690,Z2690⟩,⟨Z3570,(R Z7142 u74 74),Z3570,Z3570⟩⟩,⟨⟨Z935,(R (R Z4944 u15 15) u90 90),Z935,Z935⟩,⟨(R u103 Z2011 103),(R Z5499 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6610,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨Z3806,(R Z7291 u64 64),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,Z7305,(R u1 Z8 1)⟩,⟨Z944,(R (R (R Z4950 u15 15) u90 90) u126 126),Z944,Z944⟩,⟨(R u103 Z2024 103),(R (R Z5504 u91 91) u126 126),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6630,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4112 u15 15) u124 124),Z7462,(R u68 Z174 68)⟩,⟨Z1166,(R Z5072 u86 86),Z1166,Z1166⟩,⟨Z2225,Z5795,Z2225,Z2225⟩,⟨(R u57 Z3002 57),Z6800,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4352 u91 91),Z7663,(R u1 Z401 1)⟩,⟨Z1566,(R Z5207 u90 90),Z1566,Z1566⟩,⟨(R u48 Z2463 48),Z6034,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3355,Z7012,Z3355,Z3355⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4644 u126 126),(R Z7848 u64 64),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u4 Z1834 4),(R Z5355 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,Z6314,Z2704,Z2704⟩,⟨Z3579,(R Z7150 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,Z7368,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z4974 u15 15) u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2062 103),(R (R Z5556 u93 93) u124 124),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2901,(R Z6686 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z219 65),(R Z4186 u86 86),Z7508,(R u65 Z219 65)⟩,⟨Z1198,(R (R Z5097 u86 86) u91 91),Z1198,Z1198⟩,⟨(R Z2266 u42 42),Z5828,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3077 u64 64),(R Z6868 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4388 u93 93),Z7700,(R Z518 u15 15)⟩,⟨(R u96 Z1641 96),(R Z5231 u93 93),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6106 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R Z7051 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z749,Z4708,Z749,Z749⟩,⟨(R u53 Z1888 53),(R (R Z5405 u90 90) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),Z6378,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3637,(R Z7187 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3907,Z7405,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5027 u15 15) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2126 121),(R (R Z5581 u93 93) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z6734 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u103 Z316 103),Z4240,Z7562,(R u103 Z316 103)⟩,⟨(R Z1310 u30 30),(R (R Z5135 u86 86) u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2345,(R Z5862 u126 126),Z2345,Z2345⟩,⟨(R Z3232 u64 64),Z6905,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4484,Z7787,(R u4 Z563 4)⟩,⟨(R u1 Z1677 1),Z5298,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2611,Z6170,Z2611,Z2611⟩,⟨Z3470,(R Z7078 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4905 u15 15) u86 86) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R (R Z5426 u91 91) u93 93),Z1937,Z1937⟩,⟨(R u117 Z2750 117),(R Z6448 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3726,Z7220,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4086 u15 15),Z7432,(R u4 Z157 4)⟩,⟨Z1135,(R Z5050 u15 15),Z1135,Z1135⟩,⟨Z2194,(R Z5685 u126 126),Z2194,Z2194⟩,⟨(R u121 Z2941 121),Z6773,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4303 u90 90) u124 124),(R Z7622 u64 64),(R u4 Z353 4)⟩,⟨Z1398,(R Z5186 u86 86),Z1398,Z1398⟩,⟨Z2413,Z5970,Z2413,Z2413⟩,⟨Z3261,Z6948,Z3261,Z3261⟩⟩,⟨⟨(R u78 Z627 78),Z4600,Z7821,(R u78 Z627 78)⟩,⟨Z1761,(R (R Z5319 u90 90) u91 91),Z1761,Z1761⟩,⟨Z2668,Z6246,Z2668,Z2668⟩,⟨Z3534,(R Z7110 u74 74),Z3534,Z3534⟩⟩,⟨⟨Z890,(R Z4929 u15 15),Z890,Z890⟩,⟨Z1969,(R (R Z5479 u91 91) u126 126),Z1969,Z1969⟩,⟨(R u117 Z2785 117),Z6518,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3780,Z7266,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R Z7319 u64 64),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R (R Z4957 u15 15) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2028 103),(R (R Z5508 u91 91) u126 126),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2875,Z6646,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z186 1),(R Z4119 u15 15),Z7472,(R u1 Z186 1)⟩,⟨Z1176,(R (R Z5080 u86 86) u90 90),Z1176,Z1176⟩,⟨Z2236,(R Z5808 u124 124),Z2236,Z2236⟩,⟨(R u57 Z3012 57),Z6823,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4358 u91 91) u124 124),(R Z7672 u64 64),(R u65 Z427 65)⟩,⟨(R u96 Z1587 96),(R Z5214 u91 91),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u48 Z2472 48),Z6054,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3373,(R Z7030 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z734,Z4674,(R Z7852 u64 64),Z734⟩,⟨(R u68 Z1848 68),(R Z5362 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,Z6330,Z2715,Z2715⟩,⟨Z3589,(R (R Z7157 u64 64) u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7376 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z4978 u15 15) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2082 u112 112),(R Z5562 u93 93),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2905,(R Z6700 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R Z250 u14 14),(R Z4198 u93 93),Z7518,(R Z250 u14 14)⟩,⟨(R u96 Z1213 96),(R (R Z5101 u86 86) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2295,(R Z5832 u124 124),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6880 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z541,(R Z4401 u93 93),Z7721,Z541⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5249,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2581,(R Z6122 u74 74),Z2581,Z2581⟩,⟨Z3420,(R Z7062 u74 74),Z3420,Z3420⟩⟩,⟨⟨Z753,Z4718,Z753,Z753⟩,⟨(R u117 Z1905 117),(R (R Z5409 u90 90) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),(R Z6398 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3645,Z7191,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4049 u15 15) u86 86),Z7412,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5032 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2167 106),(R (R Z5585 u93 93) u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2929 57),(R Z6746 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u103 Z327 103),(R Z4248 u126 126),Z7576,(R u103 Z327 103)⟩,⟨Z1344,(R Z5159 u86 86),Z1344,Z1344⟩,⟨(R u48 Z2350 48),(R (R Z5866 u124 124) u126 126),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3237,Z6915,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z580 68),Z4500,Z7792,(R u68 Z580 68)⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨Z2635,Z6190,Z2635,Z2635⟩,⟨Z3486,(R Z7083 u74 74),Z3486,Z3486⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4912 u15 15) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1946,(R (R Z5430 u91 91) u93 93),Z1946,Z1946⟩,⟨(R u53 Z2754 53),Z6466,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3737,Z7227,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4091 u15 15),Z7439,(R u68 Z162 68)⟩,⟨Z1146,(R (R (R Z5054 u15 15) u124 124) u126 126),Z1146,Z1146⟩,⟨Z2204,(R Z5696 u126 126),Z2204,Z2204⟩,⟨(R u121 Z2945 121),Z6780,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4314 u91 91) u93 93),(R Z7632 u64 64),(R u68 Z367 68)⟩,⟨Z1418,(R (R (R Z5190 u86 86) u124 124) u126 126),Z1418,Z1418⟩,⟨(R u103 Z2442 103),Z5986,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3317,Z6964,Z3317,Z3317⟩⟩,⟨⟨Z638,(R Z4610 u124 124),(R Z7829 u64 64),Z638⟩,⟨Z1789,(R (R (R Z5325 u90 90) u91 91) u126 126),Z1789,Z1789⟩,⟨Z2675,Z6266,Z2675,Z2675⟩,⟨Z3546,(R (R Z7117 u64 64) u74 74),Z3546,Z3546⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4934 u15 15) u124 124),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1974,(R Z5484 u91 91),Z1974,Z1974⟩,⟨(R u53 Z2808 53),Z6570,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3787,(R Z7277 u64 64),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,Z7341,(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R (R Z4962 u15 15) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u48 Z2044 48),(R Z5527 u93 93),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2883 u64 64),Z6658,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4130 u86 86) u91 91),(R Z7482 u64 64),(R u65 Z202 65)⟩,⟨Z1180,(R (R (R Z5085 u86 86) u90 90) u124 124),Z1180,Z1180⟩,⟨Z2240,(R Z5812 u126 126),Z2240,Z2240⟩,⟨(R u121 Z3036 121),(R Z6828 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4364 u91 91) u126 126),(R Z7677 u64 64),(R Z436 u74 74)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5219 u91 91) u124 124),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6078,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3380,(R Z7037 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z741,(R Z4686 u126 126),Z741,Z741⟩,⟨(R u68 Z1857 68),(R Z5389 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),(R Z6346 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3595,(R Z7167 u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3879,(R Z7391 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4999 u15 15) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2102 57),(R Z5572 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2909,(R Z6710 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z263 78),Z4217,(R Z7538 u64 64),(R u78 Z263 78)⟩,⟨(R u96 Z1226 96),(R (R Z5109 u86 86) u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2316,(R Z5836 u124 124),Z2316,Z2316⟩,⟨(R Z3179 u64 64),(R Z6893 u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z546,(R Z4408 u93 93),(R Z7729 u64 64),Z546⟩,⟨(R u96 Z1649 96),Z5280,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2599,(R Z6142 u74 74),Z2599,Z2599⟩,⟨Z3427,(R Z7068 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z757,(R (R Z4724 u124 124) u126 126),Z757,Z757⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5414 u90 90),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2741 117),Z6418,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3671,Z7198,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4058 u15 15) u90 90),Z7417,(R u4 Z144 4)⟩,⟨(R Z1098 u30 30),(R Z5042 u15 15),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 Z2183 106),Z5676,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2933 121),Z6752,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4258 u90 90) u93 93),(R Z7587 u64 64),(R u4 Z339 4)⟩,⟨Z1353,(R Z5171 u86 86),Z1353,Z1353⟩,⟨(R u106 Z2379 106),(R Z5870 u124 124),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3245,Z6933,Z3245,Z3245⟩⟩,⟨⟨(R Z595 u74 74),(R Z4506 u126 126),(R Z7796 u64 64),(R Z595 u74 74)⟩,⟨(R Z1736 u42 42),(R Z5307 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2659,Z6214,Z2659,Z2659⟩,⟨Z3495,(R Z7093 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4918 u15 15) u86 86) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R Z5449 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2758 53),Z6486,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3756,Z7235,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4102 u15 15),Z7453,(R u68 Z166 68)⟩,⟨Z1153,(R (R Z5059 u86 86) u93 93),Z1153,Z1153⟩,⟨Z2213,(R Z5702 u124 124),Z2213,Z2213⟩,⟨(R u57 Z2950 57),Z6785,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4334 u91 91),Z7641,(R u68 Z378 68)⟩,⟨Z1459,(R (R Z5194 u90 90) u93 93),Z1459,Z1459⟩,⟨Z2446,Z6006,Z2446,Z2446⟩,⟨Z3327,Z6978,Z3327,Z3327⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4620,Z7838,(R u94 (R u78 Z681 78) 94)⟩,⟨Z1815,(R (R Z5332 u90 90) u93 93),Z1815,Z1815⟩,⟨Z2681,Z6282,Z2681,Z2681⟩,⟨Z3564,(R (R Z7127 u64 64) u74 74),Z3564,Z3564⟩⟩,⟨⟨Z924,(R (R (R Z4938 u15 15) u90 90) u93 93),Z924,Z924⟩,⟨(R u103 Z2007 103),(R Z5494 u91 91),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2821 53),(R Z6598 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3797,Z7287,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,Z7351,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z4967 u15 15) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u48 Z2050 48),(R Z5531 u93 93),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2891,(R Z6670 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z212 65),(R Z4175 u86 86),(R Z7487 u64 64),(R u65 Z212 65)⟩,⟨Z1186,(R (R Z5090 u86 86) u91 91),Z1186,Z1186⟩,⟨(R u48 Z2248 48),(R Z5816 u126 126),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3072,Z6850,Z3072,Z3072⟩⟩,⟨⟨Z493,(R Z4368 u91 91),(R Z7684 u64 64),Z493⟩,⟨(R u96 Z1637 96),(R Z5226 u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6094,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3386,(R Z7044 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z745,(R Z4698 u124 124),Z745,Z745⟩,⟨(R u68 Z1863 68),(R (R Z5395 u90 90) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),Z6358,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3620,Z7173,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3883,Z7399,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R Z5023 u15 15),Z1018,Z1018⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5577 u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2917 57),Z6725,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4230,(R Z7545 u64 64),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1242 57),(R (R (R Z5113 u86 86) u93 93) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2321,Z5856,Z2321,Z2321⟩,⟨(R Z3183 u30 30),(R (R Z6900 u64 64) u74 74),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4418 u93 93),Z7783,(R u4 Z555 4)⟩,⟨(R u96 Z1657 96),Z5284,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2607,(R Z6158 u74 74),Z2607,Z2607⟩,⟨Z3443,(R Z7073 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z4730 u126 126),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1929,(R (R Z5419 u91 91) u93 93),Z1929,Z1929⟩,⟨(R u117 Z2745 117),Z6438,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3716,Z7204,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4064 u15 15) u91 91),Z7425,(R u4 Z152 4)⟩,⟨Z1130,(R Z5046 u15 15),Z1130,Z1130⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5681,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z2937 121),Z6762,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4290 u90 90),(R Z7604 u64 64),(R u4 Z346 4)⟩,⟨Z1365,(R (R Z5181 u86 86) u126 126),Z1365,Z1365⟩,⟨Z2401,Z5954,Z2401,Z2401⟩,⟨Z3257,Z6940,Z3257,Z3257⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4512,(R Z7807 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u106 Z1749 106),(R Z5311 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2663,(R Z6230 u64 64),Z2663,Z2663⟩,⟨Z3506,(R Z7103 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z882,(R (R Z4922 u15 15) u91 91),Z882,Z882⟩,⟨Z1964,(R Z5475 u91 91),Z1964,Z1964⟩,⟨(R u53 Z2762 53),Z6502,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3763,Z7246,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4107 u15 15),Z7458,(R u68 Z170 68)⟩,⟨Z1160,(R Z5068 u86 86),Z1160,Z1160⟩,⟨Z2221,(R Z5707 u126 126),Z2221,Z2221⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6790,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4339 u91 91),Z7657,(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R Z5203 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2456 48),Z6022,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3341,Z6990,Z3341,Z3341⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4634,(R Z7842 u64 64),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u4 Z1827 4),(R (R (R Z5337 u90 90) u93 93) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,Z6294,Z2693,Z2693⟩,⟨Z3572,(R Z7143 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z938,(R (R Z4946 u15 15) u90 90),Z938,Z938⟩,⟨(R u103 Z2012 103),(R (R Z5500 u91 91) u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2836 117),Z6614,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3808,(R Z7292 u64 64),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R Z7306 u64 64),(R u1 Z9 1)⟩,⟨Z956,(R (R Z4951 u15 15) u90 90),Z956,Z956⟩,⟨(R u103 Z2025 103),(R Z5505 u91 91),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2847 117),Z6634,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z175,(R (R Z4114 u15 15) u126 126),Z7466,Z175⟩,⟨Z1167,(R (R (R Z5073 u86 86) u90 90) u91 91),Z1167,Z1167⟩,⟨Z2230,Z5802,Z2230,Z2230⟩,⟨(R u57 Z3003 57),Z6807,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4354 u91 91),Z7665,(R u1 Z402 1)⟩,⟨Z1568,(R (R Z5208 u91 91) u93 93),Z1568,Z1568⟩,⟨(R u48 Z2465 48),Z6042,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3357,(R Z7015 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4646,Z7849,(R u78 (R Z700 u74 74) 78)⟩,⟨(R u4 Z1836 4),(R Z5357 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,Z6318,Z2705,Z2705⟩,⟨Z3583,(R (R Z7151 u64 64) u74 74),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R Z7369 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z4975 u15 15) u93 93),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2066 103),(R (R Z5557 u93 93) u126 126),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2902,(R Z6688 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z225,(R Z4190 u90 90),Z7510,Z225⟩,⟨(R Z1203 u32 32),(R (R Z5098 u86 86) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2270 106),(R Z5829 u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6872,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z526,(R Z4390 u93 93),(R Z7704 u64 64),Z526⟩,⟨(R u96 Z1642 96),(R (R Z5232 u93 93) u124 124),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2560,(R Z6110 u74 74),Z2560,Z2560⟩,⟨Z3415,(R (R Z7052 u64 64) u74 74),Z3415,Z3415⟩⟩,⟨⟨Z750,(R Z4714 u126 126),Z750,Z750⟩,⟨(R u53 Z1891 53),(R (R Z5406 u90 90) u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),Z6382,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3641,Z7188,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3914 u91 91),Z7409,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1039 53),(R Z5028 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 Z2128 121),(R (R Z5582 u93 93) u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R Z6736 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4242 u124 124),(R Z7563 u64 64),(R u103 Z317 103)⟩,⟨(R Z1311 u30 30),(R (R Z5136 u86 86) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2346,(R Z5863 u124 124),Z2346,Z2346⟩,⟨(R Z3233 u64 64),Z6906,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4490,Z7788,(R u4 Z564 4)⟩,⟨(R u65 Z1689 65),Z5299,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6174,Z2613,Z2613⟩,⟨Z3471,(R Z7079 u74 74),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4906 u15 15) u86 86) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1939,(R (R Z5427 u91 91) u93 93),Z1939,Z1939⟩,⟨(R u117 Z2751 117),Z6450,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3729,Z7221,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4087 u15 15),(R Z7433 u64 64),(R u4 Z158 4)⟩,⟨Z1137,(R (R Z5051 u15 15) u124 124),Z1137,Z1137⟩,⟨Z2196,Z5686,Z2196,Z2196⟩,⟨(R u121 Z2942 121),Z6777,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4306 u90 90) u126 126),(R Z7626 u64 64),(R u68 Z361 68)⟩,⟨Z1403,(R (R Z5187 u86 86) u124 124),Z1403,Z1403⟩,⟨(R u103 Z2438 103),Z5974,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3263,Z6953,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z629 78),Z4604,(R Z7822 u64 64),(R u78 Z629 78)⟩,⟨Z1765,(R (R Z5321 u90 90) u91 91),Z1765,Z1765⟩,⟨Z2671,Z6250,Z2671,Z2671⟩,⟨Z3540,(R Z7112 u74 74),Z3540,Z3540⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4931 u15 15),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1971,(R Z5480 u91 91),Z1971,Z1971⟩,⟨(R (R Z2805 u86 86) u126 126),Z6521,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3783,Z7270,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,Z7321,(R u1 Z13 1)⟩,⟨(R Z968 u91 91),(R (R Z4958 u15 15) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2029 103),(R Z5523 u93 93),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2878,(R Z6650 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z188 1),(R Z4120 u15 15),(R Z7473 u64 64),(R u1 Z188 1)⟩,⟨Z1177,(R (R Z5082 u86 86) u90 90),Z1177,Z1177⟩,⟨Z2237,(R Z5809 u126 126),Z2237,Z2237⟩,⟨(R u57 Z3013 57),Z6825,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4359 u91 91) u124 124),Z7674,(R u65 Z428 65)⟩,⟨(R u96 Z1588 96),(R Z5216 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6058,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3375,(R Z7033 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z735,Z4676,Z735,Z735⟩,⟨(R u68 Z1851 68),(R Z5382 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2716 u124 124),Z6334,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3591,(R Z7161 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R Z7382 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z4993 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2083,(R (R Z5563 u93 93) u124 124),Z2083,Z2083⟩,⟨Z2906,Z6702,Z2906,Z2906⟩⟩,⟨⟨Z251,(R Z4200 u93 93),Z7520,Z251⟩,⟨Z1215,(R (R Z5103 u86 86) u93 93),Z1215,Z1215⟩,⟨Z2299,(R Z5833 u126 126),Z2299,Z2299⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6882 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4402 u93 93),(R Z7722 u64 64),(R Z543 u91 91)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5255 u124 124),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2582,(R Z6126 u74 74),Z2582,Z2582⟩,⟨Z3422,(R Z7065 u74 74),Z3422,Z3422⟩⟩,⟨⟨Z754,Z4719,Z754,Z754⟩,⟨(R u117 Z1907 117),(R Z5411 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z6402,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3647,Z7193,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4052 u15 15) u86 86),Z7414,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5033 u15 15) u124 124),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u106 Z2173 106),(R (R Z5586 u93 93) u126 126),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2930 121),(R (R Z6747 u64 64) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z328,Z4250,(R Z7577 u64 64),Z328⟩,⟨Z1346,(R (R Z5163 u86 86) u126 126),Z1346,Z1346⟩,⟨(R u48 Z2351 48),(R Z5867 u124 124),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3242,(R Z6916 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u68 Z581 68),(R Z4502 u124 124),(R Z7793 u64 64),(R u68 Z581 68)⟩,⟨Z1724,(R Z5304 u124 124),Z1724,Z1724⟩,⟨Z2637,Z6202,Z2637,Z2637⟩,⟨Z3489,(R Z7084 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4913 u15 15) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1948,(R Z5445 u91 91),Z1948,Z1948⟩,⟨(R u53 Z2755 53),Z6470,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3738,Z7230,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4092 u15 15),Z7440,(R u68 Z163 68)⟩,⟨Z1148,(R (R Z5055 u15 15) u124 124),Z1148,Z1148⟩,⟨Z2207,Z5697,Z2207,Z2207⟩,⟨Z2946,Z6781,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z372 68),(R Z4322 u91 91),Z7635,(R u68 Z372 68)⟩,⟨(R Z1419 u32 32),(R (R Z5191 u86 86) u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2443,Z5994,Z2443,Z2443⟩,⟨Z3319,(R Z6970 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z640,(R Z4612 u124 124),(R Z7831 u64 64),Z640⟩,⟨(R Z1790 u39 39),(R (R Z5326 u90 90) u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2677,Z6270,Z2677,Z2677⟩,⟨Z3548,(R Z7122 u74 74),Z3548,Z3548⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R Z4935 u15 15) u126 126),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1975,(R (R Z5485 u91 91) u124 124),Z1975,Z1975⟩,⟨(R u53 Z2810 53),Z6578,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3789,Z7281,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R Z7342 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4963 u15 15) u91 91) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u48 Z2045 48),(R Z5528 u93 93),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2884 u64 64),Z6662,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4134 u86 86) u93 93),Z7483,(R u65 Z206 65)⟩,⟨Z1181,(R (R (R Z5086 u86 86) u90 90) u126 126),Z1181,Z1181⟩,⟨Z2241,Z5813,Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z6833,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4365 u91 91),Z7679,(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5220 u91 91) u126 126),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2507,Z6082,Z2507,Z2507⟩,⟨Z3382,(R Z7038 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z742,(R Z4688 u126 126),Z742,Z742⟩,⟨(R u68 Z1859 68),(R Z5392 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),(R Z6348 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3596,(R (R Z7169 u64 64) u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3880,(R Z7394 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5000 u15 15) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5574 u93 93) u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2910,(R Z6712 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z269 78),Z4219,Z7540,(R u78 Z269 78)⟩,⟨(R u96 Z1228 96),(R (R Z5110 u86 86) u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2318,(R Z5837 u126 126),Z2318,Z2318⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6894 u74 74),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4410 u93 93) u124 124),(R Z7731 u64 64),(R u4 Z548 4)⟩,⟨(R u96 Z1650 96),Z5281,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2600,(R Z6146 u74 74),Z2600,Z2600⟩,⟨Z3428,(R Z7069 u74 74),Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z4726 u124 124),Z758,Z758⟩,⟨(R u117 Z1914 117),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z6422,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3675,Z7200,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4061 u15 15) u91 91),Z7421,(R u4 Z145 4)⟩,⟨(R Z1100 u30 30),(R Z5043 u15 15),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z5677 u124 124),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2934 121),Z6753,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4266 u90 90),Z7599,(R u4 Z340 4)⟩,⟨Z1358,(R Z5178 u86 86),Z1358,Z1358⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5871 u126 126),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3246,Z6934,Z3246,Z3246⟩⟩,⟨⟨Z599,(R Z4508 u126 126),Z7801,Z599⟩,⟨(R Z1738 u42 42),(R Z5308 u126 126),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2660,Z6218,Z2660,Z2660⟩,⟨Z3498,(R (R Z7094 u64 64) u74 74),Z3498,Z3498⟩⟩,⟨⟨Z859,(R (R (R Z4919 u15 15) u86 86) u126 126),Z859,Z859⟩,⟨Z1961,(R (R Z5452 u91 91) u126 126),Z1961,Z1961⟩,⟨(R u53 Z2759 53),(R Z6490 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3758,(R Z7237 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4104 u15 15),Z7455,(R u68 Z167 68)⟩,⟨Z1155,(R Z5064 u86 86),Z1155,Z1155⟩,⟨Z2216,Z5704,Z2216,Z2216⟩,⟨(R u57 Z2951 57),Z6786,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4335 u91 91),(R Z7642 u64 64),(R u68 Z379 68)⟩,⟨(R Z1469 u30 30),(R Z5199 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u103 Z2447 103),Z6010,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3331,Z6980,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z682 78),Z4626,(R Z7839 u64 64),(R u78 Z682 78)⟩,⟨Z1818,(R (R Z5334 u90 90) u93 93),Z1818,Z1818⟩,⟨Z2683,Z6286,Z2683,Z2683⟩,⟨Z3566,(R Z7139 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z926,(R (R Z4940 u15 15) u90 90),Z926,Z926⟩,⟨(R u103 Z2008 103),(R (R Z5497 u91 91) u126 126),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2833 117),Z6602,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3801,Z7288,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R Z7352 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R Z4970 u15 15) u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2053 u39 39),(R Z5551 u93 93),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2893,Z6677,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4178 u86 86) u124 124),(R Z7488 u64 64),(R u65 Z213 65)⟩,⟨Z1189,(R (R Z5093 u86 86) u91 91),Z1189,Z1189⟩,⟨(R u48 Z2249 48),Z5823,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3073 u64 64),(R Z6855 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4374 u93 93),(R Z7686 u64 64),(R Z514 u15 15)⟩,⟨(R u96 Z1638 96),(R Z5227 u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3388,(R Z7046 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z746,(R Z4700 u124 124),Z746,Z746⟩,⟨(R u68 Z1864 68),(R Z5396 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2727 53),Z6366,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3632,Z7181,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,Z7400,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z5024 u15 15),Z1023,Z1023⟩,⟨(R u121 Z2121 121),(R (R Z5578 u93 93) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),(R Z6730 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z304 u39 39),Z4234,Z7555,(R Z304 u39 39)⟩,⟨(R u57 Z1248 57),(R (R Z5114 u86 86) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,Z5859,Z2325,Z2325⟩,⟨Z3211,Z6902,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z557 4),(R Z4419 u93 93),Z7784,(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),(R Z5289 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z6162 u74 74),Z2608,Z2608⟩,⟨Z3445,(R Z7074 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u96 Z790 96),(R Z4731 u126 126),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1931,(R (R Z5422 u91 91) u93 93),Z1931,Z1931⟩,⟨(R u117 Z2747 117),Z6442,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3718,Z7209,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4066 u15 15) u93 93),Z7426,(R u4 Z153 4)⟩,⟨Z1131,(R Z5047 u15 15),Z1131,Z1131⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5682,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 Z2938 121),(R Z6763 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4291 u90 90),Z7606,(R u4 Z347 4)⟩,⟨Z1367,(R Z5182 u86 86),Z1367,Z1367⟩,⟨(R u48 Z2402 48),(R Z5958 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3258,Z6944,Z3258,Z3258⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4590,(R Z7811 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1750,(R Z5312 u126 126),Z1750,Z1750⟩,⟨Z2665,Z6234,Z2665,Z2665⟩,⟨Z3528,(R Z7105 u74 74),Z3528,Z3528⟩⟩,⟨⟨Z885,(R (R Z4923 u15 15) u93 93),Z885,Z885⟩,⟨Z1965,(R Z5476 u91 91),Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z6506,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3775,(R Z7247 u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4108 u15 15),Z7459,(R u68 Z171 68)⟩,⟨Z1161,(R Z5069 u86 86),Z1161,Z1161⟩,⟨Z2222,Z5792,Z2222,Z2222⟩,⟨Z2999,Z6791,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z392 1),(R Z4340 u91 91),(R Z7659 u64 64),(R u1 Z392 1)⟩,⟨Z1473,(R Z5204 u90 90),Z1473,Z1473⟩,⟨(R u48 Z2458 48),(R Z6026 u64 64),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3351,(R Z6991 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4636,(R Z7845 u64 64),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u4 Z1828 4),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2695,Z6298,Z2695,Z2695⟩,⟨Z3574,(R (R Z7144 u64 64) u74 74),Z3574,Z3574⟩⟩,⟨⟨Z940,(R (R Z4947 u15 15) u90 90),Z940,Z940⟩,⟨(R u103 Z2013 103),(R (R Z5501 u91 91) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2843 117),Z6618,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3809,Z7296,Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30707 ok30707)
