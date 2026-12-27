import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s28699 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 846758097833033748) (lf 90117)) (node (lf 125906229469349) (lf 1135032458745249797) (lf 125906229469349) (lf 125906229469349)) (node (lf 12396644407632368042000) (lf 9371927873127721943092) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941677) (lf 1130524463487221792) (lf 1941677) (lf 1941677))) (node (node (lf 1646737) (lf 117653515763717) (lf 828746997992718362) (lf 1646737)) (node (lf 1062952877763674276) (lf 126450682937372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53332287348761) (lf 1116994970222952506) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007269) (lf 1044959921408114758) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 837768490630152197) (lf 990882084149510180) (lf 12013723795)) (node (lf 16711622837) (lf 94563235102764) (lf 16711622837) (lf 16711622837)) (node (lf 12913288357932669026382) (lf 1026940568519524430) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 8389599329) (lf 8117288045344570212364) (lf 8389599329) (lf 8389599329))) (node (node (lf 33537051025421) (lf 1144016568994218042) (lf 882808885621538876) (lf 33537051025421)) (node (lf 98530627489893313900199942) (lf 963865983540903982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 124803965501452) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 6125057700878335901710) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3539307) (lf 972858889278570516) (lf 1597575)) (node (lf 783718705347707014) (lf 810742494416699420) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14832836819) (lf 119859250413626) (lf 14832836819) (lf 14832836819)) (node (lf 17114718383) (lf 1022420480646676518) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624369291) (lf 139646432673797) (lf 6789140497428692369440) (lf 13624369291)) (node (lf 1071952929991475342) (lf 1026943867054456860) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16711950553) (lf 9150566947541339553850) (lf 16711950553) (lf 16711950553)) (node (lf 1144050661371723990) (lf 6124958620587021942796) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10256777027746147745798) (lf 1144013269854748677) (lf 8117414160427787976742) (lf 10256777027746147745798)) (node (lf 1126003273486385306) (lf 9298122878036193493036) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510338137) (lf 9298140915524447191126) (lf 6510338137) (lf 6510338137)) (node (lf 3326221) (lf 936825693676109836) (lf 3326221) (lf 3326221))) (node (node (lf 10805797015) (lf 117653516173317) (lf 999913472794427454) (lf 10805797015)) (node (lf 7047028805) (lf 8486511175887282241582) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 1130512367651176462) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506491) (lf 7305739393590442262542) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3506557) (lf 846759197344661526) (lf 1613957)) (node (lf 11342766245) (lf 1026919677798285340) (lf 11342766245) (lf 11342766245)) (node (lf 1098997070428668052) (lf 14630469710) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 811059) (lf 138001997414448) (lf 811059) (lf 811059))) (node (node (lf 9961593089371192508422) (lf 1026915281966759980) (lf 882793492458749984) (lf 9961593089371192508422)) (node (lf 31339638464533) (lf 783720898263105580) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439131) (lf 139646433083468) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521802424) (lf 666609714825691148) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3825475609) (lf 15033491552) (lf 1044936275599491120) (lf 3825475609)) (node (lf 16980091067) (lf 810743595539005486) (lf 16980091067) (lf 16980091067)) (node (lf 123710025179345) (lf 9150612001129799385178) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 1044912086343729164) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777233) (lf 1008923973335646294) (lf 53328528777233) (lf 53328528777233)) (node (lf 5302231115) (lf 123157382692916) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 1022418280549646358) (lf 909421) (lf 909421)) (node (lf 3440973) (lf 8191345238716696985614) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598033) (lf 94566925828124) (lf 7674566195271317061658) (lf 598033)) (node (lf 12550758563) (lf 963872580610506780) (lf 12550758563) (lf 12550758563)) (node (lf 122610110881943) (lf 125359358771296) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 138001997414462) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 95666571952174) (lf 90164114620452) (lf 5436219409)) (node (lf 134702591025317) (lf 117659287601196) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441746460) (lf 1135032458745249868) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 139104127525053) (lf 6789095450437302304780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 50031738724379) (lf 963872580610506757) (lf 972885277557686320) (lf 50031738724379)) (node (lf 13356277955) (lf 138550143057966) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 9372081021903331885156) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 8191020979543525720078) (lf 3326241) (lf 3326241))) (node (node (lf 11476983971) (lf 1026940570734198874) (lf 11476983971) (lf 11476983971)) (node (lf 100344827885064449117683724) (lf 1144013269854945332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958091) (lf 1022407286104293408) (lf 1958091) (lf 1958091)) (node (lf 3342681) (lf 8559982885914686996500) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3359079) (lf 990873288056373268) (lf 155659)) (node (lf 8412526037914533249156) (lf 1144039658604183652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728595) (lf 9150611980239078457396) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1022408385884373028) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767374980) (lf 123151744991237) (lf 8117414153830718210074) (lf 7379454317793767374980)) (node (lf 1062952877763625100) (lf 981902372551442460) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12691900407449987498056) (lf 1026922976333381690) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8523817079) (lf 1044959922079203408) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 963869285229969460) (lf 8191237164420267802660) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1116987273641558060) (lf 1531963) (lf 1531963)) (node (lf 15101321431) (lf 1135030259721961550) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 738667308863750156) (lf 3416479) (lf 3416479))) (node (node (lf 33537319477269) (lf 123151745384453) (lf 1044938474622795836) (lf 33537319477269)) (node (lf 963880284776317062) (lf 1135002771931119662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407277777095) (lf 972854491970469900) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391797) (lf 8191093037137563779086) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3424627) (lf 8191291198819703324692) (lf 1335443)) (node (lf 1035923583015338118) (lf 963864884028997660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832836805) (lf 136351925076026) (lf 14832836805) (lf 14832836805)) (node (lf 130857723298000) (lf 1022435873809694758) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 24740957921293) (lf 810742499852582956) (lf 8117315077937450762272) (lf 24740957921293)) (node (lf 1369121227708629008) (lf 1035953265466703900) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9150593986187843141784) (lf 9298167921729048674362) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8120901689) (lf 7674485122781442850828) (lf 8120901689) (lf 8120901689))) (node (node (lf 118207768879251) (lf 12483354682) (lf 972868784883220518) (lf 118207768879251)) (node (lf 33539064504365) (lf 9150566939844758159404) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338081) (lf 9371954913417183887446) (lf 6510338081) (lf 6510338081)) (node (lf 3260687) (lf 1044912086343614476) (lf 3260687) (lf 3260687))) (node (node (lf 14966595735) (lf 119855693643854) (lf 1044956066809086014) (lf 14966595735)) (node (lf 13490512069) (lf 9371972905825460846638) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 1022401787740766228) (lf 15638257893) (lf 15638257893)) (node (lf 3547567) (lf 8117414147233648443406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3408255) (lf 8117414151631694954518) (lf 319495)) (node (lf 15637749925) (lf 1144013269854748700) (lf 15637749925) (lf 15637749925)) (node (lf 52232775721031) (lf 17046683726) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 124809468690480) (lf 2056437) (lf 2056437))) (node (node (lf 11745222795) (lf 1135001673023848492) (lf 990879885126254624) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956382669815962) (lf 1135024762163740748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024123) (lf 8191020978444014092300) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 15435874309) (lf 936852081955274800) (lf 10805780631)) (node (lf 16980091053) (lf 8412526041208705155118) (lf 16980091053) (lf 16980091053)) (node (lf 123709890896033) (lf 9298276025712291807322) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 7969930265536739541004) (lf 3244315) (lf 3244315))) (node (node (lf 1297089471455658000) (lf 1117010363385823237) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14698504387) (lf 837768491838160948) (lf 14698504387) (lf 14698504387)) (node (lf 909387) (lf 1022435872735952918) (lf 909387) (lf 909387)) (node (lf 3359055) (lf 7969669061156398088212) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605869320014184452) (lf 98965106622492) (lf 8560009910810986151962) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 1135009369000722460) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976631447) (lf 139653010145376) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 124809334456382) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 1008901982968873006) (lf 1044925280483147812) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 126455380754476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138553499295962) (lf 1144040757645852748) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548160517701820) (lf 7969687071156861091852) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14698111123) (lf 1008908580038639674) (lf 990910671452045360) (lf 14698111123)) (node (lf 1613893) (lf 7896044228741662457902) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 9372081032898448162936) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 6125012664882062114830) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 1144034161046044762) (lf 1351717) (lf 1351717)) (node (lf 52232238784583) (lf 1035926877187457076) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056363) (lf 137999447097376) (lf 2056363) (lf 2056363)) (node (lf 3473755) (lf 6936696429023057936404) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 8117396136133673811988) (lf 77978150488493595035746308)) (node (lf 10846892702916925472774) (lf 1135043454465704056) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1794259) (lf 9298194940028278063156) (lf 1794259) (lf 1794259)) (node (lf 8523735119) (lf 124805576114212) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 125353251864604) (lf 990876586591371290) (lf 1812062219)) (node (lf 34637904994319) (lf 1135024762163740700) (lf 34637904994319) (lf 34637904994319)) (node (lf 103972048137830297584074776) (lf 8043744288718243676218) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800663) (lf 1022439175968505948) (lf 8523800663) (lf 8523800663))) (node (node (lf 83417800140907063963435012) (lf 1008905279020367877) (lf 972868784883105830) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 981879282807193644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587355) (lf 1135033558256894030) (lf 17114587355) (lf 17114587355)) (node (lf 3211529) (lf 8117306059743079727116) (lf 3211529) (lf 3211529))) (node (node (lf 51131384602653) (lf 125353251864652) (lf 891820483057057854) (lf 51131384602653)) (node (lf 1035945575395639430) (lf 9150548926545760272430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805189808295) (lf 1130525561656688652) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178809) (lf 8117315068041846112270) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1089541) (lf 3449251) (lf 6125039690877872898070) (lf 1089541)) (node (lf 3825541159) (lf 1116987273641295900) (lf 3825541159) (lf 3825541159)) (node (lf 14564237461) (lf 14362001484) (lf 14564237461) (lf 14564237461)) (node (lf 958563) (lf 124806918242352) (lf 958563) (lf 958563))) (node (node (lf 81000834017446539126980612) (lf 837764092583575557) (lf 936836688792387616) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 1117019159478976540) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825608357357961290) (lf 9298276008120105762874) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456441) (lf 5534689831825006821388) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 14362001413) (lf 8117504232420335550502) (lf 1253401)) (node (lf 68723570860077) (lf 9371954890327439704108) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288977) (lf 9371981935014948159574) (lf 6510288977) (lf 6510288977)) (node (lf 3195157) (lf 846753699920838668) (lf 3195157) (lf 3195157))) (node (node (lf 14966546575) (lf 136348368306254) (lf 8560262136579375169606) (lf 14966546575)) (node (lf 14027399365) (lf 9298276001523035996206) (lf 14027399365) (lf 14027399365)) (node (lf 15638257833) (lf 1022420479438716948) (lf 15638257833) (lf 15638257833)) (node (lf 3260741) (lf 990869989521604622) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1368199) (lf 3539327) (lf 990874387568115734) (lf 1368199)) (node (lf 3154485291) (lf 14362001436) (lf 3154485291) (lf 3154485291)) (node (lf 103367511432038939215151174) (lf 136353804124246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 1022438074040942648) (lf 2056439) (lf 2056439))) (node (node (lf 2214731791) (lf 810743599364210734) (lf 8191246169420499304480) (lf 2214731791)) (node (lf 101716973740197) (lf 8043591158634331406380) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555816989) (lf 1117012562409111628) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072827) (lf 675616913140924428) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 16644104312) (lf 1044938474622779440) (lf 12416393365)) (node (lf 12685090977) (lf 11677564974) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976446263456) (lf 9298185957018279116896) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473693) (lf 8191345237617185357836) (lf 3473693) (lf 3473693))) (node (node (lf 1319057) (lf 1135024762768031830) (lf 1319057) (lf 1319057)) (node (lf 42336231399437) (lf 8264979113515059462196) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 1044959918186889238) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260753) (lf 693635709696950292) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384583) (lf 102258473926661) (lf 8191102050933888303130) (lf 1384583)) (node (lf 33538124849165) (lf 123151745384476) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191327264458147414166) (lf 139653412798566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 1022438074846249028) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 1026916381612605486) (lf 846766894060372004) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 837764093791649836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701915) (lf 981902372551442510) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457101795695841518534718) (lf 6051252709085342334988) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 981886983751221386) (lf 1026922978682372154) (lf 891813885987242040) (lf 981886983751221386)) (node (lf 11953940561512800755716) (lf 9150422825756193669166) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 134705812644037) (lf 1022399588180606988) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326247) (lf 8191048001141289992206) (lf 3326247) (lf 3326247))) (node (node (lf 88253503491431971867082756) (lf 1135030260326170720) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100949364644900102929465414) (lf 8043744285419708792884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 124805307678752) (lf 8389501029) (lf 8389501029)) (node (lf 3277151) (lf 8117288049742616723476) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 8191201126827155750932) (lf 1597573)) (node (lf 96218610196643) (lf 1144050653854679160) (lf 96218610196643) (lf 96218610196643)) (node (lf 14430134467) (lf 9372080995515052818484) (lf 14430134467) (lf 14430134467)) (node (lf 2089199) (lf 1022435873675477028) (lf 2089199) (lf 2089199))) (node (node (lf 11476770955) (lf 136348368306204) (lf 8117540254620284813338) (lf 11476770955)) (node (lf 130853629149350) (lf 1035947767908483100) (lf 130853629149350) (lf 130853629149350)) (node (lf 16711885015) (lf 9298122885732774887482) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 5534662810227242549260) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925139) (lf 1116991671687872517) (lf 7674674288259443916838) (lf 12147925139)) (node (lf 103916399648923) (lf 1144008871808450604) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690051153) (lf 1144052852273938510) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326217) (lf 8117315066942334484492) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736280084) (lf 138547391594572) (lf 972886377069330494) (lf 85837127663781805736280084)) (node (lf 5973286983) (lf 8412697177994545545262) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 124804099604494) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 936826793187737614) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3391869) (lf 8117288050842128351254) (lf 565253)) (node (lf 7046766629) (lf 1135002771930857500) (lf 7046766629) (lf 7046766629)) (node (lf 16443482261) (lf 16643981388) (lf 16443482261) (lf 16443482261)) (node (lf 974931) (lf 15234220080) (lf 974931) (lf 974931))) (node (node (lf 94567463469188) (lf 981879285692973100) (lf 1044923081459892256) (lf 94567463469188)) (node (lf 837768498751226002) (lf 1144050653250650140) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 104576584825607806998102042) (lf 119852807864396) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905641107641) (lf 6124985642184786214924) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5972893719) (lf 14630821978) (lf 936849882931986480) (lf 5972893719)) (node (lf 68723570810909) (lf 9298276000423524368428) (lf 68723570810909) (lf 68723570810909)) (node (lf 106389051217826615441096736) (lf 8486511200076538052698) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326229) (lf 936825693676224524) (lf 3326229) (lf 3326229))) (node (node (lf 122056529363086) (lf 981902372551442437) (lf 122056529363086) (lf 122056529363086)) (node (lf 15638077641) (lf 12080218164) (lf 15638077641) (lf 15638077641)) (node (lf 15638241449) (lf 1022405086409916438) (lf 15638241449) (lf 15638241449)) (node (lf 3260743) (lf 7969885230639977381902) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335877) (lf 1089543) (lf 6125039693076896153626) (lf 335877)) (node (lf 11611234467) (lf 15435874332) (lf 11611234467) (lf 11611234467)) (node (lf 119311441748167) (lf 125358956118106) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 1022435875286089788) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 837765192095219717) (lf 8191345248612301635616) (lf 3288473613)) (node (lf 99517816152213) (lf 9297969755648862617644) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057741) (lf 1135030259721961548) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 5903651734897633214476) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 17046741118) (lf 118753161887792) (lf 14564139161)) (node (lf 1507488) (lf 123156980039726) (lf 1507488) (lf 1507488)) (node (lf 843875) (lf 9298194966416557129828) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 666610813397794830) (lf 3211553) (lf 3211553))) (node (node (lf 15100813457) (lf 1144031962157006934) (lf 15100813457) (lf 15100813457)) (node (lf 51132727140365) (lf 981883680853688372) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 1130506870898262042) (lf 1941707) (lf 1941707)) (node (lf 3211609) (lf 7674539170375017906196) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384581) (lf 8926101532) (lf 84666556481562) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 139646433067036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798001593970114710) (lf 963872580610654266) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 1022438074980466758) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403094675) (lf 1144009971319816197) (lf 8560136017098110894116) (lf 10403094675)) (node (lf 1405189058262794264) (lf 8264979109117012951084) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 52232909938767) (lf 1117010363385823310) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555360443678942) (lf 6936696424625011425292) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 51129505521691) (lf 1135009369605242938) (lf 999900278654746680) (lf 51129505521691)) (node (lf 1026930679425286276) (lf 981880382318805038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229092) (lf 124803965386764) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506477) (lf 720654009865863182) (lf 3506477) (lf 3506477))) (node (node (lf 99517413499043) (lf 1035953267681312868) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712209) (lf 8412697181293080428596) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 1022431475360464928) (lf 8389500973) (lf 8389500973)) (node (lf 3490145) (lf 738671706910261268) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 81368021598228) (lf 155653)) (node (lf 125906229502117) (lf 1135032459349426276) (lf 125906229502117) (lf 125906229502117)) (node (lf 15101206729) (lf 8412724202890844700724) (lf 15101206729) (lf 15101206729)) (node (lf 16980484325) (lf 1022439171941974048) (lf 16980484325) (lf 16980484325))) (node (node (lf 1384601) (lf 117656804573212) (lf 8117396139432208695322) (lf 1384601)) (node (lf 1062944631225090188) (lf 136347495546908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882073) (lf 1135009369000869946) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 1022435876628267088) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 837768495663366196) (lf 999889283538468900) (lf 14161207443)) (node (lf 16711622825) (lf 963864884029259820) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 1117012562409111630) (lf 123710025195735) (lf 123710025195735)) (node (lf 211114689265784) (lf 8191075021639542636556) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 51129237069837) (lf 119852807847941) (lf 936852081955291196) (lf 51129237069837)) (node (lf 98531217821732469624815622) (lf 981880382318821422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 1022424876948422668) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260721) (lf 6936714440123032567822) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204363) (lf 3285391) (lf 990873288056487956) (lf 1204363)) (node (lf 8486285992611741450374) (lf 11543085084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564352197) (lf 123157785346106) (lf 14564352197) (lf 14564352197)) (node (lf 15906709713) (lf 137999849865254) (lf 15906709713) (lf 15906709713))) (node (node (lf 7453250302387237781643) (lf 139646903238684) (lf 738678303980027936) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 1035951066443415580) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711885001) (lf 9298140900131284402234) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 639588116121894924) (lf 2039929) (lf 2039929))) (node (node (lf 1252047977019793414) (lf 1144013270325116980) (lf 8191201136722760400934) (lf 1252047977019793414)) (node (lf 9224218816401005428890) (lf 9371909854331165917228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018337) (lf 9371927891819419615318) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 972854491231944716) (lf 3162383) (lf 3162383))) (node (node (lf 10805797007) (lf 117656670355534) (lf 990910671452045374) (lf 10805797007)) (node (lf 5973352521) (lf 9298167915131978907694) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498665) (lf 1130522263255973902) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522875) (lf 7969822180245194080270) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3539325) (lf 972859988790083606) (lf 1105927)) (node (lf 12416524455) (lf 1035926877187244060) (lf 12416524455) (lf 12416524455)) (node (lf 1098999269451923604) (lf 15033172046) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 679987) (lf 124808529051696) (lf 679987) (lf 679987))) (node (node (lf 9961593105863934074886) (lf 1116987273641295877) (lf 891800691847708704) (lf 9961593105863934074886)) (node (lf 33538661720085) (lf 7895990184446622285868) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675210) (lf 981902372551442508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531562716496056) (lf 7674512144379207122956) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5972959257) (lf 15301640197) (lf 103358254252080) (lf 5972959257)) (node (lf 139100906021045) (lf 810743595673223214) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025179297) (lf 9371972930014716657754) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 7674737324360576057356) (lf 3293463) (lf 3293463))) (node (node (lf 1297054836503805968) (lf 1026938371710943318) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5167996995) (lf 136351522422836) (lf 5167996995) (lf 5167996995)) (node (lf 893027) (lf 1022424877619511318) (lf 893027) (lf 893027)) (node (lf 3457357) (lf 5903633724897170210836) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335897) (lf 94567060045852) (lf 7969714100451206758426) (lf 335897)) (node (lf 12550758539) (lf 981886979388424220) (lf 12550758539) (lf 12550758539)) (node (lf 135804250415303) (lf 126458870415456) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 124808529051710) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 963865986695086126) (lf 936838887815643172) (lf 9731956877)) (node (lf 103915996881045) (lf 119858310889516) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305051) (lf 1144039658134208588) (lf 15101305051) (lf 15101305051)) (node (lf 1139548161054703836) (lf 6936669403027247153164) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10404368996933625331722) (lf 981886979388424197) (lf 972886377069330480) (lf 10404368996933625331722)) (node (lf 13624713411) (lf 139649654702126) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 9298276032309361573990) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 6051207674188580175886) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 1026940570868416602) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947084) (lf 963869282075787316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 1130493677161185312) (lf 1958059) (lf 1958059)) (node (lf 3359067) (lf 6125039689778361270292) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3408231) (lf 999880487445331988) (lf 286731)) (node (lf 8412526040113556504708) (lf 1144039658738401380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107619411) (lf 9298185932829023305780) (lf 6107619411) (lf 6107619411)) (node (lf 8523735143) (lf 124805575999524) (lf 8523735143) (lf 8523735143))) (node (node (lf 1138699) (lf 123154228576284) (lf 8191201130125690634266) (lf 1138699)) (node (lf 1433647) (lf 1008923970718318620) (lf 1433647) (lf 1433647)) (node (lf 12691792317210438467608) (lf 1116994970222968890) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147495) (lf 1130524467245318232) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 981883680853491717) (lf 828753594659766310) (lf 1220629)) (node (lf 34638710399003) (lf 1135001672419475500) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114603743) (lf 1144037459110920270) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 7231862344203410636812) (lf 3514795) (lf 3514795))) (node (node (lf 51129505521685) (lf 123154228576332) (lf 8117459208518689669180) (lf 51129505521685)) (node (lf 1035937878814244998) (lf 1144009971320078382) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805324288199) (lf 1022438071088152588) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424565) (lf 6936723447322287325198) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3506547) (lf 8117540251321749930004) (lf 1597587)) (node (lf 1384489) (lf 981879282806915100) (lf 1384489) (lf 1384489)) (node (lf 16443482329) (lf 138550948364346) (lf 16443482329) (lf 16443482329)) (node (lf 15973843152) (lf 1130522264866586662) (lf 15973843152) (lf 15973843152))) (node (node (lf 42334217805837) (lf 11543085061) (lf 828750296124882976) (lf 42334217805837)) (node (lf 1466419) (lf 1117018059967332380) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 9371954898024021098554) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 7969633027961332547596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429659287) (lf 1089612) (lf 990883183661137958) (lf 14429659287)) (node (lf 33539064504349) (lf 9298140892434703007788) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321753) (lf 9298185951520720978006) (lf 6510321753) (lf 6510321753)) (node (lf 3293455) (lf 828739301411323916) (lf 3293455) (lf 3293455))) (node (node (lf 14966595727) (lf 119855827861582) (lf 1044957166320730174) (lf 14966595727)) (node (lf 14027399367) (lf 9150620984139798331438) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 1022405086275698708) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424579) (lf 8191201123528620867598) (lf 3424579) (lf 3424579)))) (node (node (node (lf 581639) (lf 3441023) (lf 882787994900611094) (lf 581639)) (node (lf 15637881001) (lf 12482723868) (lf 15637881001) (lf 15637881001)) (node (lf 52232775720983) (lf 119861129461846) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 138003608223792) (lf 2007267) (lf 2007267))) (node (node (lf 783705509597364358) (lf 1135001673158066220) (lf 1044923081460006944) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 6862999537914772619308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810525) (lf 1144031961552699468) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 8559955859918876213260) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 15436128358) (lf 972880879511109680) (lf 12416393367)) (node (lf 1135011022429913260) (lf 9150395804158429397038) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709622460577) (lf 9372063002007264231514) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375389) (lf 8191291194421656813580) (lf 3375389) (lf 3375389))) (node (node (lf 1297089471455625232) (lf 1117010364258517078) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14698504331) (lf 837768491972378676) (lf 14698504331) (lf 14698504331)) (node (lf 909355) (lf 1022438071759241238) (lf 909355) (lf 909355)) (node (lf 3408207) (lf 8117243013746342936596) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1106053) (lf 229381) (lf 7969732114849716273178) (lf 1106053)) (node (lf 33538393350181) (lf 1144016568389681180) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804653068487) (lf 138553766936676) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131061) (lf 1022425980218163268) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940557) (lf 1008901983103090734) (lf 828752495550857252) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 136350985551916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 1135043453861691468) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 8117261023746805940236) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550627467) (lf 1008908580172857402) (lf 999920069864292400) (lf 12550627467)) (node (lf 55530505183301) (lf 8043618181331607306286) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598382910851810972958756) (lf 124805576613924) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227943) (lf 693632411162066958) (lf 3227943) (lf 3227943))) (node (node (lf 55528357437477) (lf 1026943869269082208) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535523106831) (lf 1116991671688085556) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 1022418281220735008) (lf 1663147) (lf 1663147)) (node (lf 3490139) (lf 720657308400746516) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 8191183112428646236180) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1135043454599921784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 9371981916323250487348) (lf 1728707) (lf 1728707)) (node (lf 8523735087) (lf 137999715647524) (lf 8523735087) (lf 8523735087))) (node (node (lf 2885804043) (lf 125353386082332) (lf 999883785980330010) (lf 2885804043)) (node (lf 34637770711055) (lf 1144031961552699420) (lf 34637770711055) (lf 34637770711055)) (node (lf 12691900407449987383320) (lf 8265105217603160948794) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 7986798679) (lf 1044959922884509788) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182728842672787832836) (lf 1008905281503756340) (lf 990883183661023270) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 1008900880974069804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587351) (lf 1144040757645852750) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 8191093036038052151308) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 136347495530501) (lf 972885277557686334) (lf 33537050976269)) (node (lf 1646665) (lf 9298122879135705120814) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1130485979371716622) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227961) (lf 8191102044336818536462) (lf 3227961) (lf 3227961)))) (node (node (node (lf 106501) (lf 3187075) (lf 720658406972850198) (lf 106501)) (node (lf 7046766631) (lf 1135001672419213340) (lf 7046766631) (lf 7046766631)) (node (lf 16443449493) (lf 14630469708) (lf 16443449493) (lf 16443449493)) (node (lf 958547) (lf 103360737280048) (lf 958547) (lf 958547))) (node (node (lf 774698310208405636) (lf 837764097616855084) (lf 972865486348222496) (lf 774698310208405636)) (node (lf 12148170899) (lf 1135033558256893980) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357961242) (lf 9372062984415078187066) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775325369) (lf 5682263784414951669772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1677910037) (lf 14362386518) (lf 8191345251910836518950) (lf 1677910037)) (node (lf 68723570860061) (lf 9150620983040286703660) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287299617) (lf 9298276023513268551766) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 8117414146134136815628) (lf 3227925) (lf 3227925))) (node (node (lf 14966513807) (lf 138546787237893) (lf 8560289158177139441734) (lf 14966513807)) (node (lf 14564270277) (lf 9372062977818008420398) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915977) (lf 1022424877485293588) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 999877188910563342) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 3244417) (lf 999881586957074454) (lf 1630343)) (node (lf 3959791659) (lf 14630469660) (lf 3959791659) (lf 3959791659)) (node (lf 103367511432038939215151126) (lf 138552827412566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 1130525564609478712) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 11677319173) (lf 7969930276531855818784) (lf 3288473615)) (node (lf 101716973740181) (lf 8264952087519248678956) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718605901) (lf 1135026961187029068) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 675616914080448524) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 16912449541) (lf 107756703432752) (lf 14563877013)) (node (lf 1540280) (lf 11677581358) (lf 1540280) (lf 1540280)) (node (lf 1013430876934635680) (lf 9371972933313251541088) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3490077) (lf 8560280119092047478796) (lf 3490077) (lf 3490077))) (node (node (lf 15100813457) (lf 1135024762902249558) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688525) (lf 9297996781644673400884) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 1022405086678351898) (lf 1958125) (lf 1958125)) (node (lf 3342673) (lf 6789095454835348815892) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646727) (lf 102263507337244) (lf 8560036932408750424090) (lf 1646727)) (node (lf 59926403915789) (lf 125351037075484) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061571222) (lf 138555109113976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980582645) (lf 1022439174357893188) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 1116988373152940037) (lf 7231970443788607258660) (lf 1812111379)) (node (lf 1515577) (lf 837764093925867564) (lf 1515577) (lf 1515577)) (node (lf 53332690001999) (lf 1008923970718318670) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204511772910) (lf 6125039685380314759180) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 18143888236565) (lf 1116994970222804997) (lf 936849882932035640) (lf 18143888236565)) (node (lf 13490495683) (lf 9297996778346138517550) (lf 13490495683) (lf 13490495683)) (node (lf 134705812644005) (lf 1022401787203895308) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375405) (lf 8559982882616152113166) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414891845003001860) (lf 1135030260460388448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644900102929465358) (lf 9150548929844295155764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693645) (lf 137999447212064) (lf 7315693645) (lf 7315693645)) (node (lf 3318163) (lf 8191075026037589147668) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 882786895388983316) (lf 1138823)) (node (lf 127004935774371) (lf 1144052852743716988) (lf 127004935774371) (lf 127004935774371)) (node (lf 14430134419) (lf 12482871354) (lf 14430134419) (lf 14430134419)) (node (lf 1958063) (lf 1130522264732368932) (lf 1958063) (lf 1958063))) (node (node (lf 13624254603) (lf 136348502523932) (lf 8191345245313766752282) (lf 13624254603)) (node (lf 1071952929991475342) (lf 1117012562409111580) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564384921) (lf 9371909862027747311674) (lf 14564384921) (lf 14564384921)) (node (lf 17114783975) (lf 5682236762817187397644) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147957909) (lf 1116991672560844852) (lf 7969822193439333613606) (lf 12147957909)) (node (lf 103916399583387) (lf 8043744281021662281772) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338141) (lf 8265123247394833252438) (lf 6510338141) (lf 6510338141)) (node (lf 3195149) (lf 828739301008605196) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736280076) (lf 138547525812300) (lf 999907975236206654) (lf 85837127663781805736280076)) (node (lf 7047028807) (lf 8486484154289517969454) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 124804099719182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 990869989521489934) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3416479) (lf 738672805482364950) (lf 1155205)) (node (lf 3825606697) (lf 12080021532) (lf 3825606697) (lf 3825606697)) (node (lf 1098999269854691524) (lf 16912449612) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 974899) (lf 16844832816) (lf 974899) (lf 974899))) (node (node (lf 94567664820356) (lf 1008900880973791237) (lf 8117396142730743578656) (lf 94567664820356)) (node (lf 1482805) (lf 1144052852273938460) (lf 1482805) (lf 1482805)) (node (lf 122610379350227) (lf 123151745400908) (lf 122610379350227) (lf 122610379350227)) (node (lf 136904835801273) (lf 666609713886167052) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214797333) (lf 14630838362) (lf 972878680487821360) (lf 2214797333)) (node (lf 68723570745373) (lf 9372062976718496792620) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212121) (lf 9298167939321234718810) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162391) (lf 972854491232059404) (lf 3162391) (lf 3162391))) (node (node (lf 122056529330318) (lf 981902375437156438) (lf 122056529330318) (lf 122056529330318)) (node (lf 15638143177) (lf 12080234548) (lf 15638143177) (lf 15638143177)) (node (lf 16712016073) (lf 1130494776001740822) (lf 16712016073) (lf 16712016073)) (node (lf 3342663) (lf 8560181040999756775438) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598021) (lf 9060319237) (lf 720660605996105754) (lf 598021)) (node (lf 12550774955) (lf 16643981340) (lf 12550774955) (lf 12550774955)) (node (lf 119311441748119) (lf 136354072559706) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 1130522266342981692) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 837765197128482862) (lf 747687702258040868) (lf 5435957261)) (node (lf 103916265447589) (lf 9371756731943835041836) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555702301) (lf 1144037459110920268) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389369917) (lf 6051225687487578062860) (lf 8389369917) (lf 8389369917))) (node (node (lf 7969822190145161576596) (lf 17046757502) (lf 120952453578800) (lf 7969822190145161576596)) (node (lf 12617973920) (lf 125356003328046) (lf 12617973920) (lf 12617973920)) (node (lf 1876195) (lf 9371981942711529554020) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 666610814337318926) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 1008926169741606917) (lf 2617548835) (lf 2617548835)) (node (lf 51132458639373) (lf 1008905279020564532) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 1022424877887946778) (lf 1941675) (lf 1941675)) (node (lf 3227993) (lf 7969687075554907602964) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646725) (lf 9060319260) (lf 972862187813339162) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 117653516173340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777753) (lf 981886979388571706) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 1130524466037358662) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 1144009971790233646) (lf 882795691482005540) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 9150422824656682041388) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451415) (lf 1135024762163740750) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849849) (lf 720652910354235404) (lf 8523849849) (lf 8523849849))) (node (node (lf 15944730714125) (lf 1135009369739460666) (lf 1044936275599540280) (lf 15944730714125)) (node (lf 1630279) (lf 1008901980485681198) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 1022418279878557708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 7969714093854136991758) (lf 3522861) (lf 3522861))) (node (node (lf 125905692565667) (lf 1117018059967332357) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535523156041) (lf 8486484157588052852788) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315497005) (lf 1022435873407041568) (lf 7315497005) (lf 7315497005)) (node (lf 3514795) (lf 747678906165018644) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3506533) (lf 936830091722620948) (lf 90119)) (node (lf 6641602578041397330052) (lf 1135032459483644004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15101206673) (lf 9298167918430513791028) (lf 15101206673) (lf 15101206673)) (node (lf 15906676909) (lf 1130525562998865952) (lf 15906676909) (lf 15906676909))) (node (node (lf 1646745) (lf 119852807454725) (lf 8191183115727181119514) (lf 1646745)) (node (lf 1062952877763674252) (lf 138546787237916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 66526963769417) (lf 1144016568389828666) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007221) (lf 1022438075651555408) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 98961147199493) (lf 1044925280483262500) (lf 12013756563)) (node (lf 16711622809) (lf 1008900880974053420) (lf 16711622809) (lf 16711622809)) (node (lf 15101321435) (lf 1135026961187029070) (lf 15101321435) (lf 15101321435)) (node (lf 211114689232992) (lf 8560009903114404757516) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 51131384569883) (lf 119855693643852) (lf 990895278289043516) (lf 51131384569883)) (node (lf 98531217821735768226848774) (lf 1008901980485697582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 1022425976460066828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 738668408375377934) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3482023) (lf 999880487445446676) (lf 1335435)) (node (lf 1035920284480454790) (lf 837764092583575580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564352149) (lf 125356808634426) (lf 14564352149) (lf 14564352149)) (node (lf 130857723298000) (lf 1022424878693253158) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1155085) (lf 783720902088310828) (lf 747685502295261216) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1135030259721961500) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711884953) (lf 9371927876426256826426) (lf 16711884953) (lf 16711884953)) (node (lf 8121032793) (lf 6936615359831718608908) (lf 8121032793) (lf 8121032793))) (node (node (lf 1252047976952643590) (lf 1144013270459334708) (lf 882796790993633318) (lf 1252047976952643590)) (node (lf 1126002723126591642) (lf 8265123224305089069100) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338129) (lf 8486511197877514797142) (lf 6510338129) (lf 6510338129)) (node (lf 3211535) (lf 990868890009862156) (lf 3211535) (lf 3211535))) (node (node (lf 14966595739) (lf 117656804573262) (lf 999917870841004094) (lf 14966595739)) (node (lf 7047094345) (lf 9371954891426951331886) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757367775272) (lf 1130525561790906382) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3162431) (lf 8191183109130111352846) (lf 3162431) (lf 3162431)))) (node (node (node (lf 122887) (lf 3359103) (lf 990874387568001046) (lf 122887)) (node (lf 15637749927) (lf 1116991671687872540) (lf 15637749927) (lf 15637749927)) (node (lf 1098999269854576788) (lf 16643981390) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 111830139851395718072385586) (lf 124809065988144) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956875) (lf 1116987274514333740) (lf 936836688792502304) (lf 9731956875)) (node (lf 93089501971846011145191444) (lf 9150368781461153497132) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9224371956933029675162) (lf 1008923970718318668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121530463204868280) (lf 7969660049559096819724) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5973155865) (lf 15301910628) (lf 882808885621522480) (lf 5973155865)) (node (lf 12685058221) (lf 8043591159733843034158) (lf 12685058221) (lf 12685058221)) (node (lf 123709890961617) (lf 9150621008329054142554) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326231) (lf 7969885229540465754124) (lf 3326231) (lf 3326231))) (node (node (lf 10625756950164750401552) (lf 1026938371845161046) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6107537483) (lf 138550545711156) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 1022425977131155478) (lf 893003) (lf 893003)) (node (lf 3490125) (lf 675621311187435540) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598041) (lf 98964972404764) (lf 8117288053041151606810) (lf 598041)) (node (lf 6862972516324592599178) (lf 1008908577555300380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441649815) (lf 136354475212896) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 124809065988158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715087) (lf 981880385204600878) (lf 990882084149395492) (lf 10805715087)) (node (lf 134702322458773) (lf 123156845821996) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353243) (lf 1117019159478976588) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054703804) (lf 693631312589963276) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10404369013426299748362) (lf 981886982274367546) (lf 990906273405468720) (lf 10404369013426299748362)) (node (lf 14161600707) (lf 837765193303277614) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 9372063008604333998182) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260709) (lf 6124994650483552600078) (lf 3260709) (lf 3260709))) (node (node (lf 12013887651) (lf 1117012563281772634) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939107644646129676) (lf 981883680853704756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 1022408385615937568) (lf 1859787) (lf 1859787)) (node (lf 3391835) (lf 720657307461222420) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3424615) (lf 1044916484390125588) (lf 548875)) (node (lf 8412526040113757855876) (lf 1144040758115811430) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5839151171) (lf 9371972909123995729972) (lf 5839151171) (lf 5839151171)) (node (lf 7449927759) (lf 1022418281489170468) (lf 7449927759) (lf 7449927759))) (node (node (lf 1006739467) (lf 123154362794012) (lf 936833390257618970) (lf 1006739467)) (node (lf 34637904994343) (lf 1035945568885194780) (lf 34637904994343) (lf 34637904994343)) (node (lf 12691900407449987498008) (lf 1135009369000886330) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147479) (lf 1022439175700070488) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 981883683739484212) (lf 846767993437683750) (lf 29139004465171)) (node (lf 34638576050203) (lf 1144008871808434220) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612375) (lf 1135032458745249870) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 7674584201973245181964) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477261) (lf 123154362794060) (lf 8191345264005464424508) (lf 33537319477261)) (node (lf 8486466154191170060422) (lf 8043744282121173909550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288167) (lf 1130524462145044492) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473717) (lf 747675607630135310) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3252619) (lf 8191345242015231868948) (lf 1597603)) (node (lf 2751782949) (lf 1008900880973791260) (lf 2751782949) (lf 2751782949)) (node (lf 14832836757) (lf 139650460008506) (lf 14832836757) (lf 14832836757)) (node (lf 15973810384) (lf 1022438072832983078) (lf 15973810384) (lf 15973810384))) (node (node (lf 80999653353768227677749252) (lf 11543814188) (lf 846764694902800416) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 1135032458745249820) (lf 3959857203) (lf 3959857203)) (node (lf 52233044189211) (lf 9150611983537613340730) (lf 52233044189211) (lf 52233044189211)) (node (lf 113643491687329514818043960) (lf 8117206980551277395980) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642899) (lf 638981) (lf 999890383050096678) (lf 14429642899)) (node (lf 68723570860085) (lf 9371927868729675431980) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321745) (lf 9371972927815693402198) (lf 6510321745) (lf 6510321745)) (node (lf 3326223) (lf 8117396131735627300876) (lf 3326223) (lf 3326223))) (node (node (lf 10403111055) (lf 123151745400837) (lf 7969885260326791331908) (lf 10403111055)) (node (lf 14564270279) (lf 9298194936729743179822) (lf 14564270279) (lf 14564270279)) (node (lf 16712016103) (lf 1022407285298987028) (lf 16712016103) (lf 16712016103)) (node (lf 3178821) (lf 936826793187852302) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1171591) (lf 3473791) (lf 936831191234363414) (lf 1171591)) (node (lf 1044936279962468516) (lf 622620) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48934106488855) (lf 123159664394326) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 1022420481854636088) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 1144008871808172037) (lf 7674737335355692335136) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 810742496161595436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332555817037) (lf 1008926169741606988) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007707) (lf 5682272791614206427148) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 15436144742) (lf 990895278289027120) (lf 14563877015)) (node (lf 69823216705583) (lf 9371756733043346669614) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764448) (lf 9372081016405773746266) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391773) (lf 8117540246923703418892) (lf 3391773) (lf 3391773))) (node (node (lf 10625756950164750401552) (lf 1117010364392734806) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 119860392116362) (lf 7896044232040197341236) (lf 119860392116362) (lf 119860392116362)) (node (lf 811051) (lf 1022439171270885398) (lf 811051) (lf 811051)) (node (lf 3440975) (lf 5903651739295679725588) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187975) (lf 1089564) (lf 747682204699901978) (lf 1187975)) (node (lf 26941055082509) (lf 5235114012) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 139653278580836) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 1022431477776384068) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 1026916379263352837) (lf 7674674287159932289060) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 138550008840236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034775) (lf 1144050653250650188) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089087) (lf 8191048000041778364428) (lf 2089087) (lf 2089087))) (node (node (lf 14698111115) (lf 1026922976333217797) (lf 8117414170323392626744) (lf 14698111115)) (node (lf 11953832472922519257092) (lf 8264979110216524578862) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076771388835266596) (lf 1022395190134030348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260711) (lf 693632412101591054) (lf 3260711) (lf 3260711))) (node (node (lf 55528894308389) (lf 1026943869403299936) (lf 55528894308389) (lf 55528894308389)) (node (lf 52232238784527) (lf 1135006070466002996) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224444023323630321834) (lf 1022420480244023328) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539291) (lf 7674566191972782178324) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 846758097967349780) (lf 1204357)) (node (lf 10847144904496058220550) (lf 1144050653250650117) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728659) (lf 9298276004821570879540) (lf 1728659) (lf 1728659)) (node (lf 7449731119) (lf 1022424878559035428) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 126452897726492) (lf 1044919782925123610) (lf 9597722763)) (node (lf 131403384938639) (lf 1008926169741606940) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101272279) (lf 8412679170193105797178) (lf 15101272279) (lf 15101272279)) (node (lf 17114800375) (lf 1044959923018727518) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182836929063844724740) (lf 1026919677798285317) (lf 999890383049981990) (lf 10182836929063844724740)) (node (lf 94905178115550791936065562) (lf 1116987273641574444) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1144037465621479638) (lf 1135043453861691470) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260681) (lf 747674508118507532) (lf 3260681) (lf 3260681))) (node (node (lf 51129237020685) (lf 136348368306252) (lf 990899676335603774) (lf 51129237020685)) (node (lf 4899528773) (lf 9371909855430677545006) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1022405085873045518) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 846754799298150414) (lf 3277113) (lf 3277113)))) (node (node (node (lf 172037) (lf 3219847) (lf 720658407912374294) (lf 172037)) (node (lf 3288670245) (lf 1144008871808172060) (lf 3288670245) (lf 3288670245)) (node (lf 16443482309) (lf 15033172044) (lf 16443482309) (lf 16443482309)) (node (lf 958515) (lf 124807186710576) (lf 958515) (lf 958515))) (node (node (lf 79174300680324) (lf 94563100622853) (lf 990879885126139936) (lf 79174300680324)) (node (lf 12550824099) (lf 1144040757645852700) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 9372080998813587701818) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238745) (lf 5903624713299868942348) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214797335) (lf 14362402902) (lf 846777889042399280) (lf 2214797335)) (node (lf 33538661785629) (lf 9298194935630231552044) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288929) (lf 9372062999808240975958) (lf 6510288929) (lf 6510288929)) (node (lf 3277077) (lf 8191201122429109239820) (lf 3277077) (lf 3277077))) (node (node (lf 87971266216078) (lf 139646433083397) (lf 8117540284307098763344) (lf 87971266216078)) (node (lf 15638012101) (lf 9372080992216517935150) (lf 15638012101) (lf 15638012101)) (node (lf 16712016101) (lf 1022438071625023508) (lf 16712016101) (lf 16712016101)) (node (lf 3162439) (lf 1044913185855356942) (lf 3162439) (lf 3162439)))) (node (node (node (lf 139269) (lf 3309953) (lf 8117504223624242528278) (lf 139269)) (node (lf 3959808043) (lf 15033171996) (lf 3959808043) (lf 3959808043)) (node (lf 103367511432038389123694614) (lf 139652339056726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 1022424880169648188) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 11678031918) (lf 8117504229121800667168) (lf 5435957263)) (node (lf 103915996995749) (lf 8486313016404165951532) (lf 103915996995749) (lf 103915996995749)) (node (lf 51133398229021) (lf 1144034160575987788) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056411) (lf 7969669056758351577100) (lf 2056411) (lf 2056411))) (node (node (lf 12416458905) (lf 16912523388) (lf 108856349278256) (lf 12416458905)) (node (lf 12617973920) (lf 117659421818926) (lf 12617973920) (lf 12617973920)) (node (lf 1859683) (lf 9298194964217533874272) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 5903624714399380570126) (lf 3522845) (lf 3522845))) (node (node (lf 1843361) (lf 1144031962022789206) (lf 1843361) (lf 1843361)) (node (lf 51132727140421) (lf 9371783757939645825076) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 124804904910874) (lf 1941731) (lf 1941731)) (node (lf 3424599) (lf 6936669407425293664276) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187973) (lf 102263641554972) (lf 828746997589999642) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 136347495530524) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076770979996205891734) (lf 139654620758136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 1044959921273897028) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812127763) (lf 1116988374025961518) (lf 8117414159328276348964) (lf 1812127763)) (node (lf 1405154423310975000) (lf 7896044227642150830124) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825498701911) (lf 1026938369496236110) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204511772894) (lf 720652909414711308) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 18143888236557) (lf 1116994971095728186) (lf 972878680487870520) (lf 18143888236557)) (node (lf 15369543875) (lf 9371783754641110941742) (lf 15369543875) (lf 15369543875)) (node (lf 128108474179749) (lf 1022405085738827788) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 6125039686479826386958) (lf 3440941) (lf 3440941))) (node (node (lf 88255274414894044227608580) (lf 1144037459580928096) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 100949364644900102929432590) (lf 9298122882434240004148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693613) (lf 1022424878290599968) (lf 7315693613) (lf 7315693613)) (node (lf 3375457) (lf 8560009907512451268628) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 891794094777942036) (lf 1204359)) (node (lf 127005338443943) (lf 1144052852877934716) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698569923) (lf 12482887738) (lf 14698569923) (lf 14698569923)) (node (lf 17114718439) (lf 1022438072698765348) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403045515) (lf 138546786828293) (lf 6125057710773940551712) (lf 10403045515)) (node (lf 130853629149326) (lf 1135026961187029020) (lf 130853629149326) (lf 130853629149326)) (node (lf 136904298930391) (lf 8265123232001670463546) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 5903597691702104670220) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 1135006070465789957) (lf 8560118003799113007142) (lf 810731505810817156)) (node (lf 1126003273486450858) (lf 8265105209906579554348) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332690051105) (lf 8412697199984778100822) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244301) (lf 846753699786522636) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663780156267462668) (lf 139646433067013) (lf 1044943972181000254) (lf 85837127663780156267462668)) (node (lf 5436416069) (lf 9150566940944269787182) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 137998239252494) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 999877188910448654) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3441021) (lf 738672806421889046) (lf 1220741)) (node (lf 7046832169) (lf 981883680853491740) (lf 7046832169) (lf 7046832169)) (node (lf 990910679371776148) (lf 17046683724) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1007667) (lf 124807723647024) (lf 1007667) (lf 1007667))) (node (node (lf 1171471) (lf 1008900883457245228) (lf 8117414157129253093408) (lf 1171471)) (node (lf 33538930286629) (lf 95669054717996) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610379350219) (lf 136347495546956) (lf 122610379350219) (lf 122610379350219)) (node (lf 1121531563521933528) (lf 6789068428839538032652) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3825410069) (lf 15033171973) (lf 990893079265738800) (lf 3825410069)) (node (lf 12685107381) (lf 9372080991117006307372) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212113) (lf 9371954915616207143002) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211543) (lf 990868890009976844) (lf 3211543) (lf 3211543))) (node (node (lf 122056126677134) (lf 981902375571374166) (lf 122056126677134) (lf 122056126677134)) (node (lf 8560262142083443769540) (lf 117659824472116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712016041) (lf 124804636475414) (lf 16712016041) (lf 16712016041)) (node (lf 3375437) (lf 8117504219226196017166) (lf 3375437) (lf 3375437)))) (node (node (node (lf 204817) (lf 139647037456389) (lf 6936696432321592819738) (lf 204817)) (node (lf 11745452195) (lf 16912449564) (lf 11745452195) (lf 11745452195)) (node (lf 122610110881991) (lf 138553095848026) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 1044938474623098940) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 837765197262700590) (lf 828752495148138532) (lf 3288604689)) (node (lf 103916265447573) (lf 102266124582956) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057693) (lf 1035953265466703948) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852565098911132447113276) (lf 6125012663782550487052) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 102259682131973) (lf 122052099424304) (lf 1269787)) (node (lf 4765294659) (lf 126455514972206) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 9298276031209849946212) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 7969660050658608447502) (lf 3277089) (lf 3277089))) (node (node (lf 11208532131) (lf 1008926172224684122) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114947140) (lf 1035926877187440692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 1022438072027676698) (lf 1958115) (lf 1958115)) (node (lf 3277145) (lf 8117261028144852451348) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253521) (lf 5234720773) (lf 990876586591256602) (lf 1253521)) (node (lf 103915460010125) (lf 119852807864348) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348809) (lf 1008908577555447866) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072821) (lf 1022439174492110918) (lf 2072821) (lf 2072821))) (node (node (lf 14161191059) (lf 1144009971924451374) (lf 936838887815757860) (lf 14161191059)) (node (lf 12416622761) (lf 9297996777246626889772) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451407) (lf 1144031961552699470) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523849825) (lf 7674566187574735667212) (lf 8523849825) (lf 8523849825))) (node (node (lf 33537051025429) (lf 1144016568389681157) (lf 8117504242315940200504) (lf 33537051025429)) (node (lf 47834058006599) (lf 1135002771931103278) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074083391570215076) (lf 1022420478901846028) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178801) (lf 8117288046444081840142) (lf 3178801) (lf 3178801))) (node (node (lf 99517413531813) (lf 1117018060839911524) (lf 99517413531813) (lf 99517413531813)) (node (lf 53331750412365) (lf 9150566944242804670516) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941733) (lf 1130522264463933472) (lf 1941733) (lf 1941733)) (node (lf 3375461) (lf 8117315071340380995604) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155655) (lf 3539301) (lf 972858889278455828) (lf 155655)) (node (lf 8412490009117514285188) (lf 1144039658134208517) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 123159329702032) (lf 9371954894725486215220) (lf 123159329702032) (lf 123159329702032)) (node (lf 16980484269) (lf 1044959918857977888) (lf 16980484269) (lf 16980484269))) (node (node (lf 1646761) (lf 119855693643804) (lf 846761396502233114) (lf 1646761)) (node (lf 8707709974640019669132) (lf 139646433083420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769369) (lf 1008908577555464250) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023543) (lf 1022439175163199568) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 98964972601396) (lf 7674728330355460833316) (lf 14161240211)) (node (lf 1116994424494424216) (lf 1035922479140929580) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 140202833862871) (lf 1144034160575987790) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260675) (lf 6936714439023520940044) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 119855827861580) (lf 999902477678002236) (lf 18143888187405)) (node (lf 127008023060679) (lf 1116988373153202222) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563297027211302) (lf 1022431474018287628) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 7305649321597894688782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3359091) (lf 1044916484390240276) (lf 1597579)) (node (lf 1035923583082487942) (lf 94563234840604) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832787653) (lf 126456320278586) (lf 14832787653) (lf 14832787653)) (node (lf 15973843176) (lf 1130512369261789222) (lf 15973843176) (lf 15973843176))) (node (node (lf 24740957888523) (lf 810742494416699397) (lf 747685503234785312) (lf 24740957888523)) (node (lf 1369121227842846736) (lf 1144037459110920220) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 136904298930329) (lf 8412724206189379584058) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121032761) (lf 639588117061419020) (lf 8121032761) (lf 8121032761))) (node (node (lf 10268893331) (lf 12483338298) (lf 936839987327385638) (lf 10268893331)) (node (lf 1548349) (lf 8486484153190006341676) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 9298167937122211463254) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 999876089398820876) (lf 3244303) (lf 3244303))) (node (node (lf 10805764239) (lf 119852807864325) (lf 1044953867785797694) (lf 10805764239)) (node (lf 7047159881) (lf 9150611976940543574062) (lf 7047159881) (lf 7047159881)) (node (lf 13282196222757233557544) (lf 1044959917650018318) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3350935) (lf 846754799432466446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3383707) (lf 828744798969462806) (lf 188423)) (node (lf 12416524453) (lf 1135006070465789980) (lf 12416524453) (lf 12416524453)) (node (lf 1761367) (lf 16912449614) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 138003205521456) (lf 2023669) (lf 2023669))) (node (node (lf 11745239183) (lf 1135001672419213317) (lf 972865486348337184) (lf 11745239183)) (node (lf 93091568025198314593337380) (lf 9371729710346070769708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224362949183415074970) (lf 1117010363385823308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056315) (lf 8117234002149041668108) (lf 2056315) (lf 2056315))) (node (node (lf 10268893333) (lf 15301927012) (lf 891816085010481200) (lf 10268893333)) (node (lf 16980091061) (lf 8264952088618760306734) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961569) (lf 9371981937213971415130) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162395) (lf 8117459182130410602508) (lf 3162395) (lf 3162395))) (node (node (lf 1297089471455658008) (lf 1035945571099918422) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 6107553867) (lf 139650057355316) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 1130512368188047382) (lf 892971) (lf 892971)) (node (lf 3539277) (lf 675621312126959636) (lf 3539277) (lf 3539277)))) (node (node (node (lf 598057) (lf 98959536390151) (lf 8191075029336124031002) (lf 598057)) (node (lf 1417261) (lf 1116994970222805020) (lf 1417261) (lf 1417261)) (node (lf 135804250415255) (lf 138553498501216) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 138003205521470) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 981880385338818606) (lf 999889283538354212) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 125355869110316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980386013) (lf 1135033558256894028) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 7674539165976971395084) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550627475) (lf 1008908577555300357) (lf 999913472794427440) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 837765193437495342) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 9372081023002843512934) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 7305586271203111387150) (lf 3309861) (lf 3309861))) (node (node (lf 8338730055520019054755) (lf 1135026961925505114) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114897932) (lf 1026919677798498356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859755) (lf 124805307564064) (lf 1859755) (lf 1859755)) (node (lf 3440987) (lf 6789122476433113088020) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 828743699457835028) (lf 286739)) (node (lf 1368103) (lf 1135043453861691397) (lf 1368103) (lf 1368103)) (node (lf 1761491) (lf 9150620987438333214772) (lf 1761491) (lf 1761491)) (node (lf 7449927727) (lf 1022420480512458788) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812045835) (lf 125351036682245) (lf 972862187813453850) (lf 1812045835)) (node (lf 26941189316623) (lf 1117010363385823260) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691900403601495359512) (lf 1144016568389845050) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800679) (lf 1044959922616074328) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004497941) (lf 981883683873701940) (lf 936839987327270950) (lf 29139004497941)) (node (lf 94905178124558541550665770) (lf 963864884029276204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070935) (lf 1144039658134208590) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 7969732107153134878732) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521677) (lf 125351037075461) (lf 8560280145480326545468) (lf 51129505521677)) (node (lf 1035945575462789254) (lf 8265105211006091182126) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608413863) (lf 1022439170599796748) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522869) (lf 7969741115451901263886) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 8117261029244364079126) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 1035922479140667420) (lf 3288670247) (lf 3288670247)) (node (lf 16443449541) (lf 639052) (lf 16443449541) (lf 16443449541)) (node (lf 15839592656) (lf 1130525563401519142) (lf 15839592656) (lf 15839592656))) (node (node (lf 81000833945388945089052676) (lf 11543830572) (lf 87965091364896) (lf 81000833945388945089052676)) (node (lf 12550840499) (lf 1144039658134208540) (lf 12550840499) (lf 12550840499)) (node (lf 51133398278171) (lf 9371972912422530613306) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456473) (lf 8190993956846249820172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 963853893275631750) (lf 1105998) (lf 1044926379994890278) (lf 963853893275631750)) (node (lf 33539064438813) (lf 9298167914032467279916) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321697) (lf 9298194958719975735382) (lf 6510321697) (lf 6510321697)) (node (lf 3178773) (lf 8191183108030599725068) (lf 3178773) (lf 3178773))) (node (node (lf 14966546583) (lf 136347495546885) (lf 8560262135479863541828) (lf 14966546583)) (node (lf 15638012103) (lf 9371981913024715604014) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 1022418280415428628) (lf 15638257865) (lf 15638257865)) (node (lf 3195205) (lf 972855590743687182) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3506559) (lf 972859988790198294) (lf 1237127)) (node (lf 1400875) (lf 639004) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 126458199326806) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 1022424879901212728) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 1144008872278605868) (lf 7969885240535582031904) (lf 1140973581)) (node (lf 103916265447603) (lf 7896017206044386557996) (lf 103916265447603) (lf 103916265447603)) (node (lf 68725987057755) (lf 1026940568519524428) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007675) (lf 5903633720499123699724) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 16644087928) (lf 999902477677985840) (lf 10805780629)) (node (lf 174830805049390) (lf 102266258800686) (lf 174830805049390) (lf 174830805049390)) (node (lf 1013431976714698912) (lf 8486529217773582450784) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440925) (lf 8191327223218675843084) (lf 3440925) (lf 3440925))) (node (node (lf 1319065) (lf 1135024762163740677) (lf 1319065) (lf 1319065)) (node (lf 51132458688581) (lf 8043618184630142189620) (lf 51132458688581) (lf 51132458688581)) (node (lf 614443) (lf 1130525562327777302) (lf 614443) (lf 614443)) (node (lf 3457359) (lf 6125012668180596998164) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253511) (lf 1105948) (lf 8117315074638915878938) (lf 1253511)) (node (lf 33538393350157) (lf 119852807847964) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076798002144061571270) (lf 138553901154406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 1022435875822960708) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 1026916381478387758) (lf 8117396144929766834212) (lf 1204243)) (node (lf 9002857884217955877012) (lf 139649520484396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690034767) (lf 1144052852273938508) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523604031) (lf 8559982881516640485388) (lf 8523604031) (lf 8523604031))) (node (node (lf 14698373275) (lf 1026922978548154426) (lf 882806686598283320) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 8412553062806469427246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307766132933) (lf 1022398488668962828) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309863) (lf 8117261024846317568014) (lf 3309863) (lf 3309863))) (node (node (lf 55528894341157) (lf 1135030259721961477) (lf 55528894341157) (lf 55528894341157)) (node (lf 52232104501263) (lf 1144013269854961716) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 1130506871300915232) (lf 1941613) (lf 1941613)) (node (lf 3277149) (lf 7969714097152671875092) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 8117414150532183326740) (lf 1335429)) (node (lf 10847144907794660253702) (lf 1144050653720461432) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14698602707) (lf 9372062981116543303732) (lf 14698602707) (lf 14698602707)) (node (lf 1958119) (lf 1022431475628900388) (lf 1958119) (lf 1958119))) (node (node (lf 10403029131) (lf 136347495137285) (lf 8191291202118238208026) (lf 10403029131)) (node (lf 96218677297294) (lf 1026940568519524380) (lf 96218677297294) (lf 96218677297294)) (node (lf 14564384969) (lf 9150548933142830039098) (lf 14564384969) (lf 14564384969)) (node (lf 16712130791) (lf 5460875833932270125068) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931263069331460) (lf 1026919680013271092) (lf 1044926379994775590) (lf 10182836931263069331460)) (node (lf 94905178124557991190806554) (lf 1135001672419491884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 1144050653250650190) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 7969741114352389636108) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569869) (lf 138546787221509) (lf 999906875724562494) (lf 51131384569869)) (node (lf 5436416071) (lf 8265123225404600696878) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 1130494775464869902) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309881) (lf 78069486714894) (lf 3309881) (lf 3309881)))) (node (node (node (lf 303109) (lf 3375485) (lf 7969714098252183502870) (lf 303109)) (node (lf 3825541157) (lf 11677319196) (lf 3825541157) (lf 3825541157)) (node (lf 14832672917) (lf 15435874380) (lf 14832672917) (lf 14832672917)) (node (lf 974947) (lf 138001326243888) (lf 974947) (lf 974947))) (node (node (lf 774698310208405636) (lf 981879282806915077) (lf 999887084515098656) (lf 774698310208405636)) (node (lf 12550824083) (lf 1135043453861691420) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 117653516173388) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641238713) (lf 6051198665889813790732) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825410071) (lf 14630469637) (lf 101159230963760) (lf 3825410071)) (node (lf 68723570810925) (lf 9371981911925203976236) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 9372081014206750490710) (lf 6510223393) (lf 6510223393)) (node (lf 3293461) (lf 882782497342472204) (lf 3293461) (lf 3293461))) (node (node (lf 122056529363094) (lf 139646903238734) (lf 122056529363094) (lf 122056529363094)) (node (lf 14564335817) (lf 102266661453876) (lf 14564335817) (lf 14564335817)) (node (lf 15638241481) (lf 1022439171136667668) (lf 15638241481) (lf 15638241481)) (node (lf 3227975) (lf 7305793436785970806798) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204805) (lf 1105925) (lf 8191345243114743496726) (lf 204805)) (node (lf 11745468587) (lf 15301640220) (lf 11745468587) (lf 11745468587)) (node (lf 122610110882003) (lf 123159932829786) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 1022431477239513148) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 11678048302) (lf 8117540257918819696672) (lf 2214731789)) (node (lf 103915996995733) (lf 9150395803058917769260) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725718605853) (lf 1026943867054456908) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056379) (lf 8117243009348296425484) (lf 2056379) (lf 2056379))) (node (node (lf 14563942553) (lf 16912539772) (lf 114354578505776) (lf 14563942553)) (node (lf 1540256) (lf 119858445107246) (lf 1540256) (lf 1540256)) (node (lf 827491) (lf 9372081019704308629600) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 6124985643284297842702) (lf 3178785) (lf 3178785))) (node (node (lf 15100813465) (lf 1144031961552699399) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 98961281613876) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 1022420479841370138) (lf 2056429) (lf 2056429)) (node (lf 3178841) (lf 693635710636474388) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253509) (lf 5100503045) (lf 846761396367917082) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 138546787221532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 9076798002144061472918) (lf 139654889193596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2040053) (lf 1022435875957178438) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 1135002772669693998) (lf 8191201135623248773156) (lf 10134659219)) (node (lf 1405189058262892568) (lf 8043618180232095678508) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 69825498701903) (lf 1035945568885194830) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204511707358) (lf 6789122472035066576908) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 33537319477275) (lf 1135009369000722437) (lf 990893079265787960) (lf 33537319477275)) (node (lf 15369576645) (lf 963865983540887598) (lf 15369576645) (lf 15369576645)) (node (lf 9003074085041039229124) (lf 1130491476795719692) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 720654008926339086) (lf 3457325) (lf 3457325))) (node (node (lf 99517145063587) (lf 1144037459715145824) (lf 99517145063587) (lf 99517145063587)) (node (lf 100949364644899552838074382) (lf 9371909858729212428340) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501005) (lf 1022425977802244128) (lf 8389501005) (lf 8389501005)) (node (lf 3408225) (lf 738671705970737172) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3506539) (lf 936830091722735636) (lf 1335431)) (node (lf 127005338427555) (lf 783720896249823260) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698569875) (lf 117660227125306) (lf 14698569875) (lf 14698569875)) (node (lf 16040911023) (lf 1022439172210409508) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 138547525812252) (lf 738678303040503840) (lf 11476885643)) (node (lf 130853629116558) (lf 1144034160575987740) (lf 130853629116558) (lf 130853629116558)) (node (lf 15101272265) (lf 8412697184591615311930) (lf 15101272265) (lf 15101272265)) (node (lf 16577781975) (lf 6051171644292049518604) (lf 16577781975) (lf 16577781975))) (node (node (lf 1252013892092182534) (lf 1135006071204577332) (lf 846767993571999782) (lf 1252013892092182534)) (node (lf 1126003273486450842) (lf 9150548925446248644652) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690018385) (lf 9150566962934502342742) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260685) (lf 76969975087116) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736230924) (lf 139646903238732) (lf 972891874627551294) (lf 85837127663781805736230924)) (node (lf 5973286981) (lf 9371927869829187059758) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 1022424877082640398) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 828740400922951694) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3473789) (lf 8117315072439892623382) (lf 1351813)) (node (lf 7046897705) (lf 1008905279020367900) (lf 7046897705) (lf 7046897705)) (node (lf 1098999269854691476) (lf 14362001486) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 811091) (lf 124807857881136) (lf 811091) (lf 811091))) (node (node (lf 9961448974183116652550) (lf 1026915279751708677) (lf 8191201133424225517600) (lf 9961448974183116652550)) (node (lf 33538930286613) (lf 6862972516317008347180) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610379350171) (lf 138546787237964) (lf 122610379350171) (lf 122610379350171)) (node (lf 1121531563521933496) (lf 6936642381429482881036) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5972893717) (lf 15033475168) (lf 999900278654697520) (lf 5972893717)) (node (lf 12685107373) (lf 98967723868206) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212065) (lf 8486529214475047567450) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227927) (lf 999876089398935564) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 1008923973201428566) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 119858847760436) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 137998776008726) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391821) (lf 8117540248023215046670) (lf 3391821) (lf 3391821)))) (node (node (node (lf 335889) (lf 94560953008133) (lf 720660606935629850) (lf 335889)) (node (lf 12550791339) (lf 17046683676) (lf 12550791339) (lf 12550791339)) (node (lf 135804653084887) (lf 139652607492186) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 124807723647038) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 95666437718062) (lf 846766893926055972) (lf 5436088337)) (node (lf 101716973625493) (lf 11543347244) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718491165) (lf 1117018059967332428) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664395965) (lf 693631311650439180) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 32437539397651) (lf 102263507484730) (lf 127550328651824) (lf 32437539397651)) (node (lf 97322144410151951708749891) (lf 136351119769646) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859779) (lf 9372063007504822370404) (lf 1859779) (lf 1859779)) (node (lf 3293473) (lf 8117234003248553295886) (lf 3293473) (lf 3293473))) (node (node (lf 12013838499) (lf 1008926172358901850) (lf 12013838499) (lf 12013838499)) (node (lf 100344237589254090412032012) (lf 1116991671688069172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056431) (lf 1022439171539320858) (lf 2056431) (lf 2056431)) (node (lf 3293529) (lf 8191048004439824875540) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1384593) (lf 9060335644) (lf 999883785980215322) (lf 1384593)) (node (lf 130303739076749) (lf 123151745400860) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 1026922976333365306) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549813) (lf 1130525565549002822) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 12080685108) (lf 972867685371592740) (lf 10403111059)) (node (lf 12416622745) (lf 9371783753541599313964) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 1008926169741606990) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523817057) (lf 7969714092754625363980) (lf 8523817057) (lf 8523817057))) (node (node (lf 51129237069845) (lf 1144016568860000314) (lf 8191345261806441168952) (lf 51129237069845)) (node (lf 56630687948871) (lf 1144009971320061998) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1130506869958737932) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 8560009904213916385294) (lf 3211569) (lf 3211569))) (node (node (lf 125905692598437) (lf 1117018059967332359) (lf 125905692598437) (lf 125905692598437)) (node (lf 101553310987325458780586000) (lf 9298140896832749518900) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2072813) (lf 1022438072430329888) (lf 2072813) (lf 2072813)) (node (lf 3391845) (lf 828743699055116308) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p28699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x206e94b86bb0bbe18ac2d685bd11e2158c4b88301060a206c465895723dd232e2ef862b0bd203ac076840501ce0a0c1788e3b0532399c7118df31b3a14d41478ba29037158c10688cb011203b440d48cb9196384c48f481b8ac60834044840510361b54369929b1c262cac59e84fd162d4a6e36a86d318322ffc27e8bec90371b4c57685f52536384c60c8c110d1e206a94dc6d717a632a40f78e1b0a6a378a40dc2530daa1b4c3638c5d18ee319c61d860b0de213341e2881aa5330ab45e252958ce220a641888290c891e2641d8788a51f20b43ed472390661c8a942c7db105a1d6a690d28f250a3482947c4fb09fe3412946c8350e3547f61a68b609c2707bc7094e2b86620cb445448f18bbe4a344b885df11e216f431349718ca2177c32485bb0c4a251e1db86bc91e325c447885df0c56189c35d8e2b128e196c32491ef242a01042204e2b81da0d5a502c0ed011125c64788e2b0c92194435f85bd0b76177c3158a0512e206fc1ad4a059406281404480ed06b538ae47883050ca219243608e0582ae0d6a478c6510c9223c436084a51c5623c49478c6b0bbe18ac4b8c6490ca21afc2dd85bd0d8225c44f6c0ed06b125c636a86d32522278c37e8971093a152c2a089ed1c0938ae0df88f106b1282e2ef862a93c7278c4f0808893db13ec27e8cf492e327ac4f6808891e34a3c6359297049616ec2d686bb060a25c42ef862b14161bf471591fd128a23c2715c40518c1282e36985e90bbe282c948840501ce354c14e8535044e2ea46d18e67052638aa4b8d2970b76092c9478c6b0da6177c1a8862b18da37cc36a86fd0dde381463084050a7a25c470089e109a62642478c5df0bd20a640448971009a23c471d8e23051e36724b8c6d3060a4a4436b91ef252a25c41a688f08e2b01a438a87dca52f177c31352958bd2177c90680892527013415052919412282c044528f8bbe4a362da8626a517039c0445289893211ca3f5c69109f6102c25987eb0ff61e8442783130b961bc2943c4990a294a1627e8cfaa507186c14e444586264a0425c443d887a193422251f58da647d2940c7a30f521fb2931c6d30d361874379522f8daa48ba916c6d12459478e93186f28fab20c43ea51bb882246ea40dd1e3103547ce367816109aa47ca93fc7a90f45203e412880ea4fb142c8e152338ba248cc3cf527b86960d5a93cd1e5106d49de20584ed09611f2642387c88b0f15642c352758bca197c263527386fe160a938c4db0bf602ac8f05259876a022240dc7e5103649623a3c8330e8d49be3ae926d8e2a01a23c9c82d0f2549ae40d883b0f9549a63ef87978fe61e5a386c70d0ee5499e0ea8356a4cb1b5c37b52638cae0c72373c4e70dcd498630d862a8dcf0d04373524b903a1742373c6d70dd21b9c2ed924aa487186c14c48398dae198c15a82b724861322384c7091071497e0558f5086431b5c12f8320a4bb097c2f647f98c9e198c21f47e3908e1f8a385c70b0ff11bde30c86f6a4b717fc372441583023cfa209c413082a00ba23bc6d70df10c9636b832488e311dc32a8470a47317fc91c5259896218fc2e8525787c648ac3de863f10331c3440c85d0a4ab14242a852538dba174441b8847103149463e287fb0ef1493e2d48626a49b1b5c190524b8c9e0c72924c70b0fd5491e41d87e4a48b0f2c921c3c9005d49068f187e4a47f157c2b0802ea47b105c28784c88f8720943e1523b847e08e487552398dae19f41a086e4a44f097c14e4845a44e211291bc831101947168e285d08b0f0dfc2c352358ba21fa4919c825103948c62f185df063947768ee86f0a45f19f427286e2a45b139c33e86e2a45712c41f187e3108e1ef2914c7e3244f211c41b52258442187c112522380a2088430f91fe8e2b208c38a522186c20e2a178c03f0482077410442e785ce193c178521f8e62487641a8758a437105c262521981fa03ec3325217855e0c72867c45708be1992866d0cd219e0e5c86950cd87320e8c8665215807a0544044521383ba081a908c2490b7d483e34282eaa13b05641dd920c84ff08bc11a909c816f00ec13f80b6a41b01441218088a41703e408e520984760bd2903c0f902a20472902c053075e0222901c27d0165480607c82df023902ce01d80b28ec720d43b151fb80a247ea8ffc24100a2077411251fd80a2090c8fdc225002e0222006c00d000a000403483810e1e1ed641987b4a3f31b4c34a91f4a3ef1b243cc87a10e1a1c2c41b87eb096612d431985c50db947d631086f2a3b31b3c1e2816123b21c343cc87e323e70c5432184b6a3b31d2c3de91d9033547c636886030cf61b928f7c303060a02222e1c5c30dba20dc3868799104e0c3c2e686448b87170c2e38645061e20a4418879ca3db05bc8ef51eb8eea1f048f4d1cb0b9e0f928f3c16902da00ba8f2c8470f31478e3848848a3c30ff41e083e2a37b46f426451df8dae096c19f8320a39717ec8e551dda39a0c4a8e3c5570ce217d48e351db8dae0d0437285db0639476629b83e2a3af1b44303867d06921b928eac2af05dd474e2ad8576a3a31cfc4168726a39f0c0417551cd90921e6e41d879aa39702ac13d51c9855a0c3a8e3c1ef0ad9471641d881aa3871b4c37b51c1908e21128dfc0ab033546f620e841f005d46ee27284c2a37313cc1e0837f07e146de12a82531589) (q (ReplayFast.packedGroup 6 0x196c1558663115a25142fc807500f201dc03d91fb0c361b2441382530f320c54436815d02c20a7c14c83591cce24e23ccc66d0d9200f40208799108e20dc72d4e678bd606ac2644dbb807a01046dd482780f601e403a8077103647e44bf803d00821f6c7c044af859201ac4aa80410aee3a2c4a2807500f201dc40685ad00f647ec30d881b0b3a47e414c824f0bd6249c4ac88ff0cda155c2fc86c903de0ab42b48e671002211c4a588310f32209c347883d062a191436e815d095e102426584c712713a2e0358da11159206e30d825f23f60a62035c955008215dc01e803f059201ac40d86790602196c17382ab0cc60c9c1a28e8b1416249c40e88d49d171b2445685f9124e094c1878799108e20dc4a286c9007a01043368e5b8dba36ee2658442903723fc1648a0b12aa01ac77986c9008215dc337881b0bf236ec477896f14120d3472086fd0f32396c4f54dbb859225540358ef3103623541648a0b1b7607bc4aa82671de600fc1a590f0903701042bb894511aa282c035881b1b77249c40ec34d12b1206e2f885570cde282c03586c9007600fc6dd881b0c26364c141859d049e416472087990f3e211c41287fd106e20747458566a0b301ac493504b83aa0d627c0c6fd12d1396e42388371cb61b72779c03b007e0c9c1448e2b12060cdc4594e5b8996373e01e80411cb51c363868798903719bc36480410aee00f445288b3118239042f88799108e20dc40d4dbb808215dc50488cf1b2638bc2ce8dcf141901ae0358679055e196a035c0410aee282c01f803b1cfe251447f895911aa22b42f881ef0c26094419b8ef304ea23540358079002e088403a8013007e36ec146829101963e02779c33703de19b42f885570d921dd43bd88310f52200442188210ada3a2e36e85d1079e24aa6ddc6fd127e21b40ea8dba90371b7440d84cb1cb535de2ae8d769cff096c1414e7b9bd23f52733c5570ffa15a42ce86269cc31e343bbc8250eed396e250843c9ca705ec6e94e4ba0b63f940bd8ef49c8f21b426e893e9c8309548e44e3ba0b23bcc0bd8fe29aef16b434b8d769c5f16b4713c6170c4d386e33b86be9b7700f401d803f1b75380620584fb096537f66fe91888f9f20943e74dfd8aca46026f4cde31df205ec82e4de382e6061c7714dcf8be2155c33786c912fe373c47d8255055a0c3c3cc88470ffa20dc2b386dd079e267a6e7c97f11f60954156830f0c1e48ca32dc03d007e196a6e3c2b90cc936fe18083589b773fe485181871e1136961638803900620943c64da3a3264644226904a9b4300ec01f82570505365e2f1862a93b327640344d93807600fc31385e3050535de30b859494171a544b8c6190de523c634c849d0d79203630d86268aef156c2bb4649901a20c43e645778cea16d42bb42c9859225c43248a0a8cb70c041764649807a010432d86490fb601d420348e1893211ba46bc8251005206e46786fd11791f6e25084408e77182c2c14713905a1c4c03446c7900220c441e465182960222164c2c91415177e3eb84a790661cea164c81b252e16b44b884a705921f6c4a685df00a217a4026829b11ae014432d804f0ca2014c23a89350da61b5c4ad8929069a399c3638e608fb7194432491ef0d811cc63ec871b906a1cc2363c5df009a17a414d804f089a0dfc6df8d931b760a3c47042c992e223c494b881b094e0fe42d685bd0b3a01b406680eb01da101407386a30ca2192436082f30cda17c42b185570cb617a436b86c709961b6c21f843b02160da41bc92210ace00b44008803106220943e0878d059237f46f48d771bde14ac16e82091bc60a0c3ed42c982161b6c17986d70d4614bc38d8c7d06020b245ed471b8daa134c26f8cff0e360f041f04d8d89a6336a38dc71b1c8e050c6c6928503991c6e08582f30bd21b5c38d81431cb60b7410482831c361f6e1368ad315f20b2615682c88e3700cc0e687590eb620d4416871b0fb636346d18e5b011a0b74056820904da386a6c6c6d50da6123424984470732365a363c66d0be2155c363865b0c923684745843b1c0236340a1853506d248842b38e7b10020e644188493107a1f6c36e882d031a1caa6d0c6d509d1365e28a8e3b1cfd364656d832d15fd276694687108e571d6c0e644a78b5a16f435d84a701d610140738499019a01b436a86d30a2a0e3c71d8d911ca6392c73f8da5011a08ec025872b05160a3c1138e2e8e570a9c3c287f30e5602fa253c5bd0bd2177c95184a70a8212746f99205009e0134028829b1b2e27646df8dcf1b26371c14783ef11c127660268e271b4227646d24e279b2e01442ef85e9009a0a6c71389d9253a392a4ecc44f13b1389e02885df0bd2013414d929d1c81276636a86d3134a276427e89bc9b2f0144026804f1b2e36ec7138e2f089e0fbc4d252a38da6129404492a192821bf44ad529f89a6133c4c6529d851e235a94dc0f1024138ee3698e3b243b487427684ef09e233f290ed21d1a1613e4694521d89f613f46794e3b8daa1b4c71d8d3d23fb33fc27f8d1a9c771b5436989ed1c47348c2798d0693db13d427b8cf090374a5c2de89710bbe18ac40d89ec9c27487438d4df3894e3676202808893db194432486c112ae27b4044815706b1206e2ef862b12e2206c4ab85e90bbe367414e80e723dd367636986d7123f30ac465d1fd18ed) (ReplayFast.packedGroup 6 0x70a982c7130e4d4c0e1b08440a6030c041a951cf8cf2473a97fd1f706214bf61218226a5f716742bc482f8ba6176c41752318c8e193c91886f2a5f3103c21f52f7855e0baa97ac2ad06294bce1298312a5e3110c0ab83b309514bbe12d831ca5db0abc33252eb84b6485a974c26104c6104a973c099016507e60fc8280a42f0cf490b51bba376176491752e58d36187437c52e38b3a1af2970c41108754b7e0ef8204a5bb039c14e45998d2e16ac35e86bf08f60c0c228837b0b2616642e9922503ba15e296dc36107114b661228220a5af4864169811ca5ab0ce436e52d3a46a49ca968c36d0f4e01a2322d2490c894a6e301929aa59f1a7437a52cd878246f2965c4990d794b2614e829f04ba0892963c4510faa1f9a962c15102394b0e12f831ca58348a425a52bfa432047295ec71125771e141535229a4521b7295cc121094e1c1a95bc68123a54a6e33d91d2a4ef1a5437c473b8d262134425880f0faa1cec228859d08f61b0a939c4cd078a204a92bc4cd23b1494e31091c2a4970ff4416520184aa4802915c34123e1480619986dd24f20c4a8fdc7cf0fd147ce22e84a8a3c7102c26991d9878a12c28dec6c904aa0ccc92951b9878e12c2154c7110f0a0aa2779c5f10db90c5e12a83169d5f1f343ea84509cff094440a4e4186c20e32700d249096137ce36692569bc713548ec44458d9e111242ac6cd2455170e36485c2908f156c8fd483b880637ca41ac3c523e51fae36787ea90671b548de48318d2649ca417c6d323c520b630691b88b0b15642c2482b8daa3aba412c18b1de506260c48de290471b3c7204821808e4a6a39dc5590e750a263008288903f180473f48178d963802409c6cd24ed20260a8920086271b3c18945678aae159a088c0350221160e2ac858283e700dc0f941f1806e07c21b6c03906d90dbe01c836e816300cc05840ad806602b2057c033015d04860238120824b011c0924123808e048a08fc047023d045601a8114817f011405f40c1808a0302061c0450185084e0248212842b012410a42118092084208bc035022d0dc601c837083eb00dc0fa42178092085a089c03502250e0e02583828703012c1c0438580960e123a6c83b0e991efe41d87be8fff20ec3ff47fb908e2022008c82300211ec641187b08edb208c3b6476590461d9238fc8230e3d1e0e41187828e53208c39447d190461f423dcc8230f711ede41688128ed720b43b5473f905a1cfa399c82d0e651ea641687b68f1f1ea43c7477b8f521dea3aac7a90ea91f163fd87c48ea71fec3a94815904a492a1afc83106bd2006418882e8f1720c43c547b3906220023d3c7a70f651fce3d388168fc31e9c3f047d38f4e1f4a3ddc7a70f751ebe3f988148f0b1fcc3c2476f8fe61dba3b3c7f30ecd1eae3f988548f4b20d43d7476990661e9238cc8330ed1191641586448ba320842e84717903e17421afc7ab06bd01a638c80688e231c5c034470f8e2201a2383c70f00d100463838010a3bb0d3430986cb02c209548ee47a38f461ea442886f08fcb212441d87e509710c3e367830e862f1b3c18b43118d9e0c4218ac6cf06291b7636486dc8de31b2c37844b58d9a12d225cc6cd097112c636684b089671b3425944b78d9a12da2b4c5570ad115ae2ab856a8adb155c2b64a0b8da6282a4b8c6d312e1196e33c865a85931b4416452b584ae4a0a37bc6d30ded496e368925aa4470904911522580a24892910c053244148f636a923ca4371b5490d52178dae485a909c2412425481e01e9206a41700f490540b781d602da110c0510441088e0288222844b0144112422980a208a21c6c05307190e4602983908717014c1c5438980a60e221c7c053071d1bd636986f48de71b4c37946f98da61be2113c051044d081e01f8206898b1b5426244c98daa1322261c6d50985131e36a84c6a3771b548dd40b9807602e205ac03b0169079e2b081e686cf157c1b3411d807a0472065c04d0195166e2ae859a825f013c09740bb807602ea2bcc55b0af115ee2ad857a8b3315742cc45978aba165a2cac55d0b29164e2ae8592840b00fc102420d807e0832104c03f0411082e01f820a86f301041bc431d8dae0c7218fc6d7063d0c8e36b83228afb156c2be46eb8da21baa374c6d10dd11b9636886e48dc71b4437152978d924a5a2bbc5fd0aed36863008da0a4eb1b5493a526ba4d61742959c4a10d854ac636986950de54abe1c6855f06ca1992956c66502124aaa20cc419083600ba955c5e70bca028c91f518ba316160489045858c161612954c64b0ca61af2953c04d00a20a6a952c675254716d435e529d8bea07bc13a52978d9a1b2c6a6523380a611c28fdc5610bce082414151c98aae15646ac519387820ff41f951898d1e1a446975181a30213dc27a8cfaa303342427f8d26a1871a64239864d0d81416e34c867720b31264360501d8c26182c5d647db881e1102362c6770fb51b0e36186470d893e0679e9023030e4322779c173030e3baa757c67708221992745ce8b0316063c7644e8ba05a061c7a84e679df63fac0ca90c89cb73d6c80f83eb2039209e8618f7907d6431240dcf711ec205ec75744af8cee128c35e406b80f601e401f803d00ea01dc4aa806b101a16b440d84af064e3bcc3ccc30105cd12be164806b101a16b46d08955008215dc25786790602))) (q (q (ReplayFast.packedGroup 6 0xd8c1bc5453823a19dc90c54518d321a5c1c652d180960d74968544f85a20822a26c24b0b7d512e16e92c4a71b04ec9c640998132026c2f65449806a07343ac875b0e361c4c0038112a88f15d41bc46db87da0302270c6db09c1511614980bea7bf09049ef544387d60302a17c035285d510601a813f074650baa1fc6010c5550f607180b2a87700ec0748088a873020405a543781e60b0408840b184da02c217ac23105e94a16942848a8ae715cc1785435846e0bd20f9c22d03b607caa16c40f093219dc2205345a68a044a9ffc0dd27fd487e0e2921f02254b6e1d492daa7e700e41cf926ca667024405f418983123acc0bb8ebe8c0f181c32593329d2b50b40c681771ae537462268dd08a473a3c2918e949c9b027491f4dafa8524fca6d6cdad1c1a39341618daea867197c3258369088150aea158e75073a3a22a18c2c3269950be9368735022550b66eb81751af936c604780ac9b5b50b46d882bd1b5950b615f82c11c1d50ae1d283a11cd950a600d806d0169509e16f91fca84b02540654e83875a3a0aa11cdf502e6376a748c8150f3e0c526efce9102f2377aa10c1210bbe122aa0ec1472839507e39180be9c27384c0e2541d81ee04728fec55b0ac247f2a0dc55b0aba2a8c2cf8aa0a833008c05a5417826a0482a0ac7b10e81504e06e82a8a823012c0238dc4a81f02d4011811ca803194c32f855d0abe0e2c23a486990d250022e7c3150b9e12daa06c55b0ac20924104540b82c250262769407881612caa02c5371cd9500e03a807f01d6211aa00cdf90a6237ea741c55d0abe11741c642a5851e0a92434c5350a6e3a0a432c86510d202229fac3b106f137fe12586269bbb00f49fa4db580d21e9c1b84d8ba80237fc6c5818702ea36d49ea8ddca80350046ba8179031635cc9ea8d6ea803063c0c181951ba64f546d553ff8e264f8a9fec0eb080d4fee2dd8624928f194c32583b9128d4fe638c8706a7ef05b40b4923ea3fb091c1044e8d8ce215941634e7d8dda48748fe4dcd9cfa3a342268dcca7eb03e49f9c097247d4fc632586e2a7df1fb493f8310a7db0f1c25a530f8d064c3a9f5c4fb09e2324a9f4cc9109ea327238ac715091549a617c9269091d4f9e2e985db05394f9630291d2a6db05349b649ff8d5615944ff53e38eb6072a9f0c24304494f7e0ee8204a7bb4f74148829322194f769ee828d1f2a06c48a753dda24606c47c5535588164d525a4c66f0cda2d229edc2b504c20c729ecc14f02394f5e2be824923a54f560a9920aa1ef3cd487b826d229d20e6027804d0379098e0b7883902de098c19248398cc620e2131c5eb04c2098c41953d3a3de02242de86c2a7a317842ec862aa79f091c10653cd89324c4a9e5c55d0d3e4cda994c69d12e10d0e2ff834326514cde2079336a79306941ab5229a3c6134c914462f8682496a316c62f0ba618b29e3c5b50bfa18ba418c55910614f16339925a907313241e58838a787105c237472b8e261caa9e0c66524320abc96253bf87820fc29dec16f063d4eee2ff922ca77316a430b8624a76f0ed41bc53b58f9e0fc29d4c5b527514ece129830ea763077411053af8cae0ba29d6c57508814eae101860505014ea618086c2a61f181498753a78b7a01ac04453a58202040c9d1c6b50d5e19929d0c18326c54e7e0148023025210629cec12f2737040c08086648e5b1eec39647a981aa02bc38e87a907d60e029ccc21f0c3e0a629cbc0f102294e563028578a727052c12183068ee3160410a42138b02084c1c287bb0ee14e4601980db0e0d16262c4838aa71f162c231838ca71b03cc0b98112a6ef0ed49bb538b86ba0db2152c7110f0a0a929c4c36d0f4e1c829c3c083095110862108664a70b01f42545383823e003c10853818c8e195421f537f82ae12a25c6cb8d09da13cc5c14b8d971a13bc5c046eb87361c4a33fc67f0dd54df609f80f126f711340905379895219dc34b86648847108c2178664a6ef15bc1bc537585660c1a399c7330e4d4dce0828664a6e300ac1c442e5849200a490c82e526df15cc104536d88ca04ba311c6810c4615f29b5c58b0b7d4da635d83068fe303cc0bd81128e531ca43f8446d88da0e229b3c09701694d962d4838aa6c7023406080af251a1c929b0c15906b14d7e35d8358a6bb03d40b181210e7e1d229adc09926b303ac05a5357848e081a538c4d309ae29c292cc04124b14d56346847f09da11429a9c09101814d4638887af8f5e169a20cc41908e54d3e084802e9c830ea4720534d83b607c29a5c7cb0f7e49c29a4c0ab033d4d1e07480baa68b1c6c39e53438c261bc2416c3fd24e220b43e487bca683097c8fa865706494cfe12f8324a67b0f141f2533ba4da1f7424753398c0e1b9299bc6850cc94cd6303933386921b92998c1ef0ce215a2997c63b0de14cb61968822a6570cfc97753298cfe1b92993c607246319f4372482f868248c441786e4a64b19fc1a386e4a647171c36e532184ae0a7298fc1ef058d4c761e3861507ed4bfe199816125fd4c3633785f926194c6e04a802e8b3319d42cc47eb82c21faa98cc69726210d5619e8354a62f0cf498ac30106a94c4e34c9310a5ab19bc96a52298bee48a2988c67906021b02987c2030af1165634f8594a61b0cdc36e530b855e0c7a73fc6151cfd4c26131924ca60f097c90b526fa4de) (ReplayFast.packedGroup 6 0x4004034904101fe41dc0b9813b06ee03bc040807d019a38148a4936f2296487e299921ea6df4004034904101fe41dc0b9813b06ee018c0778e351c6e4e94933942f0952012c23291469c0b033407f907702e604ec03180ef01ce3e54022942e86ef01a4820802b1c6a38dc1c98377228e38148a2839f22964dae2328388a573055c076945ca50b03bc08f406980d2451c95c9284a6cb01f4a1d80ed1e3a0f5c8a452b9875e00ac9b25285a00204cc077802904120aec9cb872f094e047a702c3af0046007400a80290aea104c10482b30d0a483c33286b126d51ec61da94468f4f036c8a44739826603bc014835d0c0a4e5c15d82090ac60dbc2b987ac8c0b03bc3978573894e4dea034c06906ef0e641ca914b0ae64512034d0010266011c01a806306ee452c1dd8573228a0d7439c844f229e1ec403487a70c0a158c1b746058052181410447b1803a0054066808902ae42b406b80df1e3a45242a093fc8e731ce41dd804700c603bc00e801502421d0493680cd1c0a022239cc3bb008e018c07781590d765174a4280cd088e4ae2302d00106ee452c15983bb0046007400a80291c6a38dc209868527460baca4293cb0b7d15ce014857504120acc9ba920e86ef04cc077802926fa1cf438d8377228a15d410482bb02290dde9be873d0e3604cc1bb93970ac60aec10442e58266011c0318023077245249c882e1a8723c72031c0290456019c2b9904100c644d411b823f21be454417083af07760ed48a3914b228a0b948009489057608242b1837685cb018c89a823f22a208dc86f8231221a08ac0148e351c6e0b92170c063226a08fc8a8823721be08c4886822b005238d471b82e105cb0b942c6822486ef0d749be941506dd0db60ab943a85c3018c17082b3241d0b8600e80150052008c209900100c644d411f9151046e437c118910d045608249b78575088208949338063226a08dc86f823f22a215d48a28563003a00540148023082608c488680671c6a38dc2bf858f0b1a16ac8a3866506ba04141b790770f5a1e9c3da873907064e34223937f2159018e94291510472437c014822b00c608141048605046644341108257050a008c112868105c20db403e80b486db0c1c34b86bc85c300a494291510472437c115806304121a049f28377040a1814119910d0442095c142801d02b250ec1ab4063845600a4942915104664434112823921be007400a80230826019c03180ef1c6a38dc15d82b302320b849e590010b2204548a3872f0e6a1ec49d6914b02b2499c9bc808107660edc8a2914906ba0db4a359476a75b129c2b9904100c603bc9bd5285803a00540148023082608ac0158e351c6e52448009285228e0ebca47910d045a437ca49868505c2162c358938f275a16faa49d36904124dbc9d6549182a20464a488677060d4a162b990410456524c15d93692296113411593692296007400a80290046104c033806300be03bc71a8e37250a1a8c33b86b1091e19943ec81050e3641dc089938d271642b2942d36922960c1c0aa92852159524e08585732082018c11580ef022a1cbc2539493228a4dd49bd914aa6eb0ed471b81590d765214217936926ea0bbc9e594958aea16faa49c0ef00c6045439a87b10ae64104033822b1c6e0d74a44836f2296158c0ac86bb290a0eec9b485bf26ea4f2aa44c35d00ce018ca4493970ac61cd43d8836ea91311340338063272e1cbc39a87390f6a1ec43f0848b091e1a8ca44549182a248643588306a6d305649b4548f8b1e0892942c535250a072aa46c533291745241d58388a913019c115835d07020e0c1b6857f07fa16fc1dc9148a8e305eca385487875e0e32a42c159077651f693384a8a8f71a9424753e5840a4f94104538b82f6520a33cc01d002a0ec450245739c6e38d41158573226a052c33c938b22960c1c351806700c651ec856948509261484a3e5485a8f642b407b900101fe41dc03180230fb21c6c3f894839e3a520607480b4a8ff1124a3ec1a9229d15ce11580291c6a38dc1188237047e443486f9151044a16349cd86850ae551ee07b900101fe41dc0b9806300be070c3ac871b27194e2e18386b310671ae49cd4679829619e48a882bb01ee400407f9077045603bc00e801528f51a0e07480b28cf319e415d80f7200203fc83b8103045603bc011801d002a00a471a8e37047208cc11f90df221a44d4911822105c21a6c2c8869f228e51f48a190ad034e06a40ea8f95053a453c37785eb07de20cc90e8d068cf308ac014867922a208cc3944679857603dc800806700c608ac07780231c6a38dca3f939b0d0619e49c585bea8ff0aec07b900101fe41dc080822b01de007400a864705d6052ca3dd47b011251f40e890aca8fb018c02f817302221c6c3ac81c2a8f7019c03180ef00464e2e04083af07720ed48a39149228a045439a87b1271651e61eb9477816a3c72a3ac10300524e6c170936e8e530894886450181aa0fb428c84ad01821ca4280547381b60f5c0575471811e02baa37c24b011151b620884c6a8d70f641eb914d08524512a34c7970e85519e06780c0a8cb16d42fe8626a8c714dc0e25461812a038c05a44c588221312a2fc3b70a9612a2375c04b0dd5517600a801d0111516e0ef82b8a8b3004c00d808885c30b84168866487ff0e5c1f483fea8af0edc0768406a8ab)) (q (ReplayFast.packedGroup 6 0x8c80080c1042f061c9ac8f1c838344342c082168187018c0089151039a400401a800d215a037c375875b0186410407f907702e6518a061c04b002245441cd9001006a0734031800d215a037c38384a70dd61c9c0148821089e453c060817320ee06c47ca914307d6030c145822127b903060258063002245441cd81cd200200d4006926f215900360e6801122a2400401a806307ae45241b69147001a453c0d281ab20ee3e5406a809107d61bac39380c0801b0db48a381c1208200448a883d722920e940ab81cd2002113c1f4800d076645141ae83810f761d14410400d87d2113c0238063003a0054a1d80891e3a03340729391001a3e54391944286db07048208047002245441eb9149074a055c0e69001006a018c00e8015005638d471b83ad2876022478e80cd01ca4e449368f950e461cd404687f120ee041c08281d30db6453a0e9c3ad02ae11742a19379071907060ab801d002a00ac71a8e37020604040e09147075a1194044838d03a64de20e0c01122a20f5c8a481cd03824002172c0cd285d070607f9077006a018c0e081a71f2a0354375872726a50736800813100ca04ec099813f027a42b4820914b226a03fc83b81cd1e3a05ec047836d228a0f0c8a3835d05ca45241ebc3b725710f0e71a8e37075a11941af883328f90db60808e351c6e0ecc211835f8d66119ca3e42e587ae4e24a3941cda00204ec9d690ac83830fa41f5914f00d306cc7ca4011a00200740088069027604fc85682e5229501a60088e05038201a486f9001006a018c077801d002a07341af914b07760db4044947d019a038c07584471f2a45249a28821208203fc2329077228e02441cb930528850db60778159226a0b0408887370f2e50d21afd00103823814008941900c603bc06680eb288245220e6c6a3038201a486f900100c603bc08987370f2e0d7c8a586bb03990d7e1af9145076a00ac2da837886bf40040e080ef02261cd40088e0500c64fcc0669418839b44d416082fa802340040e08e051e3a00441af914b027e103407781130c8e018c015836d07860734a17839904e70e248a341cda8ba452c09f80d7019e42b47ca8149039a09cc8a3440d80c603bc1c983b90f4e50ba1e1c4471e3a0704077900100220d7c8a5813f02261cbc253836d28ba04a4090904086db03bc09f81130e6a3814031802b019a4fcc8a2857106f10d7e07786b5085e45141af90410266044c39784a702664a121afc3bb1c0a018c077801d002a053404480cd06be50bc1ca914708ca51f21afc0ff20ee023c00a83bb003a05340448065027604f4856913525724d94072948522923e542238465228e0d743d44011a00238d471b8011026604fc09e9041229644d49d2936f2735004678e81c1200203bc00e80150056044c00880cd01ae036c06790ad22923e541dc92b90112452c0a48273228e0db40e642738c0a41020e6c01d002a00ac1c481ab273d004678e81c101de400408987350e3e1cbc2538e0500d2437c01a80630046007400a8029005638cc71a8e37285e0e4c24281cd08f651041cf8399228e104c21f84cb06da4e6c3329041020a41dca47808f221a02b40ed827300220f0c1ee87c106be103409041cda00201a486f81c11e3a121470280ef00c650bc1c981130e361d6439784a72296162c8a2946b085245248a692b9215a14bc0e6458b872600ac71a8e37072a451c9c7939b250a41021b5c3930ac60dac1bc9144890b38140778063285e0e4c08987370f2e1cd438f801d002a00ac71a8e37015e023c04690771f2a03fc083810520821994242914b271e451c1cb914901ce02240ac9135058250d2242c0ef00c650bc1c98113005618148a3836d8b160e2a172c3bb06d90706800803500c603bc01182e526ea41040998485215a05cc0c3818b20ee3c748a68107020a2f6c8a581c1228e4e349e583a326b245229e5c133008e00d403180ef005649b43ae8741282e111ca4681caa71b03349b341c1808e0e64226937b0e821d1493687e10382122a5edd0ad0266011c01a806301de008c71a8e37274610a48a28bdb228e0e5405a807d019a49b493387410952111ca0b4bdb9c6a38dc015938f08561992242d00105ca4dd48208133006a018c71a8e37271a41dc0838105275a3c740ca914d090a517406680ed22922f6c8a593a30a8e12a4215946b085219948a28463073a4b448a34bdb81da45240668133008e00d403183a30a621c5422581a5229d1216800806905ca4dd482093ad1e3a06548a68133008e437c01a806301de00a40ab8155229644d417382c1022a1cd43b28485269a4434302948f228d1216031802b015202ac93693f3074645148a4854906f22f6c24285b517bd4eb60119480a71b008c9c55375803a03fc83b817302f642b478e814928750b9604082e506ee4102172c3bb229604fc1d79147072603bc2b982e486ef008c07f9077024f05eca3b4069a002008c034904101fe41dc09390ad27164004034904126ea381409390ad02920ddc03180ef0046007400a942f019a02241dc914901b651da9bace351c6e04fc09e914b226a4e94a3a936f88ce5212702c02926e9049e0349041003a0054702936f22920ee40938088a6eb012c0249147291e44329b7c069208203fc83b900101be487c8a5814d07764dba90fc0df02e604ec077921e9c0b) (ReplayFast.packedGroup 6 0xe641ca839b229645148a893a3085e51f4233939a818703f482080f72002001403f837701fa410407b9001000a030c8868243226a090486f804b024a00d407f907700c650dc39a926d024e04a47ca41c18b3e0bea061c0c31f2a012c094c12501fa410407b900101fe41dc03180ef034e42b40b9942f215a001403f802301ae51da061c0fd208204a406890ad0352453c1f780c2825303f482080ff20ee0244025812501ee400401a80630e261c9ca2291428187012c09280fd208203dc800803501fe41dc002807f00c6008c09483850b024544124824b21be44d4093926d0e221cd43b39437018605ec78e4127800a01fc0118126825303f4820804b024a03dc8008035000a01fc03180230f6a1c1c093c0cf28ed049607e904101ee40040028083010e38d471b813f027a452c89a835f27361ae4096947c81fb03f41a94113a8d2047a07ec0fd088e001404380830226452ca3e807f003a00548f74107820e4dca089c0fd088e0014043802b089a09ca07ec353000a090c886824721be076c1259151010e018c01580fd0e861dbc10a87710afe0e2c8a340fd81de0492061c2c1269a099c05940c183b6084205bc087080d004670980ae800b00141ab400d8122510a002c00501fa03ec00e802b1c6a38dc0a7800d22920044a2e943b1e3a02dc1d2839d07460e5c8a891452296451c217938f0cc902de07c907701ee41040728f95011e00cc066804700c603048a383eb288602dc393914d0e2604e4216914a818303dc8208033008e018c077802b0182452c09c81c0818303e483b80fd01f600ac71a8e3703a6453c1f680b7085a453205bc3d927410046008914b077600343164011872600348a4800501ee410402380f920ee018c014802b027200448a383af075245448a28039016e111c225914f05ca1c1c39181ab1f2a450c999828b04420244a22910c816f00e407b90410272011c03180ef02421d043a2926d0fc2085c8a7851f0529004600280f7208204e4006914901de15cc07b904102720e4c040804700c6008c9c89476801b00140a780f72082007400a83d701da19e48a58089228a0e4c1dc83ab22a2451c226835d00221eb4006401180521ed4060400d800a00a41b785630aca437c08c8208800b018c0778023003a0054800801122a20734006914b074e02dc07f9077018604a40a48005229203b404483ab228e012c093942e800b04a405b80ff20ee4004011938b016e04a40a480c300224544006914b074e0734800806301de008c00e8015285e044c0258045000a1cd48a38f950e3e039404483a9228a51cca414129818602dc07f907700224544006914b074e07348008063215a05cc09491490a665122094d001016e03fc83b90ad02e6030c0089151001a452c1d381cd00c603bc17083b1285e007400a802b009601148a38f9501ce0e24094808885c3030c05b810300224544006914b074e0734800806301de007400a802b285e012c02291471f2a11041d580e70c8e0224236939f071101a6068806881870dc48a380cd016e00448a8800d22960e9c0e6900101de007400a82e101124dd40a58149226a42b435580d101863e5422481b3229d0b8605b802306da0b82060c0c107050f0e0d490ac86db035c067836d21590dc605b812d016e03fc83b800d229640040158371215a487ca454371816e03340a4945d0756452406a836d834e3e5205bc01122a200348a583a7039a400403180ef0056410402380b7285e0db4223844b089a453c8a382e587120eac172914886db0e9c35280c382261cc424740c18afe160439440b7a082011c008800d2296073480080b7228e113406190ad06da03048a2436d801a452c226801122a20e9c0e6900106ba1ce486f856506de1e943ec947a818300448a8800d22960e9c0e68063005603048a486790762055489a86ab06f2123c2b187af0fbd03060089151001a452c0e69001074e018c06042958d4a1242061d15122960e9c06140b7a08200448a8800d22960e9c0e6900100c6008c05b808107560ea48a4914528f20304225914f052a0b9606f821721590a56006914b2002011c0089151074e073401a8063005249b438787350f4a4e5c1b882bb0ac6159410490de8183011c01a80c1215a0b948a7851f09160a543eb40c181be0302172c047006a085c3838295894e208210bc0d503563e5205bd041008e00448a8800d22960e9c0e69001006a018c00e801526e2111c06190ad016e07344109000818700d4031802302e6061c10b90771e3a45249c680c18a661c5205bc7410e8a49b43f080cd0112055489a86ab091d00360e6801122a2400401a806301de00ac00690ad016e451c1d680c12292037c1d280c326ea410402381c18e0e129c09084470711030e0089151018245241d2800d215a02dc8a383ad039a400401a806300560e2406f846508ba41048a78527008e1caa060d001001a42b405b9147039a0304820802b0046085c1d680ef0712111c9a2941681830eb4015936a816f003485681cd00224544800806301de008c025839b018645241db8217016e41040a682e528b902de0119001001a42b40619149042e0edc0e6801122a2018c077801d002a030406680d701a2022478e811f1f2a05643a1873d226a1dbc38d81110582437c05b94250516189c14a81c08183003485680c32292)))) (q (q (q (ReplayFast.packedGroup 6 0x51e6239869f091d51de207849528eb11c423986470d3e123c220525789e2495a262c505098951ce0b08e3789aa38daa38c5ff245d51ae2ff880ca8c7184427e86f0a8bf184427f86f0a893184ca2454578bb21784313545180fe01f418343878d3e0e1c237544f9e6209b487854498c222e222cbc6170b2d511e2d7869f0c2e0e1c2c94147828e04ba1fac3f907e9510e3008626a4f30c3c93c86dca82b185ca0a544193ee1bec4f9429b8bc20a6aa1ec78b058d50e60e48406a86f013c02681b4a86b05541838739848e0dc439c54318b3a20320e4c07f018e4b220e3c1c700ba0722a12c1e904f5507e9f48ca8a6471e6c3849323061d50660f98245259150562fe924ea8070ee420353eb8df631a29f4c6fb19553e5636782531f294f962d784069f2b0f047ca53dd848a089a9e5c5f50e2d4ee604f8170a767025ca4053b1855a0b2a9d7c32b065e2b4a3ecc5f5055a0ca43ee81ef0fb14eb68f287fca74f0fe431653a58c2a0f0440c53a187f20fca8e9c5fd23a54e7e3008282a737180414252138ab2484a9cbc59f26614e4612a8314a71f02e4538809b098d4e36206862aa71717fc371521b8a1e486a16ac2d50cc94e2601f803d05dd4e1612b86011b394dee0b7933ea6eb184c9ba5241a48246e29bcc1bb036e027406553758c222e1292ec61b24b9202630d8808a6e7193423c53718ab20f1c909450d8d3a143437a444582c211129b7c64b0dc93a46288816f1d210d961b28388a6d717dc66b52fb83d219ec97d5149813e45220c9c1931db14da6020803f0af94d9679d90c7030e40829b1c1dd0505210e2ac860d078e20523c7c78f10854d3604c80b8a68b44f413690eea6670fe41f1530581563cf297fc5e50cc9018e1d3806285670ac415952ed86d61992968c5cd0c820c3a966c17b1e014b060b7924ca5731a5c2c952af87822052942c5f70c2a4b322cdc05100a6166a934c5eb05051db6108876d0e8149162fb9223878a0f8a008c08f01ae05d40085221833a0b2c3c5874ea28f15648a34dc7805600b46e3439d8c2e0e7290fc5590c1a2052281c5032785484e3068818a2a305d40c4514b812e05c22e7c7e323ca173a8a4c10702e1451e3498828a28b00fc01d8288a21b02ac2fd8278a15b0f041f25041a00641e40bd8f1e9f2b17ec40a436386c60f327c0c3c709713a4619285e30bd61be432a84c89ccf402483e817b1e4938de1e284b69c671f0c1f24e13a10205fc8074e059f02399c0c5818f1d8137fe808908302f63cb26f9c5e1099136bea3081f29b3b0a14a30932097b715f49eb8204906b0f142e8881524fe1fa441a4a71812e02e250fc647275d07e612c81f88ad317c433685688567198c15992450991281620e83c909852156300825b0501211e2ff89710c8e1b92419c6cf1d2120c61e283d5096920862f9855703de094419a88190ee6472a404c2570c0217b23f8c3c509a64b023f7c0ab066a3c1a3f0c4031b391f76156832927651f66338879f0f3a235c3c585690d4e0b1a3e8c67103de0b1c17983528f77051493447af8b764e9a3d6c55d26f11ea61e28df28f4f0e5496842138736084a3d2c053255d1e0e1e288548a030244280477da7d64fa23b8c4d725fd1dbe2ea8846822f04f408b436f87620dba0a4c04f02911d9e09e9436801b035400640b181b202c236dc0d50db51d7609c937a8e8b08b4a184743807636ba39cc6011bfd1cc606793628e57133c5384729867e0d5a217c14d085d0fa612483e88e2b055ca2f46b9848e513a35ac24b26d11aae2a594568cf308b49a646758baa500a2c4c3af0b11188e30688308c0b17f49dc45858d1e16122ebc1331041162e01e88088ae7034c153941f0ef915c604a943c89c309049d840e381c65092164c5d7059112460ee9222891f0ea4910448d807e484a1b5c2b306d512260b084b4890b13f425a446da5020c52217c467025d019624480650919103607580ba88030ee4311944c871f0eac1c743e9876a52521eec0e10a5a138420087d10fdd0f5e0438085044200a409743c3808e04e438943a58cea15e21cec6010c51045e1608116870b03ac9b343778d760d6a1b8c5d30bc60a021b7c04101d60224010837881431e0c3ae409f8142027c2f6436d851e287a1b5c2b1005d0d7e016820685cb039c20342e18bee0f1426983dc82930524502429f8dae4bb214bc3c107b90a5632686550d8109ce2af855d0cbe194c237821787560e2a10ac081270907ce14f85e3052d074e285851319e507362d686c2824f0cc45324125a47e19dc1b08665056a00ba080c32b062103f604b80b2818746046ab4069898e06942614063a4da1f74248400586a6030c2238005010e020c031914b28fa03f48208e351c6e0d7c419406380c60e64080914680c7030c09280fd208203dc800806301de049c8a3804b0892453c0e6942f00d251fc85641cd81fa410407b900101fe41dc0b983c2824f030c2238126825317f42bc40c381fa410409680c3228e049e002808726e1040607e9041020200140418087005638d471b812722a20e9c1d0914b228a1194a3e94510845049e01580fd2082018409280f7200203fc83b800500fe018c0778023048a0924125910d21be44d416081150e6a1c7c3b2934d03e6099c1b5947101663c72061c0fd2082040408180050106021c71a8e370186) (ReplayFast.packedGroup 6 0x5462732c55d0ac2395e12282249c7338e419c832b196938e655d832d14d538a629a8e6e8ceb19d4a8c4de59bca37da703c55b0abe4fd26f2cde50b02381a6f8c3a1074e39ba6cdc55d0ac24f826c8c55d0abe0e2a5d4c38b1cd52b1e99f88fd82ce05ac91f467592b654ac2ad855f0b7619d42ee83790baa18ac202824b0cbe485436246758cea15742b0824b044a21a62ee85e7053119d6a9586bb049617543258301060a503463488690772364433a8e571cca38e429a828f1be238a46cd46758ab62ea447d88fd0cea02240768ac69caf0c1435d85d50c960a4c1468e171b3238a61a880ed009a1b943d74d918ab61574a958301281a1aec2b0824b044a179c33085d50c96378470483510dca0c741408d911c41385e6f385351c89378671485351bc921a6a958301281a1aec2f386610ab61754325886906a21b9418e82811bc2364470b85311c31378672c85311cad2b1e70c85351bc119d65a688fd03de4f4c33a8ac6aa57092ca95552daa5a32d419d8a6aaa5b0cc41978abaaa5746d4a8f55298ef609ea9d6d331275a1f726d5cdab1b53061c0ba8da8aa4f092c8da55258baa177431254e19b060f647364d919b22538460c4d919b220cdc1988bd49b1b36346ab4e53851e37926d5ce531b550206040807f29e1548e7078e3504da35f2a90ce311c1a09b46bd4e0b846e08ec705551f8bba1754315551d8ca6192c360551b8aba157c232838caa3317742ea8626a6df17549b754e19ac207bc59e4d8da9c2133c6c654e19a7a136466a54c78996531a163c2ad065a0b1a94ec55d0abe5382730c2ad0ce2094c0f7929d1cc20b1a70ece1d0aca39c2726c0ff1c994e8630d93a0942f285c50d870113e946d61dc94f0a1ab435429b85352369435686b853121a9545e2ed85e30c4d489e30d9226aa2b35441e28820a5170edc9455513866e0cec4325511a9ba1fa2a87c0cb0369543692586490c45542e2dd85bd011154262ff862aa77b187434d859aa57316b495c51c58bf247129d0c601256a18ac05e93a0855f0abc9de4e91809e014c23c4df382de3a4432b86631be5026605a80bb0c020262a83c3d907da1cc2a69c2af29a504061568100a5e70cbc97944b98d2212e22e1d43d2492135c0b083c50b855416129832f0d9a51cc2fd863f1069540e2fc833b0db9540612891caa9ff0f1ca5891fb07ed172e2e586f09f03102c7c054fd8f8a4f2aa7dc3ab071953e620884c8a9ef0ab433792788b0f1a4c2c352ed8d0a1b542f283cb25d94bfe36a92ff099153d634786f0a9e71f748e6945ea5eb058497a45c38bf20cc412984b7096a18cc32186ef24f10f9e31f86310c6e19042e143df87ce17141ef54f18aba156c2df5333a6664982911c5f709a6488aa77c8d7266150f619885f904a61e8442084d702c21b7431a8314a797155c367825327954cb6156932d065a19bca1e54ed84960c1aa75c249040d098615a8261064953a6327925aa9cf09b481e54e586ea110a2c3c60d0b0d20a62058828890b0f1c24247a389be17dc96a4639812e00ba18bc6430c720d343d18316a9c71a1401f803d05d9388e90e8e229be737cc37c549d8aae17cca4e9192a9c30ebc1c554dd8aae5372a45cab5291628d2a6fc27b01b209d2a6ec5f51cfd536e8a68fa9051e44828e2c25123890d6e300834506b553662df862ca9af13f48ee4dfd9bfa43c2997c6cb0c220f0440a879f109a4cbc18754d58f861d429dec33d27794a1626f9284a9a70cf418f54d1877216faa67c50b0de9533625086770d81532e30c9464a9930eb41c654c786d210ea3d4c2510f5151be1dc946ea98b13543c1c5fb01561e0aa61c3f90c55530626b94b0a4fb186493e54bfa45252f61939266a977075498a45798d0215e2951c6810d3212649515289881e4a22a5cc025005205c29c1c73f0ed64e0aa5bc08d017d13063328107098205c2a5ac5ff0ce61b8a262c16f09893f9e0a7920a9def3bdc0ca8fe6a3d702ac2fd91eaa96718146b346458d9a49cc2058644a963102c27c91b8a6e34dc441b54af89c61312a56c79f0f421f0c92487530a4f136c0b083c5294e12d4293819aa7db058426884ef27d94cf626a933ca95713e491454a9878a20529cbc5f5272d4dc63669370a4bb1b5c92e545f8d22517a998c5f526611ae62ff932483bf077c35c412580a60492a53c3c5099a0f8a6d2c5f5266207bc6d254a597262eb41bf8b88a9070cac1978adaa5f71e2c40082c725f61ab2745ce8b21b23fcc0ca8f0286b70d6c31582fd2905528e1dc82e4a943144437b53ab876e101a2e6c7e70fda20a493f85cd06294da630c943ea6b7180c9b44203868a080c9d5837126b60a22386c70d2395527e03e84068cff0d1c33f429787fa0a5aa4ec3c124d5141e28392cea937095418746e98bb21ba2a4cc2590441525e1b08378a92b18044065493876e08542034d118b5234429dfc3fd277d52462fb85f114e5508609c9420a91f1a84332410182c2040224fc43f0886127c1bc52af8bee4abaa46c66b058d522e30b943ea9131b3c3098255102950f6a1e879ca483518c27e9240a90b0bc4a0a91fe9b3b095c6ce548385fe1f82a40c505098551f6300828906e251f2a3fc67d24b551f6140935ba6b650faa3dc48f08e9490e12b92428b9350546aa44b9a4fe21443d09249081613ec37885c90971)) (q (ReplayFast.packedGroup 6 0x3c402381171cda0524727813d006a156c2b080db001e044415d82c11c2a50341058e3d2856099c154400f81e2011c73681491c9e04f401a855d0abe1cbc39a84a724da0e4c1cb8e6b071a111c0904007822e39b40a48e4f027a00d402781c103ea1cd4aa180071b3e01143878763015a385416087670222376c077800f03e20a946c1826d1c790a962b0855f007618e2056c1171cda550c01a81c10292393c09e80071b3e0114387928d03ea1cd402785dd0ab617542b0855f007e0a9415d811101de0024079802f1bb6025c6c180ad04ce53ac31442a5829238f40228e4f027a00d42ad856105e2082c71282670549001e08b8e6d2a8607d439a81c1009e0524727813d006a156c2b08e3d000e385401f8e4d1bb603cc08882bb057e0bc4a06820b1caa389473a826704fa54f46c1928d0dd5001e0fa87351c7a045c73695430382013c0a48e4f027a00d416087670222376c003800f1c9a1c3c01d87631b0609b40f841f5822e39b4aa18035022e39b40e081491c9e04f40fa926c841351846c141f5809238940a48e4f0ab607d41788e150582219a0fac10b0cc2157432591ff05d907061c983a3072e519c7374117822e376c07981491c9e04f40e082bb02221cdc3cb810b0cc2192c176855d23fe0bd471241c18e66385408b8ddb01e60524727813d0412044439a871f1c7a07046c1826d0dd5070620687331c2a045c6ed80f30292393c09e820902221cdc3cb87350eca1c6c2ae826703ea19e47128a430382399473a41c18292393c09e81c08e67045c6ed80f30292393c09e820902221cdc3cb871b281a39d435382fa8dd7023c06c80ac8413045c6ed81491c9e1c6c09e80350ab615742b0855f05820afc70a8e5504125034105827d1c7a021c73a82671b0603646d886eb0e39045e0a48e4f022e0aec1608e15281a54620e1c26d1441045e1c28d8303860524727813d022e367c72f95310e65045e08b81a31be9070e06c8e3c822f045c06e8e3c822f0524727813d022e070a38dc23b1c79045e0a48e4f027a00d42ad855d0eb21d6c38d8793022e385471e823b0e8a0aec08882fb000e1a8c35387131cea0e4c90847458292393c71e823b027a00d42ad855d0ac2157ca0682091cea021c375c6eb1751045e3ac871b022d1cf62ad856129d60d14a0641498e7a4a34a8f8e3d102237d43a280dd0f4a05242ea864b2a32092c8da83b91ad60c1437283410dc65164a2e8171097e551a6b5c24b236a0ee46b5886f23dd1e9607580e71b06367c3d2808d015920460a4876b8ca6177472f81a52a6d1d160a4951f030e0e146c141498e7a4a346ed81491b0605ec71e80d90f4a36c20a4cddb01e61d1439e871b029237d4a11813b02220aec8fe8e150ed64df411a8e3c8ed7547c3b5954b1cea54e4aa2476b81d600ec7378df10ed60e6473a814b1cd6092c90247458092366c71241499c7a052440880f30e7a1c6c0be811105760b0c8fe8e1482930554a8f80eb00761cf43b1813f026639bc6e183b7241a052471282471c2a0d4472a826b0e894df671e80351bea04ec06e942324dd4d5e0bf81951bb64d9c6c1481186a239523d2c55b0ac2099c13693571c290f0e1e187268eff14fcaa3473d9b3600d471280490efe370c09995412a8a1c3c39e95431cd91cf63bf8dc301e21e9439e83b7075639bc3ae8e6a8f4b1dfc6e1873d0ca6198432c855d0c96204473794010f4a4df473548119c4a1dfc6e195410e7a551440886530cc219642ae864b02b2552c73a85d7088e54fc3d28e731cd615042c084a90d461692aa2c55d0abe0e4caa2876b2a9639d41cd8ba8aa97092c35d91b48ed70e4c32986610cb215743258e6f073250043b555458ab61574aa28e6c8eff1dfc72f5545874650ac73786bb28991dfe71295450efd552632985dd0de51dfe7128e3d045e17743bf86530de615543778e730366367c06982a6aa8f39cc72f86530bba54d2aa2c28d1c79550e0708e3caa8308bc71e553f888e15742af844b089e39bca648e6aaa7b0124119870e8e67367c2c594b70e660442a9dc1a71cbe54c46cf5539872637c41cd9467aa3639aa714c42d1c515116046855d0abe1b6ca338e6d07de085c735476b8f4a39aa2c5c5dd0bce0a746cf8e5f2a62023406794450e4e1dac007855d0ac208a471295391b8603d40788ddb1b660844118822d1c9e162c70a553981de029402795391bb64aac079803d1b6554e672f86530bba06bca9bce732a6b1be43778554aa6315742b0828b052654c2a22c55d0ac202fca22828b2a6308a4712529381a203746cc4e198bba1754a9a4e0d848a46d25b1c6530c96366c5b14d6b8ab6157403d95310b7d2d8e73286be8ceb194c32586bf0d82054ca8545558cea17742ea83590aaa18ac33a86530c961b040ab86bf12b2256c076950a8aab54dc5b1867506b20d4c2ee85d518ea189c31591b5049215546b5929318ee1c040ea8c689ad738343548e188aab31d42ae8c710c1e0c9c2ad8c6d0aaa17542a58c690e0231dc3038341252648bc5778a5f185a35ac61e8c5f0bea094441a55378bba179c2ea82992a6b399431347af8bba175431580ed0f5d4a4e2ad8c6d0c0e0d1c57781ef178d2b1e56380510bba179c9498ac6aa6702442b94ac78cc22b1a04ec03d0ac2157c04e80f9005d54c62ea806aaa5f094c93c552baa16) (ReplayFast.packedGroup 6 0x51a047c0e91cde050c00780a50a3a12fc6ed84db0956143c0e28d911cd61134545935d0a66022c0478e6d26b2360a0e2c1c5128e0e4c0748e6f001e029428e84bf1bb615742af8e6d0a6611dc1c883bc81d303a428ece710a3a37d429780071b66029432f85e5098e136c01e85610abe22348f3451d814a197c2f2806889b702942f2865f09b639c4263851b00d237d228dc0070a3636ca26dc1c5014a003c0038db30ca6192c25f8ddb09b610b428e8df502ee3954a2586c08a3b10b4329931127b1136e00780a5097e376c26d81c5000e36cc01e801d00464d646c18175030237d472a80ed06a219d226dc0a5001e001c6d9855d0abe39b426d8df50a3a12fc6ed81a90356143c6e183911b3e03d4735800d0e4e045e39f875d022d14760038db309b637d40a78e6d014a003c2f2865f0baa192c73884c7087603e4152920b0e863a0c6cf867f29c239ac1f58cbb09ba32fa26dc0a5000e36cc2f2865f09b639c4263851b831e03e428cc7431b05136e73680a5001e001c6d984bf1bb605dc72a9405022e07140038db30ca6192c23d83a30d824aa416e8477283a370a23bc14301ea07d424585df282d07d62ae855f088e1134a438e6a838b11dc6fa81f5038a3192200c2910ae507d6052800f000e36cc2ee85d50a1e136c737814903ea1aa472794270a3618920fac0071b660294007850f09b639bc0fa86a91c9d07d60038db3014a003c28784db1cde1574a13840103e9136e01e85e50cbe054c2548073085a4fdc2634477aa92029423b800f1cbe06ac6cf85550bba179c71e829d0dfe1bec1489471174511deaa48555014a003c2ee85e70cc217542ae855f0356069428783911b3e376c1928e5f1cd6024423b834d0c4e38f431591b5045615ca23bcc27192e0dfc64541c58a5e11dc73840a5aa920294738851909b607142ad85610c0e53ac28dc6a3000e36cc2ae842d1cde1aa472784012a3d07160e280a5814a132c133834e8a33136c052855b0aba39d428d8e710a3a1464a0d84cf155a167c55945198ab6157426884d71aaa167c6a8434f8e5614641a7451d84ce146e0038db3085a39d426d86a51cdd136e2ee85d509b6146c2748627000e36cc2168e6f001e147463285310a6a39b46fa83b90352500228ec0071b6610b432585d50dca16ec82d82dd283a500228dc515001d136e052800f0cbe17543258e710dc610ec94384da8a33134426a8cd889b7319426784d1156d0d3e3958aa5099a29da0e2c4e91ce102960528e7109d21754325834f0dca181c1a381c4869f029473880071b660d3c23b8df5085a39bc30393471b06003c32985dd0bce192c0d28ddb0356060472f8d9f1caa0d4471e829d1c9e1b0414886a916bd11de0038e291b650d3e3038b2505ea360c0558ccc85eb181c2ee85d52719029605282f5152a34ec26f8ccc85eb029413982eb953a1364537427389b6137466942678baa4fc20e2ca2b0ab62a5c2b08a3d041607bc70a40a58baa132c9f8400f8bca197c739800f1ce2130c0528ddb095a07146c181830a362a520e2d4611b3e003c73980071b66197c32581c5283a10ec13383ed07de39b473583b72a35099e739800f1ce202946ed84ad0bca197c26185d519fe29f426e867f1a0907160de80a58bca197c00784c31ce6001c6d986530bba03e40528d831bba025c0278e9102e2370c23b953f243a26f2052c0071b660a9405281c5001e367c7388e731cda538428c83ed197507160038db3054a367c067800f1ce239cc13380ed1bea38f428e818f288a1c94391928d0eae1e940e281411c9d099e9d5800f0293197c325843a801f001c6d9842d001e39cc2908e6e801f39cc00780e91cde09cc0038db30ca6197c330864b02924bfc15282671b3d0a96026809c84e7111c22481f11cd5099e739855d0abe09cc679839107de39aa0a4c0e91ce6003c139814883eb1a9473a41499cde07c4735844909d22a2c303840d0292360a0f8c55d0abe53ea0a4cb1d01563312074c007085a36ca007c00f1cda39cc0038db30a3e045a007c0071b6605246fa8e6d0ca6197c0748ddb01f210b473783a3001e06846e1847328422704152809d0b16360a074c0071b6639b4739803d02ba10b473781f101d21f5c39184a704ce370c02780f703ea48fc04a808b0db6367a133c0f52a7e04820fac03d009e03dc0d392aa83e3001c6d985e70baa04e40a28dc31c9e5074a1382dd1c2a39540f88d83050e06041388a2c83e3001c6d980f7007a013c91f941d1cda39cc2ee855d012a367c17e83ed259254ec5c24149800e36cc0a481c18286045a0a4ce6d01be001c6d981cb0eb64a3c0748117885a39ba074ce6d0746122c007ce730aba157c2238449072239aa003c00702920d62003c11703e2360c074800f000e1dfc9ab8e70822f07c46c1803b0216177432f85e70cc215742b0855f0382014408b8229053a02540d3934e838338f40a48e4f1cbe07c46c181c1027a042c330864b1c4a21a414682f516b22cfc3c882eb068e1da45b086fd069d07c6007800702f6376c0c3876b1be9045e2ee85e70aba15840d1829d045104462ae8561044902b66fa85dd0baa1524315400f82921c6c7274007822e39b40a48e4f027a001c6e180f1015a360c0e081112a86003a0e0c1491c9e156c2b082bb05820afc70a8e5504fa082a056c0071b86))) (q (q (ReplayFast.packedGroup 6 0xfc37f898b13ba222c6d0925b0d7222f41a08913015625a40b881ef02c23b6a36dc5330cfe0a044f586ff13f919fe33f86fb0dfe27c233fcc650dfa28422bec03f00821a042a0c5fd0af90f6601f804107b60f648848541220d19ee01d803f00823c447858f1307aa150478645df882200f4020867d0bbd14ce29989588cf30d1c3cc46758cc6196a31cc5572529189613790e68a6747e429991f50a3f01dc01e804100f6191c28f45df89ca110a2c5cfef1dfe05ec8314543807a00ec73d4533807a01048fa92530c8e195428dc51b0a76110228fc6550d3a12a4220451d8bee1fc228dc03d0082191c32a84428a334fbc25945019fe24b3483244db9d7e3fa40ba8fd4898f25bc1408978898717e4a97444fa7ce4982226c98b09e226121d4c9bb09fe26a2152c2a509f613e44db42a593aa13f44d1429b807a010424a843c850319ec9ad40f9819e03e4a5b41f180a201342f5829a838b0ea4a4b41c182ce0adc99f4149a44a4c841104111884a10cc332405d8a96547a007d51f001e1034a8f805d001e033400383690cbe192c05a80230d561104088814f068a0472088c3532a3e017400383690cbe179c2ea864b02220d4414086ab284e1102088d51f081a003a047c00706d2192c261405d801e112c047805d1b2a034c6f3408f8046033405a800e80bb00ec2b0855f011d003e00780d9038204440a480f103e238fc6de80d91c8a1134003835d019e36642258de70ca6177432f86610c96124c1528dd501ea06ac02e81c51c9103c6329865f01e211d2088c00f01b6044406c8e428223070400780d9019e03341db844f02ae36640268217098e54ac03c8013022221a406544c78ca6197c9bf81ab08f1113e00780d90896379a0e0c00f01b2112c0e0844f0a96379a227c0db0896194c2ee8df90a863a1c37c85550dde398a0e0c00f029203642258de7000e0da432f864b0a9210ea0a4c00f01b2036c7214061800e0da40a4400f801e36142258d7500c23a0c0d58d6d01aa361c0f880f187565002030cd8f0ca61774a9a8d80801f35c4329865f06f6003c6b780f100c213ac23c84c7089e13ac003835d06f6112c6ba86530bba197c330864b00ba07046b681a3038b1be497f81c50aa9131e2258d75000e0da432f864b0926151c2214493a866001a007cd71001e113c030cd8f00c2112c0d58d74801f003c6c380e11af1003e00780619ada034c6bc400f889635d4003835d06f635c432985dd0cbe198432582a51ae603d402e81ab1b1e11e497f80610a9207140074061800e0da432f864b0d5610ea02ec05d00c2124a261c65f0885085e2ae855f042d124e249812087030d741c044ad8eda047a249c7410f720e02225c44b28c24a4a079c0f3285d084600582108917092c92c44778bba179c2ae85610486088c96e920c8897037406b8d788893050c09a8dc887ff3a3c6e88e8087db092c90a43bd85c650321c8c53118c9082637f8a8a83eb3a241f58e80838f02342b941c589ee39f20e0cd8507de363a0b1c6fb1505051e19886dc815f02bc67f84d71a1103e68e885d681ef194c2ee86f30a2902be26e84d11a0902b60568cbf09ae32e2056c4d509be341204ec9ed1cf90256703951e81173734008c0110892112c6e240119cee113c6e44007800e156c2af93f5000e156c2af8379076a5492007c6f90aa9001e32985dd0bca197c2ea80071b66003c0568e71028e00446cf80951bb603e40458e73098602746fa854b092a48b473686f907da1d0c2aa94e11a4232e426b8a6c813b194c2ee808b028e003c04e86f90aaa02546ed80ad1ce2146c2f2865f098639cc0088d9f092a07c473583ef14fa13ec53d409d812a376c0568e710a3600446cf808b1ce6001c6d980f91cda541c28c408b800e36cc04a8ddb01f2051c0568e71001e150c6fa851b0e86022a04ac0111b3e051c0568e71001e145c04a85430a823a0c6fa8e6d1cd605e4057800c812b02b40088d9f028e39c400785170aba157c73980951bea05e404e83b701ee0fbc5d440f781a24d4c057c7230381027605680950a9e003a04ac0ad1ce239cc256865f0bca057426380111b3e051c00785d50c96152c73686e309420fb42808d030df63412045cd830022367c0a380ad1ce2003c2a08e831cda538473583eb0e6100460a380ad1ce2003c28b80071b66013404e8ddb02c6022c6e180951ce6150c6fa813528c2360ca708010812b0254056804d000e36cc04e8ddb1ce2060c1044095815a39c402680071b6602746ed84ad0bca058c32f84c728c25384537408b82c639b402680071b6602746ed8147015a39c40078517007a03dc0d9923f1ce6022c04a8d8329c2060c06d80af0e421f4c1ff8e6b075a546a0b1c147001e194c2ee854102c507063ab81c6828f0524056c00f015a051c0078517000e36ccaa3853d0a7639b473783a301be07040e28e4f02a207d46e180f70916111c09741f58382003c28b849309161a940fa8e74838b39bc73683a3001e145c35484928383003c28b928f27c5058e73986f90aaa1bbc72f4147800e07046d941178ca6197c052c04f00a611d2047c04d2635003e00780071b6615742af80a50956136c28e84bf1bb6023c6fa8147035606a41c88d9f1b8639ac04880f502c6045c3a44147801e143c052408f801e029428780071b66023c6e180e981ee) (ReplayFast.packedGroup 6 0xf450588fa807b00fc00b803d06020b9c193865b0cc60aac03b825500d615f433685f10d0a282c40e8dbb24f101de493807584d2005a035c28112a9010620584b6802f127c140806b0c02174c020857711fe0054009807700ea005c03c807b044235dc95888fb1436233c948899f0bbe283224fc5d1007a010424f926512e2191c32a851b0a3d17462e8857d8afa25122e8c5d1050218bc32288ff0ba20a0400a897f069609541568281002a286c2f88671064e00ec01f860111460a0c2f586750dba20dc8f2831502c227a414080150536285a33ac281002a286c26f899e8c8b004c46a462f8696158c03c807b0c02364c93185be8ba300542e8862f1416248a317c281008215dc01d803f0512004c00b8079044235dc4aa88d5115a2514495894b0bbf1b24128860f079d174624f85d10a3e25c22e8d27d093f00544ac444d830e05cc76f43d9855a0f62222c671263d0a062228a0b0501108615c8420888b0a049dd851f12e20a021ecc68d0c890a0600a86b91246127c467899f11460a0400a8a0903de17d400988fb04a24eec4fa803b007e02ac19a87ef04f60d043b987790bbe25fc3f187530f8a149c4f442a58d9a20d200ac01507b100661a682550889005622682a50ba2127c4308015118a1bfc9dd88bc802b006424f80150be6155c30986cb278a0c9c1a088b304aa20d42ef88b8898f0cbc0f7870d0fb90a962e882510502006433e85df089a17ec152889113c24eec92d80ab13d60c9c1a08de3098d11362ef867d0ba2184c4c288790bfe1ae49dd925b0dc6241c22683270682132c4af834d055a058418b8518854b17d42ab85df0cfa174412886130d9601dc03a807900f60a9444386b924b60f14432832706822054439879f0ce90a962fa85570bbe19f42e882510c261b2c1528679078a20543f495050d7218bc48146798d722432152c5df04a2184c36581ef10420cd48e583c50ee60a948f28675869a208a2e8c281002600f402088ef0d72155c4688671277623a437f88f5278a0d0446d82ad0cf6177ca1688e511c6191446f4533a0063c7c0c390ae893f0d248a243d9803225521e9c68523a90ea63399334803324ac1e9857d0d0a1bec36c849f0cfe27f400c83d9075219b438d89cb0e3e279224fc6d90e6a010401e86750d890f4e37e86fb1256004c01e80410a6615f424f83d311a2229447a88e9066e19dca1683a90cf1127e37d85f70db21804035891b093e137c44c43d38dfa1bec03b8075007a010403c807b07a622a448d89130cee50b41d489092a261c7c48643d3915a184c37e86fb0d9601dc03a803d008201e403d8251066e0f3c4fe89eb0cee50b41d489c30e3e278a1e7c3370bee155c0f783d3238e0f3c986883f0eee1b6c40a43cf879e0f6ca9485d087a70cdc2fb87fd100e1ecc40c877b107a09ec1e9930c8db70f4413d45338cda19bc299467b802600f402086890d2223d4a1688e28cf3238c38f88e48a87185c95c45338afa245a24fc01311ea00ec01f8289103e0a0c1938975049e0d34a7b4269807a00fc342833d23a9006601d803f118a0d14144401591920a0446040138a66004c399801310da010400c803d285a14cc00a8269093e177c33c89070cf62434484840b298a0fe436d449f80261cd42994269802a004c4368041003200f4a1686770a6600ec01f82690822177c22189d113e201ac27a89990e4a02ac0f78eb71e2612fc76d93e702e606ac7784269802a004c29987350a66010400c803d285a004c33d886d007600fc13485570ce207bc499892b127e24e434887ef0c8a0d041568926854b00ec01f898512ca0d043f7401380321cac4aa8019094219dc020803d0d8a195435e859d0cc6196c2048dcf09960ea4436942d0a66004c184825f25860c94193815d054a00542a18909120e127c48687318cda48a22a1c5f900824b5441f883711ae1f8c99884b30aee278200acda11159004e4368019008200f436286630cb6368433b83a90e56005400981710e620d2c43681d5007a00ec2a18de91fd200f401d91508e630cec398473592aa1cce37e893e8cf300f401f867884d3006439585df0502010401e942d00ee01d403c807b138626444f189eb04d2102c266861b0bfe224431583f90f051cc619391451c5622ca395c4e71b9d1c960208577140509a600c80410aee09a224fc019008215dc24f47218d2e16b435e46db8bfe498233dc67b137e13c44dd467b89ea13ec4ee45c3875224e224fc917260e25ba134cda111810066134895500321bec29943d9807a0104207849508810ea601e80410822138c221429b8822138ca404269a7761b6a00cc6db27760ea436d8533142236842be88c50e3600644e5829b0b86138c4f2401993fa19b4365871f13ca10444d8861109fe138c4fe866d0aae17dc01e8019007e010421e849f0d0a246c0f7867b07b21b74872883f04d24aba38fc4fb24511c6e19d88988b870ea450884d30a6615f44fe866d1b42231436d803d007600fc020840f092a110432786851132246c2e180ab2a0607bc4ba883f106e3c2c12f87c30fc63c2419292450dde057441843a9932a1c6c36d42a58dda0a941d4471b8a661bec9dd89988e1f3a348e346db8db614cc33f867d0bbe1c3c632899513ca22642f9925b266a0c9c1a088c512ea02ac1298de28e1f14cc01d80150026)) (q (ReplayFast.packedGroup 6 0x4d2444794cb114115b645d86fd14162332162c94907ba0c9c01980390b4e173c2b68977123a0ab416283df07fa26ca162c037006a1f043de878b0f920b14179905b139e492c4d9456d8bee15b430e86dd0ba21bf433794cb124115b60198039107e235c3e1856d07be17441fc93c68b9f27bc48889670b9e22222efcf471e3216047a945d1911e17444b6456d8a0617cc2b6891c8ba3280448a85cf8cde1e8c3c7874a8b4f26244cb890512ba19bc3a586fd0f1a267446b94cb0a06263a1eec3a9068e0d04a5a86730da20c9c01c8007006600dc01a84e507ba258c4ae8871120222c44b383c523d617ec3c5933d0f7a1f8c40989610d32103c82d866505e60aac16243dd806600e401a85a707ba242c48288a702c217ec0ce94d52679169e01980370072221443b885f078a17ec129827b24a20f921eec2ad006600dc01a85a707ba22da2d3c033006e00e401a85a70e9e47ac0ce81611305169e12982ad006e00d43c582cb058a173c17989db1306416c8e589b90ee61f2492589a68a0f067c29b83de8a0700dc01c85f10eb90f862f886c70c390f760b085cf244101569dd89530a0e140c02a89490ab2174436480330072281c42e85b50bfa07fc40688cd136a23e44ce85f904a20f049d287bd274e0f8202ac92d0a0601544a142778602412a02dc5090501015642b85070b6a141c4a4867909fe0dfc319860b0a0615640ff85770bfa203472080550d92016c0198037126e22ac46983c70bf2094473f85df10321fa43e5877323c652c41f8827b04ee135c1ee40558a2e015402b805b00b2075428291b321a2169c0e587f30ec119e64988633893a1a6495245078a0625244fd87631392141c50a860b2776283c3648559132617dc4d783c10cf21ef43e18819107e225c3d189190c66080c46147639292140c4fd89af132618349dd8a0f0d9215642fb83c10cf21f043de87c3246e206441f86230b3a225c3d18919261e18cc46146798bee1d9a281c6790a0617cc9dd8a0f0ec620143e289af0ecf1d9426f88968a0719e42f985630ece1d8c40287c50ed21dac2508677126e138c97081c50a0626843b284df1101140e34c85028ed717cc3b188050f8a1ff43fd8949006600e43b583c10c460f842ce93a68ed717cc3b188050f8a1da40198039134e0a6c1df83e509be21f23b4c03300720f1426983e48ecf4eec4a94679a776264c33c899686ef0ddc31646798be21d8c3d9883d10b61d9c4c19267064e1874265850503aa412c2a6854f060619e23b3d4bd0be21d8c3d9883d0c3a135c43b474b806e00d419693b08c67094c1288973260e23ca2b6c037007219c42b645cf8c6a18cc019803502c206742e7874a8d8f1b1c3b14765806600e485641ff807a16d40ff862d0cf21c9418286c28ec700dc01c875d8cda15b2060c03700924fe4060475b826e047ca3492088dd7036411789d90dd51d661138229010e00b41c547578d260dfc30684f9078e102c75783f08e930d3c1398d3a88ef04e409f8fca8027004c23b4745802654aa3a1c01325151cde0098ac68e6b004c47e47338026542a395c01325d90d6e009835a84c7004c13142b380260aca392c0130fc10dae009836a824b004c092471b80264f4a386c01327ed1b6e00992e88833004c20c46ad80261dba33fc013255919ee00992aa8cf3004c41d44138026104a33ac0132419196e009909c8ca3004c902402f802600ba044c01301111926117823b223109be137826b1d3d147e09b851e8c432d7c1a68c288c3b19b477942238c421874111411f826e047a263c253098d0f3e36483ce8c8b13e4a7f462f865a53da2efc6c92389174e28b8e2286530ca473042c78cde0b1a0a3c5f9028d09ce2688272862f184c18b4381872a0e02018c3ad0061174634a94ce898b138c26245c38d0a4bda14fc685053d0ba634282e885df1a141774483881e120a2c1c33f10a915f636492ae8ad319c46d2451f80721e9a109c2330425146e19d83371491127e207849903d5120e029804f09321a6423a44658ba6176c14c43a3a4e647ec92542ed8d0a0bb21cbc3971e920e647a14397872e0e8c7a243d18b62389a1d2c01323dd0e36009946e802b005455b8d4909aa33aa00ac01509be134c54d40c1846a0a340604281881e1a64470427586fe4d52134c5830c920fc20f5c677087d048e01a80331d69048611880f385f251a4091407b85220a3c89540799f363e441468fb080ef1a6433b92ca80eb0ca412982ad03de19c42fa883f107a20dc46b87770f1647948e3827529be09ec16382cb062a0e8411d817b027a03ca035c027005605c201fc139024100f62fe85b5074900ee009804f0ca100c6232936d00560e3200bcfbd052644c200aca7509ae3342009c01512b2005c342806b10da004c72384d70b85004e2be803d002e253c01f82ab29c61a149c492631296167c00988d50c1e01d44938255068a22b4436885900f6158c03c85bf05e60d44193863b00d619b42f88557007600c436e91bd107e20f446b877710024ca42b385690d5a24cc495839f07a207ac3808483221a4ffc782403f80d615f433685f10aae1b2400a826912b200fc36e883d294225c499489390d0e20a4499403f802a256403b806b064e0cc445680170d0a4e2432b803b007e1bcc2e985e3050d09a6035892b09be21b201ec0150026) (ReplayFast.packedGroup 6 0x30c231ec5b525360da401e81e9296a132c9e28327177e1f743cf82c518650c4ea3883a915c60c4431e82550a4e12242da8a0b0bea52d426593c5064e0ea40b083130f424924577881700ee2b8231ec4890bfe16d440683a91579149e1d48a230d7228ec18884891416297c2fa92a314a253cc52744898912149c5058aae8a4f282c1d48ae7062217d4a38863d08da1e843a992490f3e1f0c24493c5064e17fc293922d1aa5149e67180ab0bf6149a31ec4891416350a244c3a915ce0c442fa85030c7a12243b79471199d1dbe28185f506220ea4573863d09121ae4a388d3f17f2156430587dd0f3e3e54680448988da1e84924876f2776353c66e84f109111dbe236927f10a24f1419385590c160f84278876d2776335a3b6c2530bf60a9231ec2530d722aa452085590c1651c43ee8a9714e61e7c2fd819c8b4f4eac3164239a1b6429c89791251ff63e3411c8565074204ec02293508623169c18885b514160ea435c803d27be4a6c9e283410a06309c2fa93bb28e201dc3be8e410a2a46ac89685812335169e18885b5141617fc40693c50682140c613855907522dd457f93bb28e201dc3078251195632946428c9b0bf606743f4927286234f141a08a0b185a18f418893c50682140c613860b0d1e1b2c2ff880d0bea52d426583270d720ea49dd947100ee1df41f0884d109621243bb92470b4e2f3c5318b6b15ee327c63d81ef2a01169e3b68c7f1792169c63c476d878a12c42058af5192a2f34530882116d10c4650585f5296a132c9e283410c864eeca3880771842306c1e28c2d0efa3804188463da78a0d042818c270bea52d426586b90bfe0ea42ce876d0c8618f430d926123f230b49dd94710ede0f84426884911ae491c3b98c2109620f1463f933117911dce5128af10b662bda3b7c4eb0efa0a0428394188c7b4f141a083a915ba1db431e93c50682140c61394b509961ae42ff8bb714962d3ca38860f1842306c1e287728edb16749e28341064e1ae41d486730ede1db436082f315ba2edc2b48c248edb140c2ce93c50682309c2fa86b907521a5434c93bb28e21db4616476fa78a0d0424c9471277616742818c270bea1ae41d4876f0edb1df41f0884d11ae203c3b68623183d1dbe9e283410d5e25c4616476d95e62f2c9988c888c731ccc1d281cf06b117d650583a90bea18e23b5d41d036d1d861a68abc8beb51c49dd93c5064e1ae42ff85030eda1dbc129834d0ec217d403b880d16aa2d4459f8b590eea28da2fac34d04a616d43b58b5d16b62d4451b85590c1617d41524775855a0c223b0c50312761d845ab476fa8e24f141a08c210eda4f141a08503184e182c2ac86cb277652d426586b90bfe308c5db8a4b18360f142fd877300ee1dbc60f825125a51dce2fd80ab0b3a16d46129331104220145a787c526651dbe9e283410a06309c9dd85ff00ee20345b68b6916ca0e8c5b3476d94164f141a08c2d28e2282c3b68c5e8ec3186ca3585bb0ece07243b0476d84a6282c9e283270a0630f452f8c710bf61564152860d18911dae2dd861b24c20b94a0c463995de51c41d4876b0c722b8a3b5d3c506820ea456e947107520d345718abd0816186c3b54639a7761ae428186cb0eda0d345728ae915922b7c55e868f055a495ca3587e70b6a18e4573476da78a0d0456e476b8a060d3457088af157a01dc82d85bb03920e923b4c5ff0c3651ac93085bb05ca0a723b3c1cf03a21cca3b2c3c9079600ba0ecc2b1040d075e0ec81d70eca1ccc2a5862c8ecb07640eb871b0e66100c3164763880a100c3b0c3a506b11cae12a834d062512261e2848888770f2439540958cca025421d475d866a2bfa3a7c2b702ce0c7a3a5c2210486091435f448d891a19e48ff47478492092c176472789da48a2363c7011a6919e62d491d28c77126424a8c648ba30b74a0e45cf84ae5262256c2e905620882244c4d10911002e11793830e4e02fc004800b0959172e1a693428b670f1426a84b08b4f102c31c456d84a21c5a28cc80d0c5a4f9c283c3ab05c912be22e851488db058497943df8d2e16cc25743118752213c1f087a1278a1ae419383410a06309c23683110c860f7a281c5ff1c5d114634b85430b5a0dec35e847b08a111b6613816114861f7451743e18c1653d21efc519062618ec2e543dd8cfa1102184d27302c211b217cc1d1039e0222166c5fb01560584a568314859717f431542c58bf61ddc3e180ab23d1067636694a882cb0474014820480b300b402bc41306cd000e8c5918e8003252402a83dd064e0b1419f833d12a60f8400085f9117622fca6586fd1199000618482cb127a0f7c435866f0006000402b8059006600dc01c803525aa20fc41e88410f861e2c3a982cd033a0be43c8874702ca4cf437e94cb13390f7ea6586fd12410b2e0198037006a22fc4478915261a19bc41f883d10821ddc3c5875304f60b2c0ce82510556057499f88ec858b25241ee8327006600dc01a82c5068a0f7c4c48997116a21dc4ae85f904a609ec3bc8753033a058437e8983294226721efc033006e00e401a83df13de22744bb88c704a617ec13d87790ea61f1428343df806600dc2fb856d07be259c129827b0ef21f143b289ac87bf17dc01980370dfa0f7c13d825304a225f48fc88d887bf1bf40198039006a1dd43bc87b30ea61f1428183df0a6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b7a03dc4db0a0101e603d80790f26456a087c10f0015223e14f886a91173ce40c3901e910b41548be91311f7a21f609b800a831b063443e8f3302ea4222432c185032e3b620c6c177032206323d8c8650f62063c0c58eba90cf22144338fe0889b222c22681751d75219e0c38eee90c705cc0c38ee68f8b219c7af47b19e4a061c80441d983b2483a173d3db0e9e1f120ecc1d905cd0d3e21d946c85d70d3c1758a948f270a4c8894749897e13a2345c79310c50b0e1398749057f137c26b8ccc84471a343458c4e81af216c16182bf21b9011e02380d6829b053407f41dd83ba088a26dc8251fba05d476341f582b20c1a0c9c1f51b4d06260c484db0f62064c7e6488b889a3f42444c32b067230aa443c087270d22160b981751d9522066d58d751b5235bc0b98d7290fb063c0bc8ee285af044416b886a831b063477548799e02060483248779dae061c7e54875947e2a941968a6480f701ec03c4865a16a21947f242878baa179c143485f8826217a439c6d3020e14449dc48719fea3c140bd906890db05ec77e486b82a64afa433c18703163ab2432c1951de921862ab85591ab5217e34094e5005d2176340939490b7437c89a82c12001216615b802e90af17649344855805208a202bc057005d201609e942e806f401489c82c121c500d601b803481af012c402403781ba035a01ac0d701c2036477e4033806a00dc0198eb690770eb48f94835871620c62af8dc6903b011c40e4829846a08ec850481f846e08fc8744565806e15941d08db4903b01240228f648fa70b3c33240df8fa611d2067c0cf01b63e6206bc81d01ae037c790481d9dea036c85840d181a23ddc0678ef4903307dc17640d181ae034475148138cda52aa408c3bb095116ae1da8361038a16ac1c54133827604ca403c26d15cd20160228f669007034c06c8e9c826704fc0999036900304d40a18fc881ff03fc097475b851a0a447ab40f581ea1d6a3fdd3e710191fce27a84ed153d1fc614895328fdf13c427b8c408e5b0bf41a943eb84d608321c0c34d16ad00361f5800d0e5a0e0216cc68505b219923f0c049008a3dd23eec7dd227a08d487747dd846e08ec87247d78fae1f7411e822f22391f763eb910b046645023ebc231047e08ec88b47d3835e11ba3e2d309005d062626d818d03111ee6055933c8f6305f40c08eb489b737a426d400b851e002a090c1370241030676a8f231d8a3c5c7878f3b026603023d3cea31eb205ec7b547a59e363ffc0bd90748f4313c4544479f8a86309a3cec30129991e6609781b48f2721d4198889e8f23102c96394b08f1f0554076838c85ab1a1416a4743881e125c2204575809a1d0a1afc57506be1ec21f6c053075e0fb23c6c0e7009a05641c641e58cca07942f64783a20245dc16090228eff058418a9281102d1de67eb905f030e3b923b6d0c9204605cc8484527804a149a106c20d15b91bb60bc817320591086376876d08411dd687e8f3904da455a210c42116491dce54584fb15291dbe5c784fb172d1db63b684f109ea2c6a3b6cb2d09da2c8a3b4c4e5245e1764a364761852a1102387c68f0d22313a339c2ad184514de7a485371dfd18961a68c3c8beb05ec0ba8fea82b7073c0ad40c1846a03022d3c5a71ea23b240bf8eec8b4f169c84d81951fbd169e0bd818320590c2612983088b4312642078699283a514c2b1d29d08e915161b493b7000e371a072c839037a06dc072808883cb0794132852780460ae2281c051048a0222222c40b2989108627d8b1c84e3068c1ab426ba1ee108413582711e4d10863128f12875313ec27e8a7a86db111440191c68627159457343118d324a22137c26f1f0609b4752430f865e1db211cc253293908363b08aee83db00e401b80331e1504066348c23069a2d62066c161090900061d48503278a1ae419385f506220c4c00093bb0202282c5dc80cd160e2c1458681ed07c213dc58041ed82020ea49e283270bea0c4418980010d724eec5dc80cd055a21243cd8823061e2b0412787688203282c0f68101062617cc9dd8557062217d49e283270d722f045e38253177613dc99741ed82021ae41d48ac882034f1419385f506220c4c00080cd0752288c9e283270bea0c441898001019a4eeca5a84cb075251c45058ae515c60f1408081610f42492425a93ed0a4e2c62066c2ad275a1f742ce879f0f3a1b0c46b878b05e61c3a000c0cd0d724f142ff94b5068219cc36880010d5618ac2ee86af0ece007c00e842080030ea428193c50bfe1ae4a5a85f5062600041ac41c38a8a4eaa066c3a90a064f142ff86b9296a17d418980010c5a1aac1ac409da43a0272000c563085210b435184cb00020c0c35a8351041a203431692fd081a15142d380cd01ce08e43b785a10ee607b41b6856522a63cdc0c381c286db3d048af826d06d91dce8658565218116868138565203507b60f781ed009204ec1b6856522a63cdca0981870b4228ba1b6cf4122be3ed40c3836c8edf012488290a31ff2438487d8f85074208f409d828f257918f631e85350a6e467a31ed0c70a624312293c4f109fa2c4a25cd45928ba05c2244d19723561594881446da8be0f84627409d813a174c69e431386260c442fa85270d724f14a5a84cb091216d450594710c7a11b4193929b06d200f40f4879f058a058461e92a30972) (ReplayFast.packedGroup 6 0x36fc93d40e181fe06c495a841102da05a40b784bf0cee12943558357068a0d649ea81010d760c0c4a080e11c0a110c1b7862c8ef3346c26b8d268d671acc1ac470d9c0636dc0c38d8e8beb1de42fa8efb02e63b020a6c14d26f1155e2ab866d250a2e92376c65f0ca61c320bbc8df216d04460bb86ed10be044248ac6af28ad21460008327262a03723a5c09d0dda03a40db41e38cee12941648d770d2e1eb40f1874a8187355c5d18ca9018621422bac9150c3a4b5460140ff8d564d7c355896302b20c0c07f85750c5903fe0dc80ff0375258e355835892c31d6c0c3841292bf534c183495da6ce02d404d94f88e1b198438692fe92b33ecc8bc915d20a644b443ec0d310f9255614882932229254e11d87f0929f41fc793817b2015252e399862c9293195c70d49458c9a195435f45b98b72450a4a1d087202a05ec798434f88221b54216834f28a51ba627286e8927b3cf40c090908d571aac49e493f9a7a058465548eb93be27dc47591dd12d524f6499862d12821d9a49cc325069524de4669040926722fc9bf4931900204cc7f748058476034c40240958c96198432f8094925b091c1024807900e2cf43808b3a900f1bfc37e8b388b7337f487888071e6116de2dc85b70111192611a823b0c924f7c876492ba0f608d483549278bb2178431443b5876a140a491c0d901a63a9a48dc399074e467235bc3a1072a46c2358c6b70d621992486c5db0bc618a2485c90b123624321f4c61707d218b23b7c76f174924862f085d911de51549fa93fa923b102c2d9491b92160ce419d8ad2824f049c43ac87506760ccc57c4875965e0cbc65440dd90ea037443a833306722f4248ccba5122f1bec5d149158be24daa489cef903064172093caa5024e28b2488c68d1a51243651f83371459242e5978aa5066a3012484ca3108fe28a2483c291051a3e3a0a5c6fd0dfe34ca07fc14b01fd1ba6374946c920b10449c7476582321d92481cabb0a3628d2480ce3917aa0ccc60c488991122eda47fc41103d523f69888657239d23ee71c8a4891f30ba450f8663069d23d619d8aca91e71a44626452d8a5a4352477c67725c114be042949e8a5b14b4297852b21a51f963f2946291db1ddca12803c8efb1df465548e9a04a45e4160910291cb039c9d542b185fa0ac2109c28f0425238e2f386610e6a0c92470d093204a05ec79f481995ee02ac63d42b18562206246fd00b030e3c9a43bc87720711f163e28f7c91a71bfc46948db9e323ff40c390a891b3408c848817b1e79235637d8c6690db22d443648d38e0231da468ccdb01562cc2263cc3515ca2f042638c60918b23147f98f0302f6419a467cf4b205205ec84b48cd919a104e209828d05223a82209c4131d4d23363ad817b1193232414682911ed123267b6828f20d91d6e3ad8ffb051e3d6a463cb7f0c4a3212462c8c51fbe05d476448c5830e05cc776448fa75a299a1edc3db0e021bfc55d43db956e1bf455c43d5917e536216ac00707b60f546c342b9838a1814247425985720b5412c48c38c365064313486d84ae525430d886c91830eec1db8628843f3f8c1468fea843307cc30d821f04324b2245fc3bb076e18b245ec00707420e5474048bb8bca1c3491e48b98bc218aa45bc3690aed22d630d80c72641071e14881c6916747342e54851a5320d34a4d927f10a20f84637468f855a1a3c1a685cb239a526a458c5c725a901d641f807529dd22be30f9148879b149c1e648ad892e126ca2c48ab8f422e1207ccf391f5a407c07c904c9153423479c817b203d0b5616a945a906b116441a411182220b5e32782d690074bf440142b582ce0ad2421c6cd1085207e11d881e900304ec400435f84920d7a0eec24103b9229e2888df28c07180c97d42698c1a09a2092c6d702492296a738ed2914748ec11a9104803f007c5ed4461836a11840dc488b8c8e4dca436c5030531218e2c7875890531b5c18c87350cc91fce74e81951ea91e863d084f709e22e0a3d0cb9f09de2e2a3b9c7730f422a1c2788a7c8f4313bc27b8a9e8ee72a9c53f84fd1529104e1478f1485af197433082d686c3014c017841306c2110a11bc829213e08dc85546218c4231d21d4c773075229f427f8a888ee72a4c54f84f9150d064666d8ccd09f633120bcc179154e1fcc54941798ee61fcc3d0417782f205dc8338191213505de0bb818521b105e685f908b02f24632376c8630dda419c0bf8ff28ddb1bb40c58fde90c7426c816817321b1217e6ef8e029007138411482b105d11d963b2946c80f701ec401885f1db206547e6485f830605fc75a485986d60d2c13088588e9f1d3ca69811c90bb3d7c756817b1edd216e01280b481bb32a41958c04819f036406740d181ba03420fdc1fb1fb2218c83041fb83f6218c0ba8ec283f721b47f640d781ae216a070c85d03f6217a06dc0db01c2035475142b582d60ad4017444d9116431215ec44d1c95035e06b8fff057a3fda33fc64b0cc2197c33f48259ca63652401c82500f605e40c78eb281bb037440148a19ee64254149907284b3096414145cf8b9e13841414885a2ca22140698fbc899b134c4cd84cd13cd134e4c689f309a6277a43cc18d10f242f244ec83107112216442916485d70b0c175489980e601bc25448978a2213a2448c2c300f51e4e9b084a88a0319bc91444db8492)) (q (ReplayFast.packedGroup 6 0xc9c30c80dd10ea1cb4a21820329a250fa061c0e50842229c2e4869518ca166406186f7094a0db40e944a581ca108437b84eb0b921a5463288a7018619a41b68c5709ae48a425292491082540c58241d383a6489c0d89340884303942cc85c90d2a3194a5086870dee13ac2108c93193a321c61384d729820dfc28c4421989a19a42108c5709ae102c0b0861d028e12cc2e682ad15ca31841018bc0884320dc3f184212982315a2e4c97101c9129626b84a48b33498c072457588161a3427c837f237214663c887e9101e1a94311429fa42e1b6c14f44a5a962310a210ccff015e0584a0343cb96c6490a0f8d4032885039652a80e518d103fe300825b23be0cfc1e5828481cb039491c80fe83230f1c91a94b081ff03940c8826129a603fc061836d03e20bac274809d0842070491394610a2a1d2c9ec85a688431b2c2108c650df6245c6938c051a762cbc66c861304a2102c2fd83c50b66531441087e907f235440ce86050ab23552210c5b5084212945c78b9717462dec5a4871e894b1b2c30984a5180a34eca8a8cd8894b15d441b87e3186a315c8f18c4c88432cbc5928b1d160a178438f419181ca064419e930111aa31920c8c0c301ca0db4485815d03e20bac2748a71032230d45e08c5718ce0f26337851c83231bbc0c8930508410db69758583067e4cac1ab83530cae073c39c81df254a0c1a0f8c0e502de07c4157c34129d20c7a0f8c0e5055e03940b784a501fe030c8f682630792098447985990e6e097c0e0861b244e4dec0f881ab0532193c155866324ba0d6412182250bfa0bcc9628519088231941b486fb180a2cbc1b68d508b334dd43658ae50b32301466c8d09174617ec05583c104a220846a885fd0d022f6c1b483e50f7a484c2e44599a6ea1bec6328b59189a1b2c12885988b6b16d401e892d0d8516662fc8c3518862f043d183c1079e20fc41e8815243e31843ea863f0b32318a252c4eb04c50f2e9d98356879305bc265946d0bd60f2c1e48325056e1fe408e806f10b24b020f8c3cb079207c4017426382de20e413140e5894a0394655888f0efa324c64e840b0d9619f42ff938b266a1ae492d84cb15f22f441938c7d10be17ec05594c5078a1fa41fc87c30eee49841f28b6d06d2184c12888212396329c0f485408edf19f49c544a581ca1dbc63284a510a234a4447893f1a7a102c35c8787180d214607286b90ede319442880e4911f51c40724851894a19f499a938b28e24ebc2658c57189a2f040b0840b0ffa205a411c3f92a111ff6156866b0b991e1e19582ad0cd61734a398cda8b9b1b3c2e6477182c23e023b7c00101cb030c3b780e48a33150c2d685188edf1dbc1998c668edf507c4b5877118c903960728c228acf186ca4a88b527ca50fa072cc6701ca4fac63242bf834a0d62072cc6701860afc33b872127520c0498882950d861a1c2ce80e50cee040463085f10d6621246348c4d0ace1dbc1f084fb18ad1dbe5d08d3909f6172a2b3c8510ffa20dc2f8866d0c3a159c265836911dd0afe6348c4d018619dc39082bf18c6310c5e0863910161c243d18c348c73161c311820f0b3a16ee232880c812b194c04a42c78b7618e215fc0c302020afc01e85b503d21b0c1798bc1058e4cb43c38851171d0afe6268c610bc2030c33b87210be2223c3b78837057e1b723b7d1c123ca208c3b783e11741208e4118bc0911f17c42f088510ffa20dc36e84cb11de23fc1b485670b3a1b0c90392c528da00ac4904851a382517c62140e5a63203923b8c32701ba0c043b893148fff186ca3247938c3618041a28d9c8b7b083c2c340e58c360c0436183590b7616f4a0c81cf034e06ac0d180e48ef3163433247718ece1b0a359c66d0ffe1c242b394c70db91aae1ef83a48bc319bc3368c028bb314448dd41d383a6346c6938779171e2c7469286692a0609442fc93708aaf0f9c94244a58d122442251c4c718450d3e3b88d3c8187030c355827b917e1e4a07fd1df29a6242a061ca0b0185038647185e08187295400080c30aaa27dc07080ff0d5609ec1a784a304f6214407f44a384f6030c2aa89f701c203fc35584a3069f01ec28a84a528da24541a744a384f6038407f85150c02128ca3693fd117109ee06186ab099610a42ab857704f6155407086ab0bc109ee6ab8b31067632ac4688d530c3a20fc3bb8b310bf2094c13d81ef1b7e301a2abc0e123be10a40618d570aaa03fc6558cdb09d21b5425e85771a1620242ab8d5286ef4924420861c818700042ec8677094a0ddc06180e101fe1aac428807b111e0bac43c833d0dae04746c586b32431223e212867724ea51b448a876890a3241428a47698dae223a2ecc3770186038421684a50d56176444085e18cee129436b83590d661aec9ce862d11ca06d22ecc6ab0ae202e4011879886ef030c07091de818703fc061851485af186ca1f40c38daa038435584a50cee10443b480c324ea51b42ec85e10792189c35785b5276e4e8c22182d7069e27cc4c6942909be21e2061c0e10ed2128c21680c30d560ddc6df834a86ef06249fe8376818710a42bb80ff099603843b484a3094a13ac355860110da21447179375020223cc37888490e12030c1a29314818715d406148b3869a22cc411485f992631f448e8c9c81c3295400080ff01c214521b7c32706ad03860b786ab01c2) (ReplayFast.packedGroup 6 0x33da152c37f0549131626b81d50d9a13141e394c10fd2492442087290b9517262e495028bc31e8c9868b088b97172c56485f92a0618c473f8b3e8b971e8c9868ade8b9318c473f44c589f6102c61785b3249221043d18bba802b0c5c06e801509890d8e34085fd06c615022b4c1ef0ad21a9478745bd8ec60c144a544c5898a3172282c1d50e510d8e1b1925c802b00541f3c31701ba0f3e0ea80ad867a0d5a00ac31701ba00542628c5e802b0c5c06e81d5015a0f3c37d872907ce131428280151a3d0f9e26281d5121e2d141f38bfc802b1314282801519a22e7459485f707821e8c055883f11ae1f0c40783e30c720fe46a2862d0c0a16749988d408a0b13140ea8b5709bf097c30d904b244e4a9c18280c70ec6252a1e7c1d50e521bec26281d515c6316c26f83cf177d137e26584df130e12843b18552879f09442fc8611261a20fc3e18c33078202ac1e783e5116e3162056c0dd062e13140568b83098a26ac0ea86fb1a060f9e3b1904b244e0c14063894a815b037418b81d50e52131458882510c2617e42828be507ce02b465c92d5079e1bec41f8d0111da340a0c8c4f90d9a18340c8459986762c5437d8b188aaf306419a8b3c8a331f8ca6045059a0a0cec58844ff817202ec2b8807d804601f43cc44b797ea0cd4590429d8c3e0a721f3ccb901562c421c0cc170cde35a2162c32b05890c5e06e93bb00310b6e1568b2915ce102c3b886710b990b16346851885431a346608cd50a322f82101d1851e62060c84341ff8dde23120a6c32b065e2b62072c6550881006606e927d01ba053400c80e518ee348462e81ff1932080c646419186fe156420591b90c8a06443f480bd049e203c2de82a08407102c4bd926720960a6c17f82fd19061c942d992610c5a113c3f484650b3a031c40785030c4616bc61341ff98ba499c825829b05fe0b6c3c98c3b0d0a311c18b84d5078a1844066924915da4f2c63540e5829a03941018ca51936323ca60924910821fa426b926703fe0c9c1c08cb28407080c933904b064e0a6c18082ff05b61a1418b872d0df617ac64588131959080e933904b05360c0410140e5858a0534933904b05360bfc16d8685062e039462a42c5858a0f9c933904b05360c0437d8c5087cf135c0b086fb102e4924a1e926720960a6c1a2830115d50b160a6926720960a6c18082c4862f186c2fe941502520724461804d0b6d0b1637d8c5a8537186c1a5860104ae490c9909461290a0a0a020c86d069500660208c2b008203740a68c7701ba348462e816100320a6c67d8b931a660f1c1a683170d121f9214dcd21053500660b08d21053633ec5c983c7062e0064193832b29762fd214dc69105361664924884f0b962d8214dcb89297a4772020c0dd029a0a6c02082c5194a326c6478cb3297a0e0633494ab19090b16101872d09ae1a4420586fb1916188492042a58b0e0a4c98e42038df63282020c14d06660a9416284d702c201045ca8cfd1a6a0f1c3348203250a332a101c63f0c6e19042e684b68083058426b8333008252c427c924923ee50f407282030cd252ac61e420397662cec9c88203055a305a072c33301c90106205816109ae0ccc68b868d0cd20e0430e81470dba343c58c85c5040601043fe8bee8703102c0b088370fc638dc66042c5854a053462f42a58666053494b82a509ae058416284fd019a1bec8fb87e724921cac420943d17221874562840b174e080ca0a8b4b175619bc1569146858b1c7c199869109f61bec8ee8b86854b053415282c50df6347a162c2c50df62e72162c4ff0d22172c42492470df61722152c6fb1a050a6e14d80dc83ff07540ff832706724c545ea41ff9302187465781ff0aee00f457f836903d20b14642429b8536307c14d814d03aa307461084d729821fa492487c30eee2104152838116de0dbc30e438191ba07fc2bb8abf06d22d942fc87b8854b0a94193931511110a96494861d184a07fc01e8add03d2540460d429b829a0a6c62a8c490666317c2cc9249287a256c07281ff15dd0a6e0a6867709421c84387829b054a0e049d48b5506660d34a6b8cc30bc234721c0cb5506660d34a6b8cc317e219bc2ab42a586662e0467880ad196e09541a6861307ce17dc152429b8cee12843908333053618d4282879d06024ea432a86c30b3a0e042cc87e9101e188c5ae438187022de45cc945f0bee1acc42445058a0a16649248841167e1e8c5a8450587022d145bc945f108a1e8a14dc0ad16a60ccc1a687eb1881053614d81d50a0a52bc271854f0a9a10140a6473985060d2a396c6fb192d17ae37d8c808537412c0ea850509c60a6c2a7854d0bd6515c3c692828e3f1bec67c46db87a2022231ac3330d220d3427f945f116621243cd949b25a2190c31a9285186e2ee41bf83010e75178633685578666137c2ab45c998b65304622459989f21dc228cc40b02c213e43fe8770894b30545d88377865622ca072cc5f189231b426b83772981037652a80c381ca030c41780dd1845074e95a9243101251848ff885681bb039406192632942282c632822312e21ae437b91d70c8e4ebc275938b0996074c6928cf31a36156430680dc884318644069261077250e20e9cc570816058425987fd1781037633e9335163a0c3c66240c398ce166407285c90cae1a540618327067603749778ae481bb))) (q (q (ReplayFast.packedGroup 6 0x12da0f1c0150a2e038428a81df09ea02bc30b85ad288632fc22884e924be2c5a0efc6fd002900d600a85170b7a00d469b824f19fa137433783890a2a077c0f143898cde13748f681e39646540c41f87c324e2332a01ac1e3002a16f401a8d671a321a4c1bf860d07120a7c2d98d4c871347b459e882d19dd00d600a85bd0a2e137419c8c49071214540ef845109d212147a888370a3200d20efc33f25de160c1b68353231a10a42bb81de871313748f68485107e1f0c3e791ed187a0c869259271166d078e34b80150aaa1b5c28b80e10cee0f7c2a18721071221ac2748027005600b41b040e1802a1a5c28b816f0cee0f7c20886170b5a1c840f1859b1c3603841a883208b7b13ac13185d28b670f1ca5887910fd214c49da44098812492a2ccc32b05e5163e1978253015617ec6f1458595ae1bfc56d454f963e1bfc591453b990214ec65042f389a20bca259d2390a9e2cb459d8aff09a212ca0a5c14b0d8e34da282c5050dfa1bfc60a43819a9635a41c0872719d90b3619a8ccb1936348c1568253059915f626e84d117fd15ae19988f48ad300d41798aff01563212179c40b05e5155e38a950885e70ab40b082f2879f33b460b8d4b19662cec1e7854fa9061d7229dc40b29865312252c6fd0dfe34cc658869109ea1292282cc190e02305a27fc1610ff913eea3088908967102c27681610d1a1ff425944dfa27e439c160900a89ab2f640558ad0896f334c0558b2a88a329c49a384fe829b0f940a68bd287cb0cd4195833915f90f3e156830886fb094c5614035806a2cb21b1c5570a360ce456d41e38cee078c39042f38b9a5022165d14d10fa4482155d1f724920c5442088b0853f13742688d4c849f34dc19c8bf6827704ec0e5420f878e53720ffc1ff202242ec0c38f2c83ff3bdc0c5818f1d7907de0fb81e683d31b9c18b419d83fe17d2098c6a1053d00d60558cd4802b037493e831701ba00540f4819d006a4c1c68c8d370c3613e41e3840b143a070412f8505244e04c459e8cef0532032426585b3015617eca6287e903220fe43e18d670c5a4f441f293990b1e0da402b4035862e067498381e9002a12ac6908317033a1cdc36b80dd006a33ec1e3820f164212dc5fa861b04be1cdc25592272096137c0988cc9053215c406482f31a6602ac9ef824f0c860aac1b18d2a855707bc2b4853b1e25093e66485b3298a1fa41fc88d724c218b42fe859d266234aa107c6112486525495a88092742083c2ce946110ae1f341789237282a16146974035806a132c098c1c103aa1414913904b0ae24b1474581b100f500d6205861b0382097c14581d50a0a489c82584df297a4a9c14c80bd0ae2032406382f3258a4f7c1218033049e0f1c30894b10c8a1fa43f3804b06f60df446b87cf0f160fcc1fc926127a218b401a85ef0bfa167432d855103624cfc13082bd05560c1c02b813106d24af411a856b181652346ae424f97da2c5c65f85b3298a1fa41fc88d724c218b42fe859d266234320cec31701ba0f3c0f48015062e03740ce8d37176a093c26a8cee849f3464a5887e909f20f1c20586cd0a0a2cf412894dd1ac233bc2fd94c510860fe4a59419d83d2314c0f48015033a135461d419d81ba0c5c00a81e90a0a12ac690819d16c21a44205924129621fa43e7880f054a0f1c3668c3b15da31bca6e94c50c2e31ac1fc82ca833b102ca248bed17122c5c12784b10fd232fc12886cd0bf62084a62819d1a1a0fe42ac8d110c59093e1e28cbe83d30c5c0f49307062e07a400a80dd08a2093a262d46105e2215a127c4d70a0a31241278bf716464c3441f88d70f86332c055922307f2498431685fd0b3a4cc4696424f8a0a135ca6092491082137c2428adb049e305a242d30d0f462c32228c01503d2121418b81c109ae037426283c70c2213f422884fb0df6137c5f98b1f139a17e49869227107e331c05e80c90f861f3c05583c907e60fdc99e815d07f20dec1b4826127a2015a27dc33906762b3a26fc1d509bd114627e84d708161a4437d94c10fd21f9c924880f0faa2104a5e861d08a218e42f08c0f282a3022228c841297a187412f884103aa13eca8186670c36412c22881c9254e16f227dc7ff15cd131600a81e9090a30fc27d86fb098a16645f5866f245232f2262c4d7098a153c19d930d0c3a1ffc5f3454f959a1e8c61744c589f620dc3f191e3185d121618b850501b910263e587090f4507a618b80dd079e07a2127c6692a0507a600a831701ba093c26b86cd03aa1ca40f48bf719fa2e5459183c70bf24c34128883f1086537469894151a5907a626b86cd03d22d345f78adb078e53042fc87e9249221042e441e989ae0ce433781e9298252ac9248841261a2c320f4c1d517162c6412884d7261a20dc3f1883f0eee1f0c2fc83391982478c05591cb09d6488c99e81e903de0fe41b48d0f0a9e15442158540849f005418b80dd03aa13142e58729177a13f430884d70df6102441f88370fc646e431f824f198e2c7c5c882510af910263d1930d1605093e27e8611078e135c366883f106e1f0c3f1848523720574204863f0bd62ddc56185f7015615f42508677267a093c1b483250882195c15b92c5299917ae57085f91cfd172e0ea8be31702184c3948b0f196e135c986883f0f8609442fc86cd078a02ac410819d244633d42ac83f90c0a) (ReplayFast.packedGroup 6 0x94e1e08b291a8253f493841e399a232040f18cde849f19f499a82510aba17fc3688617269a4e2c2659231064e145c28a800109e611fc346866b049e1bfc1fe85691e9e524c7a542518cfa4e2c26585ff266a00042798251079e1a4412983fd04ea0e8c12d8377194109d66a284451665096e1d1950d28622e72129c6910c2213cc66885c919c9094633e93350002093c37f84b324e21ef43f187c9096e492c6a3424f8bfe48c419386ff0542321211cd471006907be30b85ff249d07a61fe94c483bf0ff4222419180ea00d40c8882f24c619f42ec933503be2f945e58be917ae2b3420584ed0ab20c3ca6286091045077e01a81910cfa4cd42ec882f000201d40ef868d0cd631042cc8c1c83bf340c6458cbd162a0ab41958308832300d40008075032201d40ef803503d248e437f868d081613442558c8f06520cac27f41e98cfa13440008d172472322c156832b0efe094c99a8b1483bf00d403a81df28e21bfc68341df800251c4681419197de1bfc5f540ffa056435c0c38f4c80eb03740f48035802a00d403a80ff17ea282c3808bf281ff01d401a801501fe2fb4279926318221a4c1bf94a10afa2ffc25b87910fd211ec23f880f182a19dc311869525c503fe03a8035002a282c3808bc280eb01d46298075002a03fc3808c5081ff282c01a4075806a005403a80ff24c6064425b87e70faa282c639827518dd0646a508c5c81ff00d400a80750cde0ce438094a101fe282c4b8868718b60bcc61440ffa9421c0426e8a0b12e2195c9958c5b29824924420930d15d501d66238035002a1c045058c44806b005401a807517ea1bf45fb4075806a2f1400a80350a0a005437e80750d9200542aa892517c20f042fb82c901fe096c14b860117aa2d34717861504aa304c2ac926b249503fe26e8adb06c649c43de87c30f9220fc925861d182630342d681de80eb005437e8bee806b005401a814b006a005403a81910d9613d437f8d150c2203fc0f784a480830d641a981cf008107be6588a1319d607bc2ce950d1ac616c42d782f905360d5a0f7c80d292a1fec2fe8b39017a08e46ae40ff802a1bfc27a86911a2a184400a80ff19d62ce419a92710bf602ac3de87c723821f243bd86f1232602f49138bb104a20a4413c41df8bfa1a0433c857925b64f7c2cb419180ea31da070c3c107fa1b3c30a8255274a20cc3de87f523c205d429c4075802a1bf400a8035032201d400a870101c22ecc67687010a2e1e8c204883f1aca1f0c2b39271100d03863808ced01c21e8c2ce81df1079038667687a3081220fc6b287c30c2e510c07041dfa46e1c04659825505160ce433784dd0c46359430b81df0b52357c2f886210c5d077e6599443069639749428cec83230ce400a803500ea1c041c087010cde13748f688072a0620fc3e180e1967649c467640758e02345a01ac03518a6077c03a403580ea00d400a86fd01c2311c16481ef06ca06420f7c61109ea1a4465184d10b660dec1bf879e83c719c417940e1802a00d403a86fd0daa078c61580e10323005427a869106ee0cac15686fd03de339c5be86390c360644405946506962c2c3c487d119c107be30883c103de186c0c894650a32093c59a94fd1ab107be27a8bad24961f3c42688cb07c1038636a80e083c71b5400a803500ea1bf427a8691191a0ddc5c4861b28ca3434646832b197e06441a58b1706a60d5c05581ef279e4d1c783419187960a5a070c41103c501d601a80150a2e24040708d37193633f426e82ad00ea0274691816105564fb203ac01501c234dc67e80351936240436a80751a621564306866f0aaa332c3d19285107e2e547ca8297164501d626e89d70c2e16b4a3294431a5a01d459140e1806a240400a8321053e038465a8d191a9a0ab40b093ed0fda49fc9c88315176a171c1788d670c360642070c01506420a7c28b809d006a2404337836507120b240708c27194a1a4c1bf860d0b650e266478d071a261a4c17943658a860b241ef836503c50ca6647940b1a0d0c861908c7685e332d4351857f0c2e35dc2d6854328ca0bc4a2192db1ac20d2c59e81ef21e643e438183a110a61edc2d2823f047a0ca2190c6d5006a240400a8c490822078c1c480e1855a19bc26e80e1090a20fc3e187cf101e0c846748b0d098618e446340e1855a13cc33784dd0aaa0a5c07087a325aa18746748b7f0b821714671837f278e0fe431283f126461f2a14bc61b256a490c40494650989038641f87c3055a13cc3378297081203845bf429789ba33a45d785f7052e4a141b4857710c10e2600a8c27081232120f1c6770d2e150c1ef889c81c318341bf883f106e1f3c40791e50c46161ca4d859d05260fd4316407580ea187201ac0150a2e00d436580e103c6460467d89d30c22096c59084511a5e33241e092710bf61ef43e49213277e464c128838888a3150c1bd8cc926964efa0f1c1df0069038600a851703be03842de851508a2078a25bc4d129611146308801509ea1a4428b84e905d603fc2288f5118de12dc2e4c37f0b65096e12d833f0e520db49cd8353039e22fc181943a8b7b03840ef81e323da00546378c3b0a33492c3e587bf24e22bb21c4c0bd244e5292127cb3524e2339a0f1c1df188d03860ef801509ea1a4428b80e10a2a078c30886170b5a150ca21837b08a213a41758f510b66)) (q (ReplayFast.packedGroup 6 0x50742d383cb015e01e2079c443096e00d41ac81d503a211cc99484eb03520a5424d86d701e60b0ca018205064a193c32b8661029e060c0bf42058bb6365a079c35903aa074425b8443006a4ca423984eb03520a5424d91df040a1b5c0f981cf2a2e1f5c192864f0cae198495f817f030603cc63288d51b190816130820504ea131604384c3880e18b2221c03506b20d4c25b81d503a211cc99484c5107206f4a0e82c709860d2c13e8442858f126416386c2888707cc1618079053e0f2c22143218c2e0c842ca44c5896e00d41ac81d503a211cc99484eb03520a5424d84c3a3be4d1a14ac69909320a5423a86c300a61d9a24dc1f3058601e407f834f0936188225bc03506b207540e884b388e613a2149d041129e1e9c1e5852105264442253d44118c900368aa915720f23e5c0069152894b410421c88cd168d03ce01a9329088e141407988cd087f126c21f8bb089371bfc3808bb481e71e9424d813711a603ca24dcfc5058240ea21cd041119a10e47cf953321011246791904322c644ec8b080a90a3d121e59886fb165d121624280a704da10047b144859d321fc4766403f807e0e6679d915904da43fa01fc81d03da121449188a5007e04e43a0926d27e60e648c84485a2aa44dc1cc86a90f7511de21c91711f3e45bc840800d22e511ce91e8451a7a2500ca2b4445919a0f2a221c50511a61884474443f8dfa2eca21cc43905823e1481e887d21b510e67e38f5b10fa3fea1a7c101069d1086210862a8813180420444218c5a185c9ee441b88c620d220cc5290a42162a204c1e10b9e0cd61e88228819b319401a93290bfe132c19a862b0c1231a434486f11092491c62b8c43019a308a19ac3490dbe10dc1dc85ff0da214bc2038335023a01fc34f802917b616fa1a7cc651782319c33988d5069e507a1fac8d518d10946207825083c307849b143e59f8245ac82b887d22650f7e2078442879f117c435429f978204043c140af815e0a7c6c684fd18ad0f2e45587a1172e13f45d243a183be4be21cec18f03163a5a1c7c49b02b50e264b08f74838f3c140e390ca87034b641ce822886fb090c0a4437ba83a0c4214fc4f7053d0d9646c8e6710ba08ec3f88401011a3baa1b1d16d21060604796418391b2399c42e895303050ce695a92e725050cd629780f1257d0cae20783dd057211d2194c69f1cad0c8634f94470b3616c417c4297851a0a5a179d11f22860a3c7d34145828a04e42438621208d09fe0a894ec845b118492180e2806f459c01b82f2843f08bc11d911a82672004099417584fe4294116909e8247048c8668707094e087c0ba92bc862b04dc0794309a00e061c79142f3977613dc5e342f185e638ea15bd3451e59042620d82b70211077e323864d08e5065679981df2111060e8178f6f20fa21f4837417f9bfe06540c1817f1d79065677081951fa5095e12b82f1050503fe8ad8fb122ee414443e912a801703fc23b88770f8a002c46d418d90f206344328912826704cc49881391f85093e0dd81b9025a452a11ec649221e08c489c404b809601141278fb91f0e3edc4ff8fba843f08f47f2417582ea087c14685d7206905d681885d71fc505ce0b98ec502ea3f6a0b9c18702e63ba2179c2f31d7205d47e742f3830e05cc76e42f1a64212440f9414d829a0f942b54171a11a060479c4097812e05c2166ceab059a3dea11ec5d71da2061c8194063847a018a0b8d4b9083204b40b842db8aba22ba166c1871eb90b2e6ec8def02ea35fa162d3e103e50ab674a8dec855701c40378306854323240be875a852f0a447c542798ca211d213ac2490409096e24c840f0d32037c0b5812484a73ea4165904884a350742168472849f012c0228fa084734f6ca5c41ef882210fa0f4d08b203205ec79a41e38872053a0efc17b202d053e0a792be8323400478e817b20ed038661c83fd188901d630d9384806b00d403a93bb018501d601a80e10a2e17fc03a9263294225c437b884723ae191c27583272716132c210882f177a30fc0c88c7915ea2da464883fd0bf602ac30a87a883230ab4625816127da1fb493f92f527220df2070c075006a000433e947124724cd40c88d1f192e03846634191a8e219f499a92390002064437f8bf683231bfc166854e81c3163c58f4075806a01d40c884f3000203840ef823917fa102c000867d266a2f7c0f48ad683bf00d4070800100ea19f4a389239266a077c30c8823006a19f499a80750322000407085ff28e248e40ef89710ca61b4430c934d24c611fc0f7824f071e078c3ab8c2717ba163c56a41e389aa2fec1bf8f4483bf1bfc2c28bd51802163c5f040e1806a000403a85170322078c417926301c252842ff884723ae0c9c21084f304a2328464081df15f509468db8c5b096e4a0497a40e183c600d430c8823006a078c03a819124c617648eb861912e2194c2ff86d1269a145c323938b0842132c423832708fe20bc0f7824f071e0384613837f0eae20647a240e18cd61a3423f84f3055a0b1461980e106fe492ca86859f1e8a1f3435380ab0c062b9a070cb27173602ac2fd8d8901c1093e30c950883df00d430c800100ea145c2ab827a83c700d491c803500ea064411c85ff000213cc33e9231266a0c9c128861703de093c1e786110d22078c129853b15f5094e1fe84f304a6102c0b094c505b5) (ReplayFast.packedGroup 6 0x103ca16849928f505a62988100829f06d401a85090a1e00340a7816589d213ea0a7d2c502a2053c011808700fe21b4065414f82a20c1c03b82c90b4104a6797908502f6404a087d00f1e5605ec84041098d3e0b6a07dc471081e51e41ee40f9881e0eac1d8846f0c8e1d0a06dc40f03be4c0c23840cda7ce095a057c1730b1501ae4128de6807f1b44219842d04ce0f3a016c86710e10036006802d03420d6201bc05303a2073c32882f9075618b2016c02d006a4ca406d800120960d640e8800d1fce068c8eb8353068251c407d85ff015e19f4371842927ae52e4105840f00ce09140f9803f275600da01fc101094500de0f98037041a188437f80cc806f07cc4ac83cb0a4a449c01b828f1f5900b607c802d075a00d402980db001a0d641a982f9276600fc36a826302d205b445d834b0c020f440358a05071501ae300845908c610ac12c84c0807f00341ac80db01f200b401a835320960eb40d181d1265213a4161803f0696489c9d5862d10c601e41e583e522fd00fe1ac835300a60be4300833f07a200fa016c03501b6222c00680f927aa4ca41ac904b06a622fc0e781d103460a549d9806b02de489c27482c307be00b403c80cf887e0422016c4e101e6140c016812906f101ae9ea88bf006a0d2c14d806b019e04261fa863a819f1414469862112b214942038f39203e455c8938fad209a033c08740f981b6003401a80f901f7103ca3a40f99fce0d6206dc2bf001902be1c78497097101ae3008421070a1022020c499218500fe035838a803f4a844ab400d806a0d640ea81cf03a2010400681ab034e00fc33e840f00ce02bc01a8359008200340e881cf03aa06ac0d3803f081e019ca01801e819b30f4616858f18bd007e01a835900820c848eb800d009a07440e781d5055e06ac0d3803f06a611cc2ff867d0dc6103c03385b7099615c41938001037e4ca493080cd0202188410686ff118e31241fe83c1003d033647088a90a4a128a064d261084100fe2ff811d0cfa008c371842d08e2141c93080ca801b01043b7803506b201041a981d503a2073c36f840f001a00fc03380af8a060ed43a140678c5a017e9d5840707620f7201fce190bfe1b440e793d9029e078c014832928d500361ac81d503a203eca01800c803f231c2fd80ab07c61f043e387b30eaa317c0cd8161184e2f549cb8cae801b03ec01a8359008207cc19083530dbe07540e8847323ae4d1c19382af039e4ca4006803f0456017c033823d003e10a41af9259009e20e419584eb0d0e23ac298821f125603040bd9006803f103c00085ff07ba1d0c1ea801f05f100fe1ac803503aa07442398041055e475c9a380fb001a07cc0009329007e10a415c835f019206a405781010c420a4c37f88cd118e31241e583fd119d03260f980cd0202188410686ff118e02ac1cb80c901b614c406040cd83e6410421c84a5119a2d2c37f8b4c807f0d6401a81d503a211cc02086d1055e475c9a383530dbe0c8407d800d03e6103c000932907ba1d0c20d803f03520334057403f86b200d40ea80410da20abc8eb93472a1217740f98001265206f486784db007e03360808621041a1bfc46380ab18920ff4064cee71d521fc4790403f83e600d42239041119a03e423b84a516820ff45a1400d806a0d6402081f303aa475c9a382af00024ca4216803f047a00340808621041a14c437f821f118e02ac791400d806a0d6402091d706a607540e88473086e00fc11e941d037a13aca8485dd0da2078c235842d01f60abc0008447001a0334298821e807f00d41ac804123ae4f6401483530dbe17fc0ea81d108e610dc5ed820b283a06f427595090bba1b440f1846b01de042c30480fb03e60c842659347064e0abc00081bf265200fc0808621041a1bfc463886126921d443e1927118be0c3c647403f86a610dc216941d006a00049948447007e03340648aea81f700d41ac804103e607540e88473081e132c8eb9347055e00042ff86d1039e06fc99484470c5a1f5c31383f90bba4eac203808707560ec41ee92b7021650749ec81e302ca06f4077868709d603ec08084c7007e2be207dc03503e60d4c193932901f6188410686ff118e4d242fd80ab0ea21f0ca538c5e81f71f5c01a81f32652111c01f858501922b1459d837715f5032637f8aee815f07cc4708445208101061ac81d1039e075401a84b706a602bc0d581a701f60a7ca3080410696098408480f3267e032432786570cc60d8423c40f384524b64a2384c2808318048ef81e101e62034020926081f700d41ac81d503a202bc02682c7034e06ac1a984b708e6073c9948447058651840c1834b04ea04740e080fa84eb169c46c86ef024331dc63a870118d103ee130811d01f60c94a8b827502420ade1fa8c6484fb44048ad826d1e7904863ee880711a6048415b831516be4114146903e8307477c921818311a60fd20c1c621024341448bb81212255038e6d780e2815f0d4c25b803506b207540e88473039e4ca40578051058e0a7c19a83390176477c13e82c303050cd601a8359039e02bc14f84b703aa074423982c302fd0a7e1a9811d053e03ec2ed860112710a7e08e814f101a49840e08041877201020bfc36502fd060e14f88d30a0a18843c1414f823a00a4079c335044102be0f984b7006a0d640ea81d108e64ca422180f3037a)))) (q (q (q (ReplayFast.packedGroup 6 0x740068035005a4e4ca0e932900ae07cc03287b11c0a033c148828d07110196016835700c6007401a845b025a10bc027842b00ca20a41a54063803a003401a802d28a24e4c096800512ba018c033822d0ae1019e0168035025a0034a28800512ba06e4031d14b0e5203f2016c00d003a05640318097117e362c033800528a21ad4183867528ae091c057802d04e20d2c9bc846524b9025e033800d003a0564183824301c5018e033802d04e2018c00280650696098c2744065801a00740ac86b5060e091c0574063805a0e14006801d0d6a18b2016c005036d007601a8005003a00340169207006600d403b801c806750b42d58280803b00740168097000a003490381ad28ee00d200ec00d006a0014a2882ab012e1544033812b27260c1c1c6822b048e00340169207003a00cc0688005012e145c01a8447018a032405087e101961a940318065027e1f7c3ad92ba814325840a181cb01420a9a065c1c71efd03261669365120e1004153808d0f0a3b1477f875f0275031629980c501921a9403287df0f561c14377817681930c2485940c59e5240340c390b8815f545c9cf4097805a025c0d6800d240e00d400283a1000a00b404b8271015e098c0d940af801a00d4002802d240e025c0d680fb001a00d4002802d240e025c13881ad08e20d2c283943f0c5a036c2c44097801a00b49038035012e127c04b800d005a481c01a814f001a0d5c01a8005003a00b49038097062204b418180010d320d2c35684e90daa105c41580770cee50b42a2856f04b1025e006803528a2019c0958307010e092c2614067800a06ea016c035003a00140068057009a019c2a880e70ed602bc0db812b071a00b43528077001a0af42fa8005033a06dc01a932927260bc414685bb1765019e00e8057009a00d49948005001a019c34c837b060a231420c840f062201dca1682810bea04b424580c5018e04940804067803a0014006803500ce2314057841918ca06dc352812b29da00b2033c0050ed50076a30801d14e2015e00281b8803b1ca402b8005006a1a6400e81b90622013c04b8699278601dc2d5942c80af00d4006800528a21ca44ae824e803b0014006941d240e06da002c035003a00140069207029e001400e816b02ce00d436b81a5001a1424287851305561cd4033845f095e1ad40fa8243048e0d5c18c831b0846079ca2b805680cf00140068035240e103c03392f9270210f434081c501bd019e002800d006a481c0d7801d00ce1424060c50f09d1019e207922b0cfa0f748ed81c50cae11d200ec01d000a0694066800124f5007601a801d08ae00140d2800d240e033428494510d6a0d5c033834a807f52e40f9810927c100760069451019a00741a585ff006a144c2878509000a06940d88a7101a2481c0d78133297224b4223840f07ba017c15c844f0192011c01f8101041a188437f88c7015614dc29a8175024500fe01a80cd001a001490381a50362143ca5c892d0a1229c406881af088e18f42268bc1188630d44138e5b07f6061c08680c128423b4a00ed3c9000b00d40028499006a0034002801d0dae00fc0b785090a1e032c000835109d201ea065c035001a001400e86d7007e1a640b7818902aa06a418f830303a2193c33182790d7900fe0a885a100ed0076002803509320074002816f019a00d40068001069606240d481d102d9007601a80050d3205bc066800d283a4b140a8840f003a01dc23a824b0b420ebc368834b029a0be41654005806a00340b4800505561ad4157845708be238c01f85090a1e032c1a8816508c1032ea8b924c807f10cc3b44005801a00fc1a8947f02de05a401f8005006a142400681d106a206ac0ac80cd0a2605344a18191117e19d40f98297019d00fe0b4816f019a00d401f818900f622041a586df0da21184867800d28a21ad4293946b019500fe0b780cd006a00fc216834b031905a6006816902aa0d440cd895f249a092ca8b419b806a144c066816f02d200342848351033606ac0aa8307048607cc275850f28fe05341a781831285066e0b4800d06a205540b7874f000b033400692c5005224b401a850906a206ac0aa850f0a2613ac183824303e651fc0a6834f000a05cca27880682d305bc01a85090a1e066c0c4807b02d206ce1a084e8834710fc48c8c6482d3066c0b780af001a514401a851302de03340c485f500f60d2c370850902d2017e207805e82d307ec930816883370034a0e92c50046066c0e094512a1d066e00692c5004650740cd81b50bfe514413f880d0195066e066927a82df03349a3816e82e7060c080416f806a05cc24c8173000200d40b9816f019a15c4284850f036a11a427481ea82e703340069451017505be0668571001a507496280230d0606d20a7c16704b650b2066c0cd029e003490380350a12143c0008172819b475c0b7814f036206940069207006a1424287851309d60d5c19f80cd29720d3c1be843f030614cc4b090a7051e3de20c1c8d30c4105be006945126ce053e01a800d029e06a40e8818302de05b624186ab02d905be006816f029d060e006803503a206a420781830d32126403b83ed08e9060e006816f86a250d20a7d1d7006a053ca0e85090a1e05bc0b9c4e9093d05be8ef8035029e06cc284850f0a2613ac00682c3272607cc1a784e903e601e421f416d8d32) (ReplayFast.packedGroup 6 0xd4437986bf003e1eba03ec005262a039407b8153093203f407d8119025e03dc07280fd01f60b7403e855d0abe1264a649411001e001c2168107072a0b8c15d86a3020a08dc3ee8e0b031e35ea083cdf71b0a063c73c4105800e00e4388879705f638c4a9082a881fb547c075936701ee03940688499085a194c2ee865924ea03f40889277013903f607b80e5093210b493a80d11416145207bc08f01fa03dc38680e501a212642ee9277013a177493b855501ca034424c864b01861bb427a84f7134903de07e888101ca034424c84bf01ed03f607280d12a3e0edc9fe40fb885a362a07ac6530cbe158a079c0eb28520e32072c65326220012068c4a12a3e0344329864b0d7a1b044a3824b02a21014a2e93110239038e70f86ef1c210306060855081bf37ec09c8db881a3001c1b4865f0d890306060853d2a3d032611a822f1c11031e74a82ad1aea06046e940c58a2e142418b40c18cb2128404a40b9917e12a2058c68500a212341b582e88157129c05587010dfa2862055ca1d0dfe284a054c26f0419028604494470449011e1ab8009808e00140048345268d002600485d5000a011c0d280a10bba189c04f81ab014f046433d40a18bba19842ea835105da1cf4313409f80e601c4a78407d80fa37ac09b8db880fb04d40a08dc080f7547ca939518808f002400cc5dd0baa189c1ac95270c55002e30d92c8801300240d5800b265204140048005068e0cf41a8800b088e143c161807b00fa006404d81a90a1e0b0c0b984e901fd006604d81a9000a089c8ff93dd04521d64115802505621a0c02381730032201c13e8399086e051448d81ed0192027c99d407d83a2073c19094470d3e185c2cd86db01124f9c10d80f280f700141a3800b067a0024082845d08be22fc025809b02e6033400c404b83a2073c19086170a06164a005c009035600240058351000a0d1c08281a50352030c28881d11266012c1719263013601f431693dd01760b0c27488850a6201ea03ed263081a13a403e409f92463c7c0548aea80fb01f404dd3e7118501f603e852b013602dc113409b80f2039203ec27300f71f7404f91a28097074405d82c309d205fa005c0090356012c0048351000a0cf41a38105064e01f4171809b085a132c08581d1035206fc9a38437000a1a142a080c3057613ac0a588070016113c03d853102e61dd203dc1730731002e1fc9403080e1fec1c983ab0346011c03d848108fe05cc050800b124602a478f40a1a476228c40f9140801707b400587130f2a1c7417d8f2b226e43ac05380ab016101ee02385390fee1d340cf8199269202a4050807b103e0a8c89d407b892201ec07140a19b46413c87f9175234e04dc06f409b83a2026c28a409f9f7e03148b4409b88a251b203ec5150012012c03e81d106a2001419e8347020a12ec49980050d0a032c9a3844f02e6028203ec07d0011023620892f103dd01f6002851512661a140f7407b81ea1212025c1a50011006600c850f0586041a005c04b24da11f435b91ad073646ba004c005011a00141a3810500160024288851309d202ec206807a8013002404d800b020a15c4002834709d202ec05c850f00f9026e0048005068e1d2203dc0fd018500260828009001615c453880b90136001419e834728da0b0c060876c801700141a3800b112e002c0048005067a0d1c1ac82cf05fe1d242fa81730c364a0c14c80c70cea13a445f861b000a1a1436a84bb097a143c332809f0d4216441b9836680170024002807b036206bc07d85110a260cf403d94b901f60d1c931835927c21ec4068827b0586002a07dce05067a0d1c060d28302e5027e25e85ed0882020e2fe937727ea18b201fc6850cae4e72004c009020a10341024009800a02340048005068e225c0028347001203040828005068e0cf4004803f0bea50dc2f185e90d0a030c1ac82cf05fe0814a8b818307720e3427482e5039212ec3bc81f2807f178c2f485db000a1a1425f809f0362452407d94b9010609940f985150d3e00fc8ff82ec820f3194633941f090e246437d85f90cd224fc90040cd82421bf437f8c7280130024002833d020a020c046807a810714442f185e90bb61a1404f81b110e652e434d8265058a0d62004c005011a001403d81b1035e033470283470bc6176c2f4807b013e0cf434287b1052200240ff82fd2a2e068c12e81f3259201442c68107229200bc20e87d28013033470287b10522020c11d80090801023616e835881071ec411d8e0501a2033415384010f02023439f811f1d9e020c43b4105868a001207ec2150a5903ee32e8105277103965af8b5508fe2d62071c0c51f45037e11f8564819f01e40d140cd8f8a0e743f94085810a021c18340cb88820ec420340c98d4a1aa48bd40af872a0e7c73b40a1815e043c05088a8818b10043f8808d1dd102be8478f3b02f64082050c6a90721020e0c58eb080ff01fc041940e812f1bfc31040358c8e039200ec4d72111001601a800500c6003400e81d10606019e188807705020ebc01d4037917e00dc238406585ce05ac0174063801a00740aa83070496021c0e881d50985015e0b985b8805b2574274401d806a007424a802d003a0034000815928a21ad42628306805b00b401a8499003900b600e8035092a00d4006802d283a51440318057035a12cc03d405780c6)) (q (ReplayFast.packedGroup 6 0xf245224063800e04c2030cab914f22a7c5498a87146a19a41e291e32452146c3f48575260e2ad451b860529ba2aba02fc6fb00bb28c419b8a4480a7014c41b87e30df6016653a8a9b23c62a3a02ac677059201542078699285a416c016807680ab015433b87210aee13ac02c8abb239229dc54e8aad15662a44534840b078a17cc30584b10fd24924a4493cb14720b5c519405980aa13ac94b836f0aee524433b872100b209dc02988370fc6470402e8a4d14a6478c1e284b514f62a34530830d2425015600382c90cee01542078699285a4f0482d40558d4619dc39080550aee13ac94b805f157646248e48a77153a2ab45598a91078a17cc305840b09621fa43f392490f9e203c40a87d5109e0f84542837f07ee188c152800f07e2115406a8093017e168c1d383c280bf15dc1b7803ba92219dc390836d262e014c41f803b146e293c5118a53041e295a01dd227036200ea02ec46d07c22a0202cca79153e2abc3988a9280a7187436e866f1481013653c8a9f155e2a4c51a866d0a3648a201cc517007101269ed8064808732c41978b388077097c30d862d0532098472b4039a4aa0052016c00702a24b5c35840278a161542010cabb14f22a4c54f88fb0a02292200dc06720b500660eb87628023009c0084013876e03e2008c02100b1003e27c8790801b19dc3b04007800e0034016801b0cbe00642f2826700d2007a003c00d002200b400d8013011e2264223809f00a622f4027800f00a2010c003803906d2156c2ae8dcb1c5a39e4749823306ba16044fc83831c3a1ed4a138707026e3942016c01b003200b400685e50cbe099c03482ea805b5464006801b002600640ab865300be0eec281826711c625c4434800d002205cc734401b8026017400c401380c2003600886530cbe19842ad8561001a01cc0388013005a151c216937f1d22006c303820710de00241778004805b006c00680110baa01249928062803700ec008800d0ca6177437980aa80270034036801b007601ac026860700de02cc01693ab002501be0068011009a00ec03585d50c961b940048048809b003401d804d00d7004404f805300a2013c329865f0ab615747488899011627344e089c5138e167c2918de4809b00ec026800d0036547c9ac802c809b0034008889f11361c04446402d80760034037806d00e201cc00885e70cc20024063831d0059012608b8011013e014c027855b0aba220c44d8893112a167c1ff4013809a014c008809f0ab6157444d8893112a004c43f402d897e12e2009c59f03250036a8c802d00261394303800d00760044329855b0baa1584a7582f50dea1554992825100c6038c0bc8a231c9209b46c7402d801a00ec32586ed09d1004e2ea864b00261b94a8c80130cc2179c2ea802d050a15842ad94eb05de0044006803b0ca6177437c807b00d61552009c5dd0baa189c01d80130bba003432986f90aaa181c00886610ab615842ce951f29d601ec70682ed068200144348049012e0402009d519005a0044a8f807b236a09244718012805b00b4a8f406b9b5a141463286fb180900b6075802c80bf004404040498ab6012437f8aa1145a28fc3ec8a64809300442ad8aab1462123c522402d801a00ec016400daa320034024803b26de181c2ad80110b3a194c2ee85e70cc21754004862b085a383400c81a5035225c414c83250d7203d406e855514461bfc5338aab148a18849d640498092004403d8352809354640068019002217742f386610baa0ef40d283250c5646d402481ab081a029c1a540498bce17541a2807f0505003601d8493001a0064008951f126603b402f400d80d6124c00c803b002217742ea88c126fe003431481a527fa0122006c0110cc2156c2ae94f1289a1d1c1248dad001a144c2828a3e80d7006424985dd0bce19842ea88c1034a0c94a8c80110cc253c43a382492a3e01ac1a5401980220062035c03b0bce17549fe82828027179c33085d5002500ee008951f0a92006200fc4d3099a4a7c26c8986802301f4008801f0a9601aa00fc095007601f4036801b003e128405a888d10fe21ec1fe82d51d090256008807d0a8e01aa03ec03b022e014c0278011003e1964441808b00d614fc04a406b8076007c32985dd111a0004379806b113d00ee03e803b06a501f6008951f01da01f41db83a480fb00440aa951f01da0e34954406b8dfa155201dc03b2a3e00440ab80ed0e8901263298659035606a433f403b8ca6192c36083510021004e176873880230d6400886bb2a310046a8e849302a20044180920a8023004424981512a3e251c0098de10092509c3258e170192007c06f80c101a200ec2ea86e5050e179c3308323000e00e434583010e8a5074073821700fa02bc937806b2579030606f94270bce1754141800105ba179c33089388023124ca8f80df0182124ca1385e70cc20c8c008801f0baa192c37280d881a3001c01c8e591bae03446be8e0f1c6a38841cf826d00921baa06cc287145a049ca9140c18022124ca8f85d101e2037201dc44b1bce03646ba40118ca6192c36080c1060a0fe400f86530aba192c35e89470b3a092c2028725042e00ec44a8117110621fc43d869300220dfc1e0826881bf4aa40a880f2815f02bc00340d19bda050c72c407d8892037a00fc0052602039403e815701a2194c2ee864b0002) (ReplayFast.packedGroup 6 0x764848a27145e28a41fe8756802f000400b927326522a3a00bc3c50002095436692490036498c55840078c321b4c33e93350d7217fc02c8831079a001a008c13702260bda001c047000618040268005034a4c2c0d580490d7207440fc8017002201d400e817305e6068a00bc61903e24da2008c005008e000c30081f90d72004402681a500921a1400b84cb0586143c3b2808c802f0014023800300ea18040fc801f0d720ccc465804d034a2d840e880110356012402186d50a1e00bc25d801d002e1a8402580650542400c0be907880970a241b88062805f01d4017807909c223e2021c4e918ba0584848401f800a011c35c804d034a4c2c024801f195232c437f8cb4803f0014023804d034a4c2c024801f27d2319200fc4dd000a000c30081f9008e074435c8075009a069498581ab0092007c2748043003a01e2021cb710dfe2dd2017c60103f21ae403a837d019d007e00280030c0207e40238011009a06ac34286d50a1e0d4c1be947d002e0b44350841100b100760a480b70701005e0e88601000a185c031828903fa0be42d786290756165a008c047009a00140d2930b0356012435c801080070014024804700061ae402681a5261606ac008c0110a2202aa008c05103e6007c274807911ce237400e88f68007011c9a381ab034a012400283530022000c35c84e90586080c8a690891f5206543f882df046a43d2001c011008e01241a98003268e01340d581a5000a143c28884110dd21b540aa930b0d0a074417e82f9002e18b43fd80cb07620b7c8e98056802f1a1424585af08821a8416980588023011c1a98003009a00140d2930b0d7206ac00893e7101a1e3c22740118022012409393470356069402181970022012409386ff0e02005c23f802f2a5a201a017c5112652498c274802f1725010e02481ab034a010c76f8ee51d363ba40b9829108fe1c049948b92808706140d581a50e02010c79d86a50a623d043c7817080870c2c0b98b730a22498c274802fa5fa01e200bc181032e423c84c889702e5004603680428007011c0ab9347009a00140d2930b035206ac02486b903a2004400183bb1022140c289850f03e613a4161836300f203fc1298b6106760832008c2fd117e0be2001c04703a2001435c804d0092055c41d9347035606940018087110e143c22f84e90586101c025817f124e2434218811900224a0c051802f10060dac0fb40038092001435c8685008e0be41d991d303b210b421283b703a201340ab883b035606943fd892700d20044001820705d2287c1b58971115a1452001d347085a10941db892700d20b0c1b183b30022001498580250162165c24b80c3000624f4029801701c2015418581810bbe309a02ac6a71141014e5af870116c1000e00194db16b901369808004808f011c024c005018a0d0c0334047800a4c54023401d8666058400e403b94be292c1a68a36807303a490740338d72001200dc5590c1e1c5a006c4e7004e14f437b801b001a138c62e401b8092009c0068033007614f420284e3003600e201dc03b0067009c0248033000901262718049001a145c00a8039153d00ee00684e3153d006e03b905b0496006a006c05314ba014c013853d001a00840308a5e8067013439282fd06b100869898032801b00ec0298027099601bc25583f914f22a4c535840508060ea4543802123c61fa492487c310820b841b4800d157219a42ba8147156a28d430b835a801b1c6c1d2811b001900ee02980270a7a0fe4265806b007600cc52f836d00aa13f40b140558df629d45418a45146201741e286110cde4c3428e883f02ba1f3c02a81b8806701dc1bd803280d701ac037c01900c101ae2558a79152600641d48ab90cd252fa029c0270a2e014a003c00703c900fe003803e80cb001c16c4063800e026202fc007266d0166003866480ab02f41f94053802a0014026872505fa412a026c12b02360bfc0ad40498032009a01dc35505fa0bfc39240398df62a6a013c02724aa012401d80390aa2138c265805f14b9012692a803914ba1544029803909c610dc21a803b00920b2439084eb00b21c3c0268a3b149628dc19688b2809b001c0e9927a809315442758059004100ee0298039009200ec2a884cb09c613ac2849297009a015453b8a9d15220f1420591d90fd2492446b836900ca534c5198a470bf6471c55683750c0a018c5598a37203a15642b64055809a0194a6986fb153629d45478a4500ba1402026ca93157629e454f8ab90cd248a403294d3120500ee2a8804909c600e426594d323be098452e929706ae16d4193803a809315440298435084e10dc271803909d614240d8806b06da489c51b8049000e1b5c02683750c0a0ad4a47404d809a297437d8a9b15060f1c02a4049867a0122035c0070dae0d5c18c904b0d6218b2026c04d157501260b392eb07a6170c0248239048e01aa036c33306762bea035c375040d019e28b850900290196a1f83e90b05018e041926080b30c043619311060223f432b834506be0bb202ac6c900b228c4a888aaa80a7009c27185510a1200e452e84cb00720154029805f89d6017c030c6fb14b5017e55c8a79153e2a4c5438a6b0cd248a419885752915014e265803900aa13ac94b836d00c202b402f80632922014a031c5fd0c0a1a040318bdb04c2057437d8a751536))) (q (q (ReplayFast.packedGroup 6 0x6e270801d003612b200ec005009650743b98a3701ae098c4ae82910151006ea6980350202014c027400b839e0744005867506a5002e0058352802300fc01c400b834e021c00540098036001403981a703520744017800900260bf4005c0110015004e97e83d7092e103c1c3401180ce511c14e83d68013069c0f9801b000a01cc18081a129a600440d481d5039e0744009801d01863194004805f16b20bcc02b804318cd015e99393468027001401794d300fe125c22381f30d0a01d400982df00f2015c1d883ab0af6020c03d848916b5020e29090ff2332469c89491591f5e076c1f782128027004c041918280ff0bf4074803f025e0bbc014802300fe02148c389430a4a4d648c1408583e6020403d89370a4a4d64041d08d02fa407a040c02d06662d8203fd1f1264e081a039c01106a5017e0f9807300fe017c1e5407fa12610548c34073a28641e40c08f1e80bf017c464828f082606047d3405fa0da447c0c08f14809f1fbc62f84ef189100c62788a52803706a437b81a9034e00440188a3703a2073c0d081d5009e01ec02f8073003604bc20f807c80e729548dd83da80bf00440188a37034e07440e781a903aa017c027c353048619d4113944707ad00c61a981d514aa069c0d481cf03a2494c0f993e7048619d4018804f06020f6a027c08500b22032018c001264a0c1a008c1a7035207541a88011000a5074018804f03e601cc51b404f800a001c025834927be013c4744073806207540088005000e069c0d491bb00bf017c039828f0ee63eca039c77322b9017e3b9912c806306a437b8030808b2154097403183a2073c0ea81a90342069c1a8801100be0014a0e807100b2015416489450d86252424c83b70f5a01ac09780311f6645748bc9025233646ac077839b0089017e0398473083e04ba008c01103a207540d481a1082201ca008c1a90dee075402f80dd068e0d440d381a1035201fc0bc8fb3212645748bc809104760f6c008857280ff017c1a281d101760d440d381a1035207540e7807e80bf0d44342805f26520d1c0ea806e80ff001406e803f00fe470c92980e911c20bb45c681dd126d01fe074809d11c101f604e807388a21322034c3e7000900be17f82fd005d01464aa8f93051a3e7201ac24304820ba2004ca55000a002491e83bf0a1e486c27280530a1a1b5401a81d108e500d66328a55000a319c3348c350bee132c0db81b900a251841ab83270ba20d1436e8035033a20fc1b488d11c65015602a862c802b0054a66404b800a28ea012c23b0462445200dc50f0035005602d800d080a100c00a400d801a154a00bc6ff002d008637e8a5480371264010401186020d4c180807f25660c041ac828b06020cf403f862d0d0a1b0c9e680dd0d7e1a5c34388bf08f60fe44a2894928ae0d141938a0b00021a8c0df80630036012c008824d05da08a4218842d004a01a434182eb0dfa247c13e9101232a0c4c8d440118c5a0fe419382bb05c601f4008807280fb1bf4615401180221bf46294011869a184c27a86f11096212442787d50f361c2c395949b0a7205740af86431c260044229404b837e037452f8c2d18ee2bbc62a807d09ba20dc42087e30e161d4c025853918be13ac264815d237e30f203ecc7718d201f4636407f860201641ac407d89ba187203dd12d22ba0a3c7d9407980ea4684290919e80eb14c429291a4803f142c00f403f8cba00fa022c045100901ce52f8a550dfa2972038c00507b62952037c0cd056d01b624c81cc80bf1a6482c405188ce017a021c333283d003e24a800e804f009c0288a8b00862a3a013c02714162a4a028c02724fa2a4a013c05115221bec54786fd1516016c2508019004d01460008a8f27760822021c6ff0e022a4c0038a90805b014401686b916e500b6016804300da031451b406da7762dcc01686f70df62dd2016cb7114162dd40168b6d00da1bf45b9406d80022dc2016c517005a0c5c51b402d805a2dc2035c00502f1019e10280672a2d00f630b85b1043a1652007c00f0079009e00780268013003c004400d801e0032033c00f0f1d019600780a080c7003c17c405d801e1b6a00cc00f0031016e00781d680b3003c3b34057801e0e3202ac00f0e65014e00782b2805f003c0444015874a003e00a800f2542014a00ac51700a61b644378049005e0052007ca0b24fa1bdc02986d90a265284007405392ae1ae4002886e801f4ef44ab8951044624d4497894d128224ec1bf847f099e003a017c495005d01460028a36809713b4025404fa3761dca026c3b90a05012e0b084d1280d00b624e8699005a23c432680a50d8618b42018405074900b631986990592533401681c500b500b620786770d32127401687da804f009c2a940478e461c6410880be80871c045b6403d801a1532017c04f2465007e28980dc803b4ca406e401b840200f2004c417087648f2001c0090005001e417800724c6309c003947124c62a649dd8aa3003a28dc33e93350035001e0038017a7762952003c57f0d7220bc28b867d28e24cd400e8a37000e292c00b801f14a1005e0008a9b14ea28c42fd8016803f156451d8a53149a19ac1ec4007a8e220bc34e840f000d00762ff946b24c2528c04d401b949a4ca4931800104aa1b341e2801d0bf6007c5408a7b00364924939401fa652294493183a314b1) (ReplayFast.packedGroup 5 0x7602a80b8800f001c037401b800e2a7200bc00714b9004e0038ab28023001c53b400180022a12007c509001d001e35c80050003000400b80070066297a003c033000d0006019800114b50026004805900ed00260ea80092652004400286b900dd004652a947f07b500261a880090932002e02c86c2801307540058a5526520f6c00d8063001206ac27581d500164ca419381cf03a20d1c1a0804b14aa0044a238013146d006e00481ab09d607540058a5526520c9c0e781d1002228dc1ed8347068217fc02583d10027297c37f8a670d1e2ac2004c1d50016295499483510012073c0e88013068e0d0402585ff0cfa4e2c00e808707a2008c21691bb003600ec01281c30c5900961248a5f006223a2011c471071600ac08e80da803b002401b80628037101c930401386a2002402081d50016295499483da802307cc00d87fa801707549948005068e4f34037400983aa06a40d081a70012002c0f98011002600749948023000a534c1a393cd02e5008e0f98022803b004c0d3800b03e600240d481d5003a1bdc011c03b04c61dca00ec35303420014a698011034e002c0f9800903aa0c0499486b902e5004e00881a7001607cc00481a1035207540e88051146e001434294d3005a004c1a98301265205cc99c820d01760cbc13582df03d1004e0d081a7001607cc0d4800900a228dc00294d3002207541a393cd265205ca008c1a7001607cc00481a9039e00440098051146e001401f80e905de0d441764011834e002c0f98009034206a40e781d101d204bc011801300a228dc00294d3005a0074008894f20fe480c185914e80230aec51b812f01de008c07480d300220d449018129004a1fc48388fdf027a0454023872e80231a1451b812f0052004417e802f010247c499c8206805f448c845822f0fe100767b8881b0616480c7d540138342073c097810303aa06a40e886f700f9002e0e7800b06a200741a2802f01d204bc01f802905da090400991fe805f002c00e83470342534c0e781a9005e00240d381d503a24f340b9821900ca00f404d402fa4a64b949678044803b06a437b800b034e073c0e8801d27ce4ad4017809b28d616bc02e402fa44e0d2a00ec1d5000a5074025800b06a200240d381a10352138401d8a37003a0d04131826100e201ac0368228803b007414884de803b3e947b082c11f11006e026844e80275054103400b8352002c00d8013001600240d081a903a20074110824306a50076270885b04c20a241f54013801606a4009801ba5ca4bf41a94013801613840d381d100260a2442d837d06a5004e0058009034e06840d481d5039e074400d80130ce9)) (q (ReplayFast.packedGroup 2 0x145c034401182ae07540e893ab003900060138001001b297c0068a550dfa005a006c01100320032008c061002d0036316801500b61abc00640018042000437b94a124c6007c3808a8315362ac41d18a7480030004931801324fa2954a50801b07460042010c695002b005c00a8a0b14bd005601084a10029) (ReplayFast.packedGroup 1 0x4003800503aa002400880030602002a003c005000e0d641808002800f003c0094003800e000c37b4005800a000600093290019000e02480028027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28699 : (runProg 6 (evenMask 217) (s28699,get4 s28699 0) p28699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h27 h64 h78 h79 h88 h91 h95 h96 h102 h103 h106 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28699 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R Z7108 u88 88),(R u1 Z4 1)⟩,⟨Z905,Z4685,Z905,Z905⟩,⟨(R Z2056 u56 56),Z5396,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6336,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4013 u78 78),(R Z7344 u95 95),(R u68 Z170 68)⟩,⟨(R Z1124 u88 88),(R (R Z4854 u78 78) u103 103),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2249,(R Z5529 u102 102),Z2249,Z2249⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6646,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4257,(R Z7535 u95 95),(R u65 Z427 65)⟩,⟨(R u96 Z1433 96),(R (R Z5127 u102 102) u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2425 u15 15),(R Z5726 u103 103),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u64 Z3276 64),Z6789,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z660,Z4420,(R Z7733 u95 95),Z660⟩,⟨Z1787,(R Z5259 u103 103),Z1787,Z1787⟩,⟨Z2623,(R Z5994 u95 95),Z2623,Z2623⟩,⟨Z3547,Z6946,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,(R Z7140 u95 95),(R u65 Z27 65)⟩,⟨(R Z964 u91 91),(R Z4752 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u106 Z2163 106),(R (R Z5423 u27 27) u91 91),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u117 Z2847 117),Z6410,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4045 u78 78),Z7400,(R u65 Z219 65)⟩,⟨(R Z1181 u95 95),(R Z4883 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2280 106),Z5563,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3050 u91 91),Z6718,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z515 u15 15),Z4309,Z7593,(R Z515 u15 15)⟩,⟨(R Z1497 u95 95),Z5163,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u64 Z2460 64),Z5794,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3380,(R Z6823 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z732 79),(R Z4517 u103 103),(R Z7784 u95 95),(R u79 Z732 79)⟩,⟨(R u4 Z1834 4),Z5293,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2669,Z6076,Z2669,Z2669⟩,⟨Z3595,Z6985,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3878,(R Z7228 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z4793 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2186 106),(R (R (R Z5456 u27 27) u91 91) u103 103),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2927 57),(R Z6468 u88 88),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4166,(R Z7453 u95 95),(R Z303 u15 15)⟩,⟨Z1302,(R Z5061 u102 102),Z1302,Z1302⟩,⟨Z2328,(R (R Z5662 u102 102) u103 103),Z2328,Z2328⟩,⟨(R Z3101 u128 128),(R Z6739 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4344 u27 27) u91 91),(R Z7641 u88 88),(R u4 Z563 4)⟩,⟨(R u96 Z1530 96),(R Z5196 u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2485,Z5825,Z2485,Z2485⟩,⟨Z3427,(R Z6854 u95 95),Z3427,Z3427⟩⟩,⟨⟨Z773,Z4596,Z773,Z773⟩,⟨(R u53 Z1874 53),(R (R Z5320 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),Z6190,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3674,Z7031,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3978 u78 78),Z7301,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z4817 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2222,(R (R Z5488 u27 27) u91 91),Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R Z6576 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4212 u103 103),(R (R Z7503 u88 88) u95 95),(R u4 Z353 4)⟩,⟨Z1329,(R (R Z5093 u27 27) u91 91),Z1329,Z1329⟩,⟨(R Z2374 u42 42),(R Z5696 u102 102),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3204,Z6768,Z3204,Z3204⟩⟩,⟨⟨Z609,Z4385,(R Z7662 u88 88),Z609⟩,⟨(R u65 Z1689 65),(R (R Z5220 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5862,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,Z6898,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z849 65),Z4626,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1947,(R Z5362 u102 102),Z1947,Z1947⟩,⟨(R u117 Z2744 117),Z6294,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3732,Z7066,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R Z7114 u88 88),(R u1 Z12 1)⟩,⟨Z914,Z4690,Z914,Z914⟩,⟨Z2083,Z5405,Z2083,Z2083⟩,⟨Z2806,Z6350,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z174 68),(R Z4021 u78 78),Z7358,(R u68 Z174 68)⟩,⟨(R Z1128 u88 88),(R Z4868 u78 78),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2263 u42 42),(R Z5536 u103 103),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3000 57),Z6666,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z436,Z4278,Z7543,Z436⟩,⟨Z1447,(R Z5135 u102 102),Z1447,Z1447⟩,⟨(R u79 Z2434 79),(R Z5736 u103 103),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3331,(R Z6797 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z664,(R Z4485 u102 102),(R Z7739 u95 95),Z664⟩,⟨(R Z1813 u103 103),(R Z5266 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2645,Z6009,Z2645,Z2645⟩,⟨Z3564,Z6956,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,Z7160,(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R Z4759 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u106 Z2173 106),(R (R Z5428 u27 27) u91 91),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z6430,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨Z242,Z4126,Z7419,Z242⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4889 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2293,Z5570,Z2293,Z2293⟩,⟨(R u64 Z3071 64),Z6725,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z523,(R (R Z4316 u27 27) u91 91),(R Z7600 u95 95),Z523⟩,⟨Z1505,Z5169,Z1505,Z1505⟩,⟨(R u64 Z2464 64),Z5801,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3386,(R Z6827 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z738 79),(R Z4522 u103 103),(R Z7792 u95 95),(R u79 Z738 79)⟩,⟨(R u68 Z1848 68),Z5302,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2693 120),Z6106,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3620,Z6997,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,Z7253,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4798 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2194,(R (R (R Z5463 u27 27) u91 91) u103 103),Z2194,Z2194⟩,⟨(R u121 Z2931 121),(R Z6482 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z321 79),Z4182,(R Z7457 u95 95),(R u79 Z321 79)⟩,⟨Z1311,(R (R Z5073 u27 27) u91 91),Z1311,Z1311⟩,⟨Z2347,(R Z5678 u102 102),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6745,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4349 u27 27) u91 91),(R Z7646 u88 88),(R u68 Z577 68)⟩,⟨(R u96 Z1541 96),Z5202,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2495,Z5835,Z2495,Z2495⟩,⟨Z3445,Z6869,Z3445,Z3445⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4609,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u117 Z1914 117),(R Z5328 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2728 53),Z6214,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3680,Z7048,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3988 u78 78),Z7305,(R u4 Z158 4)⟩,⟨Z1079,(R Z4824 u78 78),Z1079,Z1079⟩,⟨Z2228,(R (R Z5493 u27 27) u91 91),Z2228,Z2228⟩,⟨(R u57 Z2947 57),(R Z6586 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4226,(R Z7510 u88 88),(R u68 Z371 68)⟩,⟨Z1336,(R (R Z5097 u27 27) u91 91),Z1336,Z1336⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5701 u102 102),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R Z3208 u128 128),Z6774,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u79 Z638 79),Z4394,(R Z7678 u88 88),(R u79 Z638 79)⟩,⟨Z1712,Z5226,Z1712,Z1712⟩,⟨Z2582,Z5872,Z2582,Z2582⟩,⟨Z3498,Z6919,Z3498,Z3498⟩⟩,⟨⟨Z864,Z4646,Z864,Z864⟩,⟨Z1982,(R Z5368 u103 103),Z1982,Z1982⟩,⟨(R u117 Z2750 117),(R Z6304 u88 88),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3738,Z7072,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,Z7124,(R u1 Z18 1)⟩,⟨(R Z938 u27 27),Z4722,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5410,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2820 53),(R Z6366 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4026 u78 78),(R Z7366 u95 95),(R u1 Z186 1)⟩,⟨Z1137,(R Z4874 u78 78),Z1137,Z1137⟩,⟨Z2267,Z5551,Z2267,Z2267⟩,⟨(R u57 Z3011 57),Z6690,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z461,Z4285,(R Z7573 u88 88),Z461⟩,⟨Z1470,(R Z5140 u103 103),Z1470,Z1470⟩,⟨(R u79 Z2443 79),(R Z5745 u103 103),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3352,Z6802,Z3352,Z3352⟩⟩,⟨⟨Z668,(R Z4490 u102 102),(R Z7769 u95 95),Z668⟩,⟨(R Z1817 u103 103),Z5282,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2659,Z6020,Z2659,Z2659⟩,⟨Z3581,Z6967,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7189,Z35⟩,⟨(R u4 Z978 4),(R Z4765 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2177 106),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2916 57),(R Z6450 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z251,Z4133,(R Z7428 u88 88),Z251⟩,⟨(R u121 Z1270 121),(R Z4895 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2316,Z5584,Z2316,Z2316⟩,⟨Z3087,Z6731,Z3087,Z3087⟩⟩,⟨⟨Z546,(R (R Z4333 u27 27) u91 91),Z7619,Z546⟩,⟨Z1509,Z5177,Z1509,Z1509⟩,⟨(R u64 Z2471 64),Z5810,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3413,(R Z6839 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z746 79),(R Z4542 u103 103),Z7825,(R u79 Z746 79)⟩,⟨(R u68 Z1857 68),Z5310,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2699 120),Z6130,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3637,(R Z7005 u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,(R Z7261 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2210,(R (R Z5478 u27 27) u91 91),Z2210,Z2210⟩,⟨(R u121 Z2935 121),Z6518,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4190,Z7471,(R u4 Z339 4)⟩,⟨Z1316,Z5080,Z1316,Z1316⟩,⟨Z2352,(R Z5684 u102 102),Z2352,Z2352⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6752 u88 88),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4360 u27 27) u91 91),(R Z7650 u88 88),(R u68 Z586 68)⟩,⟨(R u96 Z1644 96),(R (R (R Z5210 u27 27) u91 91) u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2505 u128 128),Z5841,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3455,Z6878,Z3455,Z3455⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4614,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1931,Z5333,Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z6226,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3692,(R Z7056 u88 88),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3993 u78 78),Z7329,(R u68 Z162 68)⟩,⟨Z1093,(R (R Z4842 u78 78) u102 102),Z1093,Z1093⟩,⟨Z2237,(R (R Z5502 u27 27) u91 91),Z2237,Z2237⟩,⟨(R u57 Z2955 57),Z6614,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4232,(R Z7522 u95 95),(R u1 Z389 1)⟩,⟨Z1340,(R Z5103 u102 102),Z1340,Z1340⟩,⟨Z2404,(R Z5717 u103 103),Z2404,Z2404⟩,⟨Z3237,Z6779,Z3237,Z3237⟩⟩,⟨⟨(R Z650 u78 78),Z4400,(R Z7698 u95 95),(R Z650 u78 78)⟩,⟨(R Z1738 u42 42),Z5232,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2600,Z5962,Z2600,Z2600⟩,⟨Z3506,Z6929,Z3506,Z3506⟩⟩,⟨⟨Z885,Z4666,Z885,Z885⟩,⟨Z1998,Z5382,Z1998,Z1998⟩,⟨(R u53 Z2758 53),(R Z6314 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3754,Z7078,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,Z7134,(R u65 Z23 65)⟩,⟨Z944,Z4728,Z944,Z944⟩,⟨(R u121 Z2123 121),Z5417,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6382,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4038 u78 78),Z7388,(R u65 Z207 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4878 u78 78),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u106 Z2271 106),Z5557,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3028 121),Z6714,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4301,Z7582,(R u106 Z476 106)⟩,⟨Z1479,(R Z5147 u103 103),Z1479,Z1479⟩,⟨Z2456,(R Z5752 u103 103),Z2456,Z2456⟩,⟨Z3359,Z6814,Z3359,Z3359⟩⟩,⟨⟨Z675,(R Z4506 u102 102),(R Z7777 u95 95),Z675⟩,⟨(R u4 Z1827 4),Z5286,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R Z6054 u88 88),Z2663,Z2663⟩,⟨Z3589,(R Z6976 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3874,Z7198,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z4782 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2181 106),(R (R (R Z5451 u27 27) u91 91) u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2921 57),(R (R Z6458 u88 88) u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4158,(R Z7432 u88 88),(R (R Z279 u78 78) u102 102)⟩,⟨(R Z1282 u91 91),(R Z4902 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2321,(R (R Z5655 u102 102) u103 103),Z2321,Z2321⟩,⟨Z3094,Z6735,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4338 u27 27) u91 91),(R Z7637 u88 88),(R u4 Z555 4)⟩,⟨Z1519,Z5190,Z1519,Z1519⟩,⟨Z2476,Z5818,Z2476,Z2476⟩,⟨Z3420,(R Z6850 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4589,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u68 Z1863 68),(R (R (R Z5315 u27 27) u91 91) u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2705 120),Z6174,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3647,Z7017,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z3915 u27 27) u91 91),Z7294,(R u4 Z150 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2217,(R (R Z5482 u27 27) u91 91),Z2217,Z2217⟩,⟨(R u121 Z2939 121),Z6550,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4197,Z7483,(R u4 Z346 4)⟩,⟨Z1322,Z5086,Z1322,Z1322⟩,⟨Z2362,(R Z5691 u102 102),Z2362,Z2362⟩,⟨Z3158,Z6764,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4366 u27 27) u91 91),(R (R Z7655 u88 88) u95 95),(R u68 Z592 68)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R Z5215 u27 27) u91 91),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5855,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,(R Z6889 u88 88),Z3470,Z3470⟩⟩,⟨⟨(R u96 Z804 96),Z4620,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1939,(R Z5355 u102 102),Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z6256,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3726,Z7062,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4002 u78 78) u102 102),(R (R Z7334 u88 88) u95 95),(R u68 Z166 68)⟩,⟨Z1100,(R (R Z4848 u78 78) u102 102),Z1100,Z1100⟩,⟨Z2241,(R Z5523 u102 102),Z2241,Z2241⟩,⟨(R u121 Z2976 121),Z6638,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4249,Z7529,(R u65 Z418 65)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5108,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2412,(R Z5722 u103 103),Z2412,Z2412⟩,⟨(R Z3263 u95 95),Z6783,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z656,Z4414,(R Z7702 u95 95),Z656⟩,⟨(R Z1761 u102 102),(R Z5250 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2608,(R Z5982 u88 88),Z2608,Z2608⟩,⟨Z3533,(R Z6937 u95 95),Z3533,Z3533⟩⟩,⟨⟨Z895,Z4676,Z895,Z895⟩,⟨Z2030,Z5391,Z2030,Z2030⟩,⟨(R u53 Z2762 53),Z6326,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3762,(R Z7086 u95 95),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R (R Z7109 u88 88) u95 95),(R u1 Z5 1)⟩,⟨Z908,Z4686,Z908,Z908⟩,⟨(R u120 Z2073 120),Z5397,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u117 Z2784 117),Z6338,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4016 u78 78),Z7349,(R u68 Z171 68)⟩,⟨(R Z1125 u88 88),(R (R Z4856 u78 78) u103 103),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2252,(R Z5530 u102 102),Z2252,Z2252⟩,⟨(R u121 Z2981 121),Z6654,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4258,(R Z7536 u95 95),(R u65 Z428 65)⟩,⟨(R u96 Z1438 96),(R Z5129 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2428,(R Z5729 u103 103),Z2428,Z2428⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6790,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨Z661,(R Z4481 u102 102),(R Z7735 u95 95),Z661⟩,⟨Z1789,(R Z5260 u103 103),Z1789,Z1789⟩,⟨Z2634,Z5998,Z2634,Z2634⟩,⟨Z3548,Z6949,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7141 u95 95),(R u65 Z28 65)⟩,⟨Z966,(R (R (R Z4753 u27 27) u78 78) u91 91),Z966,Z966⟩,⟨(R u106 Z2164 106),(R (R Z5424 u27 27) u91 91),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 Z2897 120),(R Z6416 u95 95),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z225,(R Z4046 u78 78),(R Z7402 u95 95),Z225⟩,⟨Z1183,(R Z4884 u78 78),Z1183,Z1183⟩,⟨(R u106 Z2282 106),Z5564,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3052,(R Z6719 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4310,Z7594,(R (R Z518 u15 15) u27 27)⟩,⟨Z1498,Z5164,Z1498,Z1498⟩,⟨Z2461,Z5795,Z2461,Z2461⟩,⟨Z3382,(R Z6824 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z733 79),(R Z4518 u103 103),(R Z7787 u95 95),(R u79 Z733 79)⟩,⟨(R u4 Z1836 4),Z5296,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2670,Z6084,Z2670,Z2670⟩,⟨Z3596,Z6987,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R Z7233 u88 88),Z88⟩,⟨(R u68 Z1004 68),(R Z4794 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2187 106),(R (R (R Z5457 u27 27) u91 91) u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2928 57),(R Z6470 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z306 u15 15),Z4177,(R Z7454 u95 95),(R Z306 u15 15)⟩,⟨Z1305,Z5064,Z1305,Z1305⟩,⟨Z2342,(R Z5672 u102 102),Z2342,Z2342⟩,⟨(R Z3103 u128 128),Z6742,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4345 u27 27) u91 91),(R (R Z7643 u88 88) u95 95),(R u4 Z564 4)⟩,⟨Z1533,(R Z5197 u103 103),Z1533,Z1533⟩,⟨Z2487,Z5827,Z2487,Z2487⟩,⟨Z3428,Z6863,Z3428,Z3428⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4598,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u53 Z1877 53),(R (R Z5324 u27 27) u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2722 53),Z6202,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3675,Z7038,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3980 u78 78),Z7302,(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z4818 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2223,(R (R Z5489 u27 27) u91 91),Z2223,Z2223⟩,⟨(R u121 Z2944 121),(R Z6578 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4218,(R Z7506 u88 88),(R u68 Z361 68)⟩,⟨Z1331,(R (R Z5094 u27 27) u91 91),Z1331,Z1331⟩,⟨(R u106 Z2375 106),(R Z5697 u102 102),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3205 u128 128),Z6769,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z621 u15 15),Z4389,(R Z7668 u88 88),(R Z621 u15 15)⟩,⟨(R u65 Z1692 65),(R (R Z5221 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z5866,Z2560,Z2560⟩,⟨Z3489,Z6903,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),Z4628,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1948,(R Z5364 u103 103),Z1948,Z1948⟩,⟨(R u117 Z2745 117),Z6296,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3733,Z7069,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R Z7115 u88 88),(R u1 Z13 1)⟩,⟨Z915,Z4692,Z915,Z915⟩,⟨(R u57 Z2095 57),Z5406,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2817 53),(R Z6354 u88 88),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z175,(R Z4022 u78 78),Z7359,Z175⟩,⟨Z1129,(R Z4869 u78 78),Z1129,Z1129⟩,⟨(R Z2264 u42 42),(R Z5539 u103 103),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3001 57),Z6676,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,Z4281,(R Z7567 u88 88),Z440⟩,⟨Z1450,(R Z5136 u102 102),Z1450,Z1450⟩,⟨(R u79 Z2437 79),(R Z5737 u103 103),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3337,Z6798,Z3337,Z3337⟩⟩,⟨⟨Z665,(R Z4486 u102 102),Z7750,Z665⟩,⟨(R Z1814 u103 103),(R Z5267 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2647,Z6014,Z2647,Z2647⟩,⟨Z3566,Z6961,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,Z7163,(R u65 Z32 65)⟩,⟨Z970,(R Z4760 u78 78),Z970,Z970⟩,⟨(R u106 Z2174 106),(R (R Z5429 u27 27) u91 91),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z6432,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨Z248,(R (R Z4129 u27 27) u91 91),(R Z7423 u88 88),Z248⟩,⟨Z1235,(R Z4891 u78 78),Z1235,Z1235⟩,⟨Z2295,Z5571,Z2295,Z2295⟩,⟨Z3072,Z6726,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4322 u27 27) u91 91) u102 102),(R Z7601 u95 95),(R u79 Z526 79)⟩,⟨Z1506,Z5170,Z1506,Z1506⟩,⟨(R u64 Z2466 64),Z5805,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3388,(R Z6830 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z740 79),(R Z4524 u103 103),(R Z7794 u95 95),(R u79 Z740 79)⟩,⟨(R u68 Z1851 68),Z5304,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2694,Z6110,Z2694,Z2694⟩,⟨Z3625,Z6998,Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,(R Z7257 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2196,(R (R Z5473 u27 27) u91 91),Z2196,Z2196⟩,⟨(R u121 Z2932 121),(R Z6484 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4184,(R Z7459 u95 95),(R Z330 u103 103)⟩,⟨Z1313,Z5074,Z1313,Z1313⟩,⟨Z2348,(R Z5679 u102 102),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6746,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4350 u27 27) u91 91),(R Z7647 u88 88),(R u68 Z580 68)⟩,⟨(R Z1551 u78 78),Z5205,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2498,Z5836,Z2498,Z2498⟩,⟨Z3451,Z6871,Z3451,Z3451⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4610,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 Z1917 117),(R Z5329 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2729 53),Z6218,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3682,Z7049,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z3989 u27 27) u78 78) u91 91),Z7315,(R u68 Z159 68)⟩,⟨Z1087,(R Z4825 u78 78),Z1087,Z1087⟩,⟨Z2232,(R (R Z5497 u27 27) u91 91),Z2232,Z2232⟩,⟨(R u57 Z2950 57),Z6602,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4228,(R Z7513 u95 95),(R u68 Z373 68)⟩,⟨Z1337,(R (R Z5099 u27 27) u91 91),Z1337,Z1337⟩,⟨Z2401,(R Z5705 u102 102),Z2401,Z2401⟩,⟨Z3209,Z6775,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z639 79),Z4396,(R Z7682 u88 88),(R u79 Z639 79)⟩,⟨Z1724,Z5227,Z1724,Z1724⟩,⟨Z2583,Z5899,Z2583,Z2583⟩,⟨Z3501,(R Z6920 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z877,Z4650,Z877,Z877⟩,⟨Z1984,(R Z5370 u103 103),Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z6306,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3739,(R Z7073 u95 95),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,Z7125,(R u65 Z20 65)⟩,⟨Z940,Z4724,Z940,Z940⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5411,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2821 53),(R Z6368 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4028 u78 78),(R Z7367 u95 95),(R u1 Z187 1)⟩,⟨Z1146,(R Z4875 u78 78),Z1146,Z1146⟩,⟨(R Z2268 u42 42),Z5552,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3013 57),Z6694,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4286,(R Z7574 u88 88),(R Z462 u42 42)⟩,⟨Z1471,(R Z5141 u103 103),Z1471,Z1471⟩,⟨(R u79 Z2446 79),(R Z5746 u103 103),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3353,Z6803,Z3353,Z3353⟩⟩,⟨⟨Z669,(R Z4501 u102 102),(R Z7771 u95 95),Z669⟩,⟨Z1818,Z5283,Z1818,Z1818⟩,⟨Z2660,Z6036,Z2660,Z2660⟩,⟨Z3583,Z6968,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3866,(R Z7190 u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z4766 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2178 106),(R (R (R Z5446 u27 27) u91 91) u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2917 57),(R Z6453 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4134,(R Z7429 u88 88),(R Z275 u78 78)⟩,⟨(R u121 Z1271 121),(R Z4896 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2318,Z5585,Z2318,Z2318⟩,⟨Z3088,Z6732,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4334 u27 27) u91 91),Z7627,(R u4 Z548 4)⟩,⟨Z1510,Z5184,Z1510,Z1510⟩,⟨Z2472,Z5814,Z2472,Z2472⟩,⟨Z3415,Z6844,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z749 79),(R Z4545 u103 103),Z7830,(R u79 Z749 79)⟩,⟨(R u68 Z1859 68),Z5311,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2700,Z6138,Z2700,Z2700⟩,⟨Z3641,(R Z7006 u95 95),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3889,(R Z7262 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4805 u27 27) u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2212,(R (R Z5479 u27 27) u91 91),Z2212,Z2212⟩,⟨(R u121 Z2936 121),Z6524,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4193 u27 27) u91 91),Z7474,(R u4 Z340 4)⟩,⟨Z1317,Z5081,Z1317,Z1317⟩,⟨Z2356,(R Z5685 u102 102),Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6755 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4361 u27 27) u91 91),(R (R Z7652 u88 88) u95 95),(R u68 Z587 68)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R (R Z5211 u27 27) u91 91) u103 103),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R Z2506 u128 128),Z5842,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3456,Z6879,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z793 79),Z4616,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1933,Z5338,Z1933,Z1933⟩,⟨(R u117 Z2737 117),Z6234,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3696,Z7057,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3994 u78 78),Z7330,(R u68 Z163 68)⟩,⟨Z1095,(R (R Z4843 u78 78) u102 102),Z1095,Z1095⟩,⟨Z2238,(R (R Z5506 u27 27) u91 91),Z2238,Z2238⟩,⟨(R u121 Z2973 121),Z6618,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4241,Z7523,(R u1 Z392 1)⟩,⟨Z1394,(R Z5104 u103 103),Z1394,Z1394⟩,⟨Z2406,(R Z5718 u103 103),Z2406,Z2406⟩,⟨(R (R Z3259 u95 95) u128 128),Z6780,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z653,Z4409,(R Z7699 u95 95),Z653⟩,⟨(R u106 Z1740 106),Z5233,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2601,Z5966,Z2601,Z2601⟩,⟨Z3527,Z6930,Z3527,Z3527⟩⟩,⟨⟨Z888,Z4668,Z888,Z888⟩,⟨Z2001,Z5387,Z2001,Z2001⟩,⟨(R u53 Z2759 53),(R Z6316 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3756,Z7079,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R Z7137 u95 95),(R u65 Z24 65)⟩,⟨Z947,Z4730,Z947,Z947⟩,⟨(R u121 Z2125 121),(R (R (R Z5419 u27 27) u91 91) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6384,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4040 u78 78),Z7392,(R u65 Z208 65)⟩,⟨(R Z1178 u88 88),(R Z4880 u78 78),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R u106 Z2272 106),Z5558,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3036 121),Z6715,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4302,Z7583,(R u106 Z482 106)⟩,⟨Z1481,Z5157,Z1481,Z1481⟩,⟨(R u64 Z2457 64),Z5789,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3373,(R Z6818 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z676,(R Z4508 u102 102),(R Z7779 u95 95),Z676⟩,⟨(R u4 Z1828 4),Z5287,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z6066 u95 95),Z2665,Z2665⟩,⟨Z3591,(R Z6978 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,(R Z7203 u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2183 106),(R (R (R Z5452 u27 27) u91 91) u102 102),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2922 57),(R (R Z6460 u88 88) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4161,Z7440,(R (R Z280 u78 78) u102 102)⟩,⟨Z1288,(R Z4903 u78 78),Z1288,Z1288⟩,⟨Z2322,(R (R Z5656 u102 102) u103 103),Z2322,Z2322⟩,⟨Z3098,(R Z6736 u88 88),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4340 u27 27) u91 91),(R Z7638 u88 88),(R u4 Z557 4)⟩,⟨Z1520,Z5191,Z1520,Z1520⟩,⟨Z2481,Z5821,Z2481,Z2481⟩,⟨Z3422,(R Z6851 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4590,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u68 Z1864 68),(R (R (R Z5316 u27 27) u91 91) u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2709 120),Z6184,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3651,Z7020,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3926 u102 102),(R Z7295 u88 88),(R u4 Z151 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4810 u27 27) u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2219,(R (R Z5485 u27 27) u91 91),Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z6552,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4198,(R Z7492 u95 95),(R u4 Z347 4)⟩,⟨Z1325,Z5087,Z1325,Z1325⟩,⟨Z2363,(R Z5692 u102 102),Z2363,Z2363⟩,⟨(R u64 Z3174 64),Z6765,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z595,(R (R Z4368 u27 27) u91 91),(R (R Z7656 u88 88) u95 95),Z595⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R Z5216 u27 27) u91 91),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5856,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,(R Z6892 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),Z4621,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1942,(R Z5356 u102 102),Z1942,Z1942⟩,⟨(R u117 Z2741 117),Z6262,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3727,Z7063,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4004 u78 78) u102 102),(R Z7338 u88 88),(R u68 Z167 68)⟩,⟨Z1101,(R (R Z4850 u78 78) u103 103),Z1101,Z1101⟩,⟨Z2242,(R Z5524 u102 102),Z2242,Z2242⟩,⟨(R u121 Z2977 121),Z6640,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4250,(R Z7531 u95 95),(R u65 Z421 65)⟩,⟨(R Z1420 u32 32),Z5112,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2413,(R Z5723 u103 103),Z2413,Z2413⟩,⟨(R u64 Z3265 64),(R Z6784 u95 95),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z657,Z4416,(R Z7703 u95 95),Z657⟩,⟨Z1765,(R Z5251 u102 102),Z1765,Z1765⟩,⟨Z2610,Z5986,Z2610,Z2610⟩,⟨Z3534,Z6941,Z3534,Z3534⟩⟩,⟨⟨Z897,Z4681,Z897,Z897⟩,⟨Z2031,Z5392,Z2031,Z2031⟩,⟨(R u53 Z2763 53),Z6330,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3763,(R Z7098 u95 95),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3782,(R Z7112 u88 88),(R u1 Z8 1)⟩,⟨Z911,Z4688,Z911,Z911⟩,⟨(R u120 Z2076 120),Z5401,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u117 Z2786 117),Z6340,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4017 u78 78),Z7350,(R u68 Z172 68)⟩,⟨(R Z1126 u88 88),(R (R Z4857 u78 78) u103 103),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2259,(R Z5531 u102 102),Z2259,Z2259⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6658,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4265 u102 102),(R Z7537 u95 95),(R u65 Z430 65)⟩,⟨(R u96 Z1439 96),(R Z5131 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u79 Z2431 79),(R Z5730 u103 103),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6791,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z662,(R Z4482 u102 102),(R Z7737 u95 95),Z662⟩,⟨Z1790,(R Z5261 u103 103),Z1790,Z1790⟩,⟨Z2635,Z6002,Z2635,Z2635⟩,⟨Z3550,(R Z6950 u95 95),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7142 u95 95),(R u65 Z29 65)⟩,⟨(R Z967 u91 91),(R Z4754 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z2166 106),(R (R Z5425 u27 27) u91 91),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u120 Z2906 120) u128 128),Z6418,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z228,Z4122,(R Z7411 u88 88),Z228⟩,⟨(R Z1205 u56 56),(R Z4887 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2284 106),Z5565,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 Z3069 64),Z6721,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4312,(R Z7597 u95 95),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1499 u95 95),Z5165,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u64 Z2462 64),Z5797,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3384,(R Z6825 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z735 79),(R Z4520 u103 103),(R Z7788 u95 95),(R u79 Z735 79)⟩,⟨(R u4 Z1837 4),Z5297,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2691 u56 56),Z6092,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3606,Z6989,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,(R Z7234 u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4796 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2188 106),(R (R (R Z5461 u27 27) u91 91) u103 103),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2929 57),(R Z6474 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z309 79),Z4178,(R Z7455 u95 95),(R u79 Z309 79)⟩,⟨Z1309,Z5070,Z1309,Z1309⟩,⟨Z2344,(R Z5673 u102 102),Z2344,Z2344⟩,⟨(R Z3104 u128 128),Z6743,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4346 u27 27) u91 91),(R Z7644 u88 88),(R u4 Z566 4)⟩,⟨(R u96 Z1537 96),Z5200,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2491,Z5829,Z2491,Z2491⟩,⟨Z3430,Z6864,Z3430,Z3430⟩⟩,⟨⟨(R Z780 u15 15),Z4600,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u53 Z1879 53),(R (R Z5325 u27 27) u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z6206,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3677,(R Z7041 u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3986 u78 78),Z7303,(R u4 Z156 4)⟩,⟨Z1070,(R Z4819 u78 78),Z1070,Z1070⟩,⟨Z2224,(R (R Z5491 u27 27) u91 91),Z2224,Z2224⟩,⟨(R u121 Z2945 121),(R Z6582 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4222,(R Z7508 u88 88),(R u68 Z365 68)⟩,⟨Z1334,(R (R Z5095 u27 27) u91 91),Z1334,Z1334⟩,⟨(R u106 Z2380 106),(R Z5699 u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3206 u128 128),(R Z6770 u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z625 u15 15),Z4390,(R Z7674 u88 88),(R Z625 u15 15)⟩,⟨(R u65 Z1700 65),(R Z5223 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z5867,Z2576,Z2576⟩,⟨Z3493,Z6904,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z854 65),Z4638,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1949,(R Z5365 u103 103),Z1949,Z1949⟩,⟨(R u117 Z2747 117),Z6298,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3735,(R Z7070 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R Z7116 u88 88),(R u1 Z14 1)⟩,⟨Z916,Z4706,Z916,Z916⟩,⟨(R u57 Z2097 57),Z5407,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2818 53),Z6358,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4024 u78 78),(R Z7364 u95 95),(R u1 Z176 1)⟩,⟨Z1134,(R Z4871 u78 78),Z1134,Z1134⟩,⟨(R Z2265 u42 42),(R Z5540 u103 103),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3002 57),Z6678,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z446,Z4282,(R Z7568 u88 88),Z446⟩,⟨Z1461,(R Z5137 u102 102),Z1461,Z1461⟩,⟨Z2439,(R Z5741 u103 103),Z2439,Z2439⟩,⟨Z3341,Z6800,Z3341,Z3341⟩⟩,⟨⟨Z666,(R Z4488 u102 102),Z7763,Z666⟩,⟨Z1815,Z5277,Z1815,Z1815⟩,⟨Z2648,Z6016,Z2648,Z2648⟩,⟨Z3568,(R Z6962 u95 95),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,Z7167,(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z4761 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2175 106),(R (R Z5430 u27 27) u91 91),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z6434,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨Z249,(R (R Z4130 u27 27) u91 91),(R Z7424 u88 88),Z249⟩,⟨(R u57 Z1242 57),(R Z4892 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2299,Z5574,Z2299,Z2299⟩,⟨Z3076,Z6727,Z3076,Z3076⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4325 u27 27) u91 91) u103 103),(R Z7602 u95 95),(R u79 Z532 79)⟩,⟨Z1507,Z5171,Z1507,Z1507⟩,⟨(R u64 Z2468 64),Z5806,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3390,Z6835,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z742 79),(R Z4525 u103 103),Z7798,(R u79 Z742 79)⟩,⟨(R u68 Z1853 68),Z5305,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2697 120),Z6114,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3632,(R Z7003 u95 95),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R Z7259 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1018 u88 88),(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2198,(R (R Z5474 u27 27) u91 91),Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z6494,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,Z4185,Z7468,Z334⟩,⟨Z1314,(R Z5077 u103 103),Z1314,Z1314⟩,⟨Z2350,(R Z5680 u102 102),Z2350,Z2350⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6748,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4352 u27 27) u91 91),(R Z7648 u88 88),(R u68 Z581 68)⟩,⟨Z1568,Z5207,Z1568,Z1568⟩,⟨(R Z2503 u128 128),Z5837,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3452,Z6874,Z3452,Z3452⟩⟩,⟨⟨(R Z784 u32 32),Z4612,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5331,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2732 53),Z6222,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3683,Z7053,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z7323 u95 95),(R u68 Z160 68)⟩,⟨Z1088,(R (R (R Z4838 u78 78) u102 102) u103 103),Z1088,Z1088⟩,⟨Z2233,(R (R Z5498 u27 27) u91 91),Z2233,Z2233⟩,⟨(R u57 Z2951 57),Z6606,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4229,Z7516,(R u68 Z378 68)⟩,⟨Z1338,(R (R Z5100 u27 27) u91 91),Z1338,Z1338⟩,⟨Z2402,(R Z5706 u102 102),Z2402,Z2402⟩,⟨Z3211,Z6776,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z640 79),Z4397,Z7693,(R u79 Z640 79)⟩,⟨(R Z1734 u42 42),Z5228,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2585,Z5954,Z2585,Z2585⟩,⟨Z3503,(R Z6923 u95 95),Z3503,Z3503⟩⟩,⟨⟨Z879,Z4652,Z879,Z879⟩,⟨Z1986,(R Z5371 u103 103),Z1986,Z1986⟩,⟨(R u117 Z2752 117),Z6310,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3741,Z7076,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7128 u95 95),(R u65 Z21 65)⟩,⟨(R Z941 u27 27),Z4725,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5415,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2822 53),Z6370,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4032 u78 78),(R Z7368 u95 95),(R u65 Z202 65)⟩,⟨Z1174,(R Z4876 u78 78),Z1174,Z1174⟩,⟨(R u106 Z2269 106),Z5553,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3026 121),Z6702,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4289,(R Z7575 u88 88),(R Z464 u42 42)⟩,⟨Z1472,(R Z5145 u103 103),Z1472,Z1472⟩,⟨(R Z2448 u103 103),(R Z5750 u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3355,(R Z6809 u95 95),Z3355,Z3355⟩⟩,⟨⟨Z670,(R Z4502 u102 102),(R Z7772 u95 95),Z670⟩,⟨(R u4 Z1822 4),Z5284,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z6042,Z2661,Z2661⟩,⟨Z3585,(R Z6972 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3868,(R Z7193 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z4767 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2179 106),(R (R (R Z5447 u27 27) u91 91) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2918 57),(R Z6454 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4141 u102 102),(R Z7430 u88 88),(R (R Z276 u78 78) u102 102)⟩,⟨(R u121 Z1279 121),(R Z4897 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,Z5586,Z2319,Z2319⟩,⟨Z3092,Z6733,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4336 u27 27) u91 91),(R Z7633 u88 88),(R u4 Z551 4)⟩,⟨Z1517,Z5185,Z1517,Z1517⟩,⟨(R u64 Z2473 64),Z5815,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3417,Z6845,Z3417,Z3417⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4549 u103 103),Z7833,(R (R u79 Z752 79) u95 95)⟩,⟨(R u68 Z1860 68),Z5312,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2703 120),Z6154,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3642,(R Z7007 u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3891,Z7279,(R u4 Z148 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2215,(R (R Z5480 u27 27) u91 91),Z2215,Z2215⟩,⟨(R u121 Z2937 121),Z6538,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4194 u27 27) u91 91),Z7475,(R u4 Z341 4)⟩,⟨Z1319,Z5083,Z1319,Z1319⟩,⟨Z2357,(R Z5686 u102 102),Z2357,Z2357⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6759,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4362 u27 27) u91 91),(R (R Z7653 u88 88) u95 95),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5213 u27 27) u91 91),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2507,Z5845,Z2507,Z2507⟩,⟨Z3458,Z6886,Z3458,Z3458⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4618,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1935,Z5339,Z1935,Z1935⟩,⟨(R u117 Z2738 117),(R Z6246 u88 88),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3719,Z7058,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3996 u78 78),(R Z7332 u88 88),(R u68 Z164 68)⟩,⟨Z1098,(R (R Z4846 u78 78) u102 102),Z1098,Z1098⟩,⟨Z2239,(R (R Z5507 u27 27) u91 91),Z2239,Z2239⟩,⟨(R u121 Z2974 121),Z6622,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4242,Z7527,(R u1 Z398 1)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5106,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2407,(R Z5719 u103 103),Z2407,Z2407⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6781 u88 88),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z654,Z4410,(R Z7700 u95 95),Z654⟩,⟨(R u106 Z1746 106),Z5234,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2602,Z5970,Z2602,Z2602⟩,⟨Z3530,Z6933,Z3530,Z3530⟩⟩,⟨⟨Z890,Z4670,Z890,Z890⟩,⟨Z2002,Z5388,Z2002,Z2002⟩,⟨(R u53 Z2760 53),Z6318,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3758,Z7080,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R Z7138 u95 95),(R u65 Z25 65)⟩,⟨Z950,Z4732,Z950,Z950⟩,⟨(R u121 Z2126 121),(R (R (R Z5420 u27 27) u91 91) u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2843 117),Z6386,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4041 u78 78),Z7398,(R u65 Z212 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4881 u78 78),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2274,Z5559,Z2274,Z2274⟩,⟨(R u121 Z3037 121),Z6716,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4305,Z7586,(R Z487 u78 78)⟩,⟨(R Z1495 u95 95),Z5158,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2458,Z5790,Z2458,Z2458⟩,⟨Z3375,(R Z6819 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z677,(R Z4509 u102 102),(R Z7780 u95 95),Z677⟩,⟨(R u4 Z1831 4),Z5289,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R Z6068 u95 95),Z2666,Z2666⟩,⟨Z3593,(R Z6979 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3876,(R Z7206 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R Z4791 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2184 106),(R (R (R Z5453 u27 27) u91 91) u102 102),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2925 57),(R Z6462 u88 88),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z281,Z4162,Z7449,Z281⟩,⟨Z1299,(R (R Z5058 u27 27) u91 91),Z1299,Z1299⟩,⟨Z2323,(R (R Z5660 u102 102) u103 103),Z2323,Z2323⟩,⟨(R Z3099 u128 128),Z6737,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4341 u27 27) u91 91),(R Z7639 u88 88),(R u4 Z560 4)⟩,⟨(R u96 Z1527 96),Z5192,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2482,Z5822,Z2482,Z2482⟩,⟨Z3424,(R Z6852 u95 95),Z3424,Z3424⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4592,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1865,(R (R Z5318 u27 27) u91 91),Z1865,Z1865⟩,⟨(R u120 Z2710 120),(R Z6186 u88 88),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3671,Z7023,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3970,Z7297,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2220,(R (R Z5486 u27 27) u91 91),Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z6561,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4200,(R Z7501 u88 88),(R u4 Z351 4)⟩,⟨Z1326,(R (R Z5088 u27 27) u91 91),Z1326,Z1326⟩,⟨Z2364,(R Z5693 u102 102),Z2364,Z2364⟩,⟨Z3183,Z6766,Z3183,Z3183⟩⟩,⟨⟨Z599,(R Z4373 u102 102),(R (R Z7657 u88 88) u95 95),Z599⟩,⟨(R u1 Z1663 1),(R (R Z5217 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5860,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,Z6896,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z840 65),Z4622,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1945,(R Z5358 u102 102),Z1945,Z1945⟩,⟨(R u117 Z2742 117),Z6278,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3729,Z7064,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4005 u78 78) u103 103),(R Z7339 u88 88),(R u68 Z168 68)⟩,⟨Z1119,(R (R Z4851 u78 78) u103 103),Z1119,Z1119⟩,⟨Z2247,(R Z5525 u102 102),Z2247,Z2247⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6642,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4252,(R Z7533 u95 95),(R u65 Z422 65)⟩,⟨(R u96 Z1431 96),Z5113,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2415,(R Z5724 u103 103),Z2415,Z2415⟩,⟨(R u64 Z3267 64),Z6787,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z658,Z4417,Z7719,Z658⟩,⟨Z1770,(R Z5256 u102 102),Z1770,Z1770⟩,⟨Z2611,Z5990,Z2611,Z2611⟩,⟨Z3545,Z6942,Z3545,Z3545⟩⟩,⟨⟨Z901,Z4682,Z901,Z901⟩,⟨Z2032,Z5394,Z2032,Z2032⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6332,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3775,Z7103,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R Z7113 u88 88),(R u1 Z9 1)⟩,⟨Z913,Z4689,Z913,Z913⟩,⟨(R (R Z2078 u102 102) u103 103),Z5402,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u117 Z2788 117),Z6342,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4018 u78 78),(R Z7353 u95 95),(R u68 Z173 68)⟩,⟨Z1127,(R (R Z4858 u78 78) u103 103),Z1127,Z1127⟩,⟨Z2261,(R Z5535 u103 103),Z2261,Z2261⟩,⟨Z2999,Z6662,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),(R Z4266 u102 102),Z7540,(R u65 Z431 65)⟩,⟨(R Z1444 u91 91),(R Z5133 u102 102),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2433,(R Z5731 u103 103),Z2433,Z2433⟩,⟨Z3323,Z6796,Z3323,Z3323⟩⟩,⟨⟨Z663,(R Z4484 u102 102),(R Z7738 u95 95),Z663⟩,⟨Z1799,(R Z5265 u103 103),Z1799,Z1799⟩,⟨Z2639,Z6006,Z2639,Z2639⟩,⟨Z3563,Z6952,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R Z7143 u95 95),(R u65 Z30 65)⟩,⟨(R Z968 u91 91),(R (R Z4757 u78 78) u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 Z2167 106),(R (R Z5426 u27 27) u91 91),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6424,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨Z236,Z4125,(R Z7414 u95 95),Z236⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4888 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2287,Z5566,Z2287,Z2287⟩,⟨(R u64 Z3070 64),(R Z6722 u95 95),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4314 u27 27) u91 91),(R Z7599 u95 95),(R u79 Z520 79)⟩,⟨Z1500,Z5167,Z1500,Z1500⟩,⟨Z2463,Z5800,Z2463,Z2463⟩,⟨Z3385,(R Z6826 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z736 79),(R Z4521 u103 103),(R Z7789 u95 95),(R u79 Z736 79)⟩,⟨(R u4 Z1838 4),Z5300,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2692 u56 56),Z6094,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3613,(R Z6992 u95 95),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,(R Z7239 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4797 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2189,(R (R (R Z5462 u27 27) u91 91) u103 103),Z2189,Z2189⟩,⟨(R u121 Z2930 121),(R Z6476 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z315 79),Z4181,(R Z7456 u95 95),(R u79 Z315 79)⟩,⟨Z1310,Z5072,Z1310,Z1310⟩,⟨Z2346,(R Z5677 u102 102),Z2346,Z2346⟩,⟨Z3105,Z6744,Z3105,Z3105⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4348 u27 27) u91 91),(R Z7645 u88 88),(R u68 Z574 68)⟩,⟨(R u96 Z1539 96),Z5201,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2493,Z5831,Z2493,Z2493⟩,⟨Z3441,Z6865,Z3441,Z3441⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4604,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u53 Z1885 53),(R (R Z5326 u27 27) u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z6208,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3679,(R Z7044 u95 95),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3987 u78 78),Z7304,(R u4 Z157 4)⟩,⟨Z1076,(R Z4823 u78 78),Z1076,Z1076⟩,⟨Z2225,(R (R Z5492 u27 27) u91 91),Z2225,Z2225⟩,⟨Z2946,(R Z6584 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z367 68),Z4224,(R Z7509 u88 88),(R u68 Z367 68)⟩,⟨Z1335,(R (R Z5096 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u106 Z2386 106),(R Z5700 u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3207 u128 128),Z6773,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u79 Z637 79),Z4393,(R Z7675 u88 88),(R u79 Z637 79)⟩,⟨Z1706,(R Z5224 u103 103),Z1706,Z1706⟩,⟨Z2581,Z5868,Z2581,Z2581⟩,⟨Z3495,Z6910,Z3495,Z3495⟩⟩,⟨⟨Z859,Z4644,Z859,Z859⟩,⟨Z1950,(R Z5367 u103 103),Z1950,Z1950⟩,⟨(R u117 Z2748 117),(R Z6302 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3737,Z7071,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7119 u95 95),(R u1 Z15 1)⟩,⟨Z917,Z4721,Z917,Z917⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5409,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2819 53),Z6362,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4025 u78 78),(R Z7365 u95 95),(R u1 Z180 1)⟩,⟨Z1135,(R Z4873 u78 78),Z1135,Z1135⟩,⟨(R Z2266 u42 42),(R Z5541 u103 103),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3010 57),Z6682,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z452,Z4284,(R Z7572 u88 88),Z452⟩,⟨Z1469,(R Z5139 u103 103),Z1469,Z1469⟩,⟨(R u79 Z2440 79),(R Z5742 u103 103),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3351,Z6801,Z3351,Z3351⟩⟩,⟨⟨Z667,(R Z4489 u102 102),Z7764,Z667⟩,⟨(R Z1816 u103 103),Z5278,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2649,Z6018,Z2649,Z2649⟩,⟨Z3570,Z6966,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7184,(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z4763 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2176 106),(R (R (R (R Z5443 u27 27) u91 91) u102 102) u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z6440,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨Z250,(R (R Z4132 u27 27) u91 91),(R (R Z7425 u88 88) u95 95),Z250⟩,⟨(R u121 Z1268 121),(R Z4893 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2302,Z5576,Z2302,Z2302⟩,⟨Z3086,Z6728,Z3086,Z3086⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4328 u27 27) u91 91) u103 103),(R Z7603 u95 95),(R Z543 u91 91)⟩,⟨Z1508,Z5176,Z1508,Z1508⟩,⟨(R u64 Z2470 64),Z5809,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3412,Z6836,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),(R Z4541 u103 103),Z7810,(R u79 Z744 79)⟩,⟨(R u68 Z1854 68),Z5306,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2698 120),Z6126,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3633,(R Z7004 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R Z7260 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103),Z1023,Z1023⟩,⟨Z2207,(R (R Z5476 u27 27) u91 91),Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z6502,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4186,Z7469,(R u4 Z335 4)⟩,⟨Z1315,Z5079,Z1315,Z1315⟩,⟨Z2351,(R Z5681 u102 102),Z2351,Z2351⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6749,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4358 u27 27) u91 91),(R Z7649 u88 88),(R u68 Z583 68)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R Z5208 u27 27) u91 91),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R Z2504 u128 128),Z5838,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3454,Z6875,Z3454,Z3454⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4613,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1929,Z5332,Z1929,Z1929⟩,⟨(R u53 Z2735 53),Z6224,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3684,Z7055,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z3992 u27 27) u78 78) u91 91),Z7328,(R u68 Z161 68)⟩,⟨Z1090,(R (R Z4841 u78 78) u102 102),Z1090,Z1090⟩,⟨Z2236,(R (R Z5501 u27 27) u91 91),Z2236,Z2236⟩,⟨(R u57 Z2953 57),Z6610,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,Z4230,Z7518,Z387⟩,⟨Z1339,(R (R Z5101 u27 27) u91 91),Z1339,Z1339⟩,⟨Z2403,(R Z5707 u102 102),Z2403,Z2403⟩,⟨(R u64 Z3221 64),Z6777,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u79 Z641 79),Z4398,(R Z7697 u95 95),(R u79 Z641 79)⟩,⟨(R Z1736 u42 42),Z5229,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2598,Z5958,Z2598,Z2598⟩,⟨Z3505,Z6928,Z3505,Z3505⟩⟩,⟨⟨Z882,Z4665,Z882,Z882⟩,⟨Z1995,(R Z5372 u103 103),Z1995,Z1995⟩,⟨Z2753,Z6312,Z2753,Z2753⟩,⟨Z3746,Z7077,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,Z7133,(R u65 Z22 65)⟩,⟨(R Z942 u27 27),Z4726,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u121 Z2121 121),Z5416,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6378,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4037 u78 78),Z7385,(R u65 Z206 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4877 u78 78),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u106 Z2270 106),Z5556,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3027 121),Z6713,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4290,(R Z7576 u88 88),(R Z466 u42 42)⟩,⟨Z1473,(R Z5146 u103 103),Z1473,Z1473⟩,⟨Z2454,(R Z5751 u103 103),Z2454,Z2454⟩,⟨Z3357,Z6813,Z3357,Z3357⟩⟩,⟨⟨Z672,(R Z4505 u102 102),(R Z7773 u95 95),Z672⟩,⟨(R u4 Z1825 4),Z5285,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,Z6052,Z2662,Z2662⟩,⟨Z3586,(R (R Z6973 u88 88) u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3873,Z7197,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2180 106),(R (R (R Z5449 u27 27) u91 91) u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2920 57),(R Z6456 u88 88),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z277 u102 102),Z4157,(R Z7431 u88 88),(R Z277 u102 102)⟩,⟨(R u121 Z1280 121),(R Z4901 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,(R (R Z5654 u102 102) u103 103),Z2320,Z2320⟩,⟨Z3093,Z6734,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4337 u27 27) u91 91),(R (R Z7634 u88 88) u95 95),(R u4 Z554 4)⟩,⟨Z1518,Z5186,Z1518,Z1518⟩,⟨(R u64 Z2474 64),Z5816,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3418,(R Z6848 u95 95),Z3418,Z3418⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4550 u103 103),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u68 Z1862 68),(R (R Z5313 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2704 120),Z6158,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3645,Z7009,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z3914 u27 27) u91 91),Z7287,(R u4 Z149 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2216,(R (R Z5481 u27 27) u91 91),Z2216,Z2216⟩,⟨(R u121 Z2938 121),Z6546,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4196 u27 27) u91 91),Z7479,(R u4 Z345 4)⟩,⟨Z1320,Z5085,Z1320,Z1320⟩,⟨Z2358,(R Z5687 u102 102),Z2358,Z2358⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6760,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4364 u27 27) u91 91),(R (R Z7654 u88 88) u95 95),(R u68 Z590 68)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R Z5214 u27 27) u91 91),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5852,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3469,Z6888,Z3469,Z3469⟩⟩,⟨⟨(R u96 Z803 96),Z4619,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1937,(R (R Z5352 u102 102) u103 103),Z1937,Z1937⟩,⟨(R u117 Z2739 117),Z6254,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3725,(R Z7059 u95 95),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4001 u78 78) u102 102),(R Z7333 u88 88),(R u68 Z165 68)⟩,⟨Z1099,(R (R Z4847 u78 78) u102 102),Z1099,Z1099⟩,⟨Z2240,(R (R Z5508 u27 27) u91 91),Z2240,Z2240⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6634,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,Z7528,(R u65 Z415 65)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5107,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2409,(R Z5720 u103 103),Z2409,Z2409⟩,⟨(R (R Z3261 u95 95) u128 128),Z6782,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z655,Z4413,(R Z7701 u95 95),Z655⟩,⟨(R u106 Z1752 106),(R Z5249 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2607,Z5972,Z2607,Z2607⟩,⟨Z3531,(R Z6934 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z892,Z4672,Z892,Z892⟩,⟨Z2003,Z5389,Z2003,Z2003⟩,⟨(R u53 Z2761 53),Z6322,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3759,(R Z7083 u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3808,(R Z7139 u95 95),(R u65 Z26 65)⟩,⟨Z956,(R Z4751 u78 78),Z956,Z956⟩,⟨(R u121 Z2128 121),(R (R Z5422 u27 27) u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2845 117),Z6390,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4044 u78 78),(R Z7399 u88 88),(R u65 Z218 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4882 u78 78),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u106 Z2279 106),Z5560,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3039 121),Z6717,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4308,(R Z7588 u95 95),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1496 u95 95),Z5162,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2459,Z5793,Z2459,Z2459⟩,⟨Z3376,(R (R Z6820 u88 88) u95 95),Z3376,Z3376⟩⟩,⟨⟨Z678,(R Z4510 u102 102),(R Z7782 u95 95),Z678⟩,⟨(R u4 Z1833 4),Z5291,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2668,Z6070,Z2668,Z2668⟩,⟨Z3594,(R Z6983 u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3877,Z7223,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R Z4792 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2185 106),(R (R (R Z5455 u27 27) u91 91) u103 103),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2926 57),(R Z6466 u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4165,Z7450,(R Z302 u15 15)⟩,⟨Z1300,Z5059,Z1300,Z1300⟩,⟨Z2325,(R (R Z5661 u102 102) u103 103),Z2325,Z2325⟩,⟨(R Z3100 u128 128),Z6738,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4342 u27 27) u91 91),(R Z7640 u88 88),(R u4 Z561 4)⟩,⟨(R u96 Z1528 96),(R (R Z5193 u27 27) u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2484,Z5823,Z2484,Z2484⟩,⟨Z3425,(R Z6853 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z758,Z4594,Z758,Z758⟩,⟨Z1871,(R (R Z5319 u27 27) u91 91),Z1871,Z1871⟩,⟨Z2716,(R Z6188 u88 88),Z2716,Z2716⟩,⟨Z3672,Z7027,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3977 u78 78),(R Z7298 u95 95),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2221,(R (R Z5487 u27 27) u91 91),Z2221,Z2221⟩,⟨(R u121 Z2942 121),(R Z6570 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4206 u102 102),(R Z7502 u88 88),(R u4 Z352 4)⟩,⟨Z1328,(R (R (R Z5090 u27 27) u91 91) u102 102),Z1328,Z1328⟩,⟨Z2368,(R Z5695 u102 102),Z2368,Z2368⟩,⟨Z3203,(R Z6767 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z605,(R Z4374 u102 102),(R (R Z7658 u88 88) u95 95),Z605⟩,⟨Z1680,(R (R Z5219 u27 27) u91 91),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5861,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3473,Z6897,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z845 65),Z4624,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1946,(R Z5360 u102 102),Z1946,Z1946⟩,⟨(R u117 Z2743 117),Z6282,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3730,Z7065,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4008 u78 78) u103 103),(R Z7340 u88 88),(R u68 Z169 68)⟩,⟨Z1121,(R (R Z4852 u78 78) u103 103),Z1121,Z1121⟩,⟨Z2248,(R Z5526 u102 102),Z2248,Z2248⟩,⟨(R u121 Z2979 121),Z6644,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4254 u27 27) u91 91),(R Z7534 u95 95),(R u65 Z424 65)⟩,⟨(R u96 Z1432 96),Z5114,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2418,(R Z5725 u103 103),Z2418,Z2418⟩,⟨(R u64 Z3270 64),Z6788,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z659,Z4418,Z7727,Z659⟩,⟨Z1782,(R Z5257 u102 102),Z1782,Z1782⟩,⟨Z2613,Z5992,Z2613,Z2613⟩,⟨Z3546,Z6944,Z3546,Z3546⟩⟩,⟨⟨Z903,Z4683,Z903,Z903⟩,⟨Z2052,Z5395,Z2052,Z2052⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6334,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3776,(R Z7107 u88 88),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28699 ok28699)
