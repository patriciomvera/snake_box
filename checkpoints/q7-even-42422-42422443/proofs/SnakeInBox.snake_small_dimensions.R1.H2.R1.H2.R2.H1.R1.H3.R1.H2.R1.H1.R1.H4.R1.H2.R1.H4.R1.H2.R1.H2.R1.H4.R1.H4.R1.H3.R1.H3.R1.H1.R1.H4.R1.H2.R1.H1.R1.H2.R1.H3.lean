import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s38506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473717) (lf 6789068429939049660430) (lf 90117)) (node (lf 1319057) (lf 1035945571099918422) (lf 1044956073788506192) (lf 1319057)) (node (lf 12416589985) (lf 95665028595758) (lf 12416589985) (lf 12416589985)) (node (lf 193520556703776) (lf 125352782266468) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1253521) (lf 3318163) (lf 6936768486617095995412) (lf 1253521)) (node (lf 1400875) (lf 810743593928343580) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 7600977394952135344186) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 1022431474689376278) (lf 893003) (lf 893003))) (node (node (lf 9731956877) (lf 113258623778844) (lf 990910675612794906) (lf 9731956877)) (node (lf 1071953480082833550) (lf 1026938369496236060) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 113813078204559) (lf 963882476886474828) (lf 113813078204559) (lf 113813078204559)) (node (lf 679987) (lf 1022424879901212728) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 98964972666932) (lf 8560118003799113007142) (lf 10268893333)) (node (lf 12416508055) (lf 963864885774172204) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 126450683084884) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 6789068428839538032652) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335429) (lf 3277117) (lf 7674638246268285353998) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 125351037239303) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 7896125296833490157620) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 1022424876948422668) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403029131) (lf 3457383) (lf 8560136008302017871892) (lf 10403029131)) (node (lf 26941055131661) (lf 98961684070428) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521035) (lf 927843785873408058) (lf 6107521035) (lf 6107521035)) (node (lf 1958091) (lf 124809469181978) (lf 1958091) (lf 1958091))) (node (node (lf 10403094675) (lf 126450682527749) (lf 7969822190140798730272) (lf 10403094675)) (node (lf 11879686313) (lf 125351842578460) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412305) (lf 1026932872743518284) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131061) (lf 124809335242812) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738707987) (lf 98965107228724) (lf 990906279042613296) (lf 50031738707987)) (node (lf 1405189058262892568) (lf 1026915281496997932) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 48934106603545) (lf 8486484176279750525014) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178773) (lf 7674539165976971395084) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3342663) (lf 1044956069359321102) (lf 565253)) (node (lf 10847144904496058220550) (lf 125351842578439) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 98962489638964) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 1022420479036063758) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835723) (lf 3539313) (lf 8560009908611962896406) (lf 112711552835723)) (node (lf 130304007577765) (lf 102262098051100) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 981886979791339578) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941709) (lf 1022408385884373028) (lf 1941709) (lf 1941709))) (node (node (lf 83418980732527781374738436) (lf 837764097616855084) (lf 990906277968871456) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 7527109346167288709164) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 8412679181188222074958) (lf 5839167571) (lf 5839167571)) (node (lf 2023639) (lf 124809335324742) (lf 2023639) (lf 2023639))) (node (node (lf 18143888187405) (lf 1035940071326973957) (lf 122058407657532) (lf 18143888187405)) (node (lf 103916399648923) (lf 7600896323561772761134) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564376776) (lf 117655798153302) (lf 14564376776) (lf 14564376776)) (node (lf 3490077) (lf 7969732107153134878732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335877) (lf 3539285) (lf 6789122476433113088020) (lf 335877)) (node (lf 3288670245) (lf 8926511224) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 981883683269722164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 1022424877485293588) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11745222795) (lf 3416479) (lf 999887088541499418) (lf 11745222795)) (node (lf 34637770711055) (lf 113256140750876) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 102262635364410) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 1022425978204897318) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429659287) (lf 810743599364210734) (lf 7674692301558441803812) (lf 14429659287)) (node (lf 99517816152213) (lf 7896134299634698403884) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544182333624451366932) (lf 113258154295374) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1810621) (lf 15235530972) (lf 1810621) (lf 1810621))) (node (node (lf 14966546575) (lf 119855693643860) (lf 14899970110) (lf 14966546575)) (node (lf 1548475) (lf 95663954755630) (lf 1548475) (lf 1548475)) (node (lf 122610245001371) (lf 119855224127578) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 8560136003903971360780) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3227961) (lf 6124994650483552600078) (lf 155655)) (node (lf 11208532131) (lf 117656804851798) (lf 11208532131) (lf 11208532131)) (node (lf 103366442483872) (lf 95665968250926) (lf 103366442483872) (lf 103366442483872)) (node (lf 811043) (lf 8456700016) (lf 811043) (lf 811043))) (node (node (lf 1646745) (lf 3473761) (lf 828743699457835028) (lf 1646745)) (node (lf 11745468587) (lf 95663149137948) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 918836585008037946) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 1044959918186889238) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 9060384796) (lf 6493992592248802672672) (lf 10805715085)) (node (lf 62125695688749) (lf 117656200593436) (lf 62125695688749) (lf 62125695688749)) (node (lf 131406606491791) (lf 963882478497087564) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007251) (lf 120958627897400) (lf 2007251) (lf 2007251))) (node (node (lf 10805780629) (lf 98965106982964) (lf 7969822198936891752496) (lf 10805780629)) (node (lf 16577257623) (lf 8412697176895033917484) (lf 16577257623) (lf 16577257623)) (node (lf 118211661586583) (lf 1035953265466703956) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 7305577262904345001996) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3547567) (lf 7969822180245194080270) (lf 1335431)) (node (lf 125906229436579) (lf 7516979205) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 918833287546896436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 124809334849548) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476787339) (lf 3391851) (lf 990900779605344276) (lf 11476787339)) (node (lf 33538393350157) (lf 1026919677798285340) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 102261024522298) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 1022413883174158368) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 8926396444) (lf 7674692299359418548256) (lf 12013723795)) (node (lf 3959857203) (lf 126451891093532) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 1035940072535146572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 1044959920737026108) (lf 2007269) (lf 2007269))) (node (node (lf 14698111123) (lf 102263507648570) (lf 7674692312553558081592) (lf 14698111123)) (node (lf 1515701) (lf 94566053969964) (lf 1515701) (lf 1515701)) (node (lf 66526426882121) (lf 1026938369496318038) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293461) (lf 6493974566855176880140) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3457357) (lf 7969669061156398088212) (lf 1613957)) (node (lf 11745435815) (lf 126451354222597) (lf 11745435815) (lf 11745435815)) (node (lf 98531217785703672605851654) (lf 98964502904884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 1022435872199081998) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3473779) (lf 7674692293861860409366) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 112155823800348) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 981886981804605498) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211047) (lf 1022420480512458788) (lf 7584211047) (lf 7584211047))) (node (node (lf 83572884127876) (lf 963864887183458348) (lf 122060555943968) (lf 83572884127876)) (node (lf 31339638579221) (lf 8043618180232095678508) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698602707) (lf 963883578411368526) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543863466164312) (lf 120960238510160) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478020867438799962132) (lf 112158239719429) (lf 990906279847919676) (lf 10478020867438799962132)) (node (lf 103366643761306) (lf 8412553062806469427246) (lf 103366643761306) (lf 103366643761306)) (node (lf 119311374549144) (lf 1035947767908532314) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244321) (lf 7674638245168773726220) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335897) (lf 3473751) (lf 7969714097152671875092) (lf 335897)) (node (lf 7046832169) (lf 837764092583575580) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 98964100350004) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 120956211978260) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 6936768489915630878746) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 113257751363612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920481182758551622) (lf 7896134317226884448332) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510992464) (lf 1044959919260631078) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1761431) (lf 95666572099630) (lf 7969876235535350530084) (lf 1761431)) (node (lf 134702591025317) (lf 927836089694666796) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063486509076) (lf 1026938369496236116) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14093884496544902529086) (lf 5903597691702104670220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122056529363086) (lf 126450682986501) (lf 990906280384790596) (lf 122056529363086)) (node (lf 12685058221) (lf 8043744282121173909550) (lf 12685058221) (lf 12685058221)) (node (lf 990912328639266970) (lf 125352782102624) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440941) (lf 7969876222341210996748) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 6493974567954688507918) (lf 286731)) (node (lf 8338730055520019054755) (lf 1026940570734198874) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 837768492375031860) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1022401787203895308) (lf 1859747) (lf 1859747))) (node (node (lf 1006739467) (lf 3391845) (lf 8560117993903508357140) (lf 1006739467)) (node (lf 11745452195) (lf 1026916379263352860) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 918836587021303866) (lf 15638143177) (lf 15638143177)) (node (lf 1007691) (lf 1022418280818081818) (lf 1007691) (lf 1007691))) (node (node (lf 14027071633) (lf 6442680325) (lf 990883188224344096) (lf 14027071633)) (node (lf 62125695672337) (lf 119854821228572) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297806) (lf 981896876469731404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023603) (lf 882808887701962812) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 98963563118597) (lf 7305757426680649449520) (lf 14563942553)) (node (lf 1107986675349635222) (lf 1026915279752134700) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8191327264458147414166) (lf 126451354222676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 999880490532110348) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3260741) (lf 122055320649742) (lf 1335443)) (node (lf 6641602578041397330052) (lf 8053850119) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342723) (lf 7896134304032744914996) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074083391570215076) (lf 1022399588314824718) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3539307) (lf 990910675210141716) (lf 1155085)) (node (lf 90673421184014633310388236) (lf 98964502642716) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504387) (lf 102262635135034) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 1022424878290599968) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 8926461980) (lf 8560136014899087638560) (lf 7748434236364146507923)) (node (lf 1482931) (lf 8456699932) (lf 1482931) (lf 1482931)) (node (lf 114912858316945) (lf 963883575726997582) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523817079) (lf 1022425980218163268) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073868939) (lf 1035930177802911802) (lf 990906279579484216) (lf 120409073868939)) (node (lf 12416622745) (lf 7600869301964008489006) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865737) (lf 117656200675414) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 7674566187574735667212) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3457359) (lf 6051225691885624573972) (lf 581639)) (node (lf 15503515811) (lf 126452763656294) (lf 15503515811) (lf 15503515811)) (node (lf 118210990497987) (lf 8486466143189543338036) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076843046387410583718) (lf 1022401787740766228) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 43433863553039) (lf 3375481) (lf 936831191234363414) (lf 43433863553039)) (node (lf 8707709976289488486540) (lf 1026932871938015260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301325) (lf 102262635233338) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 1022435873675477028) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 1026915281966759980) (lf 7969786163542802956324) (lf 1237015)) (node (lf 33538930286613) (lf 837764096744439852) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 981897976518230094) (lf 14698569875) (lf 14698569875)) (node (lf 13872496542763149099064) (lf 1044959922079203408) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805797015) (lf 112158642372615) (lf 8560262131081817030716) (lf 10805797015)) (node (lf 33539064504365) (lf 837765196658720814) (lf 33539064504365) (lf 33539064504365)) (node (lf 1558312547387064346) (lf 8486529214475047567450) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3195173) (lf 8560081960708442816524) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3277145) (lf 6493992585651732906004) (lf 1187975)) (node (lf 12416524455) (lf 963864884028997660) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1026919679140855860) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659625) (lf 1022401787874983958) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473615) (lf 8926167047) (lf 990895282449776666) (lf 3288473615)) (node (lf 131403519221927) (lf 6443139100) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 963882476215369804) (lf 114912858300559) (lf 114912858300559)) (node (lf 958563) (lf 846773495223779376) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 95665565057029) (lf 999917875538624548) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 1026915279752036396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788998) (lf 117656200593492) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195139) (lf 7674485122781442850828) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777241) (lf 8926462036) (lf 122060556238916) (lf 53328528777241)) (node (lf 69823216705583) (lf 963865985285799982) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245099727) (lf 8053981280) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457327) (lf 990906276626694156) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 6936714440123032567822) (lf 548899)) (node (lf 55528894308389) (lf 119854284357639) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 837768494790950964) (lf 14161633475) (lf 14161633475)) (node (lf 64328208785445) (lf 1022413881831981068) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1812062219) (lf 3539301) (lf 7674692292762348781588) (lf 1812062219)) (node (lf 12550758539) (lf 95665967710236) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 927843784262795322) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 1022425977399590938) (lf 1941731) (lf 1941731))) (node (node (lf 1543675923) (lf 125351036682245) (lf 7674638256163890004000) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 7516979228) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412365) (lf 112157703012428) (lf 53331750412365) (lf 53331750412365)) (node (lf 1108019663920054450) (lf 1022431477239513148) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 32437539397651) (lf 98964972961844) (lf 999902483180912688) (lf 32437539397651)) (node (lf 66524279119913) (lf 94566456492076) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 8456634452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 7969669056758351577100) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3211591) (lf 990906276760911886) (lf 1089541)) (node (lf 8412526040113757855876) (lf 1035953265466703877) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 927840487338524724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 1022408384407977998) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 6051252714582900473878) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 963872580610506780) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 8486466146488078221370) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1022435873407041568) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190542357) (lf 8455946247) (lf 7674737335355692335136) (lf 46731190542357)) (node (lf 1532083) (lf 810742497369554988) (lf 1532083) (lf 1532083)) (node (lf 114912791199888) (lf 113257751412814) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523800663) (lf 124809469526084) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537319477275) (lf 102262098051079) (lf 1044956072177893432) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 810743596881182766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103971162662587912732344344) (lf 1026938371241181270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195163) (lf 8560009903114404757516) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1630343) (lf 3391829) (lf 7969687075554907602964) (lf 1630343)) (node (lf 2751782949) (lf 8456634373) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 981883681256456244) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 1022413882368851988) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593105863934074886) (lf 3473785) (lf 6936696432321592819738) (lf 9961593105863934074886)) (node (lf 26941189349391) (lf 112158642372636) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 1026922978078392378) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1022413883576811558) (lf 8523735087) (lf 8523735087))) (node (node (lf 1252047976952643590) (lf 94567060602924) (lf 7674674287159932289060) (lf 1252047976952643590)) (node (lf 93091568025198314593337380) (lf 7896125292435443646508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 1026933972792016974) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007261) (lf 122060287008856) (lf 2007261) (lf 2007261))) (node (node (lf 14966595735) (lf 113258624057422) (lf 120960238354494) (lf 14966595735)) (node (lf 11658617006051033448476) (lf 918829989548884014) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 122610379350219) (lf 1035947768579670106) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 7674692288364302270476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3440987) (lf 7674584206371291693076) (lf 1187973)) (node (lf 15637749925) (lf 1035922479140667420) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 1035926878798266420) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 846759199962005526) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957261) (lf 98964972404764) (lf 7969930273233320935450) (lf 5435957261)) (node (lf 792729753094504590) (lf 8053751836) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 131406606508239) (lf 112157702914124) (lf 131406606508239) (lf 131406606508239)) (node (lf 974931) (lf 124809335144496) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 918833288956182580) (lf 6936768496512700645414) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 8043744281021662281772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 119854284357716) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 5682263784414951669772) (lf 3514795) (lf 3514795))) (node (node (lf 1297089471455658008) (lf 117654187327493) (lf 990910679236673616) (lf 1297089471455658008)) (node (lf 1548473) (lf 981880383795314734) (lf 1548473) (lf 1548473)) (node (lf 122610177982670) (lf 1035953266674679908) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260721) (lf 122060555780108) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 6936642382528994508814) (lf 155653)) (node (lf 1335331) (lf 117656670568534) (lf 122060556402776) (lf 1335331)) (node (lf 1515697) (lf 95665565466670) (lf 1515697) (lf 1515697)) (node (lf 827491) (lf 126451891175526) (lf 827491) (lf 827491))) (node (node (lf 1384593) (lf 3375457) (lf 7969786154746709934100) (lf 1384593)) (node (lf 3154485291) (lf 837765192095219740) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 918836584202731578) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 1022435872735952918) (lf 892971) (lf 892971))) (node (node (lf 10805715087) (lf 113258757996572) (lf 999917874867535898) (lf 10805715087)) (node (lf 1071952929991475342) (lf 1035945568885194780) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609439694991) (lf 8412679180088710447180) (lf 122609439694991) (lf 122609439694991)) (node (lf 111830139851395718072385586) (lf 1022425979412856888) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 963869285364187188) (lf 120957419634726) (lf 10805780631)) (node (lf 16577405095) (lf 963864886311043116) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415255) (lf 7516979284) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 6936642381429482881036) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597573) (lf 3309885) (lf 990888684574605326) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 125353386082400) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55530505183301) (lf 8043699249423435006004) (lf 55530505183301) (lf 55530505183301)) (node (lf 134705812644037) (lf 1022425976460066828) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476770955) (lf 3309929) (lf 972858889278570516) (lf 11476770955)) (node (lf 24741897609229) (lf 963869282075574300) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 927843786276061242) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 1044959918455324698) (lf 1958059) (lf 1958059))) (node (node (lf 12013707411) (lf 126450682527751) (lf 990893083829141536) (lf 12013707411)) (node (lf 11879686289) (lf 125352379449372) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 1026932873280389196) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852564565) (lf 122058407960636) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738707979) (lf 102263507550266) (lf 990910677089189936) (lf 50031738707979)) (node (lf 11511308765289616048152) (lf 1035922479812231212) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348809) (lf 981902374027870294) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195157) (lf 7969687071156861091852) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3375437) (lf 5903633724897170210836) (lf 1155205)) (node (lf 10847144907794660253702) (lf 125353252028516) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 47834058006599) (lf 1026919677798547508) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 1022424877082640398) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552868493) (lf 3359091) (lf 6936768487716607623190) (lf 112711552868493)) (node (lf 103915728511117) (lf 102262634922012) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531337228) (lf 8486484160886587736122) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941677) (lf 1022413883442593828) (lf 1941677) (lf 1941677))) (node (node (lf 83418980840614172431630340) (lf 918828890909671468) (lf 8560226086891635212320) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 7600896322462261133356) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 8486466157483194499150) (lf 6107603027) (lf 6107603027)) (node (lf 66528440295481) (lf 124809469542470) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 33537319477269) (lf 1035940073407561804) (lf 7969876248729490063420) (lf 33537319477269)) (node (lf 102816351084699) (lf 837765193840148526) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311374549144) (lf 117656200806486) (lf 119311374549144) (lf 119311374549144)) (node (lf 3522845) (lf 990882087370522636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 204817) (lf 3359063) (lf 6936696429023057936404) (lf 204817)) (node (lf 3825541157) (lf 9060728952) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1026919677798645812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 1022425976996937748) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13892706443) (lf 3359103) (lf 6936714446720102334490) (lf 13892706443)) (node (lf 91277957943850287122169894) (lf 1026933971449659420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 102263038017594) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407076245678) (lf 1022431475763118118) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237139) (lf 95666437783598) (lf 7969840206738331500580) (lf 1237139)) (node (lf 103916265447589) (lf 927836087681400876) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 113258154360910) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443482301) (lf 127558584336488) (lf 16443482301) (lf 16443482301))) (node (node (lf 14966513807) (lf 6443139077) (lf 127558113624126) (lf 14966513807)) (node (lf 103916399665325) (lf 95665028497454) (lf 103916399665325) (lf 103916399665325)) (node (lf 999920078253867210) (lf 1035953265466703968) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 972854491232059404) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286727) (lf 3277113) (lf 7305586271203111387150) (lf 286727)) (node (lf 11476967587) (lf 117656804900950) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 95665968316462) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 1022395190134030348) (lf 1876195) (lf 1876195))) (node (node (lf 1646761) (lf 3490145) (lf 7674674278363839266836) (lf 1646761)) (node (lf 11611234467) (lf 963865983540641820) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 8486421110491804434490) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 1022405086678351898) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 117656804573212) (lf 6789140497428692369440) (lf 11879456909)) (node (lf 62125695688745) (lf 119853210615836) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297862) (lf 963882478899740748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 124809335210040) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 1026919680013271092) (lf 8560118009296671146032) (lf 12416393365)) (node (lf 101167016493206) (lf 981879284283686956) (lf 101167016493206) (lf 101167016493206)) (node (lf 135804653068487) (lf 125351842578516) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 7674512144379207122956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3178821) (lf 7674692289463813898254) (lf 1204363)) (node (lf 99517413531813) (lf 7516979207) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 918833288083767348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 124809469067276) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476885643) (lf 3441003) (lf 7969930269934786052116) (lf 11476885643)) (node (lf 33538124849165) (lf 1035926877187244060) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 1026922976333430842) (lf 13893198019) (lf 13893198019)) (node (lf 1071986468854513834) (lf 1022418281220735008) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 14161207443) (lf 7516422151) (lf 7969840204539308245024) (lf 14161207443)) (node (lf 3557187619) (lf 126452293746716) (lf 3557187619) (lf 3557187619)) (node (lf 101553901283135817486237712) (lf 112158240014412) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007221) (lf 124807723647038) (lf 2007221) (lf 2007221))) (node (node (lf 12550627467) (lf 102261024309255) (lf 7969840217733447778360) (lf 12550627467)) (node (lf 12416622745) (lf 94566456623148) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332425) (lf 1035945568885276758) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326229) (lf 6789122472035066576908) (lf 3326229) (lf 3326229)))) (node (node (node (lf 122887) (lf 3490125) (lf 990874391325884436) (lf 122887)) (node (lf 15503532199) (lf 126452763590758) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821732469624815622) (lf 8043744285419708792884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 124809334865934) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 3506547) (lf 7969840199041750106134) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 963882476215304220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 1026922976333529146) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751535) (lf 1022424878559035428) (lf 8523751535) (lf 8523751535))) (node (node (lf 810731505810817156) (lf 981879285692973100) (lf 1044956070567280672) (lf 810731505810817156)) (node (lf 33538661834773) (lf 837764095133827116) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134467) (lf 981897974907617358) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164280) (lf 124809335406672) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10478020867438799962124) (lf 112159112495180) (lf 999913479102660668) (lf 10478020867438799962124)) (node (lf 846779546229620890) (lf 8486340039101441851438) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564262040) (lf 119854284406874) (lf 14564262040) (lf 14564262040)) (node (lf 3277089) (lf 7969786150348663422988) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598041) (lf 3490135) (lf 990879888884105236) (lf 598041)) (node (lf 7046897705) (lf 918828887084204060) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 98964503003188) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 124809334915092) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3473791) (lf 6936804518712649908250) (lf 1187857)) (node (lf 97318524510375) (lf 113258154016796) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920481182758551566) (lf 927853680941187148) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510992432) (lf 1022418282294476848) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 1026916381478387758) (lf 990899681167441956) (lf 1253401)) (node (lf 134702591025301) (lf 963864884029325356) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1035945568885194836) (lf 1761367) (lf 1761367)) (node (lf 1720444884832141374) (lf 6051171644292049518604) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 122056529330318) (lf 126452763508820) (lf 8560226106682844512324) (lf 122056529330318)) (node (lf 1548469) (lf 963865984212058158) (lf 1548469) (lf 1548469)) (node (lf 999919527894007962) (lf 126451354222688) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457325) (lf 990899679556829196) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 6936696425724523053070) (lf 548875)) (node (lf 1351717) (lf 1035947767908483077) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 7896044232040197341236) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1022405085738827788) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 3424613) (lf 846758097967349780) (lf 1812045835)) (node (lf 12550791339) (lf 1035923578652311580) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769540) (lf 927843783457488954) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 614443) (lf 846761398985261082) (lf 614443) (lf 614443))) (node (node (lf 14027202705) (lf 8926265372) (lf 6789194540624220913696) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 119855223881756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125265038) (lf 981896877006602316) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859795) (lf 1022424880169648188) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 98964972896308) (lf 7674692308155511570480) (lf 14564139161)) (node (lf 135252279607446) (lf 1035922479141093420) (lf 135252279607446) (lf 135252279607446)) (node (lf 9076798002144061571222) (lf 126451891093588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326221) (lf 8559955859918876213260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3293509) (lf 990899679691046926) (lf 1597587)) (node (lf 8412490009117514285188) (lf 9060679776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 927840485727911988) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1022401787338113038) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888523) (lf 3285391) (lf 999917874464882708) (lf 24740957888523)) (node (lf 90673421238059478307651596) (lf 918836583665713180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 102263037788218) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 1022425977802244128) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 8053293063) (lf 972865486348337184) (lf 1220629)) (node (lf 12550840499) (lf 7895990184446622285868) (lf 12550840499) (lf 12550840499)) (node (lf 114912791199944) (lf 981897974504915022) (lf 114912791199944) (lf 114912791199944)) (node (lf 8121147495) (lf 1022431477776384068) (lf 8121147495) (lf 8121147495))) (node (node (lf 981886983751221386) (lf 1035930177937129530) (lf 999913478834225208) (lf 981886983751221386)) (node (lf 34638710399003) (lf 810743596075876398) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865689) (lf 8486529212276024311894) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 7969714092754625363980) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171591) (lf 3244369) (lf 6789095454835348815892) (lf 1171591)) (node (lf 15503581351) (lf 126452293746693) (lf 15503581351) (lf 15503581351)) (node (lf 118211393167559) (lf 963869283820683316) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 1022405086275698708) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961448974183116652550) (lf 3408249) (lf 990906277297782806) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 1035940071326973980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 102263037886522) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 124809335046180) (lf 7449927759) (lf 7449927759))) (node (node (lf 1252013892092182534) (lf 1026915282100977708) (lf 999895885305741348) (lf 1252013892092182534)) (node (lf 31339638464533) (lf 837764097147093036) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 113257214640206) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1040507) (lf 120960775381080) (lf 1040507) (lf 1040507))) (node (node (lf 10805797007) (lf 113255335444487) (lf 122060556173372) (lf 10805797007)) (node (lf 33539064504349) (lf 918829987132964910) (lf 33539064504349) (lf 33539064504349)) (node (lf 1558312547386998810) (lf 1026940569324912730) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3227941) (lf 6936804511016068513804) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3342681) (lf 6936714443421567451156) (lf 1253511)) (node (lf 15637749927) (lf 981879282806915100) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 1026919679543509044) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542600) (lf 1022405086409916438) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957263) (lf 94566925828124) (lf 8560136011600552755226) (lf 5435957263)) (node (lf 131403519221903) (lf 125351037141020) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609573945543) (lf 112156629172300) (lf 122609573945543) (lf 122609573945543)) (node (lf 958547) (lf 1022424879364341808) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 95666438078510) (lf 122060555976740) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 94565516869676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788950) (lf 119853210615892) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227907) (lf 7969633027961332547596) (lf 3227907) (lf 3227907))) (node (node (lf 53328528777233) (lf 9060679764) (lf 990906280519008326) (lf 53328528777233)) (node (lf 174830805049390) (lf 963865985822670894) (lf 174830805049390) (lf 174830805049390)) (node (lf 14967070935) (lf 8456634464) (lf 14967070935) (lf 14967070935)) (node (lf 3178801) (lf 999913475881435148) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 990883187016384526) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 119855693889626) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 837768495193604148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 1022418279878557708) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2885804043) (lf 3359079) (lf 7969840197942238478356) (lf 2885804043)) (node (lf 6862972516324592599178) (lf 837768490630152220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107553867) (lf 8412643141396086767674) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 1022431474957811738) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 125353251864604) (lf 990888685782564896) (lf 1812111379)) (node (lf 11879702701) (lf 8053850140) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434573) (lf 112158239883340) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 972880880249536572) (lf 2007157) (lf 2007157))) (node (node (lf 50029725442067) (lf 98964502642693) (lf 8560136023695180660784) (lf 50029725442067)) (node (lf 66524279119897) (lf 8486529189186280128556) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777753) (lf 8456699988) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 990874390789013516) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3227975) (lf 990910674807488526) (lf 106501)) (node (lf 1368103) (lf 1035953267547095140) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 927840487741177908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 1022413881966198798) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 6789122477532624715798) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 981886979388424220) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 963872582355566650) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941733) (lf 124809335013408) (lf 1941733) (lf 1941733))) (node (node (lf 46732801155093) (lf 9060728860) (lf 990900780410650656) (lf 46732801155093)) (node (lf 1466531) (lf 8412526040109193527340) (lf 1466531) (lf 1466531)) (node (lf 114912791167120) (lf 113258154065998) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986798679) (lf 1044959921273897028) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 102263507845178) (lf 936852081955291196) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 810743597954924590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048106303450790821912) (lf 1035945569556414550) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3375389) (lf 6493992581253686394892) (lf 3375389) (lf 3375389)))) (node (node (node (lf 57349) (lf 3424597) (lf 990876590349172756) (lf 57349)) (node (lf 3288670247) (lf 8926511216) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 8412697181293080428596) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 1022418280415428628) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 96216999387275) (lf 3506553) (lf 7674566195271317061658) (lf 96216999387275)) (node (lf 34637904994343) (lf 113255335444508) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 1035930176393625658) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 846767996055027750) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893331) (lf 94566926450732) (lf 990893084097576996) (lf 10268893331)) (node (lf 93091568025198314593337364) (lf 8412634126500250615852) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1035941171509903438) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 124809469689944) (lf 2007229) (lf 2007229))) (node (node (lf 14966595727) (lf 113258758275150) (lf 122059749982270) (lf 14966595727)) (node (lf 1423171020843745308) (lf 927837188266770478) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 122610379350171) (lf 1035947769519194202) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211559) (lf 7969840193544191967244) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253509) (lf 3473755) (lf 990882087907393556) (lf 1253509)) (node (lf 12416589993) (lf 94565516541980) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 98964100481076) (lf 7047094345) (lf 7047094345)) (node (lf 128108541313192) (lf 1022420479572934678) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3288604689) (lf 98959536390151) (lf 990906277566218266) (lf 3288604689)) (node (lf 1071953480082866342) (lf 8456405020) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122609573945487) (lf 112158239785036) (lf 122609573945487) (lf 122609573945487)) (node (lf 974899) (lf 1044959919931719728) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 927840484519739397) (lf 990888686185218086) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 963864884700430380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 119854821228628) (lf 135804653084887) (lf 135804653084887)) (node (lf 3383707) (lf 5903624713299868942348) (lf 3383707) (lf 3383707))) (node (node (lf 1297089471455625232) (lf 117654187327495) (lf 999917878491414608) (lf 1297089471455625232)) (node (lf 12685025441) (lf 981880384332185646) (lf 12685025441) (lf 12685025441)) (node (lf 53332287299617) (lf 1035953267077333092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 1044956069225103372) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 990873291411587086) (lf 548869)) (node (lf 2617548835) (lf 117655797940229) (lf 1044956074325377112) (lf 2617548835)) (node (lf 1515681) (lf 1035923579323858990) (lf 1515681) (lf 1515681)) (node (lf 843875) (lf 126452293828710) (lf 843875) (lf 843875))) (node (node (lf 1646737) (lf 3408225) (lf 990888684977258516) (lf 1646737)) (node (lf 3959791659) (lf 918829986595848220) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 7896125300132025040954) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 124809334931478) (lf 909411) (lf 909411))) (node (node (lf 11879456911) (lf 8926167068) (lf 122060555894810) (lf 11879456911)) (node (lf 1450033) (lf 117655261069340) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 8486466156383682871372) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023669) (lf 1022431476971077688) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 981883683739484212) (lf 122056931262502) (lf 12416393367)) (node (lf 16577405079) (lf 963864886713696300) (lf 16577405079) (lf 16577405079)) (node (lf 122609976631495) (lf 8053850196) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293449) (lf 666609714825691148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138823) (lf 3244351) (lf 999895883829346318) (lf 1138823)) (node (lf 99517413499043) (lf 126450683084805) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 918833286473154612) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705812644005) (lf 1022431474018287628) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624254603) (lf 3342697) (lf 7969876226739257507860) (lf 13624254603)) (node (lf 33538393350181) (lf 981883680853491740) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 963872580610719802) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 1022407286104293408) (lf 1859787) (lf 1859787))) (node (node (lf 14161191059) (lf 126452897726492) (lf 999900283083882528) (lf 14161191059)) (node (lf 797232803100295312) (lf 125352782102556) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750395921) (lf 1026932873683042380) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852564533) (lf 124809469460540) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404224881745549475850) (lf 963872583899070522) (lf 999917876343930928) (lf 10404224881745549475850)) (node (lf 1405189058262794264) (lf 1035922480349102124) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526963769431) (lf 981902374564741206) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 990876589812301836) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1220741) (lf 3391821) (lf 6789077440436839301140) (lf 1220741)) (node (lf 10847144907794593103878) (lf 125353252077668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 98963563380788) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 1022425976594284558) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 774698310208405636) (lf 3391859) (lf 7969822184643240591382) (lf 774698310208405636)) (node (lf 130304007577741) (lf 102263037575196) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 981886980865081402) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 1022418281489170468) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516071190675) (lf 94566926155820) (lf 990910676015448096) (lf 99516071190675)) (node (lf 33538930286643) (lf 837764094328520748) (lf 33538930286643) (lf 33538930286643)) (node (lf 6107619411) (lf 963883577471844430) (lf 6107619411) (lf 6107619411)) (node (lf 66528440164409) (lf 1044959921408114758) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 33537319477261) (lf 112157702848517) (lf 990899682778054716) (lf 33537319477261)) (node (lf 103366643826858) (lf 7896044228741662457902) (lf 103366643826858) (lf 103366643826858)) (node (lf 14564376728) (lf 117656200872022) (lf 14564376728) (lf 14564376728)) (node (lf 3178785) (lf 999889286625263628) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335889) (lf 3408215) (lf 720657308400746516) (lf 335889)) (node (lf 7046766629) (lf 783720896249823260) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 1035926877187604532) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738633) (lf 1022431474555158548) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113811198697611) (lf 3383707) (lf 990882088310046746) (lf 113811198697611)) (node (lf 91277957880799342247591950) (lf 1035941170838618140) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1695823) (lf 102263038083130) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 124809335062566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429642899) (lf 963865986829303854) (lf 999902482375606308) (lf 14429642899)) (node (lf 103916265447573) (lf 8412643133699505373228) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974708232082422267924) (lf 981902372551442516) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134156258083004) (lf 127558584352872) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 87971266216078) (lf 6443139079) (lf 7674737355146901635140) (lf 87971266216078)) (node (lf 12685107381) (lf 95665565368366) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867162) (lf 125351842578528) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375405) (lf 120955674804236) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548871) (lf 3309881) (lf 6789095451536813932558) (lf 548871)) (node (lf 12013838499) (lf 119855693693018) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 7527109350565335220276) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 1022398488668962828) (lf 1892579) (lf 1892579))) (node (node (lf 7379454317793767374980) (lf 3514795) (lf 7969822183543728963604) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 981880382318559260) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 918836586081779770) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 1022407285701640218) (lf 811083) (lf 811083))) (node (node (lf 14026940557) (lf 119855693643804) (lf 6936714450018637217824) (lf 14026940557)) (node (lf 62125695688721) (lf 1026940568519524380) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191291231262545068174) (lf 8412697194487219961932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023651) (lf 1044959920468590648) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 1026919677798285319) (lf 846773491130138672) (lf 14563877013)) (node (lf 135252279705766) (lf 981879284820557868) (lf 135252279705766) (lf 135252279705766)) (node (lf 122609976533143) (lf 125352379449428) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 7969660049559096819724) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3195205) (lf 990895281644470286) (lf 1335435)) (node (lf 125905692598437) (lf 8053850117) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 918833288486420532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8707908163813707907236) (lf 1044959917515800588) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624369291) (lf 3457387) (lf 990906277163565076) (lf 13624369291)) (node (lf 59926403915789) (lf 98963563118620) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698537163) (lf 1035930175722389562) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 846764697520144416) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 9060614172) (lf 990895282852429856) (lf 12013756563)) (node (lf 3557187603) (lf 8053981212) (lf 3557187603) (lf 3557187603)) (node (lf 101553901350691461164236816) (lf 112158642667596) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16443547829) (lf 118753900298302) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111115) (lf 102263641866298) (lf 8560136028093227171896) (lf 14698111115)) (node (lf 1515689) (lf 94566456688684) (lf 1515689) (lf 1515689)) (node (lf 66526963769429) (lf 117655261151318) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 6936696424625011425292) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3539277) (lf 999881590580625428) (lf 188423)) (node (lf 11745419427) (lf 126452897808486) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 963869282746941492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 124809469083662) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891648401540) (lf 3539315) (lf 990895282181341206) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 981896874993221660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 1035930175722487866) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211023) (lf 1022425978070679588) (lf 7584211023) (lf 7584211023))) (node (node (lf 98966046916740) (lf 94566926254124) (lf 6789194542823244169252) (lf 98966046916740)) (node (lf 29140480991253) (lf 8412553061706957799468) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 8412697195586731589710) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466033208) (lf 120960238706768) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478020865789331144716) (lf 112158239719431) (lf 990910677894496316) (lf 10478020865789331144716)) (node (lf 102816283967642) (lf 837765195719196718) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 119854821277786) (lf 1794139) (lf 1794139)) (node (lf 3359011) (lf 990888684440387596) (lf 3359011) (lf 3359011)))) (node (node (node (lf 598057) (lf 3178841) (lf 999887088138846228) (lf 598057)) (node (lf 11342766245) (lf 927836086473162780) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 8486529193584326639668) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 124809469132820) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973581) (lf 3506559) (lf 7674692296060883664922) (lf 1140973581)) (node (lf 97318524510351) (lf 117653516222492) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758518798) (lf 927853681478058060) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488510795824) (lf 846773493613166640) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 1035923578652311557) (lf 8560172045895129923620) (lf 1677910037)) (node (lf 103915996881045) (lf 981879282807242796) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 117655261069396) (lf 48934106587207) (lf 48934106587207)) (node (lf 1720444884832075838) (lf 6493893502061884063756) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 122056126677134) (lf 126450682986503) (lf 999917877686108228) (lf 122056126677134)) (node (lf 1548461) (lf 8412679163596036030510) (lf 1548461) (lf 1548461)) (node (lf 14832853197) (lf 126451891093600) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 990900779068473356) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 7674566188674247294990) (lf 286739)) (node (lf 29140078338083) (lf 119854284357637) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 837768493180338228) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971941) (lf 1022407284762116108) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2885787659) (lf 3457381) (lf 7231970434992514236436) (lf 2885787659)) (node (lf 11745452171) (lf 95665028186140) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 7896134307331279798330) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 1022420479841370138) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7674638256168252850316) (lf 6442680327) (lf 6936768493214165762080) (lf 7674638256168252850316)) (node (lf 91882494582086001678942224) (lf 125351037239324) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092016033906830) (lf 981896877409255500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 891816086956720188) (lf 1859763) (lf 1859763))) (node (node (lf 7969822190145161576596) (lf 98963563118599) (lf 7969840213335401267248) (lf 7969822190145161576596)) (node (lf 135251876954262) (lf 94565516967980) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076770979996205891734) (lf 126452293746772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 5903633720499123699724) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3342661) (lf 7969885230639977381902) (lf 1597603)) (node (lf 8412526037914533249156) (lf 8926511200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 8412643138097551884340) (lf 125907840344261) (lf 125907840344261)) (node (lf 65427989127207) (lf 1022405085873045518) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 24740957921293) (lf 3375473) (lf 122060555845652) (lf 24740957921293)) (node (lf 90673421238057828838834188) (lf 927843783054671900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8043708269824413548682) (lf 8043744288718243676218) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 1022431475360464928) (lf 7315693645) (lf 7315693645))) (node (node (lf 46731190509587) (lf 9060679708) (lf 120957016981536) (lf 46731190509587)) (node (lf 12148170915) (lf 8412499018511429255212) (lf 12148170915) (lf 12148170915)) (node (lf 941365585509941392) (lf 113256140800078) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 1022435875822960708) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236565) (lf 102262098051077) (lf 990910677626060856) (lf 18143888236565)) (node (lf 34638576115739) (lf 7896017207143898185774) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769417) (lf 1026938370301657174) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 990879888347234316) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3342673) (lf 6936669407425293664276) (lf 1237127)) (node (lf 8486285992611741450374) (lf 8926462064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486189767) (lf 963869284357554228) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 1022407285298987028) (lf 1908841) (lf 1908841))) (node (node (lf 9961593089371192508422) (lf 3424633) (lf 990910675344359446) (lf 9961593089371192508422)) (node (lf 8707709976289488437388) (lf 112157702848540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 8486529196882861523002) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 124809469263908) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777027746147745798) (lf 1035922479140667397) (lf 8560081973902582349860) (lf 10256777027746147745798)) (node (lf 33538661720085) (lf 7600977387255553949740) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 113257751511118) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007707) (lf 124809335472216) (lf 1007707) (lf 1007707))) (node (node (lf 14966595739) (lf 963883579015348302) (lf 1044956072446328892) (lf 14966595739)) (node (lf 33539064438813) (lf 7896125293534955274286) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696388194831515674) (lf 1026940569861783642) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260709) (lf 990893082486964236) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3359067) (lf 738671706910261268) (lf 1384583)) (node (lf 11879653541) (lf 94564442800156) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 1035926877858742324) (lf 5973286981) (lf 5973286981)) (node (lf 128108541542568) (lf 1022407285433204758) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 2214731789) (lf 95666437472284) (lf 972862187813453850) (lf 2214731789)) (node (lf 96218744414351) (lf 126450682986524) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967751) (lf 1026932871938080844) (lf 131405666967751) (lf 131405666967751)) (node (lf 958515) (lf 1022431476434206768) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 95666438127662) (lf 1044956070835716132) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 94566053740588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713690646) (lf 1026940568519524436) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3416479) (lf 990869992742436876) (lf 3416479) (lf 3416479))) (node (node (lf 1297054836503805968) (lf 8926511188) (lf 990910678565584966) (lf 1297054836503805968)) (node (lf 12685090993) (lf 963865986225324078) (lf 12685090993) (lf 12685090993)) (node (lf 14967070927) (lf 8456700000) (lf 14967070927) (lf 14967070927)) (node (lf 3211569) (lf 990910674673270796) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3195197) (lf 999890386271125518) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 119855828156506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 7600977391653600460852) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 846753702403866636) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5033385995) (lf 3408231) (lf 990895282047123476) (lf 5033385995)) (node (lf 1417261) (lf 918833285130780700) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 8486430117691059191866) (lf 5302214667) (lf 5302214667)) (node (lf 1941675) (lf 1022435873004388378) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 125351036682247) (lf 6936804522011184791584) (lf 1812127763)) (node (lf 11879702697) (lf 8456503324) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412361) (lf 112158642536524) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121131109) (lf 1022435875286089788) (lf 8121131109) (lf 8121131109))) (node (node (lf 50029725442059) (lf 98964973010996) (lf 120958090723376) (lf 50029725442059)) (node (lf 1405154423310975000) (lf 1026915280557473836) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287348821) (lf 981902372954128470) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 5903651734897633214476) (lf 3293455) (lf 3293455)))) (node (node (node (lf 172037) (lf 3260743) (lf 8560262105793049591822) (lf 172037)) (node (lf 10846892702916925472774) (lf 1035953267681312868) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026932878448541828) (lf 963869282075836468) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563297027211302) (lf 1022418280012775438) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 7969714098252183502870) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 102261024309276) (lf 103915728511141) (lf 103915728511141)) (node (lf 12248998395249496195084) (lf 963872582892437562) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906676941) (lf 124809469231136) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 783720902088310828) (lf 8560181050895361425440) (lf 46732801187861)) (node (lf 1466515) (lf 810742498443296812) (lf 1466515) (lf 1466515)) (node (lf 114912656949392) (lf 8043744299713359953998) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577781975) (lf 1022431477910601798) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025429) (lf 112159112200268) (lf 972880879511126076) (lf 33537051025429)) (node (lf 94905178115550791936065562) (lf 810743598491795502) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048137830297584074776) (lf 1035945570093285462) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3391773) (lf 6936714439023520940044) (lf 3391773) (lf 3391773)))) (node (node (node (lf 139271) (lf 3473749) (lf 6051252713483388846100) (lf 139271)) (node (lf 3825541159) (lf 8456634375) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 981883682330198068) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498665) (lf 846758100450377748) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13892722831) (lf 3187075) (lf 7969714100451206758426) (lf 13892722831)) (node (lf 26941189316623) (lf 963883575726948380) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 1035930176930496570) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 1022420480646676518) (lf 16040911055) (lf 16040911055))) (node (node (lf 118207768879251) (lf 94566053412871) (lf 8560118002699601379364) (lf 118207768879251)) (node (lf 93091568025196665124454420) (lf 918828890037256236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610133) (lf 1035941172046774350) (lf 64327403610133) (lf 64327403610133)) (node (lf 1941725) (lf 122060287205464) (lf 1941725) (lf 1941725))) (node (node (lf 10403111055) (lf 117653516222471) (lf 120960775290942) (lf 10403111055)) (node (lf 12685107381) (lf 963865983540953134) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 119854821408858) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227943) (lf 990895281510252556) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384581) (lf 3490139) (lf 8560027921910960783380) (lf 1384581)) (node (lf 15637815465) (lf 94566053412892) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 98964503134260) (lf 7047159881) (lf 7047159881)) (node (lf 128108407095464) (lf 1022424877619511318) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5436088337) (lf 98965106622492) (lf 999913476820959258) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 981902372551442460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 112158642438220) (lf 131405666967695) (lf 131405666967695)) (node (lf 811091) (lf 846777891659677752) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 927840488210939956) (lf 999895885439959078) (lf 5972959257)) (node (lf 12416606375) (lf 8412679162496524402732) (lf 12416606375) (lf 12416606375)) (node (lf 122610110881943) (lf 119855223881812) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761))) (node (node (lf 10625756950164750401552) (lf 1026938371845161046) (lf 8560262142076933308496) (lf 10625756950164750401552)) (node (lf 1548465) (lf 981880384734838830) (lf 1548465) (lf 1548465)) (node (lf 193520556769360) (lf 125352379547748) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375413) (lf 5903624714399380570126) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3178809) (lf 5903633721598635327502) (lf 90119)) (node (lf 87650737709102135901454371) (lf 117655797940231) (lf 1044957173837004888) (lf 87650737709102135901454371)) (node (lf 1450145) (lf 95665565597742) (lf 1450145) (lf 1450145)) (node (lf 811075) (lf 126452293894246) (lf 811075) (lf 811075))) (node (node (lf 1384601) (lf 3440993) (lf 6936804515414115024916) (lf 1384601)) (node (lf 3959808043) (lf 927837185984806940) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 8043699252721969889338) (lf 14027399365) (lf 14027399365)) (node (lf 1007727) (lf 124809469149206) (lf 1007727) (lf 1007727))) (node (node (lf 14026940559) (lf 5637373959) (lf 1044956070164627482) (lf 14026940559)) (node (lf 26941189365801) (lf 117655797940252) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405532684431) (lf 963882477960216652) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007267) (lf 1022435875017654328) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 98964972765236) (lf 6936804530807277813808) (lf 14563877015)) (node (lf 12013854871) (lf 981879283209945132) (lf 12013854871) (lf 12013854871)) (node (lf 122609976631447) (lf 8456503380) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3350935) (lf 6936804512115580141582) (lf 1204359)) (node (lf 125905692565667) (lf 126450683084807) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 8412634130898297126964) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 1022435872064864268) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403045515) (lf 3359083) (lf 990899680093700116) (lf 10403045515)) (node (lf 26941055082509) (lf 98962489376796) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 981886979388637242) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 1022408385615937568) (lf 1859755) (lf 1859755))) (node (node (lf 10403111059) (lf 7516422149) (lf 846764695037116448) (lf 10403111059)) (node (lf 1466419) (lf 126451354222620) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 1035940071998275660) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852433461) (lf 1044938474623098940) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627475) (lf 102261024309253) (lf 846777889176649784) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 1035922480751755308) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348761) (lf 981902374967394390) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277077) (lf 6051252709085342334988) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3440973) (lf 6936651393026784149524) (lf 1351813)) (node (lf 11342766243) (lf 125353386295396) (lf 11342766243) (lf 11342766243)) (node (lf 98530627489893313900199942) (lf 98964100251700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 1022431474152505358) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918813498284261508) (lf 3424627) (lf 990893083158052886) (lf 918813498284261508)) (node (lf 103915460010125) (lf 927853678659469340) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 981886981401952314) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 846766896543399972) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 94563637493767) (lf 8560262115688654241824) (lf 810731505810817156)) (node (lf 31339638579237) (lf 7896044227642150830124) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107586627) (lf 963883578008715342) (lf 6107586627) (lf 6107586627)) (node (lf 66527500640313) (lf 1022435876628267088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537050976269) (lf 112157702848519) (lf 7969930291925018607676) (lf 33537050976269)) (node (lf 103366643826842) (lf 837765194645454894) (lf 103366643826842) (lf 103366643826842)) (node (lf 119311374549144) (lf 1026940568519573594) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211553) (lf 6936768482219049484300) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598033) (lf 3424599) (lf 7674566191972782178324) (lf 598033)) (node (lf 3825606697) (lf 810742494416699420) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 98963563479092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 1022435872601735188) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13892968591) (lf 3408255) (lf 8560036932408750424090) (lf 13892968591)) (node (lf 91277957943850287122169870) (lf 113257214492700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 927853679062138956) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 124809469280294) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429642899) (lf 95666437881902) (lf 8560136017098110894116) (lf 14429642899)) (node (lf 101716973625493) (lf 927836088755142700) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 117654187327572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884832141422) (lf 5460875833932270125068) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 122056529363094) (lf 125353251864660) (lf 7969930296323065118788) (lf 122056529363094)) (node (lf 12685107373) (lf 95665968021550) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 125352379449440) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391789) (lf 122055186432012) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3326265) (lf 8559982882616152113166) (lf 155659)) (node (lf 12013887651) (lf 119855827910746) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 7600896326860307644468) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1022399588180606988) (lf 1859779) (lf 1859779))) (node (node (lf 1138699) (lf 3375461) (lf 990893083023835156) (lf 1138699)) (node (lf 11611234443) (lf 95663954444316) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 918836586618650682) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 1022413882771505178) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 119855827861532) (lf 990882088712699936) (lf 11879587985)) (node (lf 62125695672361) (lf 119854284357660) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781587041621250719886) (lf 8486484170782192386124) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023635) (lf 103360737296444) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 1035926877187244037) (lf 7231970450385677025328) (lf 12416458905)) (node (lf 135252279705750) (lf 981879285223211052) (lf 135252279705750) (lf 135252279705750)) (node (lf 9076798002144061571270) (lf 125352782102612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260685) (lf 990873291277369356) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3227973) (lf 120955809021966) (lf 1597579)) (node (lf 125906229502117) (lf 8926462048) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904068) (lf 927840484922605620) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003056068993060733092) (lf 1022398488803180558) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7453250302387237781643) (lf 3506539) (lf 999913476418306068) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 98964099989532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 102262098264122) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 1022420480244023328) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 8053293061) (lf 999902482107170848) (lf 14161240211)) (node (lf 3959840787) (lf 8456634396) (lf 3959840787) (lf 3959840787)) (node (lf 114912858317001) (lf 112158642733132) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 127558583386174) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 1026922978548154426) (lf 972878680487870520) (lf 14698373275)) (node (lf 1515673) (lf 6862999539014284247086) (lf 1515673) (lf 1515673)) (node (lf 53332287332377) (lf 117655798022230) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 720652910354235404) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3359055) (lf 5903651739295679725588) (lf 319495)) (node (lf 127005338427555) (lf 126451891093509) (lf 127005338427555) (lf 127005338427555)) (node (lf 113812943986883) (lf 8412679166894570913844) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266394278) (lf 1044959917650018318) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 3252619) (lf 8560136009401529499670) (lf 1171471)) (node (lf 8707655931444491223180) (lf 112156629106716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 102262098362426) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 1022431475628900388) (lf 7584210991) (lf 7584210991))) (node (node (lf 98966248267908) (lf 94567060471852) (lf 6936768495413189017636) (lf 98966248267908)) (node (lf 33538930286629) (lf 837764096207568940) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 981897975981359182) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543862660726840) (lf 124809469624400) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10478020867438799912972) (lf 112158642372613) (lf 999917877149237308) (lf 10478020867438799912972)) (node (lf 1548349) (lf 837765196256067630) (lf 1548349) (lf 1548349)) (node (lf 1558312547387064394) (lf 119855223930970) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3178789) (lf 999895883695128588) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 8560009907512451268628) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 94563637493788) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1026919678603984948) (lf 5973286983) (lf 5973286983)) (node (lf 108807751456828358694338600) (lf 1044959918052671508) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731791) (lf 3539327) (lf 7969840201240773361690) (lf 2214731791)) (node (lf 97318524477583) (lf 119852807913500) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945547) (lf 927853681880711244) (lf 122609573945547) (lf 122609573945547)) (node (lf 974965) (lf 1022420481317765168) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 95666438012974) (lf 990906278237306916) (lf 2214797335)) (node (lf 134702322458773) (lf 94564443127852) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 117655797940308) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 6936615359831718608908) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 8926396500) (lf 8560262135479863541828) (lf 1318945)) (node (lf 12685058221) (lf 8486466139891008454702) (lf 12685058221) (lf 12685058221)) (node (lf 14832845004) (lf 126452293746784) (lf 14832845004) (lf 14832845004)) (node (lf 3522861) (lf 7969930265536739541004) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 990879888481452046) (lf 548883)) (node (lf 29140078370853) (lf 119855693824090) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161600707) (lf 837768494254080052) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1022408384273760268) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5033271307) (lf 3506533) (lf 7305757411287486660628) (lf 5033271307)) (node (lf 12550758563) (lf 95665565057052) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 8043708259921224646714) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 1022424877887946778) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 9060483100) (lf 792721499508572192) (lf 1204243)) (node (lf 11216124826914795094032) (lf 126450683084828) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712209) (lf 1035940071327137868) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 936852083230507068) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 98965107114036) (lf 990895283926171696) (lf 1269787)) (node (lf 1515577) (lf 94566053838892) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 8053981268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211535) (lf 6936651388628737638412) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 990900779202691086) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 9060728928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 927840486801653812) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 1022407284896333838) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 3408241) (lf 1044956069761974292) (lf 42334217805837)) (node (lf 97318390292645) (lf 102260219002908) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 963872581281824826) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 972865487086747680) (lf 7315693613) (lf 7315693613))) (node (node (lf 29139004497941) (lf 8926511132) (lf 990899680899006496) (lf 29139004497941)) (node (lf 12148170899) (lf 7896017206044386557996) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 113257214541902) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 124809335308356) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236557) (lf 102263507779642) (lf 999917876880801848) (lf 18143888236557)) (node (lf 94905178124558541550665770) (lf 8043591159733843034158) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769369) (lf 1026938370838528086) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326231) (lf 999887087601975308) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3375445) (lf 7674539170375017906196) (lf 1368199)) (node (lf 1384489) (lf 9060679792) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 963869284760207412) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 1022408384810631188) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 999917874599100438) (lf 81605370723237347941498886)) (node (lf 1433647) (lf 112158239719452) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 1026922977675739194) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 1044959919126413348) (lf 8523735119) (lf 8523735119))) (node (node (lf 1252047977019793414) (lf 94565516541959) (lf 828752495550857252) (lf 1252047977019793414)) (node (lf 64325524299797) (lf 918828887621337132) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972369429) (lf 113258154164302) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007675) (lf 120960775577688) (lf 1007675) (lf 1007675))) (node (node (lf 10805764239) (lf 1035941170838618117) (lf 972891874627551294) (lf 10805764239)) (node (lf 33538661785629) (lf 8043699246124900122670) (lf 33538661785629) (lf 33538661785629)) (node (lf 122610379350227) (lf 1026940570264436826) (lf 122610379350227) (lf 122610379350227)) (node (lf 3309861) (lf 846753699920838668) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3391835) (lf 7231862348601457147924) (lf 1646727)) (node (lf 12416524453) (lf 1026915279751708700) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 1035926878395613236) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 1022408384944848918) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473613) (lf 98959536390149) (lf 1044919782925123610) (lf 3288473613)) (node (lf 131403384938639) (lf 7516880924) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 1035940071327039564) (lf 114912858267791) (lf 114912858267791)) (node (lf 974947) (lf 972874283179769904) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 837768495663366196) (lf 6789194543922755797030) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 94566456393772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110882003) (lf 1035947767908483156) (lf 122610110882003) (lf 122610110882003)) (node (lf 3449251) (lf 5534689831825006821388) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164750401552) (lf 9060728916) (lf 122060556255302) (lf 10625756950164750401552)) (node (lf 12685090977) (lf 981880382721572910) (lf 12685090977) (lf 12685090977)) (node (lf 14967038159) (lf 1035953266137808996) (lf 14967038159) (lf 14967038159)) (node (lf 3244337) (lf 999917873928011788) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 6936768483318561112078) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 125353251864672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042021443) (lf 918833285667848244) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 1022420478901846028) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9597722763) (lf 3424615) (lf 999902481301864468) (lf 9597722763)) (node (lf 26941055131685) (lf 927840484519739420) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107521091) (lf 927843785336537146) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 124809334964250) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 125353386082332) (lf 7674674284960909033504) (lf 10134659219)) (node (lf 11879702673) (lf 1035953265466703900) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192783) (lf 8486529206778466173004) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121131093) (lf 120958896332860) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738724379) (lf 98964502642695) (lf 122057602351152) (lf 50031738724379)) (node (lf 1405189058262892584) (lf 1026915281094344748) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 66526426882133) (lf 8412697199984778100822) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 6936669403027247153164) (lf 3326223) (lf 3326223)))) (node (node (node (lf 303109) (lf 3293511) (lf 122060555796494) (lf 303109)) (node (lf 88859811084653856798556166) (lf 125353251962980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878649892996) (lf 981883680853753908) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805726957799) (lf 846754801915494414) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017453136398098436) (lf 3506545) (lf 990879889018322966) (lf 81000834017453136398098436)) (node (lf 97318390243469) (lf 1026922976333217820) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 963872583295090746) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676909) (lf 1044959918857977888) (lf 15906676909) (lf 15906676909))) (node (node (lf 83417800140907063963435012) (lf 810742499852582956) (lf 7969930276531855818784) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 810742499382820908) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 963883576398102606) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 1022435875957178438) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 1026932874152804428) (lf 120958896029756) (lf 33537051025421)) (node (lf 94905178124557991190806554) (lf 810743598894448686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048137830297449857048) (lf 1035945570495938646) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3440925) (lf 7674584201973245181964) (lf 3440925) (lf 3440925)))) (node (node (node (lf 204807) (lf 3490133) (lf 6493974571253223391252) (lf 204807)) (node (lf 7046766631) (lf 9060728944) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 981883682867068980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 1022420479438716948) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113811198713999) (lf 3219847) (lf 990879889286758426) (lf 113811198713999)) (node (lf 34637904994319) (lf 981897974504865820) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 1035930177333149754) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 1022424878693253158) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253527) (lf 94566926499884) (lf 846766894060372004) (lf 1253527)) (node (lf 101716973740197) (lf 918828890439909420) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486623812) (lf 113257751642190) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1941693) (lf 1044959922616074328) (lf 1941693) (lf 1941693))) (node (node (lf 14966546583) (lf 117656804573268) (lf 122060286918718) (lf 14966546583)) (node (lf 12685107373) (lf 981880382318870574) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 119855224062042) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260711) (lf 999902480764993548) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646725) (lf 3539291) (lf 6789194534027151147028) (lf 1646725)) (node (lf 15637881001) (lf 94566456066076) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 98964503199796) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 1022425977131155478) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 102263507337244) (lf 8560226083593100328986) (lf 5436219409)) (node (lf 1071953480082866318) (lf 117654187327516) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122609439695047) (lf 8043744298613848326220) (lf 122609439695047) (lf 122609439695047)) (node (lf 811059) (lf 1022420481854636088) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 927840484519739399) (lf 8560081975002093977638) (lf 5973155865)) (node (lf 12416606359) (lf 8486466138791496826924) (lf 12416606359) (lf 12416606359)) (node (lf 135804250415303) (lf 125351037239380) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 6493920523659648335884) (lf 3211529) (lf 3211529))) (node (node (lf 1319065) (lf 1035945568885194757) (lf 122060556337232) (lf 1319065)) (node (lf 1548449) (lf 1026916379263762478) (lf 1548449) (lf 1548449)) (node (lf 193520556769312) (lf 125352782200932) (lf 193520556769312) (lf 193520556769312)) (node (lf 3424565) (lf 6051198666989325418510) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p38506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210a3f8c8bd0fe14a9608f814aa5470e9403792a190161e0e4598782a53f0cf438c812b071d4a762078460a537015c32182f104a90dee023826d041208d21b8c3710e160dea062c043058603120fcc175023604fc0fc92998f46237c3e352978a92179294ac12502461c62030c06500c2024c05c529386660f12948c331071d051e0228331067a051a904c73f24114a3e9478349069646aa947d09b068a42328a3c5770af61c628a1d143228e11ec89f514388fa11e48a1513988de11e489c528d808a062c046464b8c1a192c355528b841208cc11892898e5a0dd2943c20904654a1602c84150946117a941c05705120a2c12a467584de09b416644ff89fe105422f44658cea4a0c232846309e6103c26c528388fe120426c467589fe19d2889c26904ca444c15f910aa5030a34355527f8dba128c355527d80860b2426980c8a4f7015c138808ca4f304840a3527784ce0e7293ac1210316051a3fac26100220004152821d0fea0c4a2c5c58b0b0a1c62939c48109e614ea92ec059090a0232927c04302420d9c0a3522ba442031c36282cca22f100c88b5227891e19ea910c04301891fd63fa87d191be1f428fbc40107ee46328f0c013000e000403784470efa20de46e88369bef0ef438085d49bb3086c1eb87769b77123c0464d5b918e235c40a4c05835e19fa526c11f02991dde2138723016e180c30f88930eee1fa442392370d261302525c0810b8522be42586950ef222ba409c5410b3a15c2408c6e10a291dd60d481ad006d1d8e2a492210bd612c4230453991ca20420e5c1cb1bb238145938df7035206b40d78cdb0a72356c6dd85dd0bea065c5268a4b1b221dd43b18c048eeb1d4c1f886d9050e1db447188e70ef61dd42f6875d0eb2215c46888131a4e489c92e476381ce1b842888515090240fc8f0808d04020c7c0f582ff06020e243538381070e10243b18718a3c3092418e8300a07f07fc0af81ea9b7717d45268a4b0bc6153c01b91e107e2301407386e1052209341814d5b964e37dc29c87531ab61b5c93a922b207e145c2f685e30a9236446dd87390b3a49ca81fcdf7245617b46ad8539035e336c0d681a9149a292c2f1870f0e2e15242a7803708ce47dc8f091ff07e2139c602903f049a07741ca522b835e336c0cb87530bb6493c47188e70ef61dd440986c124ee48ac3b25277879e0fb41f58ba318ea0a1419483bca4eb356c69385190dae1d4c6c88e030e6216b4939c76724e3491c2fe526f91ca220a8e0c77511cd14e625384ad0bbe17846938d5b0a3247fc299c533010a14e26fbc7531bee1dec427886311c6493c8e085eb092a129c2568d271ab61b5c28c876709d61ce40678dbb243305a40f651c1a49e1d4c29f85491b2236ec39c859d0ece15cc36b86d902a2356c60280e703d937de90b8cdb11a2220c42b87fd245648645d183d52382349c2f6924d07d631d46c883291bed470642183d511061ae405b8d9124da356c2fa9221238236ec1f8859d180a17fc07381ef03d149b628c9265892e12fa6fbc727027a0d74109821b1bee182c35d8631083a15a42d68e02a457234442b87fd0e361cac3948e0318ea37dc6c887310b5a0f4c194813d0e9215a430b835ca4331b0c1f687650bda380c6c88d270b5a49742a08dbb0be648849168d5aa42f0f84912520ba41617aa90ac457006d484e28c8600a38347043b091e08cff0a341ef83c883972c9c0e5819f242e336a0e5ce05164e1d4c90b8cdb03960f545d18e030e6219fc473877510ee486233fc7530ece484c36386d7180a356c18d828901ce0bfa0e5cb27242a1dec3dd888311a2215c3f2875303962e8c14292651c061cc493583bd064e1bd438083290ba231d41f58877075248ac3ba8373060a239c109867f055d49ae3a9881310321dd43bc88e710fa1d9c34485d2a4571cc491585ff0e9a07bc1cb8408a46f1ae491b41cba4ce301418d828924d202c40e581ef0d860fb41668409072e380c398926b24561d32935c7210e3a31d41178df6a4d31b0c1f682d0a4cf1d4c1f886d9050e1db491d83baa45f180c39286b7245d485e1f08339242d499638d872b1c0631d46c885ad0a8604f42b1521591c621d43a98a4d1b22150c2e785d10d12065c0cf876719b61cbc39c83391b760f340b48395052e0a4c90a526386660de2930c0cf03c9497e2ce85fca4bb380c398871f0b5a157c3a4841d084e19546fb86298c1618a292dc3c707921c2c92cc69d0ec9495e3d888cf0f3149563a08718a4a7129c2f452518ea61b5c24d87670df2173a927c7530be617d46dd8d5b0e721b5c3b3524d8d82129c3b287090bd1492e1eb821b027a41ca924c3390e31491e90d8882a48b10cc01b52438a9217c425685e2a48315242f8923f895a17aa91ec339078948ee473923991c2204a91bc0b7056948d619483b6a4670ce4918c293078948be10d861ea45b14642fe522b8b5a3642914c48b0cf519fe33f8766a44f1c041df5217a42e0f12912c1af24470ce41e35221895a15242f5521f8d2a239c454c8e1115148763aa85430b9d486e47288e2a42f0f1c0cb8755242e48662e885431b21485e1498c0510ee1dd447392131c0948561c7827104a9484e36c87670e62380a908c5e9241f1c5c1e5520d8bd2482e2a78551006d482630686df04a6194a33ac41508cd19ce339808b0ce9) (ReplayFast.packedGroup 6 0x23843de485991c22162446c8e111211e1e4728786840f2394103486391ca226a41ec8e510c520c645988308fbf22cc3ef47d591661f523c7c8b30f1d1fe645987f88f3722cc3cd483b916620f200dc8cf003520be467882e8fbb233c3ee47b1919e1ec23d2c8cf0f4920a6467883a900b20a440247ef90521fba3e1c8290f8521ae446886a90bf223442f484b911a212a3e0c88d0f8122b645e88ac914b22f445d489391ae23523ffc8d70ffd216e46b885a906b235c4494827904e20d2451c827114921ce413887290ab209c42a4841904e2102440c8811145208e44088228ff722043fd47e191021f823ebc8810fad1dc646f8770905b237c416481d91be20723dcc8df0f711dbe46e876e8fb323743ec4703919a1c0a455c8cb0e051f3646487028f0f230c381469591621a523c2c8ab0d29081e3e6820680df1e1c037477f8f0a01ba3bec77f00dd1dce3be806e80371dcc00d47718ee2006a9c4c4270d6a1c8c26080b105a6084c30f481b903620a49c3c8ef25814b5e364860525ad222e3a9888a876f1d5c1db43bf8eae0efa1dcc75707710ef63ab83bc8ba71d542e945cf8eaa173a2e8c7550ba117563aa85d48c3b180c30e461f8c06187a6ecc6b91bb14dc63079370a63f016498f529b84de4a6a062c10b01894b8630592e0a54b0114952529d80b24a729c2c6d7259513fe02c84fea50f09b49435275808a49d293cc04524f149f6086927ca49f062c927522784fe489a12ac05704a9118e02c846288cf0164233446180b2118222fc05908bd08ce0238232a49b17b492640cb8086032a063c043018d084630882108837183c20d414d808a05320a4c045029103a602980e88ca718343294a4d808a2932064c0430191033602180cc829701140a5414f808a053a315c60b0c5518be305862e8ca31834328464f8c1a193a326c60d0c9908c602382308473011c11c4235808e08d211bc047046d10e60248438886f012421b443d809210f221dc049087510fe024843e8c5b182c31646318c1618c2014c0470051229e02b88a68edf1dbc00d538388c6183c20b8718a7031c64098937aa6ff1a9c14c82970e324df62a5854d006d4dee353937a8b7f05e402085bea6f71a9405792d0896b106425a802b0aa54de6368863a85d70bac1c653778d6e086c157537586724baa9b9c4970a3213aa9b8c4830912106a9b7c1b503823e929b6d0b526d707047fc402980ea00a411a5369a436223a9b3c17725454d9640087eb917a1faa9b1c49b24394d860dd8e8aa46b0a1c91a4851917a214286cd35f1f5a06ec86c535f836a07047cf45bf8ab616fa9aec7e5055d4d6e1ac8895912a22f440053599126235c3f44d5b9ab61c0a9abc21b1d914d5612c8ee8a6a70bb41e6534780de4d1c05f5351917a22529a7c6d10c711e06467878100dd4ca6994806ea69b0614046534b8af216040f5486d90da1eb646e87aca66b063c99a48c591c2231438149d589ce15bc4ea534983ee4ce699c87b08b7f16fc0a0886f90de1e8e46f87a28b7f11d42df53478f161dfa9a2c7c903f94d0e3fd88810f394d0608c8154a67f015402b8394a67b1c94463c8d7118e1c0a99dc7c50f2b23743ca5339919e1f223c5c8df0f154cde0c89335821e0232999c05500ae0e42998c11101194cbe20e855ea65b215c2b1532b914220023c1c06f0f0621c2994c781119e214a993c05306051f4e46787d2948f2914523808ca64b041c046532383260232990c17102fe15ca98fc549082e117a98ec341067e4b6a937c81b105221fa43ad26f10e9219e46b8866a637044c0464df78eae067c6fb53199052206a450c8bd11411da63a987690df60eda98bc6eb060a0bea98ac5450ba14c4e2a285ce908b21144708884909f239442752b38c0a4aca988c7370da21d9a987c4450c714b7e14992f4a4db1ae405b926ca55f0ce4957521189160232906d20d0796484419f834125bd4c363e5930b8f0601ba906c6a9052e0a649064809919e2022406c88110194c262a28572a60f192433c53058d961d9a456c8ad0d294b7638b833f06824b742f553038a361bb2980c33925794bfe96d86aaa5fb039c28852fb91ca21d23b6c7530ed94be622e920891171b5c3b647798ef2222a950c06f25420e9a97bc29903564b3a97ac3e124794bce2ce8572a5e30e5c2e2c305081117062e080890b894bbe0b481e6a5db06bc96652eb8e8205a41ca459782d216462cb870f0b214ba625784ab006d4b9e3a987370da21da2972c27d0cf118f6302863ca5c7183436e845d0e7a194a970c27304da18aa453c60d0c2209523bdc77b114e1a5243ec77910f921de4708876a5bf12cc96ec4b1006d4b6e25484a5006d4b663b391c1a38221da96bc6570c754b5644f88e8a5a71be43b352d18c1e184401b52cf86720f32966c5490be617aa965c7390ecd212645e8848a5931acc28d8497016e12fa963d21b11694b163629280a5871b2c960c7530ed14afe30587290d7618aa471c77b11c61d9a95ec74102d20e3a95dc7170b314ae619c83e1255d227e46b889ea56f0a0c18482e2a56b23a43b348a991521a52959c4450c7921a645088bd10d14ac634a887b117a22b2957c6a307890b6634186930dda0b6427552ad8a8215c2954c69f0d2e4aa2955c5490e8217cc0b485988ecf1d4c3b352a98e5218aa953c87511ca)) (q (ReplayFast.packedGroup 6 0x43429d550782a6005411e55058d2e1a8426f5503aa0616b42d28b6aaa072dd42ce8b82aa031b14a1154ff904e1eaaa7ec7ad118553ee04580830a7553e62388780a5771d040b492bb25d553de39f86df04a6193aa7ac69b0d520b32269c6c3098f1cac3b24393898e134c355438b87261c441c554f382f20464a78c56f02a953be03180650e8e0e8aa75d4eb01a953b627b80e8878304b405083c1036553ae3d28798a9d304b438c54e78dba1cfc32754e586621c621b7c27900624a541b794e38c4a08d2a70c57f0b8d537e313867c8f2301ac033806d043a1f5c3d4879129bb04fc00780b8a89b01ac0338011002a5132a6dc56b0b8553660908148a9af0e141bf8718a89b02e4a268140a9ab189c21d54d3899a10daa68c11b03760502a67c0a1018d533611094cb84821f643e754c98f421f6412054c78f5a0552a62c09101aa02ec3c58796a9870cf401b40d78122035aa60d48d0f3152fe311843a8ed3486c29c8768a97b1c543868390a9771d5ca5b94b9915a205c4758768a96f1bdc37f94b5a58248ec1db54b3814652c608680c6a95f12b42fa85eaa42b4df4a3c858f02ca4852a56c275046952ae13b8232a95305bca48811d0f321ec40aa521180924842a53d30b00de1ecc4208155002e111aa52c627087d528e42c88d2a943224c3a5549f9bce16746c6549d8e461c9438e8c46a9371cd42d28570a9331d34a4bc78711a1525608e8152a92703c40779118a923026406a548f81fa03cc808548d8f62054a83bc03d008200fc83b548b8e7e194aa44c4791ea1521e1028240a90b1f5c3bf54838a8a15046be5481a23651fe8d185fb234151f6a3d8c7f0e4e366aa3dc71f0e423122a3cd37d0b2551de38b8592a22f11fc88b5475912623a2a39c205043951c615f8232a8df39bc1aa8ed6a8db012402184dca8d71db4a34d2470c01519e19c9254a8cb06340a74215865608541ae546386820f2aa30c59d027a517e2a08562a8bb0424066545b8dba094432954598f461ebaa2bc6dd0d55515636c92c0a8a7146468354518ef217faa27c3e12445507635a941ca89b1e3c3d344c189321302a25c13d0acd51169859444a8934bec3dd54478e621daaa22c8710b75510ea208d6d0b5a3702a20c5a50b3a365aa1fc253072950f664f8519191950ee109841d0c6150e60408148a86f084c30e54358dba1cf422e864ca86704f4597543184361c9430e528987520cc4944542f87be4f8aa16c397071d50ae39988c6a8530cec12a542785120b42a12c28905fd508e14486aaa84310141c7541f8a861742a0ec4270c3d506e1178378a83330a428c8c36a82f47042e953a18e5a4e82a0ac2d309aa18c2a09c56328232164473540f8e7a1c629edc6dd27b5503635e940b8e5a18a2a04c68d0b9d15ce2cf8572a80f08bc315540585320f22a01c6550c9d500614993d8a7ff224c3a653fd903e1e9409f530da61a07d29fdc7810f314fe604593f7810e172a979c54125e54fd635482d0a7e7021421c53f1810214f29f7c7a30ef94fb611786bf0c614fae14293e986520ef21ddc28507754f9e37086aaa7cb1ce42ce876b248e17fa9f1c28d07894f8642d8893118e158c1a4874ca65311ec135852ba65214aa9efc28d27b14f760519220a7b7117428553d987ba4a4a9ebc413086d4f5639388c6a7a7486c2e786890ecd4f4621386b50e4615042af885d10ae4d4441e861b0ae24f3e32a84410c994f3643e85d0a7971b7c32653c9841a08c29e3c40f08bd4f1635a859d0e461504213855f0976212442e53c384c24e9a06dc29501b60bfa9e0c87d11da4c429dfc8770b9d4ef6214882700dd4eee46a93b98e924ede43188d0a76b1af421a8628a767231447353b1872e0dca9ccc6bb27314e8e21393a2a75f09fc33b53ad8e3a19643a553ab84fe19ea9d4c7fb0efd4e9e3bf87fb062d4e9632c92b78d6a4ada9d1d34111c94e861178372a73f09ac12e88cca73b1dc43cb539b82aa1eb43b953998e5218a218fc31f063a02329cbc329077d4e5643a85fea727186c9c8c55f271f217c44b538d8b5a17f29c5c54526f312642e7535f84ce4a8a9a7c49b0b9d4d1e191832101194d062af933590b621e298ac71f0b5a1d22989c77f0ff60c62987c5490bc54ade213861aa51716943a45235850e0efa915c27d0cf5487643385708a1b1a842865117881e118a889c6590e9137de2cf874891cb126490e48e180764d1a16cc6db05b1237e24c8df683f306d40fc48dd808e4a2a46bc0432455235639d930e88cb016423248cf84d6444a3b1c0590ec51dde35c8776919b18149bc48cb83864d7a464c7572469230e0269340917b18149a748bb84f64cd2459c753262922c63aa931291371b3c95b4891880a445a1ddc7570775186e301861a827f00f409f46398c0a18e210fc03f043d088601f8220843b00fc10e442b808210aa214c041085110b6020842c817b00ec05e40b9807602e205dc03b017502fe01d80be82ab01340aa4159809a05620abc04d02ad054e0268152828700f40a140d38096034a06bc04b01ad035602580d481b3012c06c423f809e08fa120c04f048108f6027823c848b013c122442f808210ba111c03f0445090e0278242828300f40a0444980a21122225c0510895111e0288446889b0144226476b8ea61daa31dc6050c751f9e47087e68f7b) (q (ReplayFast.packedGroup 6 0x3982b24d5e70b82590c5788aff1636167c7af4ed99cb2387c0e08e5e9cb3070cb244a219db21834b238e57009e28847318e6f1cb218dc23695e70dce29246f581f12c0d288602780fd007a05d451095e708f6070c77786e7262528860ba803d01fa3d14510846d10461dfab28d5e71d45593e1b3961aac9b584c0a456459ea217ec7af4edd8d861a9c1f68403059a0ea4b0d4e579dba3ba4b228e56ac97027c0745649838a3832b21d63d2c8e17ec78e96451ebd450e8a1964708f611e47af43158dce0c5276cced91df6096c7744ed984d2097c76c4a21ac863ca23fbc0fd1cce39bc72c964902fa288437387f714521e0247ec48311f9592607e8e6f1cb21b9c18c56479e323d4473296458386579ab21c1c307b5590675e963f9e9e17ec7ad563d9cce17ec732563b832658e624185caac6f3ac40da8e96ac6b22b440b83bcac670b7472756318dce3be2aa9c6af2aa5579e305860d2bcd58be57c8d7b033e32c2b16c1d1071d58ae0c4814eac53182c3068d972c4f363432b8d92ac0304840a655e7abce5804b12c65f0cc22c7ab11cc7718e2588632b8c7aac3f185c638561d8f2a034aa5ed5210f894a96305861106f608d404392a52979586e30586112bad586678587471ea9585eb0b8de30cc237aab0bc6590cbe3792b0ac5390ff9584e01580c6ac2313dc230560f95561964554560d8c2e3ac2b05c16f02a9582641887b2ac0f03ec989560580a2013473f56038e1a1c4c306860f0b2a164c2798460ac03182c3068b27964e196459055ff9d7657f67a585fb1ea957ee305861104f208d2afcd3350ac54e4e35a8427272557de758855b1d7157d62a285d0abe7182c307843a91fb1834307857908c50c5616e831491f323e447e808cabe31334af7c487087157b6139838ca6671c3438a9332aba30114ae855eb8e1a1c541c755e99dae39bc1a98f0cabcf182c30695e596462cb432b8b28abc7062c0a755e1890e0434267853cabbf38a40e08e6a944f02240a74a218c1618345108a270cae28aaa85c10d2a1557763c095b2a7534ea418955db821a14d2aecc1ad03524b42aebc277046957567558ea506a6394a743cf431eb615bc74355d384de0952ae8c12101424b42ae7c60b0c1a02240438676ab9b126c2e955cb891e5726089853aab8f1ca43b255c58d961cc496054078e5a501a983c485260d1e0e3c185b8ab871dfc4069276ab831a5c34e82feab7f11bc206855b089616ec41d8870901f19bc451880f074956f61bd95b12b771afc31455b987ba488aadbc1870b02120c2e3530784e64c1aadac40f087556ce3e481faab63082411855af82164882a4dc545293556b619f8297078956ae31882790c51438e8718fbd037641caad4c6bd086618c2ad3c6c505a506c60d89404ab4b063493c461b8e3a186aad1cfdf22ca0a9c8cc55a18b5a552639895490bfd567e02a805303d94b760d792dd035e567c1e652dd8e2e4b72acfc6a9052e0a6490553ffa7fe23a2471c8e311a1567625385e2ab3709dc11c5599a9b20dd2acbc8d10e9955eeabd8a9491ab181446a487590ea4e32acad56f0dd14eee36686050cbe4eea96ec5eb09664b72ac9c45d0e7a163a9a2c78126894bb697681af0d520f32ac1c6610e9155ee54b8a8f07c22a6439886cb0ece23a447688930ef2564c3308a910e5255ec54285232b0617f2ac9c731151e555cac18748aaf71b04abd8764ab2302841e4558f835e0f1aac6c51f093613a293fc60d24fd0f7e14683df2479562e396822f2b130fa41b95587835e52baac2d54d0c39165e2fb8596ab0716b4544558186621d041c7557f8f1a02e2abed54d0e9155ee3988a8f2aae1d642f68a89151a16b42a1930511d2216c449855f0e92107432a86610c522a42abcc749276e18e2abbc337252a0de2abad2c10d160edaab9c7ff1126231c1ad85570e9955c63a5956f912622e2ab6c8ad0f9955aea3a92c0aad34d4443d55679096225a1a4c3490f0d5596222938511d621442745563910e17f2ab0c6cb0d62148c374555f850a0edaaabd557152d55761428a64aab71954aacc3050dd5555e38f8a88aaab1cfc38c55538d961cc4330954525810c8e16682d30646031a9d8c8eb11d24d44449861d0e96084c9d847118e220dcaaa5d54b11d55546199926306e6062c0a4488d911a22daa50d4a111d1553e330861d2a9a1d2a30dc6610c35553644688d2a86f4d44a1b48c18fde2302aa5c8a50dd555269238766a58f4b1c3b35547831a170aa03c6bf280d551696386e8aa87072c6f555418a6614f40838514aa7f00c4015815d28f154f694a952ca8af0b8411e528588c6117c9429456aa7704ac0948718aa03128c3709500aa730354223879f90821e7a414c0f301761e3441484e7088d54de36f82faaa6b54843b955338ab604640a144e38d2e1a8426e44db89c61a6c26d553189ae132c355552f827e0e7440687a8a9ff11ac206814129fe10a2a96c189029154ae3eb8832aa530bdca8055278c6e08faa92c0fd2689548e31b8240aa431eb40a9551f807603e43b9457f8c8a15fc231551d831e040c908551b83820502a8cc11b036a0502a8bc36702955456248867aaa27086421655118e5a18c2a87c06d00d2139c22381570ff721043db45138ab61034214450d8a1a144a18ac77f0ff60c52a86c1130a79542e268853caa13) (ReplayFast.packedGroup 6 0x3a540db8e1e8fef1b0c1f686a705a60b4413a8675254a3b74b03467587da1a9c36188210cea0b4c13a82d08ceb1b0c35383ed104219d412b8087010601d4307860b0e0e1d9440f843b254a04d40f78edd1cb21c34389860d053a0284a6795d125a212dc2689653024e172c4c682752c8e395c8a1964301fa013c3fb81750f02214c29484e508c2165451096492ce2070cb148efe931b021c03a86a71cb24d1c16648218d861c1c1f687651dba1a9c38a8821004a009c038898d299e17b41e281b2931b01cc01386c30e0e0fb435387150c16184416996590469208630586c30e0e0fb476e86a70e2a1844b2688210102042cacc48218d860fb476e964d0c1e182c3838765103e10ec952813503de1a9c72c829d011a05ac41082bf0142533cae892d109a2045c09381950b8215ac4c6960f290a598478693fd1cdd2636a6784d1057e598cae8898d1cbe3bfa4c6d4cf09a257440e1898d1cde11ec7324e5f9e52397c7898e7b1e3209ac23b804d01fa53f43b9482182d61b0c1f68edd0c1e182c383881f08764a9409a86a71cb21c54308829d05a608d41a1837502420634968808f014e2084b3f96731e523c4c70f8f1d1c8211f4135804101ea4a82b39c1c51c5a38847138e0b08fa09acb39567f9dfe071470d4821904259d6af38f289cb3011c02182d2903f4a9409a8edd0d861c1c1f687650d4e1c54305861100ee01fc0428089011611a440f964d1cb2583caccc2d32b3208d2410c3db10421e3caf38e2d01ea02e2b07c7150e0e0a7415f80a12ba20dcc9688117290a26349fe8f0d1d8a0d54b0753fd82ea59ac9fe83daa90b1c5438383731e523bfcb35960e9cb3593414e8e591e523bfc135817b2cea0afc05094cf2ba23b2496884d509a2594cb3581271e263c6473d861701fa0134a425675a9b23b62950c74700964a8272cd64d03862634a6c8e58ace701043a3804b01de4a824c6c7150c161c1c14e82bf299e57441b98e5509aa1344b298e6f1cb639947308263069e185c0bd80fd131a5212b26c6a70e2a182c308870705a20b34ae89674903f11a40448085254a04d476e86c30e0e0fb43b286a7053a207cb2f967b02f659fc16896732d0606e47518e8f1d2e09ac07d80412c9a1344b368e9b2d0a39c2b41c17b08d2021403f80771e523bbc789826b01f60104b4180c725a2134408f8f191cf65a16373804d26255a0e044968180560522b34d30b0e8e59a2b3fc3ed026a207cb2f8089254a3b7436187070eca1c54b3e8e95036e387c15f8373029d59f6b3d965f0e2a182c3078707038a06e47088ea3057e59541b98e8d1d2e51941a786171d3a1d1c638567b9dfe06e4748481f81164a9476e881f2c0f4b94aeac3ed254a04d476e829d2bce1c5435383cb0c1618447948ea32baa08d476b834f15360ecc79755d59e521c5430586110e0e0d0c1b983db28e22084716878f2a5703d49fbc0930171207e35383ed01164a9409a8edd0d86182c308829d059a08d41a192e502f6579c7948efb07b6207c4049276a5cb579c78652a58c16183433948cf919e099c77781b91d1d233e0bd92a503723bbc4678f12a54b05ec7478e97119f0104b0341358c161834a9593f725ca3b74361870707da4a949fb86a70e2a54acb118375295a0b4c2038eab1ca605dcaea8ea50c1e182cb3c8eb1053a3afc46786172c1e088c62185c10b961f3c09a856b030e1eb40aa8e72a95b182c30894aca7ef182c361870707da4a94a9596230e2a3b741ba86a70c220b349fb8234ac4706342e5552b8c1e182c361870707da4a94b3c8edd0d4e1c5430880850112022ca95962305a20b340638235005659660a48374ac471234241849108d2022c04480850c16184414e84071d563abc7588ebf1d6a3acc13580512c4651c4b2c8e1301f212e4b3681491ce604840b88e8b037e2382b11ceaf1d561a9c38a870705a60dcc75294cf28ca0d3c7458e53037a583aa95d2a5091a120c24884690116183c30586c30e0e0fb4b3c8edd0d4a1a9c38a8611096e1374b118375046a0b342038eb11d665754752840d1d7e0a744678617044654ac2155679891210ea952c60f0c164a9421e860f0c161b0c38383ed0eca4a9421d808b1dba1c3435387150c22135416982352cef57dc1ba567586ea08d2b39c6a70c16183cb2a82d0a54b4a9420387150d4e0fb436182cd0c163b74383962306ea0decb3756298c1a182c33983511e523c4c3a3855b2c5159c67838f1d06a2399ab37c7150e1a0e32b11cedd2c3f1c3438a95f7acda0e3a952c60d0c160fb43398edd1d563ae47588ebf008211d43a3961f008e58a4afb8e53254a0d0cb1182bf081159b60c0811f0291588e306860b0ce63aac7578ebf1c2605fc13587472bce06fc7458121029201cc0c092d11ce6029c0268e3501da4a82b10c60b0c1a1d1cb114c77ac4231dab35d66b1cbe0d3c72a566b86a20d4c764566990160e8ab0fceaf1d561c5430587071d4a0dcc1a7961e8457021c115814eaccf3c642fd8f1caccb1344063560f8c161834b078aae9d83099412f8ec0a90b52141115663808200fc765566188f611dc799565facbe070c0dc8e50acbf397c0da8e94acbb03d407e8e24acb71e043be878d29bb1e8ca6e56598c1618347578ebf1c26394c75a8eb1038e12e456b965795a61964568565589aa10f2b29c03d0082)))) (q (q (ReplayFast.packedGroup 6 0x96413291792336544c32484852755544e030914f04ca466ca8981932dcb12442e55513a322544c8ca557780da095c2068447089610a431985190cf2123c8c95513822e5b3c86180690ade05543d7882d0f461e2c030914f04b245e41c1826523360cf4abb96f1231e1034b72806d00d254cc2ad9512ade301940198eef091610ec21b8623096e4a5438c9081025e43a48cb96ef89aa3f1cb76c1bb2d7d55de030914f04b245e41c1826523365b3c861806900663bbc1a195770e5a0dac8409533231e5ba6245843a80c35b3c8618069022e00cc030873f07061d048bc825f23360eac8ca835f232215bc0aa87af0f4620b4b74834306ce4204a9996eba9aa463ab74c06d04ae00c411a86130c4e463c206842d0ab65b96af1908086bf12142314061867a095c0188eef06be01849fe8718ab77101488a40618e1204942a6812f210243a403085c123291dee11895bb0469018603496cf2186045c0a987af0f4600ac03083432a6604fc8c781b5222a5b9c8cb406180d25b3c861811702a61eb43e287af0f16019412b802b006208c411a829d0d7e18a48cb8061222a06d40fb952b0bf63f1c8c9919909a2121c3bd4061adce0184b7256e783765b96b6f8fc6adc73f1c8cb96df8212546626a80c686bf0cf4b6790c300da01a412b8117005600c4777836f21020d7c11a86130c4a189c38c918f0a9a04bc87481530f5e1e8c41683ab232a156ca8c94d1085e4454b6cd6d91f8d0eae0c996e086bf3bbc1b7908100660d0c1af83ab0a9a53548c796df232a5b8624885c6adbf5b3c8618069022e5b76a9996d1aa421e82b67c2571dde5b3c8c38381070a45e412f825923364d748a756cfad9e3bbc12e826304d645e48a7919b07125b42b6dc027003e121c99856d9896e5b5e08480c6adab06d488a56d1acc654eab67c11f2d9e04a41ba872d2daa466c1a196d121014a6609f929903e95b4612b96d10cf95b3eb6a919b2d9e095c77783810e7e45e49ae8259229d5b3eb67919b2dab097c13596d3a2f20e048c356cf8686047c840806d00d2095c08b802b1dde5b4ca9d872d2d9e19e2b69c11f02521c141c28374ada301b4034811700565b3e0428485091e12442459191232646548c7855b02861e9c41885132d9b12dc25c96b7818e3f1a9aec12b006254ec1af94e28ef705e401996cb022e05043d187c70f4e1e3c3d0806503fa1e540328ef11dda17ec8c996b723360994b6685352bb6041c7e3901f012202e405d80d501a61ae424b86db05061dec9ae56cd8f5a1e5408b84e509f613cc80f9191292253c4b6656b7ad3a043429996b71f8d5b36861812721d15b2e2ad96c9886e463ab63c40f08fe10dab62c4cf0a695b0e07c84b901755b063a396bcad7f024c05d56bd880a461ab5dc46d088d4d260b7934902a95ae613f808ca8b320343da4c6d82da516463656b789ca13ec80f96b5812203b406a56b38f8e07f2b58c09f0202031ab57c27924b95ab624685c8ac870484b2154f980a253e2b55c01f004e0232b54c01d004a02321b4d29502910d7e1b4835f0e3153763c594dcad4f020404285caa9b701340b687730f5a536c0aa56a5882210e2b51c48d09e615e422f56a189aa10dab4fc051081a4ef2b4ec48f0a795a6e207911708be5a6636e864eaa3305d4a8c5697814602943555695891a061c2be85c2a9ab122ca6a569385c2034aad8c26d2b615a4627380d4ad1f0b74069568d8106022c064802f086d0f6e01e83daad1700f40bc847907b55a26206863708915a1e080922089fb010c084808c89e313c427e86aaad0b123429e568388d610342238429105a20e2269c3ef09a514062fa85e285e7140428386aa85db0bb417986aaacfb11a4042882b0a2612dc063567b82360d4c09f5675854e02f2b38c0870112192433d566b84ba0e72a6fc48b29bd598e312837aacc31dfcb29c80d073959363f08240ac93098c1ce5647805e03a2b21c18d029158a6282845e94970214525560f84b208141105459a8b20502002c83b2616001422355dd81f65772b03c1f725320502aeac47f0a0a4f1a6ddc1131b7556661778255005a03a2a5ec04108ea4c2aa42c48729a53de604c80d29197232c7bc81b91f054ff639587290469208641081c5037238429aac56f1d114b968a181b92ccd4a8605392d0a2873a742fd8e9a9dbb3ca40dc8ea29d8317ec7834e95acd63b1477f83551cb539ee0778e469caf1b9c75a4d898cbe3622694c35102ee04fa637c16d18db04640a9498d8cae34a2467c60b0c1a31b4638865f18dd207eb308f3b08e63d4240ecec126aa3b5a3fbc35528e519d60be81751ccd0f6e98587a7028104d61f6829d1dba04d4952881f0cea1fdc4c688cf25ca05ecb3a95e71df63a8c07d8e571d1239ec1ed881d0f8e07d273dc34306a2397e5268e6e9caf05ec08e8a21a97a07d2467c6c307da183c30587070eca10ec14e965f2cf659b446781b92a162882467cea31d2e39c47478477009a233c373950b1d3528867948eef1cf63c64b3086e7009a233a4c6c7f70e2a1a9c1f686750796183c30586c30e0e1d9440f843b254a04d476e86a5057e0dcc4c6965f2cf659f4a328f291d2a3b247898f1d0c2e1d1c66b819f1baa4b34a4f8db6931b3b7433a92a525ca0c84aea47f78cea4a9409a8edd0d861c1c1f687650d4e0b443fb967d1043) (q (ReplayFast.packedGroup 6 0x172a09cd6f50f4102d60fd914f210202d409c813d29625bec7e381bb21d2465c093812f025a430c0a2835f2dfb4654323c1910b950d7e0a2804d007a01840198eef0ab65b2c8c784cd0876464c309862301f211e438c930b0efa1ecc3e8960f22f2191c3a094f306be4642b7dc02b004e042406394b3232a156c8c796d589aa465aa59c4912ded52c609c803d00c2045c0158033222a06d40e090e91f8e465c09394ff218601340a28223232a5a848c782f5232611cc98587b32c1615ac2e042f5821a1344a5988d68447156cb6584d5231d02d60fd914f210200ac17a858b218602d488a81b5038243a47e3919704464654a7f96d508f211d48c9918f099a52c2b6ac16d2d7b0134b03c03d00c25be2a7fc0eb01fa533c2689192844705b408b85cb2cfa064c3d791870f460d4c0a140b5a1020bd42c590c303f6453c05a96ab04464d762e59194844704448c980eb02da013401e8061022e11e498587a702860d4cb5e40b5a10207ec17a858b21864d747e3919702da01348a7803d00c2045c0408191031e46548c3835302861e9c3ea80b5044651cc30991792aaa4c1c8c840b580c202d498594bd08f2463c8c982d5899a14f2165c2cb0d3a0b529aec16d229e018408b802b004e13f408492210322063c46b829d232a461c1a981430f421e9c3d687d528e645e4941864929e646422c5c027024e43a40da81bb222a3f1c0c184fc85eb02142348485091e12442459191232646548c78179028a430c09382f52daa43a20a2c491232a05e4242919108d2045ca87814485eb00f4030802b024e43a40dd8fc703ae031c80f84b72df507ee840803d00c200ac01381fb2186049c874858b2c0e44540c1935d29fe0bd40dd8fc7232e13f408481d7018e1344b738485203e12dc8c9918f23225bee079969ea9ff060c01994d5231e156cb72919485eb42040fd90c326ba5b74b0391150306162c03081170056009c00f82f507b6463c075808d24ba123c8c8919329fe03e425b96b6a6bb3bbc0bc8177232a461c9ae96eb8b060eaab6ec03300a2013c8c8917902ce12143248462ac0f00ccb7581fb2186009c00f96fb2c0e464c247815b82b60232b03c1fb2186049c87490812c0e46540c384912db9581e07e81b502ea045c2ad85fb2c0d5bee84081fb2186049c87481b502ea162c03081170066021404080eb2dba46542ad83db00a2012c8c8901f23321634b1456dd83f6430cb51c5c70afa46622c5c1fb218611a42c5919105ea463c23a9195030e18962c085c283f700cc0fd919105ea463c312847508e646548c9951bad464662210c0910382019c3c587a301761084a8d54ed83220444b55462583f64644840816d009a00f403086252dba53b2b7cc7732deb1eb4b3e54ed82da013401e8061003e4974b3e87b329da4c2ab3ec11702a553b60c89115090a03f40779193203e4a1627b853a8c4b07ec8c882f5231e420401891952cfa189411896f50c42184c2ad848502da013401e8061022e00ac0198eef2df210bc415882d0f5a1df4a7682bb018e4a142b58154a9db3f1c16880f901da0a248c994ed203d5be601584b7018e3f1c25c969d23255bd60b6804d007a0184b6ec11701d654d2b67c08109fa04447e384b923251896b3e86250c2642040fd919105ea463c2ad816d009a00f4030802b003e0d0c19b822f2a660dd43d38831261610bc07584b724ba03240c78fc701ea4452b3ec2f5231e42040b68117006208d41a196dcac1303e48c9557782da045c018840d0ab65554a998343046a184c216950f1055555608b87a12a1f1eb4a7841fb83f6162e23582f5231d07ee840816d007a07ec8ca82f5231e162c2e054e389a2465a2c5c40d092201340308117004e007c2b581552df21ebc3d98633105a20ec985844701d613940468191222a19e407a80fd0c263f1c8c9842b096e576a1b7c7fb08950bd601994d483f700c401996eb29e61ebc3d1816d2b7e54cc3098343046905160b6804d00c200ac247848b2326463ca8f967d1f8d0186b6790c300c2461c135919b028a12148c88491232a15bc245918f081a123c8c9806900ca045c0aa87ad2a1e1f1480f919903b644542fd81fa828b01848c3826b2336098c8a7825d22f25b3c861806d00d2019412b8117006200cc777858b024204941b790e90e0a191caaa82d70e8219e423186130c42189c8c8918f081a054c3d787b3105a1e6c2158f79096e407c17a96b11f8e0b4425c82312326051408396aa8b1701848c3826b2336098c8a78257006200cc777908129aa463cb7a823529c6184cabb833d0b16582438c87410b8158260308eef0e1e4a7a2c5c061230e00c419e826b23365b3c861806d0056009c00f80331dde4654adf919106be4df43a0858b0b2556fe2ad840d29e658242165577806601848c38263229e09ac8cd94d5231e420412e91792d9e430c03486330c924644b7d91952aee15bc1cc95beadf700cc030918704c6453c135919b29aa463c12e91790c92464420686330b825b3c861806d00d2045c2b596f9889621043db8154adef064427e56f580c20cdcb79c72b06e955560188255067a5552b78c2bb2a62031aabbc40d00da01a4abb95330ab6184c3d38831085955de2b7806d00d254cc2ad87a10f4e1eac41b883110e655dc2dc55138bf6464c8cc848109e6117a030c061229e) (ReplayFast.packedGroup 6 0x7ec840803d00c2045c019886f230e063cb5580eb02061df41ed901f0f164fea437d19108fe11f4030811700661d1c2dd96cb10de464ca99c4cd232d21be02688728b77050443785baa9e70b54861804d00d6466c1d5919508fa07ec8408061022e00ac019953329e61ebc3d687a30282465ca8c8fc72a3e464c24384cd2d9554ee015951caa6711f401e8061022e00cc04280eb0212040ca7c83db1f8e407c3c693fbad960244278c4b701750b56861804d00d6466c1d5919508fa07ec840803d00c2045c27891910ade4fec8c782d501d64e6a9fdc3ab232a01ac8cd847d210255dc8a786172b7d0b569fd9193090e0b548cb551d899e031a9fdc02b27f653fe7e394edaa32465a9fdc06b23360eac8ca804d08fa07ec030811710e7531ca8f44f1a18600ac2788085090211fc8c9918f2d9a4664439927d81fa191488a487387564654840855b009a01ac8cd847d03f600f4030803126161df43d3882d2a6610be21783430c26185c11a914e8c8b03cc0ed901e89e3430c026806b23360eac8ca847d03f64204278856b10e6191488a4873807a01840158033036a0704a5990e91f8e465c8c994ff044617ec3c1464589e215ac861804d00d6466c1d5919508fa07ec840803d00c2045c013801f02aa1ed43d987b7101a4c2c43980eb011a063c8c387470b7604f41d344f1a18613c4019804d00d6466c1d5919508fa07ec840803d00c21ecc98591990c47117c2799629232603cc80f44f1a18607ecb3e43ab80d6466c322919308f6188c88a80fd09e2464424181fb210200f403080330756117c27294ed2186049c874927d203e012c9fd9490a9db03f4b5e54db80c2045ca69c04d2a6949f628291988c8b13c48c8848300d600ac0198645020e13dc23094f701d1191631184f1232207ec035864523353bc621b84b7099e53147e34645a22a407c077804b006600ac84094b3090601848cb864508ee534c8c74645807a4c32278c645232613c48619695233113c601590810c4644543229193296612340fd806b2336018408b8027003e00c477794db01d603d4077808d1f8e054c80f81930f6a1ebc8c387e10f4604fc1a18353229e49f411882bb09e2592c16b94ed05ee3bc2a76c48d072614d2a6dd08100d6466c238805103f6581aa59c1c11f8e465ca58c10d2cc93bc68bc86370485191631191150c8a061c77890c28c8b420401e805100d6466c238806103f6188c88a80fd0efa20b498587a7022e00ac01886452d5612248c7840d2d9a10ac30986171de2453c8618235024e0d0c87481b5027d3bc6028806100d6466c23881fb210200f407e96f88c8b02143224829836a07da322c6452186059c2e1464580d6466c23890810c46445407e803d00c2045ca6d462383f601ac8cd9081007a018428991930aae46442aed19903aa076c874901f01e6026427394f90f3203522abd199090606442bc85c28273049c874803d00c204e40eb901f01e653e43cc94908a271234a7641fba10205dc8c381752b7504e62739199016b078c80f406ba102009c03580b502ea05e488a94b3232902d605a81fb229e420409c91950922172c0c381932186461c1a9811705475b4409f413980d602d48408061022e00cc04b81410f421e9c3ec8831027212dcb6a918f08ea144c21784292322184c00c8485260e19e48bc8633048104e684080b5296201ac01980972c26018408b80eb021a5a2c8c940978ab6463c8cb848b2d4101ae84080b529623f1c04b813900d646540bc8645022e05043d3870500c2188c15196ab232a03d407c80ed222a464c80f81830aae15748c8464580c2045c234848f2c120f6a311c11702f205043d394b100c203ac151d4bd231e188c33e406b822e00cc24894bf231e01ac861816d02821e843d682a2875715e48cc42a382da59f2035c4912962018408b8027003e061c04680eb00d60f6c23595b7232101ae09390e90126007c2488027030e0234035817502ee44548c394ed2d9e040c1d59193203e15ac2c09191081a20a209cd0811dde04e40b6817902ee430c8ca91872dd654ea09ccfc7012e02d48408117004e007c0198141054603ac07a80f901da44548c9901f091e53b40469195030615748c884f70272155a2aed0c30f421eb4a794557804e007c01984f708be076ca9f42a39f8e025c05a8117210252c40fd914f00c200cc1ed8469054612dc2ab84752d91155e84081fb229e02d47e38097054612dca58811700c20f6c23481410f421eb401991952d9211a40198eef08d646442bf953b2cfa430a211c4b708d2184c2118439231d0a8ea58811700c20f6c23481410f5220343d3878f004e007c0198eef0176024c04890e9203e049c097812d21861c6415191950afe46442369193020e02340c99187055b0d4cb2442a3822e01841ed8469028200ccb4595552326464427b81398c8a118204bd4b1016a07ec8a79081007a018408b802700663bc47768eef027246540bc855b0aba155c8c79197091610ec21b8623096e13348c980f908f24c2c3be878111c21e9c3c58853055a0a8c09f80bb06a60d340498091012e461c874901f025e04b4a8e8719222a1cbc2fd956d0a5a1b3429454b1809a5b748614139816a07ec8a7813921010d7ea9d85830b8d04e624881392186061cb51413982da124408b8139027e0d4c8c381458326))) (q (ReplayFast.packedGroup 6 0x464c29a84b70176538c7e3406b80c2045c019806b023e430c026815b222a05bc27e91930afe407c07782d5232a162c0868fc7007615748c885bf2c161ecc985846b0a26463a2dfc56b1495157627e919305aa4654019951a85ab16fc0ad91150afe407c07784fd232601ac08f90c302de0484874804d00c2045c019855d2322465ca42918f008211d4a5e87730f661e5416a464589ca117a2aec15b222a15fc80f80ef00d6047c861816f009a018408b94f10f6652f42ae918e8b7f056c88a857f203e03bc27e919300d6047c861816f009a018408b8481091a121c8c89195231e53c4a5e87b28aff13f48c981070afe3f1ca7196b08aff01ac27e91930b1646542ae918f023e430c0ad911502de0484874804d00c2045c01980f5036e15fc0fb94bd0f660554a78856b2a2646422c5c027003e0634246808c8aff15748c7804100d6047c861815b222a05bc02680610f921f2c3c094bd08d246540c696aa8abb13f48c985578066144ea42919689fb056c88a806b023e430c092812300c2045c015803302ba0e9c7e384fd0082463c289810129d9144e035815b222a03f408f90c302de04848748117203e144c8c894c10755144e27e8041231e00cc23f843709fa01048c7811700c201ac08f90c302b644540198123024a05741d396d51f8d13f6019806b024604940ae815b222a03f408f90c302de536a214c48301190eae04c969082bb11a423d846d233605748c843a7807603f40b794d282bb3bbc2398479231e0eac8ca415b80d60494091802700663bbc0c4815d2326056cb5584fd1f8e0e9c23d847308f211b48cd918f232a46441d5d4bf0afe1c621d3c12121d2047c8618103203e024c01d80eb009a01841d391912d221e643c081732c4646521d3c12121d2047c861803b009a018408b80330aae46540b987730f2a1eb416ad49102aa13942b5845e82b7056c8ca8483232212248c780410922466c0ae919300d6047c8618405230e05c4030855c82b711a40ae919300d6047c861804d00c2045c019817302b6464423f918f00820b542b591990c4654d216ac041023e430c0b9804d00c2045c0aa87b303f64c2a0adc06b02ba464c16a918f023e430c2b7817308d2021402680610056056ca8f94fe85ab047c861817308d2045ca878041023e430c0b9804d00c21dcc0fdc645233105760358189023e430c0308027003e144c0889195011a05cc2478481233646442b7815b100e58ac1a196c1074e0ea48c3415b80d6047c8618117298d01ae03081170056009c00f9081007a01ac8cd81fb0756465423e82d5024e43a4a9f815b030605748c981112db602348c784810ab64644028969f07b612dc0dd96b682bb0b540ad818307564654840815d0ab6463c21480510096464480f847f02065aaa214c02b21020b5409390e902b60eac8ca815d0ab6463c8cb96e72a7e01ac8cd847d03f600f403080330efa1e2c214808502125b2c7e3842f896e5afa214d08100560b5409390e902b60eac8ca815d0ab6463c8cb81fb00d6466c23e80612a7e00f43b987950306009c00f808d2a3211fc7e3919101265a4493e415d82b654fc16a812721d201ac8cd83ab232a11f40fd9081007a018408b802b006205742c581bb010a3f1c8cb96d703ae546425b901f231e012c985877d0f4e20b4217814282bb0b540ad81832a7e01ac8cd83ab232a11f40fd908100c2045c0158027003e0f6c0a080510096001c00687a72322407c3c788310206023423f918f2d865b64214415baa7e0b5409390e900d6466c1d5919508fa07ec8408061022e44540da815b232617ec0ae918f0ab616fc1ed8747009e5b4a0aec12721d206d423e8061022e05741ed80510096464480f91990b1a57520aec5fb024e43a40da847d007a01840ae847f232213c6028934482bb465c2fd812721d206d423e803d00c200ccb658223096e3f1c04980bb0f1a1e4ca7c8855232214a4272845f0b1a46620add08105aa049c8749115036a54fc035919b0756465423e81fb007a018408b803302b63f1c0498907090e05743be83db0f1613c4b65415d804e007c01980510096464480f84f7020e117c0ae808c920f54fc035919b0756465423e81fb2102018408b918f0ab6241c1ed415ba1020b5409390e9222a06d4a9f806b23360eac8ca847d03f6018408b8027003e0434a9d918f0ab60f6c02891910902056aa9dc10d2a7502d607780b4aaab078c8cc553f85aa4664a7ec1e3203e03bca79c1d922294fee27d9198a4fb075c80f48738ab6463c8cb847f2d8e088c26696091f8d21be8cc858d0c450b56035919b0756465423e81fb2102018408b80332186013416a886f231e156c1ed94f30ad615bc8cc91910c47188c240927d232521be16a90c300d6466c1d5919508fa07ec840811727f621bc88a887329e70504a7e87a090e711f4a9f93fb009a53cc439553fa7f6013401e8061022e121c8c980fd273553ce8cb847d007a018401996cb044612dc2668fc7232603d42fd951f29f24c2c41b878d10a621c405d852d0b7a004c32f844a90e7465c23e93fb009a018408b8033232211fcb638223099a3f1c4399192a7f7013401e8061022e00cc2b5856f2332464423f845f0c461394279878107b6464c429859d2d9612dc294486f80565b8ca79919108fe0b54861804d00d6466c1d5919508fa) (q (ReplayFast.packedGroup 6 0x8141a994c90285025e0ad80192186047c840803d00d6018408b803302724644094815d233609cc13c827f22f2453c8c3804f06a6025c0a186250f4d025e035815d233609cc8bc804f0272464417a91950252056c00c90c3023e420401e812721d2022c030803310e6025cb65877d1f8e12dc3c596ec82bb04e48c8812902b60064861811f210200f409390e900d6022c0308117006613f48ca815d231e108c317827704da461c8bc8747009e16ec43996cb0efa12dc8cb878b2ddd18be0ae918f084613f48ca8139232204a40ad80192186047c840803d024e43a4035808b00c200cc8a7862f10e65b2c25b919709aa3f1cb76878d0f4a1e04b3d804f230e09c48bc462f82ba463c21184fd232a04e48c8812902b60064861811f210200f40358061022e00cc0a085bb0f4e1d1c8c3827122f2013c312c86f2615108e00c90c3023e420409390e900d6020c01581bb29fd057600c90c302ce13f48ca80192186047c840855b083a195409c919100d6022c019815d0aae1c146b78747230e09dc8a7862f0c2e35a20aec4fd232a0064861811f210201ac138826d230e453c1b8874706a63152094c019218601ac043808b0252466c23e8625232904a60198019218604ac094815d2326019c0ad811f2102049c874806b0106018408b802b04e609e413f9179229e461c1a982f5232a141c0a187a70f1e1f54a39960f053a108cb7684751f8e463c1afc4cf01910bd600c95b7218504e600c90c300d6021c04580331dde04e4237846b08e246548c7919b297e0d7a09cc15b0032430c08f9081024e43a4035802b0ce245e41368273233620c40da81bb222a465c7e382f50272464a418d1990032430c08f9081007a0184028815b00d619c48bc826d229e09c48c3812721d259ec3d394fd261519c6338901f0032555486146718032430c33880ef222a07648cc46718032430c09390e9013201440ad811f210200f403087810f325a4c8c6415b8032430c08f908100d6021c04581792d46465200cc06b010e022c00c856b02b605cc2c54623a8b2054a0adc0190ad601ac045808702b6162e2e191948aaf117cb4c84628a2704bca74415b803215ac026806b0116018408b80330ade46448cc845f0c4613cc8c9847902b643a40909081007a54d2115c0910455056e00c91990ade4644019806b011615ac22f9629203e139431181172982524200cc15b222a144c00c91868a2713f48ca8173022e05543da880d09fa46540b9806b010e01841ce83a506861d1c8cd8279229e0d4c0a790808a0f01ac04580330ab65b2ca99918e89fb4fe4035436b82464af2115c0ed017500668fb806b04e245e413b914f040a09fc8cd801901160184019836b0f6a1f84120952328ae18cc8c89611203d00668c9801902da42040b8918702b64454115836b822e0562115c06b04fe466c13b914f04e245e404580330f6a1f5c115918f0c2e583c1a1962a845758ac21b843b06d607ee35e862a80330134035808300c2045c015803303f64204091812502ba00640aa87b30f5a4c2ca8f803f1f8e4884115914e85ab0aec3554019806607ec8408123024a0574035808300c2045c01580f901e63f1c80f92212d620a7425b81550f6a1ebc3eb882d05aa45e41368273229e466c8cb9519231e185c2158019043d0b5608b80f3203e03e47e38eef03f642040aa87b310761ed43eb87e100d6020c0159221053a021c03082d509ca465ca8c918f09fa464428396f1229e51cc1a1814e89fb1034b5d42d580d6020c015922101160184019964b05ae0a2412188d70c6609e4230851283f7056c88a81fb05aa01342ab87b3007a018427e930b231e01ac045803308f611b48cd919108c219c4b7442d5807a013403580610066162c3ea82d509fa4c2c8c7847b233609cc13c827f22f2453c8c3820506a6088430996e885ab03cc80f80f91f8e019c2c587d51076056c88a806b0106045c01581550f6a20348cb9519231e0b54418917885ab01ac041802b24420a742728eef05aa453c13c96f12336141cb44919085ab01ac041806100560814483821f230e185c16a490786a651cc14e9220906301ac045827104da09cc8c3914f23360d4ca7796fc8b171ecc2abc11702a90b5613f919a82b701340308117006605bc0ad90e9025e04b40909081007a0b548c980fd02ba4e6a217c7b302a90b560ad90e90242420408b960b05aa53ec03542d582de00aca5987b3007a013403580870116018401984e527f6407c0778ef12616463c23a935c82b7056c80f82d5232610bc9fd80f50aae3f1a2bfc205047915761c980c68aaf01ac041808b29c614d2289d1910c6e466a217c2d5232601340b781172c161ecc0ad901f00d601842ab918f00824c2c235919109ee53ea16ac04d02de045cb0587b305aa1ebc3c5806b0116018401980fd232e13f48c796a11f8e10bc21b44fd808211cc98542d580d6020c030802b006606d40db90811f8e465c091812529da031c8c784d10082464c07e82d482b7045cb0587b302de0134035808300c200ac01980ef02b606d40db90811f8e465c091812529da031c8c784d10082464c16ac15d2615056e07794a909ca045cb0587b30f361ebc3c5816f009a01ac041808b00c200cc9a4919902b6464422f8579232a17eca5e9193231e465c266853482b70264041808b0756) (ReplayFast.packedGroup 6 0x4fb4a0396f9891610daa0dc72d28355bd637f88acade302dc35c82b2addf42747ee81c122595bae0e3912cadcf062ca6c56e3851a0ccc1f183caadbb077c1c756db8a865b6624d85d4a6071b3498156d58cbe1baa922c72d24895b4e05084dcada3229437656cf8a865b329c4d35110924e22aa7c6af2a9d3e4e0e181c51f255b3624c85d4ad975a5c06356c982160332b61c41108795b0636786eaa48b1af431492450c555af61148036ad7758a4b258436ad6f1cd42cf874cad47016422d8036ad430ce495e937504e20952b4fc10d05e954de1299536a87f1cfca1f569b8cbe37eab48c2d12d620be2b45c2d12d625092b44c05500a607aab43d6c72cfb18a4b3dc4852b55106620c8552a86750cc63e52a98e521aecb25922b29524aa2b3ac67b0c5556aead5867b0c51592eb14808b0916592ab32d33f006d59669708254ac9708c431556498d660acaaf6c62b245218c29d5c62b0c62122c91493ab2bd9088e38f8222ac6b039c0f4524584524912b14c6312b5608c2b0ec7310e7235ba97ec6e125f9582614983cc8d2b126434a88ad263221ec46f53bfa59615149df88e6ac0f028406554378cc21c74357954b2b8a0c1447594370599498e19996070242498ca558374ac0f0cccaa88233010e09dcb2c55c784fe121433e47118e0a1c42adfc2530e7e53dc1c68655072e1d2aaadc6df05f6556c327531f81ba1432108c291049a084227fd4f72412121498f84ff0bd156ee57c8cfb016e2dd2adbc4a70bcd17962f285e70aa256d62598036861b0944108430b8a9e12c42f142e9aa965714185830d11d656d43f8804f00960ba2adad5c511d64d4430d88e91126552c33087312b6a1d240bf94bd101649daadac6612b675284ae255998eae58d2ac8c27f0cf9552e36586af2b8a1984aa5558b85064dda98bc6df29ee094c32a9316ab130dec1665577a41253dc22fc48508bd55c635a86af19f155b63a986d9050e0fc4456881710f60efc38085d4aacb55c4375555f816e0f5c7de40a38196028cac8555586f6430aa9fc32907a2557a6c4c6611b1100160268004a42b17dc90a54158d7a5052217c46f085d10860ba8420aa5f05dca9753bb8e764eea9c1c0592705538e39694e2a33311f48cc5349823a4d22a9dc46f2b7d0e9e08e83a6905305bc41455338dae5592a8ac27f2a2952de34294b6a7471c8c9d141f9807a07e246ec26d11b9502e0b9940a830701540c14671875219c2317c5ed0c5d54ae0bb967a875703cc1d5552781ee59d2a91c4772d11547e23f969aa9e305cca7847f784b21fdaa8ec1052b31531607694c4aa37097ca9354e1892253829d6c7332759081e3048206a527121494951f784f247da27ac48509e9162e247922a87cb0f942c5415d89520572a6fc27929bd14062568500a8e70964a39461b8d5e186aa8bc1b72a55544e0c5951691ab1b4c46a545b8e7e516a06bc0ed01ad51c613a9470a92703cca49548f81fe523a9cfc737273d233639b88cc918705b446148bd8e6e22f218bc0f1062e1fceb0e87f2950755ec541550f813e5a1aa7fc18929b153f623f95b4a9e70404b2554ef891257ca9f6c72d27d94f1e23f93c6a53b11fc94e5287808e4a1aa76c6e101ce0c0a437c33710dd53a60e09086a9c708bc9f684d52b4d534e0cf85d2a9835b1c32654bfa97e530435694d31afe1ca41f687651b061ac46798af10bda35cc6c28d870e621a0c0cf94b318820ca41e994dba4d60ef2a69c6af1b05532693783bca98f470496054c187be32a2a5fcb6f0d66360aa59c3310752562a991c27b264552a613a8230a94f123c13e867c83f710dc0fd843aa94b11e407f8772a89b0434066540b8ade04740aa442f80a215bc002d4a7000a000c21753fb809a05cc3c0535d8462502c119533184be185c987c205043d16462fb8590a5271924230527d8dc2143a92cc48b294947de3138234a33309ac0bf8780a31b042c17a4791a89a1e428bcc10d09a2533a861c6970d460b32778c4cf2d8d36ee08380e886bf04341af4c6d84fa36ea483c0ad01561aaa439c1110a7913d632084f508c121c6086951c90df0cd401b4831881e52123c9c1070a69060e0c193308f1f125c25d467186625622322c48108c118ce07795b286031e543d680d5001e054a17cc3010d460be2173c6cf05cd18be25386c102521c243b246258d76571a2ddc70b0ec9162e949872b24b1155e144831b2b820b42283c8ef0ed904e609c84d889fb183c30580890875108e1d4929087b71c2c1c743a582120bd6050922084471cec2cf93ba82bb030414780ae82b704f484d41398d8a488426d41298bd207542f140b5a4364e1204bc5f3261d01ae08c8c6c80c34c2c43885bc803301ac0458087012e15ac2c580970ad6056c00c90c3023e420401e812721d201ac0458061006604a405a85072d9616748c984b7232e088c7e380f92dda1e343c9878110aa01442948645232104a62378129232102d60ad80192186047c840806b00c2045c09c919100a246640ae814107b61ea405a880d222a0eb48c383a52a5e5b041a9919b04f2453a0aec0192186047c840812721d206d4a794139812e00cc09c806b011615ac231824b00d6022c01980970ad6118c39f8556827300cc00c90c300d6022c04b856b08c618cc0ad811f2102018408b827304f209fc8bc914f230e))))) (q (q (q (ReplayFast.packedGroup 6 0x1524a3357b59be6372cba385ed1bca1d5c39887290d762c6468c97b518ce04f41e983292ffe6006bdc92ab02d25b1cb43963b0c5219241c557ff9b5a5ff62e097fb8b3e5fe678d974aaf6b1ca458c860b0e3e0cc41d494b325125d841b98b95026636b410983d5050a15042cf97b5246d5d2e38f85410b3e1e1c99643478cc21abc398871f11d623a4ba59351112618741a3874aafef47042e857478c4a3792332c3d10cc9378e6d497471bc55fd647588e9114a216c375974f0acd504e2a1871f0b3e504c96557f3918e21e42e757f18ac64cd42e7574b8cc2180c39887530e3e23ac474935111265d2c46357efa5fa1f3635482fe8ccf195432f94f71b91199619482850e621d4c30186b704361f3438193510fd6201498c943126ee0ad41ac83b70cce199407b839b07e24e9abf6d28707155fae1de8539111d5fa619883a9071937be11d82532e7e37babf3c29506055f9647392392a7d5d3624d974c9ab7150c09e871f0652067c1e9835b0baa1a4c3468d5b077958d62fa9634afc7039c0f55339a672055a90ed21d11d15f8635182d0ab7f224c29f8717285656fabefc24d07195ca638b94c3096217aab2cc85b0ac54f669ef83392e520f741d4940127b21c1439f95ad078e498c34e83752cb259b41c557ddad4610cc20d57db8e3e16cc1cd874cab6b0c2cada85e2afb31b5c3b3542d8cb223322b9c54110ce224c2b9942d2d6d5f5e32c9430afab2b84a1a8b168c7b1b4431e57d3a5f6507abe8c31b08115f3e1f89454af9b0ce497657cba46656b412a572987be0ce41ee83a908460e34b369728a85b0544a1657c98b2658ec2cc55c3850e0ef23a2c2672b850d6e194871f10f221fc43e885b0ffe4c642b1835b077a1d1434788aaaf8f067ca0f57c58e6a167c2a08867112615c49e78df6af871c7c2a0859f0e6a3c6c46352f18cbe2f2c97886eaaa6f0a2418d9536af831abc45656758462592cb3a551d84de5472bdfc26f06495ef6383860b250e0dcabddcdcb2e7e3722bd9d7b3184930ce144971f18664e1447488670ae21104222920918c95ee63a0854902d217cc2c954c38676530abdbc6a9096212cc72c8036af6b158c42f87ecaf67319c28d8c32ab7f56fc6d557af895a5ebabd8c7611fe95ebe2fa85e6a52f17cc94b5511ad7a5442bd6c59f1fb55eae5a58c89157a02dc7ed80cd0196581ca2e8081005643bc8958149036a426abd4d66d0b295d862a487412f453c7678e9760af4f011c0228378af4b1b5c24b94baaf471caca725761aec23f6abd0c5490be61d040b492bd255658ec2c9579f8bde134abced6012c0e3e3abcdc0cb2c0e0a649675799a5b22392bcbc0e705f15e5629f87010a820edc6ce93190e8223bc38c92e70c1a3722a51d4a30ac55e4e43e88e4aea317b43b25665918e21dca0454b78ea652daa36c6c10672129cba881af0bda0a6414b85e70bd217d4387854f0aa251b4b3257918e7e3332bc7cc010cc22ffaadfd5bf17d555d61368254a493182c3949248a96f52dc38188c7263223a4aba54b78d1e52dabc6c1eb03ce029c074578b812203b405e57898912172abc3c7090b3151b603f80790a7651b2bc2c197283d5e0e25184dcaf0308ecb9f42a3823205b4151570d920e5c327cec1c71f394e569ca941eaeff2284b9f5717973a19645d148758a3e21d49b155c7ab8e5c5abbec6550cbe53dc6f1570badca1244b85577b8e6a525c6fb577990ee507aa11c6c3026a508abbbd1c70ec247e2457c8af0f1d5dd639486bb0c615dce2d6871f2e3a1984bb993510df223643a456bd8092011c3185511ad7a5442bb9c71f084e4e44b8e532f8e3e216c44987510e9a195437c932f0c514e8e2a193a2aee3084c1ae57018a825c02bb7c4a709bd5db642484baaed7059c2a68130aed31cfc1c6542b8c0a50aabb3c59f1bee5d96ba7855eaec71d049bf5761ad2e032abafc6a50e315bd6b7a83bcaebb067c2ea575b8dba1932bacc86f0e31556e2a0940289ff55dc27f830a834b046c0d2424f849e556ababc47b0f015d560dd8fb4aea704f44ce5751835e4b3aba7c655083a18a2ba6c6db11595d2e3a485550c355d260da85628fbf015c02c8652847b08f43ef87b2adab1b24b6a57478cbe37daba2c7af0f720692ba1c499097d5d061048254ae7f1b2432f87330c755cf69a8971cae771a2425f5739a67607dab9bc6bd0c515cd608d813eae6700f4020856690a7214c417842a9797197c399874a97832f045e294351795500e3029402a52b4a540a6421184260cec10857318a361e3ab97c4ad25f94e3e9c7861eae5b04cc2b1557390be22aa3c2c8930f093c267849572ae57181436988acae5323741b857278a921c62b92c035086658a26fbc71f1bed5c8ead8833b25d55ade38f96b6ae431a4c1de571f8dc212b4355571d884e186ab8dc019036a07048748fc72e3302840d9571784a60e32b67c19f2d9d5c5639f82530721571ea7b95c7241137de39a8df6ae272304376571181fa4d22b87c62b0c6209f4b63920924515c3628981b2ae17021c33e5709a1025b247c15449a8920732b83c6af0cc21ba2b82d38f0acd223644686e8ae075324b6754038e76231a171c7f1114a0b8c375823b28055c062cf8562aae71c7cab956ff891210dab7cc04700860b2aa88d5112df218aab7ec4132df115ce39a8572adf7) (ReplayFast.packedGroup 6 0x27e405b979d2f5e14cc69f851b1e92085c8fc45b1850a1cc438f85b0972b0e642d983b5079e1aec3948665094e17b4b9283f907fa2e525fbc13d16152e5633287310aaa1b2c04b86bb0e521d5c38f8b95027a0ca4a5a92b50ffe15941ae8beb2b7e084c2f185010bd218ac318957703c248a497082f8972b1ca435d96bd0cca26246268b950e2e530c0d685e8972b155439486bb172623a44498df70caa197c3158c652b625da25c9c6cb12231cc43b343998b660ed435d87290cca2a9c5c998010b822bfc3b0859f0a820ca448a89110aaa1b2c39883cf0eae1c7c1fc83fd07fe0e625c9c329122a24442aa86cb0e620f3c3ab86650e3e129c2f683f907fa0ffc04b85c115fe15042cf8399a56a224c4638f092fb637dc75b8ef7073219a407d93448b670ed435d87290cca2c742d998010b821d5c3b08c6b1b6204f4194859f0e6a2e1e7a9974a8b670f3c35d87290c16129c2f68b9918d60a1409e8329012e17046d8859f0aca20541de81970bd21c3c94a90b0876b1aec39487570cca155431285ed170e1cc45c998010b820ed459c8b7b027a0f4c19497fa876b0a141ea86cb0e621aec394871f076a04f42d8cc25189a15042cf943b0ecd0ed61ea85c10e621d5c2d8859f1e3646f484d974b2c020ed487745b187aa170435d8729189a34044fd89f92f6a02dc5f585b12bc658ac0a68409006252a4b8745b1a1363e0cb8485b10b66517418795dd20c52e4e2aa8665170e1b2c39886250bda1aec394875714ea2a9c19483d13002170457f97c325692e1e31285ed0d761ca43ab8b99163a31ac1ea813d06525eb4515c5c11b62167c39a97f8941f0cc439583a907d60dd41b9966d2fda0fac198872b07520dd4b3681330cca155438f860b0c4a5d842f68667141e0f545bd85410b3e158c42f88db1bee108c32f873f1725283e39583eb06620ea41ba813306e6084c35d8667141e1b2c3988a2b16f62c2e2b292b494570a1433383eb0d760cc439583a906e6084c1ba966d0266108c1c5873f047628ac91b87e9113e1594b9f8daa94571c7c6808d170a82167cb9f8a298ac6216444e4a0f973236c468e83d5050a15943f492368ccf0fac198872b07520dd4b3681330e3e2c7457f87310a82167c2b1885f11b61d24211865f0e7e2c5a332cb0b0cce371c3328cc125ea513c1ef93d907c20a5cb008b8718b208dc92546658aaa199c6e386611616283c36183ed0cca316409e83d30652373c39894b517ee289ea9b831b051219cc16690a106f6578c526838a8ccb283c1f685550cce371c33086af0e3e0cc439583a90ce20dd4109966d0c3a19946e7888f17ee486c1f895c4941f15543338dc70cc21abc585871f170e0f545068c59027a0ca444ac21b286222541ae4a0d86621cac1d483eb06ea0dccb3697ec8ccf2c2c5068a0f0e52199c66092f5289e0f7c19c93d907c25d8cb008b8718b236742e0813d07ae167c84d46678aaa373c39886bb0e52182c5858a0d141e199ca5983ed18b21d941e983290bde52d45fb953706360a24a808dc9059a0b446a582270182135411186292b56367424884850e8205a43bbd37d0b29199e3bb85ef0cce18923bbcdcf16162e1c1ea87310eee316419494b517ee28a4333c5551b9e1cc45858b8707aa1ddc62c8329296a2fdc333813d050a1d4c35d87290e3e0fe41ff8a271b3a17042a0859f1bee1594469881510b223141de97491d6d289e0b48a2707160cec97082532ce928a62aa86671616316409e8b871b9e1cc43a98a0d141e28a4bfe8d9c94531aec39487652e4a182c3a092952142289c19e833b29864b6cb14829509aa189c3558f8320e61b7c95482a72101289e0b4874125d650fcad893aa8eef1554359828516160f546e786cb0d761ca438f833107d64a24099966d0cca2fdc1f883092b8a5e54bfa466587520cc42aa8667287e108c1c5874104763674bdd93b71bed15562aa8df31b9619943bb83df199d1dde3328777199e2c645ca8d1927b2376463347778cca51b466746658e621d4c309871f0cca1b0c1f68b190eee319c09e83d3065228ac68c84272ffe1d042a48a2718ce0ca458c83d307da04d439886130eb252d438c8c01067a54dc0a68a28944f471484e8a27087d28ae633832916320f4c39886130bda49343b296010e0a1c2ca5a8c012b8e28a66f586730cb242823bbc3ed026a0cc439583a909a619c4bb083750bda084c6d681331a3250742a084272e09199638f8a2b14522c645ca83d50eee319c09e86651bb2585429f8d19032e129c2f685e88eef0cc439583a907d60dcc10987771a325d1e3609750ac2b0ca4142821b077a58541ae4de5846e213610d83d720e51556ba383cf07c20fb41f58df30ea61cc46e58ccf163237945ca8c670e521aec09e83290aaa60046d685c10b3e5d2c3e1c7611ea5155614286bb0e52129c2f680971b5a159440a88e9077a4e140cb97af1aa5085e05b813d0d721c7c2d885b3042e213438185550985085e05b87c30fde073c91b96f1042e5772c02c7352e955eb630587410a921c6419d96292d8e4aaa2b2c59f0a821c7c42d88932f5a1592bdac3290e6252d2a1dc8eb11d21fac42d92372876157aa5ac3f10db20a1ca5a57adae9e37daba3d7b51b965d1c2f68de50c161ca46678b191a320f7c9ec980301462e546338dad0b8202dc1eb97acb007)) (q (ReplayFast.packedGroup 6 0x31ac1e985d1033e150c3aa813d06b5199e0e4871f0146150c5538329163a1cc458c86cb05ed0e6648381b285ef1d543b388e92cca239a0e4c3eb06621cac1d483752cda0dcc33280a30b9a108c1c5870d0e7e09b410482550392184c94384d305120c6c2f7926908125404a9894ff0bf20bdc0f641c98cca0e641d483eb06621cac1ba966d071608ec211873f0266028c38f8667033e25a436594131b5236aca59973f16f6227444f88a107aa1acc3de88b911b207240f792f092d3028c6d68deb0da2504a333c66716310e661f583310e560ea41ba966d02660dcc05185430e3e36c46f983990b3e28a24a7c19f0ba119963a085558e560cc41d483eb2ced0ba61ea82850d665bd2051c55501460ba44a789890cca25a436587310cc2238c6fb49698c262bfc65b8c4d25ea513c1ef83e1027a0a5cb008de516f519964c48555129e1b2c3a980a30cca25a433086af0c0637dc4b388d906524d44452971d0c361ba4612841d0a2e1b042538a0e92d3028c30185550cc20ba44a7898912d21cc435786130e3e3134194813d07a652d444a8beb16f61b0c1f68a26931315544a7873105d2028c33086af0e3e0cc439583a907d60dd41b9966d0426187444793512cee0e2c43188d90e7e08ec6fb92d71b55253e174894f0b67262458e8cd307be16ca4c4d3d919a5253e4a7875705d2155405186610c0631ac1948db112cf1c7c4b349698eae1c7c5538aff0652259e2a0977a929f155405186610d5e1c7c198872b07520fac1ba83732cda084c30e888f10c60e661d4842307161cfc104826d1bde0952174c55501461984309866505d227e4511894f027a5e84bdc92ab02d20ce4a3280592c760e2c4d4837b260e0e6483e834f2121253e33280a30c260ba44fc97cd18290ba633280a30c2627e4174894f027a26244c3855513f61cc42a486610e3e17ccbd097b9067a0cec2cd95b50e9217b446c973d1849253e33280a30c2627e42aa89fb0e62198438f8aa7068e57141f88a8f2f724aac0b4859b088258ec1c5874904a6236458b88a111790ba633280a313f6155438f8a230c2627e43988661129e1b0c1f682e907a60ca4a5a8a2712ce25a41cc42e98c2627e44a783ed0d860ba41f88bb906360a24bdc92ab02d20b34b1d837b07150ba6365943705020a241748bb8929f19843578613129e261c4c48b3907aa0e624a7c61307a60ca444a894d129e0e62511c6650146184c4fc855513f61b2c3988aa7068e1d9a4fdc0a30c2619944fd89f919a62c7463592f5289e0f7c1f0813d052e58046f28b98941f17b426c49fb8cca028c2aa86610c2627e46358b1d027a0f4c51b8a35073127e63a083310e560ea41f5976106ea0dcc09a966d250e0e42111c6af061250c410bd35926ed028e2aa80a307be0fb410b8b151996088c2e08da90b3e1cd46f489f918c604f41e98329213652d4af1962b2fa22ffa4fccda90e6a167c2a083df19960fb438f83310e560ea41ba81330ac6215c42f921b11b657146f1874907e21cfcae3978e8447028c1ef82171996287c5118b15026a19942aa976118c604f41e983291bd21cc4a5a8bff2efa0e6210bc0a307da0f7c36186650aaa1c7c39494b30c4a17b41118abd182a334c09e8731042e32dc2a0859f0aca158c474885f270a236c64c87490caa197c3148ccd2d8e201639f975a876b1504bb342238446085c2e083b50e62028c1f686650c4a17b4a5981350d86201409e8c4d0a82167c4fd83f1237a070c0e381bd22663f8c87a886181425b5a402c223042e0ed439880a307da199431285ed29661ca409a86c30aaa1c7c4fc85410b3e15942b188e910c2217cae2880511b60fc46fb86550c56084c4fd83d306520d724fdcc33177127e63988c4d07a60ca4a5a8beb2a6e0c6c14496911b560b3411d82132e7e4cac1ae4223842e17041da80a329662a9c57f83290b3e15043ab80a3026a1b0c33285550e3e27e41f88a8f2a6e0a24b8f8b1704462b824fcc7312b8a3cb49d9421781460fb410b86648b63224c42d871f0ad25d3c3a443b58eae028c1f694b30cca2c74635813d07a60ca451583ed042f18942f687290d866002051c665042e028c90b8cca814719942aa87290d760ed42d887310d9627e44fd80a307c232dc5fb8c14814727e431285ed141e028c90b8b4a814704f42e083d70146167cbd5909b2c02513a051ccb71a02513c05b80a32c023e0a507d217182927ee90b8abc93f31ca435d96bd0c161d042a49803252a1c644d68abd182a0cf419d813d13f21d842f995b493f32d2c55e8c1507ae1aec39486250bda3224b5d80b7005e032c7c145b1876a199458e85b10b6717046358cd3173236c409e83d7289e0f842cf9601213516c6394860b3006334a1dac7290c1619942aa871f06620ea41f592892ec204cc9ec8cb70a82167c2b1885f11b637dcb3b865f2f21085e33285550e3e1d5c5078217162a288c50f8b9118c60f54142813d065237a439894b517fe5df41cc85c11b5215042cf8df711a648e442c88c5077a5d2478d83ff1d6d0e663a085490be65e84bdc92ab02d25f2419e833b28ca0e2cada93070ec2428210bc3b50ec2199439486bb076a0f3c2d9873107322e54c0085c10eae085c59c8b7b027a0ca42cf8b86842f155436587310d761ca43ab8665050a16c409e8329161604f42e08d0113f6) (q (ReplayFast.packedGroup 6 0x123cb5c4cad895a371a123c2471999327628c925e848f091c65c8cad0b3a150466f8cdb19ba1ce468b8c8b91d22e4a4d9c15f075e0e3a123cccd048e337a4d8d363027a150cafc4247848e538c66e87310ece239c43b89b119864d8c65649b1848e538c66e87310ece23b43bc81c9191614642fe85ad1959165e20d84872a81114e148971e848f32740b487410bee26c44d9824725764bac22b8717067a0cec01b859301c607b40f581970eea07bc6618ccd0b36165a123c1690e8217dc4d889b308a609c412392bd0e2e0cf42c985990b36115c01b80e303da07ac0cb877503de330c6668597a72a32b2229c9b31362093466f94e304aa00b4018833b08a64aac656859703de3334ad08cdc8b2f05a4018802d0bee06cc0f344538e8205a41c789b3136217dc229859703d603741d7808c8b2f1d040b4838f0bee063c046810303da06cc2e597b8849b05a43a085f70dc2039c90c81eb2a0e544412682492a6a51e42cb85930156114c38b82ff11760e3aa9ac191011a120c246850caa2317dc95d92eb29da115c14a94c2aa0f039c3708111021e5fba68bc71f10b6224c2af8c010e92107468b8cd4aa0b04f4bb854e399b61b2c66f5497805a00c40d9543b81ce17dc256877508ae2042a1bc0e70a1d50c622e96868f631ec43ee9506a84b024406942c385864632a0ec4890092014c0829322905303bc414933b1ef1504e24c86b9016e12fc23984c0a81f062493c53e78b3e234c46d887710b21de4a0f89ab036a17fa9f0c08102954f0614993e6a76f5cec374534f8a8a4d3a9d8c19f275712642e953a5833e57329bfc8a5102d4db624c88aca6b71adcbeb53598e2a5ef2995c1c12dd54c0e35e9724a5e31c8ca0e463d8e6e18f295bc723256d4b862fa972e861b0cec18652d98d6e50c296bc04f2a694aa60bd9672a5131c749d852658e424f8259cc31b16714926041867ca4531adca18821b26b5471635b8659286255349d64dcb8d6a372a899c3d307aa2cfa87ad36d2291413624685349fc70a1caae4f2d832e5852347c87910fe231c98c868f07793c2630186b725613ade32a8d9c90df0fa44374def8bda37ae36084c6998316b438f88c5198137a642d88930769378e2a185411b4d373e35d96bc908b21142fe4dcb884e1e3a6e4c0810a69056632c81592a9a4c526e3c0e71021131e1f584c6915f125c457478f8a321e3a6d6c661180255bc6ce4ccb8d92197c6654dab9a9621e26cec6cd0a3e1ba26a9c6c90dd1352e35d87290b5a1c7c42d8893196d34fe20e8d178caa4e62665d595262933063c388d310ae32debb2931498d7180ca4b8c00876f0a1c1db4c678d624c0a632c6cd0a3e5c1a51ac73d1469318e6b985a51ac9316628f86ec989b148c35886ec98671b2c3744c258a2e17f24fcc1c3209521bea71822f13f20a3cad4840310dd30760cb94ae98031c74ac14bff8a4630725fbc3d515512fae36b95a0972b0a24b454b878e3a1ad430e4b7b96f62cf41e98a7a96f70f441ea8aac96730a241664b1781ce0c6c3709424962b16942fe4b0b816e1ae49324aa78b36564a53ac5232aa528de0cf96cc946b11742cc4a2b8a3e17f2514c6d7186d0b0639e86df0c9d0ade15b82c10d5521be43793a0944f4df496d97dd006d10ce35e92db086600da511c1c51fe9287e36492f0941f197c45e4433886613621dac71f07691cb6396951093f71b84a1142b185060c2415846678c1a199a4fcc22f27da135416545558e3e109c2aa49adad46194a4d5c71f2e0126a634b950509c2121c29d49a781020c924c4c13d2169261e22b841a92d31b2c36b8d52929b015402981e49227172c2ca48abafca5712333c549281d16ce25385ed2e8e1c242f143b1876205222b9c6590d6e2252127c291049d0efe40d83be8aab1984abe861a840758040a68341078d072625385ed012d056638f93a48147028c33385b302b20724a2793d9032e080c39f8555189a31949e088b28407199c1018555827a0724a27819702b216cc05185430e3e174443c887d10b623b42b18b930b3e36b2101c1c9289e0ce40cb93d902b216cc0518c4d116615cc43c41c982b216cc05186670392150c38f8cb70b3e155460a813d0ac6215c90d82028aab028c0e483310e560ea41f58375199e04cc365941282b3199c3a0855502b24bd495c944f07be0ce41f092310d3a0a6414b9601267e05a49ba81a7257a5a84ad883af0f7a01244c3894d033a04f44268a1e8f7b4df4b5185952dca1932195c65f0c71056633387410aaa07242d9873101461c7c0ac887d11da080e5c98cce833b1ca431897232c51056660a813d1356269c4d489ad0e8215ac2a1875526c617442e78c99032e06740cd868d093e05a42fb81e703da58ac071904d02b21ebc3b8820306564854455859b10be158a2d9c1c90b66199c3a0855518d604f448992f507be0ce41f08299052e28d451b8b9926fa49243de8de892270724669489d9166470496547bd878e56b4b008de48ccf07240518543157a513c19c83e124622c740cb8a8f0e621b643338aff25b222ca333d3d9154e0ce41f09231151e0f7c53a944f032e4bd4140891712261d049bf8729162a199c43d85d08ccf1adc301875526a25d34a1897d70caa5f521adc6cb2595072605187550cce07241ad87311ab6067c2a197f7260a319a1adc19f0a86) (ReplayFast.packedGroup 6 0x2c6c05b80b319a20f541dc83f11806200c6e682c110961f0431983eb18d204f40e681cf032e07bcb1a84651aa918ce58d8d1b045e2e5c05b80b319a20f541dc83f11806200c6e682c1109628cc51786331aaa12b42fa92e101ce371c81f8517289a1204b6384bd1fba0c7c21395c105f2379c12987592b5518ce58d82c1109611969648df0845f02cc66883b907e2300c36183ed05122c5c18d95371aaa0b446c284651a3608bc28d8df088cb200c6e68d851bda2c6c0598cd10bda37ac0e485b3249a31a4b008daf08ca0f4c09e8445212d0ee66c28769100637342f683b90e4e1afa1dcc8031b9a1da42f686bf100637343b483b92e8e0f3c6fa80b319a20ca446381c91b5d0ee64018dcd0ed217b46fa8b1b01663344384872b24a631a40cb832907a60ee498c88ef0c6528c6b668667259a12ccb9448cda5aa23323b4cdf11a361ac46fa86cb163602cc6688a31172e04d4553876907a631a49bf88eb26a24aca9bfcdf51006373496187392ec236ba553c8031b9a0fb43618d85026a02cc6688281050e300c18d971f05a2355428d822e8ed32c6c4018dcd1b0a37d4160885f016633443b497a52976223c6aa849513f6300c9598c6906521c9c09e94b5118e1be439b8daf0ac637b42a485f1154d4ace6c2872b0ce252cc10992f11bcd28c63588df50d962c6c0598cd1050a0f5405b87692f4a1f946aa9649246e0c241098c03146231a437dc72b07d60cc437d4a31816633446fa88031b9a54fc10d93191bce23bc30586bb25864dfcb8f4a2d8902118a205c73b0815253e39586a509665d622f5d75f0bd5231e2a08739296d1cb62a785510d361cb2401cb1b1b0a150c0598cd1058221f44a747bd8a864f523b1c4af01c6145235fcdeb18d11ab61e9819f27d1130e30197c0845f0b0442580b1096e12f420e84271bce08bc160884b016212f42138de70c4a0b0442580b1163612f42138de7083a21f40598cd12d9e37343e084b7079e130c25f8495092e355435686bf27da0b1c6348631027a1c24a2d81cc8d5b581cbd744c38d5a1ae45cb8729058e18c2117c7290d764e643b086310f7a1d8c11784c28f7b0434b4e44c3963631a409e80b319a20f4c3b187bd018e02040a79098897b130c34084bc8f7b2c6c0598cd1005e00acb7d814d18d20f4c09e90988ec72c6c0598cd1172e0334a2e944d0196581c1ea8081225200ac8768149036a426233cc60d0c1619e237dc3a906e5194e9a892d885832c6c0598cd1118e31a41e98df50f7a0fc46018df10d961bec47688190ca637340b082c1032e0fb41de8285172d194e58d80b319a2231c63483d31bea1ef41f88c031be21b2c37d88ed117e20645198a2f033e4b2c1de8daf05021a0c12693171aaa37b439b97d885832c6c0598cd1118e31a41e98df50f7a0fc46018df10d961bec4768803103205840cb83bd05020a145cb86c306360b343298d8482c328cc51792cb1b5e5ee495585f3259a120c3b18253058219043548160918f37d46f886cb11da0cc49e292cb1b5d1ef66fa88ed0c651bee6fa86fb1be223b498246538e4e541220ac6530c9e105422f427984f208ca369c33f052e0f32319c88b0eda1dac9888d550db21ce46f68c0325f236ba205c6d325650856258841a81670f7c5cb8a33145e0f84ad68df525be4ae491183392b1e06ac0cb81a71636373401b840b27b231a41eb8d85040604f42d08daf042a22cc05994488b430ce40b487412d4226cc3de42159cba37346c285430e4e065c6fa8753146228b46d785c10e7222cc84d909f10f216840ea81e10ffe231c8319003042a0cb400d8632a8c71c9c09e835ca8370534b00946287c70f8cb71833328365b9c9d0570f814200da0b0c2fb063e05841d7838aa6ff1a8c39b8ded0e7236bc3978a33145e4dfc601920904a60a4414a845b2d46530c0b38394a6ff1cdc6f686cb0e5e0fc4184937f0476226c3f888eb0ed94dfe35997e90c9e31a432a953f26fe1baab84c21325e1206e38086f907e2206c91a5403a80637b2b83d5bf1bea16746e2570583ce029c0f557018e56011c02283768e5b12cc253872ca3871d848e145718ae24c2422487fb02a51e96220949a80bf1e9400d805f027d22be30188aea5171cd494556f5890a11829c9d2b726a223642d693150df24e4ab75c20b05355b5e97d88e4ad9b5ee495584830ec555e632c9578ad7b53dc57a56b987e2552ab45c2b501ee0abab39d6730c0203ec07a82b2ace703fc07c82b2aca7594c3da56658cc24862b13c71b0e16589a9e9d2fb27a547069b191c12fb1589e95e83972b8f1d34adfc5ad014556d624c93beab531b2c36c8be2ab2b1cc45c994751801564e39c8b06a8bf1674a2f545b832e17a29edc45d146a4f6ca2d816725d1560e05b8feaaafb216444248af884e1ad445745678a86109c2b354b98ea61b5c24b94b8915f1464457556f8faa202a1eec3dd2b1d55761f88bf2aa9b0fc43b652b1a5624d8aaa0c6cb0ed90b9e18482e6aa6b195c6a9551182364a660ba9298aa0f0144027863ca9c700f4020856888af115c2cc54c78e664ee446654a18afa17029e2c3a925794aeea6388b2a4331cc4a508b929b23362c6cb86591b2136266c496269a2f146424b93c499bf0d1c5c94cdd9726336e2919270999b2394ab492f099872214441887724364de437c876a9973)))) (q (q (ReplayFast.packedGroup 6 0x574c1c6431f872e0ea42328c7d0e3a19641e883292451036e306860b0ce6182c6ff860d1c0a036c1d484652c3631f432c8ed70436054609a8baa81b7054406d808b09061234244860b1bfe297c52d860d1c0a1c3434f86a50d4e1c5495e95eb071a370c0b188a725a2038417f850f0636358494384451d9a3d1430b8f3082a32e5c3058dff14b229743068e050e2a119432c8f0d1d7e3d7c1fe817b1df6099c95e8dc30b521694aee40df824e4a8206dca5f14b61834702870d0d3e1a9c38a86110c1e166c36a966f0476229c1c78151030e023418f80db05fe00dc06f81671ac2370c39d840b088a21a42ba46d58b36182c6ff860d1c0a1c3438a838d0476092460486d508ca1ccc38e8659277218ea5cbc3ff03de2e5c23286a7247a338c3058dff0c1a381438687150cb219cc794813517560f441c6935918f92e5e3058dff0c1a38143538699075219cc232961b18fa196476b8ebf04360fdc2008b1b859a2eaa523d6331dd12766b538985891a14ea2d0c5a102c124deba9893692fb50cc6cc42238506088a011c02312bd2436247867892032cc463f813d1b35200e6cc8d9b0cc2363a3bbcb2b1662197c59746d381ea05d40e081f48b43028c6c34585a5ee4dd433288030da60ce40b4943f0b0a4c043a0933f0b420f1c4ec83f703ca03a40428777029e5daa3bbc5cb0eed168640181a70b0a4dd4128874106724cfc9be8169006e1ddc369943f0b42172c35093708da716143a08339267e4c049ba816903261b4c0d581a70eed23d6246932490074dd4980827107f25f2a31ed31125aa18f2369d3010316064c2c2937504e21d0419c933f02d20f34369976b05321dda3c2d10f22360a9c7da40b3814602ca3bbc74104a25a8c3bb46d3ac121b4c12a4585804248cc1fc93008043011402383df0cca00844b088f5127a0f842c289630e5204f4426896a804701ec03c8045008e01fc49b899d148e492c4fa402180420f7c4af895b0e62199449f872111e60ce4976894b0b0a2514adf813d0a86528cb1340218cca4c041ef802126ea09c412a8b1b032e012419c92ed02d21d041418023079e48f434e8585033a2e5c22e8803126e243449889051202246c3a986d90e62126c30186b70f0a589a401c3d7130a26044be899d13161d5436b849b1e125b6a011c665260200849ba827104aa0ce497681690e820f842c28b9708ba1c6c3ac840300460c248cb4023803e0074010802313de11944018a171252264cadf89b08b0b19941ef804925ea1a740ce92b9260200849ba827104aa229c03c807f02d21d04a3384050cfa16125cbc70900f601fc48945858c9a50d42c2978c96374c0419c81692c120f1c1fb8079003a18cc58d4b2d8e621c7cadf93d32b2d2c6e07481e4954f530c92a4a578a92567252ac4972a6528ce3999112945f1b5c48849dba5fa28b46e345e586161dd42f243dd808e5aba199c33307b927660b485f7259e1b4c14c96a126fa28d20acc73302b1222e02a80590b31200e4ed89d9006d1f069ce80d48ed7109cac147698e820cec38c46338bee079a214c059085111962328ce107c21da46ee8465244a33822f3c3e12e8e1c2c1e245978d861d92232cd9702c22cb42f38d2b0b2e38243b48ddd14ae295423283f1180e199412697b90be631eca328d5f0a6604f428c90ae88cb05842f38d2b0b2e1da46ee85f308ca357c299851923b51196704846511ce48e459685970ed2377452b8a55095a49040cb95d907762ea44fd8c0724ce0f4cbb08c7a8bcf1da46ee81c90b2f365c2f38dc10ed237740b085970bda34ac3b588ed0ef232743194597965a05846e094410b821f048e683d507a6165a3e0c1611b2e37042a094410b821dac47488e707fe216c91c83eb228a1f0463d87272e911dae2f38e091b821da46ee93850c6717d46af45e782c237042e094412406058470494410bce200c6cb87390ed237742f687611a562cb444591cf0ed60f546af8ba913f6301c1f8945511d64d44319488b965a365c63d960111dd179e3b48ddd02c2510440185e71c12440c6cb888b165923be09e90b291171d848e783b303724f92401c7691bba058425684a71abe34ac3b5c4e50a3214cc8fd476990062cb43b58ce1033e1da2401cb2d0ed633840cf8e0910fe21f498c88ed2622119470183f10e7e301c12995372fd22ea463d8b7b27d51f061e783ed07d62ea49f58c7a87770f541dd476b9c124b7c60386d914ae29541f092f5289e4ae4ad68299032e069c44e85a11b811da6a0f8d968d7f23a43ff88eb0fd64d4435b828506520f44392821b25b20abc1ac968b06ba187c23b826926cd19c643e93b08c671caca5986712e1237f22cbcba909a631ea2a7c1c11fad11963b6876b25ce222c36c87391c06357c60392f91b810ee62a296d8858304f4858422f8a9e11642cb42118d621b3c18497132de1073e09e965882c337d4059cd85016633441dc88031b9a073c2f68deb18d20ca40e48daf07e2300c3ab87270a8237c4365821124a65ebc0b0854f2aee500c474421185820ee44018dcd039e17b46f58c69163604f439380b319a20ca41178b9707aa0a141f88c03146628bc0cb9615077a379c40a93030ffe1dd4108835c8583200c6e681cf0bda37ac6348b1b027a1c9c0598cd1045e2e5c1ea87090e52494c7968de6839f36141178b971a36) (q (ReplayFast.packedGroup 6 0xf4950878084f709ec92a8131826209c40e08e2122f23cda13dc13108ce1e8c305861104f6388402180a128e20b0c7658f1306aa10047588175027e045c08c92d100aa39f213dc4670f16243413d8e43012202e414e8ce11abe3b2a13dc90d07ee119c13d8ecb08023ac40ba94dd1abf0aac8cb490d81ea49521fbc3432c363b2c1aa919682630fdc75884670f163a5c0988e21037624342008ef2921b03dc77f93f687ef3a5c0988e2108ce1e2c0ba95171cbe3bfc4868f1282633a5c08d909704e2119c3d183f71d6258dc0ba813f0686586c76592a1026209946af8f3a87ef100477983f72546397e08d84670f4606f409f834306aa586c76543f7831e09c4086804308ce1f440bc816d1e6a39f4246927b03063b7c13b8ecb07ee3c4c15287f682633a5c08d84670f463ac4b1b8175027e0d0cb0d8ecb06aa3c4c098890d87ea3bca098ceb102ea3a5c01e80fb0f021e640988e431ef20b7c7954131808604cc38987150c22183c029809f006e04c40f18f3884e3119c3e8803d1e6624341388edf0cb6397c77984051d6205d4795825b009e0b6c91493a6a5470fdc7894eff8c16184414e82a729563b2a72fd2551dfe390c9518e210122119c3e882711dbe196c027890d1e661e2c01e81751cbe0704765822b04b21e043e487992567035428c81f6a5470fd4308860b28e23b2c1388edf08ce1f443d18f1306aa1fdc14e95af01423a5c08d81bd027e05d492ac4011d613bfe23387d104e23b7c32d87a300a609ec76584011d6205d477f8043013e4b4408b80c51e260d540e1813e9dff09c476f84670fa2196c13d8ecb1c423bfc8cbc3f51e2509ee029827b08ce1e2c3058611008e586c119947106c60d0c14e8e211e26071ca6e93f702da3a5c06f8e7c9dff0aac3fb465b9e66182c30880ff01e603e47798e431c420314a388eff1e263b2c14e87f684e324347998271114e196c07f80f31de60bbc721490d88d2495232dc65b070239f40b69097007a4c2c3d98c6e8cb709c445382d70c1618448cb87b30f36243477982ef1c86509406c8e2109ca139ca388f311d96196c1328f3a921b182c30682691219119e3d7919708cd4a86306860f08d249546af8f3b08e23cc423084f31e714956305860d275e207a914c60b0c1a1b9c486c6731e75119e76f91db1e72119c0ba81d91d61119e79587db007a182c3089255121a3cec6d791132546081476580472c3609dc119836327be3c4c2338e4301e203b4950446780aa183430780df1d2e0ecc12386371e6214142c68466921b48a4795818500aa013c3ed890d1d960814951d45703c6390a486c27f0c161844023808d121a11a4799877d01f203fc950ce2128e23bca92ac25f254a3cea914c60b0c1a021492a825f245149560758085009e182c306877d1b5e48a69d78f3aa3b71c3438a8394a32f0e046378e7ca227013c12f877ca12f013c0268edf070239f2797c6591e7536be2348daf08e2118e2318f309e5b1c5438382bd06ea52b2784c4691a36207a77fc09f2b5d031604f80c49cbf0af46708f13053a071405c4e3b81de03ec71d4e578d961b445d14e098cb2195c2324d979b2e015c34f86a7264e365e38a8d969c0b5c044ce4e03808a184430780a7024200da6fec1c11c2937d63e281f49be339dc74486371cfd37b677f8eab038659fcae88e5a9bcf574403882f49b8337047594ddd9bba11f423d8f469bbb52247af4dcd8c16183caf84dc19d4e18dc75f4daf88ee11f479a4d979b0a58226c3c3652bc5297652e8ebe9b0b069c0d592d09abf182c306848f275d35562488d1a9a571c8c9c94c03980607040db8e509a3709f433c4ce18c1618442ba4cd19d520a947574c7b9c3e3c4c25c8f1898d3384c75482a71d493026119836305a1301e139825498074d847294ba9892219e22c0d287071910e6267843888c71834307858108c52e5e5d68659174d2976b068ea48b53599c75740db81b616a45cb92a514ba0d0c38687150c160e3c1c6837b149a57a252ed2a5172e4ccc386871517520fac5588c0307f63afc1c78a5d1cbd300e30881350c162ea41f582371dae2cfc06d869f0d4e3bec18482a7177e38b4a8782fe97533ca4353923d172e1c3438a813517524d641c64ba9826a306c8998ab0972f036c305860d0752586c33985a91dae2e5c09a8b3f07f23ca415284031df52e5e1fc860d0c1619cc06d85a90752586c76b86a7247a3ca4a378135080649d47978efb1d460a941d98b5296370d4c7684a5f83e64a8a52ec6110c1e06d40e08ea31c5a02840938043006d296679e8f310972388a434d6311ec51b562918b988cb7183430796f48b5318342d486610cae381a2d4c60b0c1a5a6c70042bd8c16184415e857584ea08ca18fcebf1cae3aa218cc6a50c161a64307848702a3137c21e40db8c1637fc3068e050d4e1a643088b9701b648f467192a50aea05441d683a9063e08d458d41518c1637fc52c8a5d0c1a38140a88eff1d5e3bbc794826b02f603ec32c865b2545054618c8c7d07a2054218cc60b1bfe183470283190cb2119218cc3431d7e3c3477d817b04ce03ec93b880b0ff20c641ea8b2e8aeb15d435380db247a338c3058dff0c1a381438a86110e0e0c7418d823317560c7c1b98c7d07a24d5a2bac6a701b648f4671860b1bfe1834702870d0e2a184409a8bab063e) (ReplayFast.packedGroup 6 0x4a400a8d5f002a182c30796e9019e1a7c3528daf0a1e3d14305860d13a904a60f680cf002a1a7c352860b0c1a11040948de71abe143c7a889d595ca27545714d438c16183c21e8f4b096e13541158e248f3b1f843ce4129888207b4067869f0d4a145c2878129002a182c30796e90c1a2b943058ae31d7e275632c8ae882531a94220869f019e145c28781ed002a27546a18f611b0e3d843528713025217e26c3c70d0e260764a7785949a8713545638ae10a462b9a4eac01503da1a94220869f019e145c28789d529de075438687130b1e07447438adc93ab005422086a50d3e033c28b850f120601249bd89d50e1a033c389870712061c54024938129de2b6c0ec858f15ba3d6c2ce8ae093ab110438687130c16183ca77811f0b2a2b7421e8adb15c212dc2ce94c51c4d0c667aa856f1d0907b600a89d503da0c6475d852b8c16183cb2a43199d16012c067869f0d4a182c3078e130076300c07681bf29de3aec7578eb91b9a36bc6c391391d6a143c759843d2dd23aac27384b71d7e05fc3a3852a83db275400a860b0c1e350c18c8dcd1b5e380c710843d2cda033c0f686a50d3e033c28785ed0bf1388600a80cf00921c3438987150e0e38849c080772be53886067804900aa058c9bd4e039b5e53bc38687130b1e07642ca4daf8c1653f26a1cd4303b204c26a1c0150c16183cb2a8f608873182c3078487087127564ea8daf1a86005417e8f609a8700546a18319863257ca6a1c0cf002a1a7c352860d1b9a144494e8d431e9e139c7a14d43802a53bc306929d0e261c342c781d11d0e182c6a08d431c06195c6a24e03802a182c30796e91ec936be4ea8ebc85fb182c30780a109aa4fcca8c412780aa049c17e49d5802a27546afc4872be527560ea801529de033c00a869f0d4a182c4ea94fd0a1d275675a8eb908f2357c729817913aa03cc00a870d0e26182c306929d1d66139c6d782fd024e1654739856f1a82350c6f38ebf0cba00126f3c60b0c1e5ba26d7cd5f1ca6384c0e38eaf0ec23aea295c60b0c1a35746ac86570cba14aa6afca2d0029275675a8eb9019e1a7c352805500b2201c739850f13aa3aca516c1212be602240a4490d8c1e0054305843c900f1c34389805500b2165218bc2df062d196e24696228b7b182c30696168b73047c96844678c161834b2b43fbad02488200ac60b0c1a19cc79d80152bcd0c561a18a4c82631c3438a9420802b3cdc0988eb1002a398409a83771c4253fcb158e9707d606fc7894131826a005473081311c42379c18a8e96873b1344a264131838a04c21bbc109244200aca964315837204c2163c70707fe1d9213dc0531c0509e6306860f145908761d48a4c805316e4adf85bc802b087400a80291d623cdc0e181318ec23c4a014cf2b04f6388401482791de604c478081770e1a1c541c7927708ce075c4038e971c861e5407882df1ef109ee098821d002a06ec74b81c108ce3ac213cc21d002a09e471081c1038e3ac41fd8f1284f3101c10e80151d6258dc0e182c31e2508760988f010266099c1318ef31e5a3b2a00ac131002a57aa014c1311e02182c308834306a60d447658f13058e08da00ac0291e6604c47808177026600f438a860d0e0e0e7413d880b0f4e196c10e8e4300961df43e882791d960ddc1a9813f002a088455583a3254a3cba17ec6110c1e010cb87427980523ccc32d803d073a04c47808177043a390c025877d0f1609ec3d3805502661a7c353860b0c22183c0238f2d1de60c541a1813f022e003c08d80371d2e028471080b9053a09e49438f3b1dbe0bf437382dd15290c5609881331e5a3bcc0258f0102ee00f4305861106f657ec11b8edf1e760a7418a421d80523ccc32d827b0f4e0e7402a81311e0205dc01e860b0c222434779821d1d96011c06f8e97023604fc1a1835106f657ec11b8f131dbe3cec14e82c7222638843c58676843b09ec3d3890d1de600a4799865b073a01540988f0102ee00f41a9952b027e3a5c004801501be1df402187d11c420a9c10e490d82623c040998f2d1d9654ac0ee8e968cb703fc07e8ef3080e3ac213dc0291e661f5413d80ff01e6196c7798e431dbe1fe6137846385de229a1fbc6e708c909ee01e80291e660e740988f0102ee4c2c0278edf001204c4780860b04f60dec765835311f50e76234847908da118c79a427b868654ba014c27b1d2e046c0988f0100520d0c1fb952e805309ec74b811b02623c040bb8029027e1ea440683f7073919de04980f7017100a613d8e9702623c041fb8177026600f438687130e2a182c30686110c1e1c1c1a983511d963c4c0238f2d046a57ec014823706f60b1c779808b1e760a7476f8e2101ee013c9fb878d0f0253e46d78f312c224e0213dc27b1d6204c4233c70d0e2a58b213dc27b01de119a1fbc60b0c1a095c1358f3b091e19da13dc1311e0205dc0fa81311e021f243e587f904f63b2c486834307ed24360988f0102663cb4779826702ee00f4305860d0c22183cafd823706f608d479d829d1dbe022ca7c83131e620b7423084f71c850fde0988f01026609ec7658f2d1de6099c3e4880902ee0e72156c8d30e9109ee3e4880904e305dc15641318c1a09c413d8ef3080a3ac40ba8131121a1f241fb92271e75243607d81f488cf3ce40f08e4287ef09ec7798269080a3ac407d8175212e))) (q (ReplayFast.packedGroup 6 0x39442738e2f03c239b2601ca2d025205f41cb815100de2154601452b8a56005263ac061002a37346ee831909e21974516812902fa182c307803d00de1e0442a87c903fa5954601c0151b9a389429686e7080638620fec129038207f206fca2d025205f41cb80151b9a0124305860f2be610f403b808909aa59740a8877d00de1e2c42a85291e7a389458d88cf1d36070405d822b23c2391c2b780df1d012c6e0db96be82a300f401f803b02a23832516cc7507025812470c0eb10d2597404f951889e3005430594fd025200540308dcd1ea203f4b22817d1bba3d1402884631c5a00ec3d1934488c70054295806086330054030860b0c1e118c18c84f12caa38b2278c01500c2118c18c81291b9a182c307843d09aa389c7128e1b0e8e17ec0b044638e1a1c54231826904d609947758ec52bee3cb2231cf0d04ce098c77d8ed72c3e3cb218cc4630252300c00a80611b9a377418c87a3025203d401d80150c1653f42788f448f4704a400a81c1036e39bc5168ea2863304a400a83190f4607040db8e5b145a3a423d1c01500c2373418c8463025203d401d8c031bba36bc2788f028633118c09480f50076300c00a860b0c1e1e8c4708e672be610f4a7e8089096e3cfca6c94f91d3a1e340db831891c31d1c0b048cf9cca536474d47a388c604a407a803b180600540308dcd1bba07046d787a30e8e24cc9a247a38f463cfa231c129180600540308dcd1bba182cb2284632c7a233c78387a329fa3cfa3d1c26b0252070407a803b002a0144a7c878d00761df43d1860b0c22183caf9843d011612dc05d88e1001e0a7409f82331635233e094801500c23734b2284632c7a070407a803b180601242fd8f0504d613f432e8f3d29f21e346a195f31c8e01dc06f95ea8cbb36bc00a44fd8252070400a80611b9a03d48a184fd1b5e3cf227ec0930076182c30794f90f1a388405d4463825203d401d8c03002a01846e6860b0c1e57cc21e94fd011212dca6c9143012606dc05d878d08c653e479f85fb1e79118e098826b1d81018600a8d5f00c110e6134826104ce3b5cb278f0c86cb09fc9084319817608ac0498e4904f63a720fbd64f103a3b342b783811ce9054670a964f1c35018600a860b0c1e1a6403086a502a104c613582651e0a593c76740618252005421c806101fa3d2a030c4631ec604c430580150e2607dca7e81290cea10e42318ddd2bfa1c347aa8e6b1e8200f402883651d3e049c2ca831900c10d96305801503ee53f47a080511cd600f47aa84391e9604c409486752bfa0d94a9294f92332097c78583811dc90186305860d1606018458043659d0a0c649a44131802a07dc231843902523d8c09882c39d3e06d473540618cba196403041319e9639ac0e18f2105860fe409841f789fa536427e814f119e04a41b281f7148f3a7c0dc8f2083ef118cb2888cf2c9e005421c8463025257f4af381f68b7301542dc41f7802a10e46ee8129009218443078f5f1b0e05f402a811f03ee00dc04f8e4e919f005421c84631bba04a4afe80490c161834308860f1806379c6e095e700aa047c7518037013e393c46781f705ae51c477d9575148d379e09480150872118c74f81b91e963d8c79083fd02613706b2895e71b0f04a400a860d1d1216f49a4856b222d13f627e801498ef03ec07a8e1898eb01440278ee098d30c647a04c0382fa05ec78341f7809604a400a860d119e07dc16b87c50f961e54a4884e5253a255c985803f1d9e0eac766495784ae229c40e48cfae723de2434c0fd1cf51f4e0518c408b7b3a8c7a88e892e220b3e7af93551e8904c6b0c886908c904a6167812903ae04c21bac60d119e16f4704866118e904a623182cf025200543e994ef1c9238bc72787150e0e0ffc2028e4106ea38f41a896208fa7392c727860b0c1e5954a7f8e0b1c66579c0df83ff1c81118e6f38014859f04a400a860b0c1e38d4b748d5f1d7e118c7528265007e014c0248eb508f60b3ca778eb912ae3aa463b80ff18061f4c9fd8e73023e4b4404f8c6907023a9c18a9472980709ec745878d1d76182c3079655087a384c25b80932a4d255e1678eb500a60124308860f12ae03e4709809f006e047c20195ea92af118c3fc82cf1d4e013c75f8eb508f63a94132803f12ae1dfc3f08ea71d7e099430594fd1b82521a4abd4ef1d7205ccb368e72859f3afc75a847b1ca6361c70980f9059e255c0bb81791d56507475c495788c63a943fc8ea7009e3afc132803f0092182c307877d0f16255c7458e212dd9255e3fc8ea700a6184430780a701be00dc739811725ad0b3e75a8d871c2603e47298ebf08f6118c7528265007e014c02486a70d323aa418f8c69059e255c60180df1ce605b49894e21896e10f2601ce13180629ea701c7f923b5361eb5884d51d7531de7558ebf0e8e31da231cebf08c63aac1358d5f1d6a11ec30586110c1e53bc75c817f0e8e31dc7969471057a338413d8e131d5e0a7421e94fd1d1603e425b8eb3037e01444704c77863e1192231cebf1abe3ad4305861104ee586cb27823306860d8c72994ef1d7205e475d846309aa5ac2231c03d1d5e0a7423d86a70d32384c16880f9038e537488984631d4d275613f928c8b7b183463b88ce83db16f40b0412983da04a400a95f3090e1834272929d0c1e182cb7495e71ea2139c7a2412983da) (q (ReplayFast.packedGroup 6 0x7e456141fd85724f720fcc1f9158a1c6c3858731145e23a4449874d072e4af20fccac32b7e2ada0a8c353214104fe3948abe81d31a6416340c589e608aa05fc70d0e261654240960280cf1004af5406180ce005407a80ef00c202fcb2e8e0b02621fe47168e1701d2388c2068637018a383c0fc8e11023a04fc0a8844b0ff6582a0a8c0e91c4615ac2b78e27091a551a09fc0bf01ea031470780672cba03bc70580610ff2385c0988e2d01d2388c31b813f002a103402980eb1c1a07dc2b78e27091a05420fcc1e11c5507de1b788c2827f0054305860d008e28ec30b8e14818b02fc07a80ef1c16078c71540bf80c203f403180150c161834308804328e202fc43480c51d9e014c04f87f91e324b44771811703ee185c7a881fd047a3a6c10285b9027e39943d48355101a07e4b3581e31e0a5454b1f423d8c22182ca388ecf2ba239943fb829d2319081605f80611c0621a20fec0fd017e1844030860b28e23b3c43480530086027c9688117018a018c3e787d50f4e04fca908e80827f3c64021813e83ef03f430880610c1651c405f8ecf10d21fe477180530086027c9688117018a3c6403181f70f9e1f543d381fd1d0204fe09385b92cbe39941aa813e83fb018ca9041f7840a019410f829d2b5d02fe30880610c1651c40778015026202fc7278e370c2e07dc722823d03fa392418c805706c60e0471e82fd0e8e356422281691b6d0d8e7248e4503de0054718953b1c5e57440f2431981de02fc0fe81f71c8a005403081311c9e184430594711c6e185c71c863708060bf67248e4f0c16183471e87471bf107f607780bf03ee391400a80610262393c308860b28e238dc30b804301d6183424682fd03fa38e431b8a3d02a10bf607780bf2d2a393215ec20500ca593211ec0ef017e07dc03086110c1651c471b80430d3e1a9428a823d2d2a010c05f861100c2182ca3880ef1c6e07dc11e812709ca391400a81311c9e185c35387150c1a0af41c083f51c7239041e595230c6e20e412387d12c1e0f4499842bd81de02fc724801500c204c472786110c1651c471b86171c7a07b43a381f3164508f627280ef1c8a005403081311c9e185c38687130c1638c411e848d1c9216542b78da903e62c0211ec0ef1c62005420680610262393c30b806701d6182c306823d1c92580c2b784471b6627f441c8637105a38e4216826f0ab657ac046818b1c5d08f6077801500c2019407581fd1c72548c31b883f0fc2521a0fec05702a107de07780bf045613cc7264151a64657aa074c4f7045502fe05f917903c23d8205fc0530086027c96880610ff204c4308860b28e201740758715017e054407482d726a607f41158163022e005435287130c1a39c473a8e771cfe37c4a588205081a546c12385e903ee1f6a115c60d0c1e19120fec061013e03ac0a880e905ae02fc029804325a2045c3fc81310c22182ca38806300ca3a247748ea31dae16e473781b503fa04fc3d087d90afd05460298043013e4b4408b806102621844305947109ca13ec27b815083fb39bc308860b28e23b5c1aa95e907ea3ca20fbc0150082182c30682050c2e1dc40d18dd082a31c54383870d0e2617ac03087f900ba005402086a70c1618347738ed51d423d0c7b28205081a185c31b95231ba220e43b883cd03463352098c48f1a3502fe030809f00a6010c96886110c1651c408b94b1017d04a62068446817f01843fc806300ca03ac7698ee5040a02fc07482d701bf08f40a940bf89f63d82030c0fb01fa38ec63b8ef5013e52c477c4015802a53bc00a860b0c1e5ba400a80610c16183cb2a812901be02fc09882650632095c13481512bce3b6415e8dfd1ca90546353860b0d3218447618c092c3504c606f80bf00d2019412b8319002a01846e681290c161844b228e6f0262586c119834306c60a7479481c308c638b4a6e96b2826301940948015103a255c76b82d704c20e0477d8e890ff231bc72787b310521e6c751942505fa38b206fc0bf063200540308dcd0252182c30796552c9e062ca7e881d29b20e0406f81312c8a38b43d185bc8263593c40e838100ca09940988e1503ee39d474685fb036e4d2206fcf5f04ca3b4205fc319002a01846e68ddd0252182c30780df1e8e02fcb2a818b1c4e536474e83a72cda3a0a05fc0df0cba3cfc05f8129002a01846e68f4701fa3d7c305860f0cea399c01e94f90f9210f426a81fd1c4d02fe00a860b29fa0c641cb846302a2037c7138129002a01846e68f4701fa3774516890d096e57cc05f8e9d074e2c6c741878d0f0259b433a40bf802a01846e68ddd01be118c7138319072e0544516890d096e04a47a380fd0c161844044808b29b219d4b1e877d03821e2c05f829d04663b4415583f92ccd037e00a80611b9a04a4470812901be0c6400a80611b9a377432e8a2d09e205f4305860f0a5600f43be878b087a00540308dcd025217ecb1f817d096e135471281c109fa08ac0f08e468a5704a406f85fb063200540308dcd1bba1974516817d072e182c307963d2caa062c21e88cf02a2389425b877d0f162c6a06fc0150c16183c710801500c2373409488e100c200546e68ddd063213c432e80df145a04a40be839718ea14ac0a88c030efa01bc3c58855163614b473196e71d3114b66e68d430316233ca6c852d0dce100c7474d439cca) (ReplayFast.packedGroup 6 0xa344dd83f10632290c23286af0d460a04b7c8305058e266436c855911921cbc39b881705c62942011c02112b60d24011802106121192011c2c700422664010895b0042008c03c801d00fa0c94023821b00860f2c8a74043808e010c7dd804520e20f3c1f083ff0afe070488440238632290a010c02307c20084361807a8043100401183e100fa01fc18c867d0e620b1c1a486d9003a01e40238325004210f44a8898b0092453c1eb891a8093008c1a486d9058e1cc403e807f063219f41f0840100f200741928021087a262c3908951008a012435a90811dda0d348c746b5808a010c15583551efd10f602180470e3a1abc33091552aca3f448cd834f0879100601184010043513c0cb83490db2007401081af1406227450b4401860a0d8c01183490db20074184944f032e00840d78949113a252a011c07d00fe0c6433e8731058e0d2402280470d6a1004182830906c6008c4a0893f0e3a19841f885592b660d3c1a8907c8d6b1cc41a489b7132615641e9892888030c6439882c706921ad41f6876b0802262c2ac83d312351dae03e807f063219f439883490db2011438e86af0cc2552c375956507e222e44bb883502a2187235ac349003a01e403e83250d6a008cb5c89408d6b01f403f83190cfa0d2435a840113160fc445546b5808e1984aa5915507e2086c4bb45df86aa0d4c7e9457f869223fcbda89308ab30ca4a5a434d8ea6262c52189e706a60d34398855b0ab252622b9c5df03650d261a483eb00ba0d2600e896f003a0d244b1436387da5be21a4c01d12c2007418c896b0d5e1b2c39280450086011c03e807f06c624f41f682cb060a25cc33e83490e621984ab28151869e05421b1c01d063225ac10d8349803a0c644b586af0e4a180c3a98045008e012403e807f12e619f439886612a9e187483e916d111e15641a4407b851a396202fd06d215e17ec859405b82d20e2a01cc8eb114a30ca011c31912a1007e36586ea803b007400f805f12b5007e00e803900be250c00f82c7127d007e02f894500461cc43a992df003e252c4a08d5b11e5007e36080430092016a00ec3190072008c3a98043009200744f38a43137e1cc436082c71316007c1f0891b135e356c508805b894e17b4270401f8072007418c82c7131648cc4d783d10632290c4f3807b00fa01fc2e595bf0cfa28fc8e8865f06c50076011805b003a007c2b980232b7e565402e89928ae71c74022804713020dc44f783972cc9007e00e80450086011c10d801f109a0f5c8718fbd038244340ea9164803f241402d85730045007602d802300f601e403e807f07d6007c00e890511f215ce66f8928803f0fac02d821b1302008cadf9595132500761f083eb00b6007c4bc86c1003a0c64022804700fa01fc33e87a120f9007e1f0805b063201f403f801f134604f433e8045008e41f433089b6803f0f3c38e86b70652007c4de813d112a15cc32a94f71385007e1f083cf0e3a1b0435a857f003b1d84021801f003a011c02484e11f86129c0dd81b321c915fe02280470a5a15fc4f046b586521c7401187310d6e1d4c0228047027a356c44a866120f617b450b405b808a011c4f889cb0e460b1c4cc821b00b60f8449889bb027a14b450d857f8bda41ea02dc2c71332016c1e5c3d71261016e4f88045008e1dac839403980b627c418c89e70d6a1c74011873111e20b5c01c87a311d623a49a888a1114a224c1e587a713d61b4432c939f285a1d245c3857f13de05fc3ec86eb294a1ba23d3d4f704a61cfca9b86552fd2251496c89808f471e8c01143cb8e3a008c398874b275a19541e547a3972627ba3b5c13d1261016e3b5807b00fe0c642e582c70f46290c49889991bb2256c3b0805a8f470c640228043009256fc3d187a7214a3e343b08427016e016c4a847a78632010c024813d1316109c8e181c71fd11e8e18c807b00f20114023804900fa01fc48d88f9084e470c852835522d11dae163831900be01ec03c8043009201f403f87a3127e262c3b588f88f47011402380490f46109c8b590a7043604f447947a3808a010c4a8891b016e04f47c747a1931619844c94675809a4e6a32ed22d0c8b491c517462d8df24c12307c603267917ae10d955e8b7b0aa48a945b9a2160d5488e4537a0d65d5486f452d87ae067cb0a44fd9f06418c0db9054804713c402e807d0632016c01144f187f213f41a184f08a5705ec84644f194c227d403d807f0ec2172cadf893709e113f64ce83311c0913c602290b088c71114956443d855624fa200c319135d0fd6399865f26290d8e03e807f0caa1984a7b8a3b06c6270a1e5d4f713d50dbe38e957886d3039c37082ff05f21aa412989da86c7011c02486bd06c5085e96c83d1042d0d8e33d862c86331ca46e742c786620ea4b80405f87da016a02ec72b06625e9a02dc2890d863962006c05700aa1c5c387839480170414bdf4009820e0b1a003c05b001a002c004800700ba0d540e3805f2afd0bf62409284858f120427b8536847b1b9c23d93a6840b5194395836883f305bc510413f95822af45628ac30e621b2c09f82470cbe081209fc13f157207e455a94350caa2b143658abd15861cc4102c76711d2224c98a8ab6827f2af409f859d156d04fe5628ac11586565409f41f995822af45628ac3145e23b43bc81f91572147c92f8ab683f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d747ee48c78e4e0ca44634a2d81124fc2513c6b10a46354a307c3290c1d0c0e12983028feb13cc2fc47f3a93a31c43938d8c8abb0a94078826105be0c4c3fa87f2886f133c21b42bb821a0aecb4b855c944b067c19483d329a649acb904a218c0206dcba1401d8a9217c400e481781fa1d343a488172651286e34486852fe5285e9e689fe94275e4c4ff4a1190f621fc98c82e88f630cc41b9423d807a05d407d877281bf09a411e401184b61ec43cc80d3001e004406f4a0381da5ce44a143038dba522c22c80e706060a54148899d006e058ca1f49ff91da511caa0846493eb17dc28a49f18af217e24f7ca7d155e54fc56149e98b5a32da4f3c26d2e81275eb639398842f0c2410b49b3936640fc071899c936f5c144ce4763a4ae5ad228ac73f0dba1f7c971845d04a21d8a00ed43525c609cc128845d0e7e1b743ef89b70b1e28d40b3818712d6007428a476382d21d8c4bb859881c305a490482530dbe50fc22d899d01c25f9a4e2d38b033e53224e0d62b28ba3e324c7c20103fe02324b6c3092d8125563aa936c894b129420d4921829600c411848d5a80e1efc26a940c8f7f032c066802b28710a6635e86ab258a0a6498180368f7721a439385412ae50ac601d804105611a0e01d8041138a285435c84c08c370d044b541cd91aa4b549c240b5944a07344ff80b513d107360e68a130c3607244e040b58d06275c5298041007a167403e80b510ad1a0e0e68a130c3627042f68a53008200f492189ff0e7227a42ce807d10ae486c9828a488c37293c020803b13d2186c42e8849097a148c524461b808200f4adf807c8563148c25e41cd9242073430d824714a6293c5248b9311d61fac1ef89550d660f5c158898f280225b230dc04107aa0f4c4aa898f14a6293c5248b9311d652cc9a8861b1471073601d803d0f7e1a0c34089e7048e067c0e687bb25f614e42ea89eb8e020ef24f3c7bf13d6279c4aa49eb93d60a341f385cd0076010401e941b212a3e0c84e84d50bdd27ae3df89e727be25524f3c6b314911efe3df89e90e3e293a3dfc03b007a279c0e687bf10b627a42a1973293cf065c0cf8247007600fc01e83e1078e56e433f83c9064e263c4aa828113c30d749b282b4856300ec01f82b0939705c40a9945924ed23d607d81f8803b007447a49c3803a365a4dfc01d1b09253e00e894e8853007421449bd803a2a9a4ddc01d1461179600e85e4936f00749ed49af803a50ea4d6c01d144d26a600e89ac8867007421949a3803a4b72437c01d10dd267600e94c28eeb00743ba4999803a5a8a4c9c01d2489060e00e8182931700746364987803a57624c0c01d242925e600e947892ef00749be4975803a4d1a45dc01d117525ce00e931c92df0074906496b803a4ba24b1c01d25b5258600e920a92bf007492e4037803a00da046c01d0119206e36c881a92b70aa41528f6a92af0aa41528fbe849b007412649518dae1ce43b392471939252e00e848d2635054e0b88152845b022c267968d045a10fa49ec72b1279244e0e1971a8f7b1d543de444784c2111a0fcc11d03f114b6392852c90371ce495d443d8a3610f210bc285042d105635084148ed318443b447ef8db2206a2b3c7230acd12be1e889128237046c3f7412988d604a2057c4af015d002e177800a800f0aac00349498bea32b24a2c54b130d250e0769424867b0cf4bb543738e560dca1bcc72b06f10c7618e824905f12506395928885d31d5c174419d8d76067249fc2892d2124f61989676926f1cac93149318e66332a494c6a11351246eadf8c6292271c94b0a490d8eaa356a482c69b2f6d10be0b9842e91ff1cacaa848f38d625cc2478c01d092209f499b48e19192233e324938291931cacb314899857e46322bfc4b90afd213663f8901175a2cc44268e008ca7194c47548958d8249fa434c72728c121565c993690c3520ee039805900aa01dc3828709122520e634b869b0a1d20a621391e8903b3ed48a084b9226d205e0be817b0e991fe64729569256d1fde28485030d551fbe0de8d288fab0b6c12d87b08f9f0074a6192ea8f4f007494f92fe8f47138426f8487020e14ea3cdc01d1971111e15395270022087a009c79b1076035400984468f4300ec07687728ed7513406382c52d2d1bce3a081690b291ad604280830cf51a561c59429071d18fe246950c8aff03d458d4569807a00ec7bd4205831a08122b0c6af0e6a16946d644f18e6a1694600443d892e1b342744401a8b2055a1e5c2df05ba460a1b1d02320360b6c817434d8a464e2c97d888316290d26359828306120aba19bcd8f04361c9435b8329050a0f4440192d9112a223c44c85390fde0ef415a81bb15f50c66017803303650b8e0b9817123690b1e31f867282a31cac19b837881cb05cc0aa40af852a0394057407f8a46146c64c407d8ad21bcc2b0407b8d860b2c168820b0469017600e80552699011e184958a808b19841114021827a16b4858401d804213c418c8021148a298438e8a5b0cc21abc00e89750d9e01f403f867d008a01744ce804712be0d8c18284030dd622e441a861d00f305448d683552121011e00e8079008e01f414e830904360c948aa40499b964a9c9b140438eaa1a52011c49b256100860118021058e26641f686c31cb20a344dd804307a624c2021c349004600841f686c31cb2) (ReplayFast.packedGroup 6 0x3da2705c17902da42f206ac0d50f2a37d2702c16f02fa41221afd6a906bd380e23e96688a7b043429e49cb823a272a6fec3f9071d37e602093bc9be3101495e479f8ad604a21d5c6990d4a1372094c4e707561e7c0944de781f21dcc3c087950f1a5ad428c80ba9bcb3ecc0df90dc9bbb37746f2826904b646026f2cddd22ee097c8c54ddd84ba09ac133917e9ba3444412e91229b9f0d441aa91569b9b07d499d80d29b8309acbab4db3885212449e5482383be163a226c56f29e21fec22647a99826315c1f88bb487b306f4b9a83b30f52208c1ec4daf82da594c6374dada80a00da6c3c7290d7659f2596c54316590a661f083411b0e56b439486bb0c164bd41ef92b90d520a6403a805700b2522cb3a4d838166360a6d4c543142d232e27e81c51195361e1f08d872445365e23285230a3e33b26c3c3e10c4a06bc2f74d858e7a16526afd4171221186e91893c12b5a186a6add2092aee4f1c01a96289ab306f40df8f7a89fb436427e401185ba00426a9ca1b05ed350e3398485253a56aa10ac1b3042a00da51fca3f145d270e4e193c09a531ac44528849097634fc3744cdb8e4e512a66ac72b0c1a1cfca724ccf831e04443cd4ccb890e543265cc20b046132de0bc817d02fe4182656c6a50d3e143a64ec03d2cb53266026830101aa00043b94c8989aa533a640c10d090e5b12429c48f0a7514a623988530a51189e104929b00ae122c3139287056e258cb5245c38322170a63bc54313d31c7c4f44c758bfa205c2ff46458c8a28aa4d3c087134d31b6018802b0535318e1ad941128bd30262ce927106b5300e2ce8cdb06b52ff6370943697ef067c1de926f11652efe32b90fe97430a1c4e242118506148c1084b9f914a55825cec1e503ce039c2fc4b3b8a462cea5cdc10501192e46b8281b294531b2c5144b8f850a27125c4c4a30dba143a5bec05500ae0e2a5b8c8830bfd1b9632a956085d321ec43f88490fd64c6425f96f10dca0ba25b2c05704e602325b1c9eb11ce4c42510c84910ee1de45104b5b87aa28c25a6c20d046d298e4ab8a629633071c0e2906c8c83568c2dec5bd054a0aac7e745bd8b7a3f122a7c54f1f5e449c0e390648a9f153c0e1864095c3148c28c8ae6959f2c64567851b15c12cee28d8b62966b3f7c84f81c1225d2c6e31c83d117ed2af61558aa78c2e18e253bc08501160c9203fc07f287a333a03fc07f1912147c6404a63a2c20a9c7ec4a61854e3f6a4adc95b20320a9c7b7404387aa010a19bcc4916ee0cdc6594a5b833e2272529c19f142d293eb5496ab0365010e14286b90085225e213889710be01f2296c13d0a5927ae91c8877033e534c2e8869313d528fe476877924252896291946893630f4c2ac49538e4e26c24a7d15f234e0d4c8494639973e2e844a986391712289436886d70db2253a31ccb9114a62e8451f8b3b0e56131c1f586992ec22df42d28638947f2e843988a4f169a29dc1e98559166a2e445298b71027a2e7451f931511a6234442c921b135628bc5be924316c9294e5d08b9d17221b2c5128b890bda2dc45ad8a51ab7e3372512cba10e62293c5a68a77033e244444e88e716fa21dc3328a251675293e5278b9e8a9f153c8494a4f97421cc453b8b9125ea0a4c59a86d927b22cec527858516f9293e5d0876711d2216c4348b709443126435885231442174a19ac33504651ef63de887894934a2c522c6e71629253e5cd8b6506062cd2258c4b1129d28fe32a865f29ee2e6a31cd74716b62e7466e8b908adb1cd444f8893285618e42b68748852f0f5c5a94019a7b2006490b8c6125ea0f7c34e8297189228fc63987292c52107463f947d149128fe00c83df167e1adc1f09233177e513c0cb921718c231f463f866112da5de445b43418682069c1e34a3d8e3e571a41ac71d106a224c30e874b04260e5c1b94a1dab7e4e524b9cd4b198221e4a0446d597561b545af422386a2070c88f401987c2088c3128343242e036c2f78a3f0031190683281c51f09006690b83e1044600641a189011662119453182030c4a17bc06d8641175a0f5c84092330612302a320c3e12b5a1ca431286bb0c8100661f095ad148a0062320c28d285e49a438b834112e60304a9884d5006e18a420d86412cf5006650e83e10446189490b85ef068651f439486bb01b64bd41ef92af289e48cc3549629032e107451e8a491b3227dc57d8be700320a62524d44f032e150cadf855f2fa6215a50ec3e10446189490b85ef0e520d0c06d8a1d1bbe2c4c97a83df255e48cc3548b8f05322ff400cc3d706120062522c3e10446189490b85ef0686036c51fc3e1080656b439486bb25ea0f7c95792330d5258a4b259303295207ec13e922b064a1cfc038929f053121360e38faa84470f7c90b8a3f0446375c5898d7d027a0d0c1f092f5052e080c6f24223844615142a185851ae1088e4268d8f109a088a401d567097d088e51f83e124662f9c57d83d71b32200c1114a43884e4e44978484d947e0f84a2792f5052e0d0c11b819714861c9c101884d2b7e174443d887926a2216c96c85630cc225f2521c3431c0256fc1018b2507ae04f484d85850b8128fe5d68ba10e4a485c5c7944f032e28f651e8b7714fe56fc2e8813d2bf128f62a18b76947706bc4b74a398506084251ad6d111d528c636086c3146251343ae91c89463)) (q (ReplayFast.packedGroup 6 0x14aa2b9c0ad0ae531ae0b7815692db1acc4b647a180961e824d4c259290d24a60848e9691fb23f4494494582ea381221bc487086d21be12c930e895712ac4a245718e0215c23d3cb7d0f4d1e8e07792b28ed31ac49db467b8e3a31aa06fc0ff01bd15f6395886e8a1b1cf44d444db9aae146c68e405387f2014a208c051009640da029c05307fe143420844a981f603f48d0441187da543c723405380a60faca32405387fe014a043c48d022214ea029c50d25de3b8428685f70eb615f42bc85770ebe0fb41f580530a6e1d44b538ddd0ad61044248970b2dca021c3b4867b2d764824b2344119c4e14dc8698e491c95014e6ee857700a61e8c26d8e99082212a44de4ee18a1a391e0f2857d03d139163829786862703c406c934306251d8e80b906b217e3ed43b188c29c872d547e690231d02446a6eec107130914363ad850d014e078402983e11bba152418589871379377605381b3025a4af2286c3ff2c8614349a592aa92531a9434f85108b073774721450d9dc24d2c2c189290bee14322c1c57b0b0607aa494c9291c1b1c2c95e492982d25a9c9a58ee103d615dc3af83e107da0fac18c82f512525bfc70684912dca573c0439147279218c433e4e0d86fa383c5678e1b1c1a392c9cc875103ea39143e48e431c8e1e02494ce9912525c321e0c3c125793b8e09a91469dc327642fb816903d539de80b94c51f6904e625181388f9b1b843e6927c9a3f03bc07d9022911b223430e498d9cee42a234bcd1f13190bee34b869d05f53b7e4ce9768828305d40a04ed3a3a644140dc9148982b3b4c60a906b0372416a60aced303863052769d09d225a06d48784ed182f605bc8634ecfa20a42d40da91489d9b03bc07a8f6e9d970a941548fa69d8b2df44ba4ec384ea08e2760d18d1c5d3af675e91409c1b39fc70686e71c963af685681c11fe119fe01e9366866b19fc19a4eb582225a12759d2c70dd9394635786b30c710cd685b8e7d237247541a88a9a828f051c1c74239866a08e233fd0b71ca247521e4c67f27ba0f224c6c98d1a453ac609081b29d2f584ca964e51837a441a706ce9722952d567068b549c6b394471a4ea79c764c3219fc1ab067e00da750c1c321593946728907f069e41c2706c0fb1c19388680790f705c2439a70dce211c35004607880109cfb475488383b323c539ee73e8e7b22593a7e0db8ff08b9301dc03985c89d1b099c9864e818122035229bce810a6d0f2e87d90ad036a45021b1c3cb06c63a348ce4e9da15a3fc40dd90fa9d373a7474d8f7f038a420274ed1151f52071c82f44df89461b0426f401182e2004274dc1c103863f1a064c0a101913a66a778e909cfb39f47ee81b721e139f60dc8e7c9d2f42dc0e08ffa9cff3a5c88d4e239cfe388a72fce5f20093a5e7e681c121093a4634c86a509b136b634c86a509c10cd619a96f286e356b41a08dac866b0cd41b84e8fa28247240e28ff09d1b0b848bd4e8386625bca1c6d5b127920e3260ac1bd21bd303660685231829394671a835506a24532707c04d1c1d391e72892009c87390c723914d04ca462a725ce4b22813a069b7905b036e3e3a6acd2812e19232e83381c71f6113f646584fd1ab23e748274e7f9f263f840e090a09737070c0e28f8a84fb09f45cd4e7d838a3e9273dcfb5037e437a656cf9b0382412a1e5c3cb06c523f647e8cac9cef07047f64e758182030c09c4e739f6206fc86d4e7185720b143554e6d8272031a733d099036a43b2732d14b23aa070c85b4e638d364fd2730c6972fc138be7308e2f20d50ab639088c505593986b7781c503863e3a717d32b1f69388e898906f038e3ee268fc6610cbe347a567ce231c5d1d465678ae10a3e2b1a3a7d6252bc91bbe3a786ef0ea1397e0e08f749cb31abc38e95851801143e4b5850e9c6b453c8c3835321010b5603c8e3520f90b2616482d49cab365c0b04e5188ee11c48f245b98b724174830834f20c5393e7288e4f21320d4c8b04e519c9e0d441a790789c9f4564845835523510df601e804100763e1a17fc37d0e321a9c17f4e279c4e393a707c0511c1d38be717904302e241825ffd7b30a3e2ffa5d2c6611749390e7238e42863f1834339831e9c4f03ec7134e4f9c4e03fc07b8fb09c3300f401f803b1ef9229e00a82cb1c323bbc77d8abd1d850bfe17f88a69c7738ec131826b22e9393604c80d49c97446c373914a9c7b013471e4e41808203f47204e2181f6388270dce1b1c41388e0ba8e229c9305bc99c81f49c3703fc70d4e4784d209841338ddd22b9390e6ee8e429c8b2d3411b86110e31377612b95bd1bb9390e131826b22a93906239934481af1e843ca80d69c7b013c02590089c77456c13291b89c731f441104e33809a38ca71bc05704de02322dcc5b906a20d4c8864e35a2ba0d448b3482390461652719c04b200d380e1358e028a5732dc2954e318bf63e32717c17702ea05b485d4b9b80a62e6a713ce2701ea03f47e44e279f5203e488c4b5596aa40440768fa89c4b389471380f901e63da2713cfb101da4052712c0f501fa03bc7b84e2382f605bc8224e21a926523c810435f890e0d7a5aac0f501de3db21afc10d06bd2cee59d8b548fbf1b7c3ef4e0b82ea382a70dc0f1202911fe02c847f0119385e0ba81f49c2348042fd92049c1f012c8054aa7854e2a9a706c0f101ee) (q (ReplayFast.packedGroup 6 0x40e42fd9016832b10240ca89748bc356c465c94ec8b8b3dcc7cc80ef060237d22dec2631ba23844313910e896305f40b790d487232d5472181f50f8a1e547a380d905523dd21a3c2e31c4a07d43e28795068e17ec869830120710d1e7fa96b520750c8e07a80ef1ee90aee1f89234842b085415d924d1ed608549268625057625bc1918f350722100ca4083a92b363e6c7c98f8f0b7a23a42918893068e0a948b743919e6a4934312896f0b8a131c74184b10d3659b41989287072217a22e2cf9b1f263e3c36588eb114a16f42e28c4c8b7b2b5c5648a9d19be2b42191d24d064512ce29884158a5e3d6a191d7af0a650aee10a8625249a165c36184d30e0a1c242f486a90d4212cc25696c31f0e0c8c1bd84150ce6384415d8c151cf6053c04096ca85770aec3a78af7164220a456a42bb8ea22b8210ac811042a0aec51d85bd08063cd473186250bea17846f58ec124ea3a8417a8f7f1c95178679a81972c0e2d8474745bdad3e0c36b738e2e8577085440885970d861c2420182bb0bc2077c18685f511c63cd4b738e2f0b2e1c2ca1784030e121c1426986c30c4a0ebc1d6839506f6430c166942305164a0c3ba8ec3278e4c1c73a8e4b0b7a3c1c79b897d215516f62de8cbb195e327c4a88c8c8b7b0f4c1f88bba861b077c2f096e71c5e100c2cb870b0e121c1426986c30c4a578408692730836345c3ba421594760854408830d08060ea4a408e630bc23cd4312959b1f363e4c7c78e5111d623a49a88893068e255c15296072e8e1b0426c871b027e107430f8b1a868f29c453e84f10c710c3610a862510223e1c1a385b323a6178c20187090eca1a741d4830b2bde5a7cacd85e5061a489c2de4347875207840ef969f0c4a49d4acd8e190c4a3e1c28b83970bea14cc7ce97470d82138409f848729fa56447078fa5068e53dc7d38e511f1e1b2c3a795449f4f119453d8aad16424714aa14fa5a37e3e4c58d8f8f2aa629f435f8aae9c8f195472342158c4a20442cb86c309a61c243858403057650bc2f0813f042a238c2fa81e11f3a0d1ca11955505f13e767ce8b2e868f0fc45458a89152e2a0454a8a8715220d1c9c24ec3883619347bf8364842b204420186c30b2e1c2415d81df0e1650bc38284d30c4a06b40d485f529f601ecaf0810d24e6085468bc28b2b120e5253bd149038642d2408ca3b102229dc204918d1d823cd473181971a2e3a3c2fa8b609d831b04bb74b619caa01fc79585a507aa17ec5c28b61147e2d6268bc81114ee102468b83051cc63cd431285f503be3b0472883db0eca1a747618f9d95d62c94584856116613b06bf68ec09f372b1453f83d115613b0e3658f8f11d6229498b874f003d3b063d88f929a2f238c7318f350c4a269c0ef85f529b23b0c7608e8307b65d1c7c987511c9e1ea468b8c0915413e4e5bd8ac087b71c141ed4ea196f62d3c1eb8c1694ef204473185970e0a1c2cb6e48119f0e1024750969f14ee3e4c2fa80e7102216cc240950c9f2714ccae486c1090e138253bcf6f14ee16cc2fa95c89d433e1c2cb87050e121c2c7504f8f97260d6c5834f8ba9b258046f58a2c9c97392c7084f87894e12b42994ea1adba178a725d4811c961b9c7504039807255027c2c10d299d3dfe042924889b7136c7834ecb84a60e2a4abcf6912ae51fc3c2495792ae17ec7654e119c22452a7b4cf691f960aac8a84f6985520a947e045bd8b7a540c7b44f7986122f9a701c17f1c050e4638783909ee33dc42d6859d17e53dc65f285a517b93dbe53b950c9d4f05f47534f2b9e5607148a24f6da46655ea7b5cc150f7e39ea6ddc3a912790a6eb75829b041e0dca388c149005636ec0f244b186e61c4438b84b10bd13da67fb91ed22e22af49034f5b875e0eb40464f4f8b62558a7a3cfdd128640b2471d1dd23b217ec89a474b8e62238c3a54f45a7fe1d9a15dc5e31cc61a8415d94f49e8742fc89d856f22890a8e97982a328bd183e3ab860e9e7f16749d14f3d8d96227268bcc5718e630ec6168d1718913cee2d6865c9e7355f42fe4f37ae0e35c4768c5a50b3a366a6f9c4db1be50b8e76882e3217d3cd68e6912d0bf64722731ce6322913cce88d82a5221d37260448dc89e630a2c01b4e63a3fe17ec90142bb8576398a3d0c7950f4139360778e4c9e5f05bc06a4f2d82fa17ec87d8e4d20713cae7fa960722013c8643e89fe937f041c82643cd8d4e1c544df83cc814b543c065944d014a1442789d0f505ea3b3a271c4e32e1932b665690be9cbf397c80b4ae195c22b52783cd2d0a32358235ec6bd2c51354e2a18d529e0b41ac03590be9e07095c34a4f01831a5e2277fc169049309241c549878d4a261c9664507a632141a128c251006d3be62a197f0936f26dc1c74ef58ea61cdc9d993109de7150c9a093629dd7486c9284e89a7a6220a457c6d7115d207e36b86b9050a54fca5c93190dee4e1a1d3c015083a207c75f8f511c5a3a8c1d38e8889b73bac26d851f19dd3bbe82094c51ff5014e1fe80529dd7148c26d4ee9a4ae250a0fbc46d03ed3b9e125838a88bb11745c44ee182c2028c679440d881a11ac22540538ec2014a1a4c7e506913a663e386d29d2f0474b054e4986122d4a723c64d0e9d38162a492529aaf26741c749bb95e2028c0b049af8be626ea1b7c73306dd0cfe4d79240834f069c19f452b82ea) (ReplayFast.packedGroup 6 0x1a3e0cf8bf70d162272329c3290e4219363ab868e8bc71b4452d43b9833e0ee22efc545146d171632f81cc8b7b08ecbcb45758eea48fa284c1e509f6079a00bc731002d14162fc8ece8a07286c44e44718bf211c2277c3e124b50b0e1618eba89bf597c75744b18a6e1d8427e42bba4760aea254c5ed2b6d129687a876108e32cd458c8fb703863e4221fd689136d10ce16f82e122f901e603c90f2842b409c8c391a90dce085203cd1ad2336433c8b38079139510be7e99087037643aa208c69b0d42129cb6543d99a6216b46a3411b807a4fbc08d43b3890a59c45b243ab802a10741d54391a24641ac1a9910e86c709dc1c54347807a00ec7c143359a721694698432396fa0e3c6ab871709490c5e13b823086271c54670837885972d442d28b4683f307e4165430d8112020429d43019f06177c7de42e39962169465242cb99e216b468442c99b2e16b42d28d6d0a3e34c2112c2250b5a167462a4225987a1694623421d890e4f5a10ac099062d082e0b9817902fe41120fcc5a50b3a33ea0cac0010e0e1a643b24001800206520fac0a11d6106961d496f2832b18940b080a30b42360ca5f8d7f02731c7433086cb172648644758397114a556420440ed8cc2194a06cc9690ecd035e198966d2de503567ad840881930ea411287b080970ea4bf687b0802f1cd46d840018002005c76992030027004c2d6859d160d005e000821500963fe40648e6323a647c48a49203038a3e2c00b40c99ff2398c8e98625090e10fc21d8f8b1bd61b0401a83191c5e1d94385920327c6298411b82ab22e5012e0008e6323a60854af085bd14ee47c49018017a16a156c009ca3b15f1000610a85f90026000479a88e3002e07840f185050a12140c4a8925b1cf623d416485fb01fa43540fc9100802f00040098403042a17e4272801701aa079200bc0010026100c79a82150bf21394312819703be178c171804b002e389426f80c91d1e38bc06b86c310723cac2fd8479217e448c0018dd104d64c1c70840d7898e5802064c34702421aa200bc21503be000400984030bf20284219810b05ea031c2cb8195027210c43828d568003004c10a85f90c4a1fd427784f909f6044ca5381a501b200040f2966d0806005c8a2912d21be44d48878fb50b7241ac65b82ab07b1005e70c8e7b08220c8c92d852b1c763a0c19a930d08fa11c48fa40018c4a17e427784f9022603640d284fb0fea1044a5384e503be100c1718e3b019206942088625294e005c0fa8625294e38ec17181a5064612c43e594bd01da035c25b87631dde000423e8ea681af54346658f6f08d23fac81982d701ad03b61ed8596802f4734511801681934514896901722463ed407680c883eb3e2c71741a582261daa06cc275056e15d49438325041653b2064c0c9085e000c23e913c81933e5486090b900762042001c30119321dcc3cc80032919005e4ab85c501ea255c2e2803b03ea03243e4903d206a005c81440c99d02171200bc26b29f1004e10a85f909ca004c79a9481002e077c0f18e1b0bc61024471821d05be305406c87970f2a1ee43e280c921be41ac1d980990349032670b8f2d2161005e10a80131e6a17e400b81e10a0a496c20488e30192305473d818b2d6237ac0a740c981920b2686f8f4307662ae2064d481095212c43e287ad103a17ec86990fb281647ca00bc1e5042a004c2f186251e6a1f5470d94810bf2139447182df01b21e64189821500263cd40e181c5002e17ec74784332159005e85884331fe9004e10a85f909ca18943fa84ef09f213ec00981df081208741648c15002e0b2c0648a610f0a05f41c8838106c5032616591cd1ed225ba00bc18524b6189408683930f362c5c2cb8705027e0e0473e83631c8e2a52009c2150bf213ec3fa84e50192451485f901722363d0c89d80f108de004c3d980e5001e005ca9c40c9842a17e427d81e508121934064830c8c9b08542fc84ef09f210244ba84fb1a3e139425887c50f2a032432682cb02fa2984721839112b60b7cb5a8fe4819308542fc84ef09f203242044aed8b5a28ee2d28aec8593189413b82c914760ea4acd42c985920e4a4b7c96f14f90e4e086839328992b8648d8d7a94c329f42d28a7081931fd406449758c4a09dc4ba8a3b2b3608cc1f2949694771894269807a92eb028408682c9244125be53d8a7f082b565431c40c9821a105406447d5a90217e42728e1b0bc6238c16f80d90f321e543e284b10627451485f81730faa4444189837b09a64a1a189d10f1e66098418944b1896207d24abc17b02de4312326cff521aa40ec0488f2e8a7b3da48b18a612329032608680c90a7a5a742cb86c301161c1438586ab0c9a4a0c1ca40d5acda178c79a8c1501aa437c8a0912320d6026407994eb0235035607780d51e5a026488040d581de0354796817b2369178e2f1903a92a339c4a8748f59fe243ec8a090d301ea07e23b5c76b1ce20e4e9ee8392905303f40fc481da1aa23d48804811869e380a2dec12101425a7c0d993df2c010d1e171834722823ed473b9145202e38cc89184790076024440e8de704d616f23b1ce77064607d43e3878b01aa02ec7ba44338bf2048405081b32b5a25ac3b18811086658049ef893690230484b0394cf27be4f823b1c4f92d3e4b147c2471b9cc23562354c3470ec645142ce8f048bc7)))) (q (q (ReplayFast.packedGroup 6 0x17fc3298c11036a26aa40ac89310b6205461f896f18bd23d61ad88e91126219c42d86cb0e72144443485a50e424a2c3a686690cbe0e6c15985451e7a4efc17b819b093e15c2159c2b3194d20563e4886918b613c462f47c995c235ec6008d748e070374251801709ca08bc1ef89fb0e06371462b8da7197e2fd4390819f07a60ca4ae181cf9e6e35c440a8de3039d1c0e1f687031b3211946ef8c7d0f92338a381d48328fa1c0c60d8c7f18c2312439a97c727ce21e42788d4b18e51c0ea418f370b820cb43ab83d306523c6c3cd87350e061eec98c8d7d17ce067cae1479b9bc2366cbe3933510d10cb679b8cc919ca32cc3aa8735027a21a49f38ef910ae4a2cbed83f50d1a127c41e86690f760cb42b8422f81ba17d40d2c3ed0b65037600b81a501ba08bc58b85bb0f361194629873112c91e6e320879b18aa312c61087b992ae2e4a3cdc6cb07a61e6c39889b117aa2fa44ab89108f3736946848bf30d621ee2320c24b196a32144ab93048b7716ec320868f18ba115622a8bba8d1f1ce41e9832913621a3c5fc4641998a32343208bcc8b771b2c1ad88ed0ef216ec32985a5162a33746068a5b1845194e60c8a5b18bd16ee1ad88e91126219c36587390b761694390928b19ba195432f865313621e6a329cc87048e526c22088048b771ce42dd89b114b62fea2ddccc72b6a323a117c6c307ce17bc2dd942e81bb069400b84ad0bea23d4361813513f6170432980dd18aa314c61089830f52089461e85230d6224c4628822f23ad037625689fb11ea26cc39880dd12cb32ec4d88bf081bb0fb439885c1095a27ec09a86c301ba0f4c4d88bd512ca3dc45ee85230d62471c498822f17dd037609a86c311ea17d42568c85134a329429186b11262037412349b3895a27ec09a86c311ea119465e8d0914122fcc1e9852313620fc41f687371b7a08bc8dd46538b820fb432982250d2226845dd8c1713470fc48ef49a18e720d6caca8cdd11d2309c60f896f8a82352a348c465188e300c61546538a2216947ac91cf07a6169439c87530ca632bc5e685410db2499495a46538b4a1ce43a9835b19ba23a4641854124c9144639c846506b623a442d8869196226c45f241a5802e0f7c2888b170ca6371462b8da71b86342c65f8bf50e420f4c194819f09321ac414386cf034a5662329c65318fe0d366308c7d069a30b2329c55507a61a4468a8d2f0a8a067c39a86530ba11a462aa83d307da1a442d285c10bde4732348c32907a637845d08c0a8aab33246718c91069a3392288c6c307be036c00b85c11e6e0fb428885551b8a282c6e18d0b197e35c429186b107a624c48e3822f1b7d14462fa84ad01b6268463f8c7d185a312429186b1126231e406ec6dd045e03742884555895a27ec36185550eae0f4c1948f1b12de25d43488c0b0d522f9a4bac7571a5e1aa467e496f8eae11943548d988d2351f406d86cf0a46471c516814f2136240409e89f7045e365432f856d1172289a117c5f5095a1b74355828f051608bc3ba4555a8fa036c6718c9117a2339465986cf0a461ac439a8555126221a466c824710ba217c3948d2911b61a34348874d0f761cfc1cb9295251d25a619487ba8d175bc434595b492b70ca4347495791d6239c51088ec92a30ca45c748f5851a06bcac383e7241d238e1948285033e0ef493795f48c9b1934afa488d8d5e223246fc31916fa06cc0b18d56844f0a2c11394149073423c89181c11fa9116622c9686903b3f4ca74911c8963079c52684b09037580471748118d962fc2128c73f100a5a6422c82508bbf0a14b7887e525f614e446f42e98d660a140cf85df093202dc17446f193622f72021c49900860f5437842b393622f7a141c6b306120a0c15947f58cc239623efc59f300a39a4a328f52877331246cd8d7d1a760f4c1dc47d58c0a3bd23e5c51b1a511f2639a890c8f73067c24c86f12ad91e6e5eb8a5b17a90ee639a83b88f0b0a1c1f894ba8de31bc40d240dd81ba142a3bac77512c111561f8819f1035092e39887391979037622a824b01ba3d6a181c73f06051dce39889b084970374071873f08b211544d98edf04960232181c7df0605069637e86f70dfe06923b5cc2d29662d7a354c3290d510ab619482ac8ec71bd434743b98a8a067c32983b88d5304f4c024017802e26ea0d2c64d0ba9005e0d28019002d1a867fc87611fbd190636c95b487cb17bc1f241a5834a02cc6b341a59b06069400b86cb289e02cc0cb889d1ae5171633092d8834b485c00b40a5835e567c4d14017802e334c0598ca8802f005c2d080b31ace35cc6c1819f1e7a168200bc1610146359c00b85a10eae360c3508be10b8a2dbc1ea8285014a17b46f78c4117260ca439088e911ce48e41de819724a65ebc27f853f28563602052c161014616846b38d83002e1a845f085c516de0a141ea85c119e602dc0d28c41014a0ca45c988eb11ce1fac91c9237077a084c10d81971afe5ebc27f92bf1a6a360432a81cc834b058405185a107d60ea419881a5127a59b43df873f07163e5c7ed8d81047615bc31e40a582c2028c67985a11b0617145b78761172623ac42487eb25925bc491b8d35060a084c37085f5014a19022e2c0a3162e54dc69a85c51b011a862d0816101460fc4ae288eb114226c462083eb07520cc40d2893d2cda1cfc1c597811b01) (q (ReplayFast.packedGroup 6 0xe0418582798ec21022108c25104f21cc42e089650d6608445ee8bd51ee202dc2918dd912622fb45f786bb0dba23d478e421193620844642427988ca35bc65e8d090d661c9c09e8329050a02dc2918a391bb227845f98db70426252435d87292d8e18c2128c5c10bea2e0c5c08b6b168e1cc412889b116b22ccc3588523060624c45bf41cf802e2e146e28019052e1c8465f8329050a09e46d3819f039e0ef213ccdc5170a005c2fa85c11e6e35c412888111a15094625485ed2c020082023c0dd065a011c00b827907260f3c39c82510a8a0b2c9e985a5110617fc2fe81b90a2e3cf444e88b31d42265c36c88792b5a0d045dd886712d61e945fe425184a20e4e1e983d70e720e4c2a293d310ae21a45ba83458e7215149e988d111061d4c2d2872106890e4e5c68b491716169414c8414808f011c00b80dd065a09e439c84e504a215149e9888311a20b2c2d285ff0bfa0e4c25b84550a06305c4ca89910ec6205a281c6cb0336296c38f8c1088ab1b0425183e113861704101909b036a3cf444e86d917750e4e00b832d0e72037413c804704a215149e98883059616942ff81f103e617f442187e5072616ec16b84550d96296c6064455967a305c4ca899118520a142ef9413278648da1c9c7390a8a4f4c44185a50bfe07c40f988430fca0a641f095ad2f3608dc1c98b3d132a264461495b5016e1a2ca0986d927863ef21c9d59519ba309a165c7390ea611943658f3d0ca6065c14c83e1078e31c4193949d1aa6311a128c73918ba0d6c40a88e8808f005c06e832d04a2011c39085a50e72139416584b7072615144ad819b27a626e44da85548727005c13c87390ea60e4c662896f0606072c30286a91af10e4e39085a50e7213941ad88e910b6224c43487490cbe11541818d768597005c06e832d04a2011c39085a504f21ce427285bb05ae0b2c2a2895b27a61f9444188d10bfe17f43a4874d03e607c423d826b033626e44da8b4f191a4e9c345419b8e7216942a293d311a21d2444185fd08f6197c0cd42cb81ce1c843a982cb198a2e2c1948303063a072c2f086d1262223ac47493510ada4d6c32a92bf1ba50b2e2d2873906b6337447488930e92197c1818d0e84a30a641f082792b5a08dc02387210b4a1ce412884a30d82270c2e0820322c6426c09e83532b523d12128c3410e42169439c84e52f360b2c2a293d30fca210c44188d10bfe17f43a4874d03de0e5c204830507260944341868b138e205a128c65512b25c5c97b82508727169439c854527a6220c2fe88d10e9211ec2ff81ef116a394450f819a85970b2c6888b8b0bd6374a165d59519ba3432023c279008e11941ad88e910b621a46bd962f1e79011e13c829907c256b411b84650d960d6c72888eb11d223b43f5885b0ef221a4023979b07260b2c2ff8f3d2b6a4efc0db8b5d1a461a4c10d82b4808f128c36089c31b1a2dd40238be48727169c2d1835b11d2216c43488ed0ef223ac3f593511ca21b2cbcd82cb2b6a4efc4e48b5d139a348c349849f25b248bc331967327790b2e5c68dd50bd6344a13cc5f5014a09e41e785b30596089475089a10d210b2e1eb83d305962d045a88cdd1d4109e62e085f504f208941c942798b8217d413c85a50727473c3b0920284f317d405285f508ca14441ad86e112924b8447388ed04f2145c1c992390ef2302430086a119622dd40db93ea868b17fc3a681b9068a140a2aac88311a231d20cdc7390a8a4f4c44185ff03e21b2c1ad8f3d277e0bdc474819b093e219c2b8434d9126205a196c0dd002e1394381834d096e00641968c7f133e266c6308b3f18361cd42d2913313d6067c1428865110a234cafa949b0bfe17f443f846d03e607c498c83bd0dea4a2c3a688170cd65982196c019052e1c0c00b85550e6a1c843e1864d19c61c84272832c8f87005c3818019052e15542d28cc90eae17046be86a90f863c6a2aacde119ca238c5d6434d81ba1c0c00b801912a215541a6464d8a8a19322aac5c10032254414b85548c9b0ca40cf864c8aab169400c85ef1eae3d4c3ef8555050a0ca44ba86a9138a35f24a8cd2f18fe37846728bad052e2542381c0170bea1c0c2e08ed10b6617b4254960107fe398cb4f914526d642c2480cd991ef22dda381c5f5014a005c2e08ed10e06306c59f8c2d2266204605b88f5239d1c0e2fa80a50e051f7e5bb86a916a51c0e14b85f50e061f7a14bd133052d1f7e76891ce8e071c0c76888f51022324467e8757065204f43b087de902302dc40848f591ea581cbd848f58ec25eba408cbab16ee1b545a988692ee61d5c354885d0c721a343428d288e0751f46978ce51b362eb448080b722660a1419488691bb21ae44f088571c02084c29c86bb0e524afc31883bd2dfa3072378c73127a64cb2347c3d7050a0ca40cf94da84974994474422f9fee42cc3b081c7239d037638180dd0946005c11789fb0d1e0f7c378824b0db22042378cc4b18262ed43d4819f0fde285a125c7730de21be412587312aba294a378c76711d2239c42d887711ea1c844c186f11949260e2d68543283e5d24ad048f5997a26c45f94773996a2fa43b98da48d1f128c4fd84e507be115647a868f18ba115460b468f8e7225bc2a293d30d1e215c4348cae92df33144d88bf891eb1ce4365835b11d223b442d877911ea089440a8f3d14b6) (ReplayFast.packedGroup 6 0xffc1fc83fd2a0645048d89481061e297a076c2512eee2e0c1e98c051979008606e8045004208946188c530c8a315a010c5c101ba01140768d311a8a06c464a83d907a6066cbbb852319d217b4281802083370c34299814f0bda0082076c5c101ba03b40cd851f0bda140c0108d6c81db170406e804501da1b042f6850302b60d5c0108ca51ae2277c6b683d306521b5cb0e8a2f05b2065410888eb07da1d6c7b888a516d631943598d691b3a356c32f8d6a81db0374022853301da16b479b944303f21b5c517849711d622943e58c651ad103b606e85c123f21d848e383d307ae03b46028c850cba32fa076c0ed168e06bc87c41f1833633a42918d448337147ca2940dd8336005c0f8846501ba311c1588c7e83e3005c06e819b0566147c28e852118fa31144ca89910dae28bcad088e903e2224c1b442b3962a1cd44438883243628bc6248c7d0a82352c2b08c7282b70ffc31740ed837e06f40dc89c1227d03760cd8017008a03740768465039e00643cd815a839f147c39c93051812239c6bd8877269d03b62fc85c10b4a1cd47ae80ed0032056c19482c9077103b63908735145e23a4473885b112621dc434928b269e35e432a865f0f9235dc14c94f70565037600b85c10336011406e84650a3e03b44f98d9b0e72073c67d85ed06ae144465883d306520b642d185a7068a2dd41f681350c5e00021a2c739260a239c91c88eb114a147c36682850d660ef4376819706220c3c27f840a85b34c144768779184a47e20e7c739260a23b43bc88eb114a21443a9851f0d9a125c0e7922d0f960b64261949e81bb005c2e0819b008a1694390834500320d2c36085ed0a0600846cc851f0ac24eec6c78d950e5218941f68b770d6647e46128889114a356c06e434b8a660d2c07691f919661d84254434b8a3e3c1a1a2c7210e6a005c2d285c1033628bc474885b112621a49458655068a1b042f6834b07da04d43b2862f00021c14385933e869717b41ab8721145e23a4449874d072e23b43bc8c2506950d5e0d784ee869717b425386c1145e239c91c88eb26a25dbc26c950f083a19146578b7b16e60ca44d88285245e2f8c1de8d8b063a065c95f92530e1e0e321a2c5a50cba191467c42c98b3a3d643dd42c18a3e2c52158c51f1811066e0228017058217342fc85450b820cd490185ef096e0b2461d897b12fe30e461787390e3e066c15842c99eb2480c3aa82c906961cd41ab83450ec2473a1abcd3b121a328a1a5cd631a72328439c8968859315143aa801907c21ce48e78203216604f41ab834b038634e450d95488583127400b80450b820cd416482c10bf234cc6a88c971eba3d6435442c9987630e461787390a8230dcaca835b186a352c47442c1808a005c16485ed0a060b02276d0b1228a07047fa42c1866a170416084ec8a0758040a6855124a513b669d8c931a7234dc39c83d30e420d6c8e688e911da0ff44498779234629143a442c9808a0b2400b43358b3a0cd2164c2c919de33b46738ceb0e4204f463142c98a66170416484ed1ac251042328d37193e1d4c1e98f1b0d5113b629184ed06b630244768d390ef22c52276cca31da212a61e991c6859314cc2e087610952365c03f82c90a461cd43ab83291ea61eec69b44a98b8203b419a91f8893b005c00c8299008a127461c8225186a565461b449d87c2080c00b85c1008a06c42fc8d330b3a23ba0d8c3e104061704ad68299008a30140d781b1249a08dc065853309fa10142038e4f059214f459d8b6688ab472c2fd912e887b1ef49b140ed8b3a03b2205cd93060a22844288445081610f4276804f04761e6406782dd0f020be44b8443d91422144222840b09d213b424e968e86d337dc1b496b6876f07c4b30436984d65982165c49b1abd0ac69e9855484a31464422926c84230fc428383b6839f0d6c476877911d6229442888490dae0ac4ab088f3087a4dcc633922d24da11dc028826901e2169c9d4415b996633242ce895281db3ce443440dd97ce1b6c6cc890118b1011e1658b82808b03740238017008a315c59b8c5518a603b46258b9311ce056c60983d513d5056e62a8299189e0894aca40ed98aa005c2fa80a50b82089461e8c1307aa03b461085b30bda0ff418591dd06d21ea2076c6b30a4628e44988bb506063142022c017039e084407686c104a20f5c022815b0e621c8422a868f19761b2c5c988e911ce216c43b8983194911566d187731726039c475935106060c742e285e11b3e1ca4af6415b9b4a32f40cf8b6324ce36f41818bf2808b0f5c36084a305320f844e195ad0b82080c11b82cb008a1054a21815b1ad9105639086cb172623ac47488e726a2216c43b85c5130635a2022cda31b3e01145f442cb9b6e492c6b7425197062de45c087210d962e4c47488e710b621dc4c18b6a81db08440e7801704a203b41658731082a1a3c3208cba882b368c3b98cff0606368432f8393aac20cb645a921b17250b2e6d28465197a34240cf86cb093228442e940ed84a20a641f0979b2b5a08dc165832d0726341c68180ed17250e4eaaf821b0f7236d2196ccff0bd6367a165cd090bd636da128cb8316f22e043dc8b588423073c00b85f5014a094416583d704210b2e00b85f50b8216cc25485ed07fe580473185311e2508462fa80a504222524970848110e65434bf1979706d2))) (q (ReplayFast.packedGroup 6 0x6ccad6942f13321c5c41142238002161411142398b72070c0e28f81069e3df2111c3ab0002100c055421584462e6c83340aba92e077c3a092bd07162df446f929f2e1a1c5c178826f0d2a258c055864b0de504560008585004207542048397000258043ac875d03be078408a84c522f2133405f8b551d360df43a0871b042a08ae0ef80bf0e825c3435181d50a9e0c640f085f70ad60c0411584f50c96388c71e8238860307542a781df03c215ac70786f30e2e4bac11c8e230c86489a11cc35704d225141a2847d26161ecc0ab904703823e5a08ac0210632075420480010eb2078408a80a10366009c2a681398e820eb44de87cf0d3e0bfa08ac02103c2075400087590eba045409c820a842b0f5c1e98297168a2d445968b4882730f5c1e983ab08121d041d683af2e1a138c5278e61086a3a8414b8b510c72394409c420b83aa0004b0083ab0a9e078420487590eba077c25b820b09920d1c08a8e9b1c36525c0008741075a0ebc38d847f149e0c5c70784690916388c1ab8269128a0d14aee87810bf61e347ec902b14c65e2a105c3ab0e82138a101c1b71fb500863b08020826f0c340a7402180420004094d5e301e30dac0a640c187a60f5c094407baa1e0c6ca794021800217dc01094fb09a2133427e837d03b607641008405080e021c29d927310a61d642348e0f0b064e6403d82391c6a01e41eb80c1040603c49d4813704163e340df905880f338d421790e30602085403c4021800217dc20584d50996135c01082c9067a0f4c1eb809f0812042c1e48129057e16e40dc81c320a60d3c828409f800225342fb8403013e182c09a83cd2cbe0c7c750433d800217dc26f821108120bb4106421189be00044a685f70806027e106950f0202027ca79952901aa1f3c228854b083508360b481e48407030416f8dcf20ea0d3c84440c181820d441a78ffe818340340de9000804300042fb81d90816042420287590792076c26b84d50e820cf495e838b06760c9c11d80c11c9e00841e983d70252057419189990882091c31e860519ca33246518cb30e6610f2094c34b169503065be833b07161d04106826d06f61dec0ae89ad1a860c8a010c40516fa000495e833b03b20e2c19e85f708161d6420381db09ae13542b58021203e43a471a918f041a09b41bd877b025205744d68d43232100862028001257a1c5c38a8b7d06761d042fb81d9081604243ac840703b607bc26a802105ae3b2c124898f018205744de8451064503061c5819d2b6219cc83b858300f2080c37384652a860e6c32c8a4101bd00861c584d709aa084406096972b621b8c321894f00f200843738d830b4108461c5833d0e820c8c4cc85790766361c781837b0406084403c874707ed00861c584d7099613549ee95b12a621b1c371864b0c861bcc2c180790b36080c37385ff08ca0084441874305be486c3b3897d2005102e00084fd03b207fc10084050eba0aca1a5cea10a3e2d0a0ddd0ed213206ec7ec420d969a083435e430186020a9c87142b38bee1d0419e92bd06762df438b896309ba5e242ca929d1dce11fa076d099056603b2164c2c906950ee61dc8e73037207147d043b99fb243b40db80ec85db0bb4a7943698b720c040e0904720063ba4635435784d2418c8098fad2256382c16f894308fa1e821a5ce6701d908ae18c846109024a74271822b07550d1684d81c11fb50b6626d8df285930b240dc81c320ad0b2686d81bd20cd0ace0e08fd8804311945f18bf900422f6a128c7d302c108be5dc8bb717622eec5de88751765089623c8782842b0d4c31c8617212906c60d897b28423426c1a99162840743ac8d38215235907f62cc93f9085106c65ff94188337042c0fe953082b742047e381bb21d103b68a087612251037628f8601110a220c43b8eea819f1cec2314047a7a62dc2022ca2506b50086adf89528003005c000802108ca03740228d470a3e369424d86cd1ade4d8c43d885109d6033c97d888318aa04f42fc860103de40fc0f4814f215e26248bc84a48043000406e8045008e008462994431ada254c6d14047986234c41ec8d491a7a1c8409e85430de1008602280010bf2011c186814f29f61b3401080ed02b6066c3ac84d108e20804203853b10a64ed403d419b8b82480c85a91d312363cdc0de82ca82b70114000830d029e03b406e85f9004217040ad875909a211c41178201044a246c79b95030a76214c9da841482b717049018625044a246c79b84152a0503b62fc83ed0ec20ffc282969f21e9011e28f86cd0b8247ec48d8f3709362e4c6af91ff11da1d843bc91cb03721802010c5c10002037402285ef0a6607c401091f9044a04f46b7804501ba00040f885f90a6647fc3b091cb008e03b43008883243628bc5c98d4481db06e40e281c321fa3fcc85794cf010249e2023c01918ae0f4c65f4021a15a58acb00814d029e450487d802b0102031c74f4001802e008406e8dc518aa35bc09e85c1140a282450380470bda140c0ad8e6b2162000483585ab0b5e0fe41fe81f3211e4d7c8424047802e008423280dd008a351c62a8d6f027a147c36685c10a66342424b86b101da066c0d88cbd053230140d783c704062d3402341b187a61e148e48f192132472c7b8875d149a578cb1596010bb2102417681e4833735bc2d785ab0b82281450383ed0ec2) (q (ReplayFast.packedGroup 6 0x160008005004201ec526809f03ca14246ee409f949a027c08382fd0b2204da04fca4d03c901ee001802100f614dc60a83ed2a1d01ee010820d00010086b008021000a000c0008e2f2d3e043404f807b0bee49cca848985104601dc2a5854d01565c6203dc001000600840028e2f2d3e027c7c284cf021a01ec4c284ab021a5a7cb4480ab2e3204540b2854d033502ae0d3942e813f1c142cb407bad1203b2010c00500020f840108a4d24f2048418681b30bee5c12010c3e10002001401083f9000601ec09485f713b101ee1fc8001000a0f8418c94970eb606ec0ef80bf00f606cc013821080f70f84a4b83ed000a00041fc80210eb61d7c0dd85f729f608c42998003063202b42708487018607ea010c3ed2d3d00160018001000a008404f8e7b182a29340f2863300f5027e0108003103600148c682c50806008400180011c1a1d92010c3fd000b000c01080051c5e027c73d4005800a0fe40788000800b008471380031d7a02ac1fc83ed07c20012094c537063208ba002ce7f1072099c29b9497063200042b593f90462088c2fb81e103be27c472f8acf195a056c4c6846d09ce0012055c3ed07f2008400180aa81870fe40b487411bfa0e2c38b81fd104502ae73f883904ce04b475e85371c4e00042b584ed0156398c2fd81e103be056cad8820a8157058405189e313ca0892010c001000602ac0108129182902ae010800107da543c10640218142000c00082030c4a027c01085850632525c0f485972d4e4fe4b3c8e6d27fa53d204fd2750811008600182030c4a0284000856b0042165c2c287050e1220ecb8c9497013e2604411811702ca0784a7e84091c36575ca7a90771cda3dfc73280ab045644b4887906b06aa037a010c0030406189405080010ad6543cb0382f51c361b04042808300e202047bf85850eca030c73297190632525c382811702ca10ec4c080ab20ee0084115c945045619d41348265122641c2010c003225a008406f422f84460002115c9f92199030ea4b8a4f018608c2105d017222242fc89180112235080e00083f90781056e85f8391224636bc8354139820e0bf2001c15b000600041058203080612c409c8319044705a43a0843e8407082c0ad8003040612c210ac1bf1f6d080e09c815b00060004a4b82032d1205a43a0970512ee5f22108c9771379082e3ac815b000600042c281152a1e05a409a81e72e321d04289420382b609e20f4c0a12d4e488208ac1eb03d20594b8c40ab822a02ac8fe847723cd07f61d981f38c921ad208ac479022904b62958cb70259070e895820321dd06ee00080878e82021a0adc00102d2056a060c0c10361066e17e859882b70004001814f83fe0804202814d8e824af4043871703f903b63a080ec813f028404f41398b0a0002096d12102ee05ec834411588e611ec8f740ed8142161404f40ab88ea11f48f5409fa92e25e40b281b2810f05a4a3b92bc800717bc04380010ec21d640018585014217dc0d9812d013e066c771918c813f02840d9854d004e0c640f081d502721022001c0010b0a021c3b09601000217dc00180df1db207542a782510eb21d740ef80ed081202ac2cd857b13b25c3406c809f07160bc411783f11832303c3228c168157580400085f701be3b6405540ed8ec21d643ae808703c2075400085f7080603b44ec8577044503b63b0808703aa58042018e9b292e00042fb800301be3b642a7825103e61d643ae81e101da1314266837d0e8208ac38d81c3038a0c5c7b3855d1ef903b600085f700061d8406f80872c0209440ea820b01b2070c0e28e30810f021c2f7409f9876147c63e4087810e00042fb809f149a58ac0f2950f29e60c6c3b095e30811027e04384d70996134426a800300021d840b480010bee037cb2f81ef013e102417681e481bf09440ad80df0a3e1804442888310ee486c076936301ba3122076cc611726317a06fcc7d08ca0454622409f880a027c10840878bde00042fb8087080e0ff427e894d0eb2053c0a6830d006600ac2a683ab1379021e3b080df00021d742fb84092c5607640ff820101da021c15940ed8002037c204820103fe0764b15875d01d9056e1288c3b187230bc08aca292b4103b695e82b30e2e49cc37940df880a578c27e4003800617ba06cc0ed1736232a05ec8211d5d01fe27e81ef0a6610bc0ad81bb1caa0b6403f87210e620e6c2ac80df0e92234446d921b0ef217fc06c407980f200861eb83d31d420a5c5a18b4901ba2d2a001c7610042077c0f081d5000217dc3ae8759022a15ec4f889d90aee088c2018003014213541914003800200840ea81e10eba1d6408a85f713b215dc111840327f25a9c4f8857b2c02077c2b583ab228e000c14c95ad078608d4ad38239064a0b5c1b440038eb20eac2898e252c022b3c707875d096e00042b5949709c65c340d9838b2f12023c178929b134e388c14e80bd042a11ec13781c503863e247c08f771ece139c135800284df15a413783511b823dec7fe878d2f1509be4269060817b2b3c1a380ed103a11ec1358dc126161e343d980bd02ae3e5a111c409032616142e59789063201dc09c80ad2da5045601080010eb21d740ef85f7022a100c0cd8223098a133405f95c900ee120413795ad068206ac01b8977083509be0558000833702848c681350636066c371873d0a26) (ReplayFast.packedGroup 6 0x5420e85c12d4e4fe42b58059017e02342468e910c1a182c00393f917523d8c0f48f4b002a02f40508467084e146425c8ae303f638a205fc015000e2ea47b18477008205ac0c68193030e39ac7858e85023209ac33a40bd8142005430580c115ad0286b5380071d760284b2180bc80b3001c02b93f9175208447b14057802a107400380591b5a1834305805703d257fc75d8f55042216742ad95bf1cd6574405e966d017e2c1a05ec007029a291a02cc05700b202f2060c42716450166003860d0c16015c0f495ff1eaa3d8406280150e1a1c4c02c859d0ab656fc2138e6b2f5236da02cc21100af4a940038f6280ab201c0ca805900ae0154003860d1ec63b947a08c69035902f6306860b0d2e34847048d268143001c16194cf0229001e0508007080a4cca050c00700e601dc2e58135000e03040388025244202f405040c1832a016402a870d0e26182c306888b0b923a1c50489fd140219647b240bd800e01cc038807500ee1a9c38a814d017a0f1403340a1900e065402c80550c1618344858935123e249432c82ce80cf176c527400780ce04d46708761000e1c540f5840300cf04d4060870d0e2a182c20285810ec203040338135000e4a941bb820e800f001c203800700ce182c050813501b64a940fe88a7041a07fa06dc1350e2a182c30883a5080a5bcc11b8e95254a0dd477d8f291dae39bc75182a5037a046a050c3ff000f019c00380db01ee0284091813519c20c4c0f640f7802a1074386869f0d4a1c4c3068d550262346cb2083ab090a05840518d811dc2163c2858a591ace111469a40db800e182c308947101424a9438a8379002a10743068135231a0e740df8f0908063a545548aab155e23ec32c80da81430ff4003c6a70c161a64952876101420b4409180f703fa080445381ff041618e411c820b002a3b5c7378e2d28de09840038175193a10943c8411b8c1618e43068a6714fa29e432c946e81431d842048761254a028409a81fc81431d84952871504020de403080a1037e579c7948e6f1d4651bca8840a1824e028411240db9e523afc7868ed71cde3a8c030820304c6046a033c0db028e076403341478312051c06d8715026a33840f5840301b506260a392a501b606240e2813519c20c4c1ce81ed88063a54af38a671e523b5c1558e2c838b036c0a392a5026a0c4c6708189002a1074305860d1376100c74a95eb155e2aa455594a114ba1964b2241898e2a182c3088001024651c41bc414787fa036e117870d018206240a340c1845e4a940608135073a1d8406d8409002a182c30683972c9e080445381ff041618e472b82391dae38b430c81c50e9629f2060c22f254a1d8409a8015083a182c34c86110182588c0c696432cda021404583fb26ba229c05e84390455030600a841d0c16183411880c104a207b40008ded2ba209ec1a192a9075631ec79485a90d2e3462060c60b1d7e3aac75c831f018108c6b2782010462094600a95e71df63d447af9645087205f448a8e40828f076420281468473182c30686391c122e945d142018d4e1a641668015083a182c10041ed9dba4b940f6423187520002117c761026a182c3068673045e07f638a860b0c2207f411b422f8d4e1c5434c8379059a0004af38efb1e523b5ca3782a514cd0846305860d1b1208420fec1fd2de508aeaf383a6844b1c3434f87130d4e1c5434c87072c360b3446b950f01060bfc1ca42118c1618346c8420f9e4a083600a860b1eca38ac55e8ed484170a941548e14840705d40bd8e5a83d70dcc0f542019d4a2974668863883ff00543058e1f1d922a9c79440f780c23aa407b8e1283fb005420e86990c2209dc9ae41fbad6223f20f5ca4d2bd5050e2ad8142837f137cb2f8e8b037a394a05ec821017a384c0df8e8a83d3585c0b041c786ce10220e1c665000106eeadf8bc283634a443d8838b0e7e55d20d6c6371401069eadf82e283370ea43d8419580ee01d433c4165aec217ba0adc9e70715053e3398f7f0cfa257c2478b88829b0fac000414bacda079209bc40124ed04a619a83d882473b647098eaf038e394a08ad5df1d7503c624084d12bb503b62e0819481bf17b428140c3838637940e281b91f4503063a38464815b0dc40d5803681571cc4ab5874c80f708040ff807a812f39245e8407f8c92301a03cc98708a60cfa010c7410d29001622a91ce80071d042c2970c8003000c0008079012e1a6c94b85f3000a07440ff83ff0eca0084b1c8e44800b000c0008079012e1a9494b97b92b4a001471796a708210016000800300f217cc185800480f3000c00080790be6567c3ac89ae80f301e40e88003000217cc0a740798eb21d7403f8003035a06a400085f308065a244c381690e8210fc955838b03d601e422d951c80f31524b93859900f2083c179407f80fe1d840018001081258ec955409fa59a1a94208407f80065ee4000400587f2088a001c003000a06240a581231be2000203cc03712ee115a001c005000600040ff8201080a101c1ff862502d2161495e838b0e160dec3b285970d82033470c80790b363ad403d85f713e207540ed8e0f1d3a06c4060807e80f705a40a64079800a0ffc0018001080a4af438587650d8208042cb80cd0c4a05a41c5837b0e2e16143a0840703de021c2ca85f703aa5b1c0fe807901bd008638287090b25))))) (q (q (q (ReplayFast.packedGroup 6 0xcc41d78c8307e233e467d87312b8a23ac47488a512da2d5ca598cf52ae220d21d7d3d9075907e664183ad19f233ec1f594b316ae0ebc0e28ac903f217041ea8645239e17d467343af8d7617bc26343ad80022b221d5c4990a4634a21d3c169287d0e86577839507360fac61f439b868600021cacd79072a0e6c5b68d7d1af652cc6ba83998d5e0e621cdc2ab1af635f40b58d79073630fc1d088ed0ef223ac3f5819b04260ea43598ca7050a199448d85ff03de10241828aef07aa0aba1d0c35b0cca35921cdc34307290e663308731066225045c9416b82d62bba1cac00115dd0e4636c954c8053217446c89e8801b0034014418f801a063a070c00d01c1083e006820e815b0034056437d801a12ca1bdc00d199d0de6006850e81db00340764079801a01e21bac00d0ee90dce006898e818300340604371801a3d6a06ac00d01a90806006820086cb00341b2436f801a252a1b5c00d2ded0da600688f086af00344ea434b801a1cb21a3c00d0bc90936006824c868b00342be433f801a267219ec00d12090cd60068992865700344c54323801a484218bc00d12c10b3e006928c806f003401b408d801a023213cc2cf236509c641a88b8835f0c1403b40b381660aaa006c00d07522df2006c001001901de3658eb280eb0d6c13c40738d5e54d2038ce890bf9019e51a95c4804f49c43b3402597261cc4138400d80e601c4013802500ea01dc0d78323062e24ec49a894d0e6200345be8067036614041cb83a90be6240c47c8917121628bc39085a527fd0c8e18b9688835f24d4a278197035e243c191968903de245c50e8908864724b4a2781af121e065c49a80191e7a0b2c48585f712050b2e36b82ca863f4f6414c4317880a2df2189c6cd18b10c2e5c881e686035bc44608c4c85ff1d642f68553030d0bf6362828b03110bee58895f5160d0bde393955a85e723240c342ed90f623ac31685ce852b0004557424f89aa24a20cac26704d61baa0b3c195015d02a605481fa82af21ec475925080531d0498b825324121b7c127829508b614344ce8167287d005e0b785fb08f2005c2b5815710da00a2174c16f29290b8e2478b6485bf13cc9e342d9a9aa00d48fb42d1a36e0d4485942cf8bf646da162c19f14a627fc37c870110fa534c3498689077d0b0e0cf95f4817b0b7c05e40a38146058215bc65f0cae335a051c0a305550ace24685ca855b0f8c14c42ab8556310419883a9257a005a155c34300022bc2154c6250b2e18e20c7c6df04a6193ca458ecb04fe121445d818f12be040c17c42a5850e130a151c7231a45027639a92f30eaa1c7c2a0887710b202742e782a306521a34462409d8a8221dc42c85d10b9e26ac04e811d2e8a31ba13dc59d04c108e62f095b104ea5e5a0f8cacb000207c4642833307c907c6565800107d60d0c6848d0b0e623404683930511d61fac47382a516b21acc1ea828503360ea44f5821319fe0abc13d830503e214cc20491cb03b2075411c42a5854a341c6848d011a161cc498288e9112633c40fc93152b2a1954a038d02854b0004565429783f217fa147c1331d05011e2a1804684f72b2c6788d0100020cc468585c103f2342438f827b17aa1b641f891dd01561d841cb83732de624f4b36815b8e7e056a13dccf11a121c7c685830325c2252468284412d8e1b441b78d03273219542c585bd298d09e6988954284e351d498a40f78e6603da130c87d0ef221acafa85ff0bfa20a4984421184f62a0c54b8271151e2a2c2d2826106522a04a59821084c32a6454b873104c22a3454187572aae09e213dca8315322a5c3988261151a1d5caab866504f509c654b8271152909ee540832904f3354c544427195322e4c475935114ca1acc3988271152217143308a8107d60cc44a0427195322a3c1308a8d172623a4449885b0e621aec3948c77151109be2d28cdc84cb02fc06d966d046d098654a826124362a641ad8a8b2556110454b921b15320d6c5458863145e283c543801d1525098654c8a8f11a22a5c3988a89147a4c54adf83970caa098454285ed0d8237bc54a8c0107ea2a4454987290c4a5cdc315873f07da56c41c586512a3e163452b4261952e2a2454a8a9914a22a3a128c1710c460e8211cd1a921da464c4e590c8846f0ea40d842318f3a250a117c7392596151490e422b94e62a94586821b0fe908960748b090e6a2cc2108ca9915222a54aca8a96841f0a3c798420d8606356a0b2c2870d59001e00381648007001c001420b800e114a102c0072f45080e003970c8403001c30d41ff800e189a0fec007073107ee00387f683db001c3d341eb800e0ada0f4c00729ad07160039760837f001c10241bd800e241a0d6c0072a01065600396968327001ca9e4189800e1aaa0c3c0070e3105ae9ec8000828f234440b4135892e23cc28d8843109e13aa098c76726221ce45814043833e010a093d56f04e102b6ad680ac82471efc06d411b8d920caa08ac351214503de302865f055903be56183f1152d03a6398959281b70ea474140c98d961b5c57340c587aa0ba2060c5f50ae9015e0448056817f0fa406440a181420bda05ec0ef1b9902863438a1a81171214470406185f624fa02cc4031d89015e0458db280ab11bc22640158e46290a003c015000e03a200ac01500e601dc2e58054802b001c75d806100ae) (q (ReplayFast.packedGroup 6 0x30b2074c543050a0ca41de881910fa1752056c87b11d64b4c2e8404787560bb200fc3df003202b40b580b3008e03a430983e12b5a03b4360801f027a2be200fc4b70d5e180c36587530e62244438e86612b2a215447588e7243216942db85b5083a4d4445088a510ee065430e86e918ca007c28b85272d06046c0d28495093e13746fc950f13a6277422e89ec834b22b42e7829f0a8e251c6fc40ed81661abc0e6852309320bb442488a5097e558433095ba81d30f8405695ad063e04f457940ad863e0f84ad68047015a03b400c86cb000206942c280e880e3150c36587312b7e2cb401295a100e25654135817b0cd2149c48c891d261902b600c80b307c202b4ad68b11027b0004076d3df126e56e2056c019008e1cc41f085ad067256b41e3942f126e00041154047803202cc0dd80ed0d8212dc1f0801908ca073c2728201015a16b438f8731008e286450a8bf90db20d343b340478b5a1c7c39887530a86354c596804700e24f4c193839710ae2344a718563102e04cc09e96f3132902b623281cf2b5a05ac05681972b720002056d5a9113a35b4056834100024f7cadc81ab066a24da056c341015a000447f94df0955073ead68341015a0004adc802f27be065c49b83350caa073c0b582cb1a6d073e398931511a6234443b921b145e507c6a741bb81da12dc00c812d1375069600c876711ce21dcbc2944e825b119457b8b0f1256249c39885ad23821c7c2a1812d008d03b62c280ec82c71c7c390871d188503b61f0944f247a1a742f780ed07861d920aec66104e255820a3d45113fd02fe0a3872b017e2f145e78bc70b4a1cd45e68bd1260a56544748bc910b6224c35d83b51785051e5e88bc7017e2f145d78211179a0d6c474885b10d22f0a05fc0bf17a104b69e9814700e102fe05f8bcd179e2f1c0dd8644817f2f3c5e68bc7025a197c05f412d978e2f3c5e6856b1782195405fc0251785009e25b80370042009a054c2f10715009e36583ed07be02a46f5834501b637bcb3680bf004e04b43b3814f8e5e36ea096c0a30d96239c47688770ef204b40978d511942296c6a3412f839e32f49d28da4825b1b2c1cc812d0c8a0b04adf8d68825b326c6a08a5b1a99009e36589bb044a004c982802711d2147c4498ae918022b8a05fc3a92b0102a61f683df0d8600044dd80a90bda5d1c0d2924d0c4a04fc0f08197017e0ca4096821106362ce418e82f9041208d2096c2bb072102fe14a8aa11552198401240a9937602a414a8aa1153e21d455240a9937602a405f8b1115be56fc32240bf817e2b0c43a8ab4817f150c39387530652354c3ea8731044a2ba459480e126c603bc79040a993761b2c57c83a1156e2b6c398872117260ca428f849b11d6214427484410c8a02842cd80130a7e1bca01bc021006e0fb42d083df0d860004332834301b637bc1d482650b823cdc2fc966d063646dc86b91a5284e272c0fa910280d7332402fcdef000100de1f68aeb15f62cc44dd8875162617b431781c901d90086151803707da16841ef81ad0d8600841328f3700022b145988ab1044a2bec58487570652150433d8b250e525d1c4b98b12806f0a8c0d686cb07da0084051805f0bea099400080e900264c1447588e911da1fc44498779006e0e5c02c8b1115f209ec5834059947a1d343908aa0806f0fb401081ad04ca000400982110bea028c1ef86c3006e0e2c11d805907b617fc0f78409060a0c8412a873f24fe1b74140820324c20b9202cc38b0bea0f7c1f686c30516525c10481fb059a101c0f2403787da00840d682650002004c10885f50b82028c25184e50d86058c0af966d03b2077c0f180ed081204b40548759064201642ff806b0aa60cfc01b820f030e0bf4113889507120b1c3a78e211c9a40f2035c52f0862113cbc1849305720afca0a814e80bf00841f683df035a16cc02f806b0002036c05f8087acda06c2035c0a30b8208440748013260a477c47683f1156e2aec13d8ab880bf16cc2e0839707520df4af1800101d24c1447488e7112621dc20280ed00be1d640b1838503d20dfc17f841708264c7c1b884930caa004c8ef86ef01dd004e00980a280bf170405181e700be065c17d8aed147a01ac86b402187be06b40e487410bee05a428a8021080a5f24319812f061500860b4808727f20082054c0a902b90f162f69747249a03b41e1c7050e161014b1643b3ab8a4b9c59442a38d860fb41df83df05460ea41cb81cd00022b6454e8ab3150a2b5c365872707e256fc05542a387663b8436183ed07be0efc1518a8515662b5c1f887312b8a23a444981cd07ea56fc98a8ad31802195440289d715a10a8e1f683b31dc200042698e83000e52cc09981f106b623a442d81cd18c626ac15143c1991e296c68943bf8dc20c6c5ca43b39a3a0ecc68a83af07de07141988e83039a342c9d081331a4a1c8ca2f885f11b613c469743b38b9a5e7c1d7c00115b10d8e391938f0abd0b4616891ce84db09b41b1427984f2449204ec83d01390eb6adf93a2869b5684474834d004d0aae3a988ae84a7195432f96bc83f3145c03b41cd99fa33e40fc8bd319f60eb41d4866519e2094c1c597e90e7e33dc32f81cd2cda339c06d83fd2f2d094e67d81f917a633e411d825319ee5cfc44f8c8a83f30ebc67c8cfb0cc233d4155831f03f10ebe1d683eb075a) (ReplayFast.packedGroup 6 0x3c5c05ec0fd01e602f4756413581d6057c17140b982363c6c237805100160e0477e80630c12180c0458f1103fe1ec47638a4d007e39743be83531c71022e08d8f1b08de014403186070c0a180c02094bd00de202c4208827089610b42cf855b07460c5472e400b84e60e0477e8389070e046c78d80650172098c133870902563b1c776820903fe4a6c78881650116055c78a88dd071a08cc0c08621065604d4042832500160bac1bc81ed03120d2c25a41658b0e3c8a0abc1eb067a106209ac6070c060cac13e808d1e2e38fc087810b09ce3ab470e85fb097214a208dc1690b8102e612e826b04c63b6c7938ec7070e0e24179406988063bb2031c6090c0a01a40318ead02ea05ec0b78e5d1dfa39e41c08a4d1db6532c05c40bd83ae38fa05cc6090c0602e2031c0690c12181430180631e3605e40b9817f1cba39e477e83811db609043ed87d1149a02e61a183670179018e05c8e7902e23bf40b68e5d00c6038676d8383037d018e03486090c0a09043ed87dd0f32018c71f81db1e45018e3e881711dfa05b472e80690c12180c031809901223a4c70e940f249e0d0c05ec2211d8d018e03196931e1d02e603180690c1218140e881d71d263c3c71f809901723b6c120879d2d2502e61c083891dfa05dc0df8e5c8137090476d4077817201dc36681650d62038459889bb15f2046c5918dcb0556109c4218849109604d490d8889117e026c3b68a2b24260c4c2d780bc823726ec57c82b1160e125c36684b70c4a34a42f788891456166cbdc40e180ee125c366816513760384694888911d628bc9c68afa81c326ec03b80e115e63cec59240e1aee605ac63240b98eb61d841f583ed07c20f3c03b849702ca1ac44dd811b158629f414a8b310eae0a1440f80ef0172014c07097b916522c44b95815681732cc414a8933125e29f4366822501721d9c52a86bf16522c8c35d820c823726ec25b853307da0f8403b8165023505ae45a921b145e2bea08dc4970d9a1ac47a48f4d07f20ff48d891a1023628bc32e88eb0e8e2e7a08dcac514fe0a1418488a9042222dc08d86e880ef2ba40b286b1096e06545758077156a069453686c302d608441f895c52aa623ac5718849114a1ca437686e9060a195432f83ed0c522b9420e873f097a02c473094c082d706945368aeb02ca1ac425b816b186622e444f83ed063654dc0d18060834b01dc55a8aeb032a05943588067042205ac1968c3280cf0fc4184806680ef2bac39881650d620f7c53683e11eda0c2403b41a384765cfc57241958d962baa0b5c6550cbe53dc5724165896e1d4209ed50729ee248a09dccd529ee48241d38303082e117a08dc65529ee1dda074cb0901772c140748afe817302ec05c40e99f1e23ac07480bb042103a67c788eb114a1b2c0748ab907be29c41848c4d03e203b6a36801e81d30fc47c788eb114a1fc458380e914e21acc184889b12da0c4cb6a823b0caa2b74a738b0281d32c1c7c788eb114a212401381f10d62558453a86550cbe2c045819399083a1e3cb63880515b902e647580b8817702ec58180e9114a22843659561117a07c4220802714e21acc07686e915ba145c2518bfc8177229405d94f70dca07c2076c6b31b3a03a632f8b0681771b0445286df004e29c435980bb094e17b40c48291068e17d456e8eb729ed02ee42886cb15fa0c0c9048add0882563205ccb93160d0276469809d11a1025e04b8ce280471d54011401b8b9a007c00d8094809305a4319401b8002012400d8ab1165e02e40138a7e81732c7419486030eaa2cc43308875042e259c5758211049a2c22024c01b0c26065419b80271b31006e09e8049003602560008ac48037025424c801b051a02ec05c887a8177239404a40b987ce1b0c9c4409580920654648404982d603b402486170176215c04a8cfd15b2150c66d40958176215c421816b0092185c07682190c2a00fc109832900360a74392849901d2150c2608cdb0ace046c2af84bb01f20d5423e89390efa1e2c9fb80b9012a5c0a074cafb033e130405880e90d861ab414083ed05a502ee076801b017614e409d816515f502ee07696d70a724bec67e8ad90d5a1a4c0d2404980921a4c05d92fb034633f456c81a58a865d720d1c0bb00920a1c00d8ccd02774bec5f38afb033e1b0cae683ed077e34ea05dc0ed111e02ec978813c809303b40248543039a2bec0cf86ad01d3206443e93aa80930124076888f01764bc457d8a3724de1ab205dc7fd065233f456c83d328c5012607685390d5a2b6407685390d5a333457d401b82d603b439286130c061d540ca83370a8601244e889cf16be324435b821b06520f44142852d034a06ac9bb968b056a09a40d180e9017604ec3c6835d095e1f7440087fd03424d4429c87870c3e54fc20f801b040e0b6c0dd41ab87a20ca410d85430e4a1fa43ff860f06b21d0c69741a38a5a0a141e8832904361adc2a187250f021e340d181ab056a1fa43ff860f06b21d0c33f41bb8c6a090a0d5c52d01d202ea0d1c28507a20ca410d86b70e4a12bc4f081a3017506962a1847d08ee0d8a074c3d1012612840744049832a03b40b58613066e19540d28b9900922da40d59435172d06ae79f8b84834b086c66641958b9a007a0b5c3af0ff204f60008afa8237150c213856702f2157a076cc4901da56fc14a40eda746))) (q (ReplayFast.packedGroup 6 0x2600780111e360024303860308ea10ac25b80311b9100260088f1b001e049c72e800b1cf21814a6c8e93023a00ac0048f14805753c43fd80fe8013014400780111e36049c72e86070c0611d421584b71e3e00ac756800b1cf25364749811d008201340318609001212040788e3f0a6a38747668099022606dc3b8876f1dda1e5c3be87890cee0c1c4a14051801e004478d81271cba002c73c94d91d260474302804f89ca015478a803189e63c8a015d52d0bde00cc0188125018214ca008c00f0c0e180c0158f17091a013c7568011085612dc439401180563c5c246804f1d5a0644088808d04ae004472e847708d602f47938f150fb60dec1ee87d11dfa02e4763404f80563c5c246804f028a3bf2027cf1f0c0e180c00780511c3a013c25b842b08d63c540158f17002239740058e7902321b4c3e38421027238fa027c0f500563c5c0058e790022397408c8041009e11ac78a80091c7e108474c405180563c5c246950a809f013c0058e79009a018c746863f1dd900ae3038603001e11cc21584b91c3a3c7c25b802b1d5a00d608488610bde027c2e0402b8c0e180c0078473085612e470e80111cba010425b800b1cf2046402680630c12181cb588e3f2d4e031ca67808f1d261dc40da87c70f2e1e8a008c00f0c0e180c0c680111e4e11dc21584b705663c5c25c8e1d029206fc01580c70e82292a008c18d00220acc78b4011806a3c543018607001e004421584b7031a12e470e94d91d265ac471f879f2dc100d60c694e1037d0046036847308d63c5c78a80111c7e041c27b8852802306341958eed0922002c73c803506ae2d9477e80111db500d63048605021a38740f98edb05ba08c411f400f906620ac3f08795001e11a4036847508e611dc2358f1b1e2e3c9c78a80511dda01a472e805d020e043471f8e1d12865ad416b82dd09ca3b6c949803500fd01763048605031a2d9404d4051801e11ac78a84771e4e11cc78b846910561e5478f95cb2a1604e42728e1d2d6a38fa007c0511d5a20ac3d688330fae002c73c800f01d60194069400f811639740208827001e3c6c0058e79009a018c037805d1dda099c12d80e11df901760058e79009a018c413804100de095c0078f1b011639740c680511d5a20ac3d6836f1e2e017471f8f2303c2034e1748e9280bb003c78d808b1cba06340288ead105e1e3441588370082017478a80fd021638742bf96431d250176303860500b9022e41580698f5a002c6378e7880bb139c224400f80a23ab441387ab001639e4031800f1cba04640a1855b07360502007c605001639e4415883701fe3c54020882700a23ab402e8e930f5a1e5441988810fae013403180690102062c77e808b1e4e0194037826304ba099c7638edb1dda082403f82d705de38fc0a9800f01a503fe2b7840c80cb1824301806501f603d47768e1d05ea226414e821f1d8d01a6a6c80691d250146415804100a23c8a07ec8271066002c73c804d00c61814241842904ae01bc07f8eed1c6e09d476d82bd1d8d02f6302847508e611dc2358f1b1e2e3c9c78a819102220b8c1ee8edb13523b1a034c82b00bb1eb40058e7900c65252028c00b1cf20134304860703aa076c7498e3f023a02643b7404f838206d470e8e9322f23c7a005c06302363c6c0058edb01fa061478780511e22047c72e804f04ae097c12d8f271dda0c8c195810f020a042c78b8ead1c7e38742fd81c105c2280a027c11f1cba00f40288f1101fa002c76d804f02363c6c03186090c0a09043f0806904ee04d4776805d1e2e11e405e877e80bb121c089805c826b03f403482770c1218140058edb04821f643e2811f1cba00f40288f11009e046c78d8063294a3c5c243818300ba3ab408686d31c3901a6304860500163b6c12087db0fa2014478880fd030a046c78d86031d8e21bc14e806908f211f478b8f27065609fc776835f054e3872034c6090c0a002c76d82410fb61f443018ec710de03f408f87e311461f8472e803d00a23c440c2804f00c61dfc07583651e4e19b41888068823f03f40058edb0c121814301811f149a544c1a18ec704b25332028c0512cda3972028c11b1e3611d407e8f0f030a002c76d80630c12181c302855b00a220cc41588270fc220dc3d58241048a097c12d82d705c23c9c7768e3f04fa12140ee8f151d261124a6884e529e6387207ec00b1db6046c78d86090c0a3bf412e82410fb620b4b368e5d01fa3c44093c47500a103f677e800b1db60974304860504821f6c08d8f1b0fc6228c0458f272cda397474187d101720b6476340b98c12180c1a9822081171814301874704d611f4337400b87023bf408d8f1b00c61814301800b1e4e1d1c135847d101d014630386030ab610b2005c3811dfa0e241c386090c06002c07e8389070e1c24093813501723bb4005827307023bf408d8f1b00c6014423781571e2e03fc0458f11082653543d88ec7149a00fc72e83530e89055e24781831d5a03ec0458f112dfa04ae2668f1e824f02e4776800b04e60e0477e811b1e36018c30386050ad6162478a805108de112c41f8837101a49dc1a18a4d1cba00f411e94a51d5a3c5c2478182817305a400583811dfa0e241c386090c0602e407ec187040a23245268ec71cba0d4c093822081730e241c38709025603f405c81359e2a121446740fd826a) (q (ReplayFast.packedGroup 6 0x36c33281f5024237140d9938b018a029c43d8bad0d8652cc2ab81fd1c02302c36382a480f311940b08d2f0a460e6c14a83eb038a036c1d487b11b761cfc70386c92cda0e2c4f380790b823cdca6c8a2d23ad01e60d4801919ca0e6c14a83eb08ca058416b83f3104a202403c86c32a5a002a03ccd2f2c0e2eb41ea80b7050a3f4c1808267073d0126018804880df007c663405b8bea12b439486bb01de08e403c8dc7041a445cbba403183de199403d85f30bee00c4000806f00b626ec042846515aa28fc5734085937601dc06e8ac680b72b3403b8b0e806307bc03d85f30bee199400089bb07fe0214b1586c100ba101401f840700b61d041c78027067656c471a803104220c245368a7301ba29fa018c3db049200c4b3a80570ce60b5203dc40500f5022e1ea80b71f2e3f4c03f8fc6810b11945738b2f17d62bda03fc171026d00feb36808503ae101c17c81d9007e01fc108800107fe036a042c3ff03b205a41c083891b76000402e8a4d0b82004c168403f807e00041d4803f00020ffc06b403f87fe101401f8169071236ec02e8a4d010900fe0eb81d9080e0be401f8210810b004c2e091af022a46f203fc433203a0b6c8124071ab7e3d3a037cb2f00ee2b62036c54327a6234442b871f2b7e2cb498a80110ac609ac194832f2a5d01a624c85232eda0bb2032c5410fa9018e39885431b564de202ec00100a1016619d97de80af1d3c593846480ab323c6508b0b16a101464dd8aad15620134552829515422e4c47487310a86352c038404d93760a540268aa10bda2a745588a51155901365568ab1137601449218aa3052a1694aca8aa90d761ca455889bb172623a444988670b4a565455487311542016497980250aca09ac0264051852a014454e8a9f156226ec79d8aa080a326ec14a8a9f03922a8c0288a9b1562169451788e91126219c47587f10e6223dc47d8aa100b215044098df7019e09ac990844108862aac55696612412009c1088fe314ce0fc406882e680a32a7c5588a2f11d622945568c6505322aa2027c5d7062d013608c952e807f46148cf82dd206100f644b92f080770cc409d40358e3a28ca019c1bd02cd00c639f818e805f179c00f402b810a015a00bc1630fe500463aa8d52801f2e9c36a89311755002e18d81c7167100260058e790022397408c802f1e3600ac07287af001e181402786070c12002c73c80111cba046400b804d0ee20024788800f090e320470e80911e3e38fc2668792805f003c018802f1c7e0024788812b137d00c6007802f1c7e13ec791402f8c0e18240058e790022397408c8017009a00bc70e80910ee21ebc637402f80123c440078437005e003c00488711e21004600880091e023c42008c00f00123c440058e791e3600ac78f84cd1062521478a803308de0044a9688411d5a1edc74b80311d2500ae2b5800f00123c440058e790ade3c8c16f8f14802f0024788800f007a397401f8ec70076387400b8f1b021a133c30280b5090e002c73c8ef1045a087492c8f15059e3614793856f1dfa1d1c5024017821a121c0c6822d0119003e0048f110c0a003c78d8489002e00f405a8e5d031a06fc39e85c6802f3c8c01581e1002d00ae00b8f17001639e471f802b1cba046402880911c3a3c7c0078f1b1e2e0024788800b1cf2135464496c71e2a16fc02a402b801e590c78d40179e2e002c73c8e93023a005c71f809900a1005e7498017011e024c70e8101001200ac7884017802e3ab40058e79023a013430486070ee21ebc174402baa323c7a00bc0091e22003c78d84891e2e002c73c804d00c61824303819100563a4c08e80351c3a00ec07c80930ee21dbc3c480651c7e040c046825700ba1df472e846d002e5bb2032c00b1cf20474028405d8c0e18240058e7900563a4c08e80351c3a00ec02680930ee21f6c78b80f900123c440078f1b0912018c04182570efa017423d8f26806b0024788800f1e363c7c26a803480570024788800f1e361224015856b0b8500ae0058e7929fe397408c803d009a182430388c30f5e1ecc3b8806500d23874048802a80d30024788800f1e3653fc72e803d09123c5c0058e79009a018c1b581d304ae38fc079930a80cb0024788800b1cf23c5c0078f1b29fe397402a8f152d8e12dc20788c30f5e1e2c3da87d70c12180c036847b1e4e0da4a6a8eed1d8e087c223829d074a387202ac6070c0a07da015c1d31c7d005e25b96c71e29003e0078ead1e2e0024788800b1cf2013403186090c0e00ac72e8f1f29fe093ca968e931c3a045c01d80930ee201443d78e3f02aa005c791405181e60024788800b1cf2013403186090c0e1dc402a87af09ca139c0aa8f150ad64f1a015c0091e22002c73c804d007a0464791802b0ad615bc00b8f151c7e4f1c07984e500aa014478f40558c12181c3e0405180123c4404780912dbe3872015cf23001639e408c803d00123c4402686090c0e230c3d78771011e3c7cb6f8e1d0122024c71f81e11d25005e0048f11001639e42b5856f2baa3c52007c00f1e2d004630386050ade112a007c00b002e39e2004c6070c06003c0088f1b08ea049c215842d1cba12dc0048f17097238744948ead0bf656fc0b0400980223c6c0058e790c0a0144749811d001200ac78a4051801e004478d86030c0e11d478f842b096e00c62f785db1e45) (ReplayFast.packedGroup 6 0x5600c8094802700640098c9119c6006400a8cc9158a0014669801b196600c4011c665197d006e00d8cc8802b00646f780948027004c56c8001002634b400283eb002a34540e683a90f620714adf821303e21cd43fa401580262b6469680051a3a0734018803a8027001438e8013165e00541f58def1bbe36642a195bf01b604cc2b1866510ae370c97d82c2802b006c6ef805f165d004e3098013002a006c1f58037004500c69f384f08027004c01b805f14fd004e25385ed1bde1d5c002871d0c06017c02883290b8a004c44781970bd2381429f82250f0d00563098027141a0052011c0db2cda012a00ac0011625004e19485c5050a0f44bf54005800a2cc400a800508ca058453e8af900262c1c6018030802700540028a7d002611940118ad700ee12b400e85f113f600e445a921b076602940774039800a004c232802315ae01dc00e8b290e6e005453e84ad13f60844920819702c2148c0399561164619541569407158603bc14a8287258648ec9cb4023800a005453e802708c9005600a829d0026001423282110612008c912800504221194365801302c22b0c077839111d6239c4529239189a27bc6f78ad6804700141f083fd0ec203bc8ce4015a5be0a743a98013000a119400a8def0d82072414a8b07078a24bc4998ac306b60f3c3ad832915f223a435f88c705ee2c8c594805b1ab500560028465002a093403b8ad6802b0014232816101d22b5c6018af88027001458880150026007c002846501de00e4013802314f900e63658ad7093201dc9df824d01d1008e0028161003e005423286cb002603bc56186b3050a2be40118ae9049a0c0c11280e9026209ec4764023a3821bdc0114015800a2cc2009c0051662007c00280151622001423280130063009c56b401388ca1b2c01c89ff10fa150c2e786812a8223ac45280310dd2145c3758305092a4d8c0028a7d15d20c2454b80e725fa1f342fb844101d2004c117403182c200e44ff887d0a86173c34093631b521194aa088e7247223ac452885f0d96001432a803f0dda145c293892f12662b0c4f78ad715d206841a1872b0082051c448859b1c06004c2fb803104f101062fd929900fa158c20e87232e6e2c8a01fc161007227fc23287790d96001413486e70bfa51ac23e85af01f624bc499930c8073001457c401588ca1b2c0b086b10a4600544ff80690932330c509803910fa212c0208477277e0bb425f85cf0bfa51ac45280b10dfa03d40be8c4d12aa0c14134828105425114934895c802b2c44002c39b052a00540028045007e007c037979f00a901be68982c5191d0156022801508ca0584aa0895708ca0584022803f0a4600141cd829507d601bc02a8b8c807f00141cd8295001600fa02ac0b707aa3f5ca2691ba807f0e6c14a8333008a001400a83eb08ca036c1d48dbb0e1e1cbc96188e7247200fc6478b5d07760f540cb8199234e52bc128966d1caa14cc868403f808a119400a839b052a0fac6dd872f258623ac45288490e7e1c3c33283a901b60ccc00281610a4600fcab08b51048e015432a82b7016e17d428088d51fcd0116002801507360a541f5846502c201ec19983a90cca36ec3978085001600fc65e8c03196100fe29186b1035e10240f7803f28ba01140458b8280170fac06d86c300160992042c39b052a0fac06d807b002a00141998c8f07e22f640428b5d0d86002e144831b24d224a4005408588ca058400a800507360a541f5807b0cca07c41ad88ed0ef223ac3f58333191e0ea43d882130d660f5414282af060a10240f7829680f7007c0028465002a1b2c1cd829507d605842f784d3098e01ec291808500de2e3405b8b5a810b255c0a7930480f70f0401dc66503e100161cd829507d600ec002803f080a1ec40ad893c800b0e6c14a83eb01b60e6c14a80050cca1702002c465000a01ec013950e80f702240a54005811201ec01d839b052a37bc00f86c107d611940b083b90186147c2fd8085000a009cb3681e501c607ec63683b105350016002821521c1022603d839b052a37ac01d8def003e1b041f58319024253640fa85730112020426e843b068a269c06a407b87360a546f7801f0d8201ec09094d9036607f418680a709f240fa03dc39b052a37ac32d84d12cda00ec1f58161018601ec28480858cca04a203dd66d09ca0c34388403b80f60e6c14a8def003e1b0423280150d960fac395816101b60ea43d88665004e24f401d966d04da1cbc025838b173a08ec1b98377086a4ed432a848f2f064c1447588e7114221dc31d812f1ab901ee1cd82951bde007c36083eb01b6013ea7f80db07520484b36807b081100561cd829507d6006400a8def0d82013ca4b80db07520484b3694ff081208dc03dc0a903f901e62e08f3721dd013e00c8ce507360a5400a8def1bc2067c1f5846502c2199401385c11e6e2eb41ea90ee802b0064672839b052a0fac23281611a5e148c03c8197033e378400a8bad07aa02dc51c8a311816131c0918fd90a663e1ca57820b015e013a00acd2f1b360ea43d886652966084c6e28f371c02150400a407988ca05846978523003233941cd829507d601e403d86c304ca52cc700846502c234bc291803b1c0e0efc3398533177d01ee6978bad07aa02dc876944d1f3d01e669780791bc2126400c8ce50eae0e6c14a83eb08ca)))) (q (q (ReplayFast.packedGroup 6 0x3b2c05d8aed00ea23a4476800f04c20e52003c3eb0e560014001800915aa0e645688625000e07c41ad88e9001e0732005c24d03e1002600587290011002e004831f0015003e35d800500061cc4adf932f0b620e5c147400b800600144dd800b00ee003a005c00b0d0a181400280031376004c004873100461d9c0e588e90dba007439f8af72f8a02ea005c9bb0026002435d84b70006001400584ad0bea00a42e08aed0032006c10886e1041600cc4a4845906e9006e4d180028017002c002800300ee1ae43a98ac101922b9c1428497243e28ba005c9bb0012008c4dd84b70056006c0058a7a8057000c0078004805350c4955401b80a22bdc4dd80050006004c00486bb0e621d4c00d8a7b06522c5c66082110a7e30743f74023896e000c002807714a22e4c47588a52ac2195432f93992d8e201457a401b8006001400ccac114a22ada00bc6fd0dfe0282009c005000626ec0098b0f14a20e82009c00913760014001806315ee12643658046801f003c573400980120014001807715ce26ec007cf3b15ed00260018005001e0fac39880b300261ac40048af306620572009c73116422bdc0ac8d2b2b7e550c32a86dd286a2c1439f93d0801f000c00280b3001e2bdc0098b21075a2c3a009c5f5014a000c059800500a2003c57b95bf002e1cc400982110db22b042ac83f101560d3c1a8803d1641004e18180571a562c82007c00915e619841c940098a461b2c358873118065e64bb9893116022c3400e8b1e8007003c4dd800f15f6001400d800900ee1ac4291977312622c9459586bb0e521b74009801d00060122009c01b001e002403b80190d62001457d852312622cacbb98b250d761ca418182110d9e2b14009805106521d5c58482250a8200a4660868d1a51006e0078b2e8027003c59783eb01b600241f584b7002618942f780130d76002400789bb0a4604cc395800515f6071411280708027003c4dd8009000a2c94bb98afa801f028c0048019001e1ae405b801319c60f54142801b0eba1d84011802b1bbe19c40cf804300021fb47cf86c7056a07f4109812102a100ae004800f0026006c3b080230032338c1ea80b7000a3664adf80011fb607142e0402380120a7425b87bf01b6000200dc00f0032004c67183d5053a002425b801b28ba0334b03944d029a43c48e48f35033e3c1c52592431bbd006e00780190026338c1ea8009016e05347ee40138012003c05b829d096e001429180230026006c0158a2d289a070cb568ff50b4a36e40a6862480573fc48b7945d019a581c065808301020f2c016823312420db4312401b800a0024291800f016e008c009829d096e00643ae87590ec2006c2998a2d073a17bc159802b1e6e3f6c1ea8cd9196632fc6f48847117212f469f87688057148c35c85f1003a00ac6598931048d00ae05b83d50d41006e00484b70bde00c43b0875900460024291800f016e1ae414e84b70032001400d8fd91f7e3f241ea809719660004adf89311fde091c2e086670e7a0d84015864701b100c63b080090a46003c05b829d096e006400284072d9203641dc8fd92c860f547f795bf1965008e10986fb0001006ea2e9607289a1efc16440138d621c74330888d170e1a24401400f801212dc000800f09a617bc0e280090002003c1f58013000a3cdc29186b12966036c1d487b12cda084c00d97730fea1cd46b8401b9b1e24c46fd80158e7e108a007c00107d61cac00480130d6212dc0028b772ee656fc00782a90bde036c0038cd50e7e1efc2e081930bba030a009c009000a2eac1f68d992b7e0004a5980db07521ec46ff8133042600f2004c013000a005400d8d250d761ca469680230c4a00c41a180db07521dac56c86b3050a1ec4109813306860734adf875707aa001cb36800903e217048658de9300a46ac0b887e9065e0abc0a9830f2ca500c600d83ae8047006c1f583ae8037004c00a801b004600dc6ff40238026005400d83ed0c4a0d140008037165d006e051801b0d821d5c00280310e5200e4a3d93030002017457d8a7f065256fc1e8803b007e008c0ce85f7083a3bcc575402380021ca436080050ec2008a01fc6c10e5200143b083ff07f2088c011403b8a860ca43948757000a00245978cc101ee21d41128b2b13ea2baa01cc5cd0d8200641f5803b15f600e45bb403b8e521b04002803f14fe067c332803b170900fe00283eb014600fc06d83a906621994b36838f1612089439f809d0eee4c5201fc3eb0b9a1b0400c8039833e0f5401c403babea37a443c40398146036c1d487b10cca59b41148079009e08da018cb25141a000200dc6c10eae001400d8b13164a2bec6f785ed01be0134394871f0c4a0ca41e783ed07fa0fe459795bf14fe072458482250b82150407b8b2b041a084418490831dee46241a987870691008e57d95bf01462c2411285c10a823d4c660401b80361ca402f8dd68037006c02f8dd701460014360805f1bbe00041f580db075259b433284231bc60e2c397873f047600a4bbf8dda8037017c1d040158026006466c8c91158a01ac00c8cd3158a001400a8deb19c60d146598b530e3e56fc2a188751946128c00d87e910f2221c01185f7283e173c2ff8cbf0d2606e40db93e714925922011c8751946507c9c685ff0a2e06e40db92fd050602fa00dc7290d7600640028de90045) (q (ReplayFast.packedGroup 5 0x32bc5c9839912ae32ac0e68625068a2d14ac086b301662e4c473887711d61fac36581a7194a55244588f3d0d2606dc0dc82b48017000c05980051bde07140d3800b039a3374657400b838a37bc1d4800500060d0c398800d191a26d44dc8cbb00161d9c03a86d91d9602fa006c0050e3e07146f783eb01b604cc0018c63000600140f88a511975002eadf88e911da224c3bc9315147a17f42ff847b04d614941db40098e3e1cc40088543165a0c9c9e983972de6215cb964007800a000c003800d00a237bc1f5801f001626ec004812d0732003c0cd83a901b608a4043400f93761cc455f8b0d00da2bca006c00701da003c001800b04220014398800d0ab20f44001800b04221b64002873107e24b0447687791376002409680132b7e01b45158a7300422b7a009c007004e29ba006c00f0006002c10886d9000a2aec55b95bf0019003e003800b0422001400187310bda26ec007813f15825d1c1f683ff07fa29a418486b3002607e4a40401380a61702007c0030db2001439883f1050e156496083cf11ce493491c8197272d003639087310ea6150c48880170495001e0048003000a2b540038a6b054626ec56386452b7e0732003c00915aa001400582110006003455983f11156001c54e400d80122b5400680050cc20c7c568400d93760014001800915aa00940e6400b8012000c002800d001629ac1f686c32a6e0c6c1df806115a62b1c11d8ad50cbe2334517400b801a002456a81cd000626ec004800d25be0014adf80190c8a0d6c0058ac6801b0034149802e801b003c0068af6801f0034002800f00a21c8400189bb0e62004ca7b8ac12a860ca40368b0f0392019405d401380260a740068005001e014400189bb0e62195498a88d911a24d4490d92d9145e2b045738b2100da128c3949303161e0c0c0e485f513b5004e0068005000626ec3988013262a234490d8a2f14f606b45734013801a001400189bb0e621954a7b8ac114f6015c03683ed0e525d1c587400d800a000c4dd8731004e003400988e90032224c98a83f50caa53dc53c40198d6600140078051000626ec004873111d623a447387eb1142224c91c93152fb60fd432a866b0cd253dc09e8057016a091c95f8329050a0f4410983bd2d160ad43c0878d2d7d00360018027000a003c02887210e6229bc006801311d2224c12987488027000c36589110009003600289bb0b4a03a400180270d82003c0288b9311d623a49a885c515e61ca444986b30d9601443908b9311d622940068013072e2f2c57a40138e82016477f9674801f000c00480071bde26ec1f5812d0e56001439883a901b6009cb3695810096) (ReplayFast.packedGroup 3 0x5c545b5806717b900366b48d6b2966197c5b59561050a0f5445b87e7246d002600583eb01b659b41d480050006001c00483a1033e36ec1c595810e7e08ec00686cb1e7a02b4bbf8d6a801b35b42f195428013002c1f580db2cda04cc1d48003000e0014adf8009001a19943988da31356215c90d97cf00ea3b2c5fc400d800a000c1f580b32b7e002438f80db0266066c10983a90e560d0c398839918c656042e08d9f0d7652cc2d88b790fd21acc14283d5055e46ac03f90ca80170fac06d966d02660ea400280030166001c005800d0e3e56fc0048cc518c6560465a400d80160fac0cd82130752001400180b30742))) (q (ReplayFast.packedGroup 2 0x3f6a007c7311356215c42f921b107a236c3b3807510264c54363873f279d00360e28def07d6036cb3683a90336001400180b30e56001c0e6800d1ada510c32e8d37001e550c03a88e9112600d46c586bb04525a1c4a481b0801f036cb368014801b066c10983a906621b2c1cc86b10a4609bc6b4800d2966) (q (ReplayFast.packedGroup 1 0x60018001000d000e1f5800700060014059819b01b6084c099800b001237bc0e285c1001a56fc00781f1007a294406d8db529661efc5c080b707aa) (ReplayFast.packedGroup 0 0x20f8419c958f003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38506 : (runProg 6 (evenMask 217) (s38506,get4 s38506 0) p38506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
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
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h78 h79 h91 h96 h106 h126 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s38506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,Z6890,(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4604,(R Z7838 u46 46),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1649 96),(R (R Z5294 u112 112) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5861 u124 124) u127 127),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z168 68),Z3756,Z7108,(R u68 Z168 68)⟩,⟨Z1023,(R Z4768 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1851 68),Z5521,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z6210,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4006 u78 78),(R Z7388 u46 46),(R u68 Z361 68)⟩,⟨(R Z1180 u95 95),(R Z4870 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2016,(R Z5673 u112 112),Z2016,Z2016⟩,⟨(R u57 Z2928 57),Z6502,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4274 u106 106),Z7586,(R u68 Z574 68)⟩,⟨(R u91 Z1375 91),(R Z5161 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,(R (R Z5769 u106 106) u112 112),Z2224,Z2224⟩,⟨Z3353,Z6737,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3602,Z6976,(R u65 Z22 65)⟩,⟨Z888,(R Z4651 u112 112),Z888,Z888⟩,⟨Z1723,Z5354,Z1723,Z1723⟩,⟨Z2599,Z5998,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z206 65),Z3789,Z7135,(R u65 Z206 65)⟩,⟨Z1079,(R (R Z4789 u78 78) u106 106),Z1079,Z1079⟩,⟨(R u53 Z1891 53),(R Z5539 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2744 117),(R Z6282 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4029 u78 78),Z7439,(R u65 Z418 65)⟩,⟨(R u96 Z1219 96),(R (R Z4890 u78 78) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2039,(R Z5694 u120 120),Z2039,Z2039⟩,⟨(R u57 Z2950 57),(R Z6554 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,(R Z4312 u127 127),(R Z7674 u46 46),Z618⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5182 u127 127),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2246,Z5791,Z2246,Z2246⟩,⟨Z3412,Z6773,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R Z7032 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z941 u27 27),(R Z4679 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1765,(R (R Z5375 u106 106) u112 112),Z1765,Z1765⟩,⟨Z2645,Z6062,Z2645,Z2645⟩⟩,⟨⟨Z264,Z3832,Z7200,Z264⟩,⟨Z1115,(R (R Z4822 u78 78) u120 120),Z1115,Z1115⟩,⟨(R Z1949 u46 46),(R Z5559 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u117 Z2787 117) 126),Z6350,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨Z462,Z4134,(R Z7475 u46 46),Z462⟩,⟨(R u121 Z1280 121),Z5103,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z5719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6638 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z663,Z4493,(R (R Z7738 u47 47) u95 95),Z663⟩,⟨Z1479,Z5224,Z1479,Z1479⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z5811 u120 120) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3456,Z6801,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3715,Z7071,(R u4 Z150 4)⟩,⟨(R u4 Z982 4),(R (R Z4726 u124 124) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,(R Z5396 u127 127),Z1814,Z1814⟩,⟨Z2677,Z6138,Z2677,Z2677⟩⟩,⟨⟨(R u79 Z321 79),Z3875,(R Z7304 u47 47),(R u79 Z321 79)⟩,⟨Z1146,(R (R Z4852 u78 78) u112 112),Z1146,Z1146⟩,⟨Z1975,(R (R Z5581 u120 120) u124 124),Z1975,Z1975⟩,⟨(R u117 Z2848 117),Z6422,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4190,Z7525,(R u91 Z529 91)⟩,⟨Z1322,Z5139,Z1322,Z1322⟩,⟨(R Z2158 u46 46),(R (R Z5749 u120 120) u127 127),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u128 (R u126 Z3200 126) 128),(R (R Z6690 u46 46) u47 47),(R u128 (R u126 Z3200 126) 128),(R u128 (R u126 Z3200 126) 128)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4558 u106 106),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u79 Z746 79)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5270 u106 106) u112 112),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2336,(R (R Z5836 u124 124) u127 127),Z2336,Z2336⟩,⟨Z3505,Z6846,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3583,Z6904,(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z4612 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5309 u120 120) u127 127),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3761,(R Z7119 u95 95),(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),(R (R Z4774 u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R Z5525 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),Z6226,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4012 u78 78) u106 106),Z7399,(R u68 Z371 68)⟩,⟨Z1186,(R (R Z4875 u78 78) u127 127),Z1186,Z1186⟩,⟨Z2023,(R Z5677 u124 124),Z2023,Z2023⟩,⟨(R u121 Z2933 121),(R Z6517 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4288 u112 112),Z7638,(R u68 Z583 68)⟩,⟨(R u91 Z1387 91),Z5166,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2230,(R Z5774 u106 106),Z2230,Z2230⟩,⟨Z3372,Z6741,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,Z6987,(R u65 Z26 65)⟩,⟨Z899,(R (R Z4657 u112 112) u120 120),Z899,Z899⟩,⟨Z1734,(R Z5359 u120 120),Z1734,Z1734⟩,⟨Z2607,(R Z6014 u46 46),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z213 65),Z3803,(R Z7154 u46 46),(R u65 Z213 65)⟩,⟨Z1090,(R Z4793 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1907 117),(R (R Z5544 u106 106) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z6302,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4034 u78 78) u120 120),Z7447,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z4895 u78 78) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R Z5699 u124 124),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2977 121) 126),Z6562,(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4394 u112 112),Z7691,(R u79 Z638 79)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5187 u120 120) u124 124),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2250,(R Z5796 u112 112),Z2250,Z2250⟩,⟨Z3418,Z6781,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3675,Z7048,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z948 91),(R Z4693 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1788,(R (R Z5381 u106 106) u127 127),Z1788,Z1788⟩,⟨Z2649,Z6082,Z2649,Z2649⟩⟩,⟨⟨Z277,Z3839,Z7251,Z277⟩,⟨Z1121,(R (R Z4839 u78 78) u106 106),Z1121,Z1121⟩,⟨Z1955,(R Z5565 u127 127),Z1955,Z1955⟩,⟨(R u53 Z2807 53),Z6362,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4154,(R (R Z7483 u46 46) u47 47),(R (R Z488 u78 78) u106 106)⟩,⟨Z1291,Z5107,Z1291,Z1291⟩,⟨(R u121 Z2121 121),(R Z5724 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3073 u64 64),(R Z6657 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4501 u124 124),(R Z7755 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5229,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5818 u112 112),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3471,Z6823,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3721,Z7077,(R u4 Z155 4)⟩,⟨(R u4 Z989 4),(R Z4754 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R (R Z5400 u112 112) u124 124),Z1818,Z1818⟩,⟨Z2683,(R Z6153 u46 46),Z2683,Z2683⟩⟩,⟨⟨Z330,Z3883,Z7333,Z330⟩,⟨Z1155,(R (R Z4856 u78 78) u124 124),Z1155,Z1155⟩,⟨(R Z1998 u47 47),Z5654,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2880 u64 64),Z6442,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4228 u112 112),Z7541,(R u91 (R u79 Z538 79) 91)⟩,⟨Z1329,(R Z5147 u127 127),Z1329,Z1329⟩,⟨(R Z2162 u46 46),(R Z5755 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3233 u64 64),Z6716,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4569 u106 106),(R Z7804 u46 46),(R (R u79 Z755 79) u95 95)⟩,⟨(R u96 Z1537 96),Z5277,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2346 u125 125),(R (R Z5842 u112 112) u127 127),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3530,Z6858,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z6934,(R u1 Z13 1)⟩,⟨Z859,Z4626,Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z5330 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5966,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3776,Z7126,(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R Z4778 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R Z5531 u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2733 53),Z6250,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4021 u78 78) u112 112),(R Z7419 u46 46),(R u68 Z378 68)⟩,⟨Z1198,(R (R Z4880 u78 78) u124 124),Z1198,Z1198⟩,⟨Z2027,(R Z5683 u120 120),Z2027,Z2027⟩,⟨(R u121 Z2938 121),Z6537,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4297 u120 120),Z7645,(R u68 Z590 68)⟩,⟨(R u91 Z1391 91),(R Z5172 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2237,(R (R Z5779 u106 106) u120 120),Z2237,Z2237⟩,⟨Z3378,(R Z6745 u47 47),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R (R Z7006 u47 47) u95 95),(R u65 Z31 65)⟩,⟨Z911,(R (R Z4663 u112 112) u124 124),Z911,Z911⟩,⟨Z1739,Z5364,Z1739,Z1739⟩,⟨Z2611,Z6034,Z2611,Z2611⟩⟩,⟨⟨Z228,Z3809,(R Z7163 u46 46),Z228⟩,⟨Z1099,(R (R Z4798 u78 78) u127 127),Z1099,Z1099⟩,⟨(R u117 Z1914 117),(R (R Z5548 u106 106) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),Z6318,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z436,(R (R Z4038 u78 78) u124 124),Z7451,Z436⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2060,(R Z5708 u106 106),Z2060,Z2060⟩,⟨(R u57 Z3000 57),Z6602,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z645,Z4402,(R Z7719 u46 46),Z645⟩,⟨(R u96 Z1432 96),Z5197,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2256,(R (R Z5801 u112 112) u127 127),Z2256,Z2256⟩,⟨Z3425,Z6787,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,Z7054,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z958 91),(R Z4698 u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1793,Z5385,Z1793,Z1793⟩,⟨Z2663,Z6106,Z2663,Z2663⟩⟩,⟨⟨Z291,Z3858,(R Z7259 u95 95),Z291⟩,⟨Z1126,(R Z4843 u78 78),Z1126,Z1126⟩,⟨Z1965,(R (R Z5569 u112 112) u124 124),Z1965,Z1965⟩,⟨(R u53 Z2817 53),Z6382,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,Z4166,Z7507,Z493⟩,⟨Z1300,(R Z5112 u124 124),Z1300,Z1300⟩,⟨(R u121 Z2128 121),(R Z5729 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3078 u64 64),Z6666,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4511 u127 127),Z7761,(R u79 Z732 79)⟩,⟨Z1505,(R Z5234 u127 127),Z1505,Z1505⟩,⟨(R (R Z2318 u46 46) u47 47),Z5823,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3489,Z6827,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,Z7083,(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R Z4759 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R Z5405 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2696,Z6170,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z340 4),(R Z3935 u106 106),(R Z7358 u46 46),(R u4 Z340 4)⟩,⟨Z1162,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1162,Z1162⟩,⟨Z2007,(R Z5663 u106 106),Z2007,Z2007⟩,⟨(R u57 Z2916 57),Z6455,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4241 u124 124),(R Z7558 u47 47),(R u4 Z554 4)⟩,⟨Z1335,(R Z5151 u106 106),Z1335,Z1335⟩,⟨(R Z2210 u47 47),(R (R Z5760 u106 106) u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩,⟨⟨Z771,(R (R Z4578 u106 106) u124 124),(R (R Z7812 u46 46) u47 47),Z771⟩,⟨Z1568,(R Z5281 u120 120),Z1568,Z1568⟩,⟨Z2438,(R (R (R Z5847 u112 112) u120 120) u124 124),Z2438,Z2438⟩,⟨Z3540,(R Z6870 u46 46),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,Z6949,(R u1 Z17 1)⟩,⟨Z879,(R Z4635 u120 120),Z879,Z879⟩,⟨(R u65 Z1703 65),(R Z5337 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2580,Z5982,Z2580,Z2580⟩⟩,⟨⟨(R u1 Z186 1),Z3783,Z7131,(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R (R Z4783 u78 78) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),(R Z5535 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),Z6266,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4025 u78 78),Z7428,(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R (R (R Z4885 u78 78) u112 112) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2032,(R (R Z5689 u112 112) u120 120),Z2032,Z2032⟩,⟨(R (R u121 Z2945 121) u125 125),Z6546,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z605,(R Z4302 u124 124),(R Z7649 u47 47),Z605⟩,⟨Z1409,(R (R Z5177 u112 112) u127 127),Z1409,Z1409⟩,⟨Z2241,(R (R (R Z5785 u106 106) u120 120) u127 127),Z2241,Z2241⟩,⟨Z3385,Z6759,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7023 u46 46),Z35⟩,⟨Z916,Z4673,Z916,Z916⟩,⟨Z1761,(R Z5370 u124 124),Z1761,Z1761⟩,⟨Z2634,Z6050,Z2634,Z2634⟩⟩,⟨⟨Z249,Z3828,Z7188,Z249⟩,⟨Z1105,(R Z4817 u78 78),Z1105,Z1105⟩,⟨Z1937,Z5554,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6330,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z453,(R (R Z4047 u78 78) u127 127),Z7468,Z453⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5081 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5714 u106 106) u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3011 57),(R Z6618 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z655,(R Z4407 u120 120),(R Z7728 u46 46),Z655⟩,⟨Z1470,(R Z5201 u112 112),Z1470,Z1470⟩,⟨Z2264,(R Z5806 u127 127),Z2264,Z2264⟩,⟨Z3443,Z6791,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3708,Z7063,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4717 u120 120) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,(R Z5390 u112 112),Z1803,Z1803⟩,⟨Z2668,Z6122,Z2668,Z2668⟩⟩,⟨⟨(R Z306 u15 15),Z3862,Z7297,(R Z306 u15 15)⟩,⟨Z1132,(R (R Z4848 u78 78) u127 127),Z1132,Z1132⟩,⟨Z1971,(R Z5576 u127 127),Z1971,Z1971⟩,⟨(R u53 Z2821 53),Z6402,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4176 u120 120),Z7516,(R (R Z519 u15 15) u27 27)⟩,⟨Z1310,Z5129,Z1310,Z1310⟩,⟨Z2145,(R Z5740 u124 124),Z2145,Z2145⟩,⟨(R u128 (R u126 Z3196 126) 128),(R Z6677 u47 47),(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4538 u120 120),(R (R Z7783 u46 46) u95 95),(R u79 Z738 79)⟩,⟨(R Z1521 u32 32),(R Z5255 u124 124),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2323,(R Z5828 u120 120),Z2323,Z2323⟩,⟨Z3498,Z6842,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,Z7089,(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R Z4763 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R Z5411 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u124 124),Z6193,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3986 u78 78),Z7383,(R u4 Z347 4)⟩,⟨(R Z1176 u95 95),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2011,(R (R Z5668 u106 106) u120 120),Z2011,Z2011⟩,⟨(R u57 Z2921 57),(R Z6478 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4266,Z7568,(R u4 Z561 4)⟩,⟨Z1339,Z5157,Z1339,Z1339⟩,⟨Z2220,(R (R Z5764 u106 106) u120 120),Z2220,Z2220⟩,⟨Z3337,Z6732,Z3337,Z3337⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4593 u112 112),(R Z7833 u46 46),(R (R Z781 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5288 u120 120),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z5854 u124 124),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3548,(R (R Z6878 u46 46) u47 47),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,Z6891,(R u1 Z5 1)⟩,⟨Z811,(R Z4606 u120 120),(R (R Z7843 u46 46) u47 47),Z811⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5295 u112 112) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5863 u120 120) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3758,Z7113,(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R Z4770 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R Z5522 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z6214,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4008 u78 78),(R Z7389 u47 47),(R u68 Z365 68)⟩,⟨(R Z1181 u95 95),(R Z4871 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2018,Z5674,Z2018,Z2018⟩,⟨(R u57 Z2929 57),Z6506,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4280,(R (R Z7601 u46 46) u95 95),(R u68 Z577 68)⟩,⟨(R u91 Z1376 91),(R Z5162 u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2225,(R (R (R Z5770 u106 106) u112 112) u120 120),Z2225,Z2225⟩,⟨Z3355,Z6738,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3603,(R Z6978 u46 46),(R u65 Z23 65)⟩,⟨Z890,(R Z4652 u112 112),Z890,Z890⟩,⟨Z1724,Z5355,Z1724,Z1724⟩,⟨Z2600,Z6002,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R Z7140 u95 95),(R u65 Z207 65)⟩,⟨Z1082,(R Z4790 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1900 117),(R Z5541 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),Z6286,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4031 u78 78),(R Z7440 u46 46),(R u65 Z421 65)⟩,⟨(R u96 Z1222 96),(R (R Z4891 u78 78) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2044,(R Z5695 u124 124),Z2044,Z2044⟩,⟨(R u57 Z2954 57),(R Z6557 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z619,(R Z4382 u106 106),(R Z7678 u46 46),Z619⟩,⟨(R Z1418 u27 27),(R Z5183 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2247,(R Z5792 u120 120),Z2247,Z2247⟩,⟨Z3413,Z6774,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,Z7038,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z942 u27 27),(R Z4682 u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1770,(R Z5376 u106 106),Z1770,Z1770⟩,⟨Z2646,Z6070,Z2646,Z2646⟩⟩,⟨⟨Z270,Z3833,Z7228,Z270⟩,⟨Z1116,(R (R Z4823 u78 78) u124 124),Z1116,Z1116⟩,⟨(R Z1950 u46 46),Z5561,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u126 (R u117 Z2788 117) 126),Z6354,(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨Z464,Z4142,Z7477,Z464⟩,⟨Z1288,Z5104,Z1288,Z1288⟩,⟨(R u57 Z2089 57),Z5720,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3061,(R Z6642 u47 47),Z3061,Z3061⟩⟩,⟨⟨Z664,Z4494,Z7743,Z664⟩,⟨Z1490,(R Z5225 u106 106),Z1490,Z1490⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5813 u120 120) u127 127),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3458,(R Z6802 u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3716,Z7072,(R u4 Z152 4)⟩,⟨(R u4 Z984 4),(R (R Z4728 u124 124) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,(R Z5397 u112 112),Z1815,Z1815⟩,⟨Z2679,Z6142,Z2679,Z2679⟩⟩,⟨⟨(R u79 Z322 79),Z3880,Z7310,(R u79 Z322 79)⟩,⟨Z1151,(R Z4853 u78 78),Z1151,Z1151⟩,⟨Z1976,(R (R Z5583 u120 120) u127 127),Z1976,Z1976⟩,⟨(R (R Z2857 u120 120) u127 127),Z6426,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4214 u106 106),Z7526,(R u91 (R u79 Z531 79) 91)⟩,⟨Z1325,(R Z5141 u112 112),Z1325,Z1325⟩,⟨(R Z2159 u46 46),(R (R Z5751 u124 124) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3203 126),(R Z6694 u46 46),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4561 u106 106) u112 112),(R (R Z7792 u46 46) u95 95),(R u79 Z749 79)⟩,⟨Z1531,(R (R Z5273 u106 106) u120 120),Z1531,Z1531⟩,⟨(R Z2342 u125 125),(R Z5838 u112 112),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,(R Z6851 u95 95),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3585,Z6910,(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R Z4620 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R Z5311 u124 124) u127 127),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5954,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3762,Z7122,(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R Z4775 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),Z5527,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),Z6234,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4016 u78 78),Z7400,(R u68 Z372 68)⟩,⟨Z1189,(R (R Z4876 u78 78) u112 112),Z1189,Z1189⟩,⟨Z2024,(R Z5679 u127 127),Z2024,Z2024⟩,⟨(R u121 Z2934 121),(R Z6518 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4290,Z7641,(R u68 Z586 68)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5168 u120 120),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2232,(R (R Z5775 u106 106) u120 120),Z2232,Z2232⟩,⟨Z3373,Z6742,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z6995,(R u65 Z28 65)⟩,⟨Z901,(R (R Z4659 u112 112) u120 120),Z901,Z901⟩,⟨Z1735,(R Z5360 u124 124),Z1735,Z1735⟩,⟨Z2608,(R Z6018 u47 47),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z218 65),Z3805,Z7158,(R u65 Z218 65)⟩,⟨Z1093,(R Z4794 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1909 117),(R Z5545 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6306,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4035 u78 78) u120 120),Z7448,(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R Z4897 u78 78) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2053,(R (R Z5702 u120 120) u124 124),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2979 121) 126),(R Z6570 u95 95),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4395 u112 112),Z7692,(R u79 Z639 79)⟩,⟨(R u91 Z1423 91),(R (R Z5189 u120 120) u127 127),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2253,(R Z5797 u112 112),Z2253,Z2253⟩,⟨Z3420,Z6782,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,(R Z7049 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z952 91),(R Z4694 u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1789,Z5382,Z1789,Z1789⟩,⟨Z2658,(R Z6086 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R Z279 u78 78),Z3840,Z7252,(R Z279 u78 78)⟩,⟨Z1123,(R Z4840 u78 78),Z1123,Z1123⟩,⟨Z1959,(R Z5566 u112 112),Z1959,Z1959⟩,⟨(R u53 Z2808 53),Z6370,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4158,(R Z7484 u46 46),(R Z490 u106 106)⟩,⟨Z1294,(R Z5108 u112 112),Z1294,Z1294⟩,⟨(R u121 Z2123 121),(R Z5725 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3074 u64 64),(R Z6658 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4502 u124 124),(R Z7756 u47 47),(R Z676 u46 46)⟩,⟨(R Z1498 u125 125),Z5230,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R Z5819 u112 112) u120 120),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3472,Z6824,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3722,(R Z7078 u46 46),(R u4 Z156 4)⟩,⟨(R u4 Z990 4),(R Z4756 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R (R Z5402 u112 112) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,(R Z6154 u46 46),Z2684,Z2684⟩⟩,⟨⟨Z334,Z3884,Z7343,Z334⟩,⟨Z1156,(R (R Z4858 u78 78) u127 127),Z1156,Z1156⟩,⟨(R Z2001 u47 47),(R Z5659 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2881 u64 64),Z6450,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z546,Z4230,(R Z7542 u46 46),Z546⟩,⟨Z1330,(R Z5148 u106 106),Z1330,Z1330⟩,⟨Z2189,(R Z5756 u106 106),Z2189,Z2189⟩,⟨(R (R Z3234 u47 47) u64 64),Z6717,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4570 u106 106),Z7806,(R (R u79 Z756 79) u95 95)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5278 u112 112),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R Z2347 u125 125),(R (R Z5843 u112 112) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3531,(R Z6859 u46 46),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,Z6936,(R u1 Z14 1)⟩,⟨Z864,Z4629,Z864,Z864⟩,⟨(R u65 Z1694 65),Z5331,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z5970,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z180 1),Z3778,(R Z7128 u95 95),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R Z4779 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1865,(R Z5532 u106 106),Z1865,Z1865⟩,⟨(R u53 Z2735 53),Z6253,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4022 u78 78) u112 112),Z7423,(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),(R (R Z4882 u78 78) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2028,(R Z5684 u124 124),Z2028,Z2028⟩,⟨(R u121 Z2942 121),Z6538,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4298 u120 120),Z7646,(R u68 Z592 68)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5173 u112 112),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2238,(R (R Z5780 u106 106) u124 124),Z2238,Z2238⟩,⟨Z3380,Z6746,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7012 u46 46),(R u65 Z32 65)⟩,⟨Z913,(R (R Z4664 u112 112) u124 124),Z913,Z913⟩,⟨Z1744,(R Z5366 u112 112),Z1744,Z1744⟩,⟨Z2613,Z6038,Z2613,Z2613⟩⟩,⟨⟨Z236,Z3823,(R Z7164 u47 47),Z236⟩,⟨Z1100,(R Z4814 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1917 117),(R (R Z5550 u106 106) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),Z6322,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z440,(R (R Z4039 u78 78) u124 124),(R Z7456 u95 95),Z440⟩,⟨(R u121 Z1268 121),Z5064,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5709 u106 106),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3001 57),Z6606,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4404,(R Z7720 u47 47),(R Z650 u78 78)⟩,⟨Z1450,(R Z5198 u106 106),Z1450,Z1450⟩,⟨Z2258,Z5802,Z2258,Z2258⟩,⟨Z3427,Z6788,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,Z7057,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z961 91),(R Z4705 u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1796,(R Z5386 u120 120),Z1796,Z1796⟩,⟨Z2665,Z6110,Z2665,Z2665⟩⟩,⟨⟨(R Z302 u15 15),Z3859,(R Z7279 u46 46),(R Z302 u15 15)⟩,⟨Z1127,(R Z4844 u78 78),Z1127,Z1127⟩,⟨Z1966,(R (R Z5571 u112 112) u127 127),Z1966,Z1966⟩,⟨(R u53 Z2818 53),(R Z6386 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4168,(R Z7509 u47 47),(R (R Z514 u15 15) u27 27)⟩,⟨Z1302,(R Z5114 u127 127),Z1302,Z1302⟩,⟨(R Z2131 u106 106),(R (R Z5734 u112 112) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6673 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4515 u106 106),(R (R Z7763 u46 46) u47 47),(R u79 Z733 79)⟩,⟨Z1506,(R Z5248 u106 106),Z1506,Z1506⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5824 u120 120),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3491,Z6829,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,Z7085,(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R Z4760 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R Z5407 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6174,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3978 u78 78),Z7360,(R u4 Z341 4)⟩,⟨Z1165,(R (R Z4862 u78 78) u106 106),Z1165,Z1165⟩,⟨Z2008,(R (R Z5665 u106 106) u112 112),Z2008,Z2008⟩,⟨(R u57 Z2917 57),Z6462,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4242 u124 124),(R (R Z7561 u46 46) u47 47),(R u4 Z555 4)⟩,⟨Z1336,(R (R Z5153 u106 106) u120 120),Z1336,Z1336⟩,⟨(R Z2212 u47 47),(R (R Z5761 u106 106) u112 112),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3321,Z6726,Z3321,Z3321⟩⟩,⟨⟨Z773,(R (R Z4580 u106 106) u124 124),(R Z7819 u46 46),Z773⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5282 u124 124),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u79 Z2440 79),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3545,(R Z6871 u47 47),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z6967 u46 46),(R u1 Z18 1)⟩,⟨Z882,(R Z4638 u124 124),Z882,Z882⟩,⟨Z1706,(R Z5339 u127 127),Z1706,Z1706⟩,⟨Z2581,Z5986,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z187 1),Z3784,Z7132,(R u1 Z187 1)⟩,⟨Z1070,(R Z4785 u78 78),Z1070,Z1070⟩,⟨(R u53 Z1885 53),Z5536,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),Z6270,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4026 u78 78),(R Z7430 u46 46),(R u1 Z392 1)⟩,⟨(R u96 Z1210 96),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2033,(R (R Z5690 u112 112) u124 124),Z2033,Z2033⟩,⟨Z2946,Z6549,Z2946,Z2946⟩⟩,⟨⟨Z606,(R Z4309 u127 127),Z7650,Z606⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨Z2242,(R (R (R Z5787 u106 106) u124 124) u127 127),Z2242,Z2242⟩,⟨Z3386,(R Z6760 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,(R Z7027 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,Z4674,Z917,Z917⟩,⟨(R Z1762 u106 106),(R Z5372 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,Z6054,Z2635,Z2635⟩⟩,⟨⟨Z250,Z3829,Z7191,Z250⟩,⟨Z1108,(R Z4818 u78 78),Z1108,Z1108⟩,⟨(R Z1945 u46 46),(R Z5555 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 (R u117 Z2784 117) 126),(R Z6334 u46 46),(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨Z456,(R (R Z4048 u78 78) u127 127),(R Z7470 u46 46),Z456⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5082,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5716 u106 106) u127 127),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z6622,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,(R Z4410 u124 124),(R Z7735 u95 95),Z657⟩,⟨Z1471,(R Z5204 u120 120),Z1471,Z1471⟩,⟨Z2266,(R Z5807 u120 120),Z2266,Z2266⟩,⟨Z3451,Z6794,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3710,(R Z7064 u46 46),(R u4 Z143 4)⟩,⟨(R u4 Z976 4),(R (R Z4718 u120 120) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z5391,Z1805,Z1805⟩,⟨Z2669,Z6126,Z2669,Z2669⟩⟩,⟨⟨Z310,Z3863,Z7301,Z310⟩,⟨Z1134,(R (R Z4849 u78 78) u106 106),Z1134,Z1134⟩,⟨Z1972,(R Z5577 u120 120),Z1972,Z1972⟩,⟨(R u53 Z2822 53),Z6409,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4178 u124 124),(R Z7518 u46 46),(R u91 Z522 91)⟩,⟨Z1311,Z5132,Z1311,Z1311⟩,⟨Z2151,(R Z5743 u120 120),Z2151,Z2151⟩,⟨(R u128 (R u126 Z3197 126) 128),(R Z6678 u47 47),(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4540 u120 120),(R (R Z7784 u47 47) u95 95),(R u79 Z740 79)⟩,⟨(R (R Z1526 u32 32) u62 62),(R Z5264 u120 120),(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩,⟨Z2325,(R Z5831 u127 127),Z2325,Z2325⟩,⟨Z3500,Z6843,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,(R Z7091 u46 46),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R (R Z4764 u78 78) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R (R Z5412 u120 120) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6194,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3987 u78 78),(R Z7384 u46 46),(R u4 Z351 4)⟩,⟨(R Z1177 u95 95),(R (R (R Z4867 u78 78) u106 106) u127 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2012,(R (R Z5669 u106 106) u124 124),Z2012,Z2012⟩,⟨(R u57 Z2922 57),Z6486,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4269,(R Z7574 u46 46),(R u4 Z563 4)⟩,⟨Z1340,(R Z5158 u112 112),Z1340,Z1340⟩,⟨Z2221,(R (R Z5765 u106 106) u124 124),Z2221,Z2221⟩,⟨Z3341,Z6733,Z3341,Z3341⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4595 u112 112),(R Z7834 u47 47),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1646 96),(R Z5289 u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2472,(R Z5856 u127 127),Z2472,Z2472⟩,⟨Z3550,(R Z6879 u46 46),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R Z6897 u46 46),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z4609 u124 124),(R Z7844 u46 46),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5303 u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5865 u120 120) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3759,(R Z7114 u46 46),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),(R Z4772 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5523,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),(R Z6218 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4010 u78 78) u106 106),(R (R Z7392 u46 46) u47 47),(R u68 Z366 68)⟩,⟨Z1182,(R (R Z4872 u78 78) u120 120),Z1182,Z1182⟩,⟨Z2021,Z5675,Z2021,Z2021⟩,⟨(R u121 Z2930 121),Z6510,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4282,(R (R Z7602 u47 47) u95 95),(R u68 Z580 68)⟩,⟨(R u91 Z1377 91),(R Z5164 u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2226,(R (R (R Z5771 u106 106) u112 112) u124 124),Z2226,Z2226⟩,⟨Z3357,(R Z6739 u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3609,(R Z6979 u47 47),(R u65 Z24 65)⟩,⟨Z895,(R Z4653 u112 112),Z895,Z895⟩,⟨Z1726,(R Z5356 u112 112),Z1726,Z1726⟩,⟨Z2601,Z6006,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z208 65),Z3800,Z7147,(R u65 Z208 65)⟩,⟨Z1087,(R Z4791 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1903 117),(R Z5542 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z6294,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4032 u78 78),(R Z7441 u47 47),(R u65 Z422 65)⟩,⟨(R Z1231 u120 120),(R (R Z4893 u78 78) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2045,(R Z5697 u127 127),Z2045,Z2045⟩,⟨(R u57 Z2955 57),(R Z6558 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4388,(R Z7679 u47 47),(R Z620 u15 15)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5184 u124 124),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2248,(R Z5793 u124 124),Z2248,Z2248⟩,⟨Z3415,(R Z6775 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3672,Z7042,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z943 u27 27),(R Z4690 u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1782,(R (R Z5378 u106 106) u120 120),Z1782,Z1782⟩,⟨Z2647,Z6074,Z2647,Z2647⟩⟩,⟨⟨(R Z275 u78 78),Z3835,Z7243,(R Z275 u78 78)⟩,⟨Z1118,(R (R Z4825 u78 78) u127 127),Z1118,Z1118⟩,⟨Z1952,(R Z5562 u120 120),Z1952,Z1952⟩,⟨(R u117 Z2789 117),Z6358,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z469,(R Z4150 u106 106),(R Z7479 u46 46),Z469⟩,⟨Z1289,(R Z5105 u106 106),Z1289,Z1289⟩,⟨(R u57 Z2095 57),(R Z5721 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3062,Z6646,Z3062,Z3062⟩⟩,⟨⟨Z666,(R Z4497 u120 120),(R Z7744 u46 46),Z666⟩,⟨(R (R Z1495 u95 95) u125 125),Z5226,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z5815 u124 124) u127 127),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3469,(R Z6803 u47 47),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3718,(R Z7073 u95 95),(R u4 Z153 4)⟩,⟨(R u4 Z986 4),(R Z4751 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,(R Z5398 u112 112),Z1816,Z1816⟩,⟨Z2680,Z6146,Z2680,Z2680⟩⟩,⟨⟨Z323,Z3881,(R Z7316 u46 46),Z323⟩,⟨Z1152,(R Z4854 u78 78),Z1152,Z1152⟩,⟨Z1977,(R (R Z5585 u124 124) u127 127),Z1977,Z1977⟩,⟨Z2869,(R Z6434 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R u79 Z532 79),Z4220,(R Z7528 u47 47),(R u79 Z532 79)⟩,⟨Z1326,Z5142,Z1326,Z1326⟩,⟨Z2160,(R Z5753 u106 106),Z2160,Z2160⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z6702 u47 47),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R Z4563 u106 106) u112 112),Z7797,(R (R u79 Z752 79) u95 95)⟩,⟨(R u126 Z1533 126),(R (R Z5274 u106 106) u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2344 u125 125),(R (R Z5839 u112 112) u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3527,(R (R Z6852 u46 46) u95 95),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3586,Z6921,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R Z4622 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5328,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5958,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3763,Z7123,(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R Z4776 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z5528 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),Z6238,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4018 u78 78),Z7401,(R u68 Z373 68)⟩,⟨Z1192,(R Z4877 u78 78),Z1192,Z1192⟩,⟨Z2025,Z5681,Z2025,Z2025⟩,⟨(R u121 Z2936 121),Z6526,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4291,(R Z7643 u95 95),(R u68 Z587 68)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5169 u124 124),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2233,(R (R Z5776 u106 106) u124 124),Z2233,Z2233⟩,⟨Z3375,Z6743,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z6997 u46 46),(R u65 Z29 65)⟩,⟨Z903,(R (R Z4661 u112 112) u124 124),Z903,Z903⟩,⟨Z1736,(R Z5362 u127 127),Z1736,Z1736⟩,⟨Z2609,Z6022,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R Z7159 u46 46),(R u65 Z219 65)⟩,⟨Z1095,(R (R Z4795 u78 78) u120 120),Z1095,Z1095⟩,⟨(R u117 Z1911 117),(R Z5546 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2753,Z6309,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4036 u78 78) u120 120),(R Z7449 u46 46),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2056,(R (R Z5704 u120 120) u127 127),Z2056,Z2056⟩,⟨(R u121 Z2981 121),(R Z6581 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4396 u112 112),Z7695,(R u79 Z640 79)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5191 u124 124) u127 127),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2254,(R (R Z5798 u112 112) u120 120),Z2254,Z2254⟩,⟨Z3422,Z6783,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3679,(R Z7050 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z954 91),(R Z4696 u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1790,(R Z5383 u112 112),Z1790,Z1790⟩,⟨Z2660,(R Z6090 u47 47),Z2660,Z2660⟩⟩,⟨⟨(R Z280 u78 78),Z3841,(R Z7253 u46 46),(R Z280 u78 78)⟩,⟨Z1124,(R Z4841 u78 78),Z1124,Z1124⟩,⟨Z1961,(R Z5567 u112 112),Z1961,Z1961⟩,⟨(R u53 Z2809 53),Z6374,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4162 u112 112),Z7501,(R (R Z491 u78 78) u106 106)⟩,⟨Z1296,Z5109,Z1296,Z1296⟩,⟨(R u121 Z2125 121),Z5726,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3075 u64 64),(R Z6659 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4503 u124 124),(R Z7759 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5231 u120 120),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2295,(R (R Z5820 u112 112) u124 124),Z2295,Z2295⟩,⟨Z3477,(R Z6825 u46 46),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R Z7079 u47 47),(R u4 Z157 4)⟩,⟨(R u68 Z999 68),(R Z4757 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5403,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2689,(R Z6158 u47 47),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z335 4),Z3885,Z7356,(R u4 Z335 4)⟩,⟨Z1158,(R (R Z4859 u78 78) u106 106),Z1158,Z1158⟩,⟨(R Z2002 u47 47),(R Z5660 u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2883 u64 64),Z6453,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4233,Z7544,(R u4 Z548 4)⟩,⟨Z1331,(R Z5149 u106 106),Z1331,Z1331⟩,⟨Z2191,(R (R Z5757 u106 106) u120 120),Z2191,Z2191⟩,⟨(R (R Z3235 u47 47) u64 64),Z6719,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4571 u106 106),(R Z7809 u47 47),(R (R u79 Z757 79) u95 95)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5279,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2382 126),(R (R Z5844 u112 112) u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3533,(R Z6865 u46 46),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,Z6940,(R u1 Z15 1)⟩,⟨Z869,(R Z4633 u120 120),Z869,Z869⟩,⟨(R u65 Z1698 65),(R Z5333 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2573,Z5974,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z181 1),Z3780,Z7129,(R u1 Z181 1)⟩,⟨(R u117 Z1065 117),(R (R Z4780 u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z5533,Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z6254,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z384,(R (R Z4023 u78 78) u112 112),Z7424,Z384⟩,⟨Z1205,(R (R Z4883 u78 78) u112 112),Z1205,Z1205⟩,⟨Z2029,(R Z5686 u127 127),Z2029,Z2029⟩,⟨(R u121 Z2943 121),Z6541,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z595,(R Z4299 u120 120),Z7647,Z595⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5174 u112 112) u120 120),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2239,(R (R Z5782 u106 106) u127 127),Z2239,Z2239⟩,⟨Z3382,Z6749,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z7017,(R u65 Z33 65)⟩,⟨Z914,(R (R Z4670 u112 112) u127 127),Z914,Z914⟩,⟨Z1750,Z5367,Z1750,Z1750⟩,⟨Z2622,Z6042,Z2622,Z2622⟩⟩,⟨⟨Z242,Z3826,(R (R Z7167 u46 46) u47 47),Z242⟩,⟨Z1101,(R Z4815 u78 78),Z1101,Z1101⟩,⟨Z1919,Z5551,Z1919,Z1919⟩,⟨(R u53 Z2759 53),Z6326,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z447,(R (R Z4040 u78 78) u124 124),(R (R Z7457 u46 46) u95 95),Z447⟩,⟨(R u121 Z1270 121),Z5067,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2078 u112 112),(R (R Z5710 u106 106) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3002 57),Z6610,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z653,(R Z4405 u120 120),(R Z7723 u46 46),Z653⟩,⟨Z1459,Z5199,Z1459,Z1459⟩,⟨Z2259,(R Z5803 u120 120),Z2259,Z2259⟩,⟨Z3428,(R Z6789 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,Z7058,(R u68 (R u65 Z116 65) 68)⟩,⟨Z966,(R (R Z4710 u120 120) u124 124),Z966,Z966⟩,⟨Z1797,(R Z5387 u124 124),Z1797,Z1797⟩,⟨Z2666,Z6114,Z2666,Z2666⟩⟩,⟨⟨(R Z303 u15 15),Z3860,(R Z7283 u46 46),(R Z303 u15 15)⟩,⟨Z1128,(R (R Z4845 u78 78) u120 120),Z1128,Z1128⟩,⟨Z1968,Z5572,Z1968,Z1968⟩,⟨(R u53 Z2819 53),(R Z6390 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z515 u15 15),Z4169,Z7510,(R Z515 u15 15)⟩,⟨Z1305,Z5127,Z1305,Z1305⟩,⟨Z2138,(R (R Z5735 u112 112) u124 124),Z2138,Z2138⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6674 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4520,(R Z7764 u46 46),(R u79 Z735 79)⟩,⟨Z1508,Z5249,Z1508,Z1508⟩,⟨(R Z2320 u46 46),(R Z5825 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3493,(R Z6835 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,(R Z7086 u95 95),(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R (R Z4761 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),(R Z5408 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6178,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3982 u78 78),(R Z7365 u95 95),(R u4 Z345 4)⟩,⟨Z1167,(R (R Z4863 u78 78) u106 106),Z1167,Z1167⟩,⟨Z2009,(R Z5666 u106 106),Z2009,Z2009⟩,⟨(R u57 Z2918 57),Z6470,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4250 u127 127),(R Z7562 u46 46),(R u4 Z557 4)⟩,⟨Z1337,(R (R Z5154 u106 106) u124 124),Z1337,Z1337⟩,⟨(R Z2214 u47 47),(R Z5762 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3331,(R Z6727 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4586 u106 106) u127 127),(R Z7823 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1643 96),(R Z5284 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2442 79),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3546,(R Z6874 u46 46),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3599,(R Z6968 u47 47),(R u65 Z20 65)⟩,⟨Z885,(R Z4648 u127 127),Z885,Z885⟩,⟨Z1712,Z5352,Z1712,Z1712⟩,⟨Z2582,Z5989,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z193 1),Z3786,(R Z7133 u46 46),(R u1 Z193 1)⟩,⟨Z1076,(R Z4787 u78 78),Z1076,Z1076⟩,⟨(R u53 Z1887 53),Z5537,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2741 117),Z6274,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4027 u78 78),Z7434,(R u1 Z398 1)⟩,⟨(R u96 Z1213 96),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2035,(R (R Z5692 u112 112) u127 127),Z2035,Z2035⟩,⟨(R u57 Z2948 57),Z6550,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z608,(R Z4310 u127 127),(R (R Z7656 u46 46) u95 95),Z608⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5179 u120 120),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2243,(R Z5789 u112 112),Z2243,Z2243⟩,⟨Z3388,Z6764,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,Z7029,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z938 u27 27),Z4676,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1763 u106 106),(R Z5373 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2639,Z6058,Z2639,Z2639⟩⟩,⟨⟨Z251,Z3830,Z7197,Z251⟩,⟨Z1113,(R (R Z4819 u78 78) u112 112),Z1113,Z1113⟩,⟨(R Z1946 u46 46),(R Z5556 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2785 117),(R Z6338 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z459,Z4122,Z7472,Z459⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5084 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2082 u112 112) u120 120),Z5717,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z3039 121),Z6630,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z658,(R Z4474 u106 106),(R Z7736 u95 95),Z658⟩,⟨Z1472,(R Z5205 u124 124),Z1472,Z1472⟩,⟨Z2267,(R Z5808 u124 124),Z2267,Z2267⟩,⟨Z3452,Z6796,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3712,Z7068,(R u4 Z144 4)⟩,⟨(R u4 Z978 4),(R (R Z4719 u120 120) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,(R Z5393 u120 120),Z1808,Z1808⟩,⟨Z2670,Z6129,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z316 79),Z3866,Z7302,(R u79 Z316 79)⟩,⟨Z1135,(R Z4850 u78 78),Z1135,Z1135⟩,⟨Z1973,(R Z5578 u124 124),Z1973,Z1973⟩,⟨(R u117 Z2844 117),Z6410,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z523,(R Z4179 u124 124),Z7520,Z523⟩,⟨Z1313,(R Z5135 u124 124),Z1313,Z1313⟩,⟨Z2152,(R Z5744 u124 124),Z2152,Z2152⟩,⟨(R u128 (R u126 Z3198 126) 128),(R Z6679 u47 47),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4555 u106 106),(R (R Z7787 u46 46) u95 95),(R u79 Z742 79)⟩,⟨(R u96 Z1527 96),(R Z5268 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2328,(R (R Z5832 u120 120) u124 124),Z2328,Z2328⟩,⟨Z3501,(R Z6844 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,Z7093,(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R (R Z4765 u78 78) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R (R Z5414 u120 120) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6202,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3988 u78 78),(R Z7385 u47 47),(R u4 Z352 4)⟩,⟨Z1178,(R Z4868 u78 78),Z1178,Z1178⟩,⟨Z2013,(R (R Z5671 u106 106) u127 127),Z2013,Z2013⟩,⟨(R u57 Z2926 57),Z6493,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4270,(R Z7575 u47 47),(R u4 Z564 4)⟩,⟨(R u91 Z1369 91),Z5159,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2222,(R (R Z5767 u106 106) u127 127),Z2222,Z2222⟩,⟨Z3351,Z6734,Z3351,Z3351⟩⟩,⟨⟨(R Z784 u32 32),Z4600,Z7835,(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5291 u127 127),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5857 u120 120) u124 124),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3563,Z6886,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3581,Z6902,(R u1 Z8 1)⟩,⟨Z833,(R Z4611 u124 124),(R Z7846 u47 47),Z833⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5307 u120 120) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5867 u124 124) u127 127),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3760,Z7118,(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R Z4773 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z5524,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2727 53),(R Z6222 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4011 u78 78) u106 106),(R Z7393 u46 46),(R u68 Z367 68)⟩,⟨Z1183,(R (R Z4873 u78 78) u124 124),Z1183,Z1183⟩,⟨Z2022,(R Z5676 u120 120),Z2022,Z2022⟩,⟨(R u121 Z2932 121),Z6514,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4286 u112 112),Z7633,(R u68 Z581 68)⟩,⟨(R u91 Z1381 91),(R Z5165 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2228,(R (R (R Z5773 u106 106) u112 112) u127 127),Z2228,Z2228⟩,⟨Z3359,Z6740,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,Z6982,(R u65 Z25 65)⟩,⟨Z897,(R Z4655 u112 112),Z897,Z897⟩,⟨Z1729,Z5357,Z1729,Z1729⟩,⟨Z2602,Z6010,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z212 65),Z3801,(R Z7148 u46 46),(R u65 Z212 65)⟩,⟨Z1088,(R (R Z4792 u78 78) u112 112),Z1088,Z1088⟩,⟨(R u117 Z1905 117),(R Z5543 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),Z6298,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4033 u78 78) u120 120),(R Z7444 u95 95),(R u65 Z424 65)⟩,⟨Z1235,(R (R Z4894 u78 78) u120 120),Z1235,Z1235⟩,⟨Z2050,(R Z5698 u120 120),Z2050,Z2050⟩,⟨(R u57 Z2956 57),Z6561,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4393 u112 112),(R Z7688 u95 95),(R u79 Z637 79)⟩,⟨(R Z1420 u32 32),(R Z5186 u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2249,(R Z5795 u127 127),Z2249,Z2249⟩,⟨Z3417,Z6779,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3674,Z7043,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z945 91),(R Z4692 u127 127),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1787,(R (R Z5379 u106 106) u124 124),Z1787,Z1787⟩,⟨Z2648,Z6078,Z2648,Z2648⟩⟩,⟨⟨(R Z276 u78 78),Z3837,(R Z7244 u46 46),(R Z276 u78 78)⟩,⟨Z1119,(R Z4838 u78 78),Z1119,Z1119⟩,⟨Z1954,(R Z5563 u124 124),Z1954,Z1954⟩,⟨Z2806,Z6361,Z2806,Z2806⟩⟩,⟨⟨(R Z487 u78 78),(R Z4151 u106 106),Z7481,(R Z487 u78 78)⟩,⟨Z1290,Z5106,Z1290,Z1290⟩,⟨(R u57 Z2100 57),(R Z5722 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3072,Z6654,Z3072,Z3072⟩⟩,⟨⟨Z669,(R Z4499 u120 120),Z7754,Z669⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5228 u112 112),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5817 u112 112),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3470,Z6819,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,Z7076,(R u4 Z154 4)⟩,⟨(R u4 Z987 4),(R Z4752 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,(R (R Z5399 u112 112) u120 120),Z1817,Z1817⟩,⟨Z2681,Z6150,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z327 79),Z3882,Z7330,(R u79 Z327 79)⟩,⟨Z1153,(R (R Z4855 u78 78) u120 120),Z1153,Z1153⟩,⟨Z1984,(R Z5653 u106 106),Z1984,Z1984⟩,⟨Z2878,(R Z6438 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u91 Z535 91),(R Z4226 u112 112),Z7529,(R u91 Z535 91)⟩,⟨Z1328,(R Z5144 u120 120),Z1328,Z1328⟩,⟨(R Z2161 u46 46),(R (R Z5754 u106 106) u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6713,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4566 u106 106),Z7803,(R (R u79 Z754 79) u95 95)⟩,⟨(R u126 Z1535 126),(R (R Z5276 u106 106) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2345 u125 125),(R (R Z5840 u112 112) u124 124),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3528,(R (R Z6853 u47 47) u95 95),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3587,Z6930,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4624 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5329,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5962,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z175,Z3775,(R Z7124 u46 46),Z175⟩,⟨(R u117 Z1059 117),(R (R Z4777 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R Z5529 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),Z6246,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4020 u78 78),(R Z7407 u46 46),(R u68 Z377 68)⟩,⟨Z1195,(R (R Z4879 u78 78) u120 120),Z1195,Z1195⟩,⟨Z2026,Z5682,Z2026,Z2026⟩,⟨(R u121 Z2937 121),(R Z6533 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4293,Z7644,(R u68 Z589 68)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5171 u127 127),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2236,(R (R Z5778 u106 106) u127 127),Z2236,Z2236⟩,⟨Z3376,(R Z6744 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R (R Z7005 u46 46) u95 95),(R u65 Z30 65)⟩,⟨Z908,(R (R Z4662 u112 112) u124 124),Z908,Z908⟩,⟨Z1738,(R Z5363 u106 106),Z1738,Z1738⟩,⟨Z2610,Z6030,Z2610,Z2610⟩⟩,⟨⟨Z225,Z3808,(R Z7160 u47 47),Z225⟩,⟨Z1098,(R (R Z4796 u78 78) u124 124),Z1098,Z1098⟩,⟨(R u117 Z1913 117),(R (R Z5547 u106 106) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),Z6310,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4037 u78 78) u124 124),(R Z7450 u47 47),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2057,(R (R Z5706 u124 124) u127 127),Z2057,Z2057⟩,⟨Z2999,(R Z6594 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z641 79),Z4398,(R Z7700 u95 95),(R u79 Z641 79)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5194,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2255,(R (R Z5799 u112 112) u124 124),Z2255,Z2255⟩,⟨Z3424,(R Z6784 u95 95),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3680,Z7053,(R u4 (R u1 Z91 1) 4)⟩,⟨Z956,(R Z4697 u124 124),Z956,Z956⟩,⟨Z1792,Z5384,Z1792,Z1792⟩,⟨Z2661,Z6094,Z2661,Z2661⟩⟩,⟨⟨Z281,Z3854,Z7255,Z281⟩,⟨Z1125,(R (R Z4842 u78 78) u112 112),Z1125,Z1125⟩,⟨Z1963,(R (R Z5568 u112 112) u120 120),Z1963,Z1963⟩,⟨(R u53 Z2810 53),Z6378,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4164 u112 112),Z7502,(R (R Z492 u78 78) u106 106)⟩,⟨Z1299,(R Z5111 u120 120),Z1299,Z1299⟩,⟨(R u121 Z2126 121),(R Z5728 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3077 u64 64),(R Z6662 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4509 u127 127),(R Z7760 u47 47),(R Z678 u46 46)⟩,⟨Z1500,(R Z5232 u124 124),Z1500,Z1500⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5822 u112 112) u127 127),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3488,(R Z6826 u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,Z7080,(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),(R (R Z4758 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R Z5404 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2690,Z6162,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z339 4),Z3886,Z7357,(R u4 Z339 4)⟩,⟨Z1161,(R (R Z4860 u78 78) u106 106),Z1161,Z1161⟩,⟨Z2005,(R Z5662 u127 127),Z2005,Z2005⟩,⟨(R u57 Z2914 57),Z6454,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4238 u120 120),(R Z7553 u46 46),(R u4 Z551 4)⟩,⟨Z1334,(R (R Z5150 u106 106) u112 112),Z1334,Z1334⟩,⟨Z2198,(R (R Z5758 u106 106) u124 124),Z2198,Z2198⟩,⟨Z3317,Z6721,Z3317,Z3317⟩⟩,⟨⟨Z758,(R (R Z4574 u106 106) u120 120),Z7810,Z758⟩,⟨(R u126 Z1544 126),Z5280,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R Z5846 u112 112) u127 127),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3534,Z6869,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z6942 u46 46),(R u1 Z16 1)⟩,⟨Z875,(R Z4634 u120 120),Z875,Z875⟩,⟨(R u65 Z1700 65),(R Z5336 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z5978,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z182 1),Z3782,Z7130,(R u1 Z182 1)⟩,⟨(R u117 Z1067 117),(R (R Z4781 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),Z5534,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),Z6262,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z387,(R (R Z4024 u78 78) u112 112),(R Z7425 u95 95),Z387⟩,⟨(R Z1207 u32 32),(R (R Z4884 u78 78) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2030,(R Z5688 u112 112),Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z6545,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,(R Z4300 u120 120),(R Z7648 u46 46),Z599⟩,⟨Z1394,(R (R Z5175 u112 112) u124 124),Z1394,Z1394⟩,⟨Z2240,(R (R (R Z5783 u106 106) u120 120) u124 124),Z2240,Z2240⟩,⟨Z3384,Z6754,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7018 u46 46),(R u65 Z34 65)⟩,⟨Z915,(R (R Z4672 u112 112) u127 127),Z915,Z915⟩,⟨(R Z1760 u106 106),(R Z5369 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,Z6046,Z2623,Z2623⟩⟩,⟨⟨Z248,Z3827,(R Z7168 u46 46),Z248⟩,⟨Z1103,(R (R Z4816 u78 78) u106 106),Z1103,Z1103⟩,⟨Z1924,(R Z5552 u112 112),Z1924,Z1924⟩,⟨(R u53 Z2760 53),Z6329,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z452,(R (R Z4046 u78 78) u127 127),(R Z7464 u46 46),Z452⟩,⟨(R u121 Z1271 121),Z5079,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2079 u120 120),(R (R Z5713 u106 106) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3010 57),(R Z6614 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z654,(R Z4406 u120 120),(R Z7724 u47 47),Z654⟩,⟨Z1469,Z5200,Z1469,Z1469⟩,⟨Z2261,(R Z5804 u124 124),Z2261,Z2261⟩,⟨Z3430,(R Z6790 u47 47),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,Z7062,(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R (R Z4712 u120 120) u124 124),Z970,Z970⟩,⟨Z1802,(R Z5389 u127 127),Z1802,Z1802⟩,⟨Z2667,Z6118,Z2667,Z2667⟩⟩,⟨⟨Z304,Z3861,(R Z7284 u47 47),Z304⟩,⟨Z1129,(R (R Z4846 u78 78) u124 124),Z1129,Z1129⟩,⟨Z1970,(R Z5574 u124 124),Z1970,Z1970⟩,⟨(R u53 Z2820 53),Z6394,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4175 u120 120),(R Z7513 u95 95),(R (R Z518 u15 15) u27 27)⟩,⟨Z1307,(R Z5128 u106 106),Z1307,Z1307⟩,⟨Z2140,(R (R Z5737 u112 112) u127 127),Z2140,Z2140⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6675 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4533,(R Z7782 u95 95),(R u79 Z736 79)⟩,⟨Z1517,Z5250,Z1517,Z1517⟩,⟨Z2322,(R Z5827 u127 127),Z2322,Z2322⟩,⟨Z3495,(R Z6839 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,Z7087,(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R Z4762 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R Z5409 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2715 u120 120),Z6182,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3985 u78 78),(R Z7368 u95 95),(R u4 Z346 4)⟩,⟨Z1174,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1174,Z1174⟩,⟨Z2010,(R Z5667 u106 106),Z2010,Z2010⟩,⟨(R u57 Z2920 57),Z6473,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4258,Z7567,(R u4 Z560 4)⟩,⟨Z1338,(R (R Z5156 u106 106) u127 127),Z1338,Z1338⟩,⟨Z2216,(R Z5763 u106 106),Z2216,Z2216⟩,⟨Z3333,Z6731,Z3333,Z3333⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4588 u106 106) u127 127),(R (R Z7827 u46 46) u47 47),(R Z780 u15 15)⟩,⟨(R u96 Z1644 96),(R Z5285 u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u79 Z2445 79),(R Z5853 u120 120),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3547,(R Z6875 u47 47),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,Z6972,(R u65 Z21 65)⟩,⟨Z887,(R Z4650 u112 112),Z887,Z887⟩,⟨Z1720,(R Z5353 u106 106),Z1720,Z1720⟩,⟨Z2585,Z5990,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R Z7134 u47 47),(R u65 Z202 65)⟩,⟨Z1077,(R Z4788 u78 78),Z1077,Z1077⟩,⟨(R u53 Z1888 53),(R Z5538 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),(R Z6278 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4028 u78 78),Z7438,(R u65 Z415 65)⟩,⟨(R u96 Z1216 96),(R Z4889 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2038,Z5693,Z2038,Z2038⟩,⟨(R u57 Z2949 57),(R Z6553 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z609,(R Z4311 u127 127),(R (R Z7657 u47 47) u95 95),Z609⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5180 u124 124),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2245,Z5790,Z2245,Z2245⟩,⟨Z3390,Z6769,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3649,(R (R Z7031 u46 46) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4678 u120 120),Z940,Z940⟩,⟨(R Z1764 u106 106),(R Z5374 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2644,Z6061,Z2644,Z2644⟩⟩,⟨⟨Z254,Z3831,(R Z7198 u46 46),Z254⟩,⟨Z1114,(R Z4820 u78 78),Z1114,Z1114⟩,⟨(R Z1948 u46 46),(R Z5558 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2786 117),Z6342,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z461,Z4126,Z7474,Z461⟩,⟨(R u121 Z1279 121),(R Z5087 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z5718 u112 112),Z2083,Z2083⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6634,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,Z4490,(R (R Z7737 u46 46) u95 95),Z660⟩,⟨Z1473,(R Z5207 u127 127),Z1473,Z1473⟩,⟨Z2268,(R Z5810 u127 127),Z2268,Z2268⟩,⟨Z3454,Z6800,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3713,Z7070,(R u4 Z145 4)⟩,⟨(R u4 Z980 4),(R (R Z4720 u120 120) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,(R Z5394 u124 124),Z1813,Z1813⟩,⟨Z2671,Z6130,Z2671,Z2671⟩⟩,⟨⟨Z317,Z3868,(R Z7303 u46 46),Z317⟩,⟨Z1137,(R Z4851 u78 78),Z1137,Z1137⟩,⟨Z1974,(R Z5580 u127 127),Z1974,Z1974⟩,⟨(R u117 Z2845 117),Z6418,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4186 u127 127),(R Z7522 u95 95),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1316,(R Z5137 u127 127),Z1316,Z1316⟩,⟨(R Z2157 u46 46),(R (R Z5747 u120 120) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u128 (R u126 Z3199 126) 128),Z6682,(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4556 u106 106),(R (R Z7788 u47 47) u95 95),(R u79 Z744 79)⟩,⟨(R u96 Z1528 96),(R Z5269 u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2330,(R (R Z5834 u120 120) u127 127),Z2330,Z2330⟩,⟨Z3503,(R Z6845 u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,Z7107,(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R (R Z4767 u78 78) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R (R Z5416 u124 124) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z6206,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3994 u78 78),Z7386,(R u4 Z353 4)⟩,⟨(R Z1179 u95 95),(R (R Z4869 u78 78) u112 112),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2014,Z5672,Z2014,Z2014⟩,⟨(R u57 Z2927 57),Z6494,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4271,Z7576,(R u4 Z566 4)⟩,⟨(R u91 Z1370 91),Z5160,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2223,(R (R Z5768 u106 106) u112 112),Z2223,Z2223⟩,⟨Z3352,Z6736,Z3352,Z3352⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4601,(R (R Z7837 u46 46) u47 47),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5292 u112 112),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5859 u120 120) u127 127),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3566,Z6887,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38506 ok38506)
