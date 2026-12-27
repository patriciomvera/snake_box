import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31066 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3359083) (lf 101161378644024) (lf 548869)) (node (lf 2751782949) (lf 1008926169741606940) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 9298140910026889052236) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 8117360107336654782484) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 11678031918) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 126455514972206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 96763667791920) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085498367919587504) (lf 8117459187627968741398) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256632912558071889926) (lf 16912449543) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93091568025198314593337364) (lf 963870381587464246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159866572952) (lf 7969786150348663422988) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195139) (lf 7010591498306157215776) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 1080990363466727526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 119860592590926) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338081) (lf 7969786151448175050766) (lf 6510338081) (lf 6510338081)) (node (lf 3178809) (lf 8117423167627042734118) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3375481) (lf 972880879511273532) (lf 1597579)) (node (lf 15637749925) (lf 8855220876281263800364) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 981897976518230094) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 7305766418486741418004) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 12080021511) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 100067638165556) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553310987325458780586000) (lf 6789041407241773760524) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566565) (lf 8117315074638915878938) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 1144026464598868044) (lf 2214797333) (lf 2214797333)) (node (lf 11437260579666835947558) (lf 119859250413626) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 53332555817045) (lf 7305766414088694906892) (lf 53332555817045) (lf 53332555817045)) (node (lf 3244303) (lf 855771896439357472) (lf 3244303) (lf 3244303))) (node (node (lf 104464343318678) (lf 981884780365135900) (lf 104464343318678) (lf 104464343318678)) (node (lf 1432213954964701238) (lf 17046683732) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1876069) (lf 855761999895183374) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 7010609521500759752752) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3359103) (lf 891820483728162884) (lf 581639)) (node (lf 11745452195) (lf 123156845821996) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 1135032458745249876) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 8560262109091584475156) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 1080963975053443126) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 12080578612) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400518164) (lf 8117243009348296425484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66527500640313) (lf 8117414153830718210074) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 123154228576340) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 9298086856935755857978) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51132995575837) (lf 990868890144440332) (lf 51132995575837) (lf 51132995575837)) (node (lf 3211553) (lf 792723699739787300) (lf 3211553) (lf 3211553))) (node (node (lf 93469629776035) (lf 14362001436) (lf 93469629776035) (lf 93469629776035)) (node (lf 111063963566275) (lf 125359358771296) (lf 111063963566275) (lf 111063963566275)) (node (lf 13208364209366475784230) (lf 6789095454835348815892) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3490133) (lf 8560181059691454447664) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1253521) (lf 8926167068) (lf 120952588042320) (lf 1253521)) (node (lf 103915728511147) (lf 7600878309163263246382) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629901) (lf 1135026961187274842) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 6936804516513626652694) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 15033171973) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 7231844329804901122060) (lf 1777753) (lf 1777753)) (node (lf 8523735135) (lf 6789140497428692369440) (lf 8523735135) (lf 8523735135))) (node (node (lf 15944730714125) (lf 1135024762768031830) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559963) (lf 9372026955618059157562) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 6789122473134578204686) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408175) (lf 6789194543922755797030) (lf 3408175) (lf 3408175))) (node (node (lf 8412526037914533249156) (lf 963883575726948380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649892996) (lf 138554572243056) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608659625) (lf 720657310548230164) (lf 128108608659625) (lf 128108608659625)) (node (lf 3162463) (lf 855785089639366712) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3506539) (lf 8560280143281303289912) (lf 286739)) (node (lf 3288670245) (lf 1144037459110920220) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 963883575726997582) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 7010591491709087449108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 95663149137925) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 139649654702126) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 972878682836893752) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958563) (lf 8117540252421261557782) (lf 958563) (lf 958563))) (node (node (lf 10256777044238822162438) (lf 17046683655) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101716973625493) (lf 9298122883533751631926) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961290) (lf 6936804511016068513804) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 8117396142730743578656) (lf 3482023) (lf 3482023))) (node (node (lf 10805797015) (lf 139646903238776) (lf 10805797015) (lf 10805797015)) (node (lf 139100906021037) (lf 131955220676686) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321697) (lf 6936804512115580141582) (lf 6510321697) (lf 6510321697)) (node (lf 3391803) (lf 891803991993270310) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 972880879913992252) (lf 7158066364012550996100)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 9371954909019137376334) (lf 5167996939) (lf 5167996939)) (node (lf 8389501005) (lf 7969876226739257507860) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892722831) (lf 98964972666932) (lf 13892722831) (lf 13892722831)) (node (lf 7010555477762724118670) (lf 8412553066105004310580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 5682263784414951669772) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 8117360110635189665818) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972959257) (lf 1008919575154917454) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091735) (lf 131953878499386) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398294605) (lf 855760901323079692) (lf 51133398294605) (lf 51133398294605)) (node (lf 3211543) (lf 8117459193125526880288) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 1080963973643681820) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 126458199326806) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 990869989521752078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490125) (lf 8560136023695180660784) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1630343) (lf 3473791) (lf 8560262135479863541828) (lf 1630343)) (node (lf 12550758539) (lf 11543707692) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 138546787582036) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 8117261029244364079126) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715087) (lf 927843786880041018) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526737) (lf 927840487338524724) (lf 97318524526737) (lf 97318524526737)) (node (lf 48934106488855) (lf 6493947545257412608012) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 8117423161029972967450) (lf 1007707) (lf 1007707))) (node (node (lf 50031738724379) (lf 8926462036) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717040857256) (lf 102262635135034) (lf 101717040857256) (lf 101717040857256)) (node (lf 139103322218715) (lf 6936642382528994508814) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195173) (lf 7010591500505180471332) (lf 3195173) (lf 3195173))) (node (node (lf 29140078370853) (lf 15435874332) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042021443) (lf 138553498501216) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 693635711844433940) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 990888681353740336) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646745) (lf 131950321729564) (lf 8560280160873489334360) (lf 1646745)) (node (lf 103915460059277) (lf 9297978763947629002798) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472097464460) (lf 9372081019704308629600) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040714415) (lf 7969822184643240591382) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004497941) (lf 15301910628) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 720652912501719052) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114710206) (lf 7969741125347505913888) (lf 17114710206) (lf 17114710206))) (node (node (lf 51129237069837) (lf 1080983764853276677) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295844155546) (lf 13690896460) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451407) (lf 7969714093854136991758) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 792724799251415078) (lf 3244337) (lf 3244337))) (node (node (lf 56628003282983) (lf 1144027563506122780) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 139654889193596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388457) (lf 7231862348601457147924) (lf 132506789388457) (lf 132506789388457)) (node (lf 3514795) (lf 8560145035292481929272) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 8117423179721670639676) (lf 1335429)) (node (lf 7046832169) (lf 1080990361923141660) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 1135020364117213262) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 8117396136133673811988) (lf 1958091) (lf 1958091))) (node (node (lf 81000833945388945089052676) (lf 981880385204600878) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770743823) (lf 9298086850338686091310) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523156041) (lf 103360737558588) (lf 44535523156041) (lf 44535523156041)) (node (lf 811091) (lf 6493974574551758274586) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 963882479369502796) (lf 14429642899) (lf 14429642899)) (node (lf 103366442524820) (lf 9298239977124063477814) (lf 103366442524820) (lf 103366442524820)) (node (lf 104576584825607806998102042) (lf 7969822179145682452492) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 846764696245076000) (lf 3211529) (lf 3211529))) (node (node (lf 12819112087) (lf 1135002771930857500) (lf 12819112087) (lf 12819112087)) (node (lf 138551150198956) (lf 14362001492) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709890961569) (lf 8117396132835138928654) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522875) (lf 6936804530807277813808) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3219847) (lf 891817185193279550) (lf 565253)) (node (lf 3020251147) (lf 102266124582956) (lf 3020251147) (lf 3020251147)) (node (lf 13893214411) (lf 117655797940308) (lf 13893214411) (lf 13893214411)) (node (lf 16980517101) (lf 891794095449096212) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 1026919680013271092) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 113261777895476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 6493920523659648335884) (lf 6107619411) (lf 6107619411)) (node (lf 2089143) (lf 7231952423892539605018) (lf 2089143) (lf 2089143))) (node (node (lf 12416393367) (lf 1080977169192976462) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 7600977394952135344186) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 882782499087351820) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326231) (lf 1044923081460154400) (lf 3326231) (lf 3326231))) (node (node (lf 15100813465) (lf 927843783054671900) (lf 15100813465) (lf 15100813465)) (node (lf 17114325167) (lf 139652339056726) (lf 17114325167) (lf 17114325167)) (node (lf 129757943210148) (lf 6124994653782087483412) (lf 129757943210148) (lf 129757943210148)) (node (lf 3178833) (lf 855780692532379696) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1187975) (lf 95666571690012) (lf 1044943972181082182) (lf 1187975)) (node (lf 26941055082509) (lf 94566053740588) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 9298140915524447191126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927727) (lf 8117288050842128351254) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 13825515598) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833321) (lf 1144013269855010868) (lf 132503030833321) (lf 132503030833321)) (node (lf 12617996333166656897046) (lf 693631313797922828) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 114852565098911132447113276) (lf 8117450182627737239578) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111115) (lf 981902375437156438) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 9371909862027747311674) (lf 1531963) (lf 1531963)) (node (lf 138553499295962) (lf 666610816484802574) (lf 138553499295962) (lf 138553499295962)) (node (lf 3260711) (lf 7010609514903689986084) (lf 3260711) (lf 3260711))) (node (node (lf 99517413499043) (lf 17046683676) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 15301804132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 6125039689778361270292) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227993) (lf 7231970454783723536440) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1812045835) (lf 11543085063) (lf 1812045835) (lf 1812045835)) (node (lf 130304812916909) (lf 8855274920576303972398) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 666609717308719116) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584161873) (lf 7010609507207108591638) (lf 7584161873) (lf 7584161873))) (node (node (lf 83418980840614172431630340) (lf 16107217008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 12214796342) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584074776) (lf 6936723446222775697420) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523817073) (lf 7231916398394055458848) (lf 8523817073) (lf 8523817073))) (node (node (lf 51129505521685) (lf 1144034161046044762) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064504365) (lf 125358016593996) (lf 33539064504365) (lf 33539064504365)) (node (lf 12913288357932669026382) (lf 8117315068041846112270) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3424565) (lf 6936804525309719674918) (lf 3424565) (lf 3424565))) (node (node (lf 127005338427555) (lf 131948912214044) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393151171) (lf 981896874993287244) (lf 118211393151171) (lf 118211393151171)) (node (lf 1049465172316979368) (lf 6936723450620822208532) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457381) (lf 882806688343162936) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 891816085681651772) (lf 1335431)) (node (lf 12416524455) (lf 1144046255204073500) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 963883578008715342) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 846758099175309332) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 1080959577141149742) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510375) (lf 9298194936729743179822) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434569) (lf 1044942873944719428) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389599349) (lf 720660608143589402) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 1080976069815566412) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930791) (lf 112162668904506) (lf 34638441930791) (lf 34638441930791)) (node (lf 120960977551514) (lf 846753701128798220) (lf 120960977551514) (lf 120960977551514)) (node (lf 3326217) (lf 7305766425083811184672) (lf 3326217) (lf 3326217))) (node (node (lf 12819062927) (lf 918834384642424860) (lf 12819062927) (lf 12819062927)) (node (lf 69823216705591) (lf 15435874388) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101264032) (lf 846754800640425998) (lf 15101264032) (lf 15101264032)) (node (lf 3547567) (lf 7969822198936891752496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3441021) (lf 8117540274411494113342) (lf 1613957)) (node (lf 11745468587) (lf 113261241024556) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 1144034160575987796) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 990873288056635412) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 12214902838) (lf 5435957263) (lf 5435957263)) (node (lf 26941189365777) (lf 123157382692916) (lf 26941189365777) (lf 26941189365777)) (node (lf 51132995510293) (lf 666609716033650700) (lf 51132995510293) (lf 51132995510293)) (node (lf 139653413519542) (lf 828747000140202010) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 14563877013) (lf 1135020364721520718) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119897) (lf 8043708259921224646714) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057741) (lf 76972122832908) (lf 68725987057741) (lf 68725987057741)) (node (lf 3473693) (lf 6789149506826970382372) (lf 3473693) (lf 3473693))) (node (node (lf 3422855203) (lf 102262634922012) (lf 3422855203) (lf 3422855203)) (node (lf 97322144410151951708749891) (lf 131956025983066) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 8117243013746342936596) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 882802290296651824) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1187973) (lf 1089564) (lf 8560280150977884684358) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1035922480349102124) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 1135024762164019286) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 6789194535126662774806) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 14362386518) (lf 1812111379) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 102266795671606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 6493974566855176880140) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980345020) (lf 1044919782925271066) (lf 16980345020) (lf 16980345020))) (node (node (lf 18143888236565) (lf 1035945571099918422) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550600218) (lf 9298167921729048674362) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690034775) (lf 675618015739559950) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 8117450188125295378468) (lf 3457325) (lf 3457325))) (node (node (lf 125906229469349) (lf 112158239719452) (lf 125906229469349) (lf 125906229469349)) (node (lf 918844288368394372) (lf 15436021862) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227529) (lf 7010483405318030360596) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440987) (lf 8117414170323392626744) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10403029131) (lf 963864887317676076) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 11677630510) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104501263) (lf 972858890016981012) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225344864161882050265136) (lf 8117414151631694954518) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 810731505810817156) (lf 983047) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 8043708257722201391158) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 7010555458514021908492) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389599329) (lf 8117360113933724549152) (lf 8389599329) (lf 8389599329))) (node (node (lf 33537050976269) (lf 125353252028516) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 138552156323916) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018385) (lf 7010555459613533536270) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 7010609516003201613862) (lf 3359031) (lf 3359031))) (node (node (lf 8486322021408760414342) (lf 1008923970718318620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486430125394151096454) (lf 1144026463994544204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007725) (lf 6936768486617095995412) (lf 1007725) (lf 1007725)) (node (lf 3424615) (lf 8117459206319666413624) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155659) (lf 3391851) (lf 8117540271112959230008) (lf 155659)) (node (lf 3288670247) (lf 1080983764853276700) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 9371927886321861476428) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 792714904586289172) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 11678048302) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 131953073193006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 846777891659677752) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990128) (lf 891795195900248086) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10256777027746147745798) (lf 16912539772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025196665124454420) (lf 1008906378532257846) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 8117360102938608271372) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7305739403486046912544) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 126452763656294) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 123159127523406) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321753) (lf 8117360104038119899150) (lf 6510321753) (lf 6510321753)) (node (lf 3227961) (lf 855775194974240806) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335443) (lf 3408249) (lf 990895278289190972) (lf 1335443)) (node (lf 12416589993) (lf 9371729710346070769708) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 9298140911126400680014) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 855765298430066708) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961448974183116652550) (lf 12080701492) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105904783) (lf 7896026217641687826484) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901283135817486237712) (lf 6936615359831718608908) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566549) (lf 6789194537325686030362) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410069) (lf 113258623828046) (lf 3825410069) (lf 3825410069)) (node (lf 11437260579666835947542) (lf 123157785346106) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 53332555817037) (lf 855760900383555596) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260687) (lf 8117450185926272122912) (lf 3260687) (lf 3260687))) (node (node (lf 104464343318670) (lf 1008906378532012060) (lf 104464343318670) (lf 104464343318670)) (node (lf 105015911309487) (lf 119861129461846) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 8117423154432903200782) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375437) (lf 846773492338098224) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1171591) (lf 3383707) (lf 8560181070686570725444) (lf 1171591)) (node (lf 12550791339) (lf 125355869110316) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 1135033558256894036) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 990873288190951444) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 1080963975187660854) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 138550545711156) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 675616916227932172) (lf 1761367) (lf 1761367)) (node (lf 13872496542763149099064) (lf 846761398649716762) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 50029725442067) (lf 125353251864660) (lf 50029725442067) (lf 50029725442067)) (node (lf 11511308765289616048152) (lf 9371873833230728282170) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718556701) (lf 6124985643284297842702) (lf 68725718556701) (lf 68725718556701)) (node (lf 3244321) (lf 8117360116132747804708) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 14630469660) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 126458870415456) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 6936669407425293664276) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539285) (lf 990888681219424304) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1384593) (lf 117656670355484) (lf 1044956066809086032) (lf 1384593)) (node (lf 97318390292621) (lf 819750795330633774) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464516) (lf 9372081016405773746266) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 7231952421693516349462) (lf 16040911023) (lf 16040911023))) (node (node (lf 84672462880915) (lf 15033475168) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959857203) (lf 113261912113206) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 720652911562194956) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523735103) (lf 6936714450018637217824) (lf 8523735103) (lf 8523735103))) (node (node (lf 33537051025429) (lf 1144031962022789206) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399583387) (lf 1144016568390189114) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701903) (lf 6936696425724523053070) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457327) (lf 6936768496512700645414) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113757855876) (lf 981897974504865820) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 139654083887216) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 6493992585651732906004) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277151) (lf 7969849224932702535736) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 1044936275599802424) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1035953265466703900) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 981897974504915022) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 7305739396888977145876) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 95666437783598) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 927837186387722286) (lf 34637904994343) (lf 34637904994343)) (node (lf 130855776895118) (lf 990893079735795768) (lf 130855776895118) (lf 130855776895118)) (node (lf 958547) (lf 972859989193064470) (lf 958547) (lf 958547))) (node (node (lf 12282175639) (lf 17046757502) (lf 12282175639) (lf 12282175639)) (node (lf 103915996881045) (lf 8265123229802647207990) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608357357961242) (lf 7010591487311040937996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 828750298675085344) (lf 3514795) (lf 3514795))) (node (node (lf 10805797007) (lf 11543085084) (lf 10805797007) (lf 10805797007)) (node (lf 139100905971885) (lf 13825409102) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510288977) (lf 7305739393590442262542) (lf 6510288977) (lf 6510288977)) (node (lf 3440955) (lf 990883183661285414) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106501) (lf 3506553) (lf 990895278423507004) (lf 106501)) (node (lf 3154485291) (lf 7896026213243641315372) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 1035941172046774350) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 8117450179329202356244) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892706443) (lf 963869285229969460) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959783715651750) (lf 837768494790950964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 5903624713299868942348) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 8560081968405024210970) (lf 7852433461) (lf 7852433461))) (node (node (lf 5973155865) (lf 1026933973664432206) (lf 5973155865) (lf 5973155865)) (node (lf 12819308727) (lf 12483231802) (lf 12819308727) (lf 12819308727)) (node (lf 68725718605909) (lf 7305793435686459179020) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227927) (lf 972865486348484640) (lf 3227927) (lf 3227927))) (node (node (lf 1297054836503805968) (lf 100063611633692) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 17114325179) (lf 131955757547606) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 972855591146553358) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408207) (lf 855780691592855600) (lf 3408207) (lf 3408207)))) (node (node (node (lf 204817) (lf 3506559) (lf 972886377069412422) (lf 204817)) (node (lf 6862972516324592599178) (lf 138550008840236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 139646433427540) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 6789122477532624715798) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 963872583764852794) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849709) (lf 9371873829932193398836) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 6789095450437302304780) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007675) (lf 855768597904474138) (lf 1007675) (lf 1007675))) (node (node (lf 12550627475) (lf 9060679764) (lf 12550627475) (lf 12550627475)) (node (lf 101717040857240) (lf 1135009369000935482) (lf 101717040857240) (lf 101717040857240)) (node (lf 139103053766861) (lf 7010429358823966933006) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227941) (lf 7231952429390097743908) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 16107044892) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 139653010145376) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 8117261028144852451348) (lf 1908841) (lf 1908841)) (node (lf 3473751) (lf 8560280138883256778800) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646761) (lf 8926461980) (lf 1044953867785846872) (lf 1646761)) (node (lf 103915728511141) (lf 102266258800686) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 1035953266674679908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 8117396137233185439766) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 15301640199) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691405331) (lf 123157516910646) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769431) (lf 6493992581253686394892) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523849849) (lf 8117315077937450762272) (lf 8523849849) (lf 8523849849))) (node (node (lf 51131384569883) (lf 1080983766262743130) (lf 51131384569883) (lf 51131384569883)) (node (lf 103366643761306) (lf 117661435084876) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825364418639) (lf 8117306060842591354894) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260721) (lf 8117360117232259432486) (lf 3260721) (lf 3260721))) (node (node (lf 56628540203047) (lf 117653516222492) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497987) (lf 8265069198701746569292) (lf 118210990497987) (lf 118210990497987)) (node (lf 1080992019110461640) (lf 8117306064141126238228) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375461) (lf 882806687403638840) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 882808886426894396) (lf 1597573)) (node (lf 7046897705) (lf 126451891093532) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1144027563506171982) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 828743701605318676) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017446539126980612) (lf 1008901982968873006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 963865983540953134) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 972881979761164350) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 6789122479731647971354) (lf 811059) (lf 811059))) (node (node (lf 14429905047) (lf 981896877879017548) (lf 14429905047) (lf 14429905047)) (node (lf 101167217803412) (lf 9372026953419035902006) (lf 101167217803412) (lf 101167217803412)) (node (lf 121510733373595) (lf 8117396131735627300876) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 7969840204539308245024) (lf 3227913) (lf 3227913))) (node (node (lf 12819112079) (lf 12080021532) (lf 12819112079) (lf 12819112079)) (node (lf 138551150149804) (lf 14630469716) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101296856) (lf 828740403070435342) (lf 15101296856) (lf 15101296856)) (node (lf 3244351) (lf 7010591507102250238000) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1155205) (lf 3375485) (lf 891817186132803646) (lf 1155205)) (node (lf 3959808043) (lf 837764096744439852) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 1144031961552699476) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 8117459186528457113620) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140973581) (lf 1080962875541815348) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 12080283700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 6789068428839538032652) (lf 48933972369429) (lf 48933972369429)) (node (lf 1892567) (lf 828746999200677914) (lf 1892567) (lf 1892567))) (node (node (lf 14563877015) (lf 1080977169327194190) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136309) (lf 918836586618650682) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 8560172032700990390284) (lf 68725718605853) (lf 68725718605853)) (node (lf 3375389) (lf 8117540257918819696672) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 963872580610506780) (lf 15100813457) (lf 15100813457)) (node (lf 1144019321196298414) (lf 123159932829786) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1062977070777794724) (lf 6789077440436839301140) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244369) (lf 7305793455477668479024) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253511) (lf 98964972404764) (lf 8117540278809540624454) (lf 1253511)) (node (lf 59926403915789) (lf 1135001672419541036) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 9371927891819419615318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735119) (lf 6936723451720333836310) (lf 8523735119) (lf 8523735119))) (node (node (lf 792721505079378060) (lf 13825531982) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 132503030833297) (lf 9371909858729212428340) (lf 132503030833297) (lf 132503030833297)) (node (lf 12617969311018801217558) (lf 8117261023746805940236) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 139104127525053) (lf 8117459189826991996954) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698373275) (lf 1008923973201428566) (lf 14698373275) (lf 14698373275)) (node (lf 34638576115755) (lf 8265123232001670463546) (lf 34638576115755) (lf 34638576115755)) (node (lf 1135030266232520908) (lf 6124994650483552600078) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3375405) (lf 8117414159328276348964) (lf 3375405) (lf 3375405))) (node (node (lf 125905692565667) (lf 112155823800348) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 138553766936676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 6493974571253223391252) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277145) (lf 7305757431078695960632) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2885787659) (lf 11543830572) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577741) (lf 837765196256067630) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 792710506875322380) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584161841) (lf 7305757412386998288406) (lf 7584161841) (lf 7584161841))) (node (node (lf 99516071190675) (lf 16107233392) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509769) (lf 8117315066942334484492) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523817057) (lf 7305703374689027883040) (lf 8523817057) (lf 8523817057))) (node (node (lf 33537319477261) (lf 1026943869269082208) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 126457528238156) (lf 33539064504349) (lf 33539064504349)) (node (lf 12913288357932668993614) (lf 747675609777618958) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3473717) (lf 7231952430489609371686) (lf 3473717) (lf 3473717))) (node (node (lf 127005875298467) (lf 8053751836) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486173379) (lf 1080976068271833164) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080992019110232232) (lf 7010510426915794632724) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506533) (lf 8560172056890246201400) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597575) (lf 3506547) (lf 7969885255928744820796) (lf 1597575)) (node (lf 15637749927) (lf 6715398563727063498796) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 9298122896727891165262) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 7969840197942238478356) (lf 7584194661) (lf 7584194661))) (node (node (lf 918813498284261508) (lf 95666438078510) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510351) (lf 1135002771931463726) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 990910671921840216) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121131109) (lf 8117288053041151606810) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 112159112495180) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930775) (lf 113262180548666) (lf 34638441930775) (lf 34638441930775)) (node (lf 120960977551514) (lf 7969840193544191967244) (lf 120960977551514) (lf 120960977551514)) (node (lf 3195149) (lf 855771895499833376) (lf 3195149) (lf 3195149))) (node (node (lf 12819030159) (lf 927841584031383580) (lf 12819030159) (lf 12819030159)) (node (lf 69823216705583) (lf 16107044948) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 8117414147233648443406) (lf 827491) (lf 827491)) (node (lf 3424579) (lf 8117396151526836600880) (lf 3424579) (lf 3424579)))) (node (node (node (lf 122887) (lf 3473789) (lf 972881979425620030) (lf 122887)) (node (lf 11611234467) (lf 11543412780) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 1080987063388209236) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 81370169344020) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 12214255623) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 125356405981236) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632900) (lf 8117234002149041668108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121032793) (lf 7010609509406131847194) (lf 8121032793) (lf 8121032793))) (node (node (lf 12416458905) (lf 1135020364855738446) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 8412643141396086767674) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555702301) (lf 1044912086343876620) (lf 53332555702301) (lf 53332555702301)) (node (lf 3490077) (lf 8117315080136474017828) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 13690830876) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 14630715482) (lf 13356277955) (lf 13356277955)) (node (lf 13208364209916567371846) (lf 5903651739295679725588) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3391829) (lf 8560172052492199690288) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1253509) (lf 229383) (lf 990910671452045392) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 6715425586424339398702) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849485) (lf 1144031961552978006) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734831) (lf 7231916392896497319958) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 837769591886659638) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384919) (lf 6789122472035066576908) (lf 14564384919) (lf 14564384919)) (node (lf 139104060407996) (lf 8117540254620284813338) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 18143888236557) (lf 1080981567239487574) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178115550791936065562) (lf 1026922977675739194) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034767) (lf 6936669404126758780942) (lf 53332690034767) (lf 53332690034767)) (node (lf 3506477) (lf 8560172045895129923620) (lf 3506477) (lf 3506477))) (node (node (lf 125906229502117) (lf 1135019264605519900) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 138553901154406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 720657309608706068) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 846777891324133432) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11476770955) (lf 1008900883457245228) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 117659421818926) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 972865487086747680) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 846759199626461206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 98966046916740) (lf 1106040) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538661720085) (lf 927841586850152502) (lf 33538661720085) (lf 33538661720085)) (node (lf 123159866687640) (lf 7231916387398939181068) (lf 123159866687640) (lf 123159866687640)) (node (lf 8389533793) (lf 792721501656055840) (lf 8389533793) (lf 8389533793))) (node (node (lf 51129237020685) (lf 1144039658604183652) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 139651667968076) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338137) (lf 7231916388498450808846) (lf 6510338137) (lf 6510338137)) (node (lf 3408183) (lf 846767994779959334) (lf 3408183) (lf 3408183))) (node (node (lf 8486322024707362447494) (lf 117655797940252) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486466154191170060422) (lf 963882478497087564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7231916391796985692180) (lf 893003) (lf 893003)) (node (lf 3457383) (lf 891813887597920312) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286731) (lf 3441003) (lf 972878680890736696) (lf 286731)) (node (lf 3825541159) (lf 1135026961187029020) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 9371954907919625748556) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 8560081965106489327636) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 918829990421299246) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 11677925422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855776895174) (lf 855785090914435128) (lf 130855776895174) (lf 130855776895174)) (node (lf 132507124957360) (lf 990874387568263190) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 84023517546404981246148614) (lf 17046683653) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 1135007169977679926) (lf 103916265447589) (lf 103916265447589)) (node (lf 52233044189211) (lf 792710506539778060) (lf 52233044189211) (lf 52233044189211)) (node (lf 3416479) (lf 828750297735561248) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663780156267462668) (lf 1144040758115811430) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399665325) (lf 125358150811726) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321745) (lf 792711606051405838) (lf 6510321745) (lf 6510321745)) (node (lf 3309881) (lf 8117450189224807006246) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3424633) (lf 103360401899580) (lf 1597587)) (node (lf 15637815465) (lf 98967589650476) (lf 15637815465) (lf 15637815465)) (node (lf 5167996995) (lf 9371927887421373104206) (lf 5167996995) (lf 5167996995)) (node (lf 7315693645) (lf 8117423157731438084116) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593089371192508422) (lf 918833288956182580) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015105872015) (lf 102266661453876) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461298454544) (lf 7010402336126691033100) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566517) (lf 6936768489915630878746) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 963883578881130574) (lf 5972893717) (lf 5972893717)) (node (lf 11437260579116744491030) (lf 125356808634426) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 68725987057755) (lf 7969849200743446724620) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195157) (lf 882793494203629600) (lf 3195157) (lf 3195157))) (node (node (lf 104464343285902) (lf 1026920777309929500) (lf 104464343285902) (lf 104464343285902)) (node (lf 12819325111) (lf 123159664394326) (lf 12819325111) (lf 12819325111)) (node (lf 107598678076773038304280644) (lf 855762000834707470) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440973) (lf 8117414165925346115632) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1237127) (lf 3408255) (lf 972885277557784644) (lf 1237127)) (node (lf 11745452171) (lf 126455380754476) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1144040757645852756) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 8560280123490093989908) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 100064484589622) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914660876304) (lf 139650057355316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775721031) (lf 5903651734897633214476) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 855768596964950042) (lf 1024123) (lf 1024123))) (node (node (lf 32437539397643) (lf 131950321729620) (lf 32437539397643) (lf 32437539397643)) (node (lf 101717107974313) (lf 963872580610719802) (lf 101717107974313) (lf 101717107974313)) (node (lf 68725718491165) (lf 6493920524759159963662) (lf 68725718491165) (lf 68725718491165)) (node (lf 3277089) (lf 792723700679311396) (lf 3277089) (lf 3277089))) (node (node (lf 29140078338083) (lf 15033171996) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412128323) (lf 131956428636256) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777063) (lf 7010456383720266088468) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 96763332132912) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646737) (lf 123154228576284) (lf 127550328914000) (lf 1646737)) (node (lf 103915460059301) (lf 7896026214343152943150) (lf 103915460059301) (lf 103915460059301)) (node (lf 990904631520952460) (lf 9372026976508780085344) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718415) (lf 7305739397988488773654) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 15033171975) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 12214501430) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603593) (lf 7969714092754625363980) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523604031) (lf 8117306070738196004896) (lf 8523604031) (lf 8523604031))) (node (node (lf 51129237069845) (lf 1008926172224684122) (lf 51129237069845) (lf 51129237069845)) (node (lf 104466222637226) (lf 9372080998813587701818) (lf 104466222637226) (lf 104466222637226)) (node (lf 52232909938767) (lf 7305631307199385174030) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 7231916401692590342182) (lf 3178801) (lf 3178801))) (node (node (lf 1368103) (lf 1035941170838618140) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 16912449656) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404841) (lf 6936714443421567451156) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 8117423177522647384120) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7231979464182001549372) (lf 1138821)) (node (lf 7046766629) (lf 1080989262411497500) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1035941170838667342) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 828743700665794580) (lf 1941707) (lf 1941707))) (node (node (lf 42334217805837) (lf 963865986695086126) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 8486430111093989425198) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855776862350) (lf 990893081346408504) (lf 130855776862350) (lf 130855776862350)) (node (lf 958515) (lf 990874387702579222) (lf 958515) (lf 958515))) (node (node (lf 14429659287) (lf 927853682350473292) (lf 14429659287) (lf 14429659287)) (node (lf 846777897163456660) (lf 9298140897932261146678) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 104576584825608357357895706) (lf 7231952416195958210572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 7010609512704666730528) (lf 3383707) (lf 3383707))) (node (node (lf 12819112091) (lf 11677319196) (lf 12819112091) (lf 12819112091)) (node (lf 103916332548268) (lf 138552290541646) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510288929) (lf 828740402130911246) (lf 6510288929) (lf 6510288929)) (node (lf 3473723) (lf 972868785286086694) (lf 3473723) (lf 3473723)))) (node (node (node (lf 172037) (lf 3539321) (lf 7305793463174249873470) (lf 172037)) (node (lf 3020251171) (lf 8486322023603420708908) (lf 3020251171) (lf 3020251171)) (node (lf 6107521091) (lf 1135020364117508174) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 882786897133862932) (lf 7315497005) (lf 7315497005))) (node (node (lf 13892968591) (lf 981883683739484212) (lf 13892968591) (lf 13892968591)) (node (lf 8781442908838841073806) (lf 9371783757939645825076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933443) (lf 6051198665889813790732) (lf 5704933443) (lf 5704933443)) (node (lf 2089191) (lf 6936804518712649908250) (lf 2089191) (lf 2089191))) (node (node (lf 10268893333) (lf 1035941172919189582) (lf 10268893333) (lf 10268893333)) (node (lf 12819292327) (lf 138550948364346) (lf 12819292327) (lf 12819292327)) (node (lf 51133398294557) (lf 882782498147827724) (lf 51133398294557) (lf 51133398294557)) (node (lf 3277079) (lf 990879885126402080) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164750401552) (lf 12482723868) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819292335) (lf 14362280022) (lf 12819292335) (lf 12819292335)) (node (lf 128108474179749) (lf 990869989656068110) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440975) (lf 7969849220534656024624) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335889) (lf 3539327) (lf 990900775847329862) (lf 335889)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 1144052852273938516) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735143) (lf 6936696430122569564182) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 1080966174076698682) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 1026919677798547508) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641372183) (lf 6936669403027247153164) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 8560145018799807512602) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 139646903238740) (lf 14698111123) (lf 14698111123)) (node (lf 101717040758936) (lf 1144016568389894202) (lf 101717040758936) (lf 101717040758936)) (node (lf 139103322218701) (lf 7305577264003856629774) (lf 139103322218701) (lf 139103322218701)) (node (lf 3309861) (lf 7969822192339821985828) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 983068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 126459138850916) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 693635712783958036) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490135) (lf 1044931877553291312) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7379454317793767374980) (lf 139646903238684) (lf 1044956066809102428) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 7600896323561772761134) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097415308) (lf 9372081028500401651824) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856716849) (lf 828744801116946454) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 15436128358) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840803) (lf 126456051843126) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769429) (lf 7231862344203410636812) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523849841) (lf 6789194540624220913696) (lf 8523849841) (lf 8523849841))) (node (node (lf 18143888187405) (lf 1080983764853276679) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155389082) (lf 119860458373196) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913153249393756520526) (lf 6936723447322287325198) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309873) (lf 792724800190939174) (lf 3309873) (lf 3309873))) (node (node (lf 88858040197222780681601030) (lf 119852807913500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393167559) (lf 8855365009061525962828) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461608) (lf 6494001592850987663380) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391845) (lf 7969876246530466807864) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 8117450201319434911804) (lf 1138823)) (node (lf 11342766245) (lf 1135033558256893980) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 8043744299713359953998) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 8560117993903508357140) (lf 1663147) (lf 1663147))) (node (node (lf 112711552835723) (lf 1035923580733145134) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 9298140893534214635566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 990896378270679102) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 6936696432321592819738) (lf 679987) (lf 679987))) (node (node (lf 7896026202252887867526) (lf 1026932874152804428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103366241058964) (lf 1144014369366933558) (lf 103366241058964) (lf 103366241058964)) (node (lf 14765744330) (lf 828739303558807564) (lf 14765744330) (lf 14765744330)) (node (lf 3260681) (lf 8117414157129253093408) (lf 3260681) (lf 3260681))) (node (node (lf 10403111055) (lf 927840484519739420) (lf 10403111055) (lf 10403111055)) (node (lf 1564735) (lf 15033172052) (lf 1564735) (lf 1564735)) (node (lf 123709823844512) (lf 7010609502809062080526) (lf 123709823844512) (lf 123709823844512)) (node (lf 3309887) (lf 7231952435987167510576) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1220741) (lf 3391869) (lf 990896377800818750) (lf 1220741)) (node (lf 3959775267) (lf 9371783753541599313964) (lf 3959775267) (lf 3959775267)) (node (lf 14698520779) (lf 1080983764853276756) (lf 14698520779) (lf 14698520779)) (node (lf 16175177901) (lf 891794096388620308) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 98964972961844) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 6936642381429482881036) (lf 51133264076821) (lf 51133264076821)) (node (lf 1892535) (lf 7969822186842263846938) (lf 1892535) (lf 1892535))) (node (node (lf 10805780629) (lf 113258624122958) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136297) (lf 9371864826031473524794) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767885) (lf 8117459182130410602508) (lf 53332555767885) (lf 53332555767885)) (node (lf 3391773) (lf 972865486751203360) (lf 3391773) (lf 3391773))) (node (node (lf 123156108083344) (lf 1008908577555300380) (lf 123156108083344) (lf 123156108083344)) (node (lf 1597507) (lf 125358956118106) (lf 1597507) (lf 1597507)) (node (lf 127558718357668) (lf 6936651393026784149524) (lf 127558718357668) (lf 127558718357668)) (node (lf 3260753) (lf 882802289357127728) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384583) (lf 98965106622492) (lf 972886377472131142) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 1144008871808499756) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 9298167937122211463254) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735087) (lf 7305658333195195957270) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 1089620) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 1026919679140855860) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12617996332616565440534) (lf 693631314737446924) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980476124) (lf 990876586591518746) (lf 16980476124) (lf 16980476124))) (node (node (lf 120409073868947) (lf 1026938371710943318) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 9298140900131284402234) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553297944780) (lf 6936651389728249266190) (lf 138553297944780) (lf 138553297944780)) (node (lf 3391789) (lf 8117423166527531106340) (lf 3391789) (lf 3391789))) (node (node (lf 125906229436579) (lf 981896874993221660) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713432342723) (lf 139653278580836) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243881) (lf 6789122476433113088020) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359067) (lf 846777890384609336) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1812062219) (lf 927836090298646572) (lf 1812062219) (lf 1812062219)) (node (lf 103915460010125) (lf 112161863598126) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 972854491970469900) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129454063665) (lf 846759198686937110) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 983045) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286629) (lf 139650191573046) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622509721) (lf 6789194529629104635916) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523751521) (lf 792721500716531744) (lf 8523751521) (lf 8523751521))) (node (node (lf 51129505521677) (lf 1080987064797626464) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860085) (lf 131955086458956) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 6789194530728616263694) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 8117396146029278461990) (lf 3506485) (lf 3506485))) (node (node (lf 6715398561535624495238) (lf 138546787287068) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023109831) (lf 112158239785036) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992018976014504) (lf 8117315071340380995604) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3359079) (lf 891813886658396216) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204363) (lf 3539315) (lf 8117459208518689669180) (lf 1204363)) (node (lf 11879653541) (lf 6862972516317008347180) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 9371909873022863589454) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 8117414150532183326740) (lf 8389533805) (lf 8389533805))) (node (node (lf 918828891447050372) (lf 1144009971790233646) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155303) (lf 1144009971320422446) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434513) (lf 118753900347480) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131093) (lf 720660609083113498) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410071) (lf 112159246712908) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 12482936890) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698496154) (lf 8117414146134136815628) (lf 14698496154) (lf 14698496154)) (node (lf 3162383) (lf 7969849211738563002400) (lf 3162383) (lf 3162383))) (node (node (lf 855771900466610318) (lf 100061195714588) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 69823216672815) (lf 983124) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 846754801579950094) (lf 843875) (lf 843875)) (node (lf 3195205) (lf 828759094768107568) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3506557) (lf 990896377935134782) (lf 188423)) (node (lf 12550774955) (lf 117659287601196) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 1144037459110920276) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 1044916484390387732) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 927841587856785462) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 126455917625396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 666609716973174796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121032761) (lf 846761397710192666) (lf 8121032761) (lf 8121032761))) (node (node (lf 14563942553) (lf 1144027563976278094) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289750364184) (lf 8855364999165921312826) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725987057693) (lf 8117540246923703418892) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522845) (lf 7231916400593078714404) (lf 3522845) (lf 3522845))) (node (node (lf 11476967587) (lf 13825064988) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 138553095848026) (lf 13624713411) (lf 13624713411)) (node (lf 13208364209916567371814) (lf 6125012668180596998164) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3424597) (lf 891809488611885104) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384581) (lf 1105948) (lf 118753564754000) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 98967723868206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 9371954915616207143002) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 792716003158392854) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 14630469637) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 8855274924974350483510) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430036119) (lf 6936696424625011425292) (lf 14430036119) (lf 14430036119)) (node (lf 139104060407996) (lf 990876586725834778) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 33537319477275) (lf 1080981567373705302) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124557991190806554) (lf 9371972912422530613306) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701915) (lf 8117261024846317568014) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522861) (lf 990882084149657636) (lf 3522861) (lf 3522861))) (node (node (lf 6641602578041397330052) (lf 1144026463994478620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 139653412798566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 7969714097152671875092) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490139) (lf 8560136028093227171896) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624254603) (lf 94566926450732) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 119858445107246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 87967574769696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124990184) (lf 8117423158830949711894) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 98966248267908) (lf 16912449541) (lf 98966248267908) (lf 98966248267908)) (node (lf 64324987297813) (lf 9298086854736732602422) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311374549144) (lf 7305703363693911605260) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121098337) (lf 8560081971703559094304) (lf 8121098337) (lf 8121098337))) (node (node (lf 51131384569877) (lf 1144039658738401380) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 13825114190) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338129) (lf 7305703364793423233038) (lf 6510338129) (lf 6510338129)) (node (lf 3424567) (lf 8117414160427787976742) (lf 3424567) (lf 3424567))) (node (node (lf 8486322024707295297670) (lf 1135024762163740700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 9371909871923351961676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 7305703368091958116372) (lf 892971) (lf 892971)) (node (lf 3506535) (lf 972878680488017976) (lf 3506535) (lf 3506535)))))) (node (node (node (node (node (lf 548875) (lf 3457387) (lf 990893079400251448) (lf 548875)) (node (lf 7046766631) (lf 1144034160575987740) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1144026463994839116) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 6936804515414115024916) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 927837189810274350) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 138550143057966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813011087502) (lf 972878681226281016) (lf 113813011087502) (lf 113813011087502)) (node (lf 132506990739632) (lf 82469680971798) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10256777044238889312262) (lf 17046741118) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916265447573) (lf 1144014369366638646) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232909905947) (lf 8560081960708442816524) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 7969822190140798730272) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736230924) (lf 1144046255673950320) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021045) (lf 126457662455886) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 8560081961807954444302) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359035) (lf 882796792738512934) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3449251) (lf 8117540273311982485564) (lf 1597603)) (node (lf 15637881001) (lf 6863008545114027376684) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 9298167932724164952142) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 855765299369590804) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745239183) (lf 927840488345157684) (lf 11745239183) (lf 11745239183)) (node (lf 131404458745999) (lf 7527109350565335220276) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461164236816) (lf 8117206980551277395980) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852564565) (lf 792718202181648410) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825475609) (lf 981897977390645326) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091751) (lf 126456320278586) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332555816989) (lf 8117423153333391573004) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162391) (lf 891800692518862880) (lf 3162391) (lf 3162391))) (node (node (lf 104463940632718) (lf 1035927976698888220) (lf 104463940632718) (lf 104463940632718)) (node (lf 12819325103) (lf 125358687682646) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 8117459183229922230286) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457357) (lf 846773493277622320) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 3441023) (lf 1044942872669454404) (lf 1368199)) (node (lf 12550758563) (lf 131952938975276) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 1135039055815114836) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523751535) (lf 7010456384819777716246) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956877) (lf 12483338298) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526761) (lf 7896134304032744914996) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775720983) (lf 6125012663782550487052) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 7969849208440028119066) (lf 1040507) (lf 1040507))) (node (node (lf 50029725442059) (lf 131950455947348) (lf 50029725442059) (lf 50029725442059)) (node (lf 101717107974297) (lf 1008908577555513402) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709890977997) (lf 6789068429939049660430) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326241) (lf 6936804524210208047140) (lf 3326241) (lf 3326241))) (node (node (lf 55528357404707) (lf 15301640220) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505150531) (lf 15033368672) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638257863) (lf 7305604288900155785236) (lf 15638257863) (lf 15638257863)) (node (lf 3408215) (lf 972874282844225584) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384601) (lf 125353251864604) (lf 990910671586295896) (lf 1384601)) (node (lf 95119232770189) (lf 819750797746552878) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1144037459111116896) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718383) (lf 828744800177422358) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004465171) (lf 15033491552) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 117659958689846) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882133) (lf 8117288045344570212364) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544365527102) (lf 6936723457217891975200) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 33537051025421) (lf 1026940570734198874) (lf 33537051025421) (lf 33537051025421)) (node (lf 104466222637210) (lf 113263388508236) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825364451415) (lf 720654011073822734) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 7305703377987562766374) (lf 3211569) (lf 3211569))) (node (node (lf 30239724216359) (lf 1135020364117164060) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687948871) (lf 17046683768) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388489) (lf 7010501419716539875348) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342687) (lf 855785090578890808) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 855787288662622268) (lf 1204357)) (node (lf 3825606697) (lf 125352379449372) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 113257751412814) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 7969822183543728963604) (lf 1941675) (lf 1941675))) (node (node (lf 80999653353768227677749252) (lf 963865986829303854) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 927837188803641390) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071970524325265550) (lf 101161714303032) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1007667) (lf 6125039693076896153626) (lf 1007667) (lf 1007667))) (node (node (lf 12282159251) (lf 112159112200268) (lf 12282159251) (lf 12282159251)) (node (lf 103366442524836) (lf 9298167919530025418806) (lf 103366442524836) (lf 103366442524836)) (node (lf 104576584816600607743361050) (lf 828739302619283468) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 7305757417884556427296) (lf 3178761) (lf 3178761))) (node (node (lf 10805764239) (lf 927837185984806940) (lf 10805764239) (lf 10805764239)) (node (lf 138551150198964) (lf 139651802185806) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510223393) (lf 7969822180245194080270) (lf 6510223393) (lf 6510223393)) (node (lf 3506491) (lf 990883183795601446) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 3187075) (lf 882809986878046270) (lf 303109)) (node (lf 3959791659) (lf 9371765739143089799212) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 1144027563506466894) (lf 6107521035) (lf 6107521035)) (node (lf 16175177957) (lf 8560172037099036901396) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 1008905281503756340) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 112162266251316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5704933395) (lf 6124985642184786214924) (lf 5704933395) (lf 5704933395)) (node (lf 2089175) (lf 7010591495007622332442) (lf 2089175) (lf 2089175))) (node (node (lf 10805780631) (lf 1035941173053407310) (lf 10805780631) (lf 10805780631)) (node (lf 855785096552431766) (lf 139650460008506) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 68725718605901) (lf 8117450174931155845132) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293463) (lf 87967239110688) (lf 3293463) (lf 3293463))) (node (node (lf 1297089471455625232) (lf 918836583665713180) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325175) (lf 138552827412566) (lf 17114325175) (lf 17114325175)) (node (lf 129757943210180) (lf 5903633724897170210836) (lf 129757943210180) (lf 129757943210180)) (node (lf 3457359) (lf 8117423173124600873008) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760605869320014184452) (lf 95666437472284) (lf 108857960038470) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 963864884029325356) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458639373) (lf 8265123247394833252438) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 7969714098252183502870) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 13691297868) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849681) (lf 98964100251700) (lf 132503030849681) (lf 132503030849681)) (node (lf 12617996333166656897094) (lf 7010456379322219577356) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 8389500989) (lf 7969876230037792391194) (lf 8389500989) (lf 8389500989))) (node (node (lf 12550627467) (lf 139647037456468) (lf 12550627467) (lf 12550627467)) (node (lf 101716906541208) (lf 8855401027962940342330) (lf 101716906541208) (lf 101716906541208)) (node (lf 123160135155916) (lf 8117234003248553295886) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227943) (lf 8117396144929766834212) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414894044227608580) (lf 16912449564) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042086981) (lf 131956697071716) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 6051252713483388846100) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178841) (lf 7010609525898806263864) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1006739467) (lf 11543814188) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 837765193840148526) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1144052852273938552) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 8560117995003019984918) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83417800140907063963435012) (lf 15436144742) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840787) (lf 131953610063926) (lf 3959840787) (lf 3959840787)) (node (lf 103971162662587912732344344) (lf 8117306059743079727116) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523849825) (lf 6936768493214165762080) (lf 8523849825) (lf 8523849825))) (node (node (lf 33537319477269) (lf 119855693889626) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 123158993305676) (lf 1548349) (lf 1548349)) (node (lf 12913288357932669026390) (lf 7305658328797149446158) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3375413) (lf 8560081975002093977638) (lf 3375413) (lf 3375413))) (node (node (lf 100617059360931) (lf 126450682986524) (lf 100617059360931) (lf 100617059360931)) (node (lf 127007486189767) (lf 963882476215369804) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855486620552901755048) (lf 6789149498030877360148) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424613) (lf 8117450199120411656248) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 882808887366418492) (lf 1204359)) (node (lf 11879653543) (lf 131949449314332) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 8265105228598277226574) (lf 14564270279) (lf 14564270279)) (node (lf 130857723052202) (lf 7010609506107596963860) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 112711552868493) (lf 1080959577006932014) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 8855473078959908634670) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523155985) (lf 104460249186366) (lf 44535523155985) (lf 44535523155985)) (node (lf 13651140117477859147826) (lf 7010483408616565243930) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 1253401) (lf 1080976069681348684) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 9372080996614564446262) (lf 1499191) (lf 1499191)) (node (lf 14765744282) (lf 7010609501709550452748) (lf 14765744282) (lf 14765744282)) (node (lf 3293449) (lf 846764697184600096) (lf 3293449) (lf 3293449))) (node (node (lf 12819062935) (lf 12214255644) (lf 12819062935) (lf 12819062935)) (node (lf 34638576148527) (lf 15301640276) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101296800) (lf 7305757407988951777294) (lf 15101296800) (lf 15101296800)) (node (lf 3350935) (lf 828759093828583472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3416479) (lf 104459913527358) (lf 1351813)) (node (lf 3959775243) (lf 112161729380396) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 1135026961187029076) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 8560181044298291658772) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 12214255621) (lf 3288473615) (lf 3288473615)) (node (lf 26941189365801) (lf 119858847760436) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 7010429357724455305228) (lf 48933972254741) (lf 48933972254741)) (node (lf 1761463) (lf 8117396139432208695322) (lf 1761463) (lf 1761463))) (node (node (lf 12416393365) (lf 113258758340686) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136281) (lf 927843783457488954) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 990868890010124300) (lf 53332555767837) (lf 53332555767837)) (node (lf 3440925) (lf 990879885260718112) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 1080966172666970140) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 126458467762266) (lf 4765294659) (lf 4765294659)) (node (lf 129757741613220) (lf 7010438369321756573716) (lf 129757741613220) (lf 129757741613220)) (node (lf 3342673) (lf 8117450194722365145136) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646727) (lf 229381) (lf 990900775981645894) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 963864886311043116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 9371954913417183887446) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 8117315072439892623382) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 1106004) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328744) (lf 1144013269855305780) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564384967) (lf 6125039685380314759180) (lf 14564384967) (lf 14564384967)) (node (lf 16980476092) (lf 84668704227354) (lf 16980476092) (lf 16980476092))) (node (node (lf 981886983751221386) (lf 1035945570965700694) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550665754) (lf 9371927876426256826426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553499295948) (lf 8117243010447808053262) (lf 138553499295948) (lf 138553499295948)) (node (lf 3440941) (lf 855774095462613028) (lf 3440941) (lf 3440941))) (node (node (lf 99517413531813) (lf 1080976068271767580) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 131956831289446) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 6936696429023057936404) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391835) (lf 7969840217733447778360) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597722763) (lf 963864887183458348) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 113261375242286) (lf 130304812884133) (lf 130304812884133)) (node (lf 43435743043599) (lf 76972458491916) (lf 43435743043599) (lf 43435743043599)) (node (lf 7583965233) (lf 7969840199041750106134) (lf 7583965233) (lf 7583965233))) (node (node (lf 83572884127876) (lf 1089656) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538930286613) (lf 927841584434233398) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159866687688) (lf 6936768482219049484300) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389599345) (lf 7969786161343779700768) (lf 8389599345) (lf 8389599345))) (node (node (lf 51131384602653) (lf 1144037459580928096) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064438813) (lf 13691191372) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338141) (lf 6936768483318561112078) (lf 6510338141) (lf 6510338141)) (node (lf 3522869) (lf 8560118003799113007142) (lf 3522869) (lf 3522869))) (node (node (lf 8486285992611741450374) (lf 981902372551442460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 1135019264605585484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 6789194534027151147028) (lf 893027) (lf 893027)) (node (lf 3408231) (lf 7969885253729721565240) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 891816086621175868) (lf 1335435)) (node (lf 12416524453) (lf 95669054717996) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 8265123242996786741326) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 846758100114833428) (lf 7584194637) (lf 7584194637))) (node (node (lf 918828891648401540) (lf 12080685108) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 9372080992216517935150) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 118755510960216) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131061) (lf 8117306067439661121562) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893719) (lf 1144026464464650316) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 117660227125306) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 846753702068322316) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 8117423164328507850784) (lf 3211535) (lf 3211535))) (node (node (lf 87971266216078) (lf 963870381587218460) (lf 87971266216078) (lf 87971266216078)) (node (lf 1432179320012849198) (lf 16912449620) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 811075) (lf 7305766415188206534670) (lf 811075) (lf 811075)) (node (lf 3260741) (lf 8560118009296671146032) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 3539325) (lf 8560280146579838173246) (lf 319495)) (node (lf 11611234443) (lf 119858310889516) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 125352379449428) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 8117540251321749930004) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 963870384875814966) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126824) (lf 131953475846196) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 102762974726246480931749908) (lf 7969669056758351577100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8120901689) (lf 7969840201240773361690) (lf 8120901689) (lf 8120901689))) (node (node (lf 14564139161) (lf 117656670355540) (lf 14564139161) (lf 14564139161)) (node (lf 94300641405253634983526424) (lf 927843785873408058) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725718556749) (lf 972854491634925580) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178785) (lf 7305703376888051138596) (lf 3178785) (lf 3178785))) (node (node (lf 11476983971) (lf 688156) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 139652607492186) (lf 13624729795) (lf 13624729795)) (node (lf 13208337187768711561254) (lf 6493947549655459119124) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3473749) (lf 891809489551409200) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1646725) (lf 112159112134684) (lf 1044953867785797712) (lf 1646725)) (node (lf 97318390292645) (lf 100067235512366) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 8855464095949909688410) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 8117360108436166410262) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 14630821978) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 837769594302578742) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 118761685827734) (lf 7010483400919983849484) (lf 118761685827734) (lf 118761685827734)) (node (lf 2089087) (lf 8560280126788628873242) (lf 2089087) (lf 2089087))) (node (node (lf 51129505521691) (lf 117656670634070) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559979) (lf 9298239979323086733370) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001999) (lf 6493974567954688507918) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359023) (lf 990882084283973668) (lf 3359023) (lf 3359023))) (node (node (lf 8412490009117514285188) (lf 113255335444508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 16107110512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404901) (lf 8117288049742616723476) (lf 132506789404901) (lf 132506789404901)) (node (lf 3539291) (lf 7231979461982978293816) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10403045515) (lf 1144008872278605868) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 123156980039726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 846773493613166640) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919587504) (lf 8117450180428713984022) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 9371873831031705026614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008925627905540248) (lf 792710505600253964) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162371) (lf 6936804522011184791584) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569869) (lf 1080990363332509798) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 117661569302606) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332689952801) (lf 792711605111881742) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 846767995719483430) (lf 3522871) (lf 3522871))) (node (node (lf 1384489) (lf 1144031961552699420) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 8855419052257054507084) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 792714903646765076) (lf 909387) (lf 909387)) (node (lf 3539303) (lf 990893079265935416) (lf 3539303) (lf 3539303)))))))
set_option maxRecDepth 524288 in
private def p31066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1662600cc010ac6158460d4c01984e15ac62a4a998caa193454c4bf79a4e38940b68f1e93eb04f40da49db93ea276c5fb852d180146460ac816d19a5463e32e90378862122a819cbdb07ce2eba71ace3502e205d465e4e359c8605b46a04d5199be37640bd8f1e986f38ec6a884731c6928166d2903708e640ca4fac9f50a8214c461b49f593ea14a4502518d9c563b440b08d2e8f0f167432881eb0b791c3638687868eb320443ac518b806600e42365189806a00dc18a507d9d22374c0b08cd89d1f19742464dd1846641f266bce8f19ae05846e8518784c2185a8c2c65d0d05460e32c867ea30312c42b3850a8f5f20443d7517fa2fa33740b08e94a2fb05640b68ccca2f7196433e51798d9608cc1cb8354a2ef0bfc3f8c7f110221dca8bac033006e0b2c11c82808fdf095c3f788270ead45ce30986828ec71d8c3c650a7a14e1a5a3afc8430ebd3dce02c805d05a93ce601b80391e723ddc2d18f728ff31fe441387aca2e320443f8516f8c9a16ea8b6c5550b2d45ae0d787b5101a1d12389c81f0e26013a8b4c4a5228f451c0274711809e1c440e6516789b206923e7c7cf0e4f20bc393516587ce2dca8acc7fb0fb5315e3a181ae902b20dc40a8696985306b48ac872a8e4b20c43924c1d81ae040a60bcc170ab2156c2ae8c1c982f305c614856518ad305e2b38569182d307e60f856b189d458e629855f184945862b085631829457e3c18768a2bb2fa41cd8a868efb209c3be515b8d52205e41388170d2d1f4640f87d08e3b20bc38e5159903e1d0a8a2d159228a31428acc5670ad6308a8abcb2d07322bca8aac7fb0f19454e1cb8b16a1db133c87685ba8e3720c438d5151827a0344036514f87320e6c534514d8f7212f2388c7490e21452e83f877a8e2b013c38a87d2a28f451c3895149894e1f448a3c81f0f651d2e40f874a92fb25ec4be806c8fbb159c258850b0fba1fa43c7884b06b2180437351458ad2306a8a1c2cb2283197c157513f86b244ec288513d8412073289dc7910f321f7a3e4c8270f9142c636581490a6242c289cc7990f211fee40887faa1d31824874878ca1cb1b2c1cc90e4a26f426441951358962156428450ef8b3a43ba899c3e70b7544c631886d6a01f14ec316808d201d44be0af81711b8944b6111834ea25702341e78454a25310c42315127883a01b228dc51b06d544963a291238e2a013a28dc6150a351e0e40f87828f0b1f943c244d189621342890c3a90dd1447e085806c8e1b1c343a9511d8c6619f288dc65f0d05201e4038608a23318d421d9104906b152436c47058e0a20d288bc2430c2d4456056848aa227090c1d483648fab210c3ea51118cba19f2887c65b0dd1443632e90c889f70e941b344f789ee01a427d510b81520b5216dc22505a90b5e16d806305ad44261d586e8a20f054c28e51058cba185a21ec43d087200a2881c3f5090917062ce85c0a20310c43c448018e1a200430448038c120a5440188370ec143fe36886091066210c40050fd8f521fa43ad470b8e161f723ebc8370fad05560438155087e00a287dc437086600a284bd0970fad43e687988468f4f20443d350f78a9a421287ac621092a108c04684528f1319048644709895614a42844477815a090c1d382ae852f16743c4878d0e0a1c243b087f7100e0a5c2e084770c1143ce41387f8a1e308ac15d829486970d2c30450ef87ce1702876c7fb10221f2a86bc6e721ae0a52875c6090fb643a64088806a1cf0e941b25091a1221b9a872c2e906a9438e11982e906b9438625484cea1bf142422990dd8faa210c3d150db8cee19c47e650d98faa210c419476390221d8a86bc7631022212286ac04703ea198c85c4715901a1c52869c3bb07f1434606881b4813300cc1378098a19f1c944188740848b197c04f80990c6601f41228616a183172420c90c0a19b06ec0ef50cb882a118a864c23d0c2d431e33084310c2d430602390c0a18b011c10c806c81eb037c07a50c3841e0cea3b3c767057943060fc802707f542fe024841900d93cc633986771e6142f685d809b0c8209fa85dc03301311a3e349868f0c1216f440188370fed1d9e3b3874990621d2285cc215008e06ec0fc429d853a42de023821703f542d636290b30a1a0d5c3ea868d0e1a20cc36850b38d8a1e1c3c7870d0e1620cc3ee850b0a1a1a2c2fd86d0a11f1b2c2138149211e1c343c387d521630d6c34a850ea11f1ccc3d1908f030542be0e5837d0e0d42b631b86d6a15742a436888330e1a1e1c40983550c0a1a5a854c5f70bfa1a5c1aa90a7902e209c3c550a581ba03ea383c541079e1a9c046859b0b521fbc38387570f4a428e12d860708a9428625484e3099d427e334848ea13b05340a88028a13741d428e843f07f142664218786a12f1c1442250958226069a849c0ad034d403e249842308a540368068d170892403a12dc62d04b542468408358a0f7166c354862720f5423e2c78452a11b1f5425583cf0e1a1ee425d508b83420a840cf508983860ad412b5087886a146a842c63d0db5420e21d8514a103211483fc8370f11096e046825aa0fb0b8c1aa507b839616a283cc41d0be541de38e882f0f6141d621d851ca0e71824422834b906e200a1a4c34b00ce0d22838c2e906b521064218840a0df157c21183e708f517b6030806705bd17ae2f5806b0bd9) (ReplayFast.packedGroup 6 0x448a910c6a3244149961c191bd8d4646f2919c6252465498e03082dc87470e8c121836ca4c3109c22a525f81da12fa92ec7d50e65496e2cd90bca4b318fc1c486d6a4af076c18952558c260db2929c387157d494631f86d6a49f1bcc5ef524d8b161142925c6eb17bd49260e19247878616da922c06101ed41be32a906ea487072c35485a6a4830b8440b523f8c0e0d72905d20b0dad48f62fe86d0a47708e4141523984720aba91bc2390c2d0bfe0e582fea46b12ac2855233879e16a2918c1db062948be215865708fd48b637c8bdea45710f430b5209a4121ba2914c4312155489e2e58786a44b1eec3e34a978caa2a5a911c1490fb9478635291e0a44318a4368521f89ce12ea90ec629237d486e0ed85b08947104425152198b3a205a85ec6572179485e124836897db10ac2138beca42b1e6c4195125a24a06aa909c06b00ce1402908c60523b1483e1748356a41b08640fd520b8c1e0d92904c61306c9481e09d834ca40b132482b520384ee185a8efc4a923bd48060ed863b0b6d47fe0308500a3fb08bc1ac51478cd2185a251d147094547ee11e8364a3f301ec85d51f783a209fa89ec435227947d62a38596a3e71cec0c151f18d56205a8f7d1710b4947b6385850aa3d7189427186a7095214d41e784bb08a247a63d387bea3cf1a6c25884e723a947962a691b6a3c70dbc36b51e187021b428efc4e7099d477631b86d490431f1441051db84860aca8ecc70b1011475e31b85aea3ab0f3c87851d38e0a208a87fc42321fd474601283f8a39f0abc158824103f1473626787c90fb117ee2fd86d0a397090c1b251c98b9e1b0a387c70f0eda0b0a8e3c5cf21bf189486f500b8d7e1aec805506ba0d64012878c52921e21c228e2c54d0b2d470e0ed830ea38321143eb8708a37f436436851bd8c561b428ddc10523731c9c38151b78c7a1b528dac5492367145430686d4a36310c424251af8a46109c40751ad8cce1ba28d5c5a5235312ec3e087f2a347153c36a51a18c7a466e2a586d4904f124c4135181846646028c8c43b0a9214528c0c37b0da244dc1ac517d8f5e1f6a8b7c63d0dad41ae35e906aa27f12c429784270a1144f62a38514a1ff1b14119837b21fd078e10e81e2a26b12ac881c42b0a1143c625d90ed8f7a1f62871c76d0589437e1e785a4a1af188c36847ad8f5a1f2426750bd8456201a243c611090d42c61dd83fa8e13109c38442978cae0a5a855c6612205423e298908ea15301048d1509b80824682838c6cb227d41be36390d69ba31b2486f4c1d8d8a42aa421c59d21d920de21390b08fbb1b2c3ee424580660912418c033217917e62fc90a8905f012484d47078c5a1c1a413c64f20dd20962ce919a903f05c48c8481d82de45f240dc6cb1ba1206601e8c1c902716748b748118d8e4602407c6c922692036017913c9017192c87847f5872e438a384c6c90e1103f601980fc8b7f16742df43598d960d622d2c59b0b4903be01680ee8b7716742dd41cd805e07321e9c03107a50f4601883d0812700ac049408f8056023a048c02b0121041601e8104820700f40814109807a0422083c03d020d040601e810081e300b407840a38076028a052c03b014907b601f81ec839f00bc0e747ed8d9641c21f4c04107d116f62ce85bc8eab20dc3aa4735906e1cd23ddc8370f751fa641b87ec8f37210c3cd47c590861fd23dac8430f891de642187788f3f20343cf4751901a1d423b5c80d0ed51c8e40687228f4320343da4799901a1e82005c81f00151d3e40f874e8e57207c395477f8f321dfa3bbc7990eed1d763cc875c8e7b1e6439e47cd8fd21f323e0c7e90f811ea63f487a88e771fa439d48079022201a3f3c811101d0ee641383b88fcb209c4124771904e1dc23dec8270f791e5e3cb87e68f6f1e5c3db47958fca1e523b6c7e50ed91d363f2874c8e0320c4380479d90621e7237fc82f0dfd1f8641787e08d2f207434b480990361a5a402c8190d2d1e6e40986968c13202c30447199012182238bc8050c110ee63cd83b8809f1c64027470f8e2e013a381c70f009d002e381800a8e031c040055091873619543638149046642423c8c7910f32213437343558d960d521aec6cb06b90d5e365835686b71b2c1ad46d18d8a1b42373c6c70dcd1436364850c8a231b2428845098d921422285c6c90a15143e364850e8b4f166c2d345a98b3616a2857c62d215d465e0249196984f18d461351a78c6646128c5c6332315450e11c9142a243199c89050d5842a435204cc0cf0131434e02490d288ef19a423b50cd842a4332860c21b218103d601a80f483eb011c0fa41f7808e07da0fcc04703f107f602381fc87f701241fd43f980920fe21fbc04907ed0ff602483fc83f7011c0fd41df806e077a842c54b21090276019809c813700cc04d40fb806a03ea07bc03501ed02be02180aea14b00d48524115808a045204fc033013d03e601a80f8a34b00d407e41dd806e07720f1c03703c5078601b81e087b700e41ed43d980720f621efc03907bd0f7601c83dc87c300e41f051958d8a46528c9c6c5232545d631a91748dff1bfc00551a3818a468620191688107020c30b519f97c22a1c15d8a4aa33b009400e8442a33719342de5199a1720a028cbc3bf07f1465636486cb16a9464e36486c718c5315602484de984f0b4c8c24c1b8326)) (q (ReplayFast.packedGroup 6 0x4129e1c03d023e1c4a041c5af03bd020606580af0102020a9e0c5c907f14efe306848aa53b107494e53bd842604ac38953bb8c6a1a029dcc0cf275141de83b84a0891f184c30a848ea76f01e438f90bb0f12055a98ec60b0c2609fa3b5c76b0e89021604380850c2d452e32e84310c66185a192c2e9064a452c1aa43d1a63a0f429dac6070c021ebc3fd847b0ce216ea90ac42308a10ac68f082e124290aa6158861305511b7631b86dca7670d949d8c60f0db94e9e9d38462a75f074c0e053ad86e60d5a9d5c0cd275301e485d423f8c66089489384628113025411f8088a0ab36ac82e847320a94e9e32090bb08c9210e1f385cf10854e9689187d309e14e8e03593a180ce13f29cfc0ad090d4e7631785b0a7374dfc0805399816633da9cbc06700c606d2133c2670c2d4e56018840922454e4e20b806ca723448c3a281aca3a7474c361428789864cea13ec27d0c1e0a1a9c7c13d13b54e3631a86828b8b17140fb865f0be54e2e2d685f0a63b4c742775389a0ee12929c3c13f06994e1620e83dca19f10641fd41ab819a026a077c0ef219e06aa9c1c0cd21754e061dd841507b130a608d8c2902054dfe3c2872e812302cc224847501214df603780b301494dee03b80c701354de61d3934ea6ef088485f53758cca1ba29b9c227069d4dc606f9360a6df003c00b806ca6db003400a806ca55b1c6c956536b88ba0f629b4c07b00fa185a9b3c0c30172358298dc2152635215631a885493db031c85d49db80660334036404d87160132297c62f2221120e4ed84830a5e150c29f89d48a5f120c4f6854517e1120e299852b0a5e274a240c4810906185a9b2c4c902054d5e01383f303ed0976102935684ab09542fe825ca6c701a407c5267805e047c01e841324cd4d8609c80f698af089c10f85b080031e64891800107d10a6e0608c568103020414d80ae903b2074654815d19694d7e13f8285019e026a9add35b16454d76021805105660b729adc39915d54d6608c80d702014d5e18c833aa6ab17445e6408f806e00cc1424071817601c40475353825a037407b528b82922caa388c34925160d320dbc1b70e2130de0768c36a55b1c949565351a67a03da9a7c077015d4d363968102a69704d48d2534986ae060439d878ea68f040c3e784eea68b037c07d53438b9a2f62505c5d10bae282a9a0cab315760f3c557533f8e3a028a99ec01d01354cee08d81028f3f1e7c39653398a4e2e4a99bc41f0be1284650885cf14194cd6054848aa667181c28741e184420782998d0ed097946ae31283cf2355285e2ac84b10a152156169868290a3214c42a806c909f213c428806c941f283c50b85cd14254cbe09b91a498af1c4c62b532d85961a0a60fc6df182e307a995c2cb0cfd109631283c7084a1152854c47321511c5638a84eea653182c30782aea64f18ec2d753258266136408a532382661364990c41709f94c7e1dd83dca63b1e7c3e948eb8876122a450c21903f121c64508871039623aa98dc1bb03b94c6606790ba9ec70a4c7b150218962408298bc24706c94c5609a80f8a62716dc11085aea62318e41eb85b6a61f1904142530d827203d2968c69b25a14c2e0678466a613011402181a6a60f4c041b55305886a151c28c530386da4c0630a851ca5ff03444fa52fd8962144290ec631227f0e1c36b4687a27e14bc90e46858d0e182c34252fb8b3a44ca97cc67108f54bde95b806513e94bd688381530c2a0db2979c4350a394bc60a99074a5df10ec24252ed843a0b528bdc5df22f54bae0d884f50b314ba635d84baa5cf20043a952e5900e2012971c1b30b314b868b887daa5bf1ea43f952dd883a0f8296dc2e10f354b663d7847aa5af08bc1aa52d5837607d2969c315061e04dc07b52d18bae169290dc63b24351ffe3c381eb0ffe1dfc19252cf875e0452966c4310cd24ae2965c4b701e3035c078446d8c161844233446588da183423252c988c2116c30b52c7826a03da962c72702011c0e01580bf0e05170e2e1848307f14b0e307861508d1123631785f0890f121c24652c180ce13fa931c06724c54afe080800903d94af609d81b4a57710641fe4a578cce0ec43744a518c1618442344a4f94a213b42758a4e94a329442718a56a573190491b52b7827a13fa95ac0cd13e94ace03582dca563183430a827e809b18fc36e404b80960134360833ea55f1fec40252ad81de000c04752ab81be03da954c4d709f91f8e39187e28e3f01e404d409180de0294048871b0e3d4a9e5bd853917d14a9637586f317914a8e37c8be8a5432e2c5c186f3171d4a7e10f81dea24f00e4893529d8b5a0f8294dc0ad07652b3e35386a90d362b3a810c4eb0ab2133a789d029204215fc7895299a14e206a94bc2e918394a5606d8100a527080c1008f40a52302dc05a8ef4a51f01d40524d5f818602e46af528d805a00c40178de8a51704dc18a4329865204c41a64ad7a5162b5c3558c4aa5171a7434f8ad0a5131e5c39850b1882a42c2943c1b703994a161bb8992a5074a0c1b8837313154a0e518837d13594a0615080cb05a949fe1c0898aa4fb1bbc5f0527b8272469293cc23d06d10b960468186838b0b940e28302a4ef138c07684a9097949d6066809ea4e703bc938c7250e5149be0e1825aa4db1954373526b870e1b5c307836aa4d303b41805267841a) (ReplayFast.packedGroup 6 0x4f72a75d34f033d53a610b82d4a9cf16742159490a9cb199c88b52b380ca4acaa71c63d227d322664492daa9c3052483854b9a9720db2a6fc3ab25e95376a5a8814a9b7177c34054d98c66517290fc3c3243d535e2188466a4e7035c08c9272a9ab46e408154d382f23312a68ce012579533e4fa813d00ca1402a66c38923f5532ea339484a98f1484a6352378c7e48da1f0c41b07c1532631b85b6a8d712aca3552d1807200dc2db47b78f6e517a8d4c69d079e46a496854c78ab644d2835c4ab20d551a6254946893bb14fc2a189dca98b1e9c22854c38b3a193c2158806a11318bc34090890b615306136830ca97f4da404e54b385d21a8ca5954bd88264e92a5dc153260952e611e8392a8b7516c1ad54b78d461b142549218a96b18143498354a96712a460e54b18a5648d2a10c52b284152be2088712a95b058467354ab8b96437aa54c153280d502e1d3940aa94f159489a54a58846201a87fc6290cae43faa51c657100d52860a49462a91b42643ea84ab029252323a8c615050107b60f687510e59518e2559462837706ec0fb549f8c8a17442de5273a4e604023a3c7970e8d527621d8518a42b125490a549b88764452069c4751aed029e05380d2a91f189c2d2511f83460684053911ea5bf4b7ca4754998976525e3e08808a92b16743278806a92744ec1ac54918c9e2002a47c52924c15236287860706b1522e254921ea91319a421d8616a5a30f3c968548780f2055aa42c1492881520e00e80f69a1f19a42424d0d9a1e111c686525da88249740c254819f4a50cc68e547f8f2a1cba9e6d3cd288151f63ea850ea8f7056475b54798f1651de2878603102d51d62a08d02a8e73adc9a28e10a8e3076ca30802126bd51be255946d829251aea339440a8d3139c25e54678d961f643ef8817227218141ae546588360f62a20c5292881518e215850ea8a314a42139450a7df08ec9f753d784720ef432082392402076c9eb43bd8c7648041de946083e309040f881c0a8bf16dca2f85b0a8c3480490d945f883a0f62a2ec43108d1516e3498806a8b33ffc2248d12a8af0234316825880cf019c03082d4a8ab11d47d8545388461152a28d0eb2881513e3168806a89b088c16a544b826e4aaaa24c23d070a0daaa23c38523f5511621585109c03018c030834c88bf380475481611a05116622c845f0c2d510e2ce81eb278916a635383cf0b525106255943ca87f3adc784815b1a2550f6213850ea8774da404d543982de05cc6595437a6be01e41424e1589723852a13c529284d16a697085a8a86b10c488a43bd877a185aa19c0cf013d50c6305942f8c22118aa16c3bd07bd50ae111834ca85318f489454278d4e186c2eb84ab079e109c2d292e10a1d4ec69d8836aa84b3abc0b28e089aa35094a1381711aa11ede0ea802883bb50240ee83d889430e9c8e5404f809e1edc25045b58b6216d420a83bb0c720f626a8d42702ca3a425fbcbf71aa205c40ba8cb6a84f36fc0af8dd2a84b3be470081591d51508e7088eb702c2344a834c52d09ce41a27e0d0eb0a1d361e6c384791f8132369d4846899173234645879a9fef401473484cd1fed300e2a0852d18055086255850ea83f0a0c9bd9238a83b011402181a4a837106498945e18bc208742d8541989561884296808d092a3742a0bc3d926274c4c2f985aea82b13f4099813f065d0776a04806b083a07742d8541388ca11a401c90faa8231b242558814a81f0d34189540d80ce086407b8312a81702b40d154098b6e4c4c0ee5407874a0db2a02c2cb08ed500e319865d0862463c24289ed263e119a88ac6692229500612183a706d94ffe2138609100e44e43ed8836a7fb1c2c28653fb80f2027294fd3fb01be0c5494f8310a7f74b4c0ef8067043e03dc18851f7847647da9fcc0a9090d4fde0a99306a7eb0ad434246238c461a842d353f383a243ea0f9c1f303814fc621f85148e231c4418753ef83a207029f6c65d09154fae31a823d04fd4fa634d86a118914f9e312859b039608ac1be88010ea6096a9f2c5cf0f0d4f7611c86350c2d4f1e20c83f6a21b18d421d910ca77b1b1c32a82330736201c3c687db06ba1a5428752e7857608ac9738258a5af007c11d935e86e30b8c1b892d687a3102c1e8535d80aa4d72000c041000137462138dd0a2f718e48bd51d588264ef2614c0db185143c625590f0a0d71a9c8ea500ba01641aa9b2c2e927b9041608f81048b8b086c2e252cb823e4d92954c11f259549f637a927ca50b107c954527f86e24a121bfc37f24fd167e20d84fc8773167c1dc51338c9e44ca9e0c133278d4e2e110938aa76710649e04437870e4eca044c43701114de60639378a6d7106c9b5528784024a1a968c61b25a101c60ad80708b8710642e152fb8c9e4bea9f1c62f22f549962a19264a52302e49484d5f818a357a40cc11910311fd636587f481fb04d407e533f816e0b0c99f876493db01dc4f652d5842a4b529f0c13525554c7e20a931ea69f031c9a750d583764352869c41521a5433601b90cca7bf19a405682b2a7bb08bc1cc8354a7b705b470353d983b6480422e930ea7af4ae422c8280a4770b2c91d53d5829214329e9c38b0dad4f462b4850ca79f12c483853cda2760d6a9e5d0970dcd4f2610e81dca78f136c08a53c5902a1dec190538b883a4e2a082c4c901b6))) (q (q (ReplayFast.packedGroup 6 0x324c40b878b09a22712075c1c50c620dc45d98b2302862bac1278bcb07320ba434e84c3192e27148f191a116de44b4237843b20ea19742b681410fc2483c30b873f0f1a1e2c3c782290eb21dc439d87c30a820234a2b81850306030407581aea25b07141b88bb323422dbc591824f1796050c5758631138a239434891e3225a0ba434e8b8323321e343c587710f86471e365822f238d466631891e315d643949b291990466290432c932d14fd471e211944ea33318c48f18aeb07320ba41ab90e526ca050411482331482147453f91a122860b2c308937b23320aaa472c63111ca2382268d1e302862bac1cc82e90d961a74a5a93650f3629043b784d091cb478c0a18aeb05d21b2c34e859d24321e6c3c5876f11c9325e1278bcb06e22ecc8968b2302862bac1cc81c50dce27148f18c96a25b1954326865314fe2f0c5c180ad07ea10ec84f4c97908a41fc423877102862bac174869d11cb4d943e1ca4109a34f4c2684371849e2f2ca95824f17961f0c2b38ba50ad22e0c0e28b230956050c575869d0c620dc4470c6b317850dc61cc82e90d9648643c5837115724f4c36b8a4106de4d921b8c6cb05d248643c5859d06660dc49e28a4103ca07ac53f823927bd1f0e0e28b23049e12ac0a18aeb17960e64174869d0de22f143e184f7174a139ca90814913891f0e25586cb0c621ed45c18c972822205c42287d90dce1c243268b6f24522f0a3dac4ab0ca61b9c42287d729ba53cc1b7851f0db5134655c833324d110b634e91c6849f2c8c17686ad178616740a18aeb05d21b2c34e84a9100a1fec12742ed8d5e2e92129c21b03f5093e8878a57178a29fc0e4c1eb293d07165e481c50dd62f2a0e2cbc90dee443c5e24147849e094c403414385da2c8c1d282ed1646239447081c9138a14b4255951d062e1a74a668a410d6e13dc5d284e7248e2ae4076837d097a1ee43e187d50f6a1ddca5381c517061ac45e585671022142438484d1028e050c2168b6f0e021ca43788101178a045c08e91a7234a44b4707524785da2c8ca8e9133870e0d94307913e8f3f189c38c442f902e1c2c301850e879302140ab42ed85da072436489c515720d4e296951085db1adc5d284e703922714296814911ca238425586c92a3a0c5c34e879f0b361ac45e58567102253ec3ed87d916de1ef43e488170c7a12f425d84d105de0bb41e486d706de0e2c3ee8a4106a64d6431386b50e522f0c380864d085e201a3cfc9c50a5a05245d284ab062e2f0431b86b11796159c40887db0fb21d643de87c9097a12ec26884cf078610041db85b72402070c5208377045e096c9ac879f07a5426e1bb822f0c42516a28cc079035507260e486b106731bc45e541c98392546c5d983392a3a2f14591851910570e94a664519aa3a18c44e28a410a322ae485794f116dd146689f951c879710d428c4339aa3a1a745e289c50c620ce49e98ab901da0dcc8d08b6f0a820f3ca858a7f0736206c3c6878b22e21ef486f86bb09810ce6a8e8631138a1a745208377045e468436a8b6f0a3e0f3c35b8ba50952139c25d87bf060745c43ac90df28ae172c9fa42b9908a1b9a0e4d52906de547434e88e1178a27145d98bc10c620c0c5918389070e1adc5208ab9174a03b425484e70d622f2ca9391a123ba2dbc28f808d0c5a12f43df87c30f821e9c3ac87fb0e7a20ac0c28141074629fc115825b28ae070c0e482b90b6216dc2e585df07861b0c5e1845706721674899909b0b750c0ea8e8bc50c6227141b783510d622f2ca97851f07962ae41c680ed0606542c53f430385c61a741cd881b0f161ef43b8830106061afc0e1924709810f2e5e2951d0d622f2ca93952f0a962dbc28f8631138a0dbc34e86b707162e9427b8a410952139c11792492a6203aca9983caa493212442387590f7a349612d924909750f2e5b789c514820234117851f11ca23846928a7f07360d643c6878b0f1e1d643de873b04b6515c25d818304120f2c14d5533828254cc53f839b0dce15ac83a8b82aa672dbc52089c5011a349632f83ad2a0634943728d3eaa632dbc04684a9097a1efc3e187590ff61cf412d8185038605042d885cb0bbe2f0c83a859d22662e0aa97d1dd2a3954a6a948bc0a29b1a7425484e70f364532a96c7d90a1143b625e90ed0a110abe0568669222a1854157552b8de22f12974c3cf25d2437aa92c6c72a4954a6856951caa4f193435a8bc2aa4b167432692e4814302841595523856a1a0aa90c6cb1926519c40b85110f1648faa8ed51d1791547e32b842310015476375951b8d622f2aa51c42b29455446255869d05c605241b995110a1e181c30190a706b5546631785aeaa2f18d41405515a69e068a1ebc3d70781544e31a8282a9231674a48551185c61a74a87c7df0e1644e41ad86051011543630d8806aa1718fca84c65f2659023e0478111033d541e04d827ca85b50b428e55058c7e4f4a047c615087e11040478028aa0750cc341550182a6145aa7fc6310da91ede96887b6a97f0234a5f54fd85e20d22a5fd4bf1a35200e2ce865103d6200a84ac3ad212953ee2b391e6a9f3166c85354f782a65002a7ac1eb0b8153ce2b49134a9e310d40a985198a96146263cd34518f15376365907f29b953be056918e8fbb052429687dca12f425c88154ed834a068403f80aea22f197c88b53dd8cbe) (ReplayFast.packedGroup 6 0xba436586f117c20c8c5de84ab29ba2114a4c8b8d08a218d48c29111139e0b2c2e581490fba2a1ca358baf190e2de49148bda88a305141a88390864705141b786eb0de22f841a889cf07220e3c31a8235171a197421d9187230908d634e86eb0de22f84952839905d2194c3808691095e12a4256913d175e2de42a084510ef61fdc11a84e10d761afc19180ff09be1acc1f1881317b5114631a839920fe1fa490790e5028208cc28e8a870c220b2c9eb867f29562f4a11acb79120223f434e82e90ef61fdc41182b917a60f3c11a85cf0d662f6a11ac62508461b2c2d286c30fd61fcc19b833510021ea411b823508a2115437f84910e051c0634e86eb0de22f84952839905d21b2c2fc94dd0ef61fdc89e8b790a820ae45e9859b11c20f3c15fc8050d7647ba15cd21b28c2177c21f8bdb27ba324c54341458572051434e839905d21bcc3788143177247944e5946f16e90ae615c86f32322050a15cc2bf028a1a741b7839905d21bc45c48bb909560ae215fc14506de0afc1c595070a921bc48d091dd17122f3c5238b750ca6166c9b291c70f190afea8e863f0e0105161b7814507160afc3bc869d2a0e18c4174911123ca461436a85cb056a147c77689c3131626ec255822f26ca109c31695250f1a27248b885df21be271a776c39905d23bb451f946f146d3bb617486cb26ca322c3c5878f16da1c2c46ec4ab0f6b0524a3b47798c621c0636a85492a0d0afe0a2838b06de541c318869d0daa47942a486312a52546c9b2878d0f1e1c2c15f86530f6a2db48e38c8b293e167415a8bb5049e2eda15fcb67290a2e020a2d507062e0d24318836f07321b7c17483512a3a051432e9185059609841d9914b0c2e10ec15f8333190a1c043c5920f103626340a48a7c8e031a7417486cb0ee2205ca0884ab13850afe55b899314ba2abc0a4823327990516a91824d062e0d24318866b0d3a0e6417486cb2a4e0ccca8884c32a5250443b787770ef242641918321241e4394a5a881b007a036c0f28149028a08a411a869711ba29f425686ff0cbe0b2c15687010eca0aac0c98729057e4cec77642bf84060afaa94c9c30f6a26f2a88c3992a2226f45c087dd16fd544634e87b52a22270c42387712821549e55b87b51561548e31895218a921b52a8ec3510719546e51f87b5147154461cc86530f6a1b9ca85c56b1745541e37980eaa9b7197488e42b9a9ba194c2b482b8a94f14b4a5054998ca615a437354698ca615ac37354118d3a0ba4a084c8b845e322c8cc52b189e61662548c655152147ce8f9878ea55f4dec1564c8b8e1a515a047c51d0c1a1854958828303a24dec0474a918ca62a42643c59d255e1e1a5e0c7fb0f0d2e96270859891cb194c8e348e18b360f3ca4c412d825a04520a1c14301d62baa180c37d05db08ac15d945681d703ac17683ab294e0bb40a1869d17961b1c4708bb309561bc45e28631227e2ae41a4833305c223941b789c50a5a03b4180876f25b6322c2cd859d0a9e2f048bd8bc291cb51a4a5348e197961b1ca5382ed01d6050c34e89c50de22f14318913f15720d2419982e101da23941b783010ee61dbc3fd877911c213dc5d284a909ce321c96d48e1872a0e9c53f8c9311c12396a5382ed17961bc45e28631227e2ae44e290ad1782421492c88e516dd529e17680eb254a0eac5e55479847a0b52472d0af14811ede31787b685db27144728b230d9603ac1ca83b114fe1ab45e1859d26660bb2996c33301da0dcc70348e5964603ac1ca814317960ecca2d947906de27149968bb309561f745d286f111ca2f12996d4a7178218dc8d08b6f0de22f1432f932d233208bc3c687592a46515aa53c69d0de22f14318865f23362dbca4f932da65a2902a4fd199045e0c0c3c65479a8b651a65e586f122622f12a2dd2a517950716296946728f207123d8c669246d10a625780c5084610a437f87b10949513e1b790aca8230ccc076837306014cce11982e90d3a12a440b878b0fea0d540b5816322994ba634e92e8a5a70d5489bd1370da1093e32c824ea4931a74a345247862a037c969523d81da390a905c039006611aa8d4c4e7235141e690094612436076c83c802100c60894a83519986ee4d92896c1eb0f161df419047b587320ba42b487b489a314742688516992f1e441ae4c9383d61e1c35e8320991341fc382923d06a91f862e887c38fea45543c344d1886a155a1b8c54306f652ca127c62f29b507160a4933306b903ae0a18aeb01d6093c1b881c517960e74a7b8a7e838b071407589c522662ae4076814315d60b8419983490d3a482c35686af06de2f0c27b8ba50602167425484e719121dba1b8c1c501d627148998ab901da050c575833306920dc4704838926964d1407d91a51e023abc00e806102b642ec685437181d6093c0a98366849f03ac0e2814315d61a745d984ab049e2f2c8998ab906660b841b889c50a5a03b4268876f06020dbc1be91fb1481134636487d525b6180c372850886e3071407591331766271425586c902862bac34e8ab906920ccc17080ed190a38243cd934b268a1dbc7808eaf02ba0c02127cbb309561b2407581c502862bac34e920b0d5a0dbc1c38bc3138a2ae42ce833305c203b496d876f060103ae1278bcb2a562c8c0a18aeb049e2f2c1cc82e90d96071434e863101d613dc5d284a909ce)) (q (ReplayFast.packedGroup 6 0x23c17486cb06de2efc5f48b7b095614a485682bf17a94a5e34e84ab0a564a5a9b2c01d015d48a62ce81eb26ca321a645c59d0ca208cc9724991872e29f2470c33315890afe34e859b11c20f3c31282be8eff1bf45f146978b964472217c42f0d3a1a5c37c86f71322322c0a146978d2e10be3bf842e942b11a42328a5108664e1488e442f885e023c5f4808f1429466e365835313a110be365842f06a645ee04789d0885f48a421786f902861bdc34e917a9917295c645442f885e4f14a0f80eb0dfa2afc55b8ac30c66466aa0fd1e515854f1621782e92452264c0e2839714ae29729b2c6bd278948a6217808f158910be34e842f0df21bdc0a1877f22f7295c4c88c8b8d5a0ba43658c8b0cb61abc88e85cb227a29f45db8ba30952321a645d13d1771264652b86f709561ab434e82e90d96201432d910f223a0e542e581c5131a321c4e4480585d2272c6458a828eff1be40a1808f13a21dfc89e8bbe8eff023c37b8be30c66150c17481c5072e2a24a1a865f171e1a0ca5082cb0e16293441e9264885f10bc34bc99101d61bf434e82e90d9645ec5f086af175e48a42548697100a1dfc3fd86ad14ae443c5ed8a87072a324a8bdc0eb0dfa1b2c8d0863d236e1b5c28f836f26ca2ee44e186af1746295c53e83972666166c2ce8bb522f62eda9b2c69d05d21b2c25586af14ae507c0e283970d5a29ec540936523c5507e17486cb1382263462f878b0f1e205c3858603101d4d9690c87d8885f2644047842f17d228568d08bbe885f03ac29084ab0d3a023c17486cb17d22744a82863d0dae0524526836f045e1fb43c5842f0f1d2646a0f8a5723ca264489e8bbc93231ab434e82e90d9612ac9b2865b221e44741ca85cb038a28546438990a6cb140c9b2541fa3ca023c5f4423f8c6619f411f8682a7a707ac14b53658d3a2f845ed85d126c94eb6110830ca6cb0ba43658bbd150e2f6c2558c86a68f14b42a08b6ca65b148429b89c2a6572ef429689cea4df2ed49f18bb6a47f06fc0fe522b975e46d45d152298b3a47fe3568bdaa3c715640a49234a38347042a1853f137514d629b8535137547065bc8541139d45e631b92d0877b197c5bd869d0c6a0b2c11c83bd17aa437c2e58680a1cb486c2d88a4d038608bc1bb825b0e1a0d52855c43b2155425e03291fe9ddb4fec04e84410a393236117837724dd322e1cb81c4990b08bc9e64c7d8666297262fc2e922f130d65ea85d717c52ffe16583b297e72e042ae8b82941b08ec0fa43db87760f6a3ffd07f0fae1ffa4b6c6350cbe4caa46ec65d2455213608f9346893b127423d482382924eb23ffd23f0a210ae631494a4838f166c31281c6846b050483a41c78d9619541198806838b05240e2408f838e1bac0478bbd07320ba44e78261173e0716365869d09560712047c6eb038e1bcc5e4913d038e1bcc3758bc911fe1bc45f0808f036206cc11a82b90efb18d421d865d230a444424282d1217d0ae61cc86eb038e1bc45f089cf046a0ae43be81410c6a1bcc5e4808f036606c448188ff0dbe0ba41a883170a3a1844341867d05960b4404085cb07662a1c03681a70bc603fc3ff8bda846b071c37986eb1792023c0d986f117c2213431984350a8e32349824145904613f2047c1c70de61bac5e486f117c247d442689cf0dbe0d4418b82b90efa0504047843b0cba44542cc848507664c8c0d0408f828a1bac0e386f117c2273c3798bc923ea21345cf82b90efa050431a82e9062e2e3404790e5046a08a41198ac306922a1c99682cb26a60a0c9bd819e811f2e340a089cf16f2150431a89030dbe1b2c1a8837302c6057456188dd175e14740478611059602044b4c3b3034523762b58c7d22991df631a87f52a122a1a15cc6eb038e2de45cf85410de22f841cc82e90f1a1e2c8b887fb0f7a1dc43be941115860ae45e992e9085a12a45ed86b3175d213637581c716f2273c5258b9f045e0ddc8cc878d0eb2096c0e187a719160ad4316808d0de21bac0e38be10d3a1504a4f8bd30c5e16dc8c283c328a62e32411c633083e106ca17911c8c33470437345dba93215a484b45a5844e1a1222bc239283d071e0e386f1084a10a631891e2884b272c1bb8373148e541455f41c7828a42b437886f30dae1b6430c86310c7e18f428f8bc5148e152437893650f1e1c2c0e38c3513e216945f941c7a6ca1bc417486cb0d3a071c5018a0d095653e20e3c69d26ca1e3c385878b05d21b2c46e869d26ca1e2c3de878d0f4e45c437886f317fe25a462f896d079e1c1c645808d21be4ba40e3842508aa115c2ed84288ef308e432f82cb05551c0689c884d0f1e1c2c25885670dce17fc2884261977a05244e7414584c205143758b9e8dc3174497d444d8c624612191d1dd0daa18c45e742618de605141918b950de205141b783990dbe0ba43658351062e1b84178833306921c0431f89bf17262e6c0a4835722722134a4c8b7d230a0b2c130826f076629e48a58d0b190a3f8432a823316d211349ff470185e25472370c6e10c7e4f4c55946e18dc22e6a2d2c5310b491b861b78631172628ec9b2878f23ca1b544df870b16d2147c2d2c149084e1694348850e8b4b052411786cb084e18b49ff86e10a1912bea33850e895b0524228c53128790c8e191860d0da61452191c6f3028a54845ca4145828a0dbc34e86eb0732) (ReplayFast.packedGroup 6 0x3143008231045a035425285bb0f660edc00543378d320a145bd86290a8a0e0c368883b22e209342ce86c519362cbc21190bd151216f45ea862f222e0cdc03e809c8b7b10b45d04337850a2dec2a28383011a17dc5d086990c521b4441d87a70846114c24b849108aa0f0c362859d217a2a2441994910452193c3ea87fb0eb2326c597866b1216241c4848905079e437c5ea8bbf0b6e16bc88b81c303aa172c12a81550b7616f41b5847104060c1468a83370e1d1d7e258856522050a16142869919362cbc3af8d24978308ac9f2878717aa172c844475f949a0e0c315863319c2184c321865d0cbe19645c78a8917ba08ac0f58bc10ebe1a142e587870fee1c149328ba08ebf022c11582b5277209641b68753072a1d7c14a4bc194a238d42a386d1177e2f044194ce1949a0e0c3158633223a1a0c67082cf20f2108421a8245177e38d436888330faa2e8486fd4210282500283cc633222d338611285cb149a0e0c31586330d8a2a2416a80cf1c6a1b4441d91710ff633843c3861517ba4c2c2ef83c3291e2f5271ac51f0a6611a421a8bbe99c3172c31987fb0f0e2f7486385df0c2e2e3c5ea842124b50a163198d250bee326c597890b120e0e14a239449047a054c5df8ce1171e10ac71a818d0296165c964861727e60a1271acc9b165e511ca248153177e050411e83850cbe19645448bdd031a165c9ec8bd517424f948ac942099c306648c7477180d206d22fbcd250bee150c5d045f799362cbc562838105c2238434c85f719c22dea2fbc5f729762efa2fbc2e117420e04362926909561dbc3b8879b107217dc8f04ce18c5233843684d258df22f2a670c8390ee249a45d04c9b838a023c5d04c938c6a5422645c53124c1321632f823905964abc1414c7b8c661a0a403c427100d2f0636494e693bb1a9c919482d8c66535a3f6c6a721bd1ede35393e88eef189c9214707a17e01b4289c043090d0ac635282b0885f018c2fa43bd8c4e490c0e59176838b1a7407581c5077a144c2a1837b14ae1ab4174842f0c521b4441c88332132317c53d94b7150110be21780eb038a144c1bd8a570d5a29d43db8b728a271c1c0e28513221e0e541de86ad0d3a0ba436589c11392263425492288e0f295c0e2451381d61bdc4e543bd8d5e0716075917b06f61c1c047842f13ba071434e8b7b0c521b4441d8839106645c43ac87712132504462f8ac515120ef4526822f04b61fb418181c302822f5428e862f0a251c1e075808f0a6b1bdc5f14513887e517a214d4ed01960692212ce351e6e37840bd8ce881d710bc34e82e90d960d44289870701d613b429a84250aae273c5bc86af09ee2ebc64d84a9229a202415f80ed0f822f4c56184bb078648041c88a4b06ee409a212c0eb0d5e13dc21484250d5e10bc29a869d05d21b2c52b86ad221e0e544168bc10b3a1ddc53d84a9229a205c076878b14ba0d54a828c75845e287a5e0c395038a1ab452b84ed0d962ea45409333193a16042af8c7b170e063483a482d8d3a0ba436589c91382263436784a90d7a321a214c429084b1bf42128a570d5a2a0c5eb87b7872e1dde62f86cf0f1a1af45e047078a26071436586ad236a1c1c357910f072a273c5ed8baf0b3a4ccc3ab4707838a144c8da86ad17c22f6c38381c90eaf295c54341c998be45540e44707838a144c8da86ad085e2de44e785410a060ba4365836f06e60ddc5618a4b20f22f4c15f84a90d5e48aa367c2e9225a317a289c42f0d3a023c367917b100a321407584ed0a6e2fa45bd851311c22b1407694110eea1ddc3e0882d09821b0c1e183cf0b96475c5ea4513aa0a18c4047842f16f60ba4383851315120e5c62f90e50f1a172c2ef87fb0f0e2f72289c6312a0a1c1c047842f01d62dec526808d045e1b54485853709da071434e82e90d96197ca818c750eae12a45d886b317ba322c0a08513029a05443f687b70f1a1e9c8078b8f07e2343a645c62d20ea14749508421201e52443d14c758b3a31d45ee86b309ed1d5e40b88090eae1f046924707811e10bc0758b7b149a0234117853709da071434e82e9062e2f541e787070606070c3c687bf18be0d6c2608a89028203940ac865f285a0c4ca818e01257a3382642c08f0d9e0714a918be89323197c16593d6900b0dcc1bb8ac517d2541452646cf838a023c5f4877f236a050a0e2c1c5132210bc36684830d3a023c17486cb177e270c5b6837b0d5e18a43688ba3107212a4a0f41c593222014174808f0d3a10bc64284ab0d961ab452b910f072a4a5c0e286cf137627244c6842719152016174808f0d3a10bc4c88c850dee295c4024c8593a22dec1bd919a9323484464286af132212a45d14991990a1ab452b82e9242226449c293cd0d3a53743bd87f714fa324c5db50e9846643a462f542f8dfa2ee2a0fd2190d5a2eda9e6c37306ee2ef455b9505147d4e164e1921185d24e140e283970d3a48448cd8c85085e295c53a5385a4223214255869d05d21b2c3568a57131a317c3c59219139148461b784ab190a1a7417486cb242214a415f938506a652141bb87d90d5a48649e2cabd17b654145225385938e42b44e75211885e1b2c908835306ee28dc2178b792a0a2aba908c42f1375466e25586cb0292521490893cc990b4e14217808f05d22efc5f48b7b23362b14a8289d1029232145265385885e)))) (q (q (q (ReplayFast.packedGroup 6 0xdc9bb48d791ae2ca4a398c3b18da46d45ef877f18c930eea47924f1876050c5ef41d38c76074c96b548f97c252262a49500a8ef24cc4988028a8e7235c9258be2a8df27b4243546b833241d246bd4df1651235646a88d700d9518604d809f0c6a4da29c9c0492725517e37a8be6a4171854307920aa897404469381791c4947ce1bb808d23e647f2a22c0ed197950f62af849320b9208e1718822a3fb0ddc8fe40a183ca0282a16d15921dd0a563288294a84318ac1c186d0a83f0e64a59517d88561d7c8be847e8fff05b468b47018ace12c438087ff06ba2114a08c6010dcd114641987d508a1503e2589444a3e312ac8f853f58b3654329f9c6910d121a4c60e468d86f218ac117878f107a14cc0a486d10d1a0d6a3cfc59b0d9608bc3cf53e98b36189421187188ec70e549ba4295872e317c0f5876305294f9611081dea7b3091c1b653d7886641e29e8c3150622087c9034f019a1638240b68f00a1df193c87752f98d121b42918c43f0781470e21593d0a1e7151431491e08f570e14a2492312896470a38bc64f07ce167438b834b21e61eac97c92faa47b14b491e4c67a4b6319c2718c5aa2c7305c8b1415582aa2bd29e6c05d006e00d402d940ea70b4e1457653cb870e42b29c2c1c5164d210e3278842a667175c2e78bd696bf2d7c5775331963e07145734b5f838a2ca2588cb11038a2d7a995cb2d038a2bca0dbc03f036d4c6e59b875f16894c2e3578b90a48f166c923523b8c6a48ea970c1bd04954b7e31984350a8e118a95fc26326314abe1bd89d081d72d940758b16a52f032c14f94e8a4d313842c94b3987360e7456c4af995f2023c59c4b5596aa49860478b0c968f02341424b03968e023c581516b8cba12125a0d16b094d2bf65a0808f15f9496e2768142a49b1c2483587db0d7645c43f652478c4e42f2921c3f1090948ce21d93eca45719042315229856a31ea181d265060620ea908c65f059631ea8f5cfa51b360a347be4a6794ce0e6453951c9819e1c7a181c3830605466e115834aa2f708cca5150b58a660dec85a51778be21a128a3c4ab079e14a425f512d8c6a4c7434150ff8f4e1ce2872c6ed17bd437e0a08510a1471734823509f8a8a43fa844c6fb178d03be06c812101dd42162b393cb102138d65cf89bf1a4b14cc5c94d0fa656150c29589c299c3124c21191ea990b1c243ed87a7084e0f3c312924d20d5277638492e113b9320e33284849783105c1fd490981a20b7a470c53111c1241621d8d0e91c318b40468dd0905314cc3af47f3a98e03b4255933084830904a4447c585c21aac40a47c1827a01b420b84868eeb007c01181568ee702b421d909d07e2427a3b7c217037e0a640fa41b7840206da3a7c72b0e9e4afa387c06f01451b76135931a8c4709bc9dc45bd826a03d228dc4d7090d130623a8d74866f336c0bd8dd4850b1fb41e792de82ab05545f48ba1050a0cdc4708ac505c2274434e86d70c6218fc31b8c35149a0ef45ea43378b7a0a1464d8b2f260e2e842de815517d2326c59782850a3615245e584ed13a242145bd8541248e070c19b869d079e27743f991710f8220a425d84c1095203945d883110d660cc48e48bdc8a372e844e8908516f6150436e851b009a2f549fd929f149a0f3c013808d07be34ba2dec28502aa2fa436c8285174227440aa8be919362cbc2de80e501da2b1418a81c3215a2f5431189dd0edd188e3b987ea8b7b0a140aa8be919362cbc311870f17422efc25589d10a5a1dcc34e87b9097e538c2de470f93a205545f48c9b165e2b141be92591499188e5d08bbf09561b24142869d02aa2fa464d8b2f062e188c3dc870f0ee60d245628c8325b51dce3ea8bbf1742538c5bd9441028249aa387c28502aa2fa464d8b2f0662238418781c30e1e1dbea718b7a8e1f1efc8b88ba113ba0cda311cba10956274429682850d3a05545f484bd097e13b45e5854d0b7b2dec1e78336850b2e8434e89d102aa2fa464d8b2f06de0e1c4708ac505c203b4934876f0eea1f042de8bbf0d9214b4255879b2492167414245bd86de2e8464d8b2f02aa2fa41c38ac50d3a274447082e124d21dd439d87730f4e03b41c48a4d0b7a2dec2a0808d030a050483a8b8f201e2f2c2fbc5490a2d16f60aa8be90a96421c0aa8be90a962e8464d8b2f070e2b144e888e101da0c5c1a4814128e614dc89e8bca8b6302749fd824906d516be03080f88b531b248d784b123b10ef61be83bc8a6b02345264337a15a2f520aac15513a10a165ee86b3176105560aa853483ab090c8a341558d32326c59785f7050a2dec314854503aa2f740aa8a4d07061b4441d91710f4e1d6419b83b717aa1fb45d043b7811a18bc2ef83b6866f02342e5833717aa18bc1dbc5af0b620f0c0e190a2866f172c04683370b46115430393f528ad0cde04693f504a9055632c8b7b0a8a18a44858907070a512431a823d21920504a1b81c303b607445ea8155177e16a45d041d5850a17dc64d8b2f062e16e40ea8a4d070a512431a823d286e070c0ed90b917aa32142e7862315121fac3e293e483ab0a145bd85450c5234942ba8c9b165e17dc34c890b120e242448283830da220ec8b887a70eb21fec19b8b8f0cba2f0454481d50b7a2f520eac243011a19ac31791170842115422983c3081216dc2d781c303aa172c12a825b11ba) (ReplayFast.packedGroup 6 0x11ac416886511aa237c46885cd095610ac898925906de231c42c839b04665382433c52d29e521962a6918a90c31bc447b4853a2f200d401b82bb10a625cc45781cb1bc621944a04853a2f200cc01c91e510c2219c0e588a910a6244c4524867806a00cc458886712862454076808d1961218601a8033006e00e46758f3d1bc6243c046886110cd243e4a9890e90c30f3c0468860893f127c7a0496b88963ed24b3c2dd05012596076924892c71a8434349618a8a4b4a4abc2e1124d255629586a30c5246fc384486581da21924a9c85f01da2292459c86901da22ca49fc4ab0bb524f68048e151fe521b6316912a802721b49bb80128b6718bc2d9401391fe004c49e88f688d718f4019803908d524f6467886d23ca4b5a498d17911d111ae21a854b08d5004e47f917911d223dc498917510de236c00993cd079e017402d834d113e00dc01c81cb1e960ccc45c401391b6017402d805900be004c49e88f722f223a492688de927b24f449f854110b124f64368549127924fe8bc8035006600e449f897910d60f3c7158d2f02f203b40469015116a0e2c43e493fa9fe24c249ed2d711ed24e645885d7116524c647886f110d91a1e2b38686925b00f48dd492b92d6175c4b349298c5e16da493c59b22b5249677082fb1dfd248e6ef94ad1d35244e1e7808d19f521b64368906921b32d46eb815b1b85232e0938e0e90db21b446588db80b6016402e805f11a9232e47b88c70d62071445c487f87ce4382436d121120d18e63158c4c80271ac446d806d0026253446d806d0c721adca4d88d90ace237a31cc6b70c72004c46d806d124615ac49f46398026236c03686b1129917362e689650ac6249a2f7c6a72355004e35b80128b9b15742b489288027236c036803300721ac4436887f0026173441688cb0bde24f44b8855f25be25da2f7c033007220b42b0856b124e4b7c49445cd923e159c2b5891329362432009c8db00da21b443f80130d62173448f85670ad6244c48689050d6a0fea2e6c8db00da21b431c887f00261ac4a1a86b507ee232c2f78925125624e42b5892d0b9a24c249cc9870b9a2612495c035007224ac49e898512e2157c1f389771c6e410c2a384b920b124ae01980390ac215ac4938929126210d42a3846b0c7a1bb449c492592fa15ac495487f8d622444a1a887f12b6258c0198039119624944a88563086a254c2a3846b0c7a554a43fc963006600e441688cb124a25442b192df12a518e643688db00da18e443f89108c73236c036886d12aa15ac01b80390b6e183431c911512192556358891f10ff18e4968486d91b601b4436887f293645e4358895512c62584375895e92ab004c1fb86b5006a1ac44aa893d130a0f9c4ab89872aae125471884b709fa412a4abc62f25a125568bc856b12721bac49a487f8d6221fc465897112a215ac49348cb9196159c2b2893c919725544b1487fa22a1834968486d91b601b400986b507f64e7c46586b111b601b435a886d10fe25444aac5691249232e35888db00da1ad443686c700260fec482887f124a25544ab8423079e18944bd917510ee232ca4887eb085a257a465c229045e52a4465497b92ae255449280390bde256c24a90a290ff1ac446d806d0d6a21b41d6856b12560f3c496801307f600e443f84c509fa24d42f885cf209121fe1e780390dca40b2436c01307f600cc01c8963130a25ec1e7955512e2241449e83e71a56555c43f808d10d9555e49e8039130e125482055558aca4e7c49e435785c61aac29f862906ad554e3768960a26f0f3c83d435786ea44dc1ab48db8d62236c4855551808e010c30a86110565236e28986b711a615ac46d45138092144a1edc41507b5553e0a59400aa9b098c8fc554b8ad24932aa4c55725e61542aa3c5910369551656186eb1581550e13783928e030ba438041ed83da0402aa0c403224554fe1139126aa7b27ac4f783e713bd54ee06d884caa73014c0da553780de4cfa25fc4a9097d45862938c4e983f458460f553581b6040aa99c28f267d520ea4190baa93f49f4a4f4c4f989e27dc29e8c50aa6304d406681b4aa5f13bc92d84f0839b09440e6552b84ea27b2a94c043008e0acaa93c075267d54961b0838e989b08bc96940eb81d63132a90c06900d60d32a6ed4dd17c52c1e5838c9b1895539e5f194e717954cbe183932eaa3b05545f352af965e4abc5f4551b88ce1552a88d1a726f154361678682aa132cbc1cb8af4aa0f033c9b690ba90ff45d443f54f9841e030416254e78df62fa2a6eca8905762932a6bc559177d52e66198c130aca30e2a2fc6fd28bd077e10e81de987b30f45e3505ba972163c2c6905aa9733ccc2c58f2ca96f183c309867ea8b72fa45f186f717cd439637590e4987b050c61e52a58de652ca951d2a328b62f1a951d2a317ca1bbc5f352a3a54a4a8aa59c143172952ae124814f280d5296213842b16cd528e068944c9c6b050c5e34d0f9a1e38d299cc761137e4cb699c8b948ec34cb44e2852d17651d563aa8760a94329f415d8a3ea93f2f143768bc8a91f0e4c8735473a9720d9a9dfc60b277d4dde37588f6a5af1bcc0a189408fe714dc3f95057946202344d64dada0c236b4239905689131974024804308621222885d1152215493e20b8484a3374fc484e851698db18ac8cd4c6596522cb437b8b2a9877)) (q (ReplayFast.packedGroup 6 0x2316227896a9183340c67f844719f522e62248cc0916b07ac45a444394ce0e741cd8ade810f021c22146a18d42435a45ad0ef21f251a2459c11d020122c60a490b49127192c449486180822182457c6c923e122b62b2917c91571b1463641b7805e06da452c57522c5050e0a18b02913f1b248bd489d8a423212402c37b1009216629b885891371a74a45462588624cd2142c62505091b3e1cb86ce8eff1bcc3bf405b882e016a44bc54d28511c3e059870e912b1b2c84d48938c424b9a158c6c5056122463198a14911b14c492e488b842a5032442c63b28e1220606693b6893b192424e487d8a5a478a15cc6c505710d4e364835290f71a7c96d48778a5a5232437c69f248121ae023935c90d3187c90a4865801a107c11291508dbb0c2c36e4863841e0a6a430c0c32a810fa608c80d7099a0fa49a6437f86fe0e0c1c08a2490bf181c30286c9095647c4a9648598d5649da429c4c920a9214674184731d0d16162c485851e5d213e16589ec84ef09dc132848090170c4c1c947f98bca460a3ccc4cd18510dfe1bf899287d31c8c3cc80a5000e0fa23f6c0d725951f8e080947f073d1d5611582bb10161d54a2b47878c5a052411794508e1b0f9c810467f8c920f9c2e885bb0ff211ea30dc0ad0cd20e9c8ed45f5a60a4dea2e0c4090822410a2d9c28f051a3e022d0cd831ae20a2c6d142578c4208ac15d82568997132c2e0449f804200940ab446b816e02f465343bd823e047480142ff823e040a0fbc6e5014a1f8c2b9405f9e0a35842398f0280bb0efc867405b89b24c9401283fa80b318cc01cc6590bc619f2006c46b120e003435893cc802308ac1bb94570e1a317a006c8f7002223c400686f711fd00de23c8fbc806b185423340338df648b2008c89f08d6004448340138962143a008c05d00b60d3c01b8039002224a4474401191ee004402e805f0b421ab42f84011806a23a400988810022017435686b103ee23b445c8333006500d601b80390b6500ce0f58f38801b003444f803323110036178800d00b200cc89886d70c7a004c02e863f05b245e401b888111d223c443788cf03960aec24f400d80b200cc898801300ba1b5c31f82d9001a224c4ba885310f500ce0198035070e231a019c36f0066004c17f85cb077a220445c8c5f0f1a1fec3c386ad11d90bfe019803500260e2c7b988af05fd168e0b6815919910bfe17f88f0806b0ef401a44b38daa18fc1c643bd8d6200ca01ac0330d5a00d402e836f006645e402f85f1077a18c432d867f056a004c44088ed118e22e414ac23305290ef601a836f00260ef447b888111da231c0e488b8877b23345ef88c1038a251217fc00d11ee1bf4471403580661ac41c49179006a23dc47488ed10b2227c45c886f0d3e173c170833307790afe35482fe806b1ab4019c46b120d003e0f590ee801b24c48bc801300b6016402e805f001a226c427800f0bea00cc8f288848067004c0078897236a224444585d70c3600d401c9427050a0f3c0b08e2e801f004c235889d236a224434d88650d5e2214445888d0a8212ac27386ad2356173c44a400da2f211ac00980110072017402f800d131246d44b7800f0c622194357891b1292257c1e786ad0d6207dc2f88983118a44440f589350aca3e1a007c00d236a25bc4359179006a00e402e805f17be17d430d89490d4e14b40079505116a03b4019891b079e109c8a38e2f0f7e19c4a6240338c7e004c02c8033006e01742a6920b12cd003e006886b236a25bc5ef89490a5a017402f91790bea004c02c803700720b6443e82bb001e246c2a687ed1f6e168c7a1400f806600e4489400d91b611ac48391e5001a0f3c467400d857e541402e800d00be45e42fa91e5236a016c01c86af09fa003c49588a512a1003e255800f10d2217c43185292351003e02f805b09fa003c273895b122221dc30d85d7168d003e02e805f22f217d401c90490d5a12ca006d505236a004c02d800f001a00e402f866b0d5e4874a7f885911be23647b984fd118e055c43084e702923b3a15fd17900ba017c42882bf0c62196c25ac6ad0be219f215fc6af057d12ce2eb85cf12fd0afe02e805f0bea0f3c02d8035007213f445582bf0bae22cc458895a857f0f3c01a8037007241247178f5b193212cc25a82f3057d22ae01c893911562296273904890a346d48bc805b00b2017402f88d10bea1abc27e88d510a224e445288ad1156153483448d580ba017c8bc88d10bea46d401a88d512b6218c48889510bae03b42a6852d1c89235602f805b09fa01748bc88d10bea139c8f28035122e243c2eb8e4091a3219446748b189ce38a2454c6c927fd21862a6917900ba017c45486ad0be22184457c6310cb619fa454c46b123e0f3c4a64861928a0f3c48b47ed806a00cc6838e0502f63f2a2e6c65d25dd11ae9bb88ff10c21b1c009805b00b200cc01c805d00be45e444088f111d219542cd85cd10de08ac31387ed119e11ac416886511aa237c46888e3085643aca6347eda2f2218447485cd10de189c009888104563dcc2cd88f10d8e016c02c805d00be113446a88d12a3e1fac3f685cb0d09173643088a911c645e447485cd119e18942cd88f10c62004c44086550d8e44c492c86d506de231c2a4885904664ffc46f48a98de623da2e6c86111e2004c440805b00b200cc01c805d00be) (ReplayFast.packedGroup 6 0x238e4718dfe9853010c6145003863a0cfa471cf971cba238c7b44d079a0e19c467f4fc19f8202ec0618cfe9f83336405f8ef49f3f049c08d8db29f0f010c063806c9abf4a446af8d7e9dfb3bd43388efc9c0b38143388dfe9eef087411183129bdb2c9c58d92fb163d2f265e486f7211135166f682931a89220e33588828df71bec4734f7394920aec5424883a8b643943788be490e7220c15d88729edf527ca734bc997921bf45f24e69823239a27b0c0b71acd3d6e35685f29ea3012420a806c8df71bec48148ef91de174447d4ca1816e02f46504f4b81c204526a1c28b051e350a69dc6771a7523a606d88e89e9319dc71e4f3d92a62a2279cc5610ab2281a610c28f2a4d2be657c8c209e1f156c2b18bbe9e0704ac0db421184223e6c1048f4e8423082c1078f42840f3c0c103821104063dda103cf031ec2081c7cf4f03840a084c1078f6e9dc33bac1028f0885f70bdc17d8f489db3084ca574ecf853e085c0fa4eaba6fe0cea751d21700513a1e31b941b23ad1d3e255874e903b24340b9881c9d07058c0b38caa921b45fc4864003851a000a1f4c47907d13916201847107d1390667a8df702c23a8a71bc4b9089e05ec4e94a19811e286271ac1c513bd38c62ae89f68a4726ec29189c29c5f265c1cb898c9c5707144df4e29816a366270ac157246200a21e0c8cf078200a26f4c4b1239a1d7a6f1c1b305a9360e8dc81009ac31aac92f49e58a5652c486c91bc8cc7198c91b42ff81b6103ca9d925b05fd04a60928129025637524cac45d0e3d263e4ca89e5131e266c3558b469a57008c00e824a99db1254470485f85c6159c42f8cea897f0f3c25f45ef8a8217ba675c14906b644ec4084c999b8a3a5c0b68cce99174ed438b4c858ace1c22506cf1f1c4a0564764495792ae283215fc2e1079e0afa500c15f02b2390a3aac1eb0ea927e64fc8567140131b64f2898f0d9e266a506ca0d14691c1e9fc8706989b05840ad8dd8987f0e6449a4c29819601b260fcc1f1a8232f40b28cd4983f307c76e817b1b99307e0b081691c8522560468621045e109ca4281490cdb1f6c3ef87a70eb244e422994570cda225260bc047043601b25a3c2e1190d218e0938862897f12a4a4b84be926b05241b993fd12692a36353908d2881192632586490c8a2a324f0c17902e637824bec5670ad227823ffc7ff19be3c340bc8dd88fff1ffc0b7897c8b1b163c2c6905c96730e744c64b039a3e387c0b68f168fe3405c70f84b720510afe15f87f120f5289e51386770ce63b62513cea70ce23aaa50ac37714292876307860b2a51283650e839d144d255e4ab8a0c95ab00c4017802b19d92b3e0a491c2952f12ac85348a5982e2292533c1490e9d28be78e858b1e35288e9b6936f02ad229660f88a518b92856117862d1151283651783971445255e1cd8399143523de4ab87d88a1741fc3eb814912b6142c30388f6902b12c440a4989870e4ec23f9c6ab0fe5261e7a88fcf05f2385a3ffc7ff1c2d0d66119839b06b1261696c87da9307052c1b3497f8ca253d24becdd902e632da4bdc17919b525e61be888d81da023444649778d923f024bac4e70bdd1bfe110822706250bae17586fe92e744541d68615087a07bc9ef492785c6249a412c1e5104925c62ef951892df2b3c56a86ab187d1da63268647152d1d9611d93ae8e971adc35a90b0800b02dc3b487650e961c744068005014525ae11c8a0c92cf088c10f827c92bf034413592ec8f9f18c432d867c880b00ac05e9122820b00f4082840523710bfe08f84f10f9e0bfa4adc52727a9254e59c8a5f073229aa4a8cb75057629d24a1c5371c691d3e12d855d23d907b63ed87df22722252001c2030e9e1c840518003000a07b249cc3ab24111d6e0d0929b033d1bbe1cd926c8c03109c298850886470874187425b928649f4425855d0dce180437a89430dde1d6c3c786d50db218fc31e8323148e2dd412d894d1395096e1b789390396096c4e5494392a2250a1aec2e902920d724a8c6ef29fd24d60a48934929b05248fe493590961e3c49a46ef8dde25263798b9c928715d436f92a29273494c59446ef8dde1bcc49c928b139924e64a1884b0aba24e2377c84b0aba1bbc4a0894312731bcc49c49458712536c8d3822505aa032c8c749438dea1bcc5ef82430956147c2ba85030dbe153c2ed914b254125063798b2a927349b4542489d8c9a1b9a377c55d10961e3c49a836f1272191c37786f317ca157485691310dae18f45e7889d16e924e62ae884b0dcd24d6a0883589263524ca3142158c6219f20ddc215037524ae32c86310c2d201e3648806923f247c794816b1e1d247e0af815d2039246e21983c0922f027404f801d24892456015802f006200b46f58cad08ba37a2404c8590d56245239dc73b101124562549496922716b418949118756443a487d0ff0309241e3168c8a91ff06c40d9806c916b0e7445a48f78d2a0d6a478c665221123b6015803128a523a608e831b11664dfc86148e3863a49ca46fc1fb03fa01ac01383f8801b00349c948dd801a466a3b9c00d0ee51f0600687c08e0f003438348db801a23723bec00d0ef92366006909c91ab003488f48d1801a454221ec00d0879233e00690fa919b003486248c7801a42fa014c00d005101b6006806c918b195484248c1918223147e184491f6d))) (q (q (ReplayFast.packedGroup 6 0x54521e6c13f07d206441e643e98cd61ab42f9813f0d621ba4741860b0daa12e209fc66b14ae04fc82c83e8827f04fc35893a306990fa633884470f82279c33586ad0be638e41f489df0ce90fa633884470f82279c71c80710cd61ab42f98a57082e4d3c608845d1a66374c1f48e049823279c2cb8bc88f8319c403887c1088e23748e284f693cf43dc27b49dfa6ea19942188199091523761c8838f04ea0c4a3e0ca57075638dc6d7467180e23f2c03880cd027a111c52b86ad0cd613dc9d185f309fa0b7420d94310dd206348f284b88a571414608852d184514164ef89e70a56278a25cc5051c71111e038937b088e01c40cf905d0e3d0fa60b7867107d1111e0388fcb00e23a64066813d14ae1ab43359069274617cc27e932120b21f0420d89231c0a1c7c04d8505003e237424191dd14163eec22384b92a7a41427e5c59125693a6652b81931c6f4dd49a745059c0a248c0b28a2680e3295c33590590cd61ab403885f30a0a13dc65891e51c71141652b866b0d5a01c42f98fcb14a2119496186e908360eac95b91e503663a6416e82d71eee08741c7930e879b165c27b41ad8a0a436c832407180e21ab452b86b1274607ec33585f320b24e1c1038e371a0e38142e98dd3196200ac0908e39215a0f845058fbb10b626ec4e383cd224901c63568a570d624e8c0fd866b0be641649c382071c6e13dc2ba905d0b2e341c70285d31ba632c40158121035a1d0480991b500e23a0c80c93750332176280cc41729da39541d58407093e5192038c575024206b43a0871b1bb6289c03880ef05e209341c650138aaa537c1c7839105e209349564e378cd6295c82c86ad0be641749d1906909ee04f42c8806d1a0e3814491841b02f638dc7dd8a0b23ba38e27ddcfbb0cee411a7ffc1930bb13f2e2c892f69d33341c702892302f638e2259c4b3071d376e1d58dc9a4aa1ba2671c4791b51334624a89bc997341540ad8159196510062008dc919a23a62200c40119a2056c65c440199c6376a1f4d01907d210048094fa986ee0dec5254f1b8d6207e2725cd0f124532c66e98d0702da3812338c6710cee3ea25b7c9c516de15045ca474599623c6a203c7452722101c7254f4982fa348c0b28e949abf119431e91dd08d210cc1ee4ca9837e07d2471c64104d2185a2d1c5a320f919d66e98a2711c6056433a481f903e24340af8175195133360bd817d19990a0e32082829a67357c6994e3d92d64b541404d3b9f8634ec05b8da89c7338f44e64d6f9ade38e2673cdbf19ce3c5269dcfff1f85341e68386731a75381670286731e9138f637b89ce93a7026c13d9368924738f449144478972111c4e94d6f9ade426c6ed4efd84de50ca71ec6771c7935be6b78e389c7b19c47e549239f8619cc83146759c0a19d47a4490d921a248a71cced51c7205647964d6f82e2057c6e448e3944e374c77e81590ce638f22d9cd6f11c516862d985a1214e3eba798c36d07213bf67538dff02b23bd2711ce391a6e058476a4dd39e623bf2691c17102ee057c6e14cb19a4605b471141739ba6410c65881731bf1374e7778cd902f2374a86bce671caa081c9c850c5954a2acc55081c515813ffe7428fff1f1636a483dc11d20f5410e0b6816f19ed00d630780349b7f36fc8218d1d02b63b0280bc16b02fe33126dfc15d02ee405a6bfd0b90625168e6df85a302b632c201bc0371afd33460ac816d19a1092612480ae9d474c5c4c18ea2a17f528446089d4a16b262c15d898ca14f0a4c7b550a3a6562e7a84ec1631d35426e0b28e98a04b4e145cc412d81ba04b21f4cd99204a406473a83e91c31423698b8028a11314fc5ca44f980ae014c27c507b863a000a203c745080e4e42834c05700a613f282ec06500c213f2696c031005634b22f9c41f274217ca82cd2b324c613f2741c1331e9532ee1389186921b207c6e5815b1975207640e890d1d06534c6dd4dbf8b4636fa82acccb02da3702825c06b2581410e0ba815f199941061128c28a05b27344c98333132d405e0b98cd299cf339c0b38e9a8b6716cc2d04ff586e60e045964095812a025c9d34fcd86160a027e0c26304e6185a771d3a7013536be1d581a4941719ac5054a0f9dc636ba505ca0b141d105e20b83fc84cb09949014ce382c2338a7a0ca491452326c5184f27892a2dda6e7c667239d09e67308fcf063e3dc2133c27904cd1d463068750880f103420390409b0f361c7e642f785ee373c6ea82f51bad359e7978d6708f23c9a2c3c57f0b0e40aa6b7cdff1f2e0be47a04cad808200fc01d8d6e8ba73f0465645c18ba61704725d0510802411a6d7ce4b1b5e04746ea4e6fa02e4d545e84e679cce046c0938e590cea39ba696cd2d19f53f060608fc0995b3f0406280bd19c531ae016802f005632b22ecc487082e3fd22e0c4030b81174e2ec85dd0ba631aa80ec31b063e3dd2733c11b024e399a80bc5d72685354e01e8d52a01317cc2f5822129913fd63328f9f89162186243843907f51d1606181ad0e861d1438988610b81395601e8e549ec311e47fa4d5f8182357a714c0c31c5134ce6998d5e9dc704847cf4d33818a3d82696cd330cea34b272ac041007e39526a9c03f0076354a492c047042e01b217bc92505ee0be47714e5d8076355a72dce5b089239722c6c5810b19232e09488ca9c97048c09081191c95) (ReplayFast.packedGroup 6 0x32920dfc1bf0532092a3bfd45f0efd31762c5857b1e5d2fd627584e317e92d4e62e8bb10abe2e3a587c31b11652c2e9c586849347268c5e34a09853e0cba4d1c9a3161e28242998b53011e2c2a6b4ccdd02d23a5205ac0b51dee35a47838e4f20f63ba26c0cfc113d910be032842e816b414406080b51b01414677b80b71ad1413630b936925c132a610c8ca8a0871584a6b49e994860f3c51b452393d2148a493c6cb124d40667dd8b9109da2eb2809d28324fe28927ffc37315613f2e29b853b16d1319e6338c3309d6138c6254fbb89d6138c5ce45838b06416a1bfc37f139e292c1be8ac29eaf3d5c7d48a3107062cb27abc9ad13160de44e74c5d8ac615845bf4b59a296536430982632719160e2bb85828b13052ca1b81d111b5160e2c185891e691c068ab870115e5282662e853314112c3e5878b589e93389c7f382f91ead3cf631a910496cb149c29e8b54953f2a7c8a98b649e733b2c71381611a513c6e4f6809d00fa122a4d4c9a917bd2d7e5af8bde962753fc3bf4a1997be2d8464d8b12936f380c0b68d04935326dc50c89a89e2f2f7c5778333157d3c5611c865f055a0a0476bc6b321713a76a8e8b2115d2023c5dd444fa9f203042274de19c4a3b240b08d26961f2c3c6344dcd812e11b24dacdcd1bc233a40b08e9c934728244d1808f1369341e2c08d069a9734e471d81611dad350e6a18df3051a352a6e6cf151b9a056c65e4f1582da056466a4f0f8cb23a66741917696bf2d7c5cd477f8efe2f7a5aacc6116aa318a741c41f0d0931be5718333156103ae0758c6e9ccf0ccc3674b0f811e2c3a72ac03317c111b6319846c9c972e6c5e783cf16e9390e6eb83929c6f12ac8764e31874e0b5a498c1491261381616682cf00d9375e16882d300d9374e30686110d0536ee0d28361033d36be31886828d0329443404d658b0a18348c2446d88da1a0a6afc3f11821353e022819e9a9b0a3ca9b4d35a1021bba454c233115134b69ad8bca9a470fc40144d0d88ea11c46b24d078afa3cb2671c51d20ea11040574ccd92a6542479e4747881206da2b6c581035e1d1c2b64cc582b23832656c9ed2752069a655c0db2675320e2188c82987b459c2434c23a9662f1a436c54110d91dce3b9907491974834203474f8242232a290c5210e9d2a3636494c28a5314a454645858cba4cd2219c5770b0903c608c80f083f703340fd43d788660f5a608c65d23610ede31683b686071a9c18148d5875a23523becc270ef92fce37f806c91c74da447140e1834a5074070802897e32f2c5c1856917652c5606080c31f85289e9a9819e940f273437889d0940303240da49ff9c663b4c0b08d3493f3388c23a81ac82872f1c0a18c3c93ef2f1c9528c3c91bf172446f49e98a4e14ec29b8bf093cf136c0d249e39e1e2fcc5c749df86360c6472b48e391c642ea4bec615038210f2491d1dd0836357c1f0452b8de25472282c5050a56150c2998c0a921b11c423a8d4c8887110c4868b63072e2c52486c4431539207e40f897d13c615ac4fb481f93fe281c2b289e88ed70a9c1518458889f1dac0d7444b9a1a112c2278fea882f105c40f815f02ea335240fce9d02d233a23e0c9d11386159c4e0467185920b1c03645c18b82282479c89fe8b8327e479c8e3082ef17043388e9d02ee3b72338c15d02d63cda2e0cf171d86057c81544b9897217043388ddf02ba372a338cd2302d636ea2e0c4b91e9205bc84e44b98972375c6918e1c89733d2478a81591d810af600282bc888f111c25c8e9d02ca378225cca0102e23732223cedd1c86056479b44179a823b740ad8f36880f4b5418743cd921a207c1e68cc502f636ea1e6c16902ca32aa0d6cd4f194e05846ae413f82ca3332038c13f0cca01c409c84fd249e183427b93212362106c1ff85750cd61ab42f9905d274606b420393710b22105c36b83cd01ee50ec99782df0046289c6838d2d1ba6174c78d815b21ad105e09f840700e204e427e8665249e10ec99091b10aa9101e09f86ad09ee4dd41f4cfff0b2d0f36a8291a4827f04fc3358a5720b106b6358812c827f01c409c81ad255604fc9a9820794ae53aa09fc071027219ac35685f3255604fc27b93050b22479472541ad827e01c409c84fd083613dc2ba866b0d5a17cc9d184171a0e34b423293710b22289c6e985d3035904fe82e807102724d4409f41fba67a4b1a09fc071027213f420d84f70aea19ac35685f32746105c6838d2d027e374c2e99371144e06b60ad8dd30d5a295c35881fb025a39541a68e67040e101a09fc071027213f420d866b0d5a17cc27b859112464f8428b84830daa295c356866b23ba18fc2f589231a0e289c0b490bf141606b2099cce3209903be1bc829480e31ab409f807126ea066c2ec407194ae19ac82c84b90cd601c41e6813f14ae4d3c22383e9032e1ab409992cf0be634cc5138e051ba603bc1788121005a00949b58023082e1ac433881fd0692475c65682070b824492338c071027e111c1f486b10972295c9a78d33032e289c7028dd30ce253f40774671827e295c038934f0d5a105c099844707d24b3c01186b103fa32b425c83cd1a6600949b58e051ba6081c0168121080e15d45e444b9827e01c422383e9032e19ac35685f30ce9111e09f8071079a04cc0669546879b295c335905907990fa635891ad1d06)) (q (ReplayFast.packedGroup 6 0x317a409d09f14be0dc453c469795022a345b9447b8d8a2bc45bb862908f51a3689e835986f629dc5718b8b16ce08cc174869912c1051611b8c23028a0d643468be9165a2ef434b8701975e05243804697977a2ebc0a491450cbe2e34329905b0fb61f7c3fd91391926292c7d4822f06b61a4c35a8a1520662f6c5bc869710251a360a2868d16422c7c58d88290e1620f46498a3124ca2c72346cacf152a2ec45c788290e161a346498a4c959f310454acb050a662a545bf8acf0e161a346498a3c952b052429986eb10221c2c3468c9314910d661ac8a95165922b625885310bb60f9c2588531115a180254ac359184608dc0a28be9152a45145d78b8d21f61c2c42586ef150d2a568a28c51152a1bbc42287d7223d0d666118237028a0d642ea8b5716a22d0c5b192af0a661d7c385883d0d422d749f190bf164d0a4e8778293245d0d661ac8c4318922ec2648c6910d2641942874c498a660dec2588b8f0ebe1f6438587bd107a1a343508be70d3243e45628a4d17aa480490f8ba098870d64620c145177d0d661bd8b050a66052462085690dd642cc1ac8a8498833ba41bd85670dd642445474b05828a115e3758bba828b115c5f48457175e115c6208144811f31240478b04988344f432f8b79171a15ac6498391173e2f942738f57149602348148d1f20ba5182529caf3116a2f6a0a2c457165a115c0a28be8838f0f3c6b04145975e05145c68a91150e15ac21184450dde212442381c70f7a34d4aa28a5306ee2e7c8e08c4094a715ac69a95450dde211483f88470f7a108c42481c70ff60e6ca5a91c714a61504620ca4b17ca2f4c648920094a73104529921b0b96177c97d8c42828b05145bc4c598d960b8c3559298953729a40478a9a985b023c62c4afd95fa30b2648c3c31135115e22b8991965e17563758b2a88af17546488bb122b644f41bd83ad16d618a42a28b910d461b4441d91711722197c5bf8bad0ca61ad45d4859d085a471c5d38a3d0c5e2644165838f08ad456e573808f17593246648951d227a32441bd8ba10d46150c5bd86290da220ec41c87bd22b31ad48b88be7171e2f7444d92490b3a193c21683c301da471c5ea8ac524022932648c5d5227a32428aacc2f1826071457f4c9186f645442b591530c5215143758b9d0d461b4441d8c930722292464888e4a2a71bac5bb512b8dd62bea82ac6eb17593ba63758c188bab3ba453d913d1dd22ec45bf839b06f62dac2a293f30ba93ba682891531dd2455482a8b7b028b151c8fa85930362051282ad12b20a94556774913d16f62f9c34c909f0b364f8c5ea4ee986f60e6c3758ee9173a05043519305151a2dda774c39b1dd1454e5c791518dd62e2a82acc4b20aa3112876c2e321d9451e34c8a8ca2571a8c84f859d17b9414654486eb15092a361bd854520a108de8928237151944163fb87d70ebe407e28f8592a03705243f04a8d8d62227e8518be48cdf2eac37b8bac8bab2e445b58a7b0d46427a11bc23718c913565938ad9163629ac882849d83d650b211bd125046e12663588b5e846f0dec356823714ae187436286f708f72e2c5428bd904660e5c9e98c5e846f1ac437b8af081470f9c327859d0962159421590fb0fb61f643d787fb0f9211fc23d849d25f6133c26a866f093217549e1889f151a1c8411b80a2953b08cc54e4e73a03e406c2638e72915b1f6c45687fb052643ba3eec39b0fb94496a2d90e52243220c5f0511f971a43ec5de5105963620a459050ff8d461a9455950fb8aca416a4b0c62912c11ed641987d510721b1425885330f6943e625881490aca41a482d4d3586e634d2876c0ed2299436e1df80868ea30b2c8a1877927ba4dec85c8750a1b31594215851122b21b82740c4c7098a3a0286bc82d2162304285fc533217712c42b283e7220637a43ed87fb0d764bea158c6a507021b4415888330c0651f2853c54f0db51fbe31381cb29b6469c2e582b50fde1dda84ec39d0dcd41e6aa783a720f24c5caa888cea0ef02e483b928ea137054c93550818a12057c288507da2aa43ba83dc4b120ca2042834c2e30d3e4196365950ea0b70524a0744ad896212b2259c4b30db141662a1941e9c771fec9134cb9997238ea231d4610c6a09bc6e988e288b3027c85d92c908b218cc03e8462a0ab1a642ce909ea0a34fcc84f4fa7848651e27bfc65f269d3cd6787868286732f1c19c8bc49e5f49ec1c784b89a6b0e6c69a881a9e570b445114ee99dd251a26a7c2d11bae30a46a74cb786c20eca64cd3b9019e1c7c2448dd6989b32646268cdf02b232da0e8c38f072207441894ef79c0a01244824e3b9baa336c0b08e929a73153c38f8424960734e471d816d1e5d27864f08b029dd342041ac4e958cee3742737d4c1103927864f08ce902de32f2452c8a5082d282603f80cb032a28240574e5590c244526cecd9d1fb639ec7d38f7f1c9f02dc83d4ca5851e0a4c7b64c5d8c1a184433e4bfb9d76385c0b08d1697eb4ca488d49d39a12381c0b08eac88c311844e9809e88c3118447144358c1a184421a943a97df2f2472a4bcf9cde2f3c9998bde92cf00b40158cb489db2fd45f784ed17f50d3e4b3827d06120d3a2c6cca50b1a3172652c58d1e6a15f479541df8bd2179c03641bd837a077a589d2a328be2c4a340c6330d010a6608f8125025636ca125c0bd016e) (q (ReplayFast.packedGroup 6 0x1f7c0f69139111207143fa8a849113529c3ed87fb15e20d4c4449505145a1b84515488995da1b84551485f95d2210e0e28bba81472e4c0a48ae51732210c3f08a931112028a421c8f5014630c23dac6b10d5a295c8da87b50f972b8c0e28b8a8f6b2a2c6058c0f15ee406c6064787845e08cc51045fb8026308c2fd91b50f0e54148f28b8f0f6a300c5df94a70fb61f643de8bb12a3a45645bd47b58d9652e461c8c33160e29545fc905b08561ad4117862d0fb652546224787a36a17ec3c38b9116fe194ca8291e517460524296842b147a2eb44aa8b6a8f0f17ec8da87b50d9a1e1c329856b10be12a4a8291e50f9614b4a53842b0bb61f641cc87c9126229a431886d706de210c1788f4114921ad48ef83e7278929a6296814917be291c4aac69d06ee324450a493196ee2b848ef86b522c91f2e8f295050ad61b2c5dd8b6d1d3a28fc21186b5045e18b45db83e7292a1f2c8ef485f8ca654148f28b9316d228ec2988377108708bc50a869319d51e1e5be8b890c624794a7f86d72a0a147c1b786cb14722e045c58b67294a0524911869d19221b8c3c347b5a36a17eca8288ab23ca1bc43da934716ee20e45dd45ef895217ba3f4c54121e91ed63788a488efb02342a08d2e8bf712cc2fd84b30efa217c5c88ba3029212aca53868d15691df6259877d15662adc0a485670a5a20443f487d90f92431456091df07ce1ad455e477d89661b2c1b982e3126203b435584a912aa2e042b58bbb09ce1df48ee8bb510861ed23bec51f17763a748a6859d0ef925560a4852d20f524c61b98b7d172643e45ce48c5a262324c1c645fb8bf630cc62d8c5306a62b4a2fdcad7118a17ec56286cb06e62efc0a4842b0a5a32448768be6918b2b446258c3918260dcc87c45ef89ce152433591a123ba30d45bd85ef17a922c635a8bd891571bc45ce485f98122b1c60c8353182920e61bb889490271ad457247e99ffe2df45588b8110be2dfa259c54909651f765be8ab114722d9c8578b848f770524258906909591ed674e877d8d6a2eda346c37305c61aac83245fb984a30bc1a98aca8be714b449845cd8de22eea180c30121fa43d22b8c6f117150bb65b382ed1471151e3788a8488731a246484261890e00d620c8c5c8027004c01a8b2c846f159c30c4035806a1ac4009889e828b05a475d40358026051401a823704c10dc69a984b884c3526c1b842379846051401a86b5286a02b488a949b090e10e42aa8bc10b2500d60098547046e098434680eb02922a6c04786550a5a00d48428c2c846f151c6118145002617340d88571046e536c8c78c11234e106482045cd8a8e308c0a286b50ae219742cb85990aaa4e8c21894db231e30448d390d7249e433c2f889ed04da4c422b8c0132241151e009889f1846051400985710be606c48ae85930a8e1ad489092330b9a1df40c9937b21620e447d4900d16f117ce6118145002616642b8c6b50bf61ad42f991f50ae117ce9d1843b0cba48cc2e6924f17824d5c28e8199282915c635a90752746417416e85f30e3e4dc42b847018dca26d234bc3730d9d1a368a78a9e80b7121c02d819e8bfb30ec14045fb8b2252749f8818b1782121a2b8ccb117c113560d28f4b0345134e8ab8a9e88f7236428e437181d61c04130cc6124c2318a01acb09162e29a4586839b006908de1308be9175e2a1c5de8b79073614c4462403582922312009cc23028a004c33282370d5a0dc401a855507d31ab488783e90b2500d66088431231e452c8d390b11b0200d21b8d10f28d648ca1acc6290a8a1b4211bc23718c90d2e9988b90846f295c33786b1046e1bdc5af427796d207145704237973a2a14578839706e1043e5bb84ad1775004e1a58b2f069654740a2823706960dec2898013015a53bca4d9115075a1ad47478555090610e41579143216225cc5e082b50722043c8139015204640aca408e790892131c5fe40139762308c18b847b06b2463c5f38c110cba2efc0098ac5223a469c20c90410362019c1a3859902720c4413b831286b30dec2418be70d322dec314835888f70dec23785030b9a44f41f18be70d322dec5d086290a8a12a427386d110721ef43e4924923be134c2b8928926b10d6636888330faa12b45df434b8baa08dc1a5837b0dd6456c5ce905915e10d2e1bd814518461974335846f069602b4a7783ad0d6a526c88a91430aaa120c43083911e36366c1ff8d1d20464df405c938886970dec375834b227a115c5d68a850fba2e721a5c6eb175a1bac1bd834b08ae2ddc5ce856712a90d2e375834b16ee2a145ce862907361a8c11a91808697150c2a28b68846f4394a2d401385c61a640a4853306f612c483487b50bf6004a0a2cc23046e0514358889f221e0e5435686b114ae196c1a58b1f06f629ec5738ba90d2e0dec5bf8a7b08f6451c5b5434ba21e0e5435686b114ae196c1a5868d09aa12c41bd814906b210ac2b288b10bfa41c21acc37b14ee2b8c5c383590d2f48a414a468d96420dec5c08a7d15d225845db434b8d5a1ac452b865b227a1a3458d8b270c9e16743628a6b15b22cac58c81eb0d3218a42a2842321de1fdc3f487bb0e0a0d2c45590f30da208a45188aa506de18d430b844126be076c58e8b2509524ba2346d13d221e0e5435686b114ae1a341bd847b0d321a5c2ce881315c229d44b0c1eb20fa) (ReplayFast.packedGroup 6 0x2e845448a4d0f6a151431484230456499441d87a70eb2491ca4a87e917aa2f741db8be285730d640098c230572115a050c3e70f5e1fec23f80a121dd0ae6362815329764bd4a7b9449072a1bb43da91510ca60ae4a348bab147a2dac5c88a7b0c5608ac2a2842324ca0c0c41d8ba70f4e1d64a4a83b717510ae642287050572470435192650da218a451b42b9908a1c144248a3b16d229e4315822b0a8a4be415c47cb9736499452347b586de4fda1acc01306b21df65df92f50b6f0e94a8e43598026308c2db84570dd652ec97a839522a22eb487f9469108a1c143be8359155d1df68798b768d1f2f841db8bd28b6f0dbc1c093f7156d03d62738e3680bb429407a806129d9004e6118013001e017407e810f963e043c52b866d23ca1ab459386b1236a2cac5948b2115b228c458c8a6b163a1a742e8861f0c8a1b2425881eb084e08ac3478c86821f19943568b270dd20e5452b86b1236a541458f8b210d9212c45958ad914d62c74552869d06660b84a2140fd80ba2cbc02e8b1f001e017407e80ad286a2c6458e949b1642159c64287d90f92121c1f191df165503f66118013001e017407e91e50b6e2c745188a6b0456195458c862d0d8e2ca416b82bb021e2c842b38427190a3204875410f8a9252749fd810e8ea703b471b46ef98ee43aa087c2d7163a28c45358b2916320aec82b947481fb2c7c8c88b21165e18fca82856716562c74552869d09ce14b40768e37084e2c642a6945d238a03f491e405d9846003c009805d0d62043c0e4cb9126622eb2087c66523ca1ba41ca86ad14ae1ac4087866d0dde05240e48377148e292450f8a290fc229120e4c1490ea6072425687df227225349078a2883932dd45708a7503922dca3a9ca4916ee19245ef46ef8d6246d4051466d94ae16de318844d2222071c16d410f8cca479437483950d6246d4a8290c50146208c3c7870b095a09dc08740a395d2210c5c9405d801e004c61185b70cda2ec4318844d038e444411280a305aa02b488a8e8f00ba1ad4a8e40a3814654143778ba08cdb16dc3368bb08d1b08bca2b87530faa426441b466d8b6e308c009800f01462014346866d01465414377cac50dde47945bd46ef896205243e5468d8b6e2e82336d1e517c629345bd86498c4208bc0a484ad0a62109c046866c8b6f308c009800f014619242db8631089a444411281c70d1a1bbc16a80ad222a3a3c02e86b522b51bbea828bad06a62ad2346c631089a071c88882250a2614b425581490ace20443ec870b0d1a1f2442586ef0efa0b540568e8f07c6106487088ff17491df6a8282cb14b916de3248c230026003c05187b50b6e47943be45b78f6a028c296814910221f6c3ec91e50eb21ef43e6889b0de20f0c7258a4716ea18dc64685b68f9b028c3da84ab029214b440891e50ace1c2c42586ef0fbe44e43e68a83148e2dd4334822f0c5a02344a684271e3631dc37189768f9b028c8f287cd06ee29223e6c52d149222545bb47b581461ed4a8284ab02922ad48f28b6b0f971a34a4247b5814614b4255814910221a34a828abf0de22b02324cc230026003c05185fb0c6211348888225038e2e7464d864905aa02b488a8e8f10260172324d50505962e442b386488bf717ec3788b9a8efb05245d58b6b147a191c29886e1884e28541bb84388c9329e469a8ab28bf722ac5ef43df8a5a20e2051c0a30bf60f7c3248bbf0c6211340e39111044a1b8416a80ad222a3a3c02e86b51d391b86365950505962e8c2548bbb0d3a29f455b839b06e60b8c40d878b124e48649374649814617ec5dc83df8a9252749f891a123ba1b540a883df0c6218fc04e8b751c961df452345fb81462e4c2a486d50c622e6a051d191014517be15d8a7a893b42bc5da41c7a0ba4b8a051cbbb0de22efa007c0131846028c0e38a570d5a1ac459385ef0bf61924a7f851f001e2d1459b8a6f15b6127498d4649967a2d3c5388add07ce159425881eb21de1fdc3fe87d70f9a1d7c267851f24d117ee8da8b208bdf1ab459386b114ae46d40388b210bde14b4007cb1b163e0f9c2b2875f1bd21f6c27387fb14e6003c56f45ef968a2cdc5a491050dc1071e0518013184617bc0e38b4316c22d445a6952316ae159429691350fb21ef43e48b631136477c1e183e7164e47944b88b3523ce2d720e3c0a3163e308c00980a30bde17ec58e86491652479443387d90f921ef43ed87a70a5a10ac2b381c70f6a2caa0e3c52d038e54143e5889b16320f3c59247cb96662d6c4368a328f6b226c8ef83c307ce25c459341c78a5a12ac0e3924901da2a9ca7d8aa8838f2ccc55581c716b5192659e8b3f23ca139c34e856709562cc4a7d860121e22cec3ed83c312e2475c3fd85cb1bd917ee5949523164117be0518013184617ec5a18b6316a22d34254869d09ce17bc5ab842b0aca14b471b910301da1f6c55687a723ca541459a87e9146917be5a885ef169917ee05186f11655096631082bb04560962051c013184617ec8da8a570d62028c0f686490f6a052425594a70fbe44e45af8631221e0e5436b868d129a0dbc2f9920f0466296ca828a1a8f6b46d442f4649972605245cd8631221e0e5436b836f0c92483c3c7870b21f62e42324c42b14c62c041198565279d07b635887cb16f9028e35886ad14ae46d432487b50146217c0a494a70856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18bc9f185e90bce461412c80672082218215bc51304ae1bac5428bad15e2292432a839d25e2115c2b386e7108a1c149328b9c856317345dc429b815a186c88a8e8f21823172148c025258d085e1d380ad08ee085c30d42578cba08f41c294490c6a44042c442178bda085c48484d483e7278437287fe83e3095c611800700260ac40f883a528e6052c0a092f5175e240c5de84b10ace448432e847f222246142e5822504b2108430a843d0a22439c3ed839304d61fec0f9897d104a2f6a0f8c3490d8e2ebc5618be515e60ccc1488bbd0962159c647912110de211c0f88a8700e649b2148cac315e60b8436392f505360e9c14842b184ae2fa2148cbdb15e61b1c03992f1177a12c42b3889d0522211214dc6611586054c21d94bb26024fdc5cf861716f20e4c8e080ed0d5618ec5e9859b097d0a465ed859d0f8a2e7a12bc0070026095c37590e52a8a2eb432e83810d4a0a4422b868716ee10c43198c7b223a089412c4257a8b61df432e8ac51762547425883a508fe51cc88891850282089412b825908622dea149cab715d20ccc5dd4291a21a0e4c9fb425989164324885425788a243ca0f8c3a7280a0c0a0a3c65d231e435c88089ec800f004c00383ab29be1ab40a38dc9221e05045d78be117ca2f6c5de84b121b22e320e1c5d1168d051e0038a57000e004c1d586ad028e070c887866f0a6607c4a2386f70c3a1b145c58a49150a2f64215856504561c5a0e1c013000e051c1d586ad1b921ac488781410cde14cc0e181f197be2e2485d8bd683871bdc30e84b10d8a070c215856510521f6c0498bd8838714cc56482b115f5051e1d594df221e02865dc86f71775001e15b8be9056e2ebc003801305360adc0a391210cbe50040a7814109420dbc1d394470a064514aa7824309622e3421586530a221f6c8b880a117b61ad44818a4b17ca095c5bc93d7223a00a49f185cb03e22f4c0e186270d36169a12bc531085614443ef873d0fb61d643d3870b0fb21b2448088fd14962f94579808d0c5a23841db818308aa061424b8bd3078e04842cd93e90d3606bc1168231102e0bac39f41478026001c0a383a719260c0a0a3c2b72241024e1f38c8a800f0adc14d8013000e2fa40a39121175e2a4428191450962024c12b41478a06343a049d44728920e540a09084800f0adc5f482b7000e2eba02cc22b08561b242ed869120e65262003c2b70536004c6118007028e2a1c281914509622e3421582590726016404980730fb6437c27d4059872614c42588b8d16f210aca3488450fae1444840814102d205ac27d8af3116a2f6c481865900b231ec88e8067044a23fca838cdc84b3140c8a28b8d0a3e08f412c8073047a14c42588b8d16f210ac28f9469108a1f5c288814115e622d45ed865927c631ec1b5826f1121096621584b1280e05042c9851109c21f643e484cf0d6a40ca0a3c29b056e051a12bcb8d0ebe176c3ed8a8701271fec3d7842b0d92292c049924727c62f4a0c0c69f01da03d20a3cb8d150e1d7c3ed87fb0f5e12c42ed8503228a01cc35a809397b640cc149400785360adc003852d173d001e14d82b715221b24003809308561d7c3ed919f05ae2f841c98759150e0dfc525825904ae31fc0a34093856e2e32003c29b09620adc5488503228a004c11e8b8d0bb62b0c003940700e72a1c1ce8af2800f1d7c3ef873d0fb21ef43ed842b0962176c3648141072a09345438be123f60dbc1488b9f01da1aac6b084bd030a060427484e5017606bc3a0871b0f3a024c003807327ea0f4a148c7e70f5e1e9c24a88690c3e11f41e1828f052219e49fa85cb264e2f4a15bc29b00260adc15c835917622e3c2b284a1280205041d3944706de29344f28ba086b3004ca00814109420dbc1d3944706b22dfc2b48a3d13ca2e421acc01328020504250836f074e090c29985670dd620443ed870b107a1a845c5842b0ca60d6432f80a117a24f8c5ec435980265004299814110221c2c41e86ed074e511c3e542b980260adc1d3830305360adc15c8bb1171e324c414870b107a14cc56291e10c3a2f8a15cc013056e0e9c15c83038726472a15ccc9321c90ade14d801306060ae41ac8bb115122e3c414870b107a159415b8a4c86b3004c2db9446857314cc15c8b7f0ad2182453d8a3d06b20ade21585330d9218aca1082b70d161f6c88143598ad210ac364883b10661f54284869106b228f2304d44728920e540a091c30e16212ca4c42b98a661b2425886eb22a210ac41485db0fb61c2c1ca883d288e2a1415c8a4886070a6c181860917622b145c783810a6620a4385883d0d422f545f393e3217e2f72304d45b06070a6c87290550a6612c42b386eb22a2176c181954488ff183c31a948e860720a4385883d0fb61fec3d7853307021a845428bd127c60c0c5ec43598c5642f2181c3e705250ae631582b7a8421a2485e429b8026308c15c830317790176316808d04560df42118ce918ee017438c8609197a1ea43ae80e902e2114ca2b8491056e0a6a181d4bb25ea0e541818be902a64bd41d283a7072a52ec3639449175e2e345cf8b79150e292ca3493072382108c529884906de1e9c3ac92470fd21a3a181cbe9175e2e345618b9f28d2470407688470f7a49245f242b98026308c1ac82b906062efa234c63308d10c0ea5d8b8f02a65124a7b86c516f6) (ReplayFast.packedGroup 6 0x39e0f88059038e004c611948924b2039c0e5419d8de22dda0c2c6c7155e2dac5b88ae1096223dc3af418185d628a208ac49d16d9039e8ee94890572039c8f280f481f715c45c440f581ea4d1c5b440e7888a12743ee94a50a6212f42178ced013b12c42558b9080b3071c0f880131846522492c81cb05720dbc28f854d0da6095c02c814127f64d1407a84d5294a0edc0c084bd0fb61f643ef862d011a1e9c3ac87bd0e7a114c22a818311da061424b83c3024206bc3a1809d222e021c6e98027076a0ad4a04945704aa4d04116823110e2039c005409d8c5a023422a8653013a21b407684e514ba2ad49f188ad1579027632986c7099d01660f886d31846153428f801329120ae41a8809d01ea03ec0d8859126961354a528181097a016404682892a9e0e9c1d18cbd19aa34fc79c8349022a03640928d1519860c6c3f140f596d22abc5b58b6d16ee1aac07694a501e903ee2a686d3013a147ca448451214a469407d8061004a008c00e954f233a077405787dd033a0d7c49584be813b027404f8efd2a06008400f806500c61a1432c81dd0be113a65598b9d06662b9202cc4bd011a18b432986c7099e219c3ed87d90f4e1ef422a886d07861394a04805927b113965e8934112ca2e9a267cb91173a133c85d93e3173112f65128a49147a28ec25e86ab01e906065bf8ab1171606045be44d5947e2adc5c9808d288912fe15c849d00b212fa24eca3f156e12745c94451a9121142267cb9715664f9c53c40598ca618b41ca80590c3229e225fca39147a287c52286531159095e369854d0a3e522492c81cb05720dbc2178257028211f41db87db0f4e1bc45c58a4921ea2dda12bc2b90a3e10bc12b92752696352c3788f270ae110be55f8bab17722e6c5f6818117bd095e12b809d013e245c77e8021003e19d40ee842e84af147c25f954f074e03ec12b44bf85720c04378857111562924a0c8b76897b28940768a3a88ff2afc5dc8a4716ea22345cd447d970228fc55b8b6d172643d404680ed121d0c065c08a3f156e2db41808a7c88ef28a41ce8a1e88a30ae44da41cb971e2b145d88a4d08a247745ea81cb177e15948f28b7b13ba2e82228c51f0a9a15245bd8bbf1742109c2b286ab01da38dc2738be68843384c68a817b200d0f1e7098eb902ca401a15cc2b90ad2159c5bf43b7a94a1434288853109622daa0bac3b7078e05d40af8cc8878f3aa40ad8d02876f3a4477c816919b10d66a1f835902ea057c665435986b23a4a1c1c383076e05c40af8dc0876f51ec70843839d263c240b28dd4866f0cdc7088f0902da344a19bc33702e205d4659435982d2336a15cd50b1701071e0f8801304b2071a14dc6f11ee50966899926b227e06649df41c7984607c40e3801284af1c04626405b9e36198402d42378c621974226821785b619f20f7cd0927b63bfa0e3c1ef0c621974226867d038e089492c82d504ae0a6a0f7c3b7070649641e38217074a52ac04e81ef05ae0ae45df8bb9147e2db4a50808d1a0a1b9467c4217876e49641e38383042e0b5c02d8421046e2a2450f8a8314f629d4310808d0ace12c42988e951a0908de36482d708a21da41ac8427046e2eac5eb8a470ace12c42ce822b0c5a09621accae1146e2dac5b9824f12a207ac115856720dd08de1ac8a29147a0e7411b8a3a8843108453e405ba4ea27b49fd805b0b3111463648bdd158a2dec5268be30b3a0df415b4421956e2efc5dc8a3f15d22edc5b6837d073a1d521e3c63d0a9a225ca2e90b128dd0ede33083b70c62113433e81c7044a496416a86b505350ede330838324b20f1c35a83b685730ae41f7ca890a8e2a0a15cc6c905ae0ae432a83ef1756291c5ba8567096208ac213808d0c5a1bbc30043ef8de229241ac8b7687bb0ac45df43b7842e0edc541852b15090ede16b83492a3a3c6c1ee83b71e2e2eac5238b750ace023468a43b7aa3a0edc2958a4887bb2ee42958bba85731b245628b7b149a2f8ca6e837d05710f1e330863d0a9a40dc86389ed25850ede1a4835905762b845578b6b16ee0ccc2b38f9c870715240a9949c86b30aec364808d18e6341415b856706fa2ad2175c6c9144a28f451b8a4305c2159c258859b0d524764300424f96f60e7457041f180e6001c0a3c8f1002501ce003801303e2051c03983a525ea511c8c991210d6a093c12b8be915322ebc5258bbd17b62de4543856709621674316842704560966875860084af144c1db41ef848611dc334886b05ae553c30d81ef05d501ce009800703e2051c1ac851304ae0f4c127825925ea2fa45d78a4b16f22ef404685671a520a6c039425987062fa2127c3d30cba10c43198c1121ae20b41f983ef07ba093c2f0825887070e9c1ca8baf17ca2a1c32a92f1177a159c25886e7108e21143e487d70c022de460883e323be2e7a1acc14722410ae60468c73056f02342138892828f07c40038013056e0d648728513076e004c00386b5028e0e94a2392f5078e0e0c375845705722f445bb896317590f4e32e89ed231e3c6a1e3c6eb14910d660098007056e516c2898359076f090caa780ad0c3607bc9df88da86b3001c00981f1056e516c1d2944725ea29345f38bbf151218ac11586990a66508441d86b5028e2f745bd83038b3a194440342eb887a445215bc1f1000e004ca8e90e505360ada15cc65d0a5e)) (q (ReplayFast.packedGroup 6 0x537c5d1855b0a4e10ac26a418581ea0604358834a830303d45d680f50de62ec204ec0f5175a061407a8ba30d922eac55a80b50d3e0604007809d03960eac35886ad235a2b9c5d481c314f5072e07a8bab0de22ec20c2c0f5030a06045d64185800e02d46119489001d060607a86fd175503d607a8181030a072c0ee8ab708c21f643e48ac10e1a1ab455e41dd8396060407a8007156614dc55984e30abe15d427b90670a9650f455741cb8396061407a8181000e3eec0ea81dd285e1fcc37e8b9a83bb157c35694ff0a3e07743f98de907ce2e620eec55f176e0d4c5c941d5973a1fcc5dd41cb830a03d40c094df0aea13dc2af8fbb193e327435686b10692401427481d510120f9c1718b26830b03d40c28ac50de62b020c2c18101ea06140e5855f0a6e21643dc884103ba1bcca3481d516560e641f388b115e107760768b2f17ce547436582e3229a167417541cb92922e820c2c0f50302001c0e584eb030a07743f986f3174107763798bbe830b53c492c86f30309072e07a81810396118417987d88397060407a800717ce2e745dd885902a61efc3dc87a7108251a41ca94cd1492403c1e58b76830b2e845bd8a4d10b247a4807418181ea02d40e58b810ab212c429386c9171613ac558869f03022df442c80ed0f7238dc301887b0309072e05a818129be07b458d41858d622b8a0c0c0b501ea15d495040f5800e02d4611801301ea016492c8181291243dc8568ab10396289455b8ab3155e2aeca52934729e6437443640f58026308c00380b5236a0eac9048a570dd2443c6ed94cd06de182c0a086d523ca11fc28f83010962529428787db0eb206142b280f519da07720c2c2ed14ed060617c83250aca12c40038059184643dc0099489016a49640e58007215a44c436c86d70a3e183c2ed90e7072a06140c0836919da0df40a0847e864b001c02c90ad184643dc009948924b2045217cc00700b242b461190f7002602d492c87dc800f0be456180b5000e0edc17cc0b505f2001c5d786f917590c8697d88210d850be605a800709960c8419282f91fea2cb43588a570d5a2bcc543896117b50be62af94df0d5a114c5de903305f22f6a192c4cb064202d4003853d0df212f4019865b0d62295c37486ad072a0c9225ec55f29be1ab45dd84bd17b1132e05a8b8d016a001c37c8b8a897f149c28544bd87ce0be632782f888c3149c3af435387ce0752190c0b5000e15d495142f988561d7c6f487db0b164b620eac859244a42820e3cb8f07ce2f7205ac1c70d624dd41d590c5038e4dd41d586b1028e1ab452b8395064a0be40e386b1028e1ab452b9375072a0eac19286fd097a18c436b836f016a2b9c5d48a7b1cce2c7a05ac1c70d62051c3568a5726ea0e541d583250dfa12f431886d706de1a7c27580b506a60b841998461064229ac0ea8a7c864316740f586cf06422c843bd86c91029118659381d5176d02d69ba83ab0c621b5c1c68c2729fe1ac41a48a570d5a051c2ba8665087641d488c84f7268a32ec2308199031a065c91f80b50b023a2c4db90051b56393c7c644bd97ae2ca478b8a830d2e2bba17cc2f917590c961928ac3076f1be456043259fea0edc5f28bad15e22a145ec8b2b0d4a0b8432881eb04660c9429e8c89183a1fdc26543b78df22bcc5ed8a871cce2cb21a9cae915b20dcc0ea42f9828e1ac457882e106a629241be88f1165608bc17c835b0282052483a8bba86a71ac457882b916560dcc17c8c5f05fb295c54242f98f160bce3de885917390ae61d594cc84ab0ddc117808d0c5a423a0eac52703a907c62ba916083ab12c417181490571071e0e381d517621bcc5d641d5838e1dfc2ba92a30c6219740f881d50de615845608a4905f22eec293825516ee536c5ce85cb10b21efc3dc91710faa1ddc408887d17a2050459590ad2802251212ac4b10a4e0df48d7808d11c21f6c3ef858f0eb21cf43418187056a515c12a860505e60bf42d442f98aea10ec27b9019097907560e3877f0aea4a8c318865d03e229345f38ac506fa13ac1db8bbf05f22dec218914b174208a41a984bf165e42b40ea894485f3156425885270d3e13ac1be91af011a23843ed87d90fbe163c3ac87e50e7a1a0c33e8187056a172c12a82f90d850ede56281f1149a0df40e3877f0aea4a8c318865d0876468430b83b716f613dc1c694be89ab2eb434f90190ea62e42267cb69011a28ea25fca4d158a1fbc5ea44bd8c2e0edc1c69029092f4a0c8098aa4891352845dc41f1892e19740e38575254607c43798ac1175a158424e8bbb097a10c49668789091112f62b086f30aea4a8c5bb91af0e16096c1ca94cd165634d46498a84893b10ec88687b109132cac69a8a8483e3125c0e38be7158a2ec4a8e882b165e0dcc2448b7b03e22efc293849c89132b14a8e882b165e0dcc5d88be7038e14ec24487bb177d1226a8e882b165e1b2c5d881c717ce13ac562857509ee2e8483a90ed01da31e20f8c4890aea446491984f718ce41d40f8818b21ae09a4789449d896205248348a16892f1dfc0e344558c9622a2229c53d0a4e2ef2228c65d220110be7fa8aa506f62b0a1dbc15326010e8e26284cd1ced0bae35a8bdc8573419450b42579f4a393c7be41f18c8210ec33090c7047623641f9848481cf14f42938c6280b307c402c94ff01cd077651d852d0979) (ReplayFast.packedGroup 6 0x1c41180d309da054c33586b70d5e15d42aa8445234e18cc83c92eb0b321a1417d87f9269e13cc22e8d33070213ec6ce868f1dfe3f442048b4087030dfc9f58dcd044201b44818381114515b69a284ed81a6114e402836a81a7034c227c00703e71abc89241859e5e1652069c0d3089e06540cb80070d5e044ca8e90a5022210bc41181f30282521c5fa913d0f1233340c2444f800e1abc0698113214a12e440e883303460ecc32f8c7b0aaa324c3b040d3800e1abc06981a1034a4d1441989e10ffe0d5e37281d38d6e5472069c8230b2e001c411842f106e05049a28a0f072a1abc06981ef107644f435b8185aa3a13a444f90c50baa0d5c22940d383321abc33585750986374c2cc8d330d0a13cc41d8503227a1c7c7768063049a4e349ee8f0f0766074c18b85c5030a367427d84ed0ada113c069483b8d5e155463d865f10731adc1d94837833e20cc417881c906727b49bd9211234e4d3a417d27b0b3120b6209951d0aba158c1499075076d20ae5e48bef178920a69bd91a71efe1a0a412d51126f5208e00386af25451f9e217927906fd0dce1b982330be509e63f382791ce20c747bc44bd897a1b9478048219c3234640b68f10902b4bac8d24813a2de1b5c36c854f0c1a1472300d3290c01132e5ef8a1921ca132a3fbcc7b0cb220143fb4811893e0fe2404c7b10ff11fce7aa8faf04a2349a0fac7f303e9201630791728ffb19749df8682828716542c181428ff31a0c342865904a51fde342863508da4e2c14047f38ff207f23f7c15b1a791ece7d3836a8d4b033c35244efa11606840cf83b30fca27b4228937a894f129c3d987d10e2613bc0178f4c8fd31fa40b381791b811fa6659816319950836109820d1e8d1f9e13c831b0632394a3f2c84f269d1ebe018802f1eb11a960f6943a8d471b045fd87cd0f5e06020bdce0902f6342a001c349228638f435286a31c2236447358f9b19423dd408c901d00051f8e1a48c1f09ca1b023f0d4250526149c20947dfa03a277c73547d59c0e34240bd8fd88f9b1f14a2547cb885e0dfc11e95128f8b3f647d28d9b1a3a1eee1078d4c8ddf1bbc75b47b996ca268a3dacfd91d6e059c68947af841e1ebc09f8dc28f63450c8fc91408f5f05a46108ca28ee709043b94789876617866668fce89cb0a4ca8e855d08272f1c2728ab880f314649bd80790c62127c20985e1010e197c3c442fb8692278434781ef83de50e417d47a989be1acc41745afa14a49ec0cf81a109be1064359919707f2185c0108025054616bc057479da14a49ec98a91d109bd1e2e7838eb502b2383a3c4d23721920eca3becdb51be235247278df88ef736cc6f7831f1c1112f625e8e1285f70bec77f477989d21a3c3f8477799721a3c4da4537851614da29dcfcf0a763e8221ac4350a391dc67bc8fa1051a3652154c2a90ef227b2095c12b0246386a3a7c1230e9d1da6095811f1cb11d869798eec8ebf01241dd88d88ebb137c3aac6b307f11d4e698816d1c591d3e08e8db48e37243470c46758cea335a38cc26904f6185a38bcf7317bd1c562898d23090d19461f880ab090208ec328470d817211d494741dd9a3a077476047059fb238440b18eb68e0300841fc409588ca233c04a46ef9c9235747548e4f1d411bb652f8c7d15091b0e60f868f0d83508c360816902ca32ca360cccb02f63702300c2390c020a02354c3b70d1e36b2352c3490d4616844ef8a5e8d473ebc6d18fe51cfa393c7c0438387061a3e34782928d2f339c6df90171ad11a1e74b81651bb104ce34381328d1f0edc2b4951c8d170a4c29684e882e304449e0415f8d1605c40af8dc68d1738cc0ac8ed28d0f11c423a8da68cf334346b34413834a068c0889486881b1b04a5e440b8826102c82f840d208919d633a8caf02b636f233ac16d02b2331a337c4b707a1104e20784128cd33acc6628f048c0348e486a82a882531d3c09486008cc3018c057465181c600a231dc02d005e3792027c475009d186e013802326c60fe2304d1551685181658d8b8b19362b8a2fdc0fb0bf615a461b42b18ad20ac2300c6011e0d180e23a84711af9180609181271bb9104e20484112091102e2058413208d17b65588ac50ad22ada2f0c49f0eea0ecc07045d1820e35522dbc9e317e116a601e803b1aa9169e1d981a68b133c3475d81591c2d156e62b931e8a172ae46968bcb17062ecc5918bf10a1515669a789688a7b044c29e81a08a8f3afc68d81611c3514f608983ad29d513ee7ea8e751f4613ec6cc42fb92f6375217ac2fb1bce0bd4704453b9b2a39c47278f788a6f0a3c6b6450f9d7a38640b08d188a1710ac49a447788ee293227dce4f1ef513b66b18e4d1dce000c7774185830a3e42272c33315d5135607684e884af366c12b8e7889972c4462344bd9e1605b468a446196560ccc56c445396ee0ccc57043cb881e1c521dbcc6f17150d4e7568e0702b23bfa1a5c40f09e10c963b0932c860301943b842f99fb23ab40b28e0685e740a42648e7a85db3d8c6bb42eb9d86387c0b08d1e83db033caa692c883bb058470e41cb9bb6004a0e1c13521a21a0a0c2cd891cc2000c7b841819bf233dc0b08ea481eb0144a9c40b582c238fa04ec06721a10166276808d149d001e05a809d01ea003c4888007013a03d402c913081eb03d45d680b501ea2dfc55a8181030a))) (q (q (ReplayFast.packedGroup 6 0x6042aa851d006a1ea20c0c0071046013c2c884df000603443578633030201ac20c84150f66447462e84670cbe1f9441c81a6830318cc2c884df009203440d886af11fe375c7028225043a44742da8c5d0c264c7c1b584670d6e0ecc65640d3a696013e4118003009e034c0a9814f03020e4c6dd82cb05a602bc228916c8303208c2cb804f01a6054c00386b71046000c40a86af0aaa070417d845103010706411804f01a6054c0038003102a15542cc84f325d641e4222851f0d6e283c357866b019e4ee44ca8c9903da2494168826d1bae4a343f284290cf6354c006839501c2070477f8d891faa3f747e98e2908e6083425141c181d207040b78e0b1c1a11c446941c185ee19e445340e99e1605bc70940d3800e013c35b882300062054357819f211613bc0658ce3103a26d41e68cb90aaa1a3c2288392809f208c2cb80031046013c217838f000e205435780d3227a47240f7859909e613d40748ef70d6e007a074c82113c2001c35786b701d106162d4912322d21cb423a85d081d3007c1db82cd059e11c423a800d1852365a069c0031046013c003855525d6166427980e901a60606a018431231e536c2f4910a81a70e3c00380031046205402792eb0b3213cc06986af0d6e0bea074c2d31e55034e0678f2b2771013e1c78007102a067c0c2881d0fca01dc2fa855525d64c6460883ed1a9d007e1d98ccd0ffd000e0698007003e0e3c1c986af0d6e08f4027950101d2000c0228111214a06240c88c1f0d824f64347843d1e7a4492001c0070d5e4494074801f071e001c0279501072608f435b86af1046034c0d981b10c6a1fdc8c282812696120c2c984f30d0a0604110806d00861aa400183610d8103a600386af224a001c07490a5009e208c0698189003e0e3c0c893d9031e01141c9827b04ea540435b86af0cd646148a181f50382164c279938f03fe343c7f28eb71f3630846c840e9800e1abc89280071046034c027934b003e0e4c13d8275071e540435b86af036615d43358833230a164c9c68dd30d0a197c32c825304ae06340a7851903824e9c86980e91a1e401a12bc01f07264e3432c865f000e0e3c35b868504a6208c335804f2a021abc2ba81e1078e135c074c2572a3a00b4aa280e91a1e084469d8f9b1b2242a47fc42579c223834486850483c35474149868f09d248f4aa2404f803e0e3c1c9823d000e1abc41180d3036606c42c8804f04ae06240f0425781a6007c1c78369009e034c4118591003e0e3c1c9823d000e1abc0d981b103c3137c89281818c6a17f4342404f800e1abc892801f071e06040a5815301a6146422d8007104616440c484df1102190c28f808b03520dbc0a081830e721fec1f181b126960e4c13a8915088a06cc4ca818b031a09ec35b86af0aea130c342918517ea196440485cb0832231c1fc8d53038207fc1da804f04ae07842dd86e517b90606069801f071e06041b4c19128e5095e7f08fdf1c123e4c7f180c5024a12dc1e541c1aa3a1a3caa286ed1e9213546a18d448303001c0f980071046034c0d9859109be10d40d8934b003e0e4c13d82750a3e1adc3578575098619ac9c686851066461432f865911be106446381a721a60fe46a981ff072a155494683b5088a0384027818103c2095c0e080ed0bd9095e14c8e68838307047fe8fed018a102425341c187a23ac473181c11fd507867368ff1200a046433741819f2a3e643b4866e809f383c6a38e131bee38342078299016e013a070d51d05260edc49f84e8803f208c06981b3000e038408990a50312063c0c886af0fce007c89288830d461ec409581e1199904ae70b8ebb02ca404200fc0d301c206240c887e7214a208c00384c3003e16444e981810256095a00fc0d301c206440c488230366007c0f0c3c106d1007e003882301a606cc0708045031210d40c886af031e429408981b1085e44942c887fd0f621a140ef801f08ba1de42f0401f8d0a06ac93a801f03c244b21e0c23d23f1038622780e101a620141c1c36b031a0d92070c0e10f9619ac41180d3036606c40038383031a16f40c583c10f9a374c2c986850a2a13cc51184830bd222421e0c6af036606c42c884df0d6e1a145fa8419182e333429d438381c21f2c06980071046130c9a589d303021d3c12b85171a1e077212bc20f12ce15d42c885470a1e1afc20780c511f24e920e0c40f2a75038641180d3036606c400380e104ae114c003882301a64d2c21781c084af4eac28c8c7b0cb24c745859430838306c40d980e11066145c17c85930d0a1ff42798c1709f6367412b877d0a0a059423a8d5a81c320cc2c884df0d0a20143fe8c3b118e106441885e50e01034e00386af224a001c35b80d3104605c42cc40d381a60384a92838f02a6001c4118393102a1adc3578dbb10661fdc2aa8bf7084a0656372951c81c3001c3579125032a001c41180d3071e0e4c40a86b70d5e18d48c28381038203821c0c5170706111a0e0c2751066068c1d386350222011411e86b71ba616643fc9107264a07042aa845d01120f020cac0071046034c1c78393102a1abc6dd81a1224a001c35b86af0c6a20948c280e1936a32e43478dd3220d034e00386af224a001c06986b70d5e208c276814f0296054c2b68381032e065498b80e10b2e15548d3859905f64c9422e891a8703208c2cb856d141e) (ReplayFast.packedGroup 6 0x11fc45585710a5604a6255856916ee33b4524405d916e0174550410daa3a3a7466680cf0979034e0038003001a017c93d83810eee15349bd8171033d02e6a8e90c50bf63a7202fc599001b001c35b805f000e02e43578035021a003402f818b0172001c3578035231e000c09481890dae03d426f86d507e2153c978843b11b20e3411d8f3c80bf001c05c86af001a050401a805f261a07cc84b89f72a3a4a945ce894301a6054c1b18bbb2296157469c40d3958203b457882e1000e1abca8e836f00060e345958399269214842c0849d1d39017e00386af00bd02e6001800702521b540c294cf000e000c0c2800d02521b5c0c686af006a16f405c91a102a60e34359875113ee4a84a8e8ccd218a158c0698fe68173001c0068185031a1abc001818909be0c0409486d7006a062c2a781d506c602e488b93d70cbe0acc9d98c5c83ab1acc4084185800e1abc001800d00be4c3427089f7212e4a84a8e81850ac64a948d0871f16ee124c581418593ee4a84a8e92a503aa2b02069c4d51c4d017e2c689f6801b000c003805f001a1abc83a8129006a19740f081c303ea1f8c069810da5fe35944fa40d3821a034c0c2838c821b04340c790d10ff906160c2809d074e424a0c2d075234e153a069c65d0386078435780f524b2309c0da810d09be19440c283b305963c52006c0070d5e017ca678035000e017c0fa800d071a034c086819121a220141b640d3800e017c18087a903ea00341c69401017316dc05c400d800e000c02f830101a600d40f1925903ee04340c8818f21a218046e9851d001907de0019259000e017c18080d309be1ea401a86b3232e4f741d9800d8b6e00320fac813000507ce001800702521b5a0f1c0f506024e5c95a89db021a137c09486d70d5e033401a81e3071a4e0c65683a70042027402741e3a4b209bc23188290cbe169a02fc003000e017c3579075025200d40f081e303e632e427289b483e7429493d81a1033e137c94d835f0901078e36b800283c319741e98c272876469c0f68b58825318c4357803481f31634611405f81f24294001800709861abc26d84dd03c600d4094866b0c621b5c0f089ed0b1a104c334878b26ce103ca9787d30fa21e843a184a5035e017a0f0c63124b209bc88d855881f3001c00181e10d5e1acc01a81e324f603e426f41e38d5e32e441689b481f3434c31886d7033e068430d81e3071a50241d381f300ce032c9b280f883e71a1402784190be2008433041e38c62067c0d0925907660a9c2d7896c83c3067c0d09379040e15649bd908b0c7a20a401a41c1a3ca49d20cbd1c527f5061698481a70ca2137a0c0c1a523ca4dea069c6b30f39033e86283b709d21bb41b9846081734a84a8e92a5178e194c37980b915e2427454240b9908a1f5c3798bbb10ce2e72006c00d199a1f82027c6850d06106432c83f8806b1dfc19c400da5423a74a8e850b08561bcc5608b2b187e2bc2001c035001a000c0c483688007001c3578823001a04340228003009e44949588e42809f001c3578823001a42940868113008a000c892804f032e034c9dc92b11bad013e01a800d214a000c40e80cf07820daa01ac007001a00d40c886af031210bc1c790a50226013c175819517f5013e003800d006a0644357818f0312000c068842f071e208c8528113098610d402781810256547414991570dca14cc815404f8aea013c7568fdb1faa3f3c6c480b900ea11d40fb404fa24a5474aa284d50aaa387c8c7868e806b001c35780070006003408890a510460e3c0898035032e013c069c9e1032a1ffa027c0cf290e44f438f4035800e000c00690a5071e10bc892811306a6207425c951d019e10d4aa284d50aaa387c31981ed0d1e19ec888400d800e07cc00180071046013c0d880d1001a0e4c1688271006a444428988c710ca137a01ac003001a0e4c13882d1000e0e3c35b804f2a86034c06888230d5e00d4a8086c3031a0784210819501af05ec7f240358362164426f8f51118e3174883951a801b034c411804f0362001c001803501ae13cc00690830a2619744328dd7223a44441bf83d309064efc0c581dc801b208c02781b10006034400380d709e6249401a80d30d5e06140c6832f001a054c0f091fb06fe32b43ea400d9046013c0d8800301a2001c06b84f3124a06140c6832f03161abc2178279001a3f6c7ea8fcf1b121b9423a8afe801b10bc411804f0362000c068800701ae13cc4928185031a0cbc0c580d30d5e54741db81e300920034702821d0381078eaa284d50e36387a0c2c007006a034c35785170d6e07840c0c70505f205ac0be8dc081af00d42c98822806b000c02780d1104606c4003859109be012401a83ed11fe381411294db22224efc0c58ce30aa900d60038823009e164426f8049006a06340c283ff08320fac20a80d71306053c84640d7800e208ca8c86b701a615d43578003098610bc0c08fd71cc2381c7e880d7096e21320c0c42f09d254743f881f50596078c372818083eb54742178ccd2a8a135470b4185800e208c0278591006a063435b818b01a6137c024800301a206c42ba86af0cd6130c47f8dd7124a38140ff8225043a0dfc9d582790b6a18ec98f840b030a1de40a981c0830b3f5c6848fdb1faa362414c80b303090706a8e8ccd0303261caa24035800e208c027859109be)) (q (ReplayFast.packedGroup 6 0x49aa175c99b1c6a26c2170c9fb133e27ac0e289b2859f39cc1d182f2859b0e3c1398390859314d45bd42c78ea63c92161c3e713910b0659c8996825304a457142b194da2a3c53081c5151505b60b68d20854f38e44e5429b8c1e184c33e429982921b82149c08d120d0a0621f851c84f726b464d899683c7273c0f189d084eb2f945798c9b1659017e98b805e84e718d411c82cb1f9a48ea049c0930fb509c60e2899684cf02fc0c142578bde28f2003c0071a51093e139943284930e6c4d6423d86ee192211dc6af0cd908860cc8a08841b15dc68341f5823a07d20dec25f0379041608f810483ef15946f441f5840a400a0f9c52714cd07be1bd8b2a83c71bac4e641e186f218e20e0c87311e5065e1bb868c830b099c8264181844a1f3a0bdd2d5062505c632d80d6829f008c07b4005800a0b0209fc3911e62500412441299716071458d40f1a4e203c2047c08f169504560ad8cf2821b4b8418940ed841e0b0c8af833a816b34f405a8eda81d318d432d8855287503863f78f3281af1a14246868281a704fc65a81691b85033e34180b98d0a19642f84087a1960fe202fcea3029e00a202ec53705d9001e713816d1e41000e00180070d6e0d2202dc40f22920d2a006c4f309bd000e00386b700b6017c0c68003000e003402e86af232201e40d881410316479405c94cd0a324694a8e8115010e108437280d6810f16449df848707da4e041fa83f1282e033c5e790090dca3fa202fc003001a0174003805b0362021c0e080e9234a06a403c91910d5e017c360868b01d9017e0038003001a0174357951d232201e402d81b1234a021c0e080e900be06a428f859101da1fa407089d30dca1b4c0698191074e38c426f8e4107da4e041fa9313179e402414d8e4b1fe503b6a8e86c709d20a4c78b84ab0a562bc45bb8ac114920b8404680ed0d560df4638873b030d017e5af838d092e02e4295805f13a503a62a6863d28b9021e0038003001a017403c91910d5e49645af852b23ca02e49458e9c80bf4a2c149405b80ba003400191c5021a016c0748141010e001c02f927b00f24644357951d022a12f40f783a7196d045627482931e2e14ac5bb8ac112f22922086c08724b2000a074c087000e000c006805f24f601748e2807924b2502c02d82d71972168c20086771e2d021e0038003001a01748e2807923221abc05c8141010d02e65af852b2a3a431474e8af1173a2cac5bb86ab05c212ac1cc94ca810f017c003805d0d5e1d6c0889325001a000c8e2848726f6001c02e86af0006003403c8b5f0a5647148c8882f197226d4a8e84e905261b9425590c515e22cac5bb86ab05c251b203cc44d0c6244449758513044a01e40d98865118e137c0c7848680f311343189111044a144c97586af0b3213cc61487071c0a30f426c83f5076617c46dd90ac80bb000c006805d291212ca02ec115000e0174043818d0d5e0504001800d036246948f28079299a02e4a8e810d0b22477436c80e906de10843458128821b02e40038003001a0174043818d0d5e479403c94cd0282164c086851f06de04a2086c6d70c1e0e0a05cc00329fe000c318805d010e063403c94cd000e00340d88189022a479435791a50366147c2c884df00924e0486d9117021a547405c80e9019f34548028ff11c2612dc2674079800e000c006805d0362021c08a91e5031a1abc8d2807916be14ac067851f0d1605ec2c9892308421b942258c0680f3000c3188079071a1b5a03cc00700ba021c0c686af0316450c03c411580ba021c001800d23ca1462043c00d00ba001c00181b1234a021c357925903821b0c2c8854d022a5004a8e80fb0d86147c1ee80b90ad2038208ac003010e4964006805d03825004006805d000e000c0d891a5010e1abc36185910a9a147c92c81b32a3a02e407086e501a6064426f8049270203a4086c1df23ad03a63ee85690229038668a8eb902c2384a05cc68f01c254743768477073a093c578808d0d7e34fa043c0070006003402e81b1234a021c35780b881a7382468581611d5d02e6361851f2a3a181474e8079017215a42958b5f0c62197c34182cb071a125c1754087800e1abc006805d0362469404385912a3a18148628e9d0ad248f427483c6810f00342c9851f010e033e5af852b0173547430290c51d3a2bc45ce8b2b0d5615a489a82e109560e640a49466810f000c02e800d0b26153493a81ab00fa4f7403cc3b32a3a181474e8ccd019e15a47f3405d800e1abc0038003001a034c0a0934500be13cc27a805d00f20bec0c2836f0a3e15340b88087071204a2043d34516be127c1c69465010e198c8048cb105920b1c5114079801a165c00180d3001a065c003805d00f2127ca43811103020ecc02f84f303324d142a680870cc60fe405c4079832e18fc9a28389299a1b6c1ca851f2a3a03ec07082b101d23f6a02ec00d000e017c27a84f30006034c9a2863100f20bec0868361283a01740eac65f1c0a1a0a0c2c3370d1e109202ec00d0b2e147c0698007000600349a2807905f604341b08389238a15d4a8e86c7097a0edc34786ed01c2194c1ce8477049e22ec02e410d800e000c00680d3268a01e417d91c5093e0e3404393dd196e043203cd1c5032e496403c4129aa3a11fc45585710a5604a423e4171a68a0bec1b78141196e043492c83dd2a3a) (ReplayFast.packedGroup 6 0x2174024804306f615d43578e8f221e11ce1d5800e86f70dec07ac90308e653fc2a480f50a92014c27c80f880a7014c024804500ae140426f4473a9fe0144029805508e6015c5118043008a122c0cf44938cb6185a245c85d00a601440248045039606d2239c85d089f487400143d18606240a1d4c3a907a110f637d88f2885f242c37a88e687a3554450e94e4876b1bdc49b438b917e223c0f589588607242c37588fa845708ac181437b91f61be4473437987ce26021bac853209d098e1318fbe826704cc6d64355a2a62dea199c3d11741098e6c284731f8908d652b82b911e208ec1298665046a07bc5958a8517b20a5462f82b50f1a38ec9dd423584a60ae44788a5704c60bc435781e104760934199814706aa0dd437c86bd165a4f145d78a870f8608d4245437586aa098c178824d0df22cb49e286cf150d0d561aa86f916590d560e2837b173d0cce12988f11c5626b2131c003131a097c1ba82628573094c11d9131057254143568a5706de000c4c6825f04c726b436789c883df27340f78be484bf2734199899284770e2c00881e18d5a097a077c8cb04f1004600882630cca03bc8848b1881df295c07782530cca23c45188b2114d618b4364842704561ab43748b27072a200a008c01101df19943749075033223aa008c6af14ae03bc131805f04a608ec0f08a3f14fa00444e1423b96ea29d489886ad06de0a545b941e18d96017c129842703c22a0c19b8787072e200c3568bd683c3109c1298665226218c411d86ad0dd20dbc36a83950a3e07843c7870b06aa12b440789c486ab2ea414a8a7a83c30ba462f8c7506a903be077826316f22ef43b187570d96292c117862d084e094c40191fe81df098c1bc825305d21b341f886650d5a1ba43578a57072a10bc34c86f9028e03bc1da851f03c2262a077ca7f148203bc5e1442f94922f640778a8486f323c4595837911e215d435781471359098e9ba842f11e23d5c13143798df22c8a131c3b111e21ac41bc83b1085e0e2c227843d18461ab4131444f885e23c412986b10cca292c5bc86ad07223c6c4e78bdb000602340f588cb19e110f647882530d6210f462f9139107e09dc37c844f173910f6478843c89172cb45bc8bbd18be44ec8d7443d8df22caa217c38b056a19946d743d782921f0a1c5c42f00bf1abc356866b00be10f41eb843b184619941f8825309160dbc37e838b17b1122e30690a687af0f5c21ec2530cca15d40a386e9137e0eac4d681c513990f5e038866518461ba424581930b19017e33583f100be47941d7c6fd1845017e02f82e18d5a2f6202fc5b90cd60fc428983af06de29244e6800306ee2cac35783ab1306017c17084931d0e0f5a1d7c66504a60e2e33586e914ae0eac5428717052a2caa129ca5704a61ac457886fd0939094e358825315dd0b8615c83ab262e4a7c1b342538d5a094c12fd18f08621994a6d86e9234e1abc11292811f82435a129c6ad0d621994357825f29fe18c428f86e907560e2c2ba85492222094c00989a10b962694170899d133226ac255897487171ac4357825f22621994374839507560dbc31886ad0dbe13dc1d78ad906f22b9c5708aed15ca40642ce84a918b22a841c591a32a0628a44cb9075011a063467285811a7d0fa62558c5884bf097c3588af284c7199437486af0d62098a12fc6b104be12721e5cad906f6265a131c25304c50ed635783e884c71abc1f8910f0d5a19941318c1b0b2648cc8c7855484c741749d18e99079617c416a86352221097e37c8af084a7144c317852f230a17a42f3825311fe0ed42cc81990336410494081390eca038c46d843d04c6097c8b590d7270224a21f8c3f1085f23c424c43f191e21ac444f842f0dee273435783f0893b1ac43578147132d125e8259386892742c4641442f8aea20aa1bac9cf085e124c1ba89ac892710bc4c9448d938a11fe4e886f313990a66298829888fb046c94a42ff898e15e417f447789224e42231c01300e644cc00143bf80420efc7714227844e231a230c4611b2640042398ffa88c311846c584711b19118623a8f6087bb0f747fb445b90a23562229c4ff0b05114627b858c84b7000c4c941f3829207cc12d86950e16256c30385ff192d0d761cc825b0e16256c30385ff0f220d72227c53f2441111e00189d08397000c2ba859109be004c0e5926b00e50ebe57583af179510fe0e583f4849f107c0368227275907b635281ed049d03c60788818886b011462a4429870e000a212c6cb21d110868569251148510560d1819f02260eca1fac3f500e5104e0c69448881f284c4d381c513dd0e7e115822f073d0cf608e939b0679100609a831081fb1adc07e43f58006262407e43f1828e01ca1bcc37914f10fb60cf81a1076202ba1eec4c9098e3fea1e8c6eb17390f2e20f8c5d249d0f1e7bb82d487833a0c0b843b78d6a02b472a43b58cba3e7a0fbc3e703ed0e8e32792e4873b40945ec43838c5e077c33e4381887a490c014437fa07640bc25b8e2686fb028c590437994d6297c0e28a8486e704849c84369825a0c4217dc6b1137e0bec4d6427b84f627321a9c9d10697272c37889cc86730e1c49c427784ee2c6219bc61f0c5a291a13bc27716ed03a632d80e92a050bee13889cc85f31ab44e442f79326262c89b89c6850b175c14242f3a5560c42176d0ad253e)))) (q (q (q (ReplayFast.packedGroup 6 0x4d4c092413b9dca056c67741259982056c7284123a6a6068206cc02d019204d4001818f036a15d402586af06ae0362078c023258d03661788d411d1a059c815830b060e3d7c803820b016900ee01d8cc0816b036c18d811d1d562c3a029cfc911d2401a01dc1671cf100b601683cd0192063c01d831700a6064c6f0831b063e1b0409d821d014b33cc0b08df48097012c1b3801280a736e40b08cc08097000c00983f5086e51240a3813e80770f3401d81931bc100ee01683cd0192012c02981b50aea063c21f8c1f1b72130c37280db00760422029c3cd025e04ec09e8db90d8202d406d8052809700b41e680d902c2012c097813b027a330436080b500a71afc19e82f10005012e0168161079a03240da8575031e10fc60f8cc109861b949ac803b8e5e1cc43ca87970ade05241d0402d879a334c6e5803b009615d40c9818f1bc2307c724802d26b202d43988797087e388c37284c30ae611c426b89fe8097012c50083cc8097372c66983cd025e04f472480b5005b0494072808b079a032401d817903ba05840019359183e0bc439784c70f0a03c4016813b03621b0492d90c3067e07d4754820b1d423a7c1359296805b039404582f100764d6439487252552463439787850e5a00f4092817903ba0f340b0802d036a15d402586c1060a014c74f8edf24ce02fc76a404ba1863aa40148edf0426012c206403b81ca022c1e68161062e00ec06480a51bc2048c724831b063e1b04750813b043b5484466412381ca022c01d818f079902960c983cc8077039404583cd02c206b412b81911c92087401d83170e421cac40c84c301ca022c1e68e0105064af201dc0e501160f3412b81ad02c21b0405281911c92048c390872b0076206405a84c313ea0a0e2ba843e824703940458c1f035a27e49be403b82c20c7475080b300760c5c04580e5005a1cac8ea88190fda048a10ed37d13f23b72091c21d1dbd029604580e5079a388c06886c10246095c0d6806f016600ec18b8161005a307c001819113f2392437780a51c8a35fc39089ff1db2172476f425781ca022c0d683cd02c2378414786c104ae0c6c724812f0506039404581b507990a3e04580e51bc20c5c0bc81dd079a058409d800305e20c1474f828f28563aa2147c0b3051e082412882bc84af022c0728de1035a0f3436082570507034422f8e230cee1eea12bc0e501160f340b086c10636392409783191d42048c2ba80b300760c5c016800305e2095c754892507fe05ec14494010e1e004c39084c309e61f4438980b5066a13c212bc0b300761eec107828f0e1e1c843c1871306860ffc2ee8c171dbd08764ff84c32181030e06d803d0186360a00dc21d003500a6112802882df0dec0ae816f1b89004607a81490a620cdc213801106ee287c12b94dd277a0e6c34886890d2612ba12bc0f500220ddc5238a1f06a23d5c1b782830841004607a8439053200443258647047a2a243578256802303d421c8299088a2a0c32a865729ba00445c444398a62109c0a48439066e291c22a8a1e850708cc325842702921b2c9fa878d0fea1ac451440f5a16a272a04bc0f504721904141827f012e075c00a447b9c72116e4de842319a22734503845b0d5a1abc4e4867f1381116e4de8a0708b6270c8da89c50abe10f222dc565087b1abc4e042c3870e1282110c2c31379085e32e8633042e469a05cc0b918f5069611081a4886b27b49c1819e87a30ed490e83d1173510be35b807887a30f4419c83b487a322ac5d043b5800626fa1d4c69d0d3e1a6c566438b8326160a1c1c6b1092d0e06506912f0d0d0dee74b81631bb10de6a828002833b06745bd4375a46a14342138b6886070d140eb830e85db2b9458e8c9b1739093e6e9851c8033006495c400f801e093a16cc00f07010aee007838283ab003c0ea42ad801e1dca04ac00f01290a56007847a847f003c47f41df801e077a0e0c00f1c0903ee0078dd681eb003c338406d801e2fca02bc00f282501560078e1480a7003ca9f4051801e25ca024c00f10c9011e007823e8087003c46a4029801e449a00dc00f11a1006600788ce802f003c014401580da003e07d86ad00ae010c024848701ea217400b80150032006c0079477125e000c3588a570672541445e8887119221d415d804586ee0a52007c045001e308a022c0fb00a6011c2af82ad00e20112023c0fb0d5a015c02980f510ba0144023805512ba000c3588a570936541416c888f071621e415d8f6881f710bc007c85d0006015ca8280430092121c02980190aea003c1c382ec80af014c42e81c100e6015c24580430092121c1da893a80af1ab442e80530382122c0218049090e03d4028805500ae000c007847307523d6ca2382dd01f623bc6c340458092010c022849b06ea116a156c0430092121c07a8933008a116c02980470d5a1ac41bc898111863e2418f81eb140a0ec444c41c181ea15d421e40fb81ea0702029c6af00a610d40248043090e217400180f500a2011c00a801b00aa015c24c859107a20dec36a91b7009a182c307809b07b20c0c16f82ad11821504a6e813301f51266029804510ba000c00b80150032010c0cf83d12a0a165c2a481571b760bb2217c42f091703d4479437981ea25741bc893286f703d44a3894f0de2252a181c0f512322484378891c81eb0dec18180f486f7) (ReplayFast.packedGroup 6 0x40c397874d101a073c0dc87b70d42205c2838b5480ef237471288a110323e04397874d250d008e01193ef01ee222c1a688dc805b01dc00081a1001227b40068003288e013413780c7012a15d40d8804b0d5e00b435b834d04320aa4892402d8012031c0018001034200344f6826f05e20134a2380950aea012c35784c32a561adc189951d005a392475b815b01e100b6372802c80ef002403b934e812b06d495e813511b901de00489ed001a000c026826926f61904240914b19064492029d2b505fe40e2016c0531d1900661dd83be801b00240008095001a00640048095001a4d3c4f68003009a1974332912480334dec9a7843113da000c93c8641018e061401881b1225246c47a8855b061d00360068009005a00040c789ed26f6190400180770472031c00c80e3026a06d404b857500d6012c35981f90e2209b4155400d801227b4001804d00024dec06386110cce197c04a818f001a06c47b7400d800619040da80970aea432c006804a812b000409184b880ef47dc14f93ee805b00b40c78370805b002400080c70342000c0168031836a4af4200402d8aea1adc0254001801227b49bd8077018e02ac001819303360134a2480b500624d3c1d9802d1e6e394404a84b9065a3bac1818e51062e10c4915874b1e5a036c79b846f123e45ac24284cd08060b74084931d1df21cb41848203018a000408e8f08812b036c18b937b086227b432080c72a5609a413788e31dca120477c94311e5a00bc1048f29018a133408284031e6624b420d8117023a3e1c1a28f08805b0024055800326f6031c03b819313da01340cd80b5289200c41d9934f086219040ac802d11c650c405d809511ba0c9c6fa40bb801200c49a789ed26f619040168431018e238ca188269090209bca9580ab02b201dc0c98003009a066c05a944907660c5c04a89151aa2057c6b78db90406100c08d80c2812b03f435b80e1071500b6055815d00124dec0638077032627b4001804d033602d4a24803107660c5c84382f1049a12e40bb80c108fa1cbc3a6832d1efa4a1c7a9830904da3f640168fa4806300249bd80c700ee02ac0c989ed000601340cd80b5210e19041d680ad054a0a84151876b27de025405d827f097205dc18481d701e64dbc1ff80c1020e00f40188eea820f00fc0188f09063a0582018c15d1f4a405481185871fb200c443140c19cf2057472840bb801202ac0c9937b03361dac15082a50512000c4f6824d2a561ebc05d803f018239447428e8d1cfe397c0ac857f081236e443183071cd5030600182f101823be47918f2d1dca102406281b7023a046478483071bbd030600182f1162a046c083820301821d9c9438f5e820f3d0c7e187471f6d03060ac803f0f5e000c17882030ece4a1c7ae8f591bd615fc204830710c63d3a05dcf3b1ed6395c7758f851f1e3e2c10480c1007a046c9ca857f0e5a04942618caa815700244f68077018e4dec00181930336013405580b587da07841f840ab815600240c98e9b0336392408d803d1dba27b4001944926f60ecc84582a50ed63aa458a8ea127de3b4404a8ed5040603542bf9395024a1cb414340ab8012066c724937b210e3b740c98e9b000627b435880ab06563ada055c31705e20cc40168ea904da09bc187402d82360304107833b0f021e0c3938743020e410c0d74009822a04ec09280b5005a4d4c72480ab1d36000c34b83071d6e049c1858e9f0416334c05d82f1035e1cfc3a087430e4e1d243c1833b062e0c740048ea0824b04e4092400989861acc99d829d001207340ba413b816a3b74055813a822b02d40558e9b005a000c34b83071d6e049c1858e9f0416334c05d82f11d92045419d87830e8606bc76e813b9d3615fc76a411586364d4c72440ab805a032409a80ab036903c61788331023a041c397878521860cec12e8ea9022a3a8414f8406815700b405a81930192000c6698575009604ec75486af02f203249a981931d921adc0ad8e49007a03c46668367070e512418382d705aa04fc75b865d03fe089405582d9023a3b5476f80d5258a1044381417981924d4c0c98ec90d6e056c28b8edd015a1abc0b0c16115d104ee01680b501924d4c0c98ec90aea012c35b815b0a2e3b74574813b015a1abc0b0cae30ad22bd20adce49026a0c6c18f8eb7043a3a8209dc0b50006064c76482b50aea032402586b719a6297c1458ea125aa3a7c1288a2904fa0e143578ccc822b0814105820f1d423a7c36e8ea8816b02d408a8417041a308a09cc14707e9049623983f4822b02d42cb40e18272167a05ac193016903667c087df1cfa0c747f240b5800602d40168d2702b63c7c9a98e7d01b6059c808830b060e3f9406c8317063a3e0401693531cfa047401e8135019240f408a810301c2053c76740e19eaa082c6938faf0fe6038208ac4c3087e15f481a40e1817a1cbc396876d080a0b141ff8673182e40fa06cc0b5005a349c9a98e7d02ce40441838fe5023a0c2c7aa820b05e2036c75588b2816b03640168697016a4cbc1ac40b581b200b405a90a5024a036c34b833106360474587872f0f0a04ec0708341040a083c0ba86dd022a3b82070c0d9005a02d4070413b81b200b405a90a5024a036c587872f0f0a047418d813b04160d04070c6bf24f6038205ac0d90d2e00b4178830b060e0d6409d820b016a)) (q (ReplayFast.packedGroup 6 0x19ac1708a570006541454287170006541452486b106722bc40228b2a809b024c335804d014e00d45dd80a117ce191c1a980032a0a47945248b770532096459540a7814e024a026c093009a029e5c5805f06f22732026c0930cd600d42a4804d139902862b88c2e812719ac89280a70dee024c1f88b8a812719ac89286af019e029c30e86f70d8a19ac8928bad29be376c35680a102822f6425885650856024c28840cf8cd6449435880a70dee1874362866b224a0bf41f88b8b05c22bc40f58b2b04660e5c14b81ef18bd029e33591250d5e19ac89286b10cd644940a183f117ca2f6c053866b224a537c44f40a7971a19ac5d7912500e220ac050901f2175003e35b800e814319ac0508bbc80ab3c640b68e20803f474c368400f8d5e04e42cb85490b3213cc975913d02b207440ee9371003e1a1402a8c931dda0e4405381e3001e000a02ac159227a4bac09c85970b3213cc2a481d103ba4dc400f8685100a05440a680cf071e0e4431a87f927de0704a8b929d09ae01520e0c3b326f6279a067cccd07664dc400f81e30d0a20149b880030ffe003c9fd80630c6a2214067401fa39203ec0e081e30722007a0eed2eb03a213cc28e824f18ba0704820841483a3054c9789107049e183430884db03e5056609c85970a92449209cd2eb03ba1abc0e88153027220d42a485150b26004430884f300060e340ac89a8827307440c6818b227a054c0a086af03524494919951d0c0a09d4375865304ea09ec0f78b2b16ee2bc409c8399084618a49f991f3084a3d048a18a8483a3074435781dd0a2e14742fb82030b22137c20c8c5d11ae0d4426541d1a5d604440c881890d5e4c0c140851d0bee4d4c2208017224a374ca1581d10622000c0f142038a2e16443d441dd83ba1abc2c98549110507760ee85910d5e281c02688828047266401189d883eb04a45be41dd83ba165a0f9c19f211602020eec5490d5e220a0e7d50504b5017602e8770830b10ac1f38565130a4bf2070c18501c10736001902c837b51546bc40db81b63fdc73684c51cc9037606e93c0837749ac0c69132837310ec120890507e60a520dbc9d508f6280a0bfc377097d05160a28ec91a4e059c8084145828a345c0b58cce828b05fc0a241af8006004c90e94df00e506b61ed914b21a5061e0b08187100a0dac1b2868526e20c4437f81ae830f061c0ba81ad26e251241b581b71f4e417426d819e835b24440d641b782ea032c9408fa706c9061e1888175030e196c88986b1069a548403387ab0c6a12d20c3c315062205d490e81b7288e0d948e5806705aa06f403293e3069a06ec35b9415030d06de1888175035a06be1959386835b48740c3c599254506166528d73051636120bcc1751f4d05de8218ba30aba2ec20bac223064505be1888315043e4e1a0b0c59901f1057e32f82ba82bb0b044e8415ba54609eca8e815b1d3a250405d86f315e1056ea8e894106f23d04a8e8631045e0ddc95291a115e22ddc8cc878d0f4e1d6480794570c0a0ad48c2415981f64e3209fc4a9104e0f9c27187ac827b169405c412f827a04bc0d8813e828f09ac189413f827e308a0a1c6ad110504fe65f857b198504ee23a84711b3d04e65f2854516ed04de5c791511719034e0698bbe826311bc1fc8132824f12841d292d4824b282c5088bde81d718cc233408f811e03aa091c7bb1ab9046e1aa8b78822b0294750403d807a3972083c0fb2775041640f8429002503fe35682348147194c30c404d80060046051810501fe1b54318860d0db20e1c8db804d16ea004428a8bb880232ca45238575032e0a640088a5717c619345eb86b30025028e08286d906de0e1c8db804d23ba46cc0838115014628c45928b21165e166c52b809714d5028e02691b70db20e1c08291b3020e04540518b9314762e8411e930a814701348db86d9070e0dbc36a8631020a46cc083811502322efc358804d236e1b641c3836f0daa18c408291b3020e0454051811987be293452b8438822b2dec084c6b104ed041e8db86df033a477402686d9070e46cc0838b1d164a415c59082851655041e32391b3020a01340838b93053228ea083d1dd009a04148d986470b9a0a640a48a43284e2922082c6d50c62272c36a8631069646dc02689bb13a208ec22d40ff98461b54318860d236e477401a86ad0bd62f3c28a852320da15f483140fd83160002079d2dd0d0903c607880b7273103c66bb80bd194503867c18fb1051a369206dc0ff07b9036635b83b681a7115c5de40c782de1622062c0010359030e0a38472818315740f940bb8aba0d7205ac3a912dd02ae00089f8812f1b2415b4095826e0d3a045c8e3287501de38c831080a71dec0298df3063a36da029c31b063236c2025c7df01b101268fc8458805b01242c94023838a26ba006c2f5130d002606981dc8003002401189ed001a000c0009447018e4d4c016804b0aea01dc02986b1162501de4f6804d11b9014e2ba818f02625484229402d801227b40018023031e0004a23811309b61abc0a140238012003400080c726f6421c0d0802d1d9239f481e8023009615d40294023aa563d5481e8e7d13da1abc35b802300a7014c81a4023898609bc7d782091cfa036c81e8c950352000ca23804d232a0bc41b7824d011606c4359802300ee039418381871fca1cdc39e811d107e) (ReplayFast.packedGroup 6 0x9da056c00b23ca54144f4809300820f3c5d38b850d662f34326829904b22c92054c56716d228ec1e88b91163a1acc14c864d1731028600884e10a3e4794a828041001612ac0508a3716e22dac35386270d6612ec5bb8b730f7e173c8f740a1808212ac00884e10126147ca82800b012e290c14987a517a21ef434e84ba812f12ac008851f0d4e14a425d814102921efc9358a310f4e0a4a049c0110a3e47940208503001626ec4e389bf0d4e12ac1e7809309c241ac25d87c10f7e1acc8b889cd085a2722049c599037647944df800b138e26ec4e88041139a09eca7d86b7138101863188f34805b165c6e9802d18b9010e22594591fdd0106020948902325224008950523ca44cc1c3926b0b6248741d3814b031a166401582d709124d840b940418aea010400885491386004c35b8e9c8083000c25989c2801702848ee80970c6e002c89f804300c201042a4851f0aea2c84255801325d6024c054895300f2176c0944043801618dc89f95050086024c7a04043a3ba025c2a486370082010c026800b227e3a74049c0410c6e024c0054043845e02848ee809700c20104856800b0c6e44fca82836f0a9215342ba8b6d00264bac0548a7500860e6c2f98b66815318dc32f950d02bd02860059505149a47742a48637001644fc04b804101422efc0268b2e814347742a68b7a812f002c02080450c6e44fc5af8637012744fc2ba807f8d6e004a030c00b2a0a28ec31b800b227e2c7402091dd0a922e4c2a68b69053218dc0059505227e01445d086471735014651d8b1d009b065c14c82b50c861a0a020c00b0c6e44fc13d91dd00165414020802b009a01442cc81b103be1a149ce81d905a901468ee800b00825414856802b009a010c9f189d10c6e44fc4c682490caa15242ba86b7138204149d186e705aa212434287fb0b9626f497d89c8809b06cc2cc86b720b9010e11b92e30152146c82e402b85ae03d401540418016281c31b950500820eb402180ad222a0364157806500d6098416f4043875a272c32f867d0bd21a0c2f3823f03aa010c1a3810b03490106503863713964f8c32f867d0bce075497586b88017011400580031395002e00584470d8e42b41b791dd0a924f8c0018993118a263412489c300821a7c4d689c9137e0b8c40d859d152d010650989b913e616741f4400b888e025c00191dd0a9a26ec8ee90ad07124f8c1e8898b139a15244e1842709562724326859d0c5a215c42d89930d8e147c02085090c321f6c3ec8807045621bc4578231045a0e7c4c6899705ce1e4caa786b7001601444e083c504420ee2020c549138615a401b842f137900fe84a8414806f000c3e0402f86662e7a015c093005615340f1402b8212024c4028dd3005624ac0f1402b821200bc4de802b006e028401f85550c62013c012802101621a0c32f868525d603dc026806102ae067c0d5804080c3487435b9373205a3e5c2608f9c809b024c01b9323022616640ae8191037a3eaa020c09325d60424342819f034e06cc35b822718760ecc02685b28057024c01f85551376042431886830cbe00bc4de802b100a374c342857526f6010403f80af00c206cc942859880830f0c0208fc51f7a33fc40f80d71f56064c0cd85d31dea396c3cc81991d4d035e35b815c80831124682847119f900fe0498138806f00dc131402f8212024c0a1402b8212024c0a1802f02121a140209381007e02c47b2802b0b8e07fc34284190142035c32f898d03ce07a435b89a681631a1420c85c904364ecc06b80270b8900fe20c80250eaa4f1a015c109005e01049c08f65007e024c3428dd3100a26f47da84751af601fc015865f0d0618c40f1407f8832008403f83f9125614742aa402ba7023ed49bd8cfb017e00ac4de8575015e01840d980f71de237ec0908477137501064de80411f6a11c47d94041937a00dc34280f30b5a16ac20e83d90bbe1a0c0108025004e197c2e28040806f180c01b4041937a15d49bd80af00c202c40d980f718d626ec0208ef51bfe3da47de8121007e4a4c9c883e51391010623884911de637f47b38f3f024200fc1009390805f04246e986850aea3f147dc80f3270216b42d5841d07b245ac7df8f450d06008401280270082100c017865f0b8a3db410089bd04c602bc03080b1036603dc77d83731c05050e22681e2827315240f1410981260d4a053c04516bd024e3568093054e443c32d86af18f6155405385991ba6063428e40a7a7460f02050d2bb0d09024e02f80919ba62014318849280bf01144e5404d836606c41a981e30d0a153490e937303be07346ba8cf501e63e740488f94808b011437e8c23009a000c049804501420134053810900be11ea08cc0031385042692c8003137e26b4067c6b104e1029e026866b012f000c1a9404d8142011437880930cd60044a828549009a0d4c5268ba1177e02341ef8285165e4f2c5ea404d8022152433595050672013404b898b147628c40a48119284e0dbc21040978d5a541419c80a7135a295c82b8b1d164e29ac142859d164a513c04b40a78d624094322829904e226fa050c04501260ebc05091e5033a0ce408440a1808a1bf40498c23000647944dd404d8d620df2022c66b008a00d4026809317ce0d4c00180112a0a479428f854914922ddc5ce8bbb0c42125404684ab0ad23742022c093139a))) (q (q (ReplayFast.packedGroup 6 0x27f2015c00b01fe0fc2011c00b25450046aa4800b80160134011400b8046538c008800b006a1ac4022801116bd008e00180228023008c227802b004600dc357803f00a2000c35886ad0022147c1be81f5039242ec1ce40598d5e0192028c051006f019c01b802b0d6e055201bc037243a016201bc0690056008c030803f149a05545df8b2f02ee2ec40bf87c72042095435a8b7b006e018a034c00b1795019e015800b254900ae0158be700160184887806701220ec404e816080cf002c35784f6806f197403094ef0c4a085a015c02b00ce008c01f800b178e2eec2ae921d165605240bf80c1017609543e3839b0dc62bc45bb8a850d6a53bc5ec8b9d171601a42c5887f006d01a601f8bbb030a00da015c02b1581019e0308a488047002c4e2847f004610f2026c00b007e153c0084023801600fc4e1802b1326271403080110a3e008c35689c9139a13ac0fb823b137900fe02680690dbe00fa026c02b00e20d4403380690dbe1b1c026800b0de6468412d950508fe2ddc950815b1492108c2b186530d6e08bc807862d09ee40643d18c9d100101c603380690de600ac595921d04b501a60058c2300d22744a6f82fa80d3468403486b100e2537c0534071a9be000c026800b0c6203a4357950509ee406435686b1039209dc0fa855f1a7e133c046813f148901a6034804517c501a65d0804d171e2dec0e98b53176233842718bd506f2293480787a50f924f8c43f8bdc80cf002c6114063838e2ec202cc02b15890136028800b006a01640058c2300a2056c02c804d0352002c61186b708a10166015909b04b501360058c2300a211fc0058051006a01840058c230056096c028843b0c6219742c2861720ea02140a68059055a1adc0268ccd076628bc9b09213270e043202cc0610cba10ec2c286310c2e018c83a814d010a420c0a0822907a619ac0058c230056096c028854b0a3e11bc27b8067031606240c69397258e01340da92bd091e0a24120811707c61d7c034831706260c44197808306de07940df85cb00e2016403c8fad1fc6092c0764079859201e403f80bd0f0203b438e937d1b1d01fe03c90c30dca401203cc6e51f8d01c608b8183025e1ce439987fb213216fc593835b05de04043978785203234448618d0080d3002c0ad8c2280c710ec318865d00c20f4c2c2802b04b606e4031907480cf002c032c4f701f1018e21d86171a56002c84190ab09ee308c028854b010a1ad40268ccd0766337c02c8f1c80c300ac0e740518056096ca82823a809b002c96392bd0219010e502813b1b4211e481840418cb200542f28106807f002c01a40378d6e2eb2015c02b05e2000c4e6402b85e2000c02f802b0d5e0bc4001803f006e270201fc2b9137900de0058c2309d600fc178802b006e000c4d694df29fe147c0fb89c2807f00ac178800305f100de178802b076a000c067402b85e2000c011c48d0017002c357802300160104356854d0a3e00dc8da86b114ae0134015803f036e49644d689cd1382103c17584e703ed008e011806b00d2019401b800b0c62196c8878683042a107c46385990322295c021950505a9008e011804d80164dd435886ad006e295c11d825307562634a82925104be043c1b786cf081d008e00580410d5a153401b91b500a242b41b78061007e06dc36484ab0d62295c015898d2a0a49644d689cd1326073401182e318da08cc717840f0d3a109c2fc804c80a30144030c00b0d6218c432d86830d5a0ff401b8a57122202044e682eb00c2541403384fd0b32060411f4061839a0d24230405180160104356854d006e46d401f81b7024a1b2425586b114ae00aca829259135a273405a81cd131e270420784e70641010e35881cd0692036c4e04041a3ca53fc00585930d5a47741f08011006e010435886af0bb20d24816807126f6010c4eb4041a3ba00dc00585970b261ab409285eb07c200449a5803f0d6207341a4893c807f27c423d8b68806f000c01b800b0d5e15d490e8012806f011400586b100060ce45af400ba3ca00fc001800b22620d4a005c36f007e0104281800b00a20e241e8806100c61c2401b825b00061adc4c589c7132e073415f40638fb645c400182f680a300fc1c6805100c3000c4dd4051807e014400189ac80a3010401f83b50956002c05a86c90006073c13d89c7139a0b8c2cd879b0fd610b435a89c8809b16741d1403f8aea024c01f85990376004c8f295050082002c028951d1e8209dc176804516be18c403c804d0c0a2c94aa58b2a80a315d4049803f0b3206ec03f403f89c200fc04991e52a0a01040058b7b17aa2e841e78096807f00442c8809323ca5414020800b0aea028405480af002601440308063136a27b41e98045007e2d7a031d3530d6e1d6a030c06126a6068435b839505da028c3024061936a14f404f9433008a2d7c031806080a300442c885750126541405080af0026130c05491e500160f84270851f008205049fd937106ea0b1c58189e10fb6011422486d31c9631dc028906b015a27a44728b24815f00442c891e5070e49ac2d8937113c102a604980110a3e4794a8280410d92002c51b8b6916e212ac2cd8627015252945b385090ca61f6c38590bd0f3e29d41618b18815347942ba8259015e004a050c09323ca541402085670ad202a405080ad16d62d9c12c80af8d6e) (ReplayFast.packedGroup 6 0x40e204cc045013102de02280b10ede1acc14e90b702e6029a048c003060e0c2c09a807100be130c0228059007e030c05882110d6602440499401010a02dc05381910192053c0fe40c98422011402c80b10dde032472f8f6b1f360c7402d40c98192034c1288ca7051a33ca069cd6b051a3cea064c46b008a02c451480c91ae2355c18e8d9081930a347ba8e57023a54d4871872e816f0d7c91f85a08123000c17880450162093407a81dd03c60ecc666923f1eaa368c7d785a1016e0012038c045024a027201fc517007e01c429880908187000404b8079027102f6095812902d605f46e2400f87663334007405f8aea01cc061805e81770bb4058c1ef0d6215d4084409d8046004e022803503de079c3578013013a02c406480bb062102c604e8045006a1abc0f38093016202f4064c58d01e6043a05ec31301770e0c0f840b1808a055c132826b03710276022816d07621ab40ab81e729a20c049cb809d06264f44049895f03b617c40c0409da72e0c04022813521a205c204cd40101a500c66588100801b063401881e7262e16f406891cb23f653a40a594a3013a4f2402c800303120034197815c80630634068803102f20d92018c031036202642ba818d00be046c11186b7069900c60688030813306c41794079808a00d403c408d9eee1bfc080407f828e4f4203cc10b0179016ea8e8af10dd6023202cc1e10d5e15d4089805e807f14cc2a28b6c806f057c0ad8014806b00d404f816d031a016201ac6af01fe04dc08340119d6e048c754400f8342069c0648011098600d40d4808f00be16440d884df001e02f40018045009a147c031802f088a00dc03d81491d8a3b1c01f80cf10ee1ccc723811f04ce016a01fc6bb0d7e3b341138eae806f00dca0080e906d9004601a8575002100d601a803f011e00d601a8ecb207a06840d380c9013205a40b28d291c4e32b409a81eb00f206d201ac0350aea017c03f807301330414083407f806a00fe02f81a700fe00fc00086b704f500fe28b803e8017043405d852d001501fe0d081a7019207ac1b68243008a03a201ac08f03d202c401a9087293a01fc04c80fd16d614e484440fd8ac215ac5ca853f17d500d601a8c22816306840d380fd0b824bd408340358b8200d42b080b082e31ab40b841f583ea02f20fbc02d03a507d607f82fa83e3020c2c141eb83d6000c07f80bc822f045c02641ef8d62008a0f5c0f5070a01140c340418eba0fda01cc151007201020f4c04502d9079e00181068227030c0834033822600ca065c0cb006504960928032825f04bc01940e981d200ca020c041006500de01b803280a30144019402d805a00ca09ec13d006504de09b8032835b06b401940eb81d600ca0c3c1870065079614d8032807300e401941e3aa2e00ca05cc0b900650786488803281a7034c01941d583aa00ca0efd3ed00650776139803283b3324c01941d388d200ca0b8c171006507465ff8032839f3cd401941cd8ffa00ca027c04f006507264028032838f1fdc01941c3838600ca0e0cc5d006501260248032837f2fd401941bd83be00ca0ddc681006506e66e98032836f357c01941af88da00ca07dc0fb006506aea5b8032834b4e74019419da8c200ca0cdcc7b0065011e0238032832f53640194185a7ba00ca0c1d14b006506069dd803282ff4f8c0194177a30a00ca0bad1a7006505ce8a1803282db443c0194163848a00ca0b0c5e70065057e2f2803282b7178c01941598cbe00ca0abc65b0065055632c803282a318d4019414d8c6600ca0a5c66b05ad050e169803282830b2c019413f85a200ca09dc683006504063428032810b04ec09280850202414209dc0ff07dd04e67e58b6e806b15d401a40618c46018209bc575035d030e061807281af078406b402b8056081a03cc575002500ce03c8033178a272c09b8be300be1abc0614137a49601e2006c00d061a264a097c65918f504a60958e2502c63b22065c0e901962012092c9110045043e106810e80a7012c029817d04f104862ba823f09e601ca08dc073020d046609980da80f7264403d41178a620362089c18702ea378a087c4331e6e163c830410d8a863492085c575001e01ca084c6b700e5041e17d80bc820b372405e8dc908c615d401141018756017e357910f00be01142ba8013139503fe1d5805e81d3201416d829a80bf4dd407486ad29be24440228bdf177201e45eb8b89217e017a074c6af122203a207cc0f91d123a0474640f981f2419c266905281f33a0490240f58826511a054ce85117239fa03fc0a9180a422403f40f3a6e20042076c307000503a60228baa81cf164c047c6af0045002e005808e81b7002c09b40d98016046a06bc00b07e1034e00582cc819f002c0f740c180162bf205ec00b03c502ee0058b54816b002c3dc4073801601ca058c00b01cd02be00584d2815b002c7ab40a980164a9a053c00b1e61028e00590a28143002c405409f8016134204cc00b1801025e00584828127002c1c8409180162de2046c00b15e502160058a868107002c2a8407f801631a203dc00b165901e60058be080e3002c5de406980160e4a033c00b0aad0196005855280c7002c2aa406180160264137807b1e610146402807b257d013600580d2807f002c6874037a88e51241c2818d030d00be005802e806b002c0f88c4f0a4a)) (q (ReplayFast.packedGroup 6 0x2c402c83b3199a164403c8005017606c4900891b06fe0fac11f80fb03ae04f4186836f005b02c4666805b00f6036c02681c50be615a454e40098012000c00a80f50139002600a8031008a0544004802f0c2e00b40dc402f805e00540019449008a05640338028806300bc00a80032892002402280b1030600c40ac8559002100c6022802d033500be00a80032892004a016c0150006512400280450286050400d803502ae00b4032819d079900b6022801502a2000ca2481410036055c09f800501ae02040f981a30652051c7374029800a02c466683b30701006e00a8005008a02c40e88011199a01840634015802a00240028045003601a404980a701fe00a493a80cd270601240b1818303220f1c010807d02aa00bc0168022805f01140a68005010e008c022805f09be023409040298052005404980690012029c00d8005008a01e4a008191032606cc0d880e3010a0f1c016802f012e11940dd841d00d900be002845f018a0a34017888b022900be00280b1240e05ec05286ee805b06c40d98005008a072c04688c7020100a600a80330125006e00a8009000a011405880690126029c07f8029079a008c03c859900c6006c046814d25024e1c0e78031122606ba014c015012603fc01189ed002a024c00dcdbb0b32136c02f401580120dac04e805f00f2011402c800906d6001401684b9103a166403189ed25d613cc0a681d50829004600280b10766333462640098c2a184c00280450162006c0088029002a07ac0c281e7199a016401a94d1272e1abc03b896b005e0da4041800900a6033c1e580a2805f07ac0f386150c2609941894015805200bc049803303660052019c04502490056002802f00d2024c12183c7048e00a402281b1002a1bfc0d54015808a02c4903801503560c4c0b093e4805f00a4016c00501624f44001402980360014014802d103a27b40d1402d8052006c0088005008a02c40498069048600b418992d500a200140588cb90cea0c6407f805a805b00a404982430036004430a86130c1e00140588e01289a32a404586750b460a2c04240298036004430a8045016207ac0c2816d1999006e00d802901fe0272014c0230037001402280b100b2006c00193d102de166200dc0b106be0ecc11c809280230044022816d004500460028011017a0e0402280590c2a184c30780790366022c6f081d3022d004630a86130c1e0014022813b00f207b40f28c4d036206cc01480eb00c5001602280b101ca001428f801100b201e4001801b005e0724019803b199a00b42cc81a9007900ee0e481e5044a07ac7d380cb01a2068a019c04500b202c41d9835f03d600ca017c01b000a0044022807900b2147c07280b1005e16640d4803b199a00f6058807b00b6013417481491936033c9a4403b802200bc2cc81b300be4bac00180f529060044002802f0b32000c07a836d0322072c1f18193072a0dac18580ed06de017c359801b010a06cc0d4804500f2147c072803d05aa08940e081a503be06b4075804500b202c402d804d01b6036401d94990ad22124422900b0ff61cd44bf82e514b100f600880050b32072c0228101039a106414880408077011401d402f80220014022807900b216449a980630306036c01e8005002206841ca804500f2016428f804d127e00ba01ec045002200ee02c80b12a3900b600880050b224d4c0d0804500360164015c0b10765007605882b10c12030457c801d0dd62cfc1eb8c2a803b44ac060401b800a004402f92eb00f2011400d859900c613cc0a681d480370114002801103b2500403c80590a3e039405881a9012602b403d805b009a0ba40a49349032a3b0a008c09f0106001600880052a62004400281fb002215d4022805900e6000c00280cd026a02c4016804702b24d4ca4180f5001d00460088599002201142ba805900e6145c00280b109ea03dc9a9801d033e10d400081eb001500460588011025a067c002937b0002421c1924011800a004428b801b033e02c4064401b816200044f681eb0169004635780b1025a00ac002c045003600140f08012800b006c0088045000a065c04790871149006e2cb8011808a00140fb8005008a053452881c2800b00140618a26800b030c00182f1008a02c409a803f00e2016402f81b3098600f400d801101e234746cd902b1f4a00ec1849521069a23347a981ff23d60944002403b9d82366c02287b50f8a05140c8803b023a54d439687230e1a408a008c13500060114058806b19a63574754806f00ea1ed4008820f028a4cfc0c88289080e1bba03acea90162548404a88cd015a0244750406b8162059c6818ca700ea01aca908095119a02b46798091a8020a34042406b8006011405887b5041e54cc99f814505120a341d98cf3024e0c3a00dc00300e2017c01e80b1026a50ac2c984f300360c3a01ec07100be011402c803f018600f426b851b023100f601f80c300e204d402f81b3012202dc04c800305e2011402c830b060e02cc07a82d5044a034c0c8803d034a07fc03586b3098615d426f83db15aa102c963802501aa04c405483bd02065354396872301ba4df405f8da881bb334c6538d410e1a34da054ce491aae3a14054907681a7017c05881a70193037407340b3808a02c404983b3199a003c12680fb1b463f946938f811eaa03741ff80b31e06) (q (ReplayFast.packedGroup 5 0x4332006c00f01a2002c00480050002011405881eb001a0c441e3831306c605640c5805f1dae0aca006c00f000201a4006400f801e0114080800b001200040c48003036206cc02f8037037a0c4c04693371876137a007c0450372002c0048005000202c40c5816d03be06fc0018153010a05ec2db80e0801700240588045000602349034009a7c20002002c1e70002011405880050312002402c803503160c049cb94d1093e1dd435786ad031a4bdc1fd81f9001604d418993d1012609ac0b980832672012c2d080f914c9002e0008045001200d43ba800500b24e5c05886ad03f20c0424f86af07f64bdc0c694d1031606240f390d11b9e002c0568093059e01740778a6480170014022800900b2434400086ad016253449cb830102ae00d40f3815103020f242f880df24ad002604e8005001200040f3804502424dc40464009800200149f080b1000200140c481e7008a02742ba8073036206cc26f93d10126023490388c700fe0402002c005008a01640094005800a0272003c023000b00040228003000a001c1b08186800f00142cb807900be018c022814d25d6166427981d50055001602f800513ce1662002c597008a01e402f8063029a4bac2cc84f303aa000c000937109c202c428f8199000a02347c38c29038e040405c81af0b9616b418a831306de0cc40038957088602bc34c862b003d001e00085970b324dc403c80450006017c975806309e60664002808d1f0e30a4080814d0276127c2e185cb02aa05d40ea80070e8a0154238801c800b00049b880450162511c0c389ed011a4e1c61480a1020204bc9c581ae8003005402281d90006002400a80450002512402c81510162004400d83b302ee5452000c0150006512400c804500120164058807900be06c40d9800100720764007818f0222001485b93ef002e02240314005801202c402f804500b20054001944903b2003c0c783b3199a00640a88177009e0092000c009002a000ca24804500b202c400081d90765000600280b1008a002402c80150006512403c800b000205cc66680bd1bc209bc1b7903d017605440bb802c8033000c022800900b20054a24801900be01e4010806303b206dc20a934f002100860048015008a0064a24805903b200a200cc00900f200640318020804b010c06d40218012017c03c80190366008404d80310002001460f8027004a02ac38a802e806301140048059022d00be004804500b2036a00cc009036601e402f8045002a5124013802500b2054405881b7001600bc02b8019000204cc302402f801206c400a8045005e11741ea80fb038d00be004805f008a06dc00a81d92892) (ReplayFast.packedGroup 1 0x7d4000800701fe0012000c001031a0014000804501620024005800f01a200340c59397000603d47d382d50626056415990b902fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31066 : (runProg 6 (evenMask 217) (s31066,get4 s31066 0) p31066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31066 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R (R Z7720 u104 104) u111 111),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R Z4876 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z5685,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z7114,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4202 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,(R (R Z5242 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2016,(R Z6481 u111 111),Z2016,Z2016⟩,⟨(R Z2908 u104 104),Z7274,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4463 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1311,(R Z5464 u106 106),Z1311,Z1311⟩,⟨(R (R Z2294 u106 106) u124 124),Z6824,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3319,Z7435,Z3319,Z3319⟩⟩,⟨⟨Z675,Z4696,Z675,Z675⟩,⟨Z1519,(R (R Z5600 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u64 Z2464 64),Z6977,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3581,Z7601,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R Z7754 u104 104),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z5069,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R Z5729 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2757 53),Z7138,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,(R (R Z4263 u32 32) u96 96),Z281,Z281⟩,⟨Z1163,(R (R Z5314 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2052,Z6720,Z2052,Z2052⟩,⟨(R u57 Z2951 57),Z7328,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4512,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1363 u59 59),(R (R Z5513 u32 32) u96 96),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2349,Z6849,Z2349,Z2349⟩,⟨Z3385,(R Z7458 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4805 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R (R Z5616 u32 32) u96 96) u106 106),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2560,(R Z7003 u104 104),Z2560,Z2560⟩,⟨Z3647,Z7643,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,(R Z7797 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5120 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),(R Z5777 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),Z7165,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4354,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1205,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1205,Z1205⟩,⟨Z2162,Z6760,Z2162,Z2162⟩,⟨Z3072,Z7358,Z3072,Z3072⟩⟩,⟨⟨Z599,(R Z4562 u106 106),Z599,Z599⟩,⟨(R Z1419 u32 32),Z5540,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2366,(R Z6878 u111 111),Z2366,Z2366⟩,⟨Z3470,(R Z7506 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R Z4829 u32 32) u78 78) u96 96),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5632 u32 32) u96 96),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2639 u59 59),Z7057,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3713,Z7671,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4010 u78 78) u106 106),(R (R Z7837 u104 104) u111 111),(R u68 Z168 68)⟩,⟨Z1104,Z5211,Z1104,Z1104⟩,⟨Z1970,(R Z5835 u124 124),Z1970,Z1970⟩,⟨(R u117 Z2844 117),Z7238,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4441 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5431 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6785,Z2242,Z2242⟩,⟨(R u64 Z3219 64),Z7400,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z657,Z4614,Z657,Z657⟩,⟨Z1476,Z5583,Z1476,Z1476⟩,⟨Z2407,Z6935,Z2407,Z2407⟩,⟨Z3538,Z7567,Z3538,Z3538⟩⟩,⟨⟨Z914,(R Z4850 u78 78),Z914,Z914⟩,⟨(R Z1764 u106 106),(R (R Z5648 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2696,(R Z7079 u111 111),Z2696,Z2696⟩,⟨Z3750,(R Z7699 u104 104),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,Z7728,(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z4888 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z5708 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z7119,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,(R Z4213 u106 106),Z225,Z225⟩,⟨Z1129,(R (R Z5246 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2026 u104 104),Z6515,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2916 57),Z7283,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4467 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1328,Z5479,Z1328,Z1328⟩,⟨Z2316,Z6829,Z2316,Z2316⟩,⟨Z3335,Z7440,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z732 79),(R Z4726 u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1535,(R (R Z5604 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u64 Z2470 64),Z6982,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3591,(R Z7615 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R Z7760 u111 111),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5089 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u53 Z1881 53),Z5737,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2761 53),Z7147,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4274 u106 106),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1176,Z5334,Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z6732,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),Z7339,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4526,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1373,(R (R Z5517 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2353,(R Z6853 u111 111),Z2353,Z2353⟩,⟨Z3424,Z7470,Z3424,Z3424⟩⟩,⟨⟨Z758,(R Z4809 u78 78),Z758,Z758⟩,⟨Z1594,(R (R Z5620 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2585,(R Z7023 u104 104),Z2585,Z2585⟩,⟨Z3677,Z7650,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3884,Z7810,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,(R (R Z5786 u106 106) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2809 53),Z7184,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4380,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1211,(R Z5370 u124 124),Z1211,Z1211⟩,⟨Z2198,Z6767,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7366,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z609,(R (R Z4578 u106 106) u124 124),Z609,Z609⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5548 u106 106) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2377,Z6891,Z2377,Z2377⟩,⟨Z3489,Z7513,Z3489,Z3489⟩⟩,⟨⟨Z875,(R (R (R Z4833 u32 32) u78 78) u96 96),Z875,Z875⟩,⟨Z1720,(R (R Z5636 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2649,(R Z7062 u104 104),Z2649,Z2649⟩,⟨Z3719,(R Z7682 u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4034 u78 78),Z7844,(R u68 Z172 68)⟩,⟨Z1110,Z5220,Z1110,Z1110⟩,⟨(R Z1974 u104 104),Z5852,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2848 117),Z7243,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z452,(R (R Z4446 u32 32) u96 96),Z452,Z452⟩,⟨(R u57 Z1248 57),(R (R Z5435 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,(R Z6790 u111 111),Z2246,Z2246⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7418,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z661,Z4633,Z661,Z661⟩,⟨(R Z1497 u125 125),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2415,Z6941,Z2415,Z2415⟩,⟨Z3547,(R Z7572 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z924,(R Z4858 u78 78),Z924,Z924⟩,⟨Z1787,(R (R Z5652 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2705,Z7087,Z2705,Z2705⟩,⟨Z3763,Z7703,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7737,(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z4894 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z5715 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z7124,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z250,Z4222,Z250,Z250⟩,⟨Z1143,Z5266,Z1143,Z1143⟩,⟨Z2031,(R Z6557 u111 111),Z2031,Z2031⟩,⟨(R u57 Z2926 57),Z7295,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4478,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1337 u89 89) u122 122),Z5504,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2321,Z6834,Z2321,Z2321⟩,⟨Z3352,(R Z7447 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z737 79),(R Z4782 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5608 u32 32) u96 96) u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2493,Z6988,Z2493,Z2493⟩,⟨Z3596,Z7633,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R Z7776 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1900 117),(R (R Z5758 u106 106) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2781 117),(R Z7152 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,Z4290,Z334,Z334⟩,⟨Z1180,(R (R Z5341 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u57 Z2095 57),Z6736,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u123 (R u121 Z3038 121) 123),Z7345,(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨(R u68 Z580 68),Z4538,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,Z5521,Z1394,Z1394⟩,⟨Z2357,(R Z6860 u111 111),Z2357,Z2357⟩,⟨Z3430,(R Z7477 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z791 79),(R Z4815 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u79 Z1599 79),(R (R Z5624 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7040,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨Z3689,(R Z7657 u111 111),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3984 u78 78),(R Z7821 u104 104),(R u68 Z160 68)⟩,⟨Z1088,(R (R Z5154 u106 106) u124 124),Z1088,Z1088⟩,⟨Z1945,Z5794,Z1945,Z1945⟩,⟨(R u53 Z2819 53),Z7198,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4426 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1221,(R Z5381 u106 106),Z1221,Z1221⟩,⟨(R Z2212 u59 59),(R Z6773 u104 104),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3183,Z7373,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z640 79),Z4590,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1447,Z5558,Z1447,Z1447⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6898 u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3503,Z7522,Z3503,Z3503⟩⟩,⟨⟨Z895,(R (R (R Z4837 u32 32) u78 78) u96 96),Z895,Z895⟩,⟨Z1734,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1734,Z1734⟩,⟨Z2671,Z7069,Z2671,Z2671⟩,⟨Z3727,Z7689,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4139 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1117,Z5231,Z1117,Z1117⟩,⟨Z1982,Z5957,Z1982,Z1982⟩,⟨(R u64 Z2876 64),Z7248,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z464,(R (R Z4454 u32 32) u96 96),Z464,Z464⟩,⟨Z1288,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1288,Z1288⟩,⟨Z2267,Z6808,Z2267,Z2267⟩,⟨(R u64 Z3269 64),Z7426,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z665,Z4646,Z665,Z665⟩,⟨Z1505,(R (R Z5592 u32 32) u96 96),Z1505,Z1505⟩,⟨(R Z2425 u15 15),Z6967,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3566,Z7578,Z3566,Z3566⟩⟩,⟨⟨Z956,(R (R Z4864 u78 78) u106 106),Z956,Z956⟩,⟨Z1802,(R Z5664 u106 106),Z1802,Z1802⟩,⟨(R Z2716 u124 124),Z7097,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3780,(R Z7709 u111 111),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R Z7748 u104 104),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R Z4900 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R Z5722 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R Z7131 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z275 u78 78),Z4240,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1156,Z5305,Z1156,Z1156⟩,⟨Z2036,Z6623,Z2036,Z2036⟩,⟨(R u57 Z2947 57),(R Z7301 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4500,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1346,(R (R Z5509 u32 32) u96 96),Z1346,Z1346⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6842 u104 104),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3359,Z7454,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z745 79),(R Z4801 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1566,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1566,Z1566⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6995 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3620,Z7638,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3876,Z7787,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5116 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),(R Z5767 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),(R Z7159 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4318 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1185,(R (R Z5345 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2154,(R Z6742 u104 104),Z2154,Z2154⟩,⟨(R (R u123 Z3050 123) u124 124),(R Z7350 u111 111),(R (R u123 Z3050 123) u124 124),(R (R u123 Z3050 123) u124 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4546,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1410,Z5534,Z1410,Z1410⟩,⟨Z2362,(R (R Z6871 u104 104) u111 111),Z2362,Z2362⟩,⟨Z3455,Z7490,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4823 u78 78) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1680,(R (R Z5628 u32 32) u96 96),Z1680,Z1680⟩,⟨Z2613,Z7049,Z2613,Z2613⟩,⟨Z3707,(R Z7664 u111 111),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7828,(R u68 Z164 68)⟩,⟨Z1100,(R Z5184 u124 124),Z1100,Z1100⟩,⟨Z1957,(R Z5814 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2833 117),Z7227,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4434 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1231,(R (R Z5418 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2224,Z6781,Z2224,Z2224⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z7386 u104 104),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z653,Z4604,Z653,Z653⟩,⟨Z1471,Z5570,Z1471,Z1471⟩,⟨Z2402,(R Z6914 u111 111),Z2402,Z2402⟩,⟨Z3531,Z7542,Z3531,Z3531⟩⟩,⟨⟨Z905,(R (R Z4846 u78 78) u124 124),Z905,Z905⟩,⟨(R Z1760 u106 106),(R (R (R Z5644 u32 32) u96 96) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2678,Z7073,Z2678,Z2678⟩,⟨Z3737,Z7693,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4156,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1121,Z1121⟩,⟨Z1995,Z6149,Z1995,Z1995⟩,⟨Z2882,Z7253,Z2882,Z2882⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1302,Z5456,Z1302,Z1302⟩,⟨(R Z2290 u106 106),Z6820,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3276 64),Z7430,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z669,(R Z4682 u124 124),Z669,Z669⟩,⟨Z1509,(R (R Z5596 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2459,Z6973,Z2459,Z2459⟩,⟨Z3572,Z7588,Z3572,Z3572⟩⟩,⟨⟨Z967,(R Z4869 u78 78),Z967,Z967⟩,⟨Z1814,(R Z5671 u106 106),Z1814,Z1814⟩,⟨(R u53 Z2723 53),Z7108,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3787,Z7714,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3803,Z7723,(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z4879 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z5686,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R Z7115 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4204 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,(R (R Z5243 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2022,Z6493,Z2022,Z2022⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7275 u111 111),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4464 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1313,(R Z5466 u106 106),Z1313,Z1313⟩,⟨Z2295,Z6825,Z2295,Z2295⟩,⟨Z3321,Z7437,Z3321,Z3321⟩⟩,⟨⟨Z676,(R Z4698 u124 124),Z676,Z676⟩,⟨Z1520,(R (R Z5601 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u64 Z2466 64),Z6978,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3583,(R Z7602 u111 111),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z7755 u104 104),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5072,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z5730,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),(R Z7139 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4264 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1169,Z5318,Z1169,Z1169⟩,⟨Z2053,Z6721,Z2053,Z2053⟩,⟨(R u57 Z2952 57),Z7332,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4514 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1364 u59 59),(R (R Z5514 u32 32) u96 96),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2350,(R Z6850 u104 104),Z2350,Z2350⟩,⟨Z3386,Z7464,Z3386,Z3386⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4806 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1590,(R (R Z5617 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2576,Z7005,Z2576,Z2576⟩,⟨Z3671,(R Z7646 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,Z7801,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,(R Z5781 u106 106),Z1919,Z1919⟩,⟨Z2806,(R Z7167 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z352 4),Z4356,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1207 u32 32),(R (R Z5350 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,(R Z6761 u111 111),Z2189,Z2189⟩,⟨(R Z3076 u59 59),(R Z7359 u111 111),(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨Z606,(R Z4566 u106 106),Z606,Z606⟩,⟨(R Z1420 u32 32),Z5541,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2367,Z6888,Z2367,Z2367⟩,⟨Z3471,Z7508,Z3471,Z3471⟩⟩,⟨⟨Z864,(R (R (R Z4830 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨Z1712,(R (R Z5633 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2645,Z7058,Z2645,Z2645⟩,⟨Z3715,(R Z7674 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4014 u78 78),(R Z7838 u104 104),(R u68 Z169 68)⟩,⟨Z1105,(R Z5212 u106 106),Z1105,Z1105⟩,⟨(R Z1971 u104 104),Z5837,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2845 117),Z7240,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4442 u32 32) u96 96),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u57 Z1242 57),(R (R Z5432 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z6787 u104 104),Z2243,Z2243⟩,⟨(R u64 Z3220 64),Z7401,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z658,Z4618,Z658,Z658⟩,⟨Z1481,(R Z5585 u124 124),Z1481,Z1481⟩,⟨Z2409,Z6936,Z2409,Z2409⟩,⟨Z3540,Z7568,Z3540,Z3540⟩⟩,⟨⟨Z916,(R Z4851 u78 78),Z916,Z916⟩,⟨Z1765,(R (R Z5649 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2698,Z7083,Z2698,Z2698⟩,⟨Z3754,Z7700,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z7730 u111 111),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R Z4889 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R Z5709 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z7121,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,(R Z4214 u106 106),Z228,Z228⟩,⟨Z1134,(R Z5258 u106 106),Z1134,Z1134⟩,⟨(R (R Z2027 u104 104) u111 111),Z6517,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2917 57),(R Z7284 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4468 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1331,Z5481,Z1331,Z1331⟩,⟨Z2318,Z6830,Z2318,Z2318⟩,⟨Z3337,(R Z7441 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1544,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1544,Z1544⟩,⟨(R u64 Z2471 64),Z6985,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3593,(R Z7619 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3863,(R Z7763 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z5093,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),(R Z5744 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),Z7148,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4278,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1177,(R Z5337 u124 124),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6733,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2956 57),Z7341,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4530,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u123 Z1374 123),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2354,Z6856,Z2354,Z2354⟩,⟨Z3425,(R Z7474 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4810 u78 78) u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u79 Z1595 79),(R (R Z5621 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2598,(R Z7028 u111 111),Z2598,Z2598⟩,⟨Z3682,(R Z7654 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3885,(R Z7818 u104 104),(R u4 Z152 4)⟩,⟨Z1070,(R (R Z5125 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1939,(R (R Z5787 u106 106) u124 124),Z1939,Z1939⟩,⟨(R u53 Z2810 53),Z7191,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4386,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1212,Z5372,Z1212,Z1212⟩,⟨Z2204,Z6768,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7367 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4580 u106 106) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5549 u106 106),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2382,Z6892,Z2382,Z2382⟩,⟨Z3491,Z7514,Z3491,Z3491⟩⟩,⟨⟨Z882,(R (R (R Z4834 u32 32) u78 78) u96 96),Z882,Z882⟩,⟨Z1723,(R (R Z5637 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2666,Z7064,Z2666,Z2666⟩,⟨Z3721,Z7683,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4038 u78 78) u124 124),(R Z7846 u111 111),(R u68 Z173 68)⟩,⟨Z1113,(R (R Z5222 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1975,(R Z5854 u124 124),Z1975,Z1975⟩,⟨Z2859,Z7244,Z2859,Z2859⟩⟩,⟨⟨Z453,(R (R Z4447 u32 32) u96 96),Z453,Z453⟩,⟨(R u57 Z1251 57),(R (R Z5436 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2248,Z6794,Z2248,Z2248⟩,⟨(R u64 Z3265 64),Z7419,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z662,Z4634,Z662,Z662⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5589 u32 32) u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2418,Z6955,Z2418,Z2418⟩,⟨Z3548,Z7574,Z3548,Z3548⟩⟩,⟨⟨Z935,(R (R Z4859 u78 78) u106 106),Z935,Z935⟩,⟨Z1793,Z5656,Z1793,Z1793⟩,⟨(R Z2713 u124 124),Z7091,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3775,(R Z7706 u104 104),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R Z7742 u104 104),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R (R Z4895 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),(R Z5716 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z7125 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z251,Z4226,Z251,Z251⟩,⟨Z1146,(R Z5268 u106 106),Z1146,Z1146⟩,⟨Z2032,Z6581,Z2032,Z2032⟩,⟨(R u57 Z2927 57),Z7296,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4482,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1338 u89 89) u122 122),Z5505,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2330,Z6835,Z2330,Z2330⟩,⟨Z3353,Z7448,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5609 u32 32) u96 96) u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6989 u111 111),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3609,Z7634,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,(R Z7779 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5112 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),(R Z5760 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2782 117),Z7154,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4298,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1181,Z1181⟩,⟨Z2140,Z6737,Z2140,Z2140⟩,⟨(R u123 (R u121 Z3039 121) 123),(R Z7347 u104 104),(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨(R u68 Z581 68),Z4540,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1398,(R Z5529 u124 124),Z1398,Z1398⟩,⟨Z2358,Z6861,Z2358,Z2358⟩,⟨Z3451,Z7479,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z793 79),(R Z4817 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1601 u96 96),(R (R Z5625 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2609 u113 113),Z7042,(R Z2609 u113 113),(R Z2609 u113 113)⟩,⟨Z3691,Z7660,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3986 u78 78),Z7823,(R u68 Z161 68)⟩,⟨Z1095,(R Z5155 u106 106),Z1095,Z1095⟩,⟨Z1948,Z5795,Z1948,Z1948⟩,⟨(R u53 Z2820 53),Z7217,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4428 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1224,Z5389,Z1224,Z1224⟩,⟨(R Z2213 u59 59),Z6775,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3204,Z7379,Z3204,Z3204⟩⟩,⟨⟨(R u79 Z641 79),Z4594,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1458,Z5559,Z1458,Z1458⟩,⟨(R Z2398 u78 78),Z6904,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3527,Z7527,Z3527,Z3527⟩⟩,⟨⟨Z897,(R (R Z4839 u78 78) u106 106),Z897,Z897⟩,⟨Z1735,(R (R Z5641 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2672,Z7070,Z2672,Z2672⟩,⟨Z3729,Z7690,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4140 u32 32) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1118,(R Z5232 u124 124),Z1118,Z1118⟩,⟨Z1984,Z5981,Z1984,Z1984⟩,⟨(R u64 Z2877 64),Z7250,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z469,(R (R Z4456 u32 32) u96 96),Z469,Z469⟩,⟨Z1296,(R (R Z5441 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2273,Z6814,Z2273,Z2273⟩,⟨(R u64 Z3270 64),Z7427,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z666,Z4650,Z666,Z666⟩,⟨Z1506,(R (R Z5593 u32 32) u96 96),Z1506,Z1506⟩,⟨(R Z2426 u15 15),(R Z6968 u111 111),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3568,Z7580,Z3568,Z3568⟩⟩,⟨⟨Z958,(R (R (R Z4865 u78 78) u106 106) u124 124),Z958,Z958⟩,⟨Z1803,(R Z5668 u106 106),Z1803,Z1803⟩,⟨(R Z2717 u124 124),Z7098,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3782,Z7710,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3840,Z7749,(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z5058,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z5723,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),Z7132,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4242 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1158,(R Z5310 u124 124),Z1158,Z1158⟩,⟨Z2038,Z6673,Z2038,Z2038⟩,⟨(R u57 Z2948 57),Z7303,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4502 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1347,(R (R Z5510 u32 32) u96 96),Z1347,Z1347⟩,⟨(R (R Z2346 u105 105) u125 125),Z6843,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3373,(R Z7455 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z748 79),(R Z4802 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1568,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6997,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3625,Z7639,Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,(R Z7788 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),(R Z5770 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2786 117),(R (R Z7160 u104 104) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4319 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1186,(R (R Z5346 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2157,Z6744,Z2157,Z2157⟩,⟨(R u64 Z3069 64),Z7353,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4548,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1415 u32 32),Z5536,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2363,(R Z6872 u104 104),Z2363,Z2363⟩,⟨Z3456,Z7497,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u59 59),Z7053,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3708,Z7665,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7833 u104 104),(R u68 Z165 68)⟩,⟨Z1101,Z5193,Z1101,Z1101⟩,⟨Z1959,(R Z5815 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2834 117),Z7230,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4436 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),(R Z5421 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u123 Z2225 123),Z6782,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7388,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4606,Z654,Z654⟩,⟨Z1472,(R Z5574 u124 124),Z1472,Z1472⟩,⟨Z2403,Z6922,Z2403,Z2403⟩,⟨Z3533,Z7544,Z3533,Z3533⟩⟩,⟨⟨Z908,(R Z4847 u78 78),Z908,Z908⟩,⟨Z1761,(R (R Z5645 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2680,(R Z7076 u104 104),Z2680,Z2680⟩,⟨Z3738,(R Z7694 u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4162,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1122,(R (R Z5238 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1998,Z6329,Z1998,Z1998⟩,⟨Z2892,(R Z7254 u111 111),Z2892,Z2892⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4460 u32 32) u96 96) u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1305,(R Z5461 u124 124),Z1305,Z1305⟩,⟨(R (R Z2291 u106 106) u124 124),Z6821,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u64 Z3278 64),(R Z7431 u111 111),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z670,Z4690,Z670,Z670⟩,⟨Z1510,(R (R Z5597 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u64 Z2460 64),Z6974,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3574,(R Z7591 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z968,(R (R Z4873 u78 78) u124 124),Z968,Z968⟩,⟨Z1815,(R Z5677 u124 124),Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7110,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3789,(R Z7715 u111 111),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R Z7724 u111 111),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z4881 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z5692,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z7116,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4206,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1127,Z1127⟩,⟨(R (R Z2024 u104 104) u111 111),Z6497,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z7279 u104 104),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z517,(R (R Z4465 u32 32) u96 96),Z517,Z517⟩,⟨Z1325,(R Z5471 u106 106),Z1325,Z1325⟩,⟨Z2299,(R Z6826 u111 111),Z2299,Z2299⟩,⟨Z3331,(R Z7438 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z677,Z4706,Z677,Z677⟩,⟨Z1531,(R (R Z5602 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u64 Z2468 64),(R Z6979 u111 111),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3586,Z7608,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R (R Z7756 u104 104) u111 111),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1877 53),Z5731,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2759 53),Z7141,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4266,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1172,(R (R Z5327 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2055,Z6722,Z2055,Z2055⟩,⟨(R u57 Z2953 57),Z7333,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4518,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1367 u59 59),(R (R Z5515 u32 32) u96 96),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2351,Z6851,Z2351,Z2351⟩,⟨Z3413,(R Z7465 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4807 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u79 Z1591 79),(R (R Z5618 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2581,(R Z7006 u111 111),Z2581,Z2581⟩,⟨Z3674,Z7648,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,(R Z7803 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,(R Z5782 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z7168,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4358 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1208 u32 32),(R (R Z5351 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2194,Z6764,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7364 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z607,(R Z4574 u106 106),Z607,Z607⟩,⟨Z1422,(R Z5542 u106 106),Z1422,Z1422⟩,⟨Z2368,Z6889,Z2368,Z2368⟩,⟨Z3472,(R Z7509 u111 111),Z3472,Z3472⟩⟩,⟨⟨Z869,(R (R (R Z4831 u32 32) u78 78) u96 96),Z869,Z869⟩,⟨Z1717,(R (R Z5634 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2646,Z7059,Z2646,Z2646⟩,⟨Z3716,(R (R Z7675 u104 104) u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4022 u78 78),(R (R Z7840 u104 104) u111 111),(R u68 Z170 68)⟩,⟨Z1107,Z5213,Z1107,Z1107⟩,⟨(R Z1972 u104 104),Z5849,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2846 117),Z7241,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,(R (R Z4443 u32 32) u96 96),Z440,Z440⟩,⟨(R u57 Z1244 57),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2244,Z6788,Z2244,Z2244⟩,⟨(R u64 Z3221 64),Z7407,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z659,Z4622,Z659,Z659⟩,⟨(R (R Z1495 u89 89) u125 125),Z5586,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2412,Z6939,Z2412,Z2412⟩,⟨Z3545,Z7570,Z3545,Z3545⟩⟩,⟨⟨Z917,(R Z4854 u78 78),Z917,Z917⟩,⟨Z1771,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1771,Z1771⟩,⟨Z2699,Z7085,Z2699,Z2699⟩,⟨Z3756,Z7701,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7733,(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R Z4890 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z5712 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),(R Z7122 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z248,Z4218,Z248,Z248⟩,⟨Z1135,Z5263,Z1135,Z1135⟩,⟨(R (R Z2028 u104 104) u111 111),Z6519,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2918 57),(R Z7287 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4470,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1335 u89 89),Z5486,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2319,Z6831,Z2319,Z2319⟩,⟨Z3341,Z7444,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5606 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u64 Z2473 64),(R Z6986 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3594,(R Z7624 u111 111),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3864,Z7769,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),Z5097,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1888 53),(R Z5750 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),(R Z7149 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z327 79),Z4282,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1178,Z5339,Z1178,Z1178⟩,⟨(R u57 Z2091 57),Z6734,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u123 (R u121 Z3036 121) 123),Z7343,(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨(R u68 Z574 68),Z4534,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u123 Z1385 123),(R (R Z5519 u32 32) u96 96),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2355,(R Z6857 u104 104),Z2355,Z2355⟩,⟨Z3427,(R Z7475 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u79 Z1596 79),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2602,(R Z7031 u111 111),Z2602,Z2602⟩,⟨Z3683,Z7655,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3886,(R Z7819 u104 104),(R u4 Z153 4)⟩,⟨Z1076,(R (R Z5126 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1940,(R Z5788 u106 106),Z1940,Z1940⟩,⟨(R u53 Z2817 53),Z7192,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4406,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1215,(R Z5376 u106 106),Z1215,Z1215⟩,⟨Z2207,Z6769,Z2207,Z2207⟩,⟨Z3158,Z7368,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z638 79),(R Z4586 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5550 u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2388,Z6894,Z2388,Z2388⟩,⟨Z3495,Z7517,Z3495,Z3495⟩⟩,⟨⟨Z885,(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),Z885,Z885⟩,⟨Z1724,(R (R Z5638 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2667,(R Z7065 u111 111),Z2667,Z2667⟩,⟨Z3722,(R Z7685 u111 111),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4046 u78 78),(R Z7849 u111 111),(R u68 Z174 68)⟩,⟨Z1114,Z5224,Z1114,Z1114⟩,⟨(R Z1976 u104 104),Z5871,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2869,(R Z7245 u111 111),Z2869,Z2869⟩⟩,⟨⟨Z459,(R (R Z4450 u32 32) u96 96),Z459,Z459⟩,⟨(R u57 Z1253 57),(R (R Z5438 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2254,Z6798,Z2254,Z2254⟩,⟨(R u64 Z3266 64),Z7423,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z663,Z4635,Z663,Z663⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5590 u32 32) u96 96),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2423 u15 15),Z6961,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3550,(R Z7575 u111 111),Z3550,Z3550⟩⟩,⟨⟨Z938,(R (R Z4860 u78 78) u106 106),Z938,Z938⟩,⟨Z1796,Z5659,Z1796,Z1796⟩,⟨(R Z2714 u124 124),Z7095,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3776,Z7707,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,Z7744,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z4896 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z5717,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z7126,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z264,Z4234,Z264,Z264⟩,⟨Z1151,Z5290,Z1151,Z1151⟩,⟨Z2033,Z6585,Z2033,Z2033⟩,⟨(R u57 Z2928 57),Z7297,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z543,Z4490,Z543,Z543⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z5507 u124 124),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R Z6836 u111 111),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,⟨Z3355,Z7449,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z742 79),(R Z4788 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1553,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1553,Z1553⟩,⟨(R (R Z2503 u111 111) u128 128),Z6992,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3611,Z7635,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3874,(R Z7783 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),Z5114,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1905 117),(R Z5764 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2783 117),(R Z7155 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4302 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,(R (R Z5343 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2149,Z6738,Z2149,Z2149⟩,⟨(R u123 (R u121 Z3040 121) 123),Z7348,(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4542 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1403,Z5531,Z1403,Z1403⟩,⟨Z2359,Z6865,Z2359,Z2359⟩,⟨Z3452,(R Z7480 u111 111),Z3452,Z3452⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4819 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1659,(R (R Z5626 u32 32) u96 96),Z1659,Z1659⟩,⟨(R (R Z2610 u113 113) u122 122),Z7043,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3692,(R Z7661 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3988 u78 78),(R Z7824 u111 111),(R u68 Z162 68)⟩,⟨Z1097,(R Z5156 u106 106),Z1097,Z1097⟩,⟨Z1949,Z5800,Z1949,Z1949⟩,⟨(R u53 Z2821 53),Z7220,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z387,(R (R (R Z4430 u32 32) u96 96) u106 106),Z387,Z387⟩,⟨(R Z1229 u96 96),(R Z5405 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2215 u59 59),(R Z6776 u111 111),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z7384 u104 104),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z644,Z4598,Z644,Z644⟩,⟨Z1469,Z5564,Z1469,Z1469⟩,⟨(R (R Z2399 u78 78) u106 106),Z6907,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3528,Z7535,Z3528,Z3528⟩⟩,⟨⟨Z899,(R Z4841 u78 78),Z899,Z899⟩,⟨Z1739,(R (R Z5642 u32 32) u96 96),Z1739,Z1739⟩,⟨Z2673,Z7071,Z2673,Z2673⟩,⟨Z3733,(R Z7691 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4148,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1119,(R (R Z5235 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1986,Z6009,Z1986,Z1986⟩,⟨Z2878,(R Z7251 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4457 u32 32) u96 96) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1299,(R (R Z5442 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2275,Z6818,Z2275,Z2275⟩,⟨(R u64 Z3272 64),(R Z7428 u104 104),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z667,Z4658,Z667,Z667⟩,⟨Z1507,(R (R Z5594 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2454,Z6971,Z2454,Z2454⟩,⟨Z3569,Z7584,Z3569,Z3569⟩⟩,⟨⟨Z964,(R (R Z4866 u78 78) u106 106),Z964,Z964⟩,⟨Z1808,(R (R Z5669 u106 106) u124 124),Z1808,Z1808⟩,⟨(R Z2718 u124 124),Z7103,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3784,(R Z7712 u104 104),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3841,Z7750,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5059,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z5724,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),Z7133,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4250,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1160,(R Z5311 u124 124),Z1160,Z1160⟩,⟨Z2040,(R Z6677 u111 111),Z2040,Z2040⟩,⟨(R u57 Z2949 57),(R Z7304 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4504 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1349,Z1349⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z6844,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,⟨Z3382,Z7456,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4803 u78 78) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1571,(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6998 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3633,(R Z7640 u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R Z7791 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),(R Z5773 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z7161 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4328,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R (R Z5347 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2159,(R Z6745 u111 111),Z2159,Z2159⟩,⟨(R u64 Z3070 64),(R Z7356 u104 104),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4550,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1417 u32 32),Z5538,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2364,Z6874,Z2364,Z2364⟩,⟨Z3458,Z7504,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5630 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u59 59),Z7055,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3710,(R Z7667 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z7834 u104 104) u111 111),(R u68 Z166 68)⟩,⟨Z1102,(R (R Z5195 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1968,Z5822,Z1968,Z1968⟩,⟨(R u117 Z2835 117),(R Z7232 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4437 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),Z5427,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u123 Z2235 123),Z6783,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R (R Z3209 u122 122) u125 125),(R Z7392 u111 111),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z655,Z4608,Z655,Z655⟩,⟨Z1473,Z5576,Z1473,Z1473⟩,⟨Z2404,Z6928,Z2404,Z2404⟩,⟨Z3534,(R Z7553 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z911,(R Z4848 u78 78),Z911,Z911⟩,⟨(R Z1762 u106 106),(R (R Z5646 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2683,Z7077,Z2683,Z2683⟩,⟨Z3739,Z7695,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4178 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,(R (R Z5239 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2001,(R Z6337 u111 111),Z2001,Z2001⟩,⟨(R (R Z2906 u104 104) u128 128),Z7261,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4461 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1308,Z5462,Z1308,Z1308⟩,⟨(R (R Z2292 u106 106) u124 124),Z6822,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u64 Z3281 64),Z7432,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z671,Z4692,Z671,Z671⟩,⟨Z1517,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1517,Z1517⟩,⟨(R u64 Z2462 64),Z6975,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3575,Z7593,Z3575,Z3575⟩⟩,⟨⟨Z969,(R Z4874 u78 78),Z969,Z969⟩,⟨Z1816,Z5679,Z1816,Z1816⟩,⟨(R u53 Z2725 53),Z7111,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3791,(R Z7718 u104 104),Z3791,Z3791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R Z7727 u111 111),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R Z4882 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R Z5706 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z7118,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4212,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,(R (R Z5245 u32 32) u96 96),Z1128,Z1128⟩,⟨(R (R Z2025 u104 104) u111 111),Z6513,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R Z7280 u104 104) u111 111),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4466 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1326,(R Z5472 u106 106),Z1326,Z1326⟩,⟨Z2308,Z6827,Z2308,Z2308⟩,⟨Z3333,Z7439,Z3333,Z3333⟩⟩,⟨⟨Z678,Z4718,Z678,Z678⟩,⟨Z1533,(R (R Z5603 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2469,Z6980,Z2469,Z2469⟩,⟨Z3589,(R Z7609 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z7759,(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z5088,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z5736,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),(R Z7142 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4272,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1175,Z5328,Z1175,Z1175⟩,⟨Z2056,Z6727,Z2056,Z2056⟩,⟨(R u57 Z2954 57),(R Z7337 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4522,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1372,(R (R Z5516 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2352,Z6852,Z2352,Z2352⟩,⟨Z3422,(R Z7468 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4808 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u79 Z1593 79),(R (R Z5619 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2582,Z7018,Z2582,Z2582⟩,⟨Z3675,(R Z7649 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,(R Z7806 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5123 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,(R Z5784 u106 106),Z1935,Z1935⟩,⟨(R u53 Z2808 53),Z7179,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4370 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1209,Z5364,Z1209,Z1209⟩,⟨Z2196,Z6766,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7365,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z608,(R Z4576 u106 106),Z608,Z608⟩,⟨Z1423,(R Z5544 u106 106),Z1423,Z1423⟩,⟨Z2376,Z6890,Z2376,Z2376⟩,⟨Z3475,Z7512,Z3475,Z3475⟩⟩,⟨⟨Z871,(R (R (R Z4832 u32 32) u78 78) u96 96),Z871,Z871⟩,⟨Z1718,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1718,Z1718⟩,⟨(R u123 Z2647 123),Z7061,(R u123 Z2647 123),(R u123 Z2647 123)⟩,⟨Z3718,(R Z7679 u111 111),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4026 u78 78),(R Z7843 u111 111),(R u68 Z171 68)⟩,⟨Z1108,(R Z5219 u124 124),Z1108,Z1108⟩,⟨(R Z1973 u104 104),(R Z5851 u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2847 117),(R Z7242 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z446,(R (R Z4444 u32 32) u96 96),Z446,Z446⟩,⟨(R u57 Z1245 57),(R (R Z5434 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2245,Z6789,Z2245,Z2245⟩,⟨(R Z3237 u59 59),Z7413,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z660,Z4626,Z660,Z660⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5587 u32 32) u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2413,(R Z6940 u104 104),Z2413,Z2413⟩,⟨Z3546,Z7571,Z3546,Z3546⟩⟩,⟨⟨Z922,(R Z4857 u78 78),Z922,Z922⟩,⟨Z1782,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1782,Z1782⟩,⟨Z2704,Z7086,Z2704,Z2704⟩,⟨Z3757,(R Z7702 u111 111),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z7735 u104 104),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R (R Z4891 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R (R Z5714 u106 106) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z7123,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z249,Z4220,Z249,Z249⟩,⟨Z1137,(R Z5265 u124 124),Z1137,Z1137⟩,⟨(R Z2029 u111 111),(R Z6521 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2925 57),Z7294,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4474 u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1336 u89 89) u122 122),Z5492,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2320,(R Z6833 u104 104),Z2320,Z2320⟩,⟨Z3351,Z7446,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z736 79),(R Z4773 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5607 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u64 Z2474 64),Z6987,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3595,(R Z7627 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R Z7773 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),Z5101,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),(R Z5751 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2780 117),Z7150,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z330,Z4286,Z330,Z330⟩,⟨Z1179,(R (R Z5340 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u57 Z2093 57),Z6735,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u123 (R u121 Z3037 121) 123),Z7344,(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨(R u68 Z577 68),Z4536,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1388 u89 89),(R (R Z5520 u32 32) u96 96),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2356,Z6859,Z2356,Z2356⟩,⟨Z3428,(R (R Z7476 u104 104) u111 111),Z3428,Z3428⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4814 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u79 Z1598 79),(R (R Z5623 u32 32) u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2607 u113 113) u122 122),Z7038,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨Z3684,Z7656,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3982 u78 78),(R (R Z7820 u104 104) u111 111),(R u4 Z158 4)⟩,⟨Z1082,(R Z5148 u106 106),Z1082,Z1082⟩,⟨Z1942,Z5789,Z1942,Z1942⟩,⟨(R u53 Z2818 53),Z7197,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4422 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1218,(R (R Z5379 u106 106) u124 124),Z1218,Z1218⟩,⟨(R Z2210 u59 59),Z6770,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u64 Z3173 64),Z7372,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4588 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5555,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6897,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3501,Z7518,Z3501,Z3501⟩⟩,⟨⟨Z890,(R (R (R Z4836 u32 32) u78 78) u96 96),Z890,Z890⟩,⟨Z1729,(R (R Z5639 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2668,Z7068,Z2668,Z2668⟩,⟨Z3725,Z7688,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4138 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,(R Z5225 u106 106),Z1116,Z1116⟩,⟨Z1977,(R Z5872 u124 124),Z1977,Z1977⟩,⟨Z2871,Z7246,Z2871,Z2871⟩⟩,⟨⟨Z461,(R (R Z4452 u32 32) u96 96),Z461,Z461⟩,⟨(R u57 Z1254 57),(R (R Z5439 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2264,Z6802,Z2264,Z2264⟩,⟨(R u64 Z3267 64),Z7424,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z664,(R Z4638 u124 124),Z664,Z664⟩,⟨Z1500,(R (R Z5591 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2424 u15 15),Z6964,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3563,Z7576,Z3563,Z3563⟩⟩,⟨⟨Z954,(R (R Z4863 u78 78) u106 106),Z954,Z954⟩,⟨Z1797,(R Z5663 u106 106),Z1797,Z1797⟩,⟨Z2715,Z7096,Z2715,Z2715⟩,⟨Z3778,Z7708,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R Z7745 u111 111),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R Z4898 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z5718,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7128,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z270,Z4238,Z270,Z270⟩,⟨Z1155,Z5303,Z1155,Z1155⟩,⟨Z2034,(R Z6589 u111 111),Z2034,Z2034⟩,⟨(R (R u57 Z2929 57) u59 59),Z7298,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨Z546,Z4498,Z546,Z546⟩,⟨Z1341,Z5508,Z1341,Z1341⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z6839,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,⟨Z3357,(R Z7450 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1564,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1564,Z1564⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6994,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3613,(R Z7637 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,(R (R Z7784 u104 104) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5115 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),(R Z5766 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),Z7156,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4317 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1183,(R (R Z5344 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2151,Z6739,Z2151,Z2151⟩,⟨(R u123 (R u121 Z3041 121) 123),Z7349,(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4544 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1404,(R Z5532 u106 106),Z1404,Z1404⟩,⟨Z2361,(R Z6870 u104 104),Z2361,Z2361⟩,⟨Z3454,(R Z7483 u111 111),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R Z4822 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5627 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7044,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨Z3696,Z7663,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7827 u111 111),(R u68 Z163 68)⟩,⟨Z1098,(R Z5162 u124 124),Z1098,Z1098⟩,⟨Z1950,Z5801,Z1950,Z1950⟩,⟨(R u53 Z2822 53),Z7223,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),(R Z5416 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u123 Z2223 123),Z6780,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z7385 u104 104) u111 111),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4602,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1470,Z5565,Z1470,Z1470⟩,⟨(R (R Z2400 u78 78) u106 106),Z6913,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3530,(R Z7536 u111 111),Z3530,Z3530⟩⟩,⟨⟨Z901,(R Z4845 u78 78),Z901,Z901⟩,⟨Z1744,(R (R Z5643 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2677,Z7072,Z2677,Z2677⟩,⟨Z3735,Z7692,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4154,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1120,(R (R Z5236 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1990,(R Z6017 u111 111),Z1990,Z1990⟩,⟨(R u64 Z2879 64),Z7252,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4458 u32 32) u96 96) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1300,(R Z5454 u106 106),Z1300,Z1300⟩,⟨(R (R Z2289 u106 106) u124 124),Z6819,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u64 Z3275 64),Z7429,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z668,Z4670,Z668,Z668⟩,⟨Z1508,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1508,Z1508⟩,⟨(R u64 Z2457 64),Z6972,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3570,Z7586,Z3570,Z3570⟩⟩,⟨⟨Z966,(R Z4868 u78 78),Z966,Z966⟩,⟨Z1813,(R Z5670 u106 106),Z1813,Z1813⟩,⟨(R u53 Z2722 53),Z7107,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3786,Z7713,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R Z7751 u111 111),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z5725,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),(R Z7134 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4262 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1161,Z5312,Z1161,Z1161⟩,⟨Z2044,(R Z6679 u111 111),Z2044,Z2044⟩,⟨(R u57 Z2950 57),Z7316,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4510,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,(R (R Z5512 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2348,(R Z6845 u111 111),Z2348,Z2348⟩,⟨Z3384,Z7457,Z3384,Z3384⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4804 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5615 u32 32) u96 96) u106 106),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7002,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3637,Z7641,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,Z7792,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),(R (R Z5776 u106 106) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),Z7163,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4336,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1204 u32 32),(R (R Z5348 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2161,Z6759,Z2161,Z2161⟩,⟨(R u64 Z3071 64),Z7357,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4554 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1418,(R Z5539 u124 124),Z1418,Z1418⟩,⟨Z2365,(R Z6875 u111 111),Z2365,Z2365⟩,⟨Z3469,Z7505,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R Z5631 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u59 59),Z7056,(R Z2637 u59 59),(R Z2637 u59 59)⟩,⟨Z3712,(R Z7670 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4002 u78 78),(R Z7835 u104 104),(R u68 Z167 68)⟩,⟨Z1103,(R (R Z5209 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1969,Z5824,Z1969,Z1969⟩,⟨(R u117 Z2836 117),Z7234,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4438 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),(R Z5428 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2237 u105 105) u111 111),Z6784,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3211,Z7393,Z3211,Z3211⟩⟩,⟨⟨Z656,(R Z4610 u124 124),Z656,Z656⟩,⟨Z1475,Z5582,Z1475,Z1475⟩,⟨Z2406,Z6934,Z2406,Z2406⟩,⟨Z3536,(R Z7561 u111 111),Z3536,Z3536⟩⟩,⟨⟨Z913,(R (R Z4849 u78 78) u106 106),Z913,Z913⟩,⟨(R Z1763 u106 106),(R (R (R Z5647 u32 32) u96 96) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2693,Z7078,Z2693,Z2693⟩,⟨Z3741,Z7697,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4186,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1124,(R (R Z5240 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2003,Z6453,Z2003,Z2003⟩,⟨(R Z2907 u128 128),Z7268,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z493,(R (R Z4462 u32 32) u96 96),Z493,Z493⟩,⟨Z1310,Z5463,Z1310,Z1310⟩,⟨(R Z2293 u124 124),(R Z6823 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3317,Z7434,Z3317,Z3317⟩⟩,⟨⟨Z672,Z4694,Z672,Z672⟩,⟨Z1518,(R (R Z5599 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2463,(R Z6976 u104 104),Z2463,Z2463⟩,⟨Z3579,(R Z7594 u111 111),Z3579,Z3579⟩⟩,⟨⟨Z970,(R Z4875 u78 78),Z970,Z970⟩,⟨Z1818,Z5683,Z1818,Z1818⟩,⟨(R u53 Z2728 53),(R Z7112 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3792,(R Z7719 u104 104),Z3792,Z3792⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31066 ok31066)
