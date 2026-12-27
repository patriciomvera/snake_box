import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35558 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211553) (lf 118759067680816) (lf 90117)) (node (lf 1035920284480454790) (lf 14362001415) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489704943750) (lf 7600977388355065577518) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 9371954913417183887446) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1384601) (lf 3178841) (lf 127557845188696) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 963865983540641820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139599) (lf 113261777895476) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194637) (lf 101164465455116) (lf 7584194637) (lf 7584194637))) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (node (lf 134702322458773) (lf 1135024762163740700) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134467) (lf 1117010363385823286) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 8117306064141126238228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477269) (lf 1135002772669693998) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819325087) (lf 1144016570537721914) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 8265105227498765598796) (lf 15101305037) (lf 15101305037)) (node (lf 1007675) (lf 1044949469739221018) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335431) (lf 3457327) (lf 7231979464182001549372) (lf 1335431)) (node (lf 12416524455) (lf 17046741118) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 138550143057966) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 9372081019704308629600) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715618958) (lf 1144013269854748700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 8855401024664405458996) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523751535) (lf 8559955861018387841038) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256777027746147745798) (lf 102263641554972) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730988573316399126) (lf 1135043453861691420) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 112162668904506) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 936830092662407188) (lf 8389566565) (lf 8389566565))) (node (node (lf 855771900802154638) (lf 1116991672560844852) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12685090977) (lf 15033679968) (lf 12685090977) (lf 12685090977)) (node (lf 53332690018337) (lf 136353267253326) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902529086) (lf 846764697184600096) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1044938474623057980) (lf 1105927)) (node (lf 11745452195) (lf 1144039658604183652) (lf 11745452195) (lf 11745452195)) (node (lf 1663171) (lf 9298276001523035996206) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 1859678) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113811198828687) (lf 3457387) (lf 113811198828687) (lf 113811198828687)) (node (lf 1974449) (lf 963872580610506780) (lf 1974449) (lf 1974449)) (node (lf 62128917192781) (lf 9372080995515052818484) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 6936768483318561112078) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797333) (lf 95668115193863) (lf 2214797333) (lf 2214797333)) (node (lf 1116994424494424216) (lf 837768497341087796) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526426882121) (lf 136351925076026) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800663) (lf 7010609507207108591638) (lf 8523800663) (lf 8523800663))) (node (node (lf 15100813465) (lf 126452763508790) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 1117018062517633124) (lf 14161600707) (lf 14161600707)) (node (lf 123709823844512) (lf 9372081009808703979598) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211529) (lf 96768029491236) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3260743) (lf 13154107460) (lf 335889)) (node (lf 12684927117) (lf 102265185058844) (lf 12684927117) (lf 12684927117)) (node (lf 121509793849485) (lf 7896044232040197341236) (lf 121509793849485) (lf 121509793849485)) (node (lf 614443) (lf 846753699786342412) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 1008919572671741980) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353741) (lf 1008919572671742006) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 120955809267726) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 32437539397651) (lf 138549069389948) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570860061) (lf 125354929586230) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008925627905540248) (lf 9298276008120105762874) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466033208) (lf 972865486348091418) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12148056227) (lf 1035930177802911802) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 837765192095285294) (lf 47834058006599) (lf 47834058006599)) (node (lf 134705812644037) (lf 136354743648356) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195157) (lf 104464745218086) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 7010609525898806263864) (lf 548871)) (node (lf 2751782949) (lf 15301910628) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 113261375242286) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 9298239994716249522262) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1006739467) (lf 3293529) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 1135002771930857500) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 8855364995867386429492) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 8117423153333391573004) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 1089543) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1144037459110920220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1080987063388209206) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 96766955749396) (lf 2007219) (lf 2007219))) (node (node (lf 51131384602653) (lf 98964972421172) (lf 51131384602653) (lf 51131384602653)) (node (lf 17114325151) (lf 1026932875830526028) (lf 17114325151) (lf 17114325151)) (node (lf 138553499295948) (lf 9150548943038434689100) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675216444) (lf 14764703770) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335443) (lf 3260721) (lf 855787289602146364) (lf 1335443)) (node (lf 15637749925) (lf 1135024762163740677) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 9150548926545760272430) (lf 15638077641) (lf 15638077641)) (node (lf 136904835916005) (lf 9298276031209849946212) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13758505101) (lf 3457381) (lf 13758505101) (lf 13758505101)) (node (lf 1369121227842846736) (lf 442396) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1071971074416656526) (lf 8412724202890844700724) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449927759) (lf 82472901722126) (lf 7449927759) (lf 7449927759))) (node (node (lf 118207768879251) (lf 229383) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279136281) (lf 837765198806204462) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 9371864826031473524794) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 990873288190951444) (lf 16712114405) (lf 16712114405))) (node (node (lf 53328528777233) (lf 1144013270459334708) (lf 53328528777233) (lf 53328528777233)) (node (lf 104466222612656) (lf 16644292728) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332555735073) (lf 9150548944137946316878) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114775790) (lf 104464342564896) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 581639) (lf 3522875) (lf 891817186132803646) (lf 581639)) (node (lf 12550758539) (lf 1135033558861054054) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 918833285130797108) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855486620552901755048) (lf 666609712409772044) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842271574581174406) (lf 3441009) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3691421747) (lf 1135009369000722460) (lf 3691421747) (lf 3691421747)) (node (lf 101553310987325458780586000) (lf 1008908577555300406) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 96766553096206) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 10604290102) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 963869286907691060) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691792317210438467608) (lf 8855401027962940342330) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986667575) (lf 103364159832086) (lf 7986667575) (lf 7986667575))) (node (node (lf 2617548835) (lf 138547391594550) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 1135039058096914544) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827491) (lf 131955757547606) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 103365099356196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1106053) (lf 3440975) (lf 118760544075846) (lf 1106053)) (node (lf 1062946280492531852) (lf 117658348077084) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 121510062301325) (lf 9297996781644673400884) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 6493974566855176880140) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 3375485) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 1144027563506122780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353681) (lf 1135020364117164086) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 720657306387431444) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1270046982567772170) (lf 95666571755566) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16980091067) (lf 138549069316150) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454455960) (lf 7896134317226884448332) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238745) (lf 11006148634) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15369412773) (lf 1135009369739460666) (lf 15369412773) (lf 15369412773)) (node (lf 56630687948871) (lf 1008901980485500974) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 136354877866086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326229) (lf 118758396592166) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 108863999754296) (lf 286739)) (node (lf 3288670245) (lf 16107217008) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 9298086850338686091310) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 8486529217773582450784) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476770955) (lf 3244383) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 918833285130780700) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465358) (lf 117659824472116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 8560172032700990390284) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182728842672787832836) (lf 95666571690012) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 1135032458745249820) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232775721031) (lf 1117019159478976566) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 7674692292762348781588) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569869) (lf 927840484519739399) (lf 51131384569869) (lf 51131384569869)) (node (lf 1144019321196232862) (lf 13825720398) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364418639) (lf 9298185946023162839116) (lf 69825364418639) (lf 69825364418639)) (node (lf 139104597410012) (lf 91270202834976) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 106501) (lf 3408183) (lf 891816086621175868) (lf 106501)) (node (lf 1400875) (lf 1080987064931844192) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 8486511175887282241582) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 15234859020) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961448974183116652550) (lf 3457383) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 126450682740764) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412365) (lf 9371954894725486215220) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 7674566188674247294990) (lf 7449731119) (lf 7449731119))) (node (node (lf 963853893275631750) (lf 125353386082332) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94300641405253634983526424) (lf 963865988372807726) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1108004270019068054) (lf 8855364999165921312826) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443547829) (lf 10066542614) (lf 16443547829) (lf 16443547829))) (node (node (lf 1297089471455658000) (lf 112159112134710) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 103366442483872) (lf 1035945572643422294) (lf 103366442483872) (lf 103366442483872)) (node (lf 12986944728738600452128) (lf 9298167932724164952142) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 140204243271870) (lf 936836689732173856) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1630343) (lf 3195205) (lf 118760007204926) (lf 1630343)) (node (lf 11476967565) (lf 1144046255808168048) (lf 11476967565) (lf 11476967565)) (node (lf 100344827939109294114947140) (lf 1008905279020384308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 7231790286609372577804) (lf 909421) (lf 909421))) (node (node (lf 2214731791) (lf 3391859) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 963882476215304220) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 1135009369000722486) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 8560136005003482988558) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 113260301967438) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844221098) (lf 1135006072748081204) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709622509769) (lf 8412724206189379584058) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 972859989193064470) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476983971) (lf 139647037456438) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 810743594062610478) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892579) (lf 125359358771296) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 127554355527716) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646727) (lf 3211601) (lf 972891875030270032) (lf 1646727)) (node (lf 1433647) (lf 131951999451164) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 7896125296833490157620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 720652912501719052) (lf 1958059) (lf 1958059))) (node (node (lf 11879587985) (lf 3473789) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 15435874332) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609906966672) (lf 15435874358) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958547) (lf 9932324884) (lf 958547) (lf 958547))) (node (node (lf 51129505521691) (lf 11678031918) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980091061) (lf 12483543098) (lf 16980091061) (lf 16980091061)) (node (lf 14765670602) (lf 117661435084876) (lf 14765670602) (lf 14765670602)) (node (lf 1121531563521933528) (lf 936852081955274778) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88858040197222780681601030) (lf 13691314252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 1144009971319881774) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 138554572243056) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277079) (lf 846773493277622320) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 990893079400251448) (lf 1204357)) (node (lf 7046832169) (lf 16912523388) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 125356003328046) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 9298194964217533874272) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 909820592747806859) (lf 3375457) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7010555477762724118670) (lf 1008905279020367900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967751) (lf 136351522422836) (lf 131405666967751) (lf 131405666967751)) (node (lf 2072813) (lf 118756651761676) (lf 2072813) (lf 2072813))) (node (node (lf 98966046916740) (lf 8925921308) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638307581975) (lf 1144040757645852700) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1135043453861691446) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 8117423157731438084116) (lf 2007157) (lf 2007157))) (node (node (lf 105014031999119) (lf 1026919680013271092) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819308721) (lf 1117005967889727566) (lf 12819308721) (lf 12819308721)) (node (lf 53332690051161) (lf 123159127523406) (lf 53332690051161) (lf 53332690051161)) (node (lf 1139544861982818492) (lf 101165807632416) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1155205) (lf 3211577) (lf 972880879913992252) (lf 1155205)) (node (lf 1433771) (lf 1080989263820882020) (lf 1433771) (lf 1433771)) (node (lf 13758980235) (lf 9150611976940543574062) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 15235022880) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113810124972175) (lf 3309929) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686383) (lf 139646432886812) (lf 16174686383) (lf 16174686383)) (node (lf 53331750412305) (lf 9298239976024551850036) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 6936723447322287325198) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 136348502523932) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 1116988375703683118) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 123157785346106) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 91269531746326) (lf 8121147495) (lf 8121147495))) (node (node (lf 123705863954585) (lf 442375) (lf 123705863954585) (lf 123705863954585)) (node (lf 13356277955) (lf 1080987066475348064) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 9298239990318203011150) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 120957017227296) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598023) (lf 3342661) (lf 127556100358206) (lf 598023)) (node (lf 15906250917) (lf 1144052852877934716) (lf 15906250917) (lf 15906250917)) (node (lf 100344827939109294114897932) (lf 1144013269854765108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909411) (lf 5903633720499123699724) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 837768498751226002) (lf 1117004865827602460) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085573265) (lf 1035940071326974006) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507191877809) (lf 107761669537806) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877013) (lf 117658348478550) (lf 14563877013) (lf 14563877013)) (node (lf 104466155454634) (lf 113260301500470) (lf 104466155454634) (lf 104466155454634)) (node (lf 136903762043033) (lf 9150611983537613340730) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 10067099670) (lf 2039929) (lf 2039929))) (node (node (lf 55528894275619) (lf 12483354682) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 7896017207143898185774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 138553498501216) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244303) (lf 6936804525309719674918) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646725) (lf 3162451) (lf 127557308317776) (lf 1646725)) (node (lf 34637904994319) (lf 95661135872028) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854107422429315212) (lf 8855355988668131672116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986468854513834) (lf 91268860657676) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 17046683676) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151171) (lf 17046683702) (lf 5839151171) (lf 5839151171)) (node (lf 974899) (lf 720657310548230164) (lf 974899) (lf 974899))) (node (node (lf 33537051025421) (lf 1035923580733145134) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216705591) (lf 1035930179480633402) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555702301) (lf 131955086458956) (lf 53332555702301) (lf 53332555702301)) (node (lf 1121531562716496056) (lf 990896377800671258) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 127005338443943) (lf 1008919575289135182) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 8264979110216524578862) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 139654889193596) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195163) (lf 107763951239216) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 120958090969136) (lf 155653)) (node (lf 1035923583082487942) (lf 15033475168) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 112161863598126) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 9298185951520720978006) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646745) (lf 3211609) (lf 14764720220) (lf 1646745)) (node (lf 97318524510375) (lf 1008901980485435420) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232238784583) (lf 7896134304032744914996) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 8117414146134136815628) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1026943867054456860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 1135024762163740726) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 90169885884436) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521685) (lf 1144009971790233646) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114325179) (lf 927853684028194892) (lf 17114325179) (lf 17114325179)) (node (lf 16980386013) (lf 8412679180088710447180) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 13959299098) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3522863) (lf 7305766440476973973564) (lf 1204363)) (node (lf 15637749927) (lf 17046683655) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 139649654702126) (lf 14564270277) (lf 14564270277)) (node (lf 108807456308923179341512744) (lf 9298194966416557129828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797105876965343236) (lf 3375461) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 102258474139676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416656582) (lf 9150548929844295155764) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584211023) (lf 81373390077966) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517546404981246148614) (lf 113258757996572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1144052852273938460) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 7896125300132025040954) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 114359142055956) (lf 8389566517) (lf 8389566517))) (node (node (lf 104464276177038) (lf 1135006071070359604) (lf 104464276177038) (lf 104464276177038)) (node (lf 12685025441) (lf 15302115428) (lf 12685025441) (lf 12685025441)) (node (lf 53332689952801) (lf 138552290541646) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902398014) (lf 8560136014899087638560) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 122887) (lf 3391803) (lf 12617236540) (lf 122887)) (node (lf 12550791339) (lf 1144039658738401380) (lf 12550791339) (lf 12550791339)) (node (lf 1663115) (lf 9372062977818008420398) (lf 1663115) (lf 1663115)) (node (lf 136905372803241) (lf 15571116136) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 6420178585566483398790) (lf 3285391) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686353) (lf 1008908577555300380) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395921) (lf 927843783054671926) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718383) (lf 7674638246268285353998) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410069) (lf 95668115922990) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 918833290633904180) (lf 1531963) (lf 1531963)) (node (lf 66526426882073) (lf 138550948364346) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800631) (lf 7305757412386998288406) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813457) (lf 131950321729590) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 1135032461027147876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823778976) (lf 123159664394326) (lf 123709823778976) (lf 123709823778976)) (node (lf 3227913) (lf 7010591500505180471332) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3342663) (lf 127556503011396) (lf 598033)) (node (lf 15906152589) (lf 112160789856284) (lf 15906152589) (lf 15906152589)) (node (lf 121510062301381) (lf 8264979113515059462196) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133264657432618) (lf 990868890009681932) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 3506553) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1080977167783411740) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 1035941170838618166) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919587504) (lf 9530228750) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 32437539397643) (lf 138549069406332) (lf 32437539397643) (lf 32437539397643)) (node (lf 68723570810909) (lf 126454441230390) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117015867454570648) (lf 9372062984415078187066) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456473) (lf 990879885126008858) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15369281699) (lf 1080966174076698682) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 927837185984872494) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705812644005) (lf 138553766936676) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227925) (lf 8117459196424061763622) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 103366441533496) (lf 155659)) (node (lf 3288670247) (lf 15301640199) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 8265069182209072152622) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 9298276023513268551766) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812045835) (lf 3342681) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 1144009971319816220) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104501263) (lf 9150512901047276126260) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980517101) (lf 855760901323079692) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161207443) (lf 136348368306183) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1035953265466703900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721043) (lf 1135030259721961526) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023651) (lf 7010591491709087449108) (lf 2023651) (lf 2023651))) (node (node (lf 33537050976269) (lf 837768495663366196) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911243935) (lf 1035940075085283404) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332690001999) (lf 9298122895628379537484) (lf 53332690001999) (lf 53332690001999)) (node (lf 14020088513050138345532) (lf 770074) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597587) (lf 3309873) (lf 104466221613116) (lf 1597587)) (node (lf 12416589993) (lf 1135024762163740679) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 9298122879135705120814) (lf 15638143177) (lf 15638143177)) (node (lf 128108608659657) (lf 9298240003512342544486) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 918813498284261508) (lf 3359079) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11216124826914795094032) (lf 117653515976732) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071971074416623758) (lf 8486511179185817124916) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449927727) (lf 1044913185855062030) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171548823) (lf 117656804573212) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279119913) (lf 918829992099020846) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 113262180548666) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114357) (lf 120956211920916) (lf 16712114357) (lf 16712114357))) (node (node (lf 1297054836503805968) (lf 102258474139653) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 104466222612640) (lf 16912728188) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332287299617) (lf 9298122896727891165262) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204243271870) (lf 107762877497376) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1171591) (lf 3350935) (lf 108864402407486) (lf 1171591)) (node (lf 11879669925) (lf 1135033558995271782) (lf 11879669925) (lf 11879669925)) (node (lf 44535388872717) (lf 927840484519755828) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 5903624713299868942348) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600842271574514024582) (lf 3457393) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959857203) (lf 1144016568389681180) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 1026922976333217846) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 8560117990604973473806) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155865) (lf 10604306486) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 1035926880945750068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900403601495359512) (lf 9150548933142830039098) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114800375) (lf 104463671476246) (lf 17114800375) (lf 17114800375))) (node (node (lf 11208532131) (lf 138546787041287) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1144046257351671920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 136353804124246) (lf 843875) (lf 843875)) (node (lf 3178765) (lf 104464611000356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187975) (lf 3457359) (lf 120959567364166) (lf 1187975)) (node (lf 1062952877965000844) (lf 123155906297884) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306155323533) (lf 9371783757939645825076) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 6936696424625011425292) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 14362001436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855446076609906966728) (lf 14362001462) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085497268139327664) (lf 846758097832853524) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 18143888236565) (lf 837765197128482862) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107381) (lf 139648580960310) (lf 12685107381) (lf 12685107381)) (node (lf 14765670602) (lf 8486430127586663841868) (lf 14765670602) (lf 14765670602)) (node (lf 136905641238713) (lf 11140382746) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412526037914533249156) (lf 1144016568860000314) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 1080959575597170734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 138553901154406) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162391) (lf 11140841510) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3162407) (lf 114361557975096) (lf 548899)) (node (lf 3825541157) (lf 16644087928) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 9371873826633658515502) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 8855464099248444571744) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3277151) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 927840484519739420) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 123157382692916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676941) (lf 107761535320076) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182836929063844724740) (lf 98964972404764) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 1080990361923141660) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 1135033558256894006) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 846758100114833428) (lf 1859763) (lf 1859763))) (node (node (lf 88521357582479) (lf 927840488345157684) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819341497) (lf 963883580558852174) (lf 12819341497) (lf 12819341497)) (node (lf 1576312652513853518) (lf 9372026965513663807564) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 139104597409980) (lf 6936768493214165762080) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 172037) (lf 3424567) (lf 108864268189756) (lf 172037)) (node (lf 3959808043) (lf 1135030260460388448) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 8855446057362144362542) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 15234875406) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593089371192508422) (lf 3506535) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686383) (lf 131948911968284) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434573) (lf 9298185932829023305780) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 87970459942926) (lf 16175194343) (lf 16175194343))) (node (node (lf 963857191877664902) (lf 126452897726492) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11511308765289750265880) (lf 1008901984646594606) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076770979996205891734) (lf 9150512904345811009594) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135043461982748852) (lf 87970996813846) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1297089471455625232) (lf 113254932594695) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1597507) (lf 1080981568917209174) (lf 1597507) (lf 1597507)) (node (lf 12986944728738332016672) (lf 9371954909019137376334) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195139) (lf 114359947362336) (lf 3195139) (lf 3195139)))) (node (node (node (lf 57349) (lf 3227973) (lf 990896377935134782) (lf 57349)) (node (lf 12684976269) (lf 1135043454465704056) (lf 12684976269) (lf 12684976269)) (node (lf 100344237589254090412032012) (lf 1035926877187260468) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893027) (lf 666609716973174796) (lf 893027) (lf 893027))) (node (node (lf 3288473615) (lf 3424627) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 1026932871938015260) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 1144016568389681206) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488242360368) (lf 103363622961166) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563877015) (lf 1294471) (lf 14563877015) (lf 14563877015)) (node (lf 104466222637234) (lf 1144013272002838580) (lf 104466222637234) (lf 104466222637234)) (node (lf 136904298930391) (lf 8855446063959214129210) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 118757322850326) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013854883) (lf 918836587491065914) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 6862999539014284247086) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 126458870415456) (lf 1859779) (lf 1859779)) (node (lf 3326221) (lf 6936768496512700645414) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187973) (lf 3244369) (lf 118761215164496) (lf 1187973)) (node (lf 26941189349391) (lf 136350046027804) (lf 26941189349391) (lf 26941189349391)) (node (lf 8117504253868195217548) (lf 8265060178308352278580) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 87970325725196) (lf 1859787) (lf 1859787))) (node (node (lf 14027071633) (lf 3506557) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 16107044892) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906933904) (lf 16107044918) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958515) (lf 6936696429023057936404) (lf 958515) (lf 958515))) (node (node (lf 15944730714125) (lf 11678048302) (lf 15944730714125) (lf 15944730714125)) (node (lf 2072765) (lf 963872585442574394) (lf 2072765) (lf 2072765)) (node (lf 1720522) (lf 123158993305676) (lf 1720522) (lf 1720522)) (node (lf 1121531563521933496) (lf 990895278289027098) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811084653856798556166) (lf 963882479503720524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393167559) (lf 7600896323561772761134) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 139654083887216) (lf 1892455) (lf 1892455)) (node (lf 3293463) (lf 103365904662576) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 120958627840056) (lf 1335429)) (node (lf 7046897705) (lf 16912449543) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 126455514972206) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642341) (lf 9371981940512506298464) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1026919677798285340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858267791) (lf 138550545711156) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941709) (lf 120955675049996) (lf 1941709) (lf 1941709))) (node (node (lf 98966248267908) (lf 3624108039) (lf 98966248267908) (lf 98966248267908)) (node (lf 65424633159703) (lf 1117024657037197340) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 1144050653250650166) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 855765299369590804) (lf 8389599349) (lf 8389599349))) (node (node (lf 87971601760398) (lf 1026919677798285319) (lf 87971601760398) (lf 87971601760398)) (node (lf 12819308705) (lf 1135020366399242318) (lf 12819308705) (lf 12819308705)) (node (lf 53332690051153) (lf 125358150811726) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089087) (lf 7010609512704666730528) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1220741) (lf 3227961) (lf 118759872987196) (lf 1220741)) (node (lf 1400995) (lf 1117018060839911524) (lf 1400995) (lf 1400995)) (node (lf 13893198019) (lf 9298194936729743179822) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388457) (lf 15235153968) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113811198713999) (lf 3342697) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450153) (lf 918836583665713180) (lf 1450153) (lf 1450153)) (node (lf 62127843434513) (lf 9372026952319524274228) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718439) (lf 747675609777618958) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 138547525812252) (lf 2214797335) (lf 2214797335)) (node (lf 16711622837) (lf 1135002774213197870) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348809) (lf 125356808634426) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 96767089967126) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805829777) (lf 123154228576310) (lf 10805829777) (lf 10805829777)) (node (lf 13624713411) (lf 1144037461258649696) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 9372026966613175435342) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 10738188320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139269) (lf 3162439) (lf 108864805060676) (lf 139269)) (node (lf 12685025421) (lf 95668115193884) (lf 12685025421) (lf 12685025421)) (node (lf 114912724082885) (lf 7527109350565335220276) (lf 114912724082885) (lf 114912724082885)) (node (lf 909387) (lf 82472767504396) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 1144026463994478620) (lf 1482805) (lf 1482805)) (node (lf 132505178595473) (lf 1135019264605519926) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 108861181181966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416458905) (lf 125354929872996) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 1294390) (lf 1548349) (lf 1548349)) (node (lf 136904298930377) (lf 9298185936127558189114) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 127553416003606) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10773132748219717271556) (lf 1008908580038639674) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026930679425286276) (lf 8264952088618760306734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 139653010145376) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260687) (lf 101166210285606) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253521) (lf 3277139) (lf 120960775323736) (lf 1253521)) (node (lf 34637770743823) (lf 837765192095219740) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898083468) (lf 9150503893848021368884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 7231916387398939181068) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 1008923970718318620) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151123) (lf 1008923970718318646) (lf 5839151123) (lf 5839151123)) (node (lf 811091) (lf 87970862596116) (lf 811091) (lf 811091))) (node (node (lf 51129237069837) (lf 1116988373152940037) (lf 51129237069837) (lf 51129237069837)) (node (lf 69823216705583) (lf 1080966175754420282) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725987057693) (lf 136353133035596) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121530463204868280) (lf 12751192090) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 127005338427555) (lf 1135020364855738446) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 8855274920576303972398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 8486511197877514797142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244315) (lf 108863462883376) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155655) (lf 3277089) (lf 11811930160) (lf 155655)) (node (lf 1035923583015338118) (lf 15033171975) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 8265060175009817395246) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 9371972927815693402198) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646761) (lf 3227993) (lf 127558113624156) (lf 1646761)) (node (lf 97318524510351) (lf 1080959575597105180) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 8265069185507607035956) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 846753702068322316) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 9059926021) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1080987063388209180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728707) (lf 1144031961552699446) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 91269397528596) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477261) (lf 1144009971924451374) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819226783) (lf 13691502668) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 8486466156383682871372) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 14496235546) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335435) (lf 3211569) (lf 7674701321951836094524) (lf 1335435)) (node (lf 11879653541) (lf 17046757502) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 8265105211006091182126) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487591464) (lf 9298240002412830916708) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9887797112474236461060) (lf 3391845) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1450033) (lf 112155286749212) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 9298122882434240004148) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584210991) (lf 6124994650483552600078) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777044238889312262) (lf 229381) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 66524279136309) (lf 810743601041932334) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 8265060181606887161914) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 972858889681436692) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 1135006071204577332) (lf 1318945) (lf 1318945)) (node (lf 12416589985) (lf 15436333158) (lf 12416589985) (lf 12416589985)) (node (lf 53332555800657) (lf 139651802185806) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544365527102) (lf 103364830920736) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 188423) (lf 3440955) (lf 127555966140476) (lf 188423)) (node (lf 11745452171) (lf 1080990363332509798) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 9372080992216517935150) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 5903597691702104670220) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600770206283894702214) (lf 3375473) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 1080966172666970140) (lf 16174686377) (lf 16174686377)) (node (lf 62127843418129) (lf 12482723894) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 792711606051405838) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893717) (lf 98966650789940) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 927840489888661556) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769417) (lf 139650460008506) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 7969840199041750106134) (lf 7986798679) (lf 7986798679))) (node (node (lf 1008894837821472912) (lf 136348368306230) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 1117019162029260902) (lf 1613893) (lf 1613893)) (node (lf 123709555343520) (lf 125358687682646) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260681) (lf 101166076067876) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598041) (lf 3457357) (lf 114362497499206) (lf 598041)) (node (lf 846773498378748044) (lf 113260301500444) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 130306155323589) (lf 8412553066105004310580) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958125) (lf 1044912086343434252) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 3187075) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 1117005965339246620) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 1080977167783411766) (lf 132505178579089) (lf 132505178579089)) (node (lf 8892402629997261095088) (lf 127552879132686) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10404224881745549475850) (lf 810743599364210734) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107381) (lf 131951999451190) (lf 12685107381) (lf 12685107381)) (node (lf 1117012018962432152) (lf 9372080998813587701818) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775456441) (lf 87967238717466) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12148088997) (lf 1116994971095728186) (lf 12148088997) (lf 12148088997)) (node (lf 56630687899719) (lf 11677384750) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 139653278580836) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 108862791794726) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 104465953177656) (lf 286731)) (node (lf 3825541159) (lf 15436128358) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 8486430111093989425198) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 9372062999808240975958) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812062219) (lf 3342685) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 98959670804508) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 9298086853637220974644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177933) (lf 104463000387596) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 10604306460) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1080989262411497500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 1144037459110920246) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023635) (lf 101165002326036) (lf 2023635) (lf 2023635))) (node (node (lf 51129237020685) (lf 927840484519739397) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551866527) (lf 1080976071359070284) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701911) (lf 9371909871923351961676) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852565098911132447113276) (lf 15570108442) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597603) (lf 3424565) (lf 107764756545596) (lf 1597603)) (node (lf 15637815465) (lf 1135024762902249558) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 9371909855430677545006) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 9372081028500401651824) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3408231) (lf 1171471) (lf 1171471)) (node (lf 1369155862660448272) (lf 123151745204252) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1071970524325265550) (lf 8855446060660679245876) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523735119) (lf 9529671694) (lf 8523735119) (lf 8523735119))) (node (node (lf 118208171532435) (lf 123151744991239) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279119897) (lf 927837191353778222) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108004270019068102) (lf 7896134307331279798330) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980549861) (lf 9932881940) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756950164750401552) (lf 102263507337270) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 104466222547104) (lf 17046945918) (lf 104466222547104) (lf 104466222547104)) (node (lf 12986944728738600517712) (lf 9371909873022863589454) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114775742) (lf 7674737335355692335136) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 1237127) (lf 3547567) (lf 114361960628286) (lf 1237127)) (node (lf 12685025451) (lf 1144040758115811430) (lf 12685025451) (lf 12685025451)) (node (lf 51132727140365) (lf 12080037940) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579047833768) (lf 6051198665889813790732) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 927853678659469340) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 1080966172666970166) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992464) (lf 101164599672846) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893333) (lf 102265185689658) (lf 10268893333) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 1080962877219536948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048137830297584074776) (lf 9298122885732774887482) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130791) (lf 108861718052886) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476967587) (lf 138547525812278) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 1135043456143425656) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811075) (lf 138552827412566) (lf 811075) (lf 811075)) (node (lf 3195149) (lf 114360215797796) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253511) (lf 3490127) (lf 13288325190) (lf 1253511)) (node (lf 1062952877562298508) (lf 125354929586204) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 121509793800333) (lf 7600977391653600460852) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 7674566187574735667212) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 15033171996) (lf 103916265447603) (lf 103916265447603)) (node (lf 8265082710607389065360) (lf 15033172022) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974965) (lf 936830091722440724) (lf 974965) (lf 974965))) (node (node (lf 18143888236557) (lf 918829990421299246) (lf 18143888236557) (lf 18143888236557)) (node (lf 16980091067) (lf 918836589168787514) (lf 16980091067) (lf 16980091067)) (node (lf 1802450) (lf 9150512914241415659596) (lf 1802450) (lf 1802450)) (node (lf 136905641107641) (lf 11811553306) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1368103) (lf 1144016568994218042) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1116988373153005614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 139653412798566) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211543) (lf 127554489745446) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 972878680890736696) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 16643981319) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 117659421818926) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 9298185957018279116896) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 12080021532) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300615) (lf 125356405981236) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941733) (lf 108861046964236) (lf 1941733) (lf 1941733))) (node (node (lf 83572884127876) (lf 98965106622492) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638441930775) (lf 1117019159478976540) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 1135039055815114806) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 8560136008302017871892) (lf 1728691) (lf 1728691))) (node (node (lf 105014166282391) (lf 12080685108) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819341489) (lf 1008919576832639054) (lf 12819341489) (lf 12819341489)) (node (lf 1576329145255452750) (lf 9298276018015710412876) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 139104597278908) (lf 7674638256163890004000) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 303109) (lf 3473719) (lf 936852082894962748) (lf 303109)) (node (lf 3959775267) (lf 1144037459715145824) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 9298167915131978907694) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 720657310883774484) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593105863934074886) (lf 3539303) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879702697) (lf 136347495350300) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412361) (lf 9371972909123995729972) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114734831) (lf 8560027918612425900046) (lf 17114734831) (lf 17114734831))) (node (node (lf 963857191810515078) (lf 131950455947292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11511308765289616048152) (lf 1035923582410866734) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108004270018969750) (lf 9298086856935755857978) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023543) (lf 90170020102166) (lf 2023543) (lf 2023543))) (node (node (lf 10625756950164750401552) (lf 442373) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 1117010365936238678) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 9298185947122674466894) (lf 123709890961617) (lf 123709890961617)) (node (lf 3416479) (lf 118757993938976) (lf 3416479) (lf 3416479)))) (node (node (node (lf 139271) (lf 3260741) (lf 120959030493246) (lf 139271)) (node (lf 12685025445) (lf 1135043454599921784) (lf 12685025445) (lf 12685025445)) (node (lf 100344827885064449117683724) (lf 1080962874132054068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893003) (lf 8559955859918876213260) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 3539315) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 1035940071326973980) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 13690830902) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312604388730732592) (lf 8560145012202737745934) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780629) (lf 117658348077061) (lf 10805780629) (lf 10805780629)) (node (lf 104466222637226) (lf 102265185058870) (lf 104466222637226) (lf 104466222637226)) (node (lf 123709622509721) (lf 9298167921729048674362) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 990874387702579222) (lf 16577781975) (lf 16577781975))) (node (node (lf 8338730055520019054755) (lf 927843786745823290) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 7527082325669036064814) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 131956428636256) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 792724800190939174) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3260753) (lf 120960238452816) (lf 1253509)) (node (lf 34637904994343) (lf 138549069316124) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 8412634130898297126964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 7231862344203410636812) (lf 1859755) (lf 1859755))) (node (node (lf 14027202705) (lf 3539325) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 16643981340) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609772716176) (lf 16643981366) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 7674566191972782178324) (lf 974947) (lf 974947))) (node (node (lf 33537051025429) (lf 1008901983103090734) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 1008908581716361274) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 125358016593996) (lf 1810525) (lf 1810525)) (node (lf 1121531563521802424) (lf 103360401735706) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88859811120682653817520134) (lf 1144026464464650316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 102266258800686) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 138555109113976) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326231) (lf 855780692532379696) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 12348801080) (lf 1138823)) (node (lf 11342766245) (lf 16912539772) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 131953073193006) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 9298240000213807661152) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143965709) (lf 3473761) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 1080962874132037660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 139650057355316) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 9396011020) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 9060139036) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1135039055815114780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 1144052852273938486) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131109) (lf 104463537258516) (lf 8121131109) (lf 8121131109))) (node (node (lf 104464343359638) (lf 1035926879268028468) (lf 104464343359638) (lf 104464343359638)) (node (lf 12819243169) (lf 1144027565653999694) (lf 12819243169) (lf 12819243169)) (node (lf 53332690051105) (lf 126457662455886) (lf 53332690051105) (lf 53332690051105)) (node (lf 69826438225983) (lf 7674692299359418548256) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1351813) (lf 3277113) (lf 990895278423507004) (lf 1351813)) (node (lf 1532075) (lf 1117018059967332359) (lf 1532075) (lf 1532075)) (node (lf 1695947) (lf 9298239972726016966702) (lf 1695947) (lf 1695947)) (node (lf 136904835899593) (lf 15235416144) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938911371) (lf 3359083) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686377) (lf 927843783054671900) (lf 16174686377) (lf 16174686377)) (node (lf 53331750395977) (lf 9298276004821570879540) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 8560036925811680657422) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410071) (lf 139647037456412) (lf 3825410071) (lf 3825410071)) (node (lf 16711622825) (lf 1144009973467955246) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769431) (lf 126456320278586) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 6936804516513626652694) (lf 8121147447) (lf 8121147447))) (node (node (lf 123705863954577) (lf 123154362794038) (lf 123705863954577) (lf 123705863954577)) (node (lf 14161584323) (lf 1035953269224816740) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844560) (lf 9298276019115222040654) (lf 123709823844560) (lf 123709823844560)) (node (lf 3383707) (lf 127554087092256) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204805) (lf 3211591) (lf 114362363281476) (lf 204805)) (node (lf 15906349233) (lf 98966650126364) (lf 15906349233) (lf 15906349233)) (node (lf 114912724082829) (lf 7600896326860307644468) (lf 114912724082829) (lf 114912724082829)) (node (lf 909355) (lf 720652908340920332) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (node (lf 33538661834773) (lf 13825064988) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085556937) (lf 13825065014) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057660081) (lf 114358739402766) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563942553) (lf 126454441500774) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504349) (lf 117658348077110) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904298930329) (lf 9298239979323086733370) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164312) (lf 846764694902669338) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10773348921001831055364) (lf 1008908580172857402) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026932878649892996) (lf 9297969756748374245422) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280612) (lf 126459138850916) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326223) (lf 7010609516003201613862) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384593) (lf 3424599) (lf 1044953867785846872) (lf 1384593)) (node (lf 34637770711055) (lf 918829986595848220) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 9298077846437966217268) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 7674638245168773726220) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 1026938369496236060) (lf 134702591025301) (lf 134702591025301)) (node (lf 1522263958621798418) (lf 1035945568885194806) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 811059) (lf 7010501419716539875348) (lf 811059) (lf 811059))) (node (node (lf 51131384569883) (lf 1116988374025961518) (lf 51131384569883) (lf 51131384569883)) (node (lf 69823216672815) (lf 1116994972773449786) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725718491165) (lf 138552156323916) (lf 68725718491165) (lf 68725718491165)) (node (lf 1024123) (lf 1044943972181000218) (lf 1024123) (lf 1024123))) (node (node (lf 783718705347707014) (lf 1144027563506122757) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466154191170060422) (lf 9150422825756193669166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 8855446079352376918102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277083) (lf 114361021104176) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286727) (lf 3326241) (lf 127555160834096) (lf 286727)) (node (lf 1384489) (lf 15033491552) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 9298077843139431333934) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 9298194958719975735382) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7379454317793767374980) (lf 3277145) (lf 15570108510) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 1116988373152940060) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 8486430114392524308532) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 103363488743436) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161191059) (lf 8925708295) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1135030259721961500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728659) (lf 1035951066443415606) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 6936768486617095995412) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521677) (lf 98959670804485) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325167) (lf 963882481047224396) (lf 17114325167) (lf 17114325167)) (node (lf 139103322218701) (lf 8855401037858544992332) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 120952588042266) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597579) (lf 3244337) (lf 7969849227131725791292) (lf 1597579)) (node (lf 12416524453) (lf 1008923973335646294) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 8855401021365870575662) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404901) (lf 9372026978707803340900) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758472331) (lf 3424613) (lf 13758472331) (lf 13758472331)) (node (lf 62125695688721) (lf 113254932594716) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781587041621250719886) (lf 9371909858729212428340) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735143) (lf 7305586271203111387150) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777044238822162438) (lf 1089564) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136297) (lf 95668115259438) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415255) (lf 8855355991966666555450) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980582645) (lf 118757188632596) (lf 16980582645) (lf 16980582645))) (node (node (lf 53328528777241) (lf 1144013270325116980) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295642878112) (lf 16107421808) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332555800609) (lf 8855401038958056620110) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457101795695841518534718) (lf 855771896439357472) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 319495) (lf 3473723) (lf 107764890763326) (lf 319495)) (node (lf 12550758563) (lf 1117019160351539302) (lf 12550758563) (lf 12550758563)) (node (lf 51132458688581) (lf 837768490630168628) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052579048063144) (lf 78074720927756) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686353) (lf 1116994970222805020) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192721) (lf 963872580610506806) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762097385646) (lf 8560081961807954444302) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825475609) (lf 98966650806324) (lf 3825475609) (lf 3825475609)) (node (lf 34638576115739) (lf 12080889908) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769369) (lf 8265105217603160948794) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798647) (lf 846759199626461206) (lf 7986798647) (lf 7986798647))) (node (node (lf 1335331) (lf 138546787041285) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1135033560538775654) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013430876934635680) (lf 126458199326806) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293449) (lf 7010609514903689986084) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014184452) (lf 3408207) (lf 972886377472131142) (lf 79791760605869320014184452)) (node (lf 1062952877965000868) (lf 1294364) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912724033677) (lf 8855274923874838855732) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 9395453964) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 3219847) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1135020364117164060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 1117005965339246646) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 82473304375316) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1270030489893355530) (lf 95666437537838) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1548475) (lf 136350046027830) (lf 1548475) (lf 1548475)) (node (lf 9150593986187843141784) (lf 113263388508236) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775325369) (lf 10737680410) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15369314469) (lf 1135009369605242938) (lf 15369314469) (lf 15369314469)) (node (lf 56630151012419) (lf 963865983540707374) (lf 56630151012419) (lf 56630151012419)) (node (lf 130307497435301) (lf 131956831289446) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293461) (lf 114360350015526) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 107764488110136) (lf 548875)) (node (lf 7046766631) (lf 15436144742) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 9150512897748741242926) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 9372081014206750490710) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9597722763) (lf 3162463) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 837768490630152220) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364581849158054887438) (lf 9371873829932193398836) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1974509) (lf 7674728317161321299980) (lf 1974509) (lf 1974509))) (node (node (lf 83417800140907063963435012) (lf 95666437472284) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930803) (lf 1117018059967332380) (lf 34638441930803) (lf 34638441930803)) (node (lf 48934106587159) (lf 1135032458745249846) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023603) (lf 7010609506107596963860) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569877) (lf 927840488210939956) (lf 51131384569877) (lf 51131384569877)) (node (lf 140200551768223) (lf 1117004868378099788) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825498701903) (lf 9371954907919625748556) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104127525053) (lf 90170691190816) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 7969885255928744820796) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1035951068658057312) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 8412724199592309817390) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404873) (lf 720652912837263372) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43433863553039) (lf 3424615) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450159) (lf 125351036895260) (lf 1450159) (lf 1450159)) (node (lf 1712209) (lf 9298167918430513791028) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087))) (node (node (lf 711652314142883974) (lf 123154362794012) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11511025036863824265240) (lf 11678236718) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 972895731106496662) (lf 8265069188806141919290) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549813) (lf 127553281785876) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297089471455658008) (lf 102258474139655) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 104465954111648) (lf 1008923974879150166) (lf 104465954111648) (lf 104465954111648)) (node (lf 12986944728738600517664) (lf 8855446074954330406990) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17114710206) (lf 108862389141536) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1368199) (lf 3178821) (lf 972881979425620030) (lf 1368199)) (node (lf 11879669901) (lf 1135039056419192944) (lf 11879669901) (lf 11879669901)) (node (lf 51132458639373) (lf 963869282075590708) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052578913616040) (lf 6936642381429482881036) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1140973581) (lf 3359091) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 13690830876) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461164236816) (lf 1116994970222805046) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992432) (lf 846754801579950094) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 112160790339660) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 1116991674238566452) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691900407449987383320) (lf 9371909862027747311674) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130775) (lf 114359276273686) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013838499) (lf 139646903238710) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512800755716) (lf 1144050655398183032) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876195) (lf 139652339056726) (lf 1876195) (lf 1876195)) (node (lf 3244301) (lf 11006623780) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384583) (lf 3178833) (lf 127556637229126) (lf 1384583)) (node (lf 1062952877964951692) (lf 126454441230364) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 130306960629901) (lf 112162266251316) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 8117288045344570212364) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 3441021) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 15301640220) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 15301640246) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958563) (lf 1044916484389945364) (lf 958563) (lf 958563))) (node (node (lf 33537319477275) (lf 927837189676056622) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548469) (lf 927843788423544890) (lf 1548469) (lf 1548469)) (node (lf 1802442) (lf 9371873843126332932172) (lf 1802442) (lf 1802442)) (node (lf 136904835801273) (lf 12348489754) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 56628540203047) (lf 13691297868) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 1135002771930923054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 136355548954736) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227927) (lf 101166881374256) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 118759604551736) (lf 1138821)) (node (lf 3825606697) (lf 16644104312) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 123156980039726) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 9371972933313251541088) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624270987) (lf 3342687) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 963869282075574300) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 131953475846196) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484301) (lf 114358605185036) (lf 16980484301) (lf 16980484301))) (node (node (lf 810731505810817156) (lf 3624108037) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 1135033558256893980) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641470487) (lf 1144046255204073526) (lf 52232641470487) (lf 52232641470487)) (node (lf 1108019663920054450) (lf 103364025614356) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 105014166282383) (lf 12080021511) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819341473) (lf 1035941174596911182) (lf 12819341473) (lf 12819341473)) (node (lf 1843297) (lf 117661569302606) (lf 1843297) (lf 1843297)) (node (lf 139104060407996) (lf 96767761055776) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 565253) (lf 3522871) (lf 114361826410556) (lf 565253)) (node (lf 3959775243) (lf 1035953267547095140) (lf 3959775243) (lf 3959775243)) (node (lf 1679563) (lf 9371954891426951331886) (lf 1679563) (lf 1679563)) (node (lf 136905372803301) (lf 15234924564) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938927759) (lf 3211625) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 138546787041308) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192783) (lf 9298194940028278063156) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 90169483231246) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 136348368306204) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 1080959578684653614) (lf 12416622761) (lf 12416622761)) (node (lf 1108003719927611542) (lf 117660227125306) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523817079) (lf 6936723451720333836310) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805829785) (lf 1089590) (lf 10805829785) (lf 10805829785)) (node (lf 5570601027) (lf 1144031963700510806) (lf 5570601027) (lf 5570601027)) (node (lf 123709890961569) (lf 9371981930616901648462) (lf 123709890961569) (lf 123709890961569)) (node (lf 3482023) (lf 990879885260718112) (lf 3482023) (lf 3482023)))) (node (node (node (lf 204807) (lf 3293509) (lf 12751454270) (lf 204807)) (node (lf 11879620749) (lf 1144052852743716988) (lf 11879620749) (lf 11879620749)) (node (lf 100344827939109294114947084) (lf 1135006070465806388) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892971) (lf 81373255860236) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1080976068271767580) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353743) (lf 963882476215304246) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 104463134605326) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393365) (lf 117658348077063) (lf 12416393365) (lf 12416393365)) (node (lf 103366643826858) (lf 112160789856310) (lf 103366643826858) (lf 103366643826858)) (node (lf 136903762043081) (lf 9371954898024021098554) (lf 136903762043081) (lf 136903762043081)) (node (lf 1144050661371723990) (lf 120956346138646) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 98967723868206) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 136354475212896) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 96768163708966) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384581) (lf 3342673) (lf 13959413840) (lf 1384581)) (node (lf 26941189316623) (lf 139648580960284) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 8486421107193269551156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 90169349013516) (lf 1663147) (lf 1663147))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859493557) (lf 16912449564) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 16912449590) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7969714097152671875092) (lf 974931) (lf 974931))) (node (node (lf 51129237069845) (lf 1026916381478387758) (lf 51129237069845) (lf 51129237069845)) (node (lf 34638576148527) (lf 1026922980225876026) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725987057741) (lf 126457528238156) (lf 68725987057741) (lf 68725987057741)) (node (lf 9187586568371679461560) (lf 12616957978) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 96218610196643) (lf 13825531982) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023109831) (lf 7896044228741662457902) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 139654620758136) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162395) (lf 104465416306736) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 127555697705016) (lf 1204359)) (node (lf 11879653543) (lf 17046683653) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 136351119769646) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738601) (lf 9372026976508780085344) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959783715651726) (lf 1116991671687872540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 8486466143189543338036) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 127552744914956) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256632912558071889926) (lf 102263507337244) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 1144046255204073500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 7600977394952135344186) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131061) (lf 107762072190996) (lf 8121131061) (lf 8121131061))) (node (node (lf 104464343359630) (lf 1080962875541815348) (lf 104464343359630) (lf 104464343359630)) (node (lf 12685090993) (lf 14362591318) (lf 12685090993) (lf 12685090993)) (node (lf 53332690018385) (lf 131955220676686) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529118) (lf 8117414157129253093408) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1613957) (lf 3309881) (lf 120958896275516) (lf 1613957)) (node (lf 1400971) (lf 1135032459349426276) (lf 1400971) (lf 1400971)) (node (lf 13893197963) (lf 9372026949020989390894) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 14496325720) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124955787) (lf 3391851) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450129) (lf 12482723868) (lf 1450129) (lf 1450129)) (node (lf 62127843418185) (lf 9372062981116543303732) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 91268994875406) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 95668115906606) (lf 5972893719) (lf 5972893719)) (node (lf 16711622809) (lf 98966650142772) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348761) (lf 131953878499386) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800679) (lf 101165136543766) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813471) (lf 125353251864630) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 1080989265498603620) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 9372062995410194464846) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3227975) (lf 120959433146436) (lf 204817)) (node (lf 15906250893) (lf 10603642908) (lf 15906250893) (lf 15906250893)) (node (lf 112713566560397) (lf 102266661453876) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 792710503452590092) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 963883575726948380) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 963883575726948406) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 118756785979406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14564139161) (lf 136350046150776) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 123155906297910) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867454570696) (lf 9372026955618059157562) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164280) (lf 936836688792256538) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88255274414891845003001860) (lf 1026922978548154426) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 9371756733043346669614) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 131956697071716) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178773) (lf 103365233573926) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646737) (lf 3473751) (lf 14496284760) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 11677319196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784587) (lf 9371864822732938641460) (lf 52232238784587) (lf 52232238784587)) (node (lf 8389533805) (lf 96766418878476) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 1117010363385823260) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761491) (lf 1080981565829988406) (lf 1761491) (lf 1761491)) (node (lf 679987) (lf 7231862348601457147924) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 1135002772535476270) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 1135009371282964538) (lf 12819325103) (lf 12819325103)) (node (lf 1567305453124812828) (lf 139651667968076) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 1040507) (lf 13288128538) (lf 1040507) (lf 1040507))) (node (node (lf 8486285992611741450374) (lf 1144027563506122759) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 9297996778346138517550) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 9298167937122211463254) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178785) (lf 972874282844225584) (lf 3178785) (lf 3178785)))))))
set_option maxRecDepth 524288 in
private def p35558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211a90dc6b709ae1b8290cc6b50f55485e01c803d0dc619c41345213a426485616086e2a42700e401e8671058209a2908c6b507121eaa907c6b30c1548363a785530ee1482e35c82b90dc522be2e7920a90d322bc46f8868a4171ca431b85e89153233445440b3808602ca904c6a70bed1f0e46b87c300cd481e43b81ad1096201a902c8a711be23ba8f8c1b323e21532440c8810fd723943f552038aba021a8f2c15b23c9234647688d10e0148060d691efa3de1fba441c8830fc3239c3f04825904a0ab20dac803036947fe07d8120a3fb054c097513183561f3689887cca3f715748fcc4e9010d47de1be8bfea3c333448f08d1ca3eb0b2c1668c569067237c41948d391be234c38048858fb2235c44251f38ffe1f5647287d4a3e322148f7c8d7100547b68de8846a3d70ddc68e487f8e8a146c43f85f6a3d3239c3e651e782ba47960788086a3c70de48f0c37b17dd477e0798086a3bb0dd41d751db8f9a239c3f64831a14e20c23e2c0670f8a221a8ecc88511ae21ca406c8d71019290e5208a43010d475e0748086a3ab057c04351d3858e0b1404351d185661ae414f51cf89fe0f041fc51cd8e1a15aa8dbc56f0ada19bc8db51cb8ea21aec3d5489f8f020de444f48a1846a076a43ec8df10f921b6450886ca393057c11591c781ea021a8e2c84d1091470e157829aa3830abc14f51bf906a46f646688b0a29f198c8a78846a29b1e041bc914c91ef23dc42087a18efe1e8437c8348a377437447451b98ae646de38687b0a36b23b444d51518b9645428d9c73f0d4e1e7a8d8c3e90bed434e8698350a35f1a2c3c95091884a021a846d08d06ae42448b8c2d522e146b63ff87f791ca1fda8d5c80523531f14033508d8cee091c124908c9077235c41d483f912a20fa8d3c6030c95469634686e0a3471a843cf51a18d721b9a8cfc8c10cc5467635a87a8a333160c8cc86690f2d466e347843d22fd46662c18795232f1c1c2b551958ea61ea23dac7b511d5464e25986d08f7b1ef44748786a323090c1bf8354a31f0b5416b916d0cf1463606084a8a3170d4438787b08f4b1dfc3d2518984920d5a8c3c07f010607128c2c6ad0f4944e635a87ae913f1d0c3d147b98f72227a2b1c06722720cd22afc55f0106158a8c1c7530a6b0e0c3d6452f8a6a1c3429751818d5e1dfc3a1837d0f4145fe35b8678a2fb10fc21d802ea2f71dfc3c287b722f31dfc39f86a70f4117ee2e585faa2ef088c10e85ea917b1ef445e8662a2eb1e3433188e911f222f28b9c2b9075945c616b916f88861104017516d887210d4017516b86da1a641335169a2ae23f28b3c38106b145963a085910f3d21964668864a2c7161c8b0c6970f2d457e367915d91d623b4463515ba126231288ec69b223922fe35088438efe1e82411cfa91e3a05fc746481d84860a7a3dbd14511ed0a062e58663117e1ed440e88ad11f60a042fd848b0f4d12262e58843108e1ed43db881d115a230414085fb0912198a3ddc7bb1045456640f915791be22ba8aac23304fd454e1b990f0a2a30fa42fd487f9162233443f514f919a23028a6c2cd0691452e32b86610da209cc248514989fe15aa3cfc77f0f3d451e25786cca28b23e44745143919a20828a0c77f04660dec14087a71042233447f513f83fa1afc100513d809e07f435f90faa2770ccc0339139907a1f1646187c4a26f0ee41fd45ff809e17fc14581fe861b00f410e81cb03d50c0e181870906190a1e027821f050e07f289ac14101fa043c0d791338fc244c64738800a25f13fc2b6512d81ae06aa082c107020a1c5a895c2cf06a144a638787150a59442e301841f2215449e2e886050cf1449602883bf08660fe2891c04f047208ec0ff5121843e0874133511f8832106c238511d847a19e288dc6bd086619e2884c2392211446600780010791442e027910aa22f013c1108086a22b085c19751138156444611c869b221f10dc33c510d80fe01f4035910b840200b41fe51098d7e0a72883c051083e021a882cfbd0d963eca881c3991f2d4406055869b04cd43fe1cd83a51fed202e473880aa1f7087487d50fd87363f8287dc04f0396080287cc28721ef013c10f820290b7239442d50f58e9643ca26ec4dd010d43ce36183870f5543c6348872d0f2543be19e833f010d43b62148086a1d743ac3c688e90f7a210446783490cbe1c02875c6530cae1c041a488d311be2112874c3812195439e0818118a1cb01ec2b050e38d8a12b2870c4ff213e15cc86fc44107f5437647c8840a1b71dfc1668743069e42a43d044f1a17216b2275c4eb00fe13c286cc4b1085e115a86bc6992191435633590d38e121e4a868c359219f19dc12382492117422c2b950cd896216c2865c23d06ce0d52864c3730f25431e167830aa18b0674146819aa187173c2f450c18fde235c3ec50bf886e15c285ec33b060d42ee2118770a173424c44c50b78e4e42ca85ac7270f2942ce34c8792a1631e2c32b8348a15f13fc856c43d0ad542ae21e8572a15323ec853c8ed108542961658348a14712c42d650a184ce0e64182486f8faa2394437509f887a427627f8572a1371c6c3438786a1330e243d75097859a0d3284ac3b908321ca41ed509391f223da848c571211f1c541ab508d8ae2422e2828507005d42261df84008c8f162c21783e90919191632280850c8d) (ReplayFast.packedGroup 6 0x212c44b488d9096223242cc84b10b1223e42588ba9117212c4454877909621da431c84b10c521ee44a88b8905722544154819912a2062408c89510210056473801490a3239c42847f991ce1fe23e3c8e50f8d21e6472888e90272394409470191aa1c023e4c8cf0e0113f643d84fc8f8f21e427e40678f92019a3e0c7c700cd1efe3e080668f671efc03340158f6600528c2c77f23090d263c08348869f1e041a7434b8f020d2a1a6c78106991e163be87848f1b1df43c6478b8efa1e2a84dc77d21351e9e3bf87a68bbb17242ee50df80a2437a24ac051092927d602589f485871a3c16149678ba6259a8fec04d23f9483e2e8920e9183134c46048498d1a212291fc68d247d473e02891cea3a308e48e845ff843e17fa89ec21d227944fe027913ea2ef173c8bb513780a244da8b5c23d22d545963569164a217088c88541fd809e07f20ffc04f03fd08060278200840b013c10243fd80a20ff2200c05108010fee02883fa87f301441fc43ff80a20ffa844c0512111080e0278202815700e405541d58baa07521e1c5d30785046601d8118822b00ec08a40c78096031a065c04b019518462e88610a1cf00ec8734131809a04c209ac04d026904ce02681328193012c06440c38096030a062c04b0189045e01d8116825f013409752558076046a2f5c5cf0bd517be2e785ee8c1f1744307460d8ba21832305c5d10c1518262e8860883d700f40f543d9807e0f621ebc03f07ad0f6e01f83da87bb00fc1ee45ed8b9e17b22f8c5cf0be146d602591b4916300f445848af8d1222ba912c68f2449425601f9094a4a710f433c524d81860254922c0970cf1490e7f686cb1fcd48de0f786191fd9489e1fe85d307821c5a909c5010a0600ba901cfa5206e16ac81d51b581d2125c4fa50bb847203a4077829d148343ec1344495892a437a4fac097018927ae025804f0539278639486370ee1276e028852e93ab10bc258849085870b0c26d49d38e7e1d0470349bb9dae09dc7f049ad935a163c2c68daa935b36c42c88dfe8bd31ca485d85e893333db40b68e7e931f1d3c29887070ee91dee09585590ef5262e35786a718751dee3a7852f0a62106c1e083fa8ef31de4381877a92cf107421183c2923f156c901491982d605fc73148eb8aba1712460c6b7086612a2458c06f004207aa424c6b709a61b9a26dc6b709b61b9a034d22500d12106424884d244d1ef63be87bc80d300ec01e922300d1111e2e586ab0e8e276a034d213249a00fc457924f088e491403489651332262c4d386830e420a06119828080d3111c909924f00d10a061bd89ba80d34914926877d007e22bc034897713be2904160921706f61abc8a28613214a28dc42385cb0e7e233445885f903de26fa034c723248a493401c8069003600f403b8683108207f491c828112d6260c4bc82c104d20de4353823111ed0a06926828106ee0df44f5428180d201dc00d81fd24721a0c2e48723249a1df401c803d050121064208966914746d44754841a48a493442089ad06f6273a420c6830e4649149268039007a27d435782c104d208c447b924d135920860df83ae888f484c926924f0efa00fc4578069003601dc1ba891903fa48e422389651332262c4ce85c90d0608cc166834903de1d1c355884709122334410898e888f484c92784471231208641088b10d6e09fc92185f88cc7184c371444780d201dc00d81fd24720dd4926877d007e22bc223897713be28dc85282c10b9607bc3a386ab108e485c4668613116217e2223c2c90e460dd4926877d007200f401f8683088e25ac1608269046219dc4878349108223e4474878d0aea15f491b44478d061724391806900ee006c0fe923906ea49343be8039007a4944140c9f50d5e0b0490b82690c2608c433886e7123e138426b8281214a210442388f9119a228c47488c10bb61e34331844713dd0a06357874313c2274c4ea81ef085e0a0248fc6af0d061c8c47b891e93b707bc2fc491f93c2276c48f857b22f549463a5919ca49f00e401e835b149b0b0413749bb8d5e23de3be88f69233493448c49b18e0e14843ba491993120dd43be803f115e1c8c4d689bf12ce4294341884111f223a448c878d0afa15d44d889ba93eb00fc4578a410582485c8a2861313ea2932926c03d0072491a925d15904fd26c691f89b0a4931c8434187878efa1e1a91cc5d12471491e160823d04d149163a59218a487184c15286e2a4833f2478b82e3201548fe01c803f09c211ea91ec6b709ae12aa4ddc9190af626ea3c4c77d0f11429611990a4a4773bec0b98e72a47318b43a6920ea46f11e44b6424d849a19e291ac2a504fd48ce77d92319ce605cc7b3522f8d6e135c37351458c5a3d7635986e291ef1e1c8a288f690d723344354e6ba45a39ac0b98f5ca45b05ac0bf8e6093eb1a0c2e487230efa00e401f89eb245a260c11982cb069210b442088f9114623a42ed878d0aea111c23c89f48f7b1ef4420451f8a3e1c5a916c9eb130608cc16583490d56453a915c2d90e2d48a63c0823306ee0d22913c90322f1484e9099225807200f4159823904d1484e4bf803b007a484c4d19223867648861b78302a427484c3168a490d56184c01f88af147e172401c803d058209a41378231047a0d6c4f38781059627243a381ef06ee17e48f68348a43f19c4373521da286)) (q (ReplayFast.packedGroup 6 0x3ec08853a382224d0c46a53a18bc607aa9cfc21d03f94e76087800b013d4e6e2928130a73314242b053978ede0d029cac0fd02e604429c9c7db112520264098808a72320443f3538f811202cc050938da3d21f5a9c5c10f268604829c4c7530f551fee07f816702421fbc3fd53878116027c3e5c1670fee1f2a9c2c08f01c603123d0d09321ba1e829c1c6f50dfa4e06421937fa1520d229bec09126f703bc0555379a2be1e129bbc13b26d203fc3ec87ef0241424601f9090a6eb17941ee537389fe14c29b8c8970ebd4dbe3288842a6db03fc08f536b81a603447ca5369811a02ca757c0df01aa3aba9b3cdf70e3e32729b2d2810f114d8e9098530a20310648805361847619e29afc89711f94d760e481da87ab430c1ea9100a6b700fc01c8474a6b3056492a5357847a0d529aac15d0ac201fc0e2535386d2435c11e870906ad4d463db878aa69f0b5c1ab534d8f6e1e229a5c14f02654d26815839b20154d1e07280c8a68b043c9a1c7e10fd94d0635e8678a67f1abc3d3533d905a0ba299dc4b11b0d4ce610a91a8a66f1c6c3c45333a3524cca99ac6af18654cce443854aa663372429e8dee9a631a1c3c54d279a6212c4693532f8ce20d62996c72f21654cae39b9306a653075c2ee53278d7a1d541fb8608a64b1724469532386be235a990c367257d4c7e30985dca5a30e0c1b492cf25a21e4a98ec73911a54c6e07881c4a6331cbc1b88792a62f195c3c65315847209aa989c239053d4c4611c8678a61f07a4185530d98f212c4644530ba2fa19e2984c73124e54c1e3c287b70f454c161578390a607154c97b52cd8f5a1ebc38792cca6031d5438b52ff8d261cc4861529b8e524a6a97ec74b0f594bee29e8760a5f31d34979512b86fe44aa97bc74f25e54a36391928ca14307a48508350a5eb1d2c979c72b06761dd2978c14d025d4bbe0f485eaa5db45a422352eb8e8e07bc22391bfa37e0c72974c2cf06a509261248354a5cf184c305512b848644aa972c3630e461e22971c71b1bdd1f263e488e8a35746ac0d552e1810a02042b452df8e36498a85ec72b21794b7633b826aa5b70b341a552d982a604ca6aed2d919720d746ae52d986c60d8463352d78442080a96ac07d01020712969c6130bd54b46332866b23154b3e38187090f564b363388350a5971ee447152c980f613d2963c2cf060d4b160a7812ea58707a4960c6950be14afe11e8350a57b0b3c38b52bb91f61ed43c252b98d061c843c252b7812a032a95ac23d22554ace0f08266a45b10dc91652b189a24abe2c085c2a5371d3494d52ada53e16ba895c36522554aae3148770a5530ef41eb52a78ea21aec3d452a586761dca951c53d0b5d4a864268872a53f226c44c87b521261e14328879ea53b184c1ef8608a53718a494ac6090c1e199435f9177252a07f294cc7b70f0d4a5e35f8608a52b072c2f5529387720fe2926c57724c612c492688f2a523156c3198770a51f088c0fe528d86c61e32945c3c910b2019a944c6910e5a1e42943c8f90eba4a1643a88d8a5073ed47d785151e6517a631e85e887ab1a4c1ea90c2a4d71a4493552818f6a236a8bac42f22e949fe26c85c4a4fb1c7430b875ea4f70a7c1508241040149e641587c0a4ef055c08b52759f7a3ed43ad8f9885571f0441582aaa4e707a41825271a206421a937c0150fad49b609187eb0f6549ae39690c2a4d31d2c3d448cf8e8a23fc46788fc856b0adc15a8086919f46f443e88cf0a36184c29c8778a4cf0e1c932c6c30f5d498e2bb92618d0e1e1292fc6970b0a1e42323c4b10c8d49761b490f0a4b710f42c1856aa4b31b048ca525781e60712926c7b90b59491e85388d6a45b16042b551758efa08cc1b09174a277085c89d5209845a19228ffc2bf0576021a8fdc02b025d47963e0882b0559140e297852d0a0604ba8d8c6830f19467e29e875ca29708cc1a75141845a193289ac74b21d5444e07380c8894b19bc2525103a03a1d6c83f510187720ff2875c6c10f5112263588488a1c31ac48a550db8efa43aa858c77d216142ee025924c85630ac485d477b80da1dea43fc5cb10fd429627391faa12f05ac89a4a4d8072444a4d8c039220117a62e785e891f31d148d848ed8d5e4502473c05121c123961bc90da8c8f1aa432348df8e1a26c246ec1812459235e3c090a491ab01148ff48cf8b964822466c68f1499232e3479246918708ac8f248a1806a228208dc039023522ee1cd91028bb717242ed410f8066043a2fbc5cb0bed077601a81dc83bf00d40ef41db806a076a1e5c03707950f2601b83c8879b00dc1e640a38062028a04fc031013d028601880a0814b00c40524123808a048a090c0450241049e0228126824b0114092411f808a047a089c033022502c602180b0816b010c05a41f3808e07ca0fac04703e907c602381f0879f00dc1e7411180660442455c781212d0fb602483ec87df01241f743eb80920faa1f8c04907e11e8e3bf87a28bf3172c2fc48a591da22923e4c8f90f9121d647c88aa90ab230c42a48179186205a407c8c3101d1f4646187d09053230c41447db91861f6a430c8c310e9217e461886090a7235c429481591ae20523f7c8d70fdd1f8e46b87e2909b235c42f4837909a20da417c84d105d22e6466919e914f2334465489791be2372416c8df1059225646f88a69097) (q (ReplayFast.packedGroup 6 0x2854500875b0a7a3b3450293dd037e0b6c84b8eb282a314a476f80491db6011c75f910b1dca241c09881511d9a1de4a41490780aa012476d802b00520ff430286070e620f6c76c8a1514161d6c2ec8ecd05f63ada303c0471d7e4f74a42460580923b6c0238ebf0c0a1c0c39590950e520b5476c947f1d6d14a60248edb008e3afc8858ee500aa054c20e81310aca040c39590950eda1ca47518ed91d9a0c3475b82e30bb2266a02ac0471d7e012476d8e3300aa054c292841d026200ac9f8860707f901560238ebf00aa088411187791d9a3b7ca418ee480ab38cc0248edb008e3afc02a8eb3029e242c7668529026200a49f88607040114a60238ebf029e012476d8e330a5614a49f881d3025e0804a3c83f51d5a4f740dd83a105e2445c7698ea302ea241a485c0551d66053c0238ebf00923b6c719890b221a14ac9f881bb025d4436098910d0c0e4fc2880c43d0951242e02a8eb3029e011c75f80491db638cc48582010052074c294813092173b7c0238ebf00923b6c0268e330c06181ca3c8ee527e21d6c098890b07ea021a294c5290a561c5a02ac1a5008e3afc0248edb1c664404294852b0e2e4fc40e9805504020814040821f044204bc1c283ae80ab012476d8e330a5614a438b85091dbe51dc0238ebf000a015402b860328f23b948f8875b1d9a4f7416d82ed05e23b4c75181b3030220043f0810ea3e3015402b805923e1440676f80471d7e012476d91010c06181ca3c94811dc9521e40181b2a90338cc0238ebf2902521676694838eb62852a40c15127ba04c4169810b0e2d44060238ebf00923b6c8808ed921f6442c75b85ef1dca51fe2ec8a0aa8fb0884100547b8206053409854798c06181c3b854778b423b8a7e9c27d1fa551d610f822d0c1d0b560f5830d0452182a123c2d5048e0d42947c611251e1822a39c5f10452430a600c4c1096e30021e9c69307a617c2a1cc69b04d9504e38e94128dbb1d2ca1c46d98dba1b6433c5471809a012c0d1546f9222243c52d838121a345c4868546d886e16042b751718e2a45c2a35c383227151a62e281c10386519432094678dd20e943bc5465a1de021c3218778a8b3154c3a7945909d2139c87787750ef21c1c31684950a59516633786690b8a1b9c37081c128b1518e3a18842a8c300a40f5545f8d6618b4370545d8582451298fc6e903ae4c7aa2dc7db0ff9516632091d2a8af4a643cf46eba3a61ba637586650dd151562e588f8a8a71c9c8d754518f0a513e940875ca89b1d4c3d6544b805207f2943c6a30b961864943544982a204caa23c87511d1511647888a70d9945c68b88572a88713fc296544187ee1d5429641b58f8606d2a1fc69504d550f684e867706b150ee30d875ca237174488d543987061eaaa1bd1c51206210aa1ac43721394a163ae92850bed50ce2c1943186e61a643cb542f908619741a4542d8ebe50ae44b88c8a85306e42aa85c4a84f1ad48ca5425a6be210a93fc1bd24fd508e3148776a8430fa48b2859111fe21ac246541f8d421a0426086cca83b1a5c98c541b8c260a943675419a2ee072c0fe53fb8d421cdc30d93fb108549ce133826d057e02aa61cc44107b118f631e924906c22fd48748b2e8c7b49cc33f8c39283215d42be8c19182e2fd46018361280a1e1c5eb87190e36307ca0d843712e225cc19d941d0aba18f43b9863f2122138c0e185c2a83b4bcca0dc70d245950663c5836117e9505e3878304a813502447f4c398cfe30e41ad87870e460d945eb4c39a82e30e2850c2cf2141505e2ba897312e24232850d0c7060a055c08a4c398cfe1e1497287190e362f5c61c82cf214150560f4869504cd428685081e91831428619d830498730b3c61c823d0d2a42829b8d37111f9504630d85dd28221d7aa09c61b0bb5504645288daa81f1b342d2875ca65322a499453ffa126210a939d2730cfe307c38d93ff0f0949ce939867f17ea502c53f463d8d2611c423c90c301de18fc31e8086a81b09bc13581e1047e00baa05c57b06c21e2aa04c8a70d9d501e3868776a4e719fc9ff878b0f0a1c64390872318322f5c167835b067649caa02c72306be1e1aa01d15b0f3d500627f8716a5df1a5497753ff8af629fa9fec37917c94fee8ad86cca6c705ec9c741298052008c0949362a7f304149f153f781a206aa9fac2e303b54d061fe83f9224a4d029f9c13127e3042c0848716a7df023c07180ab270a030c9f6c4330d8a4efa9f5c3eb0fbb218c3ee53e98d7e0a6a9f3c0fb022511ee332866f08e911ce23d866908e511be23784610cf1481e06f920709914f96087832f107e1f9a9ddc405076a04449dd83c8a7c7055408a53e18bea07ca9efc6950bd54f760a882210681206e2fa81f307e2218c40d53db8fd6047a2efc03101b61eca232c5df08ca0f629ecc6db0dae19e29ebc17f02214f5607e816b02214f4e17c8116a7a31a2432544ab90c61fd2252c4a509554f3e2d5907ea79b03d427a53cb88d213d29e4c0ef09e54f1e08f801103e14f1620f83fea7871b0c1c787aea78319943378476a77f1a6c98853bd8a323d4a9ddc8590fd14ee60ae8566a76f1b2c84353b5810a01f427953b3a6b204542b4872b02094de633f9378a76340142d18ffca75f19a433b8266a75b11742358678a757084c01a8045027a46a29d4c49b018d4e9e2f283daa74b) (ReplayFast.packedGroup 6 0x533aac5c6710cee12b2000c0010006059aac4c7cd2259561e332867104cd20a64148804ab0b1d3c29b558381d2031a876c22d21d9560607984f4aaff17f424c83faaa4b03bca92557d85a200ba9cfc1cb273d55ee07484ecaaf31adc21991df8d1a19e2418c14f23bd0c86166832110620d220a8c151079155de361838f0f5555d614280e7217555ce2178450aae34574368556f8e0e1c343ba48df8a5e1d3c46f852caadb106c1fd556b8d861ea43858678aad3089c1d08264aa434da407f952085431f543f580b30016047a14cc2a10ce20a623ccc6910f315556aa495551741559e48187a4aacb429c96d55638e46515aab0c62d0ef1557e34d8470aabb078c0ea5555aa925554aadc57b14cd55660aa8115020e15c2aaad549175555362828570aa9355240df85752aaa5532aabc67f28095556aa39550aaa71c6ca2b4099814e08fc04c555195da553e2be8d72aa9b06fc6ec48e584662392aa5c9ad1c4155262ba95490af215ecaa38d7c8ee31c343838770aa9315d457b8577159e551e21b856eaa8b059caa1c7f70fbd550620683b5090653ba9d2c1392749534e1fc94d307f954fe04480cf014154f634985eaaa77094433c5539876a541aa9bc4832a0d54d62cd8592aa6707240f85531a75a02aaa97c037081a46a29e5d3cb014154b620e8086a98b0234a625363889a4d8aa95c7670eda0412a94c41b09360fe2a93c4450991549623380aaaa4720140d6548981de5222137c16b03590996132866b04dd4f5e3f093d6aa43430408f551f82ba52f20a8c1510a914e5e0af9396aa3b180c100551b82e65422a8cc41f07f9015602a81eaaa2f11b4055551582be1dbc2158564a7374e6c0d5551381d602aaa88c10f226744cc0d5550f877210641eb550d88ce13b29c9c4230ac1165606a84870b3602cc9c98594aa17036c22580a0aa13022c05054b98ea652e2a83c40707d5480609d9201024154161178086aa0704f410d9501823e53fe19994fd907e1fcaa7dc0cf0896121c9c754f98112033c05954f78c6e53d634486e2a9e710741fc54f1811e038c05554ef8a320faaa76c229220d53ae0818052a9d343049b454e78d821ebaa72c5192745538e21385bb0acd006600c801f010d0bee082811485df0bec1778716a9c3101c24184c8a73b47a49ce54df889e0282a6ec07b00fe15a2a6dc46d07ad53663a7874d07f94a2e02483b52515535e17781ea85e3045c17882fd0e2d535626c891ea9a71af430554d185ea49da9eac14127a9533e04880930cf153362f283d8a997121c05953a7884a4e9aa64c27d0161531e40181aaa98b121405954c384ee02c2a4cc033293153060c993eea97f0ed42fa83eca97b00e40758086892f125c24e8678a9771ff43e880a0a9731b043d8428f8e361e1a142c285051e19e2a5bc515024152d607e82e3021d178e2f1830c8f831f0441f832ea67300d409f8045082e4ce2a59c0fd02ee220e0a2811111061522a58c315065d52be01380c6a95b056408a50e580fe43920efc2090392077a9d1c13901f605dc9d14a3d81ba28f2a55c4f309da1a3423c54a9812a0a1406354a7835a44cc08850ed81ea43b2a52c037081e46a2a51c42108c60f5aa50c08d0161392617e8eac91bb2374724816f1c9d527e397872d03d5432634c8705219122962ee88a511594dde0689376a93b0b840a1810ea93704e407d811ea93346a43f28110a92f038c04780c2a92b00f401c826ca927035ca48c08b013d523e0ac8568a91b04f48f2414d829a040c08a4607876a181aa45c0e9011e522623480aaa73b1f849ce5487803a01ac0555485a5de0452a41c08f018d52063f88120a7f719f49fd547f82aa4952a3cc12111021522303c5110c0d51de30c861b16154f6e06791a8a7971f340d6539ba7b61ffa977c02301554a8609d8120a4f302ac0118116a3e342a446b51a79626185c586510d8b9e174c1ed487b90f61f02489c913122a021a76fc42107b12c6e15e822f0dc52c565878b1b0c2a2c52756c15724a938ce21080ef08ce13d2420c37b1082235a5cac0ef279528f63e19486943749e41544a15861a0a6a505c0ef09d9281620e8770940316445ca499b844e07aa4cbc7250bb20b9a485c4290dbe03d427947998e5a1e62484c6a10e6e210a443c73125dd001602280051d511f163e285488c0f104c2cf848307d64a8426446058f8220fc88a45e18cca19ac14f452990be221a180c2e300b3045c75140558d2a430a029c1532735002620e8564800b01540248edb00a6149476f8605000a3b6484a89070e6217843038ee4800b0c04751860500923b6c02985251dbe3b8c2848055008e3afc4848005132e002429485d7061a3adc2ec82e31dca3b343b593dc801301342d0859f1d663b740a780f3010e445c10e8ecd05c63ada002c5090012001402b805905b61cbc0898a1b0fca1fa442a888b0792152422285770b2e162477043018c0a012476d80530a4a3b7c02a80471d7e439c18082fd0e561cc475b8ecd120e3b644858ee50446469a485c75b0bb228f2483c3b907b518160248edb00a6149476f8ee30a12011c75f83f5083e106c20c90fb1dca3b7476c8eb70b3e1764294c00900ae01642a483cd02a32154443405380aa011c75f80491db6014c8858ee50a523b7c0a88083010a04cc0988029020608047568ea30c0a)))) (q (q (ReplayFast.packedGroup 6 0x128ab10c0830102193ab0fc67d2c3b186c366560389661b32939c1e9261e009c93956018472580cb00913d04cd456613f91590bf14b9e8a188a704fe1b3c0f692e69c471864711561b8c26221a0eac2d103a9586635d87510c15585e21183d683ab08ec0ea426d8cd219dc1365615807a00e4132561383da182a987d2c3110e10941eb51b98e624c3a887c68d221d0dae11e82cf06d60d5a8c9c6a32325433e30c86ce9c57433c8b883569c4b389430b8e2a86b30d643388677237158463868572a82319f4a08560fa99e02aab06c6650cde11c2b05c42307b558263a6860a87770eec1eb469380ce21dc26445eb8e5218a494d85eb0bde10641dc869307ad581e3378572ac0b0fa4833487590ea2312b01c26b29e20a62b00c26b29e24c4aaffc04d00960682afed50f2186107ca39d4730c9a430a8bbd17703fd57ee060819ea31b1cdc3a08dca87171b148c6424384860e2c1ac53298c361c7433e940912120a9447f932904cd57e616095f78d1e1b9a41ac233059a07bc18e827f228620d2a0bc703282d4ace11d92b2abeb0de45ad55f381721292af8c6b905661a3c37182670c26075caf655ef8e6e1d0c67a55ed8d061c842ee516f8e2a0b4c8b78572abd715b42b785072bd3110c01744e3886e44720eac1e103a9137627184dcabcf19f430d88a9114e504c22486ccabcb1adc25455e38d1e08f413355c38c364dc4484524b83de492cae155e1845e193aa04c6a10cfa242430d9408abbf1d2c3d551bf83de46fcaeec617088d576e35c823905661a3c14d830d04cd2906474865d1481576611c868f0cf1575e20f83f8abab1c9430d95baaba713fc91655d18d4a1abc6f955cf8cca1c0c3d555cd8d0a19f46bc542da85a1b3aae5c025047649ca869c699047a434a452c67d0c2a2294ae155c986fa56ec9af8908a5334a6442151f989ce47e2ae3c74703de46fcae155c5a80a46ec99155c38c2a111aae0c1bf070a0eb2adfc2af05823072adec323075156ee192873d0ebd4aee33f92baa83319fca0c4151881e05429ebc14127ad529e0a094a6a517101494542f182ae0bc29f2c14327c9206e205881aa50f1d14943522780a2489aa1bc743286d568e0a595a2a40303fc9004595811a1652aa9c7372aa54d8e06a9362ab730234a61426f827609ba094c07502514fde0a393f6a5e3040c97854218d5a50821eac69307a94e0e32c9382a12f00cc84b54638d42518a2a7c4170a9d20c60268830aad308acab451618b0a4582a5ac1432969531606a94c4a9970354a6554bf882252faa5bc13f296d553e2bd954eaa9b1104aa64b1b8d1e2c6a9c7c0cf271d56d609f93e6a7c3083c9f053f584264fd2948c74d252149f639c927cab53108c2b248f98d5223e2accc1532b51564e20f9598aaff08a4ac9446588521192a8ec41f2afd4e8611493a0a9c70574a71409988720262a6bc22729ad4e5e1179396a99b1094a6654db84465472a49c42329b54d76104935ca82719f4a09546f82da524a9e9c15727a551563549454a6d703549b54eaf81c23aba46ac13911a9046e0aa811a94f751bc53d400580860012483c419120d520e0719482a21b108c88652c38e624b0a949c4192525125620d8494a27b072c89e5137883244daa1bc379286e453295dd2bb28c555f6169957ca8334a64a31518b85664c52891d1c511ea1e22520d0dd0691280e8918dd90cfe37545018ddb0d6a290469c823d06ce0e0c8c54a419482211c8918dd90cfe37545018ddb0cae55e4ada834906ea44e2520d1231bb219fc6ea8a411ba219ec1608a031bb61ad437186271ba61a1c6b988491b32184c3298651237a23e4a138dc29407448c6ec867f1baa0b0450194191a7255e4ada95b9231e1d0c67655b986ea0dec60b86b92b6f08e414d55b5859a33b2abcc36115d950668918dd90cfe375416086871ae629046e885cf0cf608f41b3957904ce33b46cc81d703d2324c6ec8aed06c60b24391941911fa23ec41687b505ce1e241919555076150668b294351b85448e52091531ba1290633d86850d0635cc6ec83730b0a1e5a501ca031bb229046e8867d2b723752520ca0322a63762501c67b0cfe1a0c3438dd51ba235cc2e782c11406376c35a86e30dce088c3139123275a2902501ca0319d9463e32886572701280e3418dd10cfe375433d8a032b6e375c31b87292b36482ca0c4a038cf6281c501837d06f2305c69c95b504861c4c8c88dd90cfe1a1c6ea8d730d72463a8c8c369232156de67687430ca256dc42155b98cf64c6416083730f2e43c46e8830d0d0a2334ac38d7308d21b9aadbc1ed19da23fc47e91bd106656dc64982c9064a0c72adbc1ed0ca256dc6ec867f0d0637546e888870c26189c2fc8dd2ab6f19ec98c55b586ea0de49908d38ab6710ac2b455b1886e4522ad7c437239956b62238dd2a3ab08ac8ea55ab88521b7c116864eab53149c09855a582ae5692a9ec3d72a7a0f6aad3c4270ac922de42888b6ab4b392417d45298a22167cad285290a915696288848307d5568e3ad8332ab431d54307559f808a04fc3e1559d841e17640e481dcab371ca42f554a981ce031ca549244852b091414a9244ab33180c1fd55978cd212a2acac6c5094d4dd62129374ab2717940f5559181fa05140bb8110ab1f1a3c372454f82961d6c2a7486f90de1322ac6c0250bfe) (ReplayFast.packedGroup 6 0x5d069c08c1c9b375aec275850f21e20de4ba0890911fa225cba195d51ba22bbc6cd835d096e40daba1cc931902325425b93faae8313ac6ea8d7915e6325c6cf84b106ba40da9bdc50f235e1c1c8b0937b0ae55cfe2879198ae7b0c3432c90faae77013409591f8a6f71a3c16086770cde110c135937b2bf15ce638e86850bb95cde19c91f8ae4b1a3c16086770cde110cb92826aae6b1a3c9bec2c104ca561c9be57338472099a9bec26726fa57e20eec53d03ba1fcc46a573181820e14157972f8d8a4c4a0eec1c903b9143e1ad972106e6143c5d5572d8a7a16b2287c35b06f20b3439e850f0e02225c419972127020dcc610838506de0abc11c8c9b064a1c7c18e876103da14f414d96731b995cae15c9729870a2082b93c2390d720acc14d56ff89c25bfab92d5f909d202aa287c36f0a1d5c8e2598da2ae431cf4b90450f86e60d6c39e850f19365c8638d96d88a1f1c7c28741f38c3251520eec819102207cc93e81dcae3f13049fd450f86b61cf41bc82cd0cbe1c0444b8833105a0c94add82e90ec20c7c07d8139082e143ca3c4a4da99e2932851c58f21450fde1fb8536ae3b242442186ad1b71469635b91a4ae37227cb5889acae331a3c90557178b1e12dc2d657158d16482ab89c6ad0b221e9a608c6af18215c461c2819cadb30b341bc918f0f0e5b64b6d570f9e2e3bec0b78ef0addb1604b76570d84720a72b85d6fd02be1702b84c6690cde1b8ab83c35d17b95c163aa86bf0c155c0e03e807b06815c06a8a85c4adff1a348d056fd8b82569c2e156fb8496096433c5675a13a19a433b93af04d60784a789674adf3110c05556f782f239ca608c6ad18215bd630986e8ab830abcae056f387620a1c1d556f189c21ba2b77c6b30c195bb627085c2add70ae4ae056e9833606741c29482ad9f0abcb008239074e199414d83232d9d5b9eaa6930e91cb1abc4724b7996de4c9c5bc564d8eba1b3429c964ca87f08f4a1f56d38c3617743af875d03ae0c8c29c94172da60c0ab72c7550a615b8e2c88abcadc345bc98056dface64652b6ec5890ad55b6e8c79298adb323a432e90dd22995b5e1609414adab08cc9b753018ba24c028cbd1970f215b4e0a68530ad1b12bc249520f8d665a343138755050e483ab64c01f2d915b4621e961121d54ffe34786e2a6df0d248dd878c8cb31accb464653a6de194c32c93ff0f095b3e0f6831cad9b30dcae28cb0a8331a84a0c56138d761d44b09535b8d1a00fc01c965d26b5470636191c0ad9719fc3c256c980da045ab63c339066e474c04384e50dcd5b1635086ad1b5d5b0e0ad81c4a67b4cf447756c186fa2ebab5fc2af2d495af63d687030f2619943d756bb8d324c62980c4ff260158061579600ad73089cac38b1a908b07bc422883306395ade309920aa6231b14988529d8c321cf48ab88972c7a0c4c3af525f885e1b3494e848c8b0b10dc2c2919724bd06c603e80b724f506be0d7805f0361469626991a4826b4fc409a56b58ba21afc88856b3a4c21edc8b255b3825656ca98bd0a70f6a4c5c1a456b1a13a44bc21b8588ad5f482cb56c299044649eab46c6892d195aae21484eca5771a8495d56a9846622f2b53c43d2bb15a9611c9414ad47586c22356a18446080ab4fc1ef2c794dbe3be88d111a623ec477936ead3b18642fb569b8e6e468ab4cc2c110915a5e16582eaad2b241c23851a1857246829c0c37b0d5e08cc9c0438b81821b141c596938cee0a7ab48c68b0f2d5a3e9c4866f22915a3631386e2917b1ac421788bcad170b041d6568981820682b43d1ef02495a16338826aa6df4dbc3c25683a906067aaf4d54d2bd215aab40c68f04d558962e59624acff1a9c2fd567d86f62eba302c2170c0956c62ba95b0a2470d7c89147c985961f24a02567b8cfa22e2642c0e5018931ce6428c72acf308e49295675acea04b40cd5677a29219bc8ca56758cee11042219495005d59ce337909c990b32b42598c84ace31d4c38b566f8b1242bab2ad655213959b61fb87550d7a4a3a32fc77f0cbd2ebe3578842940328045d7566b8d4219fc94c53ffa7fe23a29c1c6b922211c0642293828cbf197c38088d3238a4e0e47e942e8cbf197c9c156698d424a62891d12311ad4d369a68842accf022406780a2abb31ae4aec5665884615a2b31c5310a5e14041fd5661a906066ab2fc2cb18a152ae361911092333ee448c8f2a86b30e341ac535b80f200fc01c807329564d6ab2ec4d32cb710cc23a534581f604e49a25659a37256949844e5d83163972988c69921924c421eec42307b94c763a995768be300fc01e85f091eb172c98e482f905e23d2b2bc257060559568b796538ce61c5a8b7c2d122dd5946abe8716ac9f197c37e8348ac9b12bc2df53738aa61d3c9b9564b810613baa03c707280d592620a87c2ac8f1d3430451758d0e1ac48ba5645890617dab21c04f00a2184240bc67704d107c60f888170fe1433e34f90ceac8302140ff563f8ff205926acc613110e3562b1ec69f0c321ce42fc563b8ea6510ab1cc6950bd958de8f981aca797022c06b816d279558d607e810ea68b4d1408f56338c321ce43af48079096201ab18c105023158be21e856ea45700ac016922aac5b12ccab9562b887a0e2ab14c8e1237a515207bc0b701ed589e2e586a91171589635488bca4a71b1492956238d8a)) (q (ReplayFast.packedGroup 6 0x1a3c9b042e78f020b3447e82e70e3a1cf42e488d309ee0ba4287c4370ae50ba647e88ff03ba194c28585971b361cf416687810b120b9c2e4871d11a613dcba68c210d0a35f2173c2e71b365d1a0eec2390ca6142c2cb8d9b06f21cf40ee917911f21a3cb8d973124a617445e341dd8a1e0abc11c82e70ca6366c1bc875903ba0ba434d826719360794ba39329149a37c2174c8ff114e194c2858d9b05d219ec3478df10d42145c36684c11af9145e48087b911fe219417386531b36186c58885171b210ba60ee82e7152223f441988ff11520abc11c86531b36143c1bc82cd04ce4acc0eb82e92e8e5ce46be42e9855e08e413594f104ce1cf430982e90dca174435f9109299e07b4055831d01d60c8cb7948f9921229f4b8e46e59c4a4ca471145179b36142c17386530a1e23e430d84c10a2e15e42cb8db509d6163c37248f99b36142c329850f11f229f6b988bc891f315e42cb8db909d6163c25886e5a1b240dc0c285b085d353c435c86e5053a03bc87d80ab0ba2533a0eec71f064a0b9c329850b1b360de439e82cd11fa20cc44b831d2b761d840f6820f0c2614f40ee8b0116225c1493e8b1685cf0b9c53e89010f7223ec85388ff114e46f443286950ca6142c6cd873d059a23e45e188870e62184c6108af727022394223817d02de37ac31395f105d235f421b909d1b9a16349514bc38ca6366c64d4adf8b1e433253ec6530a16366c1bc873d1212210c44f96c1187a30444c5858d0c4e4c9c61548f98e3e0c94329850b1b360de439e82cd11fa20cc44b831d2b76083c0ee8af685cf143cb5f82390d2a173c3298d9b06f21cf492982e7191a1ab442188ff237a29f421b9383222232e435f8cb70b96186447c909d194929f653e960085cf1a5411c85cf24a6143c157826703ae194c6cd83790e7a0b34192871f15be20b4173835d15ed2b7e47e870110860d743568ae69523194c2858d9b0a1e0de46598c7d2e3e32e4aed8a7d870a2d42329d72106be0d8438d850b0a1e0de439e82cd178646e42ba930b261e0b043478a910ca619443438a931086221cb5f88ff0c26189c53e91bd24e5194e2ba93070ca6163c2c68677087a110c1358adf12462994a89967495271a1c3418ad295232a4434393070ca6163c21e8a92a61f2b5c34393070ca6163c21e8ae2a6170b341bc873d0e3646e42ba84370ca7194c27b8572a3731c6c28583790e7a0b348dc85770ca613dc2b651b9ae420d8456791b90a1e10dc98585cf0ad61c543869658a61710dc98591b92e420d8438d850f0e7a1d641668781261e29fcb60856b11fa13dc46985c915dd4c3e160869b0472099c0f28a4ca6172f0c6cd95f0949b1a6c1608a4d04d549ce2238ad4a3735c841af83611529396627b856a9c6b20a40d54e2f8d6e4c2a5e1d72106be0d8438d850b06f21cf435089090cfe4aec47f88fd114e225c5e1940f0c262a544438aee9787242447e889727f61694a1d450b9b36142cb364a1d827e51e22eec8872836505228bd7311785142e1bc85dd121223ec3da850b0e36506433f92bb280a0d842ba8a9514ce55341bc890911fa225c47f88a70d421cf40df964d28da186c9878aee8a17366c2878a1d143256b464d850b0e3a5d1c0f4869528da49ccae58677047e422a285cd9b06f2242447e850f0e7a4df46cd95ad19362bdc50c8a1d06f2242447e889711fe46f4454850f0e7a0b343c0969f270223946f5817902ea05bc2e88bab037e51b48b78d7d0d02142c6e684ff0eaa5b4cb2c97468a17142c0a6819b29e238bc7388e590a2e234a285c8971c6a3be48dc88d30a1650ec6f155ad9b362bdc1bc890911fa143c39e82cd06ba4e049becbab26fa3082526c6b92416468421480ef0c96174452646858b921a141a7537d90660de416681bf070a51b4b6745dd8bba366c28783790e7a4df46ec8dd52e421a241af8c93058259e444396a511fe184c3138c17237a56b29bed37d1b36143c1bc873d2be25d44338869d0d661ae442188ff237a5bd4b90836106be5b5c54a56f59afa37ac61082c109c25bd4223537d888a366c287873d059a57c434497252e420d841af8a9503d24df2b92c6890b9e2bdcb92937d2bb207a46109749193517762ee8d9b2e8e57c4ba797512cd95d3e38e85c906f21cf416687810d3a1acc35c884311fe23f447d91bd11a61ed427b97532e421a0c95c83610aea5d3c53f57539bd6577461057519b365d4cb9083612ea22b3aba9cd7d2ea31384afc5679908645e4b6086ad1ba6305c6cc85d12cf15d3e1a7974d885a15aaba5c68f245d17766cd97470bba59b66ec966d15d957c66f8966d15e51776342871d0b92366c28783790e7a1e042ee972106c22bcc160868f245e2b74356842f108623fc45488b9069e08c4af88a7e8bbb1a142e484451be20b04347937d245e075c6d186ad085e210c47f88a9069e1774b5b8c20ae8f378c577966d86c25c8223cc66f08f10d3e3c086af046622e218fc71f2b750ba63508379059a1a0426086cd0c26430c1e2845908a21984a1b8179069d077647e8897106620b41bc873d059a0c9438f835d2e8e0ba418e831f270207741735361a6c259b2ba4c35d270150ee38e943aae8f0de439e82cd064a1c7c1ae8761112e1c02ba2c4c118d95cfe2c79184a6f70e1460e4d9bae7e143c8b0937b1b36435cba1c7072155) (q (ReplayFast.packedGroup 6 0x421c19195ab075d451eb4d86a10c36451aae6c4e3037e0a046f187310e561cbcae68df12dea5a6c3509147a6be23fc29c88a7228e1712bafc37d14bd5d6635686af17e5579621e95e4aeaf077455b5419885e1a123d1c1dd16d1138e6f182810e6e506427187a32b7f0d840ee8aa889c7138c5b847a3a49223a484995f50f455066397828109c64c7e6a1889f83ba33da271ca1705021cdc6f184e3257223a4849879f0d5e5062271c2811bc61a0c44f87370e3244ac1b292b5047a0dd43d188ff1152138c60b89732eae3074adf868f2bc609acbae931f03ca070427394bcaeaf1a8499495e70d36300a271c2810e6e4ad41ba87a311fe46f41b284e314ce5b662be8b8489c74ad41ba823d0502378c382869b09c64ca45ad95dd174e1acc5d256a78d421abc60e55b3a2562f929afc7372d364d7ca1d4d118af62afa44fcb5b113e34448c08b71283344ac5974d119bc61cbc47d87b517db2eacaad92b8942f1cbc5d5489f85021e960ee8b5a8503378ca0c975f2b665d8c2bd92b911d2424c5f687a52eb25d7cbb194192b662fb439587191bc61a0c1b082810f4a2ce450b87050b1e5a9c5cc47a5a83256ccbaf976317da0d842cb8a170e5e1c1c44f858d1a2223043d24d11ab662fb4a0c975f1bc65d8c2bd92b911d2424c3a083610e325b648b29756913f344438c94191bc61a0cad9975f2ec62fb41b082810af64ae447490930b2e285c395872f0e0e30a44608da90b1e227cbb24d11aebe1cbc2cb96b097db5064baf95b31bc65d8c2bd92b911d2424c3958d112e6644ac5f65759913e5d62bb2c72b1a01230606088c08f4b50646f1975f2b66492447490930e561c1c44f87a49a231cac6a04bed967246045b347a58b2e2fb4357837b0f4a45e42c7858d1a22339c1fb8d0095ff1d0457f57638e562bd2238c58108e15d861bd87a4aebf1cac6eb836f142e1cacbae81bf17515d76398872b0e0e1c14381868f058258541d882ef066e0ce4ba9958723f2139c37196430c952ff65f6837917f945ce0df9172a63f0b0498f9752ab5b1a3c160836f2b595d5632586e8aea71a3cac386e6abdf1c1c381853691832304ba354198e561cbc6fa4a17ab661cac6f786a12ea65064af7872b1a82378c3978df50d06284c50b871910864a6447d835b0f6a4ae42ba908ca8335d4cad9872b1bde1cbc6fa871919ea5d54a0c5753ab661cac67a837d06f25d4c60f575b8c2a2f12bacc72b16cd5d5e3958ce6aeab0d8457a5753a2563502ba8c61528a956cead9872b175145d62be9174ae9f03d4277574d86de0992ba4c72f0e0e5d1e2c490acae6f18548845645ac8a1b32b8ec0fd2a230504a8855b38e5637dc3818c7ca2e70e14b8e91729bc71cac6f187311bc14c9e3a196d89bc71cc467787091bc637940ee8d3b06ca5c945d14de38e6256cc6ef8ba307121cc467793271832378c38c87070e061ec48e5866f1bba15ac0f78575288d56ce381873124320e245d153278e6233bc993870321e54c9e9938de4a8830e1c90c532783ba44ac69d43f7a64e5104ad983f6ae671c24b89572587020d4ab90c5af0b5a051c06f87c0a59f0e0c1b292ceae3f5bacb8ec2f705722082b8dc7390cfe1864a2854478cfe58f4a238784ae270e041b283529bc71cc43978de2ae0b0e343d653718e6e4dc4b4d56f59be237d430d8de28bd31ca42f4487b8c6e1ba22f4c6b50e9617a2312c87b0c495b5eb4d84c109e15b4e36084a2ad9f128cb40c41d07f9472616096808bd31a2431b94f713c217a437091c90ee554162149504a1c710f487156c18d824262b5fc58d0e82468ab5cc63705821ba2b52c4b70cfe16b44518784ad470e2497e568f8e6e1e7ab3fc373235d59e60ae8087083a109c25253c7843e074414181fc902b1fbc40a93c6aceb02240584529881214a2b36c53d24994816af692052571503e346940eacbb46e43c342bd857a5ae2af2c4d72bc9568e10d95a2ab73034cadc412980da04a29fbc16f27ed59661b796bea6b71d04b89523fa47e4d6ab0fc73f2cfd5806346965ca1a70db486954d78d164c620e7c1cf29ad4fee19b93faabe30abcb9955cb8d1a1b8a8f6cbc723da5a7a422c2cd108a2f1a8e6c583239a1e448cb87030cde1ea28e6c6650cd247343d4514f8466453c5e355bb87125af2ad6c3b10dce0cdcb9b54798262008c063819ea8570e2489c541b8e0646728b9c38522e550563328792a81f138437353fb84520c0a914c08324514fc63a890eaa7171c0c3d4537d8d6a57e29b2c5752ced4d862ba83872d1d4c3e42391bd2d454c2e1bb8b368d231a442f852a385820dbc96181e9282a561c466823f2a4a57e2313c6270bd949ce03d84eca1c70304871526b8cfa494e30d943b2856464a914c07b09dd46e68dd8bc6a3271a8c25b86cca2131a7c3664bdf86ee2f7a866c6912631389604687fa9c474ae4a2395dc9b730e248e54d9b8ea61c5c29b912902a64fc40974d91878a184c9354cb38ea631f61c487ac987b4d943b04bc7859a48a25e1c0fb27152c46119834895231a048c94a7d8d4612dcb0f43f78eaa0fda526d2050f09262e11d81fc91f305bc47246e587720f62329c53d1b99145e2c4962e8a17163483f42e9896e1b42173c6a10d9907760ee86530a16366c1bc873d05ce2424421889f2d821a74608898b0b1a30f421e85d11856) (ReplayFast.packedGroup 6 0x4ad41c08bac8203378c8a380570e5e37e492488f1115257b40eb86830e32176c47490dd11de225c45382ef1afe1df414085c905b61c1c382843719f21cf43af875d0a8a103c1e38c232256351416688d3076e48b41e48ddb10ae21548cf881109fa228408088aa878f37ccae88bc70d9e35141b7911d054a561a177c0570e5e37e438c82ef263e236a177c057175a0a048a3871905de373c39d875f06464d7c3978df915f20f1c1b092151a890f1e02b930711d243741e38c23099634446a244cb80ae5ccc5d643c7a6be45cc26542efa6be165c2658de300ae1cbc6fc8683228e0a0416d87190a121e746f6873924fa1d740a592fb257223c445485db078e1524444883f05de45cc7118c22a2e7015c8b9479d89961e749af5173a2e62eb23cec0570d662894510879d17594c1e02b872f1bf21c64983535f888a015c3978df9228e0a0438c8ddb24c623bc44b935f096236948cf966f1b9d467e39d919ea6bf378c38c80570e5e37e46ed926311e221942bb84450d061c1c9af8457085a5b729afc0570e5e37e48a38ddb0aee132c222935f0b12400c84286df20e94d7e04d8281228e378c38c80570e5e37e46ed926311e222a4b9c81d7054a5d32265cde300ae1cbc6fc8683050237cc2658575257223c445383f72e8636921fbc6a307ed132e02b872f1bf20a046f98de30d061c642658da50d460fdc463931f8f6a4c1e93092fb8afa2be28c5c68f23154a163c096a8a503199425144718d1a138421b8470a42b0d941c096a6a28f0a046f1861b00ae37cc6f182810c2e015c6f686b30c26450e34792149a232f1c67c4beda286455259dcff90bb23f024dcc58b15d126d6940828e91831aec9c5483d83ba340a41cc1dd19bd1e760df95ac8e630dec59d472b89ae57e230fcb5d23022cc22a3c61725090bbe2a2832e80bb424c8c0405780ae01742c78de30e5e1c2417785472e261c1c30ed0ab1a55151e5f68b7111d244ac271d093165e46045ad42ef80ae01742c7828103ba1c1c8558cdc80bb138c17782810e12151cb7a82810e6e378c38487070d5e18748c0884306f6017230ec8fb0f6a4ae42ba856c8a8f2e8427182ef1bc61c1c9168b5b165e2e148c088fb14ce1ed42be92b889c70a04397870919ee07746a1971317550bbe140872f05de44ac98f42ef89c60a0489586050a8e44ac177838516e1181669c81dd19d90bbe89587190e0e151c66282ef1a5642b42ba92bb1a7e45cc5b842efa2561c1c9168d210d5a0bba2a3c2811bc61a0c39b871903ba5d0c66e86ad0a8e4a62271c61d050244ac27181dd00ae1e741ba87371bc60b6c38c87070c3e23c447788a9114e225c67689b9136a48b466a971f19e6579c341861b26f2504ca1d875f0d9a103c0a584c50c09187e14081dd1bc6151c924461da25657d4271c0570f3a0dd43838d39245a3484177cb711bc61a0c1408abf0afa4ae447888a705de34ac1fb971f1a7d0fde30d960285df58ac25784d72c3a34fa02bc70705de48b414095ab09c61cdc6f1870900ae1ab43cf88fb0f6a4ae430e971307ed187614095ab1bc6015c35686832b7e554a2a3c36115510fde6888d3880af0a0439b95ab1bc60fdc95c88e92126015c38c8683260e0df40ee969b09c61cbc38487072e262fd469588c11a7d0fde140805703ba1c1c2ba854711d2424c8c083f7225642b469545478aea0a0402b81dd2b56138c6f1924906b61c2438390ad2e4a34aa02bc2812b56378c34180572d361a8430d935f11fe23ec45387b50d9a4ae42d28cec80af56ac6f180572572151c6cc857b15b9151e2ba84cb8e0e42b202bc28105de138c39b87310e0e23a4849879f0d5e015c2ba83f719e6337434684330182134cb4a959487ef15d48568c0880af0a0439b95ab11d2424c3cf86af11e61ee4477889711e222a4177844509c6378c39782db0e321c1c1fb80571baa305c4608d9880af015c97d43f785021cdc3cf86af2b6646cc271872b0e0e451c67883f719d50176b898cc480af1514265806500ae01742a397208a8b187c10995ec89971a0c1978839107a202c428886109961d74af685db0a8a0f2400981da899718743ad85ad0b5e037c26556a7837e0eaaad5c4e305021cbc38496a685df0bbc27195ab22e60a0438496f50d5e138c14087371bc61cbc38c87092d4e1a0ca2b95ab09c606fc177835b2eb95bd65f281dd2e262fd2ad5c4e305021cbc38495ab2d4f5c4c98f55cd83ba33aaad5c2811bc6138c39787090e0e5c4cba3914711f61ed495c954f159e4b7caa853719ace4b7c6cc514785021cdc3cf86ad220734ac32dc1dd19b90bde69a81dd19d10bbe17b82ef05021cdc3978d791be2375496f88e921261e7cb53912b1a7e077467942f78e5e0bbc27182810e6e378c38c87072d3619f4350861b26e223fc47d8323114e1ed436686cf054a5d1c17b945725720d6caa483b085fb077466d42f7ae4635f2177c4e3037e165c14087371bc61c6438395cd0d063eec8a382ef0a720bdc2e190770aea037c95c88ef11d2225c84987610f3e051c35681b3100a21843ae861d09990bde2da856c85df378c14084e3037e573434191471f761c1c39b87310e561c6438287030b8a1704257857525724c1c47888ef11d20dd4432889721261e7c32d95ab22060bdc17e82ef20863cb47e781810bb2114456b55ab8ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x292b0ec22f2121581e5758af107d22b728ecc413099247642a456039556077456055f581fe2872721c9211272077448e4bc382722f0a3e3c66d0cce1f1c1d286e29c7b14643fd4e3b9c8638ec71e45db8e421a0c2ed55ed82ba0712af5c0eb03894e369c6809eabcf516c0b34533809a01442994969863225a2ae8c427291d56fe2348588ab7b05642138566ab6716740c3813b035956ae04580d9013d1f1e117876f0f8d38d606f81ac8553051c06e8e350551504e3858705282656ac3b955b18d9e457439752098e16173c2e8870524121dca713c67f0d06389a946c17102d64a32ad5c5d10baa088c10055978e161c443898705102154b63ff81aaa9db51046608c6b06c22a82a20d44106c60d746b2544196460d7c565542f88fa44daa09c5d10baa51f29c5caf91bb615ec6fc5389803204529bfc2f51d592f7e5ef8c6a936b26d43af537186de0ec29b0c21701ba0ab2526c2e327c9176e52685daa6bf1a7c3518db69c771b2c71d52098eea10ac904534f8856192299ec42709e51f1e21487c6a63f19ac33886e2a60f4c1c7b3817b1ce54c1e0b881871ccd4bee97d8efb030e395a97dc18325f5475e21391d6a5f706347394e399f7241ec2d590749c6f1994acb4e319c6238dc0bf8e38a59f16a42d39072a51b4cf43c648698c8e21a4a2a40f7837603da942c6870e361864a229260a4d719043218086a43b3b742459064a4331c6cb8d5215a0ee41b42428ee2a3871d3c2b4517380da01c42b045378ea613fc29b4895887a22528aac6c1086612b28a8c06d00e249442b45147885e5082888ce971f0605cc79150db8d5a5a3a850c6bb0ea2590a838c41d084e128a767d54d2bd5388e3169646905f0d8c39742eb86c64b9441782ea9bc700f4a764d73883a014c292802b07f12ee61b491988a6f0134028853697672ecc2c68bb89a232e9c69f8d1128e228448684d11870234fa520c72721ad285e33787ae86b30d64265c70f0e2a132a47bc5110a2a3d62460c0ab0d1e533a45cc13f0ff522ae028952c9153165c23e858b096213ac83845478d56151a376c6af0dd9228612480c2912b1b04256488986ee0b348aa8bc7063a0a941ad95bc90ab211c3798b10908b0a9414c43c78e8a0f1a413c0570ce6110cb284811aca615ca406c05709fe1d4cb2a47a78e7e1e9a3dec74710891bf62e4967a8df723a43c546ef8f7a0d3222cc6fb0dde1bd437e90da88a7116432a84528f8f17442e7864a80bb017447446ed91ee1bb4379937e8ddb210c37688f68f630de4a31479d86e656ea397c67f0f0d1b0e3a1942e8c3b184430583bf2bad151e1bb8bc703de487413f45458cfe5712140c23905011206117834088ff015c85043c78d5245421e2d34f02310ede2be868725190a0636191c283b7463cb6d8a410f0d001e10882a9104e20343e1800703b5040635d919480af015c0808b5a80af040414080570e06484467941018502040402b8703078e0edc9088d3e876f0f1c1db83c51bc61a0c38c82cd090208cc1bb847f0502015c381921115e5132eb0387b089030f1c14080570e064844abb8c1c878f04045b88281174e0f1c59787191bc6015c1db83c50e0648641ba82cd0d0608cc533847f86c215ec9b743c78502015c3819441174d0f1602b84cb05023754381921117410a0602b83c50d861c14888854708fe0f1c02b83c50d860edc1408de30c361a0c38c848111e2229c8c98d97070e4e22240d26325724d846b8447f878e0f141db82811bc6186c26580570e321c1439d853d233e49ac46d87b529564dc21e3c4cb078a015c381957717410f161db82811bc6186c26586830efa17242a2861d08fa1a8c1e384370e5e23c445488a72826464c36683c5182e12bc11988b90d360dbc576848108fe11d41b094831d9d1cbe21b83b70502132c6f186830e324ae4924857506c24524576861b2326232444b919f15d50f1e6f18281076e132c2a2861d078e186c341877d00ae35cc60188c11aee464c1198739118e2314b12926b0f6a10b429e92b90e5e35c21e3c683078e0fdc60b88c70f6a4b7a30ec3b70502378c30d84cb0d061874222879d1b3230249b884c10d4a51123cec4cb2e9118761db828100ae378c383861d1ace300c4608d77215a15d47118cd48e5f15d48a445478e0e151c856461d886e1c1c2b585478aea378c140861b076e4ae447888a92bda075c02b87030a8e1c6438182a526f21a743d4454786de561c3d44545876e0a046f1861b09961a0c08087190e0e34e42a291930c39151630d88c9118e225c3da919f24c64ae469b95b11a41132e02b8703233a1c0c02b90f3099631f459744cb8e06015c8758c7d09962e4227ed1bb2491132e381805718fa378c1db868302020a043838ba716e20f1c9168b84878f172494288c507ed0ede02b870318fa285a177c73b07d21aa42a34101a59e015e02b8cf91bc6015c3978df90d06451c38c870705020bbc6bf8af902020f1c92488f11152176caf688e921ba23bc44b877d0b920b6c39e875f0eba151420784cb184644acb7f8d451bb60b348cf88d3076e0f2442b884f1022228445581610f8d132e6f180570e5e37e4383914705de35fc57c8101078e492447490dd178e132c6a243c786b60d846a282c12bc6075caf6889511de4ae42bd922d1bb5040602b8af90e5e37e408083611a8a) (ReplayFast.packedGroup 6 0x492447490dd007e23bc44b8017064601dc779801b03fa1c845e3873d12e21d7a039cef312f22f1c4e0403f8be23bcc4be8bc7138900f649b89d6802f005c01e9762807713f45e34039926e005c01f80392586277a01cc01700d23bcc03a8073007600e400d803d007e01dc03c893f2586290c1b787a903fa26fc18188cd054a0ddc191833b2bc228e4b0c86a5106a28da4a2cbc72376426a49fc0171de600fc9618976926f431c00b464f8c9e1ea649b80168c9f005c3d4803f2586193c1608a4e8c9f005c32782a5126f0dbcb0a464f8f5228fc364807700f217c432787a91de625fc352806914ae005c00d8077218e279c0fe89c904660ddcb0c924b149117c6911801684db260c772401784da25143d48ef3007600f44ce893f239617c44ca8937002e25fc4bc867f12c225f439c8f2f136a3f424cac03d007e17bcae785ec802f17c400d80771de609b449f91cb03fe260c00b45f184da24fc8e585f100ee01e44ca86489307416413e8fec926f09b449f91cb133a17c449b8961148e185451d4961927e4bf41364017927e005c0398ef31306031c76a801b00ee3bcc136893f239607fc00b80731306031c4a2803b007a3af475a8ea104ea0b941718ec71da20e7c76549498e46267a49fc94904da0e241c1899d12c23bcc49f49618f5225844a2896d13ad252613683891291267e1af96d4933b17c45084995807a00fc03b80792e721a5432685ec93131c8cb654983ada209b21acc38d06b125b633f896586ee571241ac747106925164b28069134e31f44a249658be2267c779896500d2269c00d807700f21d443a581ff133a26843269237131117c62f887a92edd17c64b68a0900d21a242f8941b144125b64b6826c92e301a477989830c26185cb0c897892db175c03b80790d1e0b0490b92a70c951ea61b990b70f520dcc01d803d12da0c0c4ca496dad7601d403b83408f530dcc03a803d00ee0b6c3d4896d12e23f241718341201525c63d482db12e125b63d482db06e601d401d807712da3c5a3d4c26d0e960dcc39387930cca1ea22a3c2330a8d24de49b974c92df07bc1e349378c36185c52246918d161ad4371426d944201a61368a4113c6270c4d083730d32525411e89e500d20d7449b406992de09b452089e306e61a64a4a823d13ca0dec3488a3b00d237bc33e86710462585415289c313421abc46588d70e6a1cfc42392e7148d278e136976906d21a645d749c3ad7609b61368a18934705cc7b6497180ea01dc4b6c971068225b24b8c03b007a0b7c1708f0292db00ec01e8fc505ca3c32465c2cb270101a601c803d119a09b41b9868f119601a452948cb84da00e401e896d1196279a4b6c73706b625bc136938105960dbc4d1496b86be1bb2136cef312e225ac4b6826c936f184c9bc496d807200f411e8367287109b64b6896f04da0df4874894884db25b486389ef2e422654391826d257626da4b7cef312e125b6779897112d7275c136867f0dda249e1b089268ddb0dec376490f8aee130483a46278e8225ba136ca1113c600e401e826d06b62332136c96b121e1abc313826d0d0e4a643a189b692d71c8c4ca490f8c4e09b477989650e461a3c3438039007a232c160924f12d609a41658231121e15f49b7426d938628444f7826d0c4f3bcc01c803d12e20dec46589d684db1a3c779803d007e09b43418971141217b43138613141a45e447f91bd088e26da136c995007200f43918a1312da23ec3da87850f0e15d41ad826d247d284e3c187371425388e3598e22975f08f4a4a4a138d1e01a450949c39386278e1b789e28ddb08cc37649e3807200f446649c3807600f41b789c306060cec4f1496f8b1a1e7a4b6cef3007200fc5d7884312da1ab4b00896eaee30dec99150c7807600f402b8365218d189e01e803f0c4d5dbe347806893c7015c01d8039007a5dbc0ee836f218e23344f1576f807200f46f7836f11995db68d1976b8f6e5b2abb1c03b24413c8677c8f210b563c92952c05725495d2635086ceae7300f401f97389de73bccba4803d007e5ce450457218afa249ab8fc16d02d6395a912c72124c53bce77997212e3e0d6c9248a189de723a48498ef3136e489450887b12ec55d265098ef32e925da64eb81dd136d5d9e33f9456aecb424cbae5763ae92275a936c04524d942e685190b921b55d762c790daae9b186451b49b58e360b9417189b4ae930d9cb9057438cfe1e2ab8fc3732e3d5ce639492c0a44700ec01e92229de7499c5104e4f9c9e3bcc0b68eeaac0b162cb025733870e52e2b91c089019e4e34b3a5721855e5852348c72d0d215c7e11c869929295c6e027804b0cee19bc151564192b216444a85399876a019c431939907d5449e074971a8dcb106437243fb818e009c0128095012e449cb2083faae37106c24d84eea95f03a420d849b295e0fea9edc03100864f6a9c8d3f5272252d2155c6cb082a0aaa89fd13f262607f2b89c0d52a5d5bd69ac805705f54e6e09d939aa3df47bc0d556ddaeae2c82b6dc4af0b79143e28785888ccf199c38283a30f255aa61b08a8cad4f144cafa569582aa0712b47c345154559be02f80632cde0482b3dc3b507d507c60f8811eacdf1fc442f83eaacab4f543f08801035d594e20391a8aca3102c8d450c1a182526ab15c16d240158963df91e90f9b05b4a8440a58f9a)) (q (ReplayFast.packedGroup 6 0x2e745dd858b176d2806500858f0b1a2e4a16cc02b005a0b62acdc19b2e22031aac2c08501021582abeccd3059231aaabdc291236a19e2aaec74f198d54ce4df83aea2fb13fc8be8572aa631c8c1af9326aa0b0d7446554d5836e06ec90b4fc79f8e40241718f0e948b0dec522546783860704a3392170ab616ec3755467838607048d8921709ce519aa63c4e909ce26fc3bc86df075d527627f967090ff4a1c30c86f110fd52562208826914716c4451878aa91b102ca4648f58e9655da286c73b22ae225c47a85f70a1a1d72a47c2d706a54b2e96585aca9030c9439e8760a8d307f411082230ee50c8619085190bf54b2604192c8a2131a042609108a8cb0ddc4a45461aed65afa1edc23b2ab90ef621283bd07b50596045817902c92f7e5ef837906fa2f4aa2fc0d702da3b42a2cc22b044e0992526c0fd1499511e18282d103f927264e494c6a87703eca4e541188ce0f5a128c0ef04a25036a679530910300c406c91a882a3169c0a481508a9b04fc2a6888100f14f9606d951aa173163c85c434986be0d229e9c6690cde1184a679512a76703fc0b348158b9e1ca438b42ab8d2a566a0f8c2190555003610588150fb202c4005800d03e14cfe0ac93928c1703fc2898120816b121c05a431d86f64cfa151c74d06460cfc19e831d03da184430582a30536039c84d53a98e9a18a49d0c7290ee54e6e20d849b2af51e9e35387a6a6a3052c3e05345ac7e1f5a973c68b0dcd4b1e21484f48c03180487d4f01837606dc0434435886a0f0a77fc3171da139360188035006e00cc7808e4d08da3bfa175c72305d54af633f93512d7d48fe391923e88a700c401b8452a5171d2c3ba527f8c6e221a93ec61522d149ae07784eea437108427742c38d1e0b0c90b921a88ab00c401b842f0d0212cc22a5169a8aa45a48b2525f837e49fc2e284d5137d493e2a9924e91d70df4475525387024342927c74f2885492e29c85c0a47f00d4019835f2d2d114e2608452a4730b04034863703ce1ba485291d3067e1de291bc13d062a3b54a7e9114a4470c5c9a251d785c24f9200bc01723ad485e00b926a901b005c4064827802e209a455c01711553b3e00b8ece8bd3005c2f446eb802e1baa909c0172cf147fe00b95ac9c5f005c71751f9802e5cea8f3c0172dc138ae00b8e2aa3bf005cb6351d5802e57a2868c01721a1137600b84dca2df005c8b751d3802e47e2418c0171061471e00b957ca383005c8ea51bf802e53528ddc01728d143b600b90eca363005ca32517d802e51628b8c017281945b600b9170a247005c90942b5802e0ad288bc01723fd247e00b891ea21b005c8f348c3802e230a852c0172149441e00b91d2a11b005c84650ef802e45f2863c01722d9422e00b908aa16f005c88b509b802e441a017c017005d021e00b808691d707bc4754bfd97fa0df41bd8cce9fa31c848d848eb878e45a49ad48d18b921c9416488d0826b1c443868707026906e60dc88ea9f8b141427f84009ebb527c3c94ef3802e109c8e34ed5827a047a051c089019e1f3c05148a9888a22a2508c0491421278e4f1939e93930c644e449a182ba2682768c0ff2735252616589489d97035cad943f78cfa0fda177c71d05dd14068868500906b12cc41a461d80865c4a15bc66f0c3903de15b80f6905f1c8c4174ec78e36511a3dec3770f7928fe38e8a3e939f03f44e7497f81d225fa75ec4052cf500fe20e803e9d6b0824a994ea18e965c12140c38705012ebe0679674946f0e1c51b4b7580ae4b1a52bc05725790c1602b83048617015c185430780ae0c1a399c0570e65294e02b93a08e0b1c14383870305e1293e16083672bc5292638f95c8948f1d1c8df4a458e46448a521c71d282128fe39b95c2947700dc945481b841e206a51cc6812c5928de11c91c09443005c215822d23cd2866a6585a32c6d284e10b8a3c8bc7015c2f14a1181be594a506c44b0f99195e09c80fb0a322674a4043498f6a429c16594050cae0d2202ec05d24c128263aa964293df15f493049e780a2013427f958493cb48b421b91cf0d36447a4f1d0fb0c5a5c624efc159291e277c3a7856093bf05649d949d783924e424e7c1752939272613a820b10290c2602b8308938b2e845cf86d98a7a2ea200dc68d1c4648e42e8914528be006c9e391250db1270e3188f5c9383023ca8949bf802e43ba062d1b50192031427984ed012a1ae48ef49b5802e54124d3c519240126868c38566933f00c4b12499d8fb6217c059800f07d526560a182e3065d0f361da84050799260e11382f928c24f4a4bfc49b018914060ac84230ad215843b687670ede54ac17893d30a0254f24bec0d701be3a5a4bcc0ab04be533a4bbc71b0e4632624b8d46d29e11f3606b87cc92c30564b7a493f8cfa1cec29e9252926f1cec29e943a924f1a8c453886b0966497a466c89710661cf4192831f063a184cb094835885e1a8c24647a9a9fa0492327c2af26260a6489e95868be303a49d444fd97762d7c1bc8b7480f304fc0904077898212cc69740758d32099413581cd03d501ce00b808723aa08b43b940698d1218dcacd403f8a4a014c01583fc807b05cca5a4039862a526a00dc68d0d66137c31786e0802f00f43278927007a005c19180390c9e01a492488ef11d2225c86e803f24fa01cc00d92a7139d006e01e80390c9e) (q (ReplayFast.packedGroup 6 0x42ec0618669004e5b3a730ce631cc23a0c0b68f729cc705bc0c48e62af6b27d42b95679a1f659e41844fa394ca12cc5314f939f263e8a124c247291e0922bd9c23b1d9d5ec611d908aaf5f471c18357ad8e761cf439c8cfc9f630c1c18187131f615eae38d9286af531c4cb7d4e8f808a3a3abd3c42307753ba60428ee8af4b01c40368564af4701fc03d85649cdb00dc0188e6ca25b10ac3268ee98102159212ed33d08e9093612e824c9cbb057c1a04e4f94c229741af8a7491bb23747278e4b9c9639747744f6386ba0d8c6684e61830e05c47304e63830a398a737ce6f02f23d8a052c0a522595e8654c8b0706be2b0abcfcb21158e0d7c54f4563828e158abadcb630c2a2d82ba2c02503d55a16127825f0cf154ee1c4819c94df29bc30c8a729ee3557c0554a6d9e2205ac7b84a6994de29b45348a6505de29ca7c9cf930d963e7296ec66925b951de3329684962b1b24a3b8b14a6bf10741ff50098d424d7a7eccd0b096e33a279ecf3d20120c647ec4fb184c654ea40bc669102d3eb601482049cd739ac6eb4eb1828246aa753cfb11d62122c7d64e698cfe5114391872e930f271c4d5923f130d39460198037006239425e0ce6917813a3e0248ea69cf71b2463984b72e8939b67478e7a9cd303747344bc19cd2038406c8e6c8877129420e843a977b5d6c5e0861917795e7618a8ed0aeb7186cbad579b97362dbc1af8b44a457174c915552381be011409d952f2a4555de071808f2aee4e12bcbc51901fe59baadbc0e3011e4e14063838f2b6d3a960228ea488771b0425484a508760ff2369c0dd0da5534ea6986d2ad0f04ecb4381aaa9a70384bcb4e9180aa00b40e594d29d1f3a443658e8e98a717d46294ea5808e010c752553f809e087c0434bed8d4a2fb272fd4f926d2397a789d5cf1e25546e06d80df1ce54dae3f287d12a3528367b68e7f141a3fe25f8cb3d17e141be0f2833706050cc618b83309f2b3e5483c840b20c93e5620a840720dd3b0e06780db1d853abe112822b060539f63ef87e50faa1f44a7c84b32a7d39a673480d701be39f2734ce6901b63e5236ac04b01c6021a369d36b1d5e3b0a328c6d50ca21b4abccc5a91ff956c633f871b2b6153967fd8f0920063db479d94e52009491609e8ee698171afcb214c05848a491414e4c018d9230046058c04af2f034c758579588ce533220cc0510832021abc9c02302615e460a081aaaf1b013cbc649c982762722753c0431d4d391606980d91c894e369c694f8af1f03ec0915577aaee031abc6d1c7005e072c185552d81661f54a96565180925942bc5c08d02cd5e2607784f4a46f03fc91b46958d2a1ca48615787a4160ae42f05133828205ac89993d4a74b1114a8d539391aa4d0c9d24e0582ba4e4a2ecc5d91c095e1624294c50fba3af2bc1c0db0f661f0c3ea87cf29f212c405042f380ae0bcc38b5781850e3e42bbfcfdb04163fbabbec1cb050d3f0e17082e51f855b76b6e8ac8ac93086cb245297915610ac94b577b843e07f2b38c0e3047626c2a7ec139062a00e4a6fd4fd065d0926124802e91bb393c0c288dc9cd737bc26084b71ad9392e0ba81791c95393e7358e4e801b09dc00646578916195a82fd6711f15417624594de9d27417482f8e9b08923a4a82fc44b089a417a82ed05d1d2e113c83a57799d9212147fd5777a42a121c2418edaaeeb084c10b8fc09347268c73f577383ba2c7abb7c1e915dd505638d853d2d491eae387870906e250543d55769859e5da455f576b8c8a107c89b9472aed31c3cbb483750f595da6554837915f15d8e19d83aaae9b1d04555567b8ab659eab9dca5b06ee297ab9ccfb9032239caa63cfb902ee3bea852c5530b89234646888fa9b23531c27384e9214a26fc16283ae88a31a04453886508a2364436657298b8216f44dac15b01e626d2b90c2390b9e1a5433c46c3a1ba424c16683790d854bb69769180802f012c00b54df819e195a88cc13d01f60b8408948718892103406d84c910e621c442991e92232537aa77c40729dd5c4e20995f4ae0b18cc04356f588ce03bc21081552a4a521c043802703ce3b7aa86c0ef084254322f2c0f50dbe10a42774425839617fc02784250bca5bec8638c38adc305742b047c98efa1f22b6ad39f0446511ab63d4210d9645a2b4bcb65064a37bab3dc55d056a5ca2af4c6c52bd159e60e98200aceb2a9456d83791575489e1bb8ab885b3489c16c83fcace33e0c2d18f66aca73d6418a901cac7f0b2c1668c58ac6f1d0c39f874119f958561659614ac5b3c3477d8ef11cae3c14773816d1dfd4ff61bd93fcac4f51c40d1819d01ca021ab12c233286d58561648cc8ac27013c1118086ac033cb40b58fbaabd3030493d4a13828e284a606c6a50d461a7c6064ef98316061477c53cf89b213540434f13a79e41da605cc330966302a742c4c109622b8a693c33b282e0c0c4b092f29a4b0df453d4d1f9d0a3c4c0bf8fa08a9b144c2a647718ee215ca03bc0771a4e354a03bc0771a4a12dc68f55e39eda3e0c3658f8cabc303042f04ce199c20de46d955cf8b46168483955c9967e0df45924e75806e00d40188e74ab87570c6ab8d0d06ee30daae1d5c317f20df466455c386f60de45f455b3ab5a2d5259ec379167956b61bd837716d5281610190b70e9a18cc5028608976f08ccb134b939402) (ReplayFast.packedGroup 6 0x32421d8153009a03ac2db81c5032a04c43d78029004619bc845456787124994b4192d8887709740a997e32b4e097421d838925b110ee21d97e304ba054c3d795a92c1910ee12e81532fc6569cbf18a6f04ba0324075815325de04c212ecf4f04ba2d146b6425d9e9e192406492a70d92097489a85670876499ca4b44c58856450212ec0c90c9209743858f4f1e46157c36484c5051a4a9c9af825b01da14e4055825f049e095c89680270126524cab5963908f247349538bbd0aea29a42b987150e1a0c2c3d6837514c63a9c78a8eaa9e471c2c0648f230aba156cbe44f23a4d219940648f4f0e16096c791858894df170c2af470b968a192406492a70d923d3c53790eb0e164fbc21d84690acd29be7a78b451ada0324324825d168a3d3c36484c514dd2e5e7478b9694df4a9c8968eeb14de3e8c83c4f4f84ba1924b164f238e4e1e4a5a2d13501921d2cabb92a726be192436497e3098a3a3c5c844c588d22e0a12ec25d073a4bf432489a1087f0e743d6870d0f5e19bc5a2425d84ba0e6c3d7866f0f5a1c343248f23168a268212ec6c91e464a9c89694e30c9226842db859724ce10fc12e84c49e47032432492690cde03ac0ae81c50b6e15ba747d777243a4852262c0c90c924e14953935f1e5e3d3caf180fd29ca13143658217203d13160198e8f1f2a5edc7a78f23098a5262324c0c90c920e249e194e729060682832cd5506ba32ba324d6a30c913d3e7ca8edd20ca3d3c83b8ffd01a6195a791d7770d263a0e06a80e11d9121c6bef97d284bb3cbc83a81772bc503260648f2325b1032643880c904ba35b62c0855e88f30e0c23c4b9b8e061eb2438c0c910e209745cd891914cd2e6e0ae94e32fba1592438d53b04ba19260df855e81933c8c96c825d019243ac38686c90c92159c8564649a54e09747919267019243ac38586c108765e8c741443f8d82538c21d80e50186009c21f96ce8193097479180c90d9235b414692a726be44b4bdf864881934a9c791825d0d92157cbd1912d019221c42b38b9a90e35bf4b2585c281933c8c933825d2f4603242af85970d924a9c8968ee92f4a4d7c0ae94e30b6e021cbe18f2f20ea108c0c68870a0c7102c4404d6d884e5d3a146c28d24ca444a6b5d57b21752e6e7028a66972f2e6c5cc9219172d21c683a97c30c923a4cbbb88711ada35ac30c9062a0bb036406d8ffc88f311e43d64ec381b23b0a791c25d2786157cbd1838929ce06fc0ce815328f1391621d8567884e16d42b34e05afaa3dca52dd2332e3e5f6c77844798f5e1c3c997425d84ba0cec23c46499f2a3d3c74b8f2320ca41dc82e8edc88f3097402b84790e964a9c36483030ee608a421581e90c9128de24194ee88f30dbc12ed13504ba4bf41cc83950d9249a452d84790ce21d2c51b84632a9a4aa4a1c4a37a26a097497e8399072a1b249348a5b08f219bc338874b278216048b994392552009c016908a84bb1b2489a926914b611e412e8a370762108c0af946d0ac128de364913524d2296c23c8e0504ba4bf41c98389148249a4338866521ea44d43a58269227a4aa401380cb07260e247228a36a553582c9d393a088f319bc332847908ea16d47c8d0e5267938163a58153026200ac08581091f210976337866525524394702825ca55316dc2dd93c09d4f5efc753522b88464aa41ee96170e5248aa5e0c1850302395a5c1c5b509d52d162db856a94b749a43378a5b0e0e15ca596c141028e3c32531cb83165a2d145b78b9b0d02252252dd2690cde5f94bf185750b6e296c2b987152d4649a4338835711ba19943c990f514c5296e52097e52fc616d42db855d24d219bc97e90f50ae6141c098838307120e5452d86710cca3bac5e082690ede44f491857e79f123cac0b98e9aafcb4becbf1d2690cde15babf0c22b1cb95f7e7a78fe7062e404a61cd1c70615129e3728c39094d5f762118472afab5f0c0bf8f2e9f232054b054f8181a2035c7234f7d9f323ccc18b8f909d573e0475584851ef958b653394c7ac5a531c79581711de128de51b836706de296abdcc16b03023dda129c69b04a619e2bdbc13902863cfa7d8d7d5200d3bae7b995e32f6e05acbdc4a7586de3ec252dca5d14c2297c53a896d14b53916918910501ba3912737d4c71dd639bab16d4c702d6060c7c454c7a98e3d9a918d62d2fba48c2777c17302ea3a1a732ceef03163992135c69b04d55f76b16816b2fb705fc73357d98276051c79f57d79eb63cec3658f4eafab3f5c2fa8ffaa9a71b2c82c44798cca11e2369c6d329a55f4e7fe8fe720263d3c76e800d81a604f400657d186320c5c80657cf9e963ce41898f3eac73095cb1c57cd86760c12be5c2e120195f26a439116af8f40fc7c481791d350a3614691129f3f3ee4737d03f02de3e22730ce611cde3e7a78ac16f02d63c52be2cbbd20f15f0e73f8e9f0d963a5a964ce5d075d3cbe7978f088acf4b242b34f2f9e5e1b2c79157c1873e4822842c217235541d683a90030d964212bdfcb9109662e12bdecb3b200d5eee21384f4a35b46b40b3534f8d9217442e7934f1c754bee520858880e7039c0394919a5f62462bdccf090d963cba531ca630d02296c5308a5f14ea519452e4f839f663c8c0b58f82a20b44147cb57b7abc63dcc0b58f22a20b3c240b58f6c9ee744147cb4eeb830606240b88eea9d07)))) (q (q (ReplayFast.packedGroup 6 0x5106ad98bca9ec710dc21e84ea97c35fa45f094409983510463583611981311e7b18c46afdf15ec61057ed9aba2a7458e835f158935be6b78d92856f1d3415b4be18e62534c1af8be0ab672d941bc8b7a97c356cc5f057ebab6656b4a698b80aa5b0344a964bf197e22ca2bf4d5c917be3162bf2cc1f0a7a3052bf1c7210e463252befd2f30e1e42f2beec2c104b95f6ea208aa0afab463453f8a95157e0d7c46557578842106c1e14571860a505c38a94950ae10a760fd829cae0f1b7c1d8498b8442262a17ec2fd1b292b26564975716411cc63988b7ea6571c6c9954bcd9ac231044728d188e3b1c743af4a8995125c1c5ff47138e262f32aedc3852bb51c963a0874319f5197e392865eafa7373cbe4c53d1bed5e966b78e1ea59f15e46c54e39a59e38e2841d7a52105078e0f18068af6710f4bd9917ead9f280cb6744e589ca137c0435273810649cabe2c23b005d420e7dc907b0b42420abdfc21923514b3e9678fb50b4a3ecabd2d7a51f76169c83f57a58b3216747da57a39bb6280c69c96cf1bb145fe347917ea2cf07746f947a38cd219bc37347138f462dfa33ac6750e26459a8f5cc4523d635927bccf791bdd5dce7968e9d02fe3eea9b0c68d04721ae413484692bed3de6562977315653c667c58e9d02e63cb2414d36101ba20a2744cf191ef205cc7445757aeae2c8abc7cf8b210605c47dd57779aae32c46868e1b2c9630da7a7c2c1070a56dc1c28f4eaeab387c6a981dd1a1136ee5848aad03ba2b0a6c9cd93096236eab6cc6b32db15d3e6858e1925da30d2b7ec38103395b66b309754ad9f1bb460b40c581d20312b57c6b92d5d3d3e11c97190d723d3a79ccea904ee3ce2b49c6b709595a0e0ac9664acc310ac21386e8ac970c943de55958d1a5652b1fc673213958e61668d08aacf4714ab3562d80960144252562b8af64b92af5c723192556de35c80b7262556a63378443102e522437355a79aaa30d44728d0aab2b11ec373557d809a066aabdcb71168e2e145978687129142a6854831c9083210461a5577a8ca2a2aa34c3af017226faa16c6831291363e33e942c80e7012c03944398872031a6b7d4691b1e12dc6b755718cfe1bb2ab5c3151e1953f62ab8559222d53be0688ed08b37166c2d48fbaa2bf19fc8af9742a9cb19fcab897428e4f1c9c2b454d3967a0df4594548585c63f02a3cc669213951a62608d8e937726ec13a82791d7d50e67f78f3b1e1253f47fb54119e3a3a340b98f7a9347268c7844ae5a86a162255ecae915ca2af40ee8aa6a5ff50d497f5403a13a427c22180c69433023450c43ef876a10141f753e7880e46aa403c8070b254f062d181aca76f074ca3453b39f565e147d7528181ae4a029d0d3d321394daea1a912f06e6162299ec1732bc54beea1a92faa65f2904287530791aa26743f852ff81564bbe049909ca55309847e0528d827606aa942ca412d614a0609d80ff23de0482919c0ff254148765ac858f16d521067108d55195e210470c521581d657b2530ca7314ee29840ee8a5e9887310c53351e781a206b28efc71b26f1286606f8a1885a34b5c168515bac7e55f28aac0d72c552cf61bb8b3c816b035405a460b8292182a4f2c58113c9450633f9192932b084c4ca512d82724f9a531c0eb14c542ee09c978ea0df0dbc837507982aa57aa406c421282118fe38689608a6f14dc40641e78c7e079a83ac7232519001e01a8006a0831a348ef499f81ae267a0f8c0e103e13fc634f92849b67015c8f34d8f9b6612cc6c74fcf86de4d627d1d4d320993e860cc83ae9f2b29042b44f7581e613ca7a7d6130535209e0288523104d35b67968d6d203918166eb86051bb53c8e7fb8f3b062a3fba755c0e926793a9e00192a09c8b1fac3ff97909c8702349d94e358b5238d271dc42b0ec615926b6c2e31f9d358e06d936a9a3741dc9db90048947128c40b928098875b645d54bfd8d8a5a4caca4b97842e53f25a2cbfd168a358c1bb8d1a968b2ff46214a999c8624f2537c8bf22b65d22251c81704d219c4251466da1ce06722e9c5d30ba219cc33696ce905320a40d94a698cca19ac14d443f960e19fc21f49b1936229a47b281891f0d29a60b7817d1f6d26c67d08f7502e240f2385cff120821b2c81a42d1a73e081416883048c932ca459e8b2685571d0446541e783ce0aaa2c3d4030da110fe5848a83160e2b0c4b58a988877523c95a8116823700940e889b0819303240ac811b226a1b042b2843d20e10a369838fb91d3605b47c4411b819251ec0ac92a70a724d7c21d811b0abe569c21f96fd0aea54ec1468b972d76495221fc11b087610fc2af411b88764a9c9af80c902b214e42af95a714d21c2c08d96fd0aea161c0a68649270a2e5a324d3c32cc1046e21d80c902b2569c36492a7225a1c2caf18a690abe15942118ee90f3616dc08d93e320ea583497f80290f5e0804adb838906de1922534c43b2f4603240ac94850e15298e97793e28e1710ec06481592b4e1b24953912d2f861c2c7b995e302da299ca3d953a8e1710ec06481590d924a9c89695a71c76157c2db89610e1a15b2324d7c50c92421c2ca8ee48c932c54365817d1fe5159ea398644887749a4336874b12c2032212ec33b0761032695386c904ba10ec064913529ce4b6401f819922aa3912064c25d25b2032412e856704ba) (q (ReplayFast.packedGroup 6 0x1c9433f92990e5e515c9c688f1114e5d2436682a5095e0e2a1a3c7230e4232a2155cc252b86277419d9065055617543e38e211aaa0d1c61a49ddab861d342e8809521522eec1ad906500ae1ddc30996d503aa1b847108a331c3a3854392867d22de29bc85e82a527f20e9a370c3611aa6355c4ee8cc91aa21c8437092ba977737543e38e211aaa30d4685870b2c491f1eae18bbb0f8d30966fe8dff1c02351cbfa8c24868f1a943a0938111961bcc657867f068d0aae70f8d5318660aac65650a98e9a1ca4a114fcf88b245d27c9c71b289e4cda7c8d6d90dcd025604a855e9e2b5c7c91d4f11978e3432783cfa902e23dea77cc381256939c63a482cd11a5394e35c82b32bed38c678b8fa502d63dda6fdc7410e7e37ea6d7c37b2152235a4b3c96704b9347e4cc8f96946358e49c049198e1e4fca385c6a12669174e0fc93e8874f0d6c832833b074d061e7438187207d10fe3b383ae812b5a8c04a43bdac023e2a073ca311a3d025607382c101ce1c2cb30917321ca15844df815302b210fc576819b14822464718850f0b1228d442486372b360ef404a95950dae443a21fc19b2dd22124a7840e781ce0e041c2837514821c2c2e98399072a482421f8aed12ce18fc7d1443fa0ca4d6421f4a319df239c40c08e5292cf595c46e45d381ce0e041c2837514821c2c2e9842b0ede0ec41ad856102b20dbc21fc43f1baa531c2ba87c71bfe388461a8d551a1632bc3a488ca8f8f5d0c47490931bb61be645f94630e8233ea2e9c0e707020e141ba870b22e6174c37c825d26b11be652086f922de42f237cd065087e237473785891baa1be42348f9302d63c5478386cb1e21174e2e980e7072653d237ccdd50bab1f1c2ea867f0de61be4b34915a8bab1f1c5dd8dd50cfe17523e3d5a71c4117563c588e9212643741a58d571aa6518c66445d381ce0e041c28a410e163e442ea815f0ba51b862ba8ece8bab039c1c0838514821c2c37087670eda0e4c19d843f26b2237477596e914621752370c0e707020e14520870b0ba7174c1d84675abc63dcc0b697c28ba73f3c1ba835b06de10fc7758dfd1c3e30cc6568d531b5e47c49ad40e781ce054c385819c893b351c99e8d5681cf039c38587c708561d8c3b48073033d039e3e3870b2bfe2904073849d234a1b840af8a352e8d127607387c70e1657fc52085d3084e03d49e689bf0866259c0a9815903425a2424d849d21de45fc33a911ca2ff570c98f97f12f520c0a877d7c10499259e2e984270ac1174e07387c70e1657fc52085d322fe057c3b3876d0676067c1cf8073018202fc20e896727e64d3a4b3d48f048e4c848778967005d4d3eae1931ea2ff1c2caff90d101ce1f1c385819d033e51ec060917f07554c7e83290291e82408c28c8dc28dc30b1477986e0a2ff290412d836f146a45fc21f40e78f8e1c2c0ce819f02a604c40738023055e031a8bfc50f12311f1e3e3876d0ece057c385819d144f04c44bac10b021220423e3c70b075d0d1e37c834705964a64658470b8abe289c3b7815d03760e6c1d2833d11564bf438596610dd25c2498f87c71c4626fc00b917f12e91c2e0ae81bb144e0cf4455833b074a29041cd83a10eda1dbc3b396e1084e45cc86890651baa1c2c9a78dc327e65f5c28c9032a0e328d4b8485729fab09e413e8fd48dc31adcb1686e120e21baa370c6690cde1b82963d47121a1289e51392c6942f285c2b954f5946a42aaa5dc057060e516e387877292cf1c544b3538d99c2351c99ec5911a5d338667093270b2233ea2ead3f3026217543398023211525d6027829912e94b1e963855f146a3e8e287856c946b1c1c3868772945f3e8c7fb4a2788565b824fccf2f267a5f0a4ded0551eae406c80192371f1125d65178a27137a28d44fc88eb12e94b1e520855ea12f19a433784372c1d42360679520a07b083410b8fd69c873e040678eb295c3073452944b1811a03545708e43096252ea80cd743174d194e3298df49f6f368429e8d9695f72bec6b84f87810601ec2794f559a8214f469b4f13992214f464c4b0996123d5250ad72104722852584cf1316113d567898fb48c7318ec31c80869e5310841dd4edf811602347234e619ece16847c54dbba8ee57e2269c4d30d6e53d476f497f92fe009ca94476b81ea1b7c96347658ed61d9438b4b099f76167c7d9410f828a043a583c0fd2a8a58d257dc53d1af52b860678ac39c86516c9b44aad887a5ec48bf4a83862a3b52500c089271923b684188ed1482423430248eda11a23b24d8c23d239123b684188ed136258bcb678a011cde39840a696e894032b8458449b1ac5e2802476d08311da5b3c81e48eda10626c457d8b090e822b0c583906506be5fe4b678f871f6e0d1484b90531e520e146dd947b155a2a0c6eb8f5503360cec0569019062e23b2bfcc9b114d55fde8b78306ad9f15bc21b955097774e2cb678d3895c32bec2c88ae0940328045dd57a1948218128f9d1f326d14196bd090652f420d841b18c62afeb0d84ab84187830e3e92bf9c3610dd95fc685e8604afd3387470c974f0c2a3852aa8d5511bb110fe21f8b048ddf1c8c16586eeaebf2bd429e8aeaae775da4183573981a20b84b8e506ba0f63d5c28a906aa60f145498340a581ae0292731c57b175529ee731973894ef5cec53d975f14ed56ce3a087431555) (ReplayFast.packedGroup 6 0x188404e8d7f245a2794383870d2529027633f857d085e12cc5488457013a286a151cbbb17b6459447d87b517d25fb41514be9905e317a5edcd2b17770d844bb9326949f32f462089dd86ba36ba37bccf703b633e46628cf306c219fc35086f70b22337237bd55319e917363518df71bca1cec30d83f72c9a16046bf42a38e8225dc69586ad0b22515c33f8d3e83b7076c37886f7054617346fc8d43149e368a2e6c1bf13ba1732570d3270cbf2f1c61145cd8b9a197c4cbc36311a30d8462f465f8dee1bc432f8d3b1a8a34ac34186ad0b22515a32fc6ff0de213dc0df93271b4a37cc64e8de50cfe1a8c397922d12ca23c44778d7f18462194416857d096628e41578e69075e0c8c4cb42a399ee337467c8cc519e61ab42c883612ecd076e0ed82a30cbe4ea419d85cc8cbf06fc4ee87490cbe2b846b2877f11a12b863a4865f1bf2293e2c8837920ad0a8e0df89dd054528ce3908d3a8547076c3a681bf0ba2173451982a306b60d8c1b083ab18d656940cf95c10b22520cbb942a385463514bf187490d5a1644a2b86831a750a8ebf1877d0e920b349938df30e5e0a8c477932519690a8ebf193270cfe0a8c2e48de494675f8c5188d2b264e3692468c7491aca356c4688c688cbf370469a8c8d1b6a0de4166835d0cbd28c61b1836118b92346468916494070de43618f0711d25d0a0edc74d037e33740ed8d1d1a2a33442c8916520ae23fc1bd8bef0d7e1b84a368cda83b7076c4eec36f2ec5076e2e689dd03b633ca4eec361188d17363a68729253618a42f593a925224a4c1138e9083b75f8c39788e92126459467c409595da076c04a92d10b99233643a90ce8b9b076ca1585cd012a076c4668dd71a724f0cadd835b1baa305c67691ed1ba5233652080948b9b36e40ed409583b650ac04a44f98592233204ac1db06b20252188d6330622143204ac1db012a375c69c8dd51b8637641b0871b0e5e23c48de88a71bae1cec5018dd51b72374c34f861903e617dc3668d9907be12bc21e96d2871f173427c88d2812b0e3c0ed809525e923d643a86cc871f076c8328a311bb2324caf5961514660e3c47a91cb1bae37546e9872f0d3e27744774a339baa57ac39788ef07125a8c8e58dd7146627746e94a338d4a1a7c6184a318efa1e046aa49dd912e1c7c30c831f0a1a33ea493c6bd2c1121be38787749067504cb9341db83b62bb20e7c381256a293c160836726420eb41d4870f036e0af40e789e106811f1e1c0836906a61c248d747258e460172385c0d510de4da2380c44308825c6c01746f9a0763d24289904283b743a40ed46e18d02249a0edd7a103b5175635b967f21920dcc8a1973515c2466a24ec2b91c4618b400d978727361ba21c5c0c12bc25aba168c2b9078e51540f6861314d2482a155d4d52a65076e69c8dd903b6376a118c6b9057253da0edc23105a20dd40ed8dfb071618141c282aa83b70b441ba8361012a1c9430292f92bd6076a168c231012a0b4424e86050baa4be430245d585721ae419d8779075e190432196ad036e064cb1341dba64e597c0ed449d86c217521c5d5eb06c2280c0ed929905961a9c65542d186c25e8a155c36105562fa4993872124fe30ba155c36114061bb2118c09504620b447108d5706c20aac70d83851c3e388433f8375186e571424e8cb11c2e343461b930f178d0aae1c28e211c3e19fc6ab836106ea30dcae28cb1093a385c1558dd70e360e2c397449da4920e2e47490dd1e210b4669c82d11bb10d1ebaa8dd685a30d841188385068d08c611886048557015c3a692aa85471c8c3e442319bb60b4419d906504620a8c6ff8e1d1aaa342c70c88410d420de4a1b83a70cc2552c6d896c7055e3fd2151c2d10e4a0cec832823105560e9cb6282a3093a354c631867f2ac50a8e1c582a2874f0cf406095e9074a067a1c5d5eb074d0b46118838b20ca0b446ab83611c410b461688dff1c3a35546858e190f6223fc8de86e12e6259646d897511c291b86bf4961b2e9d0b461b08d531a8e34f416897312cb234bc93e8d5085a30d8469e8cc906b6570c1688bf903aa4bb4b0d86e0871708c41c58dff1c4238746aa8d0b1c321d243508379059a50dc9c08661186a0abcb98954b1b625b1c7fa438b9bb608c4155838b1aa6342499387230e4232b4b2c8e1287171be4385861304620aac380838a8e1708c404a82ab0df2501c69c80570e020e2c99383a71a0e438cba3861507aa3742380d65913b91be669c85d5abd64c9c67643a78d4219fc392929919c2515a155d5c305560d1c7008d571c3e30dc6868e1b0e920b3411986a5162207bc42391bd06de0c8481443478e4a1f1c6a98a3118650aaeae18dd50cfe0aacb668d56855719fc392870b0df24a6447d8723214e318c5ed8bc718a10a6e0dd80b7033d08c6155829b067641941188e1f1c3a354c151cd09195a1c8c99342318676419435f83471c42355468587250d4247d41bc94370e0208c441982a2868f376c1a3862925365cc49498694868f1a84392867f067641941a3929928ae5cc49c6429b85561afc3a68c0b012a175483282af04724c4c02b83a7053602dc3bb81b703f25c122eac0952152175470f8e1d1aa634247098721264d17561558dd9012a42a44ee85d51bb527763908dd08bab1a84392867f07164a64a2b8613271a501c855438b8d42))) (q (ReplayFast.packedGroup 6 0xdd40738dab1856362c681842f059a0c841ad835d2fba3292190ca2d1622211c34292391c05039e23b8375037e0c841ad835d091218f42c88401037e0b04073825d1bd623ac5ee463dafba315a244c35b2fba3232190cda326b623ec8538c21178e33da02ec05d064206fcb75972b05360d6cb8585751a8a34dc6958591069e350202ec05d080306fcb76405d864235142008d210afa0172073c6b30ba21a3c16095f92e6a19641d882511306039a02ecd4117ea331438d805c880334dc2008d2a88ef06fcaff8d91237606e42ad91070dd65454410440197ea331447589fd1a790c8619084011b9e0a6c17b440186425bfc1b081bf2dd65cac1c2829b080257fc6d28d7f0d0e5c2c2ba959705721df46fb8cf90e761c6c166878d11e223bc8de82d11bda19643998de50b92234c27b8477066e0ce417691d30e2e171471d86e888ef565c34795d92e4e0c34ad4440185360d840df96eb2e560e14b85937f0aea10042c8834f19ea11c62c8837926b63e9c78d88fb02d65592200c65b1b410d3e86d87b7266d0a6e35c81bf2e560e1419f829b2bfe485c8a143218642305419081bf2dda373c1b0837b1b2e35c4343857d085e1cbc22c834f10a90c861908401184606fcb768c090d5a16441b08c030d0e554c60f4401864206fc6048c232dda0d84601857d13fa10042c88be518364ff416683e90f4e412481888fb07264c5c37888ce86430c840df96ed08e21e846bf8df719f21c6c1bb872e88e318f46d240698d1a11c491684370b02138428284770b7a582c034825710f50c861b081bf2dda27f419086ff04661df467c8ded1afe1d241bb8bc703de1a1c24446ff86c21d041bd859126b636bc47d90a7178e2c44b2786ff0de645d466c8c4907d20cec46743219b4a0d841bd86af0e8208cc6ce8cdd03de453442391c5237a240c190831c93fb1acc31691428f431ac411983610e820dec37693812a0a1e8434386830de623a43c4946d0aea35d4b738c6e8c7b0d8437686870c7923e66098c0f03ba2f8a397c3610afa3f3a37bc5752db517de88f83fe807700ec2a1d09918fa07ce3379610807700ec0f98dce897719fc38d86190e721cbcad888f111de46f445388972c7a17dc36696330eba082c1f184bb02961f120f9c03b1b9a00ec04a8d371b920d8467586c311d25d0ca36857d1ae102761b0867f0dda305437b8cea807702746fc8095007602746f98d4511f237b41b0854313fa23c48de81f31bed27f61b0872f0e3637da2a1c67f20121df46db89ff13fa36fc3a2871b0c3256c43c388f111de46f445388970a1a58f42fb86cd2c661d7416582cd041a0f9407085430f8123e647c8da492cf40c481785131e8523e66f681bf08020d841f481bf1f5e19fcacb8cf9059a23e41e388ad0f6a555c9248c9d13ca379247cc1ef18460e14825831320220cec64e90751efd027604a803b013a350c6d1859112ce368c2c88a0306b606fcae08fbb1a2623e461d4a039b46459447d90a70b22344c1bc8bc720ae0e1461d49e586de07a4693409d812a00ec04e8d3d1a5616444b3c3e9037e1004836409d8076027404a483d86f22faa37bc3851405027604e8d9f037e10042c88cf31bce0de41f488eb26f64122200d35f080242241ff8fc52eae171231ed46d1acd02761b081bf013a16448b288fb0f6a5d0c2ba978e813b06fc1b08741013a0e145018cdc813b0d8433f86ed17c60de40d0403b807602722e6c83d1c1502766e7809d1b99150631a8a34813b372469b809d05ef57346e542b79b12077466b409d9a6e33ac1bc8743013907ee9938cde807700ec04a41db85ee36f204ec3610d8623a4166918f0f1615d43a681a118163b3c0fd82b70add00ee0ed8df903b635140ed809d19f215041b08385007637cc6fb8c230cfe1c6cb2e403b86764ea4611803b1bc9150604e81db19f20e1464e8df312da308a0edc09d070a0dd40ed85411a8617346088741108623ec85381dd037e18f45e68dbd188216445e3816f1f7518f62e8874d06764be44b0863d178e0d6c4b3463d93020dbc15145cd98221d040df884311f6429c2e6863d06ba05bc64685911f7518f61668741270230822e6c2cd11ca2a241a54541870a0dd42a097590b9a0e141ba85411a7e1d041ba83850a825d6442188fb0f6a06fc33f8d2b0b2218f46a09553265606247dd463d8ba21d3419d92f92752258469d8f2d2492063c95c45cd8e820dd442188fb0f6a2fa469f45418e820b341b081a12e81076e67b81db19890a8e02b92f9252209742ae911683b71d0467981a186c219fc45f86ed11f61ed431e409d83b61bdc04e82a31bf2350c0df81dd06f236f42c88fa706de40a40c2818103123a2c78d905328f61604a7881a085470a8c6a282a31bee37cc38d8361037e19fc39788f111de23a4453889721ba2b846d296590b990a8e3a481bf0546350469f871b1a56459447d87b52d9615f4a368d2085470774166836106f21b0c6f79463231e23a447d878b214e0d2c0b8836f1f35027637b81db037e02746fc8d430e9207741bc8def1b7a32f49ad859106ba23fc47d8a4f2d6a21948538fa71b2a4b6c0b6842f0d0212cc0b88456813b1bdc0ed82a31a8a076c37b82a31bee37cc38d8361037e19fc39788f111de23a443288a7112e43745e38da5193a287c5119481063e17342a185410c26) (q (ReplayFast.packedGroup 6 0x28e441a89d51522428c20880490432034c29f8a1a8ddf1d34b5f88ff0b1a017435f86e12d6a35f232dc0bf0c6a43a40f1863d1b450ede1c28833076d18f61b1962b11d2424c8b287231a564c9c66e41e383c6373a168c38505a1078e6fc90e9198218d431e81e30ddd0ede16083850d724744b9395d929ee196a0f1c58b0af6351416589fd076e37b41f495970d1e0b049c18c230ed23f446f296b90e52078c457863722ee0f542318cf903de3f8a3b4c6a907d223c4474886b237a4374a2a83c71622184c13e968d0dd10ede6f683b71afd1bbe31e863521d233043ac8d451be6162c391857b0d4619fc25b96a529ca228c7348a1f14461bbc29d853f043206a43d046ef8596162c391857b1be6287c5118c230d4619fc25b96a528ca08cca7288a30a7614fc37782a70ed11e861388a1a8ed344ec83a463d817e36920e7c381047a0d9c31e82c1039e47241d481b72cc20cf4a5e47638af60d3a399c613233d0ede1db8646817f5b0405f46f18a7a4862286c71f2901128e39b871b2ed91226345853d2e2a468430984af2596467a1b6c48917fd02fe05f836d058221242ea436d817e5a643b441e7ab2e466c11f8aac817f0db42c2836d0946079c31a90e90a1a5cc405f8dc90de215ecb9896cb0cfe23a469b83610d861bb45f3450d8b1a017472093ec89470db40f390e90b0a37cc31a85970abe5f4c9c5907b1c7e565c9f684a31c1e329c6a78c2d0cfe259468244a38b2e4d9c6fb8c9d0e7635146fc867f0f9213dc287436d8a1a079c31a8597087a0db43b4931109461ccc6518c6103ba313a399c7330e6e10f498887632a0a30523b1c59706da34da399c43d2622165c1b68d4b18524634a8244a38b2e157c1b987331e26326425187630af231ba251c4a318cd1d8e2c696d718dd1cce2c687330a7a40e41ae87630af234823b1cd3f0a7a1634b6b8d208e671d046a09505183d0db61b685168a1b1da487481e70c6a32746e7843d26221a646a28781059637cc6bf8c2326ce565c3528df7144a1ccc6f686190a1a23248844733887a1af4399867883cf1e84b4c8a410f7a1e840f3973121d202fc3b1836306c2318205fc69b086632946158a2d1a9a54144e9911b017e5ec23b1d73121d21d8c6508c612ae22f623b1d0e92e6218d42bd92e511d243743b18723107a2fdc9938be6907b19fc2bd92e511d2424c87486ed2302331a3deca410c6a079c874973100bb01743de883995120d8c1b08bd28f7b5fbc61092bd183901763a088390f7a01744688c9a907315ec64d95051a8501763de8c9b0e824af402e8d3e8f7b1d042c686af0f3e23ec3da950525ca350a3d0ca410ed10db611e90ab06da423a3b4c6350b2e145a3b1cc272ee23522395c5110a323d120f3ca4103cd0f6ea428fee83cf10f431a81e707b6012c028969287b7165cb4c95970b125eca0f3d0e9087a5cc431a85970a2e15cc3868763017e15cc38a87690e56422c0f3820307b502fe05f80988ed327b452c8a51135226144b689d08ec71a6c21e86bd2236590c399c23f2f611cae2cb938b0e2e35146fc8c9d184625b467c47179c5a389c6af8e2d197630fca328d168dff46343cf46f18e361c8c651465f8d461864b22465ba9e20c3440b46598e365b2a1dbc8670f6a0eda31ec3672d150f061e094f28c6b43a401d45cf8d7e591a2e6c6bf053d12a6a1980948947077462a403b812a50cc01d4477a4de02c2039c4b308a100fe0ee8c4a807701cc6a1803b2d8200fa14ecfa51d0e05b47bb403f80765cc401f424184820a7216cc14d14b502e674d903f03163caa01fc03f00e60c846fc403f80e6025401d803f08ee02e42a0832324be0cec4c089cd149626941ae87bc8373478c8f540b98b6a58ba01fc095037e00ec04a962d08ee06e495885c50ab600fc05c87630ed208b4114847105b21294a7884a281730cf4a7a403f812a00ec2e2962d123e02e423b95f3007e066a23bc6bd0e9a590c23b84d909aa26fc2548541aade42aa254c6bd0e9a590c2da91bf0a8242b223bc43d037e1af43a696430952171405c891f0ab626fc31a94f483f307e431a960880e700ecb608072874f1c6c3ae4073807601cc35b872b012901ce0398df300e6025401d83a71a8911c61b7911704b90e9eb988cf9037e0e9c9588d7e874f15f41b0974311d2437432f4073807601cc69f8dc92e621d041b08cf3059a5d0204ec37b107901ce01d809d012a00ec69b807305fa11c4b9883a688e351b423b43a78e8223a48498401117d01ce03987231466317c2e789e480e706fc958874108e20d6c1b1847711d2424c45f837507565d8c0398c47074e2f7a23bc9ef1a4101ce35e874d2c8606fc1d583ad24be0cfc3b6819f0ab601ca238c741037e59ac1ba95fb080333141be8bf4813b025420081bf013910063a0973127fa068217ec71b1a810176a828c96807700eca15803b00ba025214dc8391b51039e35c868f04725c9c98994f12e7a09a202ec05d1a8601746fc80e700ba0a6c2e6805d01ce0a6c17e81da8643227c6fa42fd837e5bacb95838506b64dfc2388cf681cf01746fc805d1a86100407381db05fa0bdc244842f0e82164418e88ff0d0a11dc1ae832103ba293c9518e2888ef16443a0831d11f6429c47f842f08ed12265f781dd188111de6d78bc70d0a0c8662b92a31a1d039e20081bf08ee) (ReplayFast.packedGroup 6 0x37dc520830f0b0a35ea0d8c01b148201742cb855f046a00fc05f81b10b0a14f42cb84eb046e41ca187c58b0e82468c47f88a710d61dfc25b86a30af210bc229807321c21bf46f04237896e364a0d8c05d0a7a006c01f975d11fa225c28685850a7a06c466a423580361f1c00d8237046a0bae35985d10d160dcc16095f921e25cd44e1825100e90a6e69081dd19a908de00d8a4100ba00fc11b85851bd237b46bb853d036108de00d868b1482017401f858b0e8a08d411b829b2f923d5457d89dd10d25adcbf2429b94820a6c6a08d450362348214dc7450b161a2c520829b1bee35ec4ee88692d6e307a14dc7450b161c7c175829b217221a41b9861721e23792175c58b09110a6e6bf89dd180508de2ba857925122bec6bd82ef1ae908d62c2801a83b3162c25b972c834f13ac81a403f80361e740d3801b017e07645208c8f191600fc62e41d98036161405f8d67017e006c02e8a410af207645208da51a5636843a0858d13ba1c7c2448c0883b3165c2758d9f0b2e157c2608fb720e5069e1c0801b06d25c9486a835480bb12a400dc05d003632420b0c6192d9645748a0401b80ba006c05f863502c236e46468cb707d2162c1c4942b25fa32e465e80c90a7a186483393c520f9058602e801b0c6a0584b5181a703b1078e3099629233d0766a158c96834f162c2bd94151931058605f86350af6017400d8db9190e0e24a1592fd19121bc4645405d80ba373400d80bf00ba365c31a81610712069ca158cff2c5623bc44b8def0e464cc4a4041a7a396371c1b186a3096e39a430c8dca82c35a8c00d405d803601740b096a31b72069ca158df0834f18d46fa871f0a7a4a1c6f541618c6a006c02e83592c5623bc47987b9112e21f441688f1237a0d8c391857b0712162ca1592fd239605846f7873b0a7a16b42d787612902379c25a84b9034e0cac1f483c70a36147402384fb1daa1fc44c391a882c3472c453857b0b161a8c33f84b722825a94368972d114614ec29f8219035237a415291bd10d60fa41e381610926011c0f687d9015a09dc3e1829912f505868de886b07d20f1c24684930862530a02ec0bf1b46006c05f87230c6a58ac477889700ba0e24a1592fd03c5017631a838925fa472cb1588ef112e1c8c2bd8da10a7a520490c8ce2803702fc31a805d02c2320c6528ca70af6163c11a90e918c20d841a78ca303b2328400d8c9f236623ec85387b5046d07666528c6106c2329c2bd81d92e8508d602e816118e2058402e8ca50c6a329c34390e918c20d84a0581d991d21b0c627416180ba326c02e80bf0c6a15ec0b08c8103b2459447d87b5046a43a446889770f1108d6874857b22ca23ec3da92b9214e08d464b823706b60d8463288af0c6e0b048a196b908ce51da11bc7890de6317cbf190b10c6e5c649fe42358af6234495e41d980ba32720b0c0bf0c6a15ec02e81d9046a162c11b916511fe23ec48088650f6a1ee40b08c7b069e0d848748c5a846f162c63f8cbf0e3659b211ac57b0efa323c4c6899118da322c3a0858d0d0e4b7c38d853d265623bc474929f0b5a16bc43e88972126130c25e81a7233e1d848d9821b0f821ecc187831510b60e3c1f6851c83b318d42bd81d9193a459447f88fb120221943da87b92572058463a82350d1222bc31b92931892482c7118bd511d631da11ac63503b232748b288ff10ca23ec3da89010f7205842bd90e918f2316c1b092bc82c315ec343816083b318d46478c6d0d0e076462e8a31281623a43618c4a83b318d40ec8993039d07662bd8c89257a43a45184161a1b234c40c28ade80bb02fc02e816103b218d46d58e0f1c165d7447e88971c161c7c32994811a05076605f805d02c243a46e786352c5623a484981fb0b1e07620fdc29b1a59076635686fe82c70c846a14161817e18d40b1816100ba368c6fa871f22ca23f444b853d290233da0d8c5792171058e6fc816180ba02fc31a877d0af61c8c1b181b10e821634a30929f2c5623bc474882d112e424c86e916523661e7c32e90e903f614f48cf8761290216bc2d6832b065a06a420a8cc3059648fc1a6838f02c2058c0b582eb1366019c3df888f002a076431141fb9a664c9c67341e39bde14f4a408ce4836318d402e962b11de225c3918df70a7a520467c405d817e18d42cb90e903c601740fd89ad1a9a08d44fe89d313ba30ac35c82b9070a28b40d882ab228508d61ae82cb017e36ac5148a2b0c6a165c4d68e09096e12744e98e07234623fc47d886b114e429c68186ad076e0de4a1b918f0696198411b82350da20584246849107ce034c23b449d8d5a0b2c1ae83b7185638243a68d030d7e1ec447f96b50dc2362a1dbc37b2ace2c42168c613228107ee05f863503c643a402e81fb2c5623a484986ad0b1e1e7c3a18cea83f70d8c39181fb1a590aae32082aa80bb02fc31a90e903c618f42c687410cb61ab46a189dd00ba12741db868d1bd630841f482d1070a0ae435c920b234222ccb5684af10da1da21dbc6350b1a1d044ee863d0c8e0edc6034647876e163461d864710d623fc0dc87a6893b18d42cb8c21070a127202ecdf10c6a1bbcb5f88ff114e46f443584b70d5a16346f5805d07d250841e38385092619540f680ad108a1b42377c6ef0c691da6056849288a75afc48087b911fe229c43588650d5a16342bc8453283e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x439cb8880be8253147400d83470e9e04a21a3c51d14b61474286801b196601dc873927702ae067429796fd00460d041cc8385045e17c433a86e916120d1a286c077033e066c1c9850c8a3b006c29885c50a3a1702298c01b0da614c438847458e8a067a365c6cb20e51d161c98e6e8e2343a400d871119661812388d0830a3a2c22369c01b21ce066c07192fe841f083cb2846c7a1e201d2336d7b7248904a600d812914b5199e2cf90128cbb00cc01b8f1e8cb7439c9ac92550106156232ac3191fb513ee27d96f71ecd13ee0b781851ccd06467cc8f6f02da3a0205cc0b90caa06440c78e56877713ec1dd817d031e3bc232ace87031a3c5a27dcf771e2e05dc81f44b9a9e25bfc424948287e7195479e8f41062e3f7216ac8df21361de211bca5b04b601eeb878e312f7205d47b3407780ee06fc03d8237072a19b4369423780ee06fc03d801b07560e1405f8a5b298e1474a1485c50576154436a957d222d02fe873925509724d6409494290e2214ba03bd0e90cba006c0db81bb00f60e8ca3f86c714821e4c19681930e0e1c0c1ce947105aa32cc3028667017e504411b83f325c215a4213921322221614157807687e73c6400d852d003632cc15d82af222e426c5a283f30cb613ec3ad82e11e4d199e00d865d00f60e8ca3f86c72862006c03d865d074651fc363866727410cb6254832d2bdd1b1e57287448cbb006c03d86c70cb920765e08e4a8cbb296ca638ae504be59cc32e46c79966439c9ac85d109525bf486b8ae50d8d205e7c08e431ce51b4e12d8a5a80f71b4c03d837307511f267c28e9902e63c9a03dc6d300f606dc0df801b032a0e5c3c984a92bde10743934793a8f21e4a3e3c59f0d971b2c8404745aa920eea369c07b037e5ac400d43bb9e563e240ba903e871f1bc47fe407b8e8a0e3c1d783b1003601ec8738199025604b402685970a12296c1de94c7220a098428e85c50da63e0c02985511d1e1f2484e8593077621e43e387ff165a06ca3e4c575000a11b40548e4d010e081c3e38b2d147a101c206905a8f8f3d9c9d98eb280f70e3c1d783850036066c84e89712806205c03d80cd273e495491847118eaa52ba1c7c3af07620b5400d838f0ba214c697d94c6871f0e041c28375003632cc1c78a5b298e14747c19435213e01da1c7c35b0036439c388819b0f8e4d6429887350eaa52bc5848dd7071e2104baa97770e3e59aa3e3c01b21ce4d6429747118e0e1c3438896308f7b0b041d747a780a206ec0db909b1e02106c37447a191f22fca3cec9bb1fee3f5c13e8ec88ed301f4276474586e60ec237fc9e708dd1bce2a9898e85ab0b0400d82d5037e06ec37746f19ff63b247fc97851ed919ae335921e8ddf50d484e909f0dc31e8cb55970887b750e41ed8f088d8f1704841860485ab006c89782d526b2006c36386e085ab0ec41b9801b075e0ec416a90e70d1e006c84e95a904c2296a16ac68f070a066c2978ae50b8a48bc2f894af2906009411f8755241e1acc16a82688dc31e8c84e46c78a3a296a339c409081e416a330cf8502da3a6232ed0c904a303b4128465b9cca05d40bc8e548cab3cf418a83131e6d0946128960e8c8f1fbc03c463d844244fa1b6c36d188917f6077940c8ba31d3c09445af862a1d6ca81455989fe14bc298875511cd0f9e13a83e68a3f58fc84b451da5de522228dc3131329143687388dc89f72f7c625858f18b1130e33990968973439c0cd44a98e061c1c298449d8a46147a249c0450ffe200c3f58ea70f851226074848888a74b8472e435986b2114a102c2050406009403e80c688eb333404e8d1685d712dc6d2407780ee0baa21cd65b087211d2244c49b069511de9cf913d103911be2ac8557010d114e5368f9c871f375c6588c5103ba318a03bce6b071e01dc39b835d119607746008bea886301bc036834087db3f0c77e82df1e150f9e13c8eb88237072c08d43c78b565c4a1dbc5fd0d8d0e3e6b797a486b30d640b781811dd90d667af81751de90d3620987c48253495408c935902510bae1758c728697106c279432da5c222aa190d0390a2a3d1a187cfd31d810bae2cb8e7b26190946127846e846f3c347b781731d0102fe05f8f7683f7053c9f940bf9dde3c5a039c15f0ac101767ec8d14807f15ec967401b8c6a0174a15805d007e006c5208073017e1f1c6a540bf8036290401f8073017e165c7068da90b1e006c520803f19460b2c1ae80bf1b521ab402e868b076e30a435c82b9234207ec1b990c92862462c128936083f7017400d868b2342482c21480bf24e63d3a039c01b00ba1f1c2c2803f017e006c520807303f636b2039c01b1482165c01f855f046e163cbe9807306e640ea11bc03f0036017411b8a410b2e157c1b990d705d643c4aed830f095e0c84be9807320750c86bae88ff12021ee42d68afb1eaa5f94a0c8dc4861f5cd416086e91b76294c11480250c9601fc0554073a6a6329c1ae8d4e80bb0174039803f003629046e5407380361e7401f80bf1b2e00fc03984b71b9101ce01f801b017e16143ac85970abe13ac11b90732fa64cc457d86ad2eba10bc47f88a700e629f46e242378af235c20d8c1b11ad213046d341b1896e4cea01fc03f003629040d88c98807f017400d8a41007e165c11ac55f0a7a162c83f41b180361e7400d8a4100ba08d401f81b11bde) (ReplayFast.packedGroup 6 0x1dc226cc67f095e184c21482e724d6231c40e8c2e89ab48a419d8779085211c211bc5750b8a165c31a8c2d09aa281485587070e1a13645568c0b14f6296c03d8237117e53c41ad837506ce5cbc38944d9940a12bc5ed8ba70cfe1a845d4871b13de23c447488a721261b4458c88be89ab171426c84d5137e1502617c7b5203130b62cb8635175920f6acb883c9203565c4804c2bab2e4f622fed5970bf921e6acb8878893b565c24e4251ab2e09420fdd59703f51d96acb876485e7565c1794c29ab2e5a12613d5972335094eacb8252984b565cb074c23ab2e35aa126d59704993016acb8c049843565ca4e4425ab2e109260fd5971a4d306eacb93d292f3565c4bc4c15ab2e5bea062d597018918feacb863e93bf565c4ef4961ab2e2582460d5971181304eacb95749823565ca004c0fab2e366a605d5972c613026acb9382980f565ca554c01ab2e4fb25ffd5972bb12feeacb958c852b565c14a4bf9ab2e52a252bd59714ad125eacb8496850b565c1424bf7ab2e530217dd59705f50bc6acb82f097e7565ca954befab2e4fba5f5d59727f12fa6acb934097c7565c9df4bdfab2e4eb2082d597020919e6acb867897bb19fc17344efae0613ba19cc3370672474a5edc33706724f3a5eccaf915c32b8457a4bd5973e2ea45d38b5b06222e925e9c6a122bd28a63c28a2925c52f3e33f868715ad2f3655281dd15b12f061bc8d24971b1cdc3a18ab4940734c450149efad9627bc5c64bbb86c62d345a78b53167e572438d92ba976b0df45ae49038106240c979833b06de4dd4a0b4441804e00b4220908a8107046492a802b0105133643084cc973310f4b11408381060f5a5c7c36516e92a6e7e8878d0e462a6a58cc2a523b928ce5198ada959b2a2458c43118e365b2c47788970efa1a7c30c83111d8d1ce639c8acc9623534c5aa97f3164d0756bc681d495ff165c31a4afb94e2494c7bc4ae19552077455f4adf958e0de455a4ad599e6459c69f4acd8d3e5a72558d09d213e1564221807f2b35187e566912b17521c6cb6588e91562424c30f47a58f4a2dc2566ca4d173e2ac6474909322ca2e42526d743149a5b2a481c9030ef12a264848a8915612ab600d8ba695131ec494e8d3c94f723ec3da8bab12ee5b2a50dc219143529b6a78819e94a75d0c4749093117e518cba64a51adc62b0251ec6a128c628f44214a4f846e3baa526c36105f928f63a08b5c94672b64b3a8908946302fc42088be94572e3c2598b9894535b2c38d8af494471cdc57f4a1f96fa0de45b34a058e6e1d045da471380ee2eb442080bf0e2625dcb354a03ae862b5a4c4c9891529280635086ad15c521be384886e93ff27b447d87b513fe2bdc9308723152927fe5668ad122d22b524f6d637108523e647c8eac8de71bcc9b545f7a11217da269c4d30dd1279e0b5971c93cb519c6c8466d864619b24eec16d271d274e04d8e4293a3033c50049c9856656da413c4ff104d26460418990866304f419849b381ba27224d8c5b52ba1090635f8240935b0d9c4d841f98d7e07e222dc45b1e5126a601b9398934b010cbc149938442281221dc38108750aa610b82a8904f0efc4134991810a4a5a4c7c0252ce10cc61068330931b084c526498788924eea4c2c3611a21260e07a8427238125ee0c992f092cb109c2da93cc9233154c9b543cd8f7e21441e641b9a3c206e48fb490386763ab2468c01f11a121f65cc887d16b124060778469118123e60ab8337271123b620b959e91a301b408a48cfaeea1f02465cf851ea6414480b9237200122ce9a1912c82c31c6c0b048a3af9e0c5432a489f862a3d5a447c13d028e3cca43ecb6f03ba2e7243cc057123119863308fb490db2d949858b7a8f531ea488a4869a07a5dfa433d03b1e4e05d47c2485587061c3c990484596ce14f45ae484190821cf43a18bce90832d9c39b8b6a830f29ec0c3483d804a0074011823f1c5d20ce20d871089732ef425c47939fc25f447a54761a07e40ec2d290368e8b020c04283408a63330429888388e2f4cc46ea471188d2282a369c6e927a21b9a2e8d4dd2bd9155e1b18361168114c61bd873106c62d0228fc55f11d914763f091188a1b01f4040927889f74dac06444b99d3e3ef40b68f8c853b13ec14e447581d65b0a05fcb2f175a0df41bd8b5480ef37bc5b28bcb03ba2dea00dc01b0972174403b80bf074229040df8ae508ea02e21f3c51f22910c3e1f3830e897301dc05f815b068255a423ac0bf01d64bfc00d44538fda21441e441298e6e50943b040bf825250c40948583017d0d1e86486992b0e533a05fc129017e01dc52084528253006c09485d1017e154c9b58e6f017e04a400d85530ba24dac46e801b017e04a42a980770aae279c4df80a90b1104a6094828d00360d1c28695d329e104a623a80bf003601dcbf083470b6a15d47568cb30a720c8c9cb86e91c0a04a41d6835b0a3911d605f801b00ee5f841a385b50aea143475685511966057c29c832309721b541178475075a0d6c775851d9bde37cc6f8873712ee30f223ac0770a1a006c05f97e1068e15440af86d5045e12e47568381072611d2286c0771d5a1d1405f83470b6a01dc05f97e11d5a067c9cb838107261ba423aceeb1aba38c21a3c07708a602fa04ec71708ea0df438b809d17f504a61c988dc817f006c28e812914b6)) (q (ReplayFast.packedGroup 6 0x511a242c33b0bf911c64dd8ff6887f08fcbe242c381aa12144ce41b38aea42fc62140f78aa2155488340bb8e36514205bca670aea027405b80bb08f22eb442090d109de0dd41bf8977177659ac55640bb816e039c2da809d0aea160405d879b173e01dc5308a4d11d2424c8b28a3110fa1b145cc9101001253c40ac8a5a81771af45d640b7816e51ac5d6809d01ce02dc2c080f7170a3ba405d871b0aea498427188e881ef02745d440bb857244ac1bf92c8816f160436480e70b6a4b6404e85970aea1104b0b80b70f36463405d80bf07223d2c82b8fa9209a411c09d80df081a06cc5cf88050b22133205dc539057246845d486e90cf61c6c3099450816f2eb42da937c813b027492980e70aa6160405d80c9013a02dc2778bad0aea2e145ad8b470e4a2cba05dc2c3013a494c5d340b786fe434204ec2c301ce154c2ba809d254e02ec57f8af30aa62bfc2ae855b01ee0dd40cf80b7056b0a8c545922715950a8e5e08aa306f629e205bc55b2cf602dc4df40bb8586039c04e92a70e9a15742ad85530aea0a8c57980f706ea29dc15a81f90d7e0ebc48f93130ede02ec304844107f103de3c180f7087e11c4bed443fab6622fc47d87b508e22622151c0e7013a4a9c2a082a306ea155c21f861f97e256b45c045578aba156c2da82b503f21afc1d7891f0ede4c4c071867485471504073809d254e15d45d68553147a23ec3da974306b60a8c2ab454185862e9a04ec0e70aba156c88b809c887f19fc588409d8b02027207bca5315f1027616180e70aba156c2a985b50f0615d433996a315fe11c404e835b2fda5f6c1d686a106ea27b43db8988813b15d42388bcf013a5cc430f80f706ea51a40cf40f794a62a745628949150902762ba8bcf0f061b5c1ba843f14da0ebc915876f137e1a5407b8a9b013a187c47490930a811b5e57c8a5315e519ce3c182c301ce15742ad85530b6a15d422096172d0211c49ac867306b65fb41d883ad01921dbc1ba86951ee63cbcbf1818114be4aec5d646738aa616d433986bd81922e9a339d3590d7a19cc2528b9917de0e444118a668d7b0dd4a2083af0ede3bac5334673a6b21e0c2ba86730e521a5496086130ede0ec41308a5b15f228044ff4673974e5f8c5d696372cd5197e3908dde89b308547e442c3858618b407385b50ab6157437542c381ce15742ad85b5220e1bac3b783b106ce039c2ae855b220e16d4375876f076215d42a9925110f6184c1d7836f06b60dd42cb8e5305860e4401d8af915ba13645608a81152e50b457e454383de3fa2270c503083655b48fd9662877b32cc2e293c32d8248a41c4819f2b065e4ca9d4321812e19e2134cbcd1575039e2c180e70a8609a453342d992ce1cac19042698b0209a407392a70aea499c16c96df08f20ef489c8375165e2eac5d4871b17222e143978b70877b2f545d542e796aa34f41888b7c85b3039c5d5858125fa0e0c1ba92f524ce15d4abd4269ada2039e13480e715ed09a62e282370b2e18d416c801a846f2eac073c2690b8a08dc1de82e70ce6135c27484e724a61af455e86ad0aea039c38d8b8d05821a3c2708ab1213a47e411395a889c30ec41d7835b06ea4d32073d25309c22b645638adf0d0e0b0432f8a9f12922a1c1c280e68d7b26fc8d895610ef519ce1738af88cbf0ce42fec2c126e10ef613485c5046e13a417384ff22fa15cc26189ad14c10b9e2e2823704d2138427f84e705ce1562134c5c5046e15d413483bd0b2e18d427084d724a62be455e8af50e36580c8b288fb0f6a498456743bd94ce2eb413485c5046e135c27384e90bfa23e41de807b06ce19ca2fecbad04d2171411b84e109ae139c2cb865f0bfa19ce5cf859110f9197e22083f907ae2ea4938907f203a3eec83690610ce61b7c0248037142640122fec3671c5513be1b28e2a84d309a411b85c509ce13a42ba89bf0ef218b427742e7829a0b9a134c5970c6a08dc2e284e109ce13a44df89e50ef255bc36f86db0dae308c46085730cee26b41c8970d13c609a2277c6370c26135c4f2970706ea0d6c57c8add15d613669ad88ff11f646f43da94551fa22c2a11bc581046e17142ba85fd09b21af45e78a2911d2424c47788f1114e46f484f8af914022e344218713171a28044218375179e12bc9298f790cbe1b443aa82a528860ebc20d84ee8e270dd48688a608d7b2f3c51488e9212623c445391bd11de015c84f8af914022e3442183752ed24c04a1e865f971a28043cf88431ef22af456f865f0e362a2226cc5fd0aea299c57c925315e6136447490930cb72afc3d88aa88c3f2ae45509577159517f611b85c509fe0b6432d82e685b3015c27f916f0ae64c0433486770cde12542fe82d90a5d135656a8dee85db1d3c02b877505da3042173ca5b0ae603bcb7c42378b02135411b8bcf0b8a15d430f8a2911e223bc47488a721262bec25786a105ce1b441528a6724a6288c45f8375075e288c45f84af0a8228cc56f843d17b61c6c7f88acd0c365f5435e972115dd187e5e784af15e6299c92984d911e223a4453909305ce184c3bc925f0a831a84ad9879f117e29441bc8aa70b222aaa26cc98914064ae41ad8aef2fbe240c96144d595f208de61685970c6a15d411b84d5174e1a84502861f14f61e7c5c88591173d13562e284d5174e48a492a857509b2296c07780ab0126) (q (ReplayFast.packedGroup 6 0x3cea361c44508964dd47fc46bd97de3b222cac0ef08ce23022c9d489172a1c44347883c82d3400c76481c51eda05f47f983a1072e3cec7fb8f6d01fe3fbc54187f510961fc43ed87ed0ff21fcc41f8f23011a400c2cb900502d216547fe85bb2002144cad18593200e11f4245842907070e0c7fd45958b2a0dec05a46b19e123db40ba83a11fe51aae117909a8d4b3a7473985a11d3119ee352861911ea5a7a2a1d41b235d14ce0e181c1010d139e2a9874f0d56483438385330ef2150c37484e709d226fa2a1c67b0aa61aac3bc822b0e9e48343838533067e039c8e985428cf7154c33d46ab8c5a1904473924e8cf716fca334675956e2c8c5808ae711d62c5a2fdca2d130229644fd8a4b11d627322a1c779074a171a237c06303590e0e8e7856c8087022402180d7006226940da42c986324304a64427f88564fec0434233854a0dd41ce838707120e541cc854705920e0c16682c1057e0aec13f874b148244d42fd846f0eea1de497a87190e5208cc339890b26ca2eac33f854306be51949018b3284672f2459b8b4d177e08cc1af868326ca4dba2fdc38905822e9c1ce8547019219cc13f839901921de43a592f506ea0e741c38389059244d452082a512162eac2fd85751c722e822fdc67f0a8625245974543964a1a9433d427f85820e0c1648389070e0dd42a1827f24b21af213fcb2f054a2e4433e86b1046607bc13f881f22ae25bcb6f8b9e8a870b241c48387165e08cc1c18547073a0a941ba92a721f22e943a386ab03de19d413f8613103e455c33985fb07be150cb1d89c48cfb4a9c5d246758d5607bc8ac4543ac32150c5d244e19d7e0c5c75444c592ea47f21c1c3830592151c1cc839507120e1c1ce84c50e96494489a8b650cea19f4a7e80c8898b151c1c4839d098a5b7c5af867301921b12262d6d10b2e4a9c1c4839d098a2c243618753284e3e1c27046c38b2e0e74584890b07322d9c9388b5d0b162d62262c6c300ae165c2af8389254e0e0c15294272cee465427f8c0f16ca13142ba86650d3a44dc8618b672eb6477a361c38707124a9c1c182c9073a1b0c36794272cee2d942ba8b670daf2d640b08b628d9f165c2af46c3a54e0a948418b090d861b161608b648d8712bc2ba8c0d29ca0d7cb54467d854a4bd43ba87790e32184c4858b5f1c72480c2ba835f26f21a945e8438385820e241c18a4116d10e0e1c48383239a2da21c1c2b707122d941c3839505920e0c33e86c307122da21c1c38316d21b0e8788b6087072da45b38b65164e186c2e48781054a08cc35286cf1192231444b893716ba49645ac88bd22c22d5a164c38907060b245aa467b8eea1de438c89b68ceb19cc2fcc55301910b2616082c90a8e0e641c4838707060e7415f82bb0bf2247c33945f985760afc520874b0cea11bc3ba87790e3217e469f467594821d2c5bd80c90eea1de438c85f98c260a946a18bf5056e1a949bc85751c7243ac48542c985820b241c48387070617e2339c0e70b8117e65be85f916f5133610f84cc8bf30a94594867f0bf22334b4f460596120ada128c25f04a10b261c182c90bf34a9c69e42c987120e1c1c18b2907120e0c5be839507120e0c1ba8b7f21e22ddcb5d82c116822dec19282c92b8d151e1c48383129a0e641ca8389070e0e742a3894b214217e43028361121918165078973046607bc3558605103e455c4b1895f21e257744ad45f99482258c1b08a7f06c20d7c3a582330ce61d1c0f786ab0c0a207c8ab85f90c261dcc02b89468ce74284499454787120e1c15286730a8e250a339c3891295151e850854712b9182645988d48c0b0eac1d88375246916fe02689da856f2e8415b8d3915da155677c801a86d30da4b4842b786860adc64985551baa33b42df8ddb0c0a29046ec87b111f61ed430496591ba255e492446098b7e376c2aa8dd519da0d0c3028a411bb20de43a181a115d916fe5d085551baa0adc64985bf196617a606492f48b7f16fc15b8c9307121eac6ec8ced0aaa37546eb8095263a36e460b8dd32af247b22dfc095056e324c02b8c208aab15546ed8ba10aaf32cc04a45558f360d0c30285550aae0adc6498057140e1d3c3b987750c8611bc2fe81bb1741155e15b833b1925155604a8ba0856f0b6c15b8ba08a2f1d3c60843218f02453a15bc01b15d906c627f9495213900fe5c3803f0b2e18d456841a781ce16fa01fcd8115a2155c6c5803f170e006c1b58d2306c2069c2aa8d8d07120c84a1596a323961e246c38d891b0a23c433f869f24321864453859f0d99069e56885571b162e1c00d836b1a460d846c0851706de06c4a1581a683630adc6c641a78362069a190c5571b161c6c3908d891b060c8497a455595a236045c3801b06d615522abcad12d76006c5c34555856e348a190c9f30bd203246c340cba56e0c8406542b799ae0adc3a18379059a29046c58ad106c200fc2a0d18f0d861bea03ac6b306e643c403a44ef89de36e453344ef95e22aa42778a7f21e61c0c86b44ef8a820b342778a4106ee15546f7837321ae5aec8788719153e2c54587844725d6229445682df248d15561bb81ef0d561d1c16685552c7a186445688b525d6429c3dd8837064a22241c496bb14b915562778af28a834b4455f4075a9ae1a2c1b99431058257dc4e1890100e913bea158a6689c70b041d444cda73e) (ReplayFast.packedGroup 6 0x277c784411f82263cec08f80ff1ed9047e0898f3b0102021407996131fae0c5c1148fc1039200c409e8207008a047c3f987ed103220fc75a8995065e09c478482db05be045c7f98f6d00460e5c0458ff7002a09f41da8ec90be23fea089c009009a053c0328f0902d23ff407992571eda064c0ca900501fa00147648113010e081c111841920061126ac292fb0ad110660a7806502d23ff4079800924ae06540c980051d9201348028f091eda03f40898087040e088c7ca9548844740147848f6d01fa044c20c808d1fee400422490032b22550c1114449a00210647b6808d1e1203f400485931cfe033c0a2811129321f7c20b87d5200e5324b098fd688333db4784800902ee268c2c9900282273c2420184270842106c8008ff91ff605141da848b0a220fac42e87e10222044c1fec2db0035088e0b38f6c82d30194784816907423fbc0a183971fee3db4019814f009a00241fe81c5032640140028ec91d06121c9b487d9107659248038419044608a47eb851b1f8110660439091213610ac3788ffb0a2240021fec0651e1205a41d08fef02863db42578033001201fc07280eb03761c947648edf1cfe268c9c78a6b14ca111422584c1097a3fe453889a509b61adcbba85e7094d05a6026806502d206540a78f09034a22ec7f78ff31eda04bc01580232f5e0b840ba8a5c82d301947848f6d1fe605d407e8ff7068a05a40c98ec91d0640140468487268a4da20b4cff31eda053c097810906a63fdc1a280651e1205d455f413784ca51dc96e8a1480cb040c9f14009801205a4800814900ca3e5a004c16900123cec0328f97028e05047f78f0902060bc40b480651f2e002479d81411e12040c09b813080cb06fc032912f02d204dc00481331e750bc6293852105e10e0e06891f323cd05a6032912f00123cec03281692002054c026813100523b3a0ded5e7016505a60b48f09037a002479d81bf25e107e6214961282d314e403285c102d20194801853900123cec02685972e52401c20b81f90a1252cc7b641f980ca400c0048f3b1eda05dcac880fd0fbe1fdca24819303f105a6032900302d256447b641bd80ca492a0b4c53900ca17047f781bd1cfe165c3f4888b0a9e401c3f2880f00123cec0a780eb02d210a4418961304523f5c7e082e326b907e6bc58ec8837b165c3f4888b0fca1f440048f3b02d206f403180d7019e15247cb8ec90a12064c4bf90050a223fea0dec06520060634a488f6c82d314e42de806580ca40042db85b51ffa002479d814d1e1205a476491050b2e3e5c06f8141035a20048f485b51ffa16dc7cb80091e76013422089710b02585c50641699f2e40147b6814102d62862032c0091e76013429c80e70b72401403285090a223feca3d80091e763db47fe8413200a3c240a280fd02d239fc5fb80051d923a0c24393690fb21f8c0fc811082d300cc0048f3b1eda40147fe814f20ba05cc0b481bd03260014764848726d253ec3ec8ff90f86081c20c416980124d2c79d406582d2002479d804d0a72039c2dc80651eda165c7fe84131e1203f4441416980123cec026853901ce16e47fe8413200a165c0b48bf7000a3b2474184871eda023438580b3088a1f64a89802327c607e678486b1006605147f781751fe60984bba87c282d3268c032c6c500130474032838300123ff42da90052002144c073804b0b7e00660cd8958801300240b4806507062344073400980323b240b480651f2e05648028f6d090e4ddc28485191ff652b44b0841d001200aca6c401982d201947cb80df0706165c02581f917de53c407180e726b211b40ac836b1ff240147b680190076548c4d3820711563fea00cc065070607e40b494f108da3fe401b804b01ce4d6402b94ad020a03e40ac80e31f2e04ec28485510a46048400c8ffb0fe2081c50841f980ca39fc68f80651f2e037c09d8597035a20048f481f92a1602847fc84452a1e3fec80289a71ed907e60458f6c82d33c2407d80651f2e037c2cb8f6d02d6529a032c59708b63ff47b680ff00ca16dc80290010a26104c50e406588b616f42248f0902aa400c7b680ff08b63ff42cb90050e3239fc07583fd1ff61074455857f00ca14240b481f929e105a67b6811d1d923a0c561863502d107e620e91251156023c7b8869b03f115fe7fe847d090e3b24a788bef2906065c11c85d3226e437caaf406581fe54d444888930fde21843ed812100ca017c9b484c91d921114a7843fd81fe101c24185192a6a224444987ef10c20b0c0908ec900be549ca7841f98772241ca87842300120ff49498be9212a18a4a6c8773124e07e44c54449a00604e47b680ff02ee04443f4888d08b63ff42cb9005274615fc28c844508923fec3a3d50f1ff1191e32388728e4b3b2426bc4872009116e2cb85bb200a400422d8ff9081e5a9c7b6445b8b72116c2b743838b82170c7b680ff1f2e1b3c8019005070639fc765808b23590e0ea368382852306740cd948305220a5c5ef43838b2e3e5c3678f6d084e401439284d70e8e269c1c147479f2e0344395d4f11d911c96935847d0e4a269c5618ffb09363b22392c0ff0276034476491271ff6146471e800f2cdd1c6682e817b011611343e580a08e2705ec04588b88df7167480246eb81f6544236fc0df01a23ff400b8ec88db7104480346cfa00605c47b646c5829a)))) (q (q (ReplayFast.packedGroup 6 0x51c02184ed066611f473f8d1f29f240141c187d70b4240044ef800e80873e5c0688147040e020403e80851ffa0a4402180ab07f2008c23e93690fb21f0c01981151e11010e7cb8e7f1a3e010a1fccffd1f2e051c04680ab004e0fe428484111e76149480290011612532c20cc8850a911046068814701fe4a8424987f127ee4eac9548ff28137077c764800500020544103807d010a00240898f3b027a03fc04d8e7f0156009c04883331ffa3a0c20883f90a1204843f8952f0e8d10467fe8e8302a2044c79d813d1d920c8c23e9521062e3c8c7eb83971c6e4482199d78914161264460409b82a2044c79d813d00fa00240008207010a00c4067809b1ffa13b423e950f29f23fe43ec811f0db61f0a04dc0cf013600c40a881131e7604f4000820705221ecc3ea84d71cbd0a46206874683bf00040a88323040e020400494f1273639fc7fe803120ba077c7cb8113032e3cec7fb8f23008a04f407f8a830fe61fc441f952f23520ccc7fc84130eb2599480041df800200249cd8ffd02a2081c040807d00de1044a788999028e00249cd8e7f20ba00c47fe93cb035a24b42258803036a59247fc84bf200e1b9431c8b04801f3c2407e93d6800302147fd800f1eda00047cb815102263cec07f81690fe21f6c0ef8e7f0522400ca788418852300244e085931d9253147fe41df9eda00c40a88ffb00023e5c0898f3b01fe05a43f8885f027a003c03e80850012077c031905d09da11f4802851907d63af41d983d71ff1077e024820700fa021400496512352401c2048405080e40047fc8ffd07ba18ec27a416982263cec09e8121007b146480240019ff601240a88207028e000473f89990062035c01e93e71ff900f6042806f00fa020410381511ff6003c7b680011cfe266406b80310092002427a900503be401c11486391f8200f4204840520020f747fc403d81ae00c40a38009036a46a42d087e5200200f40b441df82a2051c0248207081646aa000c00100fa0214004859325fe3ff404a85ab08b50006367900302a2051c7b6800f1ff601241038085001258bc5058ffd2f32101c06f8511036a1ffc3fb8000801f3fec0ef800f05223db2229c4671ff10a460898f970d9e05440a39003088a0c8c10382910df6044c7cb93cb035a39fc402886108a63fe42698ffd29c24012229c049006e10140da429182263e5c0688fa11d91003e0ef9003088a3fec0a88f3b027a114c7cb86cf1eda03fc802859d0a3238f49e589a7001e39fc06f966f1ffa11f4148445bab0a4002229c1df20060024aaa86970f221c1c85f44199d9202340a88f3b027a40140d18e3d02fa0f2e1cb8ff283bf3fec0248151040e077c73f803107963e5c0898f3b027a10647fe905d080e46a43d987f10faa3db4a6280ff1d922a0c0cb8ff6883305441e58f9702263cec09e81df1cfe00c42228ffb08c63fe420283b51eda03fc20c80cf1d92065c7fb8453150510662028049040e00248d487f1296e048480085092b090f2e0ef8e7f088a3fec0248151040e051c1e58ffd08c63fe4202899f1ed90f2e06b80311ff6012420383cb0d2610462d1900483bf11147fd815108d211b47fe8ff908223e5c0a380df03bd10467fd83b502a2044c79d813d0796077c80297971ed90f2e7fd84832009077e1038a3a82a3081c040807d010a3fbc85b8227045e3f5c7e09007039210647cb845b082205447fe81df1ff612f422284db08da3fe4bde83b50796215c427881910b64f84a5f827108fa520cbbc44db9f623ff406f8fc1006a3f5c023800920061b3cbcc81b5027605240a08f3b20023c2408185010e0a5ef4b0685ef0c1a384225ecffd045e10441138fc100fa021404090b71fae081c7b684bd01be00d402387b30faa531439541df9fde10647cb81511ffa037c117845b0822089c7e0803500fa021404090b71fae011c10384db0f7e202c0ef950f200e3f04ace8ff883bf3fbc20c8f9702a23ff426d82271f8200d4103822f08b6104403e8085010242dc7eb804701be46a44028511200e077c2368b3a8a23400c3678e3483bf3fbc117845b0822089c7e0803500fa021404090b71fae011c20c8f9702a23ff406f820709b61efc40581df05b6006c8d544db827605240a08f3b200253ac78441519fde08bc22d841108323e5c1138fc1006a01f40428081216e3f5c02382070012134c7fc97bd09b6282c9e48711088a11ac36495cb2006270c35c94831d920344288956d0bee0ecc28483cb02a2214480087bf0a4a04ec79d4511a00e3fec7d883b50c4622dc1e544db9fde08bc22d84d3044e021403e800908323e5c26d84f508d617b45ca86cf20065ef4802859d1605136e35b8b1a89a70024a868e330d6e1652208d00700121054208840b1ffa3fe47fd950d1c660ee4269445b9fde106468f90051fde10647cb8e7f01ae089c7e0803500fa021404090b71fae011c1179007040e116c80084db0822102c7fc8ffb077200241178227010202142b4876d2a79136e1038fef00fa021404090b71fae011c1138fc1006a10647cb8e7f01ae46ac7cb84bd8276050479d84a7829a3c2222dc149082e16840da443b8a26401220cc1131e76089c7e0807d010a020485b8fd7074243fc19b8ff30632006c54682e51e123db421d968e865f1fcc3f6883f0ff20cbc16d801b02cd088e06787c082d3) (ReplayFast.packedGroup 6 0x3cec07d8fef1fee2a0c3f9883f132a3f0473f81b51ffa09bc1298ec884df005c7cb81131e7603ec7f78ff715061fc43ed8089019e0b245d78fd704e24e7a129c001002e3e5c00483a102260e5c791918702ca400479d80c509364014297851316b906d600b8f970742044c1cb8f231fde3cec07d8ff715061fcc41f89951f821fb48f48165200216bc8038f6d0d864f920b2c0171f2e044c79d8001001205740b28fef24ae07148c38ffd01ca03ac7648e7f13be3c2407d81b503163fcc1cb8ff715061fc43ed84d729f106d600080171f2e00248c3815d0ad206d448c9354836b005c7cb81131e7605740008009230e15a40e280eb1cfe039476492571ffa05947f78ff304ca0b84a1d92231cfa3f5c4f18a7082cb002400080171f2e0594784815d02263cec0e2918708ea43fc1cd83a1019a039473f8ff31d92062c04482650ad20b2419d8a411fae11dc7274165a7c62fcc2e84017802e3db2093c08b0ff5005e000801701ae03440934017802e40040b281590002299c92a816f06de3fca0b2d1331e11049e35e8e7e823f4fac9b4403d8fea1fac44587ff08de152200bc00902d24012000cf6d024e3b2408f8ffd001e3e5c01e8e7f01ae005c8f48001200206d479d813b001203fc0b687cd088a4e6c7fd91ef296d047e0009001036a3cec7b6809b200900f601e81271d9253c408f87f511160004800800f1f2e06d479d813b1eda0f1c7fe84d308d23fe4801840f0b4e152208fc1b51e76003c7cb92331ed900f60da8f3b000210ec80040178fda000480081b51e76003c7cb8f6d0c164012000c00f1f2e00f49d8803d024e3b24000801702b2057c7f78f09024e3b240078f9700123db488290050b3a400c08f939b088a11a473f80d70f9a47a40b2411f836a3cec0078f971ff6146446a8bc30fda0b8417191e91fe6047c7e0403d836a3cec0938ec9000200241298ffd002e05640af8f091fde09bc01c949b1fee0c5c7eb82930522235401e8ffa852303a49cd848909361a341fd426f9e12003c7cb87ed0fc24f547b64253a00a06d479d82531e1200cc0078f9701be04ec02280091eda441413789a72402200c7fd8509083a01cc7f796491dfe401c8858fd684a740147b68159001e3e5c0da8f3b027600241298e7f22aa4f2c284844b267e3fe2129c1b51e76049c764800f1f2e000407186d51156108c7fd8ff90a3255042559232836b129c802800f1f2e002412981b5001e3e5c00081530dbd094e1298f6d001e3e5c0b5979084a7003c7cb8f6d10021f849ea4127824e3db20efd1ef11a906d680081698b420ada093c0ad001e066c0a6812682cb2004bc84127801e3e5c784910501a25e44784800f220a03f404691ac823f0984a378e7e80870c5c09d936c801f40140898f3b00020024007900102ba3db407f80431d92012c0728017032e22ac0438ffd1fee3fec21185191ff2550443187f5150623540938fef1e120c649f18e491fae00a45f9810528fa1d542af4043801e40040898f3b0012010c28485191ff61074b704043815a003c8008043084e108c20e838e808700047808113015a068c79d8f6d01fe01447fd848b00861fc40b4839b1fdd010e3ed885f29f2531475e8e7f1ffa134c7fc400f82263cec289813f000200247b680ff00f21fb43fa87f9111606dc04d8ffd01e6010c1cd800f1fee068c1d085991fe6400c1a28165291639fa021cfef0012044c79d8f6d01363ff40798513036e03fc03c87f511161fc442f813f0a72000400780430b323fcc1d49003032e3b2408f842108363fe47fd815189163af208fc009010e164c2df892b02f239fa04dc5130b3e5c4a021c1131e76144c0db8f6d01fe01e43fa888b027e000400481bb072e003c7fb96270b3e16bc7fe8429200d003e29c80950a9216fc201808680033db400781510012010c04d8f9702263cec09e80ff023e025428481210fea222c00090012e2615247fe840f08a5000604d8f9702263cec07f8151027a002408f80950a1204843f687e10086077c000411f81363e5c0898f3b01fe054409e8043001e000408f850902421fb43f09005036a40040efc52303be0e5c7f989cf12c23c220efc1510646081c1d4826112c20f6a08fc043001e047c8009005036b16642cf900308d23ff208fc0092b09026e021800f023e11a480186fb0086003c08f84671ff200dc23486cf01363b24068800502a2051c0008207001202540da8509081e480480085251e75047e9d8800f001250d404a409b82a2051c0d28043001e00041918207001202047fe811f0136520c25082530761047e06f800908c2117c80186cf1ff216a401b840d125a06d204dc15106462f8c14b83ae8103023c22e848917fe17c2021c00f088a054473f80431f2e347c0a395890f99010e0218e7f0116054419182070226065c79d8ff71e4604f407f832f1505010e73f808b0062003c222800102a2081c0028ec9019e010c7cb81131e7604f407f808127b61f0c3f887cf150602847fb8179079502060898f3b027a033c040807d010a026c7fe8415200e584c7eb831709ae548204dc00901363fe4231890720064a24aaa409b823e1b6a021cec9000a39fc007844500020544103807d010a00240a389dd2796267c23e84b51ffa0d2c34689c3286a0ffa007c00102a201f4042800903be0014764809b1f2e)) (q (ReplayFast.packedGroup 6 0x3f7a00cc019144909de180895280df0dbc00d4019a8d601bc02080190b2e509c028804b247a44e413b837524a21ad401082ed12be253415c85470e36250ca07872f129d01be00c9139233a1c3492886b5214201bc03885470da616e42b64277871a00ea00cc06d00d60064a1581c4803345442df925121420144025804d0336006415b895d12be14f4b02889512a10086010827712c615540204277865e29040288e2304ee0104035804b0582258ca15801b090a06fc37785fb0697562c613432f8042258ca15832f14b10086a6b801d004201bc86b943106e60b04a4f975329121b1a199c6a10b0d0cbe4e689e903ba295200cc04b009a006218dc051009a0bc683f88f720d90bb6025804d03362542153c4f10f3d09de11c82b30d7227aa12ec04f009a3d247ef83172015090e028804d20d5044e7f6813d02250106020893b048613bc5208a98848701049a9893a80832434874892104ba24f40208935009e012c026819b28e206fc1ce8385125e000453f891d00b20a9c79c88e504ee3fac2c78ac28083097449e8905009e0104025804d0d920bc4497890d048624cc39f86a705da51c41ba839b073a0e144218869000229fc48e805911fe3ce497681ef01a646f4b0f948d1fb50c06025957c85e324340df82ed809655f4486424384ba24f4028804f2dde388c35986110c262a6449c8a090e1e1c6c48e892b233e23641219093230229fa12ec25d0712243212ec25d227224d215cc6b52142012c03782b9070e49ea12ec04f04ba0a04488425d84ba24e485089330c3201bc36480710c9a013c48e81ef1fd9097636490a1126601ac027807105da24bc87a891d14fe07bc12e89210dba1b0449184f3096e3f9a12ed0a1126643d453f891d03de0bb4036806b009e0ddc4b68fe1122a0e2411992f5038a13ec12e42ed85da24842fc874b00da01ac037807121ea4bcc48e8a7f12da244a176cea112190ba63b2848085bb1a8c17442c98c321ce443a8650852f221c6654293a3721e22148c057238e204211dc69b047619e211fc3612372502a082c057047e10fc08297ae84f71a8c21784b3092109be34386ad0efa15dc2c7926311e223a4432886b212643644ea91850f3e5c8c13d86f51179096e54f801b169d095621e95e50d6e304c917425388da298a105c91905d90826262852725b106d61b282cf2f99060e169830682ff05c4900416582060bc4098405982ca05fc76980591d6606044688ea280b30164766804f1d7e013475483a50736000476b8299137625a20bfc16500b23b341d0817f1d65059602c8ecd02ca3b4c1d0820b1d650596036806f00d6059400e80ab0d36016476680511db6013c75f804d1d52007c010835b0306045c48a8ea305ca0b7475b88b11eba24ec1af89210862247494d831912663b5c2fa92eb06fe29fa0c1c0591d9a013c75f804d1d520b6c48e83191dae0e641cd80011d66037446886eb1d4505fe0278ebf02ca016476682611d6e08240268ea9003e53447518139006601b4038806b04b6000400e80ab088a014476d8005034a03740c18ee108d2545c76e8e8f1db23b8c95784070d2626a4ae7416582ca3acc72380591d9a013c75f804d1d5201b400f81b5022e3a8c0bf891504163b4c1728eb7116243c449d835f124250fc48e839906323b5a105c0591d9a013c75f804d1d520e4c1cf8ed7136600020dace4702ca274c75980591d9a013475482db036a0bd475180fb02fe54420dac0591d9a0cec16d804d1d520594759813b1c8e274c0278ebf1da6061448e893906320c6c76b83990002082c13281d703d20be44988ea314864e7441241659c8e0164766801f02ca3a8c93b82f905ea0e94132416580b23b3402783a1074a0e6c76980010532062c4dd891080b301644688ea3009a3aa40da804f09c242ec09e8ebf041a537a02cc06d003e0b6c0b28eb704a6098476982e100b1094e16d802102ca3adc0da804f009a138475f820d1d5204f40288edb000a391c01882531d4642ec17087f11da6095400080d9110259442028ee52afe3b620b2c2db02c9094e16d96c8836b013475480511db61464771416580da007c1804113841a0c5c9364017812a41e2004c5090abd000600b8f9702263cec0b29001027e01140008009036a3c240aa90792d2a495c73f80cd01ca3ff40188ec90826094c7f983a1072e3fbc7fb8f2304de045c7b6802b01f2423476a85af08fa5de43f890072b2621a49ed426f85b60bfc4674253802e3e5c0048001036a3c2483c8e7f04a605e47b64253801200040da8f0914d6005c7cb800900025a540728ec902aa495c7fe90791cfe044c79d84b11ed906d600b8f97001200040b2900102263cec0da8ff304a639fc0c58a6b04ca09bc1708fef2d8643fc1cd80cd01ca3b2404482c91fae072c31e426f821a29745e197df0a7a29ca129c1b51fe6000400b8f9700124b540b281131e7603ac23a8fef0752094c18b8fd7023609bc0fe877906fe0e1c148426f8002005c7cb800908ea3fbc0da8ff305c20434149830304de2972149c001002e3e5c00484751fde044c79d8165036a3fcc12983171fae0ea42f1939f0c020dfc1c3877505232984137c1751ed9094e07d8ed50a3a1fb20dac0171f2e044c79d80fb07420e5c7f78ff71e462a0c3f9883f132a3f0413080171f2e0e841cb81131e46) (q (ReplayFast.packedGroup 6 0x163c2bb84a28783003c57c40ad801e02b457c42a7837e09ce2568476815b1dfc533857f15ba10bc351854f088a2bdc22a88ff10d6229c0568aeb0b220a9c8a383cd056e2bc453f90e10dfa0f0457740ad8d021a8c47f88a70da20a945ee861311f61ed44358929124a1dfc217844507c2163c15b924f07be543c2478695015a2bbc95c86fd2e6e15d41398af106fe090453f4455a1d2196a1f0c509085e1a8c47f909310d6147c24682b707be493a1e0d3a90c520cec1e043cd95ba10bc351854f11fe21ac453848d17ba0f7c30985cf2c0d0a9e34085910e820ccc8b288ff114e2f7410c842f0d4621ac24880d3091a0f84024886508aa23ec3da8577054e489451c853f0799003e2bf800f088a162425f8a66801f15fc57b84eb0b0e2bd42fc926925fa19bc2e0800f0ad513ae22286c909d6243c57645878a9e1a0493392a714fe2bc433d8aa88aff13bc228ca4115ea50cc1b98add085e1a8c2a78aed0afe1e642ba845111fe5d7457c457f95da2b745778a7d15f25d94462457d89d62e0c28e4571837e299a2a7c4b315b9153607f854c8a93141c0104547837e12fc2e045338702299a082d4170209147e2bb84a309821a043508899118a16b42d886d10d9a105c0a480dd04324cca28ec5b901cd146e9ac947f0b89144600d8af28a0342047ad8513210d13c638d853d09e10b9e1738b7a89e3162c92644e58af64ab2271c32f1a79137641c8a7e89b706fc8524087814e021a26bd75f056d134e8a184292bf1131651f8aee893b03a4611429b836a35fc14d803f19662e1214dc29b17090ef605b85c68537073c0da8d7f0a120324364829b036a35fcb608d67039e1b2415b84eb096e162c83b429b837e0ef20dac1b5180612746bd84d322560a6a24eca411afa127426b84d3260613945c2449d970a13145208d7d036a300c0e7912b1a421274b6588e921261ec466a449d836a300c5208d7d0e4259646ba43c18e521d3494893a9241a17ac94d833d2a1e3a420dac4d309b614046bd81cf09e235f433f84e30c2609c40da8d2109ba1bb20dac0570e9a0cec3bb82cf036a295c9cf89270c1e12741e04501839e138c309861b1aea221c26944f189a6138c0e78a411af6186c8668d7489c733542718d2106f609c40e7874303ba35ec5208d7d03422b3a271c36b039e31bc66a8a49230235ec47d8a410f6a35f44178ace89b713c46be84db18de138c1b18ace89c713c46be84db18de1c8c6bb81cf0cfe1cfc350929906fa335226dc4db06d6348226dc1cf09e235f433f8d7712d631bc26d86130c2a138a26dc4db1aed13c66bb81cf148235ec30c84dba5da33520e7cd79039e535c26941cf89e214446bf85011806073c26d8d77170a33540f7837d1fc243dc96b882089e314446bf84f11af62e141c0829a8a2335e435a90991709140628092671afd140666a84f11af60774690912b09a513c65c28d79039e139c272c5970c6a2b3a0e7cb8509ca35e40e78d211afa134c567858906c2553c1b7903e89cb35ec6bc8b85285635fc874829a89c7221c6ba44db89a6136c6bc44dd86c22b3a26dc9fd1af6136c6bf836b0535136e3a892111709135eaa78ace858f0fec37485c7058e0b1402844d3959e006c5c244c580362b3a25fc1bf1966032407344bd8d6e198a1ead3c507a912d627f912f0ae616d43d144b1a1d2299a256c4ad15f232cc53344ad8aa6299c8748ae0894f054c1e544998d5e5d82249c2330dcd0a461489267165d0a461b992d116e25aec5a382cb175243c45d1861b21ae1c0c3d6837516b60c94975867c801b00341484105801a04120f3c00d03cd09fe006827e88ef0034339446f801a14ca0d3c00d034d06c600681b08673003419c40f7801a03da11bc00d046d02de00680b681cf0034073409d801a0272220c00d08810926006824888c30034bfb445f801a260a22dc00d1369114e006851e887f003478041cf801a073a155c00d055510ee00684e4886700342b84431801a5eba208c00d1871103600693ce87f70034a3343f9801a53521edc00d2c390f2e0068ef2878f0034a8f438f801a28821c1c00d242d0dfe0068ece86cb00348ff432f801a36ca18dc00d1c550c06006904085db00348ea42b9801a1372147c00d22dd09de00691d284bb0034a5e4243801a43b2043c00d22e101c6006916c80db0034848406b801a448a02cc00d222d0146006891e809f0034886404d801a230a025c00d220d010600690c6805f00348454021801a00ba00fc00d010d00764df800d8096014400684a51d1e27da006c00d12a50066a22828e801b51c400c800d00a200740258071003e3dd4ac08433073a0e5c256962f291251da00fc0190082014402685970b7614bc31a89528033010400c801b12a50066036801f06de045402088dd1cde11a4a43400f873655ba006c019001a003c0348021008215f44f84019801a003c020859709ce18d413b80190b7616e412189588033003413b8051009648f474781bf12a1003e0078019009e0144006804b247a590413b895912a20c6ca718e8e809f003413b800f00a2012c026852f247a16ec7478950801f00340df8276801b0104036806b04ee071400d836f00da01ac13b81c5001a0e6ca38400d804201b4020806b04ee0714027804b009a138c1ba839d0702016400789d906c209749a48f49001a) (ReplayFast.packedGroup 6 0x6a058c0d705523a1a033c21b009202c40098fa500ce42144318ff307e203d4a9f85f51fbd047e059815300263e94821810f0b4640dc213859d207e148410487270a1d043e05982b6806b00cc01a82f31e2d043600983d68167004c7d2810d1e2e050405985c50a4a40cc81b85970a120f5c20380b100263e9482183c7240e1ffc222885b2a72541c81683b32c2d043605980130b8a149c4b040b3802611dc0098fa500ca165c2da903f0026043428480d5016504360b88fa481ab054c0098fa5028e050480581651e2d019606e80d701a201947f98e871da613440e440b38162004c7d29043100e06b2058c0b10b2e004c7d2814d1e2e11f47bb807b01fa02cc03294a68167004c058847d208640dc2e28483095502c605880b3012a02c40098fa52086168c2d090372076109c05ac1530ac102ce0a6801300f6299a058c0131f4a410c0588169207502c6058847d208614948198483091640dc7698427018902c623e80131f4a410c09582b70b4616742d09037207e40ec2138521095a15a47698eab28a6143a032c0dd01ae03447f98e871da653c4a41845d08d60a12009c065016640dc82180132076167c15b80b3206e410c05a8ed3090e004c05885bc816b043478b8bf7021d02c6009903b1e2e051401980b3206e410c2cf80b10a12001476980d5023e3a1c0b980b5074a09448058665069a476410d820d088a41147ef8bfb2a2502d6815903b1e2e0514209859f000209e420c80b482e7004c81d8f17028a00cc05990370826410c2cf80b10a120e6c1ce900b0002085c3e2411f821a3c5c0b98f76821f3bbc7bb410d8ae2004c81d80b3206e410c2cf8aec816702c4009903b023e3ddc08680b3032604b476993e3011a3c5c0a280fd021e006c9968ae48167047c05941bd893640ca097c5931ddd047e2dc810da25e02c6058934a8167053c92b40b19eee004c81d904303260654769808d28f63c5c05980b1021a40dc08f8eef003611a402b90b30b11047e78b80fd20760514046810faa8a0442086c59f012902c681d8f771da6023405985b9016102ce7bb8f1701fa40fc1dd95452b2102c62cb8f771e2e03f481d81451da640dc06a848726d21f643f180b100360442058c2db25d200ec0874013802606fc96c80130b6e44ba009c14f037a0b0c009812d24ad004e161842710623ddc0de85270a4a14240a79043025e064c0ca8ed3205612b400993e31e2d004e769808d01e6109c819810d0166000413c80d30162004c3ec840b0fc6411422d827f0452402c00d94b51f9102ce819822b071e3abca9f804f28ea402c8228fdf24820c4c629401380663b4c0468207009202cc08f87d900261f0c0a1900b045e08ac1109045061e206c7ef42c39eee06f429290330a12410c81b8407090610940c9812d1da60354a629785023e0b0c3eb902d0766224c8f49535207e4f8c2368f171d0e4e94b0b4425a08606f42929033206e120c20380490a42149c284814f23fa4bc401581091e2e00cc212839d00020384258902d1d7a218c1cd900b03d6050c03344b18846582c40a8568884b410c8199037090640aca26835309fa12c421284a4896348745ce837916dd06f60a78131037a4b62212c0e52bd906f67bb84251d0e022c0818f171dde03e482181931da6033c0de44ada08611f424584ab9ae640ca0decaed15d6162c0de4425821603e40118f77208648540c98ed3011a10940b387fd0fb615b4a448aed15d640dc2c580d526d1109608581030776306c2b941eba016083410b821b04260f747ef8ff3208a3f240f5902c87d73fcc12b8fc887bb402c10984251f910bce7e482f321cd0f5e0a6807a8567118c1ee90f10b110ab607984f529e23a1c24d90332086146402280ff02421fc4159900b08fa126c81990430a3203fc09087f110be3af481687f310561b24a7882ad0ed6411420583eb07660f5a156ce870002036410b82ac8567116c02690450002086483141c981c6095c127825f1f92125ca4185e504e20acc14490452436449c7ef902d20660724ace880927c10aa606f80dd01a240dc7f98ed329e21a6c22e824f092e0a14a41428783964e7c143827105520002212d00b041a085c10d8fdf1fe64114212802b274d05c60b88f7687af10841eb444f94d257c2169c2d306090f3e204840f20660ee481641eb879e07ac1d2900a879f0e3c81d80f1044a05540818de304863d247bb944b206640dc14485152f0a3b4a0f5c38f2076052c191840f01f2008c01581cb0bfe089478b843103d6095c60a85d71d0e12ac81b83cf088a113c3b585b9207d0f3e1e7885310b21f3c3f4966702223b4c00d91b489573a1c78b844b1eee358c9ca43c9876a10141e444a38d924ed2027c225009d124623394f0891f109c2dd96e0891b1d343aa856488db11b424643f7a96e12ac1fb448d81d616dc2c48a4125fe157a232d1c30ac10fde28a83ee81df03bc00f41d18772547423294db0c06074424a867887c308b403643c781be4f02135c21f009d0736211838f2afe08a401681cd078e09aca66411f8916047a1e6cd0b06c233221e0ccb30192151a056c57f001e0f0459180ad09625b721e0cadd0a9e1a041e083e1079a23fc47d88a70f6a0fdc5ee861315de221c54a940509622afa1e6c3cd056e459453382a715d511560df80e7225d0f860568af4879b))))) (q (q (q (ReplayFast.packedGroup 6 0xd601b8427006a3e940ae80f30892007a01ac427006a02c47bb80131e9200dc2c98e870116005c78b813925021424872855f22620284222858928a65eea01bc427006a40fc01b8fa515da16748214037884e05740798569003a402c01b842701e6057400f903f006a004c7a480171e2e03ec2b48759216a00e47ef9223062e4904a818229208900e6b098a35036500de0ae8427006a3ddc0098f49002e3c5c09c8569006e40ac0cb8ed31c4a142424740378eb2109c079815d003e007410380131e92005c78b8139201600e418a94fe806b3ddc00b8f17025e0eea015c0131e92005c9c98f16802f3ddc00ac0131e9203fc0158017206e00d400a848f00263d24059903a802b005481d802b002e40dc01a848e802b1fc442f87ed0ff21fcc41f80131e9203fc0158017206e03cc01a81550a7204fc00a8ed3006e016c81f85b900be1be40cb809520562bac00d82db00da007c10383372962402a036c0570056065c815853900261be4821902d002e40dc01a8f490852106c82290330b5e0fdc0368ebd201617cc7ef847d0b1e0be41028fc90bde4f0c2ec405b8fda1fe40098f49027e00547698037205a103c02d80131e92165cb53904280b721443fc8017206e016c74394f1010211141e4903280b7004c7a480ff0116016a01bc0131e9203fc00b903709223a1c0458037207e016e0bd8166806f005c81b8421005603cc0098f490b72118c15684ec802b004c7a480ff0056005c81b80f302aa023401b805b019e034c7438ff304860054816842108ce549400f850d004e221c1ec4015802e40dc0158155048641143f9883f0fda004c7a480151fbe01b4819841b009a402c18b95a280db17d41fb40158056005c81b80f302aa004c7a480452a7e087c20d9033076a0fdc00a85f3038e07fc145828317be25e201bc08d00263d2409f87f10fb61fb407f802b002e40dc0798155008a5284138806d1fe6090c82293391f92089400f8421083640b48198037076a0fdc10780150be63f7c0e381fe80db004c7a4813f0fb600ac00b903701e6055402295b91fbe07e4822841704324ce4a5293db1f9240b4b7a8e86802f00ac00b8f77019a0394769806d2076004c7a480ff20861be424394e900f101b6015801701d63a1c0728ed300fe3ddc821848726c603e481f4017806a00ac00b806d27c616dc083932f0abd01b600b863f0ad9005e81d841300263d24022806d027e005c74385df0fd63ddc07f80b2802f01b401580172076004c7a4813f1eee03fc129902d01063b4c30e87f101671be403c4083a07600d4015801317de065c9ab90430df22bac2cf803a80db005c81d802b02aa081c030806d1d0e094c8168083088a02cc822909b2066181c821408394c600aa036c2070056055406d8445089640b404183dd00da0be426c904481b7018481d841300263d247bb80ff01b6043c26786f90c8d043e086903a81b740ec06d810d8b3e410a06dc0612076104c0098f491eee03fc015815520861be42a680790c421fc49f1904510c207ac35594e12065005e00b903b08263a1c06d903f089a12bc3b08f7702f654243e98877099211f40098f490f9e1fbc07f8035296e40cc94984730535005e2578761006a00ac00b8a6327c6041c916405f8b72495a01ac035205a017c81d840f00263d247bb90432d4e142402f903b00263d247bb80ff208601e43f8852f006a40b4207813f0056055402285970b32167c81f903724ae106c21f8593040e3a1c44093db1fe63b4c025848880bf00d481685090056004c7a4805f083a109c2a89033206e410caa08483109a2244a9a903f27c64d64083850f01ab51e498c405f92c200ac07c903f006a40b4284815500263d242918465208640cc2dd83b5206e28dc241884d112254d201ac5090056004c7a480d508463ddc07f80f9207e00d42cb85bb206e410c08685232066120ca9a8891112621343f788612a6e04841d9805f2c2e1114a70410d92c2035201ac02b01aa108c0aa803481f305542db803481ab004c7a4903b208614bc1dc80d5294640dc04d8f7681ab0354009903b0a1200ac7a4903f01f23a1c3898f7681f312a43ca954920f10356009852f077200ac06a8e8704a620342de40d58b2e004c254852f2076142401581551e92543c7bb844501fe01e43f888610e2640fc2dc903705f6104c06d84c90eaa50ba05ac7b30fd601e2059c219042a0faa015cfa5208600ac2cb85a30b4240dc81d842713bd00d6232896080570adc01a815900263d247d2904300ca02cc284811512c200ac07c8f770a464a840bf920120661fc481f829d10be16d4a499037205a120ca9c40b39f4a019401a904302b2004c7a48fa5022a2584015802301f23ddc0599033134e14640b8829d254240fca4487f1292640dc42f9541205902ce20e848d2d0100d623b82b68027019c01a80131f4a0434a3d8f172caa3dda033c0131f4a410c2d0903b0b4640dc21380350b2e02d2032c0df00ca40da01ad04300263e9401a903b0b42043a01ac525206614842938153016614240098fa5208600d406a810f0b46167481b903f084e15a408f80b100ce1014159902c80cf1d64024815300263e9403390450ede090c8058001042e42141fe856280cf109c024815300263e94033900b02ca117c78b807b0002086475840678c260c8c033877300ae) (ReplayFast.packedGroup 6 0xe8c1d2839d08de50c402a85510796108c20e934b00e6020c12392bf0e2a0b5c17640838382013492a82af037e0e8c1d2839d017e005c825900d1e3a41347a59055208e19b407d818f130d01ce8e592cd019243dc5b297ed07e50156007839d236e070400782af2862013492a81bf07460e7402a824701990156237800f0b7a106c21081c1055e01cc02681bf073a5dec04191290a064c8438180550115020e1ce81bf0582003ca18934b010501ce1c782430b79003e1ce85b7001e01c403980b32272022a059c07300e2003c2db839d01664f7c5cd808a816701cc038800f0b6e013415781bf07460e748cc808b29ce472c88990f700265fb45338839177a09b2045c1c1009a495415781bf07460e941ce80bf018a03a412d407384b2089403881c1009a495415781bf07460e74045944d00e64b140148f5d04ae02e45334073873a5134157939f0b6e12a486b807281170e8c8cc81bf26960abc9cf839d011601ce038800f0b6e013415781bf07460e941ce807280e301c41ce9320801f0e74865822d055e03c4007839d2396070484d83e10b6e16e40df83a5021d003e078822d0382426c1f085b70b720abc0df83a3074a0e7400780b3269644a41a9810f817e04368069051208e412c826814b076a14a482b405b80b640a2059c00f055e43dc1d1839d058219148788083a1960abc0df83a5073a02ca036c06d1e95003e15790f701e208b40e0909b07c216dc2dc8575009a49540df859707460e941ce94e7289a4b34b5e91390f5a1ebc889934b0c8a1c0c34e8ea52582095c728847b021a5fb4041800f053504361f982d916ca373467e8d010976337a07cce8f2f3501ce0098a670a6201cc074d00d20a21d6c82c40cd8026033453340db818a096a067c35305ae4b12066c531017503161f68fc681773dec0ba8f1c8173028400940b59d1a062c78e40a18a625042026d6bb058202841ce92b5074a0e8c0df8081055e07042cb80f1054a02d43ac804d022a0b4c112846f00a2100c3bc8613048616f42ba80b914ee187c03c886d17a61cc205ccf4b1ef6415c2a69050816b020426680b3817e299c5d68bab108201dc0d08f4b1fc25f445aa40b180ae2fac23040a1873a022e3d681f30f5d020e5d58b9f05b20d841734081a5e2060c96240798c3e1cc4a69836116a901ce0328b450f2501b618b8fe080cb34641b08cce80c702b4134405ba04e40947879023204205141da8528809f0e8c00b404dafbe52ec9fd8050800f186c35086830e6e4ae42ed920523be02ec47888ef11d2103c10888a7112e424c5ee871d108603840a582df000e0df49a84015802a00deaa394f0802b3e2414680152fce065c01b4015afce0a3474d8179002a013416d82f512f60e8c4de404d803600da01cc56d0e1a2faa01bc0e52c5e27d4aac402b892e520a00bc02b002602c47d24013805600e476980d31fe6033c743803700263d2400b8f170df2095c1d292410c1100e60158063006e40ec0098f49002e3c5c07d803929e23ddc82186f900f21fb43f09591207e11a481b859f2be900e601b80131e92005c78b81391d0e1be47bb8eef024d00ae01b903b005600e4086903680730134769802b0b2e00dc81d80131e92005c78b80fb0272013c02d903320861be42d0859900f23e9481f87ed0fe21fd407988330fc2222c9c986091d0e00e42a582db27b60cac00d96c32015016e0268ed3006e40ec0098f49002e3c5c20486572085013e0268ed3006e40ec0098f49002e3c5c23e804f00b64c1c819405b88fa0134769802b0b2e00dc81d80131e92005c78b80fb0836410c37c859900f240fc3f887db29f2164c743404f805600dc81d80171e2e004c0278f48809b00ac2cb80372076410c2cf903700b601342018409037a0312026c037207600ac821859f206e016c07485a11f4a004c37c8f49002e3c5c07d813900660114032847d093640cc0368ebd205a013405a406d806e004c37c903b1e92005c78b80fb10c61fd403c4065802e3c5c0098f49270a3ddc777939280b700dc81d80130df23d2400b8f1701f604e403c87ed0fc256d41fe8110809b1084026403980263d2400b8f1701f604e401c8110809f14ec01c9392809b081c1ee815b003d00ae01b80130df200ac01b903b00263d2400b8f1701f6287401cc0372076004c7a480171e2e03ec09c8413081e105c20483cf206e40b4822903300f6116c805803902461fb43f0804d248244b2026d4cd2f2a118c05c403980263d2418b81d11fbd00ae015803700261be201bc0131e92005c78b80fb006a165c01b8fa500ca529c01b801700f500de01a81bf14ce00d42db8017077500d601a80131e92005c78b803708461074819803911aa14648214039a05a40dc0098f490fe2217caa09042806f00d481b80131e92005c78b80fb027200dc0ae96e10ad214243ac81210fe61fc441f804d201600e41988fdf04d6000410b8334809b004c7a480171e2e04e40198045009a1dbc000904501c21054bdf403985b6004c7a480171e2e04e4019804520164904027800101c2085c8d4952f082a40b40e69044806f3ddc7d280171e2e05ac01a903701be004c7a480fb027200dc2848e45024100de7d280171e2e05ac01a903701be004c7a480731da2004c7a48fa5002e3c5c0b5903701be402cbce902b062e3f7c4f382872481)) (q (ReplayFast.packedGroup 6 0x4560b18df8822308cc89c410f854e4a12086cbb3179504261348ada81f70dcc00b40f19d260a6a070c2c107f615d42e085c309d20382074c3fb09ce0cfc19e80e904ee5c02074c33f04ee0b1a070c55d07065c24025855b0ad6007451a404b9482012c2db809d15ed012e2ad855d0096139c57f85b724a216d437495151ca60ebc1d883670721036e07080d91d2d033e1bc82cd0e861502061cc0914fd02e619d82c106de0ec402783fb24a209c405c8391171e0b3c0aa835724ae19aa05cc36f06760b041d883f920e102d628283c2809303ec8eb40478092011c7f240b38e12516a045c1b923d5020e38493b680ff1e047384079800e1e9a039d6bb0d8d01c6b608b5a80db1ad48a1406580fe264202ec5b50a39013e1d480070755013637f82d48067051c414401389c23b32007d38b0aee06d2003c39d000e472c1d18013009e003c1d282a500665b04a2692cd012a013400d805701060b04b5d806500da345402e8d131a0633a41f482c880db0d842bd8d3d198605846664033800e0e8c1ce92cd01e2003cb4a800707460e941ce803309960c1a019c0070746004c027806d0065001e003804d809e2aa2019cb69167e0d7c5aa4007800e0e8c009804f001e03c41d2839d2d2a00cc02682af00f202d4b2b8070809b00cc00380f1001e5a541d18013009e0e941ce8b75055e01c40268d1d06c63162038d00d1e3a0b8459f404d809a5722019c39d21a60e8c00380f1001e5a54009839d055e02fc05d400780e2006c01996bb000d00ce1ce92b4800f01c400d82db036e00cc1d18013009e003c1d2839d079a0abc15d82c100b21334201807306c2001c66940739396271c68a91e1201a3d2c7f0813d041a1f04263904d04860f2c03980e900c9001e0098057054a0d842bd8bf5199a1abc003806501160c1498481d719964814390861328c255743b94007935e26ac8ef80070c260a5a038c1b700660e8c009804f001e0e941ce8aed1572246c48b8071156e43a455180cd06be0abc15d82c100b20a8c2668ab3080640347a58fe1027a08343e084c7209a090c1e5807301d22ad2038c39d21a6013c55c8071055e0a8a038c04f14822ad41d190f1155e0a94a0482c1156500ce15780b30746004c0618071009e0e9401980cd051e0c12019c14d0172089421f84030166064c1d18013018601c40278033019b2a8c546835f156d00ce12b804f07460e941ce82db03c25cecbbd80051e3a40347f08e8d1dae00cc0a1820d0445030e1d1839d26ae0abc05982c107462904878804f054a2ae45578ab515660a8ca0440b9829e003c98d40b381e2003c0a781c500360e8c1d2814d08c102065fa836106d9016eb299056809f02040278155074a0e74873811700aa00a402d4081816603c4007804f02aa07141d183a5073a552408a814d010200a416980550b125decb5a90fa8167013cb5d947e8103415444f901a80e7090c1e5877880ab228c3c9404f80aa0e8c1d2801300e6013c04081751ed60c4c7b74081873a0e8c9ab8073055e29fc1bb8abe809f01cc1d1804f073a4f1c04080b906a2030c1578a7f178202ca05cc1d300b502061d183a500360abc2664073810201541d18013074a0e7480682e1009e003c05d8f7b15da01cc7a58bc30186068c82b82890b1a02e2061c39d23960abc87b4073874a0e7480683a300260b840a1819300e502e62668aa0810301541d18013074a0e7480682e10286013c3c9819301763dec039ced7011a2c1a027c3a3074a0e74039804f048e033c3c9805b855e5dea027c2af00e6015400783a301e20e941ce804f21e229040e295ed029e435c02b82c12c4203a402d825b2f960fca036c39d07465af2027c073074a0e7480683a3002e01cc02a83a3074a0e74027808105c22d02027c055009e01cc1ce82cd017201b406681ed273e5dec7e58029038e4b147a580c30fca203c9fa40cd85c2050c7f0820d1ef6273c3f3883f066a07745a9406da39643dc036944d2695030e17082a5139e50ec8a58361108e0b045f68cb8817301cc1d183a5073a0202027c07307460e941ce80b90186013c26e8081899a020403640c38746005c02a82e121ae015c5eb40b980e60e941ce900c80e70e8c07883a5073a01cc15780b9002e033496280230212030c1a98fdb1ede3b341a2827d17e903361ce83a5074601cc15780b90199020e3a580832515033632a8f3e818b2df45208b7e81735dec87b82472396534c30f408b90de1c243878083871e1dca039c2af00aa01cc170804e80e70c541d183a5073a01cc5c795c9259a2d4a039c3a3074a0e740418377167a472c59290f700e5020e1d183a5073a2d04266807381025f3a02ac05501060e941898f0c80ab3c1402a800f07460e941ce808b00e63c72045c0f1029e54fc10f81c50036133418396790e1e1c5443c83f5132214b2039c073011502ce1bb8aca81170e8c0098ef1068a0e94786839d278e0d541818f0305be2a3a041c39d1e3901ce157939e80ab0e7402a8f1c80b743c4520830d01b5015677383a52ad501361b18b68801f07040269255055e06fc1d180f1074a0e740078a4125fa0aec237805105aa1de4437934b07c2090c84d8633264243dc02a82d900b60fcc5f38bb51a09015602a807914ed015607880510ef2090c1f0909b0219003e15d81c1001e0b0402682af037e) (q (ReplayFast.packedGroup 6 0x57c174407d86f6235c423868519dd01d605d84450baa02ec345808121ae1cb4222808b14824d4c55f80d314fe5c548d084292d5601f403a864a81a71cdc357837b108623fc56e941915dd02ee57990d70e5a015c383808101161e6c22880bb24b62bb205dca9515de186ca0f88c9112e5754554408b8176022c57c40c580d600ea05dc08b26a65aec1b980171a8a0d7464e408b89de02ec06291cd0116006c1b895ba8117022c22285d7088203540698b6481ab1a2c07c40c581764d4c062801b16e2031400d808b2862160c22085d7088a03543c780f901a62e9a07cd2a714821ad4a1382c122721a44973951908521274325834b0ed1035616680811482031493392a700365af42a1837501a6325cb4b8de7148e3072069ca4105210316520837129ae56ec1488ba6817702ec1b890cd2b762e8a05dc4ef0176454c67740bba2a6499c9539353010234ec64a8ddd18320d74b25408ba6a6022c05d85851a5102ee2c280bb06e256ec5b640bb89de161400d8b6c8117022c2c296bb09de02ec1ae80fa8177006c5a1408b8b0a35fa040c08b0f065aec040801b26a60312045c08114820dccb5d801706ba096a040ca4115e9018e03181471ef101ae897806500d606ec0db81bf01022b9419690b2810329040df96b080d70e8403286f300de06fc5768397289a01ac8748af90b1e427c55e406b800e0e84032806f072e000428481bb1eb2407402d813d024a1fb48f48f8b2b564bfc74e4067862a04f43d44065837e001c0dd8193032a019414c806b00ce51340a1801b1df2082c3ce86ef213e06c4a1a912f0afa1e842958e8e80cf01ac0c98195000e019414c8067010251340b54081832a013c00d8ef900d6064c0ca800700ca0a6419d944d01161e74040408b81aa01aa040c081002d01ae0c98195000e019414c8067036e01ac045815b01a629fa045c0bb0116065450b408b817601ac0df81b70116034e00d887928f60c2c1d08308817706dc383870d144d022e04a90ab02e101ae0c98195000e019414c806b00360502035c1b70262008c0148007037601ac01784c325b901ae77c81b70262042ca3d81bf03260654003806500ce09841b88169012a0a6415a808b0af6143cbf34065832a064c00381b702360e84035806528f604c443c802900460c249cf90fb02ee1732032c0bb032a064c003821d273e019487d40bb829a046c03583a124410196032843e80d706dc0ca811b01fa0e840338193037e001c0dd812f21ce05cc05d90fb1ada034c096806b003e07dc07c40d3803604c40858aeb0036034c57640bb800e064c0ca8067036e03f405d817282ef19dc0174173803605ae87482b481fb4f0c8e5944d01f9046e0b581950236472c96b804e823705ac0338195037e06dc08d8a412d6204c40858fa282374e7c08d822127ba07f40168025029a104208dd39f029a0c0c00d92c7056903e6380909c81a716342c590ab15d101ae04280652ce649ea032c5e10d7e09043aa83f501f20194035852c817709042e68677048a00ba033c11b01a606540df814d056e02ec033417195d616344dc411b800e064c0ca80d302d629fc0dd8471009e08849cf81fd023609920b5c1950326193a07ecfad0261034e0038193032a0e840b5801b21ce04bc000900d1ef63b5c78e82e301fa034c7e5938704c23a320b5c195032606fc00381bb02d6130c21e843702e21b84576843d1ec6415c76b8e8d209a121c742938e82e305ac21b81bb098606fc0ca83710b120534aaa8e8882d7015c2b9909d0e1a07ea0b4c7ad236e1c34287416786de005a0b2c0c908ed058e2578f210b46167c77b415b9faa3aec13a8ec4812311dc584809480c7018c7bc4073ad7601cc1608073054a2a54878832315de1c7c39b8af30d42186c6c7407380e643c4191916b0d3209941338abf0f2e024411c948914fe5d4c1bd84c515e501ce878822700e6266c01287592e064584055415381d630920a7c35f157d051e0568ada828b3c741728fca82870a640a0c79d14fd04fe1c186e880bf056c02f412f80362a52093c6c91f0d045e003800081f309146028295053d02860bd81771cad017e00d80a117de0284097825d07420e6c00380f900be561c0a1405f8036001c1cd805f0532049c8658141027d017e05080eb00be04bc12e83a1000e046c1a0863328f903e605080eb00be1aac097845b024e09741d0839b2196006c0038117061a072c2f182630c5645dc5fe80f9002d045e09383a10736432c0038117002e0a6400d81418a6211c441c411787364bf4097834080bf049c0508141025e0e8400d8475000e017c1d0839b2196045a093c12f074243c40934117802e3ab408b4143abbe1d1208bd7ed1e5e05d4af1405f81d6006c02f82b90156008c08b83ba8283006c05084750742001c0a086e92de209dc11397348283006c050847507f61202093c01b014211d407583a122c6050cba280aa814304bc1a083a1024e05041cd801b000e3ab409f947726ae577c050412f80fa089c00d92d5025e050e1d080070282458c1a380aa825f0cf4110801b07420e6c0038143219604bca4b80170f3a20e20a1d569068105061d08a4128b20d0209fc3a1002d04be1d0839b000e089c110844e824f001c1cd8136822714047ad8113203d048e9388d1b1bdd048680b86672039047e58a91a71bdd) (ReplayFast.packedGroup 6 0x5d2c56e418985821ca4457863713c221ec211877309d200720bfc389004505ee0b08d3c829f053c54a853702fe2bb456e817b180e10dc38d814f152a1d6457584d7127e4a1c5778af125861aec3a8929304764a3a0bfd46d02f71b24056875915c205ec57c414f829e06520bdd6c114cd05960ba856e822b2ea400d811502f601bc1b5818917e9045608a820f2d8205940d681b10712008c0bf8dd706ee067c0358dcb0192162c0f8904e833f0a9400d836f07120eb20b2c11500360a941b78389075a045410783c11bae15ec00d836f2d8206940358dcb02ca06261b0801682cb19fc69984b70b1616c444e889b114e1ed48c992b91ab1045600d836b022a006c1b7801706c2350205bc233004500ee4e28ba7174a2e7c5c8818b2f562ea2011d2650b2e513405b87ad10aa00ec89c91cb29ce05940df8477004616d49af8a7f033e2c4c0f78ae31d1e08140c4419f8b2e00ec55941899fd63f942418fe6804711dc2e1819f2b0606740119598816f44e4a26816502f24bf48db8215016d05961e08165000e4bf409e417d9f3e05f40c48f6682cb51340b24215800e04f2108d00d28923d2a107c38d256a006a104c6190cfe5a7c33d81ef237a3b1c47085a5074d081e0878a6681830b041c280c1071618b4bc342018b1e1d8a075c23f14cd0286039863f0b6e15b2049c0a1298e03ac05580930add028605097e681df561c1329753057a4ffc21480ee83ab1ad4249415f82b20f2a040c42b02be007a006c54900190096012802903a901ce039808081f701cc07d411580e60452007c073001d033603980cc83ff01cc33a41fd80e62b220edc07303b507ee03994ec83f301ccadf41f780e637320f9c0731f4507c6039865283d701ccaa841d780e6310a0e9c0732f3d07460399064839b01cc28741cb80e65ac20e4c0732a9106f60398d02837301cc6d541b580e62da20d9c073164106c60398dbc835b01cc6b041a180e62ada0cac07315ed064e0398b16831f01cc573418d80e62c720c5c0731755060e0398b22830301cc5bf417f80e634620bdc073188105e60398bc882ef01cc5a8417580e616220b9c0731be105c60398da282d746045aa416980e62dc45ad8b47175654c45d6416380e62f82071c64f01c604da0adc2190c49051e1c48387165d05060978b46827b2ea403b813d174e01cc5cf80c9175619fc9539267174a2d6c597867b0dee0c4209ec07317561ad4a078ba9053651ac5b88b5b24ce2cbc4a2813186c2299a050c0a11de20634733411380d64b52039d43300e5039e2bd878a815b2bcc056829a8097012c0734109975a044c084412d86c6299a089c78314ce15ec15b946d188504260848ba90e3619fc3c288e9212624241ba90ca82170d8c1b3801682131e945d440f994ce0d840b3406380c6059203bc07709fe44bc2b980e71836001c96e810b00c644bcb6f805d09fe15cc337866900ee039c00386e701f24dcc08940f9aba6018c09684ff215644bc2ba85830ae610b4b6f805d0cde19a403b80e7000e1b9c0858b6528820d6c0848677072e0a7c07c8c1b25e2504207ccac5163a2c7c5008bcf01f229fa096c0770216460c5dc912f21960c6c1cb823680ef03dc03b411b8686344207bc367063501deb6f80f70216154c031807682272d946f791671a21042e035810b08ee03de07b84b4821732cc874806308aa154c26a410981ca5ed2031c06326e61b24ae984ff215644bc2b996df0b060174334810901ce1544bd3810b14ce044c527935912c2015c413875528e612e45f7836b1d1e21f2089c57514ce14e43648613022621047c1807b14560d6c7c98baa82274d644b080570eaa159a085c4ff0ae6574c89786c90212039cbd385510cde19a402e90ab00c64dcc2cb8509033653c408581130236006c02b828f2602159a08dc10904e5044ebeb95e32f8645547b9410b833643145fc410989fe15cc22186690d9244bc855806326e6574c2db96e5095214bc2ac91372bfa5dac042840300d6544c2db805d14ce321400389f92fae39b4af197c30a364f8c0bc80ff1d8600a45de801704020bd408940fd86360e5c865406380c644bc27f90ab14ce017497880fd021604247c1410b81fa574c031912f09fe42ac5338573088601749789513222204262598b9081fb574c14d4063a25e1b2484e84432dbe110427f90ab00ba04b4ae990e900d6136c07380632b32003400d40fb9cc60ada07cc459064103563418b0c803319fc00c402b84be093c01540d38e9a183a045c4291856125c27940818c7e3e8a03ed20306b2058c0c081751ec2167c7b2407380fa020400d807281034d4c04587a5010101f61b5807c817704e40f8407d8102022c52094d700e6507415b879b09aa0a6c2bc807d03ba02ecb4d96d711fe14f44538ceb283e18641978cf0817707742c6858f017633aa03ec2b700fa16342c78d370177427c881407d856e15e4b4d96d711fe3d54453941f0c32138a03ad3fd080101ce2c28075011602041b990d7058201cc38483b100fa26b48c4951280eb01d456b869906e602ec03a808b0f3602045208109154a08f492e8bc126522b4a05dc075011629042c2919104d101f60458075148209a203ac0810116435c05d80750b060da455f81dd2d220d6c3458057152a1cb43848707232e10b403e8a7f2e2a299c0df972b0b82)))) (q (q (ReplayFast.packedGroup 6 0x182c2d08513007900265338399000e3e6400481af100247a47cc80d7010900260288399000e3e6406b8395002e061402d9013010e0b1480e85970b3a168480d90171362129c7868b2d1e7e00240ef408781ea165c80e859d0b42406c80b89b12f762cb422280a480a30e640038f99072a005c0288e81030a035c04381ab165a0534bec40879f323a0406b8185100247a4042d4911edd014615d825701da0e541cc8051010e0214b2b8305016621bc049c15900b10146003805108ed021e12b839907020e5400b808710de0c140e8408781da1bfc04a40858036165c1c0804b002e08cc54a8abf001e0d7c08781fc80df01bc04281fd000e021c049818708a603b41f34093810e01bc04281fd000e0a740fc807b00e61812043c06f010a07f4060818a810b01bc042801706c22f62042c06f157e01bc17e84d51a8a02142ba8087055e01d2042c67f00de3504662873d00ae001c1528187055e097c1278075265229bc9698d3a80df11fc16983992569017e035800e80b740742d18f9880970e54025944d0222017c8e594e725fa513401d404b858201bc0e5804b056e001c09a92d902662c248558f86809701bc15b81cb073e0e5400382a506b6012c042805b036a2d945b58b5d010619fc3a0859b066502165c9810d0b4616740c5843d054a0d6ca72869d0499020e0da8b6b257a2d72025cfa91e663e640258fba80df072c02fc36700de003a020c02726aa007401ad0e9001d0076013855f006a006c00e80a1037601041b7804e808f0e5c2304041803a05741cb827f297500d69aa802781ee16dc03b80a1001e51b4049401d803a16dc1d0857101420eea00ec15d003a03cc213801f067a007421393b901e60574089801e803b007401389a1074200d4042804102ba007498d8001004e0284074839b06461d643b6833b067a0274055801f1156100c211865d016a034c02f8047292e228406d8163042241645178f1d21fa412c09c85f502b5017e9a580010dd20c8c3ce805f01065f5c921831917c902d69cf9587132502ae0728a95028629dc9cf8144810b009c064839b23960104074815d003a4c6c37480852bbe1b049a38082810b009c00e89a081074b5c3ce8b3680830e8400e802713420cec00e815d26360e6c020405f8422413482c8f1d008a02ea013c05f0676009c1d0815d003a4c6c074839b0646020c97480852396496496b93470f390216bf5815d26361ba429c8a2f1bde2f2c0bc86af0e3604a2041c6e9289a020c5178b3681074ba4324405f80be009c0ae801d26360e6caf680e52e061db43b381430106145a020c475026d009e01383a102ba007498d839b01c6009c0ae8041010a0cf42b440418dfe3972013c15d003a071419d94dc803b01ac2af839b02ba06ec19e801d013a0e8400788ab0846523c1238249004e01040ba80ab01e1010602080b48307068c0ba9483087103a6215815d0ede15a2070c1f1056d027619d805e8067060c07085970d920b041fd8001013a3ee407480332035060e03b818b03062ea40c48b91173e06340a78bac831b1c6c22281d72d6506263478254830751b414d417786ba05da0a2c145002d053e05b813c820b12cc21788f111d2219443588a7212655cc22b827b106a2a448c291b304f22ebc3ee83ee81f7299c067c57b06c2033a059c86f085602ca06ac0fb14cd030e23b807725fa4a9c3a5913525ea14d41cb839b14ce04cc3bc8997278a0b645cf40c18b2e01dc31a40b9a36623ec3da962b14cd02b600d800e810f351466292bb1a7d003e0078aea80ff15e414d404b862a2dac2c68b5c801f003c05c8af8801f06540078aa880431a6c95980870041003e0608abf2a622a5419d836f06f21d0405c800f00961a8445f867f11fe23f445380ad01862bb42c684370e82053c577976d0b9215d472c807e8187015c0f485dd07a60412056c5812a9a03542c084370d360cec1b782af262a0ec405395590861012e0608abf2a622a5400780c315e5003e0608abf2a622a541bc800f14fe0abcb2c8a93029e02b48bd92bb15e2012c57940ad85360cec1b785750aee2bb40708c1f076202b40f281c10386103402885bc829f1c84577400f81822afca988a9506760dbc05c8271230223ec3da80d515da003c0ba92b92ede10ca06ac33b06de013c60f839103c206fc04e837e818302e45ec404b8e9a012a05cca672d460e24a1596c10a12008c57680b91bde08d457140b995ea02e433f802315da472cb60871b0e7614f40a7878711de225c3ae861915e102e6b60818f0712008c8e5819328565a8c0c683e90d522bb42c581b30a7a21fa034c67f01a9012e02580690172299c16083852e32272415540b9a4a2060c0d0874305822bb455f8a7f14ce043c575858d063a23fc34791bd228a064c0ff84bd088d01a69288abf00d229fc15a80b9152a0d2447d8af923022aa2034c06915d61ae4b8c86410c8618b43478e5317fe0ac424a801d0dfe237a034c06924a22be2034c50924a2012c5768abf0b1a01a406088fb214e1ed40c48cef046218dc53f82b5254a4c8c54a40c1a2ca12645538a7f0182299a0c4c683157e50149128a95154a030e05c80c280d30b04a988a9525e65984b7084848097139c0348aeb05360fec160804b01d20ec41ad87bd06ea062492880e1032a1a1c57787210f1a23a457c909326b6) (q (ReplayFast.packedGroup 6 0x2e404182b7020211e45d4818b01aa2e4493380eb01be02fa075c18b16c6037e897857502c1035623c818b175252e4b9980710e7a02fc1048146817f062c33f8b3501d634f205cc18b0212020e04080830bd22eb2041c0812dbe2eb2040cb5b01020adc07d818a810302041b58b708103062c5a3872301aa0adc07f878911e61ee4477882d11e2229c05c879b010254c4522923f017e19fc95e8083213e037c5c896b50b1e5c5c8a084b705ba299c4a084170b6206a40a48a1a81bf062c33f909f1722163c0828b56817f0adc0c580d5168e1c8c07f878911d2424c05c80f5009a03cc05f909f1722163c1a78a1f2e7d02fe0c58b47010254c45ae818b01aa2d1c39180ff0f1223a4849916501be2e42040c18b168e1c8c06a82b701fe1e244749093017217cc07a8103053602fc086804d01e62df41008b91087a427c0408b7317ea1abc313410d83161a1c47888a7257a507c5b9861316f2163c082410381ea062c5a3872301aa03fc3c488e9212602e4b5a816b17e903fe0c5812d168d02fe0c5926304de23a45c89093087a427c5b996bf0c4e02043578bf4817303fc0c58b47056e02e415b858f1722163407f80f503162d1c533962b11d2424c8bc810316e642bc15b80f50b1e2e443cd8175180202fa081c18b168e0adc533962b11d2424c477858f17221cfc2e587230efa0b2cb3e88d3020630045974103856e163c5c8843d09ee05d42b540ff81ea062c5a38d3d2a622d8a07ac18b168e042c5334033ab5e0bea004c033001103be077800880771b2401d40f3a8ba0022078c1d5001103b6364812281d304fc00440e5a4a20022071c4d3001101b6036800881bf079c00440db8bfa002206bc3390011034e160800881a3240400440cd9f22002203cc0790011031e3648488818b1b247ba40bba272002205ac6c91ec502ce8e48008815b10ec00440ab8d925daa052c3f90011027e9be8008812f572c004409386ca0022046d2a30011022ea15800881130af40044087a3420022042c301001102065ff800880ff563c004406fa84e0022034c849001101868ce800880bb18c4004405b8c5e002202cc6b90011014e35a800880a31acc004404d8d1e0022024c68d0011011634480088087137c004403d8dc60022018c6e9001100ae03f81ea8053031402f401380ba07e2005c22f010100260058009023613540bf8ba680132e9c0098ba700160adc00487170abe37246f784d52d82367c45481cf0712472c0078de700360bbcb02805707aa377a005cba70016004e1b5851080172e9c0048cf302e6002c00896a31b9234fc6f98749059a4c9c9c0865f2cb23072008c0090159002e0048173130a003a004c0770395000e1d8804f0052000cbbe822500a608cc1cc8375054a00ac1c082bf0582003c095804d00b200240f48f7903fa01a457c8b8d14de184c08f83f52b410026001802b00520e641ca80530702003c0958225057e013400b8233157e07ec06681dd03a5000e028802904ae0b0415780070012223c1128053072a005c11983990086205c001803d1ce63acc018808913a2027c23e87cf0fc61fbca1d81251df614240058fbd00224a0c1db95d7077e3052008c42b0125002e022821b2c9223b47d9815f1f69000e0228257251a1ffc3f588130016391c00996871daa0a84001801108fa01bc284820d03ea46ac2f983e508060ffc74a4013862e01ba005c80123d21ffc3f5809f0016022476a939f0025010e028802904ae0abc112805300120e5400b800700b6018404280d712fa399c9cf8e79062e010c02487eb1cae1ffc0af86a5035d02160148257000e016ca8d806100a2092c12c82bf055e0024447822500a60e5400b8399007a3d9c7d9804901fe125c77d9501018e057c04b927508ee022a02dc0510052095c157805300120e64003805b007a39cc7b380ff2922476c76a405b80b6399c77f806fa73e39e202dd28d100247a43ff87eb013e51bc0058ed5062e4e7c7b540518052095c0038009111e014c7998e5b01ae06ac40091e928de3cc201ed77d1ef900ae0298a668053014c29982c100520e54028402980120e5400b8399000e00f4015805b00de3cd418b8fbf2de600a409782e102323c0a037c009072a021c00b405b80a600241ca80070332439c02d8f671f1e3bec9c889d7038e5e0202dc017010e016a015c03d00a600241ca8017000e00ac0cc90e700de029402dcf691d6e5ce4781402b872a005c15780530012001c04680a51e6a3da402d808528be037c73b802b1f99029616f8c4c811b3e3c043c2df0281021679a8ed11ed101be77d8f67131a3e3a02dcf8f1e6a3adca778f6880a70e5400b800700f60a7402d806f00a6093c1e2899702ee0602037c395000e095c14e405b872a001c14e801b04ae014e1ca82c100a308cc60f806e807b08cc9824009872a005c1cc80071f3200240b78f6e8013299c0288399000e3e647b780091e7e0664766901d01a2023401e805b2a5a4da459687d90faa040ca3d884d0ffe014c28481af2022165c0a89683201d016e23e848b1ae6404201ec399000e3e6480e901708ee168457640098732001c7cc813b023a3dbc53380091d0240740cd96e9007a016c3ff87eb2466146480884a1093e30a202dc39900123a040038f99035e0f1c2ce9013203611a41608964807b40747cc813b202e) (ReplayFast.packedGroup 6 0x128c92b820300ca01540218018800f00240018001000a0e8401084fb08f20adc09083970f5e19949338117022a5134a7392a7000e004402b82db00ca00c405596a1008601540de8cdf19fa15ec0b040018002008c01040018042000c00b8005000e00049328114802f009c00b4019837a006467e402780425b4401082b7004e05c4004802d0b1632cc0fb402d800600840048cb30192038483f4027804211e415b857b06c2009c6618009239632cc69e83111a59009e01091cb004211e415b857b06c205ea010c003005a0adc01080090036015c00280b50ade42740ba857308d2538c3868beb1e321f24be9858d00e10086002800900ca001c00d806100420e6c0d1803b03c20be41dd8027007a02f4017403d80c2001400380030042002400d802d056e01940358041073600ec17c886700a600f201dc1a304ca4ebc047898f005d008601d8061000a0024035804100ca001c01682b70036013c1828197070a07949cf843f004221c201dc009051e006a016c5550011008600084b70042107c03b4021808600b2002c0090aaa0adc01d8005009200847c1400580060adc008803b02ea11142318469053a296c17f806705ea39d43528661032239840a5816d1f563e3c2078213000a031c7d78a3b007e012c0004005800a3acc40b87c3014500ee030817d002d00b625280808007018401680030676018a016c09d005a001c050956f007500b6004807b013a020a012c02d0049019e9b595bc806300c400080ed2fae28bc365851300cd01260398b08804300840ba404780c2000a010c021001e12bc004801b008e012497b8090809301cc010800f00f600242578021008e003c00d820b012a01cc0e6871520be0cec18482611e29011e15b8b090396157a010c02127c6041c0f94021800e12bc010806d00de00240188069036e06ec024808701d2003c00d836b012a06940448047010a01d2044c049037606dc032839b07b6060a023c36b05b601940208007008e415c0298fff209e3d4480a8b971e4902162c5858f1b9d01d66d28d970b1a01d202fc05f03e5020e00784610035020669681b919be033c6d6402180de002404a84b7001e0104036806100420204027809d1f6e0bac2858d968103003c00d8007086e0202010c00900c200840074081832e1a6c04c92b3005d008600d8007004101de3e38d1a804342ac2208507004101d66d28fb703b64634272871b1b4101c617b8f5480df01ac004406d80da10dc2b9870d18fa0022036c0090aae01b4260829a80bb02b40ba400f80ba03dc007405dadbe03dc1038bd88087010c1788f4d0a2641a202dc1bf001100d603b8009018200d200fc05d00b6007a036c08b0011017e38680b1002100f68289057209a3dec04d8f4a80270024036805f007a4b1c008800f039a015c3868beb00de4134009941080df01b404a90570b3e4142036c00900d600f202fc03d0012068c0e4801501fa017a031c01b001101861b783670021014e03a97d2808b0134069836f011a000c04480d7019a069a00cc69f0c32006201fc0d901ba39ca01ec19d001100460088008807715cc2b6802798364b72011c3890013009c01d803d0046011403b818b001211e41de839714ce014c2f4803e80a700ec0a7803c808b002401d803d016e17e409e4027895e062c004867f007a00ec011838708f2011401381c1072e299c00b92a701860d845d48d3d16aa19ec5fa4045801200ec031803c80870f7c47b93bd05e1002601d8009031500f6533818b007a0dac0858b46807b05a4533816703160d845b8403b807a11e401d82b70316010c4bb8a670af6265c0228ba90cb223bc029926700c2472c1ba84f916aa151459340619752062c32c88ef112e018403886d680c32ea418f86191749014e0c5865911e246f423c8b3f16820a4c59283870502472c0f6963d169501160c5897708f201b405d806f00c2499c30983750e6a1e2447788e9112e43740228f930ebe467c4228325169101160c5825b16fa4c8c59c4043856e062c01e80e50cfe4bf423c803b2dbe44d40648b9114ce265c073801711e20e4c45382d10ef100fe4cb8016807b02045d6403b810200ec01e836b170100f607c818a80774a9c01d8053232a020c01d8479056e062c3be96d11722499c05c803d0d0e4b7c21784f111e22dcc5d88bb7166100f65c8926700a61ebc1ba80b901a6000423c803d16e625544ab8bb1007e2cc41668049012e07bc0658613278a5a8475f92eb1fca02bc193832907c6479201ec18b0e36014c069853d00862e2c59582ef12de2e248de804511c21ccc01e40438b1614f40c5871b00a6034c024809701e2184c2578043233e021447187b90b66069406d40b981ca11e40c58b7d1b962f1459c896f115a429c0988bc6810700ec02980e501a60adc0c58b6316ce1c6c05c80bf16ba020c8cf8b9111b601a43da92df16ad02fe01d806e8173184c30b803d008a33ba041c18b01ca2d9c38d805301a613c45ab81e3012d00ee04180b901aa037c05f8071007502fe06a80831752037cbd680b903160adc07586d9017e556c32c40bf88f2062c5d488ef112e0e9c30c8bbd2cb202fa075cba92f5a062c5d8820924ce2cc206fc0d5017211e40418ba9056e062c33f91cb070e037c5c88a670af6196447987b903b22dcc5ae823f1661037e9f880b881ab))) (q (ReplayFast.packedGroup 3 0x24003c0e3087d001601a80090002006c003815705ea0be400283a501dd001615b80490036001c0008337000a055c02e4007800e006c77c805f008d001e039804700363be40008015005201ac0dd80650116034c16d83970026232c029800502aa006c02b800100b2001c00f875717d5001e000809702e900160038005002e41e400d80570071005e02d8007800a44bca3d8009006e066a002c28d000a002400d805702aa00ca002c009051a01ac002800728f6068c1cb97c6802b02943bc4007802a001601a802a800300d40018005004200041ad84fb07420e5c08b9267254e539ca268115000e12bc09380c50836) (q (ReplayFast.packedGroup 2 0x2421f800707a2141403c8434800f0004002906f002200240db80ad013e01ac030801d2fbe013400580b3014e001c33c80510eae009400640078cde41bc0034011800a018403d400b8002034c33b8671000a03dc03080110026024c73788dd056e034453a817500fa01fc054800a8027004483780010ce2) (ReplayFast.packedGroup 1 0x3c000800500c6000c022805b000b0044000804d001601840598063000a054c3378164800b0004008800520de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35558 : (runProg 6 (evenMask 217) (s35558,get4 s35558 0) p35558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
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
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h64 h77 h78 h86 h91 h96 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s35558 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,(R (R Z7681 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),(R (R Z4555 u42 42) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1817,Z5247,Z1817,Z1817⟩,⟨Z2648,Z5801,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z171 68),Z3725,(R (R Z7848 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1155,(R Z4775 u78 78),Z1155,Z1155⟩,⟨Z1981,(R (R Z5363 u42 42) u106 106),Z1981,Z1981⟩,⟨(R u53 Z2756 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3885,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1334,(R Z4874 u78 78),Z1334,Z1334⟩,⟨(R u121 Z2123 121),(R Z5478 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z7091,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z664,Z4248,Z664,Z664⟩,⟨(R u96 Z1582 96),(R Z4978 u15 15),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u109 Z2376 109),Z5673,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7386 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,Z7733,(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R (R Z4586 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),(R (R Z5275 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2684,Z5852,Z2684,Z2684⟩⟩,⟨⟨Z250,Z3763,Z250,Z250⟩,⟨Z1180,(R Z4798 u78 78),Z1180,Z1180⟩,⟨Z2022,Z5386,Z2022,Z2022⟩,⟨(R u53 Z2808 53),Z6899,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z3996 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1367,(R Z4901 u78 78),Z1367,Z1367⟩,⟨Z2219,(R (R Z5522 u42 42) u106 106),Z2219,Z2219⟩,⟨(R u57 Z2951 57),(R Z7160 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z756 u111 111),Z4302,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 Z1644 96),(R (R (R Z5014 u15 15) u42 42) u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2461,(R (R Z5714 u42 42) u106 106),Z2461,Z2461⟩,⟨(R Z3233 u64 64),(R Z7450 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7766 u111 111),Z88⟩,⟨(R u117 Z1062 117),Z4690,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5310,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2709,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z327,Z3806,Z327,Z327⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4817 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2044,Z5417,Z2044,Z2044⟩,⟨(R u117 Z2846 117),Z6972,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4055 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1444 u91 91),(R Z4938 u15 15),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2250,(R (R Z5548 u42 42) u106 106),Z2250,Z2250⟩,⟨(R u57 Z3011 57),Z7248,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4350 u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1700 65),(R Z5044 u15 15),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5752,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3352,(R (R Z7511 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u4 Z153 4)⟩,⟨(R u86 Z1119 86),(R (R Z4737 u15 15) u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1959,Z5331,Z1959,Z1959⟩,⟨(R u53 Z2735 53),(R Z6769 u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3862,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,(R Z4852 u78 78),Z1300,Z1300⟩,⟨Z2070,(R Z5457 u91 91),Z2070,Z2070⟩,⟨(R Z2906 u128 128),(R (R Z7033 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z605,(R Z4114 u15 15),Z605,Z605⟩,⟨Z1510,(R (R Z4960 u15 15) u91 91),Z1510,Z1510⟩,⟨(R Z2290 u106 106),Z5584,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3075 u64 64),(R Z7302 u77 77),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u86 Z895 86),Z4402,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1770,(R Z5208 u91 91),Z1770,Z1770⟩,⟨Z2600,(R (R Z5776 u42 42) u106 106),Z2600,Z2600⟩,⟨Z3413,(R (R Z7604 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7688,(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R Z4566 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),(R (R Z5258 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,Z5812,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z176 1),Z3730,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R Z4782 u78 78),Z1161,Z1161⟩,⟨Z1990,Z5369,Z1990,Z1990⟩,⟨(R u117 Z2780 117),Z6852,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3935 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z4888 u78 78),Z1338,Z1338⟩,⟨Z2189,(R Z5490 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2934 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z668,(R Z4254 u91 91),Z668,Z668⟩,⟨(R u96 Z1589 96),(R Z4996 u15 15),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5677,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3181 u64 64),(R (R (R Z7394 u64 64) u77 77) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,(R Z7738 u111 111),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z4613,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z5282,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2694,Z5860,Z2694,Z2694⟩⟩,⟨⟨(R u86 Z270 86),Z3780,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R (R Z4803 u42 42) u78 78) u91 91) u106 106),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2027 u111 111),Z5397,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2818 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z523,(R (R (R Z4011 u42 42) u78 78) u106 106),Z523,Z523⟩,⟨Z1404,(R Z4923 u15 15),Z1404,Z1404⟩,⟨Z2230,Z5531,Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R Z7167 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z773,Z4312,Z773,Z773⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5018 u15 15) u42 42) u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2469,Z5722,Z2469,Z2469⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7460 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3596,(R Z7779 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z4702,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,(R Z5315 u91 91),Z1935,Z1935⟩,⟨Z2715,(R Z6732 u77 77),Z2715,Z2715⟩⟩,⟨⟨Z332,Z3828,Z332,Z332⟩,⟨(R u57 Z1239 57),(R Z4824 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2052,(R Z5424 u91 91),Z2052,Z2052⟩,⟨Z2859,(R (R Z6981 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4062 u15 15) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1469,(R Z4943 u15 15),Z1469,Z1469⟩,⟨(R Z2264 u42 42),Z5555,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3015 57),(R (R Z7256 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4362 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),(R Z5052 u15 15),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5757 u42 42) u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,(R (R Z7530 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3683,(R (R Z7826 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u86 Z1125 86),(R (R Z4742 u15 15) u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1965,Z5338,Z1965,Z1965⟩,⟨(R u117 Z2740 117),Z6781,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1311,(R Z4858 u78 78),Z1311,Z1311⟩,⟨Z2076,(R Z5462 u91 91),Z2076,Z2076⟩,⟨(R Z2910 u128 128),(R Z7053 u77 77),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4196 u91 91),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u96 Z1530 96),(R (R Z4964 u15 15) u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2294 u106 106),Z5654,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3092,(R (R (R Z7319 u64 64) u77 77) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u86 Z908 86),Z4416,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1782,(R Z5215 u91 91),Z1782,Z1782⟩,⟨Z2607,(R (R Z5780 u42 42) u106 106),Z2607,Z2607⟩,⟨Z3420,(R (R Z7626 u64 64) u128 128),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R (R Z7717 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R Z4574 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z5266,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z5838,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z207 65),Z3753,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,(R Z4787 u78 78),Z1169,Z1169⟩,⟨Z2001,(R (R Z5373 u42 42) u106 106),Z2001,Z2001⟩,⟨(R u117 Z2784 117),Z6861,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z3984 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1343,(R Z4892 u78 78),Z1343,Z1343⟩,⟨Z2194,(R Z5500 u91 91),Z2194,Z2194⟩,⟨(R u121 Z2942 121),Z7131,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z672,Z4271,Z672,Z672⟩,⟨(R Z1605 u91 91),(R (R (R Z5002 u15 15) u42 42) u106 106),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2418,Z5696,Z2418,Z2418⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,(R Z7751 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z4660,Z1023,Z1023⟩,⟨(R u53 Z1887 53),Z5293,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2699,(R (R Z6026 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R Z302 u15 15),Z3789,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u86 Z1211 86),(R (R Z4808 u78 78) u91 91),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2032,Z5402,Z2032,Z2032⟩,⟨(R u53 Z2822 53),Z6940,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4028 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1418,(R Z4928 u15 15),Z1418,Z1418⟩,⟨(R Z2238 u111 111),Z5538,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2981 121),(R (R (R Z7187 u64 64) u77 77) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4322 u91 91),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5024 u15 15),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2478 u64 64),Z5736,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7476 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,(R (R Z7790 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1108 86),Z4720,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1945,(R Z5320 u91 91),Z1945,Z1945⟩,⟨(R u53 Z2721 53),Z6740,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3835,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R Z4840 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,(R Z5429 u91 91),Z2058,Z2058⟩,⟨(R Z2883 u64 64),Z6999,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4080 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u125 125),(R Z4950 u15 15),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2273,Z5566,Z2273,Z2273⟩,⟨(R u121 Z3036 121),(R Z7284 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4368 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,(R Z5193 u91 91),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5768 u42 42) u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,(R (R Z7566 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3690,(R Z7834 u111 111),(R u68 Z163 68)⟩,⟨Z1129,(R (R Z4747 u15 15) u78 78),Z1129,Z1129⟩,⟨Z1971,Z5354,Z1971,Z1971⟩,⟨(R u117 Z2745 117),(R Z6790 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3877,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R (R (R Z4863 u42 42) u78 78) u106 106),Z1317,Z1317⟩,⟨Z2080,(R (R (R Z5468 u42 42) u91 91) u106 106),Z2080,Z2080⟩,⟨(R u57 Z2917 57),(R (R (R Z7067 u64 64) u77 77) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z656,(R (R Z4214 u42 42) u106 106),Z656,Z656⟩,⟨(R u96 Z1539 96),(R (R (R Z4969 u15 15) u42 42) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R Z5663 u42 42) u106 106),(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨(R Z3099 u128 128),(R Z7356 u77 77),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z938,(R (R Z4476 u42 42) u106 106),Z938,Z938⟩,⟨Z1790,(R Z5221 u91 91),Z1790,Z1790⟩,⟨Z2611,(R (R Z5784 u42 42) u106 106),Z2611,Z2611⟩,⟨Z3427,(R Z7649 u111 111),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7727 u111 111),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R Z4582 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),(R (R Z5271 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,Z5845,Z2671,Z2671⟩⟩,⟨⟨(R Z225 u77 77),Z3758,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1176,(R Z4792 u78 78),Z1176,Z1176⟩,⟨Z2009,(R (R Z5379 u42 42) u106 106),Z2009,Z2009⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6877 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z3990 u78 78) u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1358,(R Z4897 u78 78),Z1358,Z1358⟩,⟨Z2207,(R Z5506 u91 91),Z2207,Z2207⟩,⟨Z2946,Z7141,Z2946,Z2946⟩⟩,⟨⟨Z748,Z4290,Z748,Z748⟩,⟨(R u96 Z1637 96),(R Z5009 u15 15),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2455,(R (R Z5710 u42 42) u106 106),Z2455,Z2455⟩,⟨(R Z3209 u125 125),(R (R Z7443 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3582,(R Z7760 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4678,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1907 117),Z5300,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2704,(R (R Z6346 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨Z316,Z3799,Z316,Z316⟩,⟨(R u96 Z1217 96),(R (R Z4812 u78 78) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2039,Z5413,Z2039,Z2039⟩,⟨(R u117 Z2836 117),Z6961,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4040 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1432 96),(R Z4934 u15 15),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2242,(R (R Z5544 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R (R Z7226 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z791,(R (R (R Z4331 u42 42) u91 91) u106 106),Z791,Z791⟩,⟨(R u65 Z1689 65),(R Z5038 u15 15),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,Z5748,Z2495,Z2495⟩,⟨Z3337,(R (R Z7485 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3641,(R (R Z7796 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u86 Z1115 86),Z4732,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1950,(R Z5326 u91 91),Z1950,Z1950⟩,⟨(R u53 Z2726 53),Z6749,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),(R Z4846 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2065,(R Z5449 u91 91),Z2065,Z2065⟩,⟨Z2895,(R (R Z7015 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z587 68),(R Z4088 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1499 u77 77) u125 125),(R (R Z4955 u15 15) u91 91),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2278,Z5574,Z2278,Z2278⟩,⟨Z3052,(R (R (R Z7291 u64 64) u111 111) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z873,(R (R Z4384 u42 42) u106 106),Z873,Z873⟩,⟨Z1761,Z5199,Z1761,Z1761⟩,⟨Z2576,(R (R Z5772 u42 42) u106 106),Z2576,Z2576⟩,⟨Z3385,Z7578,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3697,(R (R Z7842 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1137,(R (R Z4769 u78 78) u91 91),Z1137,Z1137⟩,⟨Z1975,Z5359,Z1975,Z1975⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6817 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨Z1328,(R (R (R Z4867 u42 42) u78 78) u106 106),Z1328,Z1328⟩,⟨(R u57 Z2097 57),(R (R (R Z5472 u42 42) u91 91) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2922 57),(R Z7079 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z660,Z4234,Z660,Z660⟩,⟨Z1566,(R Z4974 u15 15),Z1566,Z1566⟩,⟨Z2363,(R (R Z5668 u42 42) u106 106),Z2363,Z2363⟩,⟨(R Z3103 u128 128),(R Z7366 u77 77),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z950,Z4528,Z950,Z950⟩,⟨Z1813,Z5228,Z1813,Z1813⟩,⟨Z2635,(R (R Z5788 u42 42) u106 106),Z2635,Z2635⟩,⟨Z3443,(R (R Z7666 u64 64) u128 128),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R (R Z7684 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z968 u91 91),(R (R Z4562 u42 42) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1818,(R (R Z5248 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2649,Z5805,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z172 68),Z3726,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u68 Z172 68)⟩,⟨Z1156,(R Z4777 u78 78),Z1156,Z1156⟩,⟨Z1982,Z5364,Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z6844,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,(R Z4883 u78 78),Z1335,Z1335⟩,⟨(R u121 Z2125 121),(R Z5479 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z665,Z4250,Z665,Z665⟩,⟨(R u96 Z1583 96),(R Z4991 u15 15),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u109 Z2377 109),Z5674,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3158,(R (R (R Z7387 u64 64) u77 77) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,Z7734,(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z4587 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R (R Z5276 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2689,Z5855,Z2689,Z2689⟩⟩,⟨⟨(R Z251 u22 22),Z3775,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1181,(R (R Z4799 u78 78) u91 91),Z1181,Z1181⟩,⟨(R Z2024 u111 111),Z5387,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2809 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z517,(R Z4008 u78 78),Z517,Z517⟩,⟨Z1394,(R Z4903 u78 78),Z1394,Z1394⟩,⟨Z2223,Z5523,Z2223,Z2223⟩,⟨(R u57 Z2953 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4306,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R u96 Z1646 96),(R (R (R Z5015 u15 15) u42 42) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2463,(R (R Z5715 u42 42) u106 106),Z2463,Z2463⟩,⟨(R Z3234 u64 64),Z7451,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),Z4692,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5311,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2710,(R (R Z6710 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z328,Z3823,Z328,Z328⟩,⟨(R u86 Z1224 86),(R Z4819 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2045,(R Z5420 u91 91),Z2045,Z2045⟩,⟨(R u117 Z2847 117),Z6976,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4056 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,(R Z4940 u15 15),Z1447,Z1447⟩,⟨Z2252,(R (R Z5549 u42 42) u106 106),Z2252,Z2252⟩,⟨(R u57 Z3012 57),Z7250,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4354 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1706,(R Z5045 u15 15),Z1706,Z1706⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z5754 u42 42) u106 106),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3353,Z7513,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,(R (R Z7817 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u86 Z1121 86),(R (R Z4739 u15 15) u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1961,Z5333,Z1961,Z1961⟩,⟨(R u53 Z2736 53),(R Z6775 u77 77),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3863,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z4855 u78 78),Z1302,Z1302⟩,⟨Z2071,(R Z5459 u91 91),Z2071,Z2071⟩,⟨(R Z2907 u128 128),(R (R (R Z7035 u64 64) u111 111) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z607,(R Z4116 u15 15),Z607,Z607⟩,⟨Z1519,(R (R Z4961 u15 15) u91 91),Z1519,Z1519⟩,⟨(R Z2291 u106 106),Z5585,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3086,(R Z7303 u77 77),Z3086,Z3086⟩⟩,⟨⟨(R u86 Z897 86),Z4406,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1771,(R Z5211 u91 91),Z1771,Z1771⟩,⟨Z2601,(R (R Z5777 u42 42) u106 106),Z2601,Z2601⟩,⟨Z3415,Z7614,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R (R Z7696 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R Z4567 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z5261,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,Z5814,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1162,(R Z4783 u78 78),Z1162,Z1162⟩,⟨Z1995,Z5370,Z1995,Z1995⟩,⟨(R u117 Z2781 117),(R Z6853 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3963,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R Z4889 u78 78),Z1339,Z1339⟩,⟨Z2190,(R Z5492 u91 91),Z2190,Z2190⟩,⟨(R u121 Z2936 121),Z7119,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z669,Z4258,Z669,Z669⟩,⟨Z1593,(R Z4997 u15 15),Z1593,Z1593⟩,⟨Z2406,Z5678,Z2406,Z2406⟩,⟨(R Z3182 u64 64),(R (R (R (R Z7396 u64 64) u77 77) u111 111) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R (R Z7740 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z4615,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z5283,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2695,Z5864,Z2695,Z2695⟩⟩,⟨⟨(R Z276 u78 78),Z3784,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1207 u32 32),(R (R Z4804 u78 78) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2028 u111 111),Z5398,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2819 53),(R Z6930 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z526,(R Z4016 u78 78),Z526,Z526⟩,⟨Z1409,(R Z4925 u15 15),Z1409,Z1409⟩,⟨Z2235,(R (R Z5532 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u121 Z2976 121),(R (R Z7169 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4313 u91 91),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R (R Z5019 u15 15) u42 42) u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2472,Z5723,Z2472,Z2472⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7467 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,(R (R Z7781 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1103 86),Z4704,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1937,(R Z5316 u91 91),Z1937,Z1937⟩,⟨Z2716,Z6733,Z2716,Z2716⟩⟩,⟨⟨Z333,Z3829,Z333,Z333⟩,⟨(R u57 Z1242 57),(R Z4825 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,(R Z5425 u91 91),Z2053,Z2053⟩,⟨Z2878,Z6990,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4064 u15 15) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1470,(R Z4947 u15 15),Z1470,Z1470⟩,⟨(R Z2266 u42 42),Z5556,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3026 121),(R (R Z7264 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4363 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z5053 u15 15),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5758 u42 42) u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3372,(R (R Z7538 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3684,(R (R Z7829 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u86 Z1126 86),(R (R Z4744 u15 15) u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1966,Z5339,Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z6783,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,(R (R (R Z4859 u42 42) u78 78) u106 106),Z1313,Z1313⟩,⟨Z2077,(R (R (R Z5464 u42 42) u91 91) u106 106),Z2077,Z2077⟩,⟨(R Z2911 u128 128),(R Z7058 u77 77),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z653,Z4198,Z653,Z653⟩,⟨(R u86 Z1531 86),(R (R Z4965 u15 15) u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5658,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3093,(R (R (R Z7331 u64 64) u77 77) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z914,Z4418,Z914,Z914⟩,⟨Z1787,(R Z5218 u91 91),Z1787,Z1787⟩,⟨Z2608,(R (R Z5781 u42 42) u106 106),Z2608,Z2608⟩,⟨Z3422,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,(R (R Z7722 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R (R Z4578 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z5267,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,Z5839,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z208 65),Z3754,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,(R Z4788 u78 78),Z1172,Z1172⟩,⟨Z2002,(R (R Z5375 u42 42) u106 106),Z2002,Z2002⟩,⟨(R u117 Z2785 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3986 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1346,(R Z4894 u78 78),Z1346,Z1346⟩,⟨Z2196,(R Z5501 u91 91),Z2196,Z2196⟩,⟨(R u121 Z2943 121),(R Z7134 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z736,Z4272,Z736,Z736⟩,⟨(R u96 Z1633 96),(R Z5003 u15 15),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z5704,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7424,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,(R (R Z7753 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z4668,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),Z5294,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2700,(R (R Z6098 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R Z303 u15 15),Z3791,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u86 Z1212 86),(R (R Z4809 u78 78) u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2033,Z5406,Z2033,Z2033⟩,⟨(R u117 Z2833 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4032 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1419 u32 32),(R Z4930 u15 15),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2239,Z5539,Z2239,Z2239⟩,⟨(R Z2998 u106 106),(R (R Z7201 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4327 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1659,(R Z5025 u15 15),Z1659,Z1659⟩,⟨(R Z2479 u64 64),Z5737,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3319,(R (R Z7478 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3635,(R Z7791 u111 111),(R u4 Z143 4)⟩,⟨(R u86 Z1110 86),Z4722,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1946,(R Z5322 u91 91),Z1946,Z1946⟩,⟨(R u53 Z2722 53),(R Z6745 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3837,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R Z4843 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,(R Z5430 u91 91),Z2059,Z2059⟩,⟨(R Z2884 u64 64),(R (R Z7000 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4084 u15 15) u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1496 u77 77) u125 125),(R Z4951 u15 15),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨Z2274,Z5568,Z2274,Z2274⟩,⟨(R u121 Z3037 121),(R (R Z7286 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4374,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5194,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5769 u42 42) u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3380,Z7568,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,(R (R Z7836 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1132,(R (R Z4748 u15 15) u78 78),Z1132,Z1132⟩,⟨Z1972,Z5356,Z1972,Z1972⟩,⟨(R u117 Z2747 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3878,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,(R (R (R Z4864 u42 42) u78 78) u106 106),Z1322,Z1322⟩,⟨Z2081,(R (R (R Z5469 u42 42) u91 91) u106 106),Z2081,Z2081⟩,⟨(R u57 Z2918 57),Z7072,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z657,(R (R Z4216 u42 42) u106 106),Z657,Z657⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z4970 u15 15),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R Z5665 u42 42) u106 106),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨(R Z3100 u128 128),(R Z7358 u77 77),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z940,Z4480,Z940,Z940⟩,⟨Z1796,Z5224,Z1796,Z1796⟩,⟨Z2613,(R (R Z5785 u42 42) u106 106),Z2613,Z2613⟩,⟨Z3428,(R (R Z7651 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R (R Z7729 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R Z4583 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),(R (R Z5272 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2677,Z5846,Z2677,Z2677⟩⟩,⟨⟨Z228,Z3759,Z228,Z228⟩,⟨Z1177,(R Z4793 u78 78),Z1177,Z1177⟩,⟨Z2010,(R (R Z5380 u42 42) u106 106),Z2010,Z2010⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6880 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z3991 u78 78) u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1361,(R Z4898 u78 78),Z1361,Z1361⟩,⟨Z2210,(R Z5507 u91 91),Z2210,Z2210⟩,⟨(R u57 Z2947 57),(R Z7142 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z4291,(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R u96 Z1638 96),(R Z5010 u15 15),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2456,(R (R Z5711 u42 42) u106 106),Z2456,Z2456⟩,⟨Z3211,Z7444,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,(R (R Z7762 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4682,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1909 117),Z5305,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2705,(R (R Z6490 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z317,Z3800,Z317,Z317⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4814 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2040,Z5414,Z2040,Z2040⟩,⟨(R u117 Z2843 117),(R Z6968 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4044 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1433 96),(R Z4935 u15 15),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2247,(R (R Z5545 u42 42) u106 106),Z2247,Z2247⟩,⟨(R u57 Z3002 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 Z792 96),(R Z4342 u91 91),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u65 Z1692 65),(R Z5041 u15 15),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z5749,Z2498,Z2498⟩,⟨Z3339,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3642,(R (R Z7802 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u86 Z1116 86),(R (R Z4734 u15 15) u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1951,Z5328,Z1951,Z1951⟩,⟨(R u53 Z2728 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3859,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R Z4848 u78 78),Z1288,Z1288⟩,⟨Z2066,(R Z5452 u91 91),Z2066,Z2066⟩,⟨Z2897,(R (R Z7021 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z589 68),(R Z4100 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R (R (R (R Z4956 u15 15) u42 42) u91 91) u106 106),Z1500,Z1500⟩,⟨Z2285,Z5575,Z2285,Z2285⟩,⟨Z3072,(R (R Z7292 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R Z885 u22 22),Z4394,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1762 u106 106),Z5201,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,(R (R Z5773 u42 42) u106 106),Z2581,Z2581⟩,⟨Z3386,(R (R Z7587 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3703,(R (R Z7845 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1143,(R Z4770 u78 78),Z1143,Z1143⟩,⟨Z1976,Z5360,Z1976,Z1976⟩,⟨Z2753,Z6821,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1329,(R Z4869 u78 78),Z1329,Z1329⟩,⟨(R u57 Z2099 57),(R Z5474 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2926 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z661,Z4241,Z661,Z661⟩,⟨Z1568,(R Z4975 u15 15),Z1568,Z1568⟩,⟨Z2364,(R (R Z5669 u42 42) u106 106),Z2364,Z2364⟩,⟨(R Z3104 u128 128),(R (R (R Z7369 u64 64) u77 77) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z956,Z4548,Z956,Z956⟩,⟨Z1814,Z5231,Z1814,Z1814⟩,⟨Z2639,Z5797,Z2639,Z2639⟩,⟨Z3445,(R (R Z7672 u64 64) u128 128),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3472,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u1 Z9 1)⟩,⟨(R Z969 u91 91),(R (R Z4563 u42 42) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1822 4),Z5251,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z5806,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z173 68),Z3727,(R (R Z7851 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1158,(R Z4780 u78 78),Z1158,Z1158⟩,⟨Z1984,Z5366,Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R Z6845 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3894 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z4885 u78 78),Z1336,Z1336⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5480 u91 91),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2932 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,Z4252,Z666,Z666⟩,⟨(R u96 Z1587 96),(R (R (R Z4992 u15 15) u42 42) u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u109 Z2382 109),Z5675,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7391 u64 64) u77 77) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7735,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z4588 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z5278,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2691,Z5858,Z2691,Z2691⟩⟩,⟨⟨(R Z254 u22 22),Z3776,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1182,(R (R Z4801 u78 78) u91 91),Z1182,Z1182⟩,⟨(R Z2025 u111 111),Z5388,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2810 53),Z6904,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4009 u42 42) u78 78) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1398,(R Z4921 u15 15),Z1398,Z1398⟩,⟨Z2224,Z5525,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z7164 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,Z4308,Z758,Z758⟩,⟨(R u96 Z1649 96),(R (R (R Z5016 u15 15) u42 42) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2465,(R (R Z5716 u42 42) u106 106),Z2465,Z2465⟩,⟨(R Z3235 u64 64),(R (R Z7452 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R (R Z7768 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),Z4694,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,Z5312,Z1924,Z1924⟩,⟨Z2713,Z6716,Z2713,Z2713⟩⟩,⟨⟨Z329,Z3826,Z329,Z329⟩,⟨(R u96 Z1226 96),(R Z4822 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2046,(R (R (R Z5421 u42 42) u91 91) u106 106),Z2046,Z2046⟩,⟨(R u117 Z2848 117),(R Z6979 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4058 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1450,(R Z4941 u15 15),Z1450,Z1450⟩,⟨Z2259,(R (R Z5550 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u57 Z3013 57),Z7252,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z806 u78 78),(R Z4358 u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1712,(R Z5048 u15 15),Z1712,Z1712⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z5755 u42 42) u106 106),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3355,(R (R Z7521 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,(R (R Z7822 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u86 Z1123 86),(R (R Z4740 u15 15) u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1962,Z5334,Z1962,Z1962⟩,⟨(R u117 Z2737 117),(R Z6777 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,(R Z4856 u78 78),Z1305,Z1305⟩,⟨Z2072,(R Z5460 u91 91),Z2072,Z2072⟩,⟨Z2908,(R (R Z7036 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z620 u15 15),Z4190,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1527 96),(R (R Z4962 u15 15) u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2292 u106 106),Z5586,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3087,(R (R Z7304 u77 77) u111 111),Z3087,Z3087⟩⟩,⟨⟨(R u86 Z901 86),Z4410,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1773,(R (R (R Z5212 u42 42) u91 91) u106 106),Z1773,Z1773⟩,⟨Z2602,(R (R Z5778 u42 42) u106 106),Z2602,Z2602⟩,⟨Z3417,(R (R Z7617 u64 64) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,(R (R Z7704 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R Z4570 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z5263,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,Z5815,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z186 1),Z3749,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,(R (R Z4784 u78 78) u91 91),Z1163,Z1163⟩,⟨Z1998,Z5371,Z1998,Z1998⟩,⟨(R u117 Z2782 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z440,(R (R Z3976 u15 15) u78 78),Z440,Z440⟩,⟨Z1340,(R Z4890 u78 78),Z1340,Z1340⟩,⟨Z2191,(R Z5493 u91 91),Z2191,Z2191⟩,⟨(R u121 Z2937 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z670,Z4269,Z670,Z670⟩,⟨Z1595,(R Z4998 u15 15),Z1595,Z1595⟩,⟨Z2407,Z5679,Z2407,Z2407⟩,⟨Z3183,(R (R (R Z7397 u64 64) u77 77) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R (R Z7747 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),Z4616,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z5284,Z1871,Z1871⟩,⟨Z2697,Z5871,Z2697,Z2697⟩⟩,⟨⟨Z281,Z3786,Z281,Z281⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4806 u78 78) u91 91),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2029 u111 111),Z5399,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2820 53),(R (R (R Z6931 u64 64) u77 77) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z532,(R Z4023 u78 78),Z532,Z532⟩,⟨Z1410,(R Z4926 u15 15),Z1410,Z1410⟩,⟨(R Z2236 u111 111),Z5533,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2977 121),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4314 u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R (R Z5020 u15 15) u42 42) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2475 u64 64),Z5724,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7468,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,(R (R Z7786 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1104 86),Z4706,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1939,(R (R (R Z5317 u42 42) u91 91) u106 106),Z1939,Z1939⟩,⟨Z2717,Z6734,Z2717,Z2717⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z4838 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,(R Z5427 u91 91),Z2055,Z2055⟩,⟨(R Z2880 u64 64),(R (R Z6991 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4068 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1472,(R Z4948 u15 15),Z1472,Z1472⟩,⟨Z2267,Z5557,Z2267,Z2267⟩,⟨(R u121 Z3027 121),(R (R Z7277 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4364 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1736 u42 42),(R Z5054 u15 15),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5759 u42 42) u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3373,(R (R Z7556 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3686,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u68 Z161 68)⟩,⟨(R u86 Z1127 86),(R (R Z4745 u15 15) u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1968,Z5352,Z1968,Z1968⟩,⟨(R u117 Z2742 117),Z6787,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,(R (R (R Z4861 u42 42) u78 78) u106 106),Z1315,Z1315⟩,⟨Z2078,(R (R (R Z5466 u42 42) u91 91) u106 106),Z2078,Z2078⟩,⟨(R u57 Z2914 57),(R Z7062 u77 77),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z654,Z4206,Z654,Z654⟩,⟨(R u86 Z1535 86),(R Z4967 u15 15),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),Z5660,(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨Z3094,(R (R (R Z7342 u64 64) u77 77) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z917,Z4420,Z917,Z917⟩,⟨Z1788,(R Z5219 u91 91),Z1788,Z1788⟩,⟨Z2609,(R (R Z5782 u42 42) u106 106),Z2609,Z2609⟩,⟨Z3424,(R (R Z7632 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7724 u111 111),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R Z4579 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),(R (R Z5268 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,Z5841,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z213 65),Z3756,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1174,(R (R (R Z4789 u42 42) u78 78) u106 106),Z1174,Z1174⟩,⟨Z2004,(R (R Z5376 u42 42) u106 106),Z2004,Z2004⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6868 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3988 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1347,(R Z4895 u78 78),Z1347,Z1347⟩,⟨Z2198,(R Z5504 u91 91),Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z7135,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z737,(R (R Z4274 u42 42) u106 106),Z737,Z737⟩,⟨(R u96 Z1634 96),(R Z5005 u15 15),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2425 u15 15) u45 45),Z5705,(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7428,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3577,(R Z7756 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),Z4672,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),Z5296,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,Z6109,Z2701,Z2701⟩⟩,⟨⟨(R Z306 u15 15),Z3792,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 Z1213 96),(R (R Z4810 u78 78) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2035,Z5407,Z2035,Z2035⟩,⟨(R u117 Z2834 117),Z6957,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4036 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1420 u32 32),(R Z4932 u15 15),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2240 u111 111),Z5540,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2999,(R (R Z7214 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4329 u42 42) u91 91) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1663 1),(R Z5026 u15 15),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,Z5741,Z2491,Z2491⟩,⟨Z3331,(R (R Z7482 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3637,(R (R Z7793 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u86 Z1113 86),Z4724,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1947,(R Z5323 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2724 53),Z6746,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3841,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z4844 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,(R (R (R Z5444 u42 42) u91 91) u106 106),Z2061,Z2061⟩,⟨(R Z2885 u64 64),Z7007,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4085 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1497 u77 77) u125 125),(R (R Z4952 u15 15) u91 91),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨Z2275,Z5570,Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R Z7287 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z859,Z4378,Z859,Z859⟩,⟨Z1750,Z5196,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5770 u42 42) u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R Z7575 u111 111),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3692,(R (R Z7839 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1134,(R (R Z4749 u15 15) u78 78),Z1134,Z1134⟩,⟨Z1973,Z5357,Z1973,Z1973⟩,⟨(R u117 Z2748 117),Z6798,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3879,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1326,(R (R (R Z4865 u42 42) u78 78) u106 106),Z1326,Z1326⟩,⟨Z2082,(R (R (R Z5470 u42 42) u91 91) u106 106),Z2082,Z2082⟩,⟨(R u57 Z2920 57),Z7076,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z658,Z4228,Z658,Z658⟩,⟨Z1553,(R Z4972 u15 15),Z1553,Z1553⟩,⟨Z2348,(R (R Z5666 u42 42) u106 106),Z2348,Z2348⟩,⟨(R Z3101 u128 128),(R (R Z7359 u77 77) u111 111),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z941,Z4510,Z941,Z941⟩,⟨Z1799,(R (R Z5225 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2623,(R (R Z5786 u42 42) u106 106),Z2623,Z2623⟩,⟨Z3430,(R Z7657 u111 111),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z4584 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R (R Z5273 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2680,Z5848,Z2680,Z2680⟩⟩,⟨⟨Z243,Z3761,Z243,Z243⟩,⟨Z1178,(R Z4795 u78 78),Z1178,Z1178⟩,⟨Z2013,(R (R Z5381 u42 42) u106 106),Z2013,Z2013⟩,⟨Z2806,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z493,(R (R Z3992 u78 78) u91 91),Z493,Z493⟩,⟨Z1363,(R Z4899 u78 78),Z1363,Z1363⟩,⟨Z2214,(R Z5508 u91 91),Z2214,Z2214⟩,⟨(R u57 Z2948 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z4294,(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨(R u96 Z1640 96),(R Z5011 u15 15),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2458,(R (R Z5712 u42 42) u106 106),Z2458,Z2458⟩,⟨Z3231,Z7447,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R Z7763 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4683,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5308,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2706,(R (R Z6670 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨Z321,Z3801,Z321,Z321⟩,⟨(R u86 Z1221 86),(R Z4815 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2041,Z5415,Z2041,Z2041⟩,⟨(R u117 Z2844 117),Z6969,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4048 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1438 96),(R Z4936 u15 15),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2248,(R (R Z5546 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u57 Z3003 57),Z7238,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z793,(R Z4344 u91 91),Z793,Z793⟩,⟨(R u65 Z1694 65),(R Z5042 u15 15),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5750,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3341,(R (R Z7488 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3644,(R (R Z7807 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u86 Z1117 86),(R (R Z4735 u15 15) u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1954,Z5329,Z1954,Z1954⟩,⟨(R u53 Z2729 53),(R Z6764 u77 77),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3860,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1294,(R (R (R Z4849 u42 42) u78 78) u106 106),Z1294,Z1294⟩,⟨Z2067,(R (R (R Z5454 u42 42) u91 91) u106 106),Z2067,Z2067⟩,⟨Z2901,(R (R Z7026 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z590 68),(R Z4104 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1506,(R (R Z4957 u15 15) u91 91),Z1506,Z1506⟩,⟨Z2287,Z5582,Z2287,Z2287⟩,⟨(R Z3073 u64 64),(R Z7297 u77 77),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4396,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1764 u106 106),Z5206,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2582,(R (R Z5774 u42 42) u106 106),Z2582,Z2582⟩,⟨Z3390,Z7588,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3719,(R Z7846 u111 111),(R u68 Z169 68)⟩,⟨Z1146,(R Z4772 u78 78),Z1146,Z1146⟩,⟨Z1977,Z5361,Z1977,Z1977⟩,⟨(R u53 Z2754 53),Z6823,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1330,(R Z4870 u78 78),Z1330,Z1330⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z5476 u91 91),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u57 Z2927 57),Z7086,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z662,Z4242,Z662,Z662⟩,⟨Z1571,(R Z4976 u15 15),Z1571,Z1571⟩,⟨Z2368,(R (R Z5670 u42 42) u106 106),Z2368,Z2368⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7381 u77 77),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z964 u91 91),Z4549,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1815,Z5232,Z1815,Z1815⟩,⟨Z2645,Z5798,Z2645,Z2645⟩,⟨Z3446,(R (R Z7677 u64 64) u128 128),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3475,(R (R Z7687 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z970,(R (R Z4564 u42 42) u106 106),Z970,Z970⟩,⟨(R u4 Z1825 4),Z5256,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,Z5809,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z174 68),Z3729,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u68 Z174 68)⟩,⟨Z1160,(R Z4781 u78 78),Z1160,Z1160⟩,⟨Z1986,Z5368,Z1986,Z1986⟩,⟨(R u53 Z2761 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3895 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R Z4887 u78 78),Z1337,Z1337⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5489 u91 91),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2933 121),Z7108,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z667,(R Z4253 u91 91),Z667,Z667⟩,⟨(R u96 Z1588 96),(R Z4993 u15 15),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2388,Z5676,Z2388,Z2388⟩,⟨(R Z3180 u64 64),(R (R Z7392 u77 77) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z7736,(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z4596,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),Z5281,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2693,Z5859,Z2693,Z2693⟩⟩,⟨⟨(R u86 Z264 86),Z3778,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1192,(R (R Z4802 u78 78) u91 91),Z1192,Z1192⟩,⟨Z2026,Z5389,Z2026,Z2026⟩,⟨(R u53 Z2817 53),Z6910,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R Z4010 u42 42) u78 78) u106 106),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1403,(R (R Z4922 u15 15) u91 91),Z1403,Z1403⟩,⟨Z2225,Z5528,Z2225,Z2225⟩,⟨(R u121 Z2973 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z771,Z4310,Z771,Z771⟩,⟨(R u96 Z1653 96),(R (R (R Z5017 u15 15) u42 42) u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2467,Z5721,Z2467,Z2467⟩,⟨Z3237,(R Z7458 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R (R Z7775 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z4698,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1929,(R Z5313 u91 91),Z1929,Z1929⟩,⟨Z2714,(R (R Z6730 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨Z330,Z3827,Z330,Z330⟩,⟨(R u96 Z1228 96),(R Z4823 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2050,(R Z5422 u91 91),Z2050,Z2050⟩,⟨Z2857,Z6980,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z563 4),(R Z4060 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1459,(R (R (R Z4942 u15 15) u42 42) u106 106),Z1459,Z1459⟩,⟨Z2261,Z5552,Z2261,Z2261⟩,⟨(R u57 Z3014 57),(R Z7254 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z811,(R Z4361 u91 91),Z811,Z811⟩,⟨Z1724,(R Z5049 u15 15),Z1724,Z1724⟩,⟨(R Z2506 u128 128),(R (R Z5756 u42 42) u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3357,Z7522,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3682,(R Z7824 u111 111),(R u4 Z158 4)⟩,⟨(R u86 Z1124 86),(R (R (R (R Z4741 u15 15) u42 42) u78 78) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1963,Z5336,Z1963,Z1963⟩,⟨(R u117 Z2738 117),(R (R (R Z6778 u64 64) u77 77) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,(R Z4857 u78 78),Z1310,Z1310⟩,⟨Z2073,(R Z5461 u91 91),Z2073,Z2073⟩,⟨(R Z2909 u128 128),(R (R Z7052 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4194 u91 91),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z4963 u15 15) u91 91),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2293,(R (R Z5653 u42 42) u106 106),Z2293,Z2293⟩,⟨Z3088,(R (R (R Z7306 u64 64) u77 77) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u86 Z903 86),Z4414,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1777,(R Z5213 u91 91),Z1777,Z1777⟩,⟨Z2605,(R (R Z5779 u42 42) u106 106),Z2605,Z2605⟩,⟨Z3418,(R (R Z7622 u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,(R (R Z7711 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R (R Z4572 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z5265,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,Z5816,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z202 65),Z3750,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,(R Z4785 u78 78),Z1165,Z1165⟩,⟨Z2000,Z5372,Z2000,Z2000⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6857,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z461,(R Z3982 u78 78),Z461,Z461⟩,⟨Z1342,(R Z4891 u78 78),Z1342,Z1342⟩,⟨Z2193,(R Z5497 u91 91),Z2193,Z2193⟩,⟨(R u121 Z2938 121),Z7128,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z671,Z4270,Z671,Z671⟩,⟨Z1599,(R Z4999 u15 15),Z1599,Z1599⟩,⟨Z2409,Z5692,Z2409,Z2409⟩,⟨Z3204,(R (R Z7410 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,Z7749,(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z4656,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5292,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2698,Z5969,Z2698,Z2698⟩⟩,⟨⟨Z291,Z3787,Z291,Z291⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z4807 u78 78) u91 91),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2030,Z5401,Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4024 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1415 u32 32),(R (R (R Z4927 u15 15) u42 42) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2237 u111 111),Z5535,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2979 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4315 u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5022 u15 15),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2477 u64 64),Z5734,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7473 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3632,(R Z7788 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1105 86),Z4714,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1942,(R Z5318 u91 91),Z1942,Z1942⟩,⟨Z2718,Z6738,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z335 4),Z3833,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z4839 u42 42) u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2056,(R Z5428 u91 91),Z2056,Z2056⟩,⟨(R Z2881 u64 64),(R Z6998 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4076 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,(R Z4949 u15 15),Z1473,Z1473⟩,⟨(R Z2268 u42 42),Z5558,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3028 121),(R (R Z7282 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4366 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1738 u42 42),(R Z5055 u15 15),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5760 u42 42) u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3375,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3689,(R (R Z7832 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u86 Z1128 86),(R (R Z4746 u15 15) u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1970,(R (R Z5353 u42 42) u106 106),Z1970,Z1970⟩,⟨(R u117 Z2744 117),Z6789,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R (R (R Z4862 u42 42) u78 78) u106 106),Z1316,Z1316⟩,⟨Z2079,(R (R (R Z5467 u42 42) u91 91) u106 106),Z2079,Z2079⟩,⟨(R u57 Z2916 57),(R Z7066 u77 77),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z655,Z4210,Z655,Z655⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z4968 u15 15),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),Z5662,(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨Z3098,(R (R (R Z7352 u64 64) u77 77) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z935,(R (R Z4474 u42 42) u106 106),Z935,Z935⟩,⟨Z1789,(R Z5220 u91 91),Z1789,Z1789⟩,⟨Z2610,(R (R Z5783 u42 42) u106 106),Z2610,Z2610⟩,⟨Z3425,(R (R Z7642 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R (R Z7726 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R Z4580 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),(R (R Z5270 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,Z5842,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z214 65),Z3757,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,(R Z4790 u78 78),Z1175,Z1175⟩,⟨Z2007,(R (R Z5378 u42 42) u106 106),Z2007,Z2007⟩,⟨(R u117 Z2787 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z3989 u78 78) u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1349,(R Z4896 u78 78),Z1349,Z1349⟩,⟨Z2202,(R Z5505 u91 91),Z2202,Z2202⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7136 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z739,(R (R Z4275 u42 42) u106 106),Z739,Z739⟩,⟨(R u96 Z1635 96),(R Z5007 u15 15),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2454,(R (R Z5708 u42 42) u106 106),Z2454,Z2454⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7433 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3579,(R (R Z7758 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),Z4674,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5297,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2703,(R (R Z6166 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z315,Z3794,Z315,Z315⟩,⟨(R u96 Z1216 96),(R (R Z4811 u78 78) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2038,Z5410,Z2038,Z2038⟩,⟨(R u117 Z2835 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z546,(R Z4038 u78 78),Z546,Z546⟩,⟨(R u96 Z1431 96),(R Z4933 u15 15),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2241 u111 111),(R (R Z5542 u42 42) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3000 57),Z7217,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z4330 u42 42) u91 91) u106 106),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u1 Z1668 1),(R Z5028 u15 15),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2493,Z5746,Z2493,Z2493⟩,⟨Z3335,(R Z7483 u111 111),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3639,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1114 86),Z4730,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1948,(R Z5325 u91 91),Z1948,Z1948⟩,⟨(R u53 Z2725 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z4845 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2064,(R Z5445 u91 91),Z2064,Z2064⟩,⟨Z2891,(R (R Z7008 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z586 68),(R Z4087 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1498 u77 77) u125 125),(R (R Z4954 u15 15) u91 91),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2276,Z5571,Z2276,Z2276⟩,⟨(R Z3050 u91 91),(R (R Z7289 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z864,(R (R Z4382 u42 42) u106 106),Z864,Z864⟩,⟨(R Z1760 u106 106),(R (R Z5198 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,(R (R Z5771 u42 42) u106 106),Z2560,Z2560⟩,⟨Z3384,(R (R Z7577 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3696,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u68 Z166 68)⟩,⟨Z1135,(R (R Z4750 u15 15) u78 78),Z1135,Z1135⟩,⟨Z1974,Z5358,Z1974,Z1974⟩,⟨(R u117 Z2751 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z384,Z3880,Z384,Z384⟩,⟨Z1327,(R (R (R Z4866 u42 42) u78 78) u106 106),Z1327,Z1327⟩,⟨Z2083,(R (R (R Z5471 u42 42) u91 91) u106 106),Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z7077,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z659,Z4230,Z659,Z659⟩,⟨Z1564,(R Z4973 u15 15),Z1564,Z1564⟩,⟨Z2362,(R (R Z5667 u42 42) u106 106),Z2362,Z2362⟩,⟨Z3102,(R (R (R Z7361 u64 64) u77 77) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z944,(R (R Z4516 u42 42) u106 106),Z944,Z944⟩,⟨Z1808,Z5226,Z1808,Z1808⟩,⟨Z2634,(R (R Z5787 u42 42) u106 106),Z2634,Z2634⟩,⟨Z3441,(R (R Z7659 u64 64) u128 128),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R (R Z7732 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R Z4585 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R (R Z5274 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,Z5849,Z2681,Z2681⟩⟩,⟨⟨(R Z249 u22 22),Z3762,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1179,(R Z4796 u78 78),Z1179,Z1179⟩,⟨Z2016,Z5385,Z2016,Z2016⟩,⟨(R u53 Z2807 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z3994 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1364,(R Z4900 u78 78),Z1364,Z1364⟩,⟨Z2217,Z5521,Z2217,Z2217⟩,⟨(R u57 Z2950 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z4298,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R u96 Z1643 96),(R (R (R Z5012 u15 15) u42 42) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2459,(R (R Z5713 u42 42) u106 106),Z2459,Z2459⟩,⟨(R Z3232 u64 64),Z7449,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,(R (R Z7765 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4686,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1913 117),Z5309,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2707,(R (R Z6685 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨Z322,Z3803,Z322,Z322⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2042,Z5416,Z2042,Z2042⟩,⟨(R u117 Z2845 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4054 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1439 96),(R (R Z4937 u15 15) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2249,(R (R Z5547 u42 42) u106 106),Z2249,Z2249⟩,⟨(R u57 Z3010 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u96 Z794 96),(R Z4346 u91 91),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u65 Z1698 65),(R Z5043 u15 15),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u111 111),Z5751,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3351,(R (R Z7500 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,(R (R Z7814 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u86 Z1118 86),(R (R (R Z4736 u15 15) u78 78) u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1957,(R (R Z5330 u42 42) u106 106),Z1957,Z1957⟩,⟨(R u53 Z2732 53),(R Z6767 u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,(R Z4850 u78 78),Z1299,Z1299⟩,⟨Z2068,(R Z5455 u91 91),Z2068,Z2068⟩,⟨Z2904,(R (R Z7030 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z592 68),(R Z4112 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,(R (R Z4959 u15 15) u91 91),Z1507,Z1507⟩,⟨(R Z2289 u106 106),Z5583,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3074 u64 64),(R Z7301 u77 77),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z888,Z4398,Z888,Z888⟩,⟨Z1765,Z5207,Z1765,Z1765⟩,⟨Z2598,(R (R Z5775 u42 42) u106 106),Z2598,Z2598⟩,⟨Z3412,(R (R Z7596 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3721,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u68 Z170 68)⟩,⟨Z1151,(R (R (R Z4774 u42 42) u78 78) u106 106),Z1151,Z1151⟩,⟨Z1979,Z5362,Z1979,Z1979⟩,⟨(R u53 Z2755 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R Z4873 u78 78),Z1331,Z1331⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5477 u91 91),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2928 57),Z7087,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z663,Z4246,Z663,Z663⟩,⟨(R u96 Z1581 96),(R Z4977 u15 15),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2370 u42 42) u45 45),(R (R Z5671 u42 42) u106 106),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7382 u64 64) u77 77) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z966,Z4551,Z966,Z966⟩,⟨Z1816,Z5233,Z1816,Z1816⟩,⟨Z2646,Z5800,Z2646,Z2646⟩,⟨Z3469,(R Z7679 u111 111),Z3469,Z3469⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35558 ok35558)
