import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s30448 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522861) (lf 90119) (lf 90119)) (node (lf 105014166282391) (lf 1144014369366392860) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860077) (lf 1130481581190922252) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890961569) (lf 693632413309550606) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1646737) (lf 3318163) (lf 1646737) (lf 1646737)) (node (lf 8486322024707295297670) (lf 9371972897029367824414) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393151171) (lf 137998776270870) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056429) (lf 8117423157731438084116) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 927828393717252126) (lf 9731956877) (lf 9731956877)) (node (lf 8707709976289488437388) (lf 9297996782744185028662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551622) (lf 124806381568048) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129454063665) (lf 7010609509406131847194) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563942553) (lf 16107044871) (lf 14563942553) (lf 14563942553)) (node (lf 12416606357) (lf 125358687682646) (lf 12416606357) (lf 12416606357)) (node (lf 118211594469526) (lf 6051198665889813790732) (lf 118211594469526) (lf 118211594469526)) (node (lf 140204511707326) (lf 846773492338098224) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 1008918473160097820) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216672815) (lf 1022398488803180558) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280644) (lf 103363622961166) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476885643) (lf 3441003) (lf 11476885643) (lf 11476885643)) (node (lf 11879653541) (lf 139649520484396) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 1022425977399590938) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 6789122477532624715798) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 1026915279751708679) (lf 14161207443) (lf 14161207443)) (node (lf 105015240155303) (lf 9298194941127789690934) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434513) (lf 1130512370738184252) (lf 62127843434513) (lf 62127843434513)) (node (lf 811091) (lf 6936768493214165762080) (lf 811091) (lf 811091))) (node (node (lf 120409073868939) (lf 1035941173053407310) (lf 120409073868939) (lf 120409073868939)) (node (lf 31339772698647) (lf 126459138850916) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272265) (lf 693631313797922828) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 104465953177656) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3260741) (lf 1613957) (lf 1613957)) (node (lf 11476983971) (lf 1080989262411497500) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196298398) (lf 1022435872199081998) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 131407143297191) (lf 6936669407425293664276) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745452195) (lf 8264979110216524578862) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 1022424878290599968) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 7969849206241004863510) (lf 16980484269) (lf 16980484269))) (node (node (lf 84022336846697872777953286) (lf 1035927978913873974) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 8265069188806141919290) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 15235317828) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7969849211738563002400) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569883) (lf 1080987063388209157) (lf 51131384569883) (lf 51131384569883)) (node (lf 828762948696850582) (lf 8412724216084984234060) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126020317460381850) (lf 6936768482219049484300) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326223) (lf 8117450202418946539582) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335889) (lf 3342673) (lf 335889) (lf 335889)) (node (lf 56628540153895) (lf 117658348077086) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758931139) (lf 1022425976996937748) (lf 13758931139) (lf 13758931139)) (node (lf 15638241449) (lf 8117306064141126238228) (lf 15638241449) (lf 15638241449))) (node (node (lf 6420178585566483398790) (lf 229381) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318390292621) (lf 8265069182209072152622) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 1044959919126413348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194319) (lf 8117288053041151606810) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410071) (lf 14362001413) (lf 3825410071) (lf 3825410071)) (node (lf 1080961229026328720) (lf 119860458373196) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 120960776175764) (lf 15235481688) (lf 120960776175764) (lf 120960776175764)) (node (lf 2056379) (lf 103365099356196) (lf 2056379) (lf 2056379))) (node (node (lf 18144022454287) (lf 1008893184392282140) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550600218) (lf 9371927891819419615318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305037) (lf 9395896332) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 990910671452045392) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 155659) (lf 155659)) (node (lf 105014032031887) (lf 13690830876) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091067) (lf 1022405085738827788) (lf 16980091067) (lf 16980091067)) (node (lf 15101296800) (lf 720654011073822734) (lf 15101296800) (lf 15101296800))) (node (node (lf 7379454317793767374980) (lf 3424613) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 100067101294636) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 16845553686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056431) (lf 108861583835156) (lf 2056431) (lf 2056431))) (node (node (lf 11879456909) (lf 1080950779503951879) (lf 11879456909) (lf 11879456909)) (node (lf 34637904994319) (lf 119858981978166) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 1044959919931719728) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990184) (lf 8117423161029972967450) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 32437673631771) (lf 16912539772) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685090981) (lf 139652339056726) (lf 12685090981) (lf 12685090981)) (node (lf 12691792317210438467608) (lf 7010429357724455305228) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523849841) (lf 8117423173124600873008) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1597579) (lf 3309881) (lf 1597579) (lf 1597579)) (node (lf 10625756950164750401552) (lf 1008919572671741980) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105015911309487) (lf 1022401787338113038) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132933) (lf 108861181181966) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637815465) (lf 8486421102795223040044) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 1130524463084568602) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 90170020102166) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 11678048302) (lf 1220629) (lf 1220629)) (node (lf 131403519221903) (lf 113262180548666) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461298454544) (lf 1130522266342981692) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056419) (lf 8117360113933724549152) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952621706) (lf 1135020364855738446) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 93696104730989123407855654) (lf 131956831289446) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191374874) (lf 6125039685380314759180) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3227913) (lf 120958627840056) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3375437) (lf 319495) (lf 319495)) (node (lf 55528357437477) (lf 1135039055815114780) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 15234875406) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 7969687075554907602964) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550758539) (lf 113261375242286) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 1022438072430329888) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 108861718052886) (lf 7584211047) (lf 7584211047))) (node (node (lf 118208171548823) (lf 1144014369970962486) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124826914795094032) (lf 9298122885732774887482) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564352149) (lf 1022438074980466758) (lf 14564352149) (lf 14564352149)) (node (lf 1900728) (lf 107762877497376) (lf 1900728) (lf 1900728))) (node (node (lf 33537319477261) (lf 1144039658738401380) (lf 33537319477261) (lf 33537319477261)) (node (lf 1405154423445192728) (lf 9372081008709192351820) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332555816989) (lf 96766418878476) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293461) (lf 118760007204926) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88859811084653856798556166) (lf 126454441230366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369576645) (lf 15234924564) (lf 15369576645) (lf 15369576645)) (node (lf 893027) (lf 7010555462912068419604) (lf 893027) (lf 893027))) (node (node (lf 7600842271574514024582) (lf 113258757996572) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390243469) (lf 9298140893534214635566) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1022421580158320678) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 8117315074638915878938) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 14630821978) (lf 5972893717) (lf 5972893717)) (node (lf 3959873587) (lf 138552156323916) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 15235514460) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389500989) (lf 8117360117232259432486) (lf 8389500989) (lf 8389500989))) (node (node (lf 34636831121423) (lf 1135001672419213340) (lf 34636831121423) (lf 34636831121423)) (node (lf 105016045559963) (lf 9298239994716249522262) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232520908) (lf 6493920524759159963662) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3244321) (lf 15570108496) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 855771900802187406) (lf 15033171996) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564735) (lf 1022420478901846028) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 91268994875406) (lf 827491) (lf 827491))) (node (node (lf 1812062219) (lf 3408231) (lf 1812062219) (lf 1812062219)) (node (lf 7046766629) (lf 113261241024556) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 1022407285701640218) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 1044916484390387732) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 1144001175831429150) (lf 1812111379) (lf 1812111379)) (node (lf 91276186993368266130636814) (lf 131953610063926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130855776895118) (lf 1130512370469748792) (lf 130855776895118) (lf 130855776895118)) (node (lf 132507124957360) (lf 972862187813601306) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 50031738740763) (lf 17046757502) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442500260) (lf 131956025983066) (lf 103366442500260) (lf 103366442500260)) (node (lf 1777879) (lf 81373255860236) (lf 1777879) (lf 1777879)) (node (lf 1729451534465237088) (lf 990888681219424304) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 1144031961552699420) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866543) (lf 1022408384407977998) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062977070778040484) (lf 5903633724897170210836) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 95117487743115) (lf 3424627) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959791659) (lf 9371909854331165917228) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 1022407286104293408) (lf 15638012101) (lf 15638012101)) (node (lf 16175177957) (lf 6936768487716607623190) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268876947) (lf 1080959575597105159) (lf 10268876947) (lf 10268876947)) (node (lf 131403384938639) (lf 125356808634426) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586579) (lf 16845865020) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 8117396142730743578656) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 1035945571099918422) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107957911) (lf 139654083887216) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 7010483400919983849484) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 108864268189756) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3408207) (lf 1368199) (lf 1368199)) (node (lf 15369281699) (lf 100066161770526) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 1022401787740766228) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404901) (lf 6789122476433113088020) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 96216999387275) (lf 3473791) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538393350181) (lf 126455514972206) (lf 33538393350181) (lf 33538393350181)) (node (lf 8043708269824413548682) (lf 1044959918857977888) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 127553416003606) (lf 8523735143) (lf 8523735143))) (node (node (lf 6715326495144419672198) (lf 927843786880041018) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 9371927876426256826426) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832836805) (lf 124809065988176) (lf 14832836805) (lf 14832836805)) (node (lf 2056315) (lf 1044923081460154400) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 1144040758115811430) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515703) (lf 8265123242996786741326) (lf 1515703) (lf 1515703)) (node (lf 68725987057741) (lf 7305757406889440149516) (lf 68725987057741) (lf 68725987057741)) (node (lf 3277079) (lf 108864805060676) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3293529) (lf 1384583) (lf 1384583)) (node (lf 127005875314855) (lf 7600977379558972555294) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687899719) (lf 1022407285433204758) (lf 56630687899719) (lf 56630687899719)) (node (lf 909387) (lf 96766955749396) (lf 909387) (lf 909387))) (node (node (lf 3288473615) (lf 126452897726492) (lf 3288473615) (lf 3288473615)) (node (lf 103915460010125) (lf 9371954891426951331886) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 1130512369261789222) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 7231916395095520575514) (lf 1974385) (lf 1974385))) (node (node (lf 10268893333) (lf 15301640197) (lf 10268893333) (lf 10268893333)) (node (lf 1466515) (lf 123159127523406) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 5903597691702104670220) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105000063196) (lf 8117423167627042734118) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 34636696838159) (lf 918829986595848220) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911211163) (lf 9371972930014716657754) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555800609) (lf 6124994650483552600078) (lf 53332555800609) (lf 53332555800609)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 18144022470681) (lf 16912449564) (lf 18144022470681) (lf 18144022470681)) (node (lf 34638576082975) (lf 1022435872064864268) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859779) (lf 96766553096206) (lf 1859779) (lf 1859779))) (node (node (lf 13624254603) (lf 3539303) (lf 13624254603) (lf 13624254603)) (node (lf 11342766245) (lf 125355869110316) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 1022420479841370138) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023323630321834) (lf 693636811356061718) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 11543830572) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943849737030778894) (lf 8486466144289054965814) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434573) (lf 15235219512) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 118757591285786) (lf 958515) (lf 958515))) (node (node (lf 102815008776331) (lf 1080976068271767559) (lf 102815008776331) (lf 102815008776331)) (node (lf 103366442385556) (lf 126458870415456) (lf 103366442385556) (lf 103366442385556)) (node (lf 14564384921) (lf 6493947545257412608012) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 8560280138883256778800) (lf 3293443) (lf 3293443)))) (node (node (node (lf 565253) (lf 3162431) (lf 565253) (lf 565253)) (node (lf 123156108083344) (lf 1026943867054456860) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551833759) (lf 1130506870092955662) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563847118798918) (lf 82473304375316) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 1022420480244023328) (lf 6107537483) (lf 6107537483)) (node (lf 16980484325) (lf 846759198686937110) (lf 16980484325) (lf 16980484325))) (node (node (lf 47830836387863) (lf 927841587856785462) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781442908838841073806) (lf 139650460008506) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728659) (lf 15235268670) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 7969840204539308245024) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537051025429) (lf 1144031962022789206) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015642841239) (lf 9298086866831360507980) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020867820241098) (lf 87970325725196) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162383) (lf 1044938474622943292) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204807) (lf 3178833) (lf 204807) (lf 204807)) (node (lf 15369347237) (lf 8855274911780210950174) (lf 15369347237) (lf 15369347237)) (node (lf 11953832472922519257092) (lf 1022413882368851988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257865) (lf 7969714097152671875092) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911371) (lf 3309953) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307651596) (lf 7600977388355065577518) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 1022425978070679588) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 6936696432321592819738) (lf 8523735087) (lf 8523735087))) (node (node (lf 7896026205551422750854) (lf 13691297868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833297) (lf 9371972912422530613306) (lf 132503030833297) (lf 132503030833297)) (node (lf 120960776290500) (lf 1859664) (lf 120960776290500) (lf 120960776290500)) (node (lf 1007675) (lf 7010510435711887654948) (lf 1007675) (lf 1007675))) (node (node (lf 85837127663781805736280076) (lf 783713199668314140) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515673) (lf 9298194954321929224270) (lf 1515673) (lf 1515673)) (node (lf 15101305051) (lf 8117423153333391573004) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 120959433146436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384581) (lf 3440987) (lf 1384581) (lf 1384581)) (node (lf 6715398561535624495238) (lf 9371909846634584522782) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98530627489893313900199942) (lf 855766399216762902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 7010609506107596963860) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 10603446277) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 9298239972726016966702) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097415308) (lf 1022438072832983078) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194641) (lf 96767358402586) (lf 7584194641) (lf 7584194641))) (node (node (lf 10805780629) (lf 15436128358) (lf 10805780629) (lf 10805780629)) (node (lf 12550824099) (lf 138552290541646) (lf 12550824099) (lf 12550824099)) (node (lf 118761685926086) (lf 8117206980551277395980) (lf 118761685926086) (lf 118761685926086)) (node (lf 2089087) (lf 118758396592166) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615255) (lf 1008901980485435420) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224218816401005428890) (lf 9298240000213807661152) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288977) (lf 8117243010447808053262) (lf 6510288977) (lf 6510288977)) (lf 3309863))))) (node (node (node (node (node (lf 155655) (lf 3408175) (lf 155655) (lf 155655)) (node (lf 105014166282383) (lf 12482723868) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 1022398488668962828) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101296856) (lf 8117261024846317568014) (lf 15101296856) (lf 15101296856))) (node (node (lf 1384601) (lf 3514795) (lf 1384601) (lf 1384601)) (node (lf 1384489) (lf 9372026940224896368670) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 1022435872735952918) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941707) (lf 104463537258516) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 963857190736281630) (lf 10805715087) (lf 10805715087)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 1022438073504071728) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7583965233) (lf 846761397710192666) (lf 7583965233) (lf 7583965233))) (node (node (lf 14564139161) (lf 16107233392) (lf 14564139161) (lf 14564139161)) (node (lf 12685041829) (lf 126458199326806) (lf 12685041829) (lf 12685041829)) (node (lf 1777753) (lf 6493920523659648335884) (lf 1777753) (lf 1777753)) (node (lf 17114808510) (lf 8117414165925346115632) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884652056) (lf 1035940071326973980) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 69823216672799) (lf 1130484879860072462) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076773038304280612) (lf 8117423154432903200782) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624369291) (lf 3457387) (lf 13624369291) (lf 13624369291)) (node (lf 12416524453) (lf 7600977387255553949740) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 124804905173018) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 720658409120333846) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013756563) (lf 1080958476085460999) (lf 12013756563) (lf 12013756563)) (node (lf 97318524477583) (lf 9371981917422762115126) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 124807186874428) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 7010555469509138186272) (lf 811059) (lf 811059))) (node (node (lf 837756402512576650) (lf 1080977169192976462) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307680295) (lf 131956697071716) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272217) (lf 7969687071156861091852) (lf 15101272217) (lf 15101272217)) (node (lf 3383707) (lf 108863999754296) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 12013854883) (lf 1144039658134208540) (lf 12013854883) (lf 12013854883)) (node (lf 1144019321196232862) (lf 1130522263255973902) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1071984270166999238) (lf 7010456383720266088468) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 12550791339) (lf 9297996778346138517550) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 1022425977802244128) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 8117423158830949711894) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517438318590189256710) (lf 1080963973643681799) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688749) (lf 8855364999165921312826) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 1044959921273897028) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 8117423164328507850784) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888187405) (lf 1080987063388209159) (lf 18143888187405) (lf 18143888187405)) (node (lf 855785096552431766) (lf 8855446073854818779212) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1810525) (lf 7010555458514021908492) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 108864402407486) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335897) (lf 3424599) (lf 335897) (lf 335897)) (node (lf 56628003266595) (lf 119857371365406) (lf 56628003266595) (lf 56628003266595)) (node (lf 125907840311491) (lf 124804502519828) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145161) (lf 8117315071340380995604) (lf 16175145161) (lf 16175145161))) (node (node (lf 7600770206283894702214) (lf 1089564) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 8486430111093989425198) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 1022413883576811558) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 87971265249306) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893719) (lf 14362386518) (lf 5972893719) (lf 5972893719)) (node (lf 1080961229026295952) (lf 123158993305676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 16846094424) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 8117423166527531106340) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121435) (lf 1144001175226662940) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178115550791936065562) (lf 8486511197877514797142) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980386013) (lf 1044912086343876620) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 14496235600) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286731) (lf 3522863) (lf 286731) (lf 286731)) (node (lf 105014031999119) (lf 13825064988) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021037) (lf 1022407284762116108) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101264032) (lf 8117288046444081840142) (lf 15101264032) (lf 15101264032))) (node (node (lf 1138699) (lf 3457381) (lf 1138699) (lf 1138699)) (node (lf 7046766631) (lf 102266124582956) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 1044959918186889238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 972858889278717972) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 1080950781048127518) (lf 11879587985) (lf 11879587985)) (node (lf 34637770743847) (lf 123157516910646) (lf 34637770743847) (lf 34637770743847)) (node (lf 130855776895174) (lf 1022420481854636088) (lf 130855776895174) (lf 130855776895174)) (node (lf 1085498367919587504) (lf 104463939911706) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 50029859676187) (lf 17046683653) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685090965) (lf 123159932829786) (lf 12685090965) (lf 12685090965)) (node (lf 1549291054346862616) (lf 666609716033650700) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 8523849825) (lf 104465416306736) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1335443) (lf 3326265) (lf 1335443) (lf 1335443)) (node (lf 123705863954585) (lf 1026933971449659420) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309471) (lf 1022405085873045518) (lf 105015911309471) (lf 105015911309471)) (node (lf 130307766132901) (lf 9530114062) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637881001) (lf 9371864818334892130348) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 15234973722) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 6494001593950499291158) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182728842672787832836) (lf 927837189810274350) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 96218744414351) (lf 117660227125306) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901350691461164236816) (lf 1022438074309378108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056403) (lf 96767761055776) (lf 2056403) (lf 2056403))) (node (node (lf 981886983751221386) (lf 1144027563976278094) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 93696104730989123407855638) (lf 138553901154406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191309338) (lf 6493974566855176880140) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3260681) (lf 8117423179721670639676) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3457357) (lf 581639) (lf 581639)) (node (lf 10773096719422698307588) (lf 1144052852273938460) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13356277955) (lf 16845488142) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 8117261028144852451348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6862972516324592599178) (lf 117659421818926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197963) (lf 1130524463487221792) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 10066984982) (lf 8523751535) (lf 8523751535))) (node (node (lf 100615985488019) (lf 12482723845) (lf 100615985488019) (lf 100615985488019)) (node (lf 11216124826914660876304) (lf 9371909862027747311674) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832787653) (lf 15235334214) (lf 14832787653) (lf 14832787653)) (node (lf 1769656) (lf 108862389141536) (lf 1769656) (lf 1769656))) (node (node (lf 51129505521677) (lf 1080990361923141639) (lf 51129505521677) (lf 51129505521677)) (node (lf 1405154423445192728) (lf 8043744299713359953998) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 68725718605901) (lf 8560081960708442816524) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162391) (lf 120959030493246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1106053) (lf 3211609) (lf 1106053) (lf 1106053)) (node (lf 127004935774371) (lf 131951999451166) (lf 127004935774371) (lf 127004935774371)) (node (lf 15369609413) (lf 1044959918052671508) (lf 15369609413) (lf 15369609413)) (node (lf 893003) (lf 792714903646765076) (lf 893003) (lf 893003))) (node (node (lf 1187857) (lf 117656804573212) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 9371927869829187059758) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1130507971215212582) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 6789194537325686030362) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825475609) (lf 14630838362) (lf 3825475609) (lf 3825475609)) (node (lf 1499315) (lf 139651667968076) (lf 1499315) (lf 1499315)) (node (lf 12618104419557713788998) (lf 16846127196) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389369917) (lf 96768163708966) (lf 8389369917) (lf 8389369917))) (node (node (lf 17044242358287) (lf 1144008871808172060) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399648923) (lf 9372026971011221946454) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 666610815545278478) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 120960775323736) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771900802154638) (lf 15301640220) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148527) (lf 1022421578413490188) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 6936768483318561112078) (lf 843875) (lf 843875))) (node (node (lf 9597722763) (lf 3424615) (lf 9597722763) (lf 9597722763)) (node (lf 3825606697) (lf 117659287601196) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 1022408385213284378) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 118757188632596) (lf 2056395) (lf 2056395))) (node (node (lf 1812127763) (lf 11543085061) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 138550679928886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130855776862350) (lf 124806918438968) (lf 130855776862350) (lf 130855776862350)) (node (lf 132506990739632) (lf 990876586591518746) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 85232590831888008332066826) (lf 927853682484691020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103366442500244) (lf 138553095848026) (lf 103366442500244) (lf 103366442500244)) (node (lf 123709622509769) (lf 6124994649384040972300) (lf 123709622509769) (lf 123709622509769)) (node (lf 211114689265776) (lf 11811815472) (lf 211114689265776) (lf 211114689265776)))) (node (node (node (lf 106501) (lf 3473723) (lf 106501) (lf 106501)) (node (lf 123156108132504) (lf 1008926169741606940) (lf 123156108132504) (lf 123156108132504)) (node (lf 140200551866527) (lf 1130494775464869902) (lf 140200551866527) (lf 140200551866527)) (node (lf 1044961022799544484) (lf 6789077440436839301140) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 3959808043) (lf 8855446056262632734764) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 1022408385615937568) (lf 15638143177) (lf 15638143177)) (node (lf 16980517101) (lf 792716003158392854) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220755) (lf 1080959577141149742) (lf 1220755) (lf 1220755)) (node (lf 131404458745999) (lf 126456320278586) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761491) (lf 1044959920737026108) (lf 1761491) (lf 1761491)) (node (lf 1728691) (lf 101165807632416) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 1080981565829988359) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015777091751) (lf 139654889193596) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733439131) (lf 720652911562194956) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244301) (lf 972880879511273532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3440975) (lf 1630343) (lf 1630343)) (node (lf 11611218085) (lf 8264961087021922041886) (lf 11611218085) (lf 11611218085)) (node (lf 14161633475) (lf 1022405086275698708) (lf 14161633475) (lf 14161633475)) (node (lf 15638257893) (lf 6936696429023057936404) (lf 15638257893) (lf 15638257893))) (node (node (lf 96217938927759) (lf 3506559) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941055082509) (lf 131953073193006) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1022408385884373028) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 6051252716781923729434) (lf 7449927759) (lf 7449927759))) (node (node (lf 7895918115861830975622) (lf 1080966172666970119) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 8855446063959214129210) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832836757) (lf 138003205521488) (lf 14832836757) (lf 14832836757)) (node (lf 1024123) (lf 8117540257918819696672) (lf 1024123) (lf 1024123))) (node (node (lf 51131384569877) (lf 1144040758250029158) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416639145) (lf 9298140911126400680014) (lf 12416639145) (lf 12416639145)) (node (lf 53332555702301) (lf 846753701128798220) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293463) (lf 13153992772) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3342681) (lf 1646727) (lf 1646727)) (node (lf 127005338427555) (lf 8265060166213724373022) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834057990211) (lf 1022408384944848918) (lf 47834057990211) (lf 47834057990211)) (node (lf 909355) (lf 8560081965106489327636) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 131948911755271) (lf 5435957263) (lf 5435957263)) (node (lf 130303739076749) (lf 8855473078959908634670) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 124805710479398) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210993) (lf 7305703371390492999706) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805780631) (lf 15301910628) (lf 10805780631) (lf 10805780631)) (node (lf 12550856883) (lf 125358150811726) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 6124958620587021942796) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105000063164) (lf 104464745218086) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10551816850933027127318) (lf 927837185984806940) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9224227824150620029098) (lf 9298239996915272777818) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321745) (lf 6493929531958414721038) (lf 6510321745) (lf 6510321745)) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 18144022470673) (lf 17046683676) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216705583) (lf 1022438071088152588) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 101164599672846) (lf 1859747) (lf 1859747))) (node (node (lf 10403045515) (lf 3309929) (lf 10403045515) (lf 10403045515)) (node (lf 11879653543) (lf 126455380754476) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 1130506870898262042) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 8117261029244364079126) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 918828887084204039) (lf 14161191059) (lf 14161191059)) (node (lf 97318524510375) (lf 9371927874227233570870) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412361) (lf 1044959920468590648) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 120956614574106) (lf 974947) (lf 974947))) (node (node (lf 120407194820747) (lf 1144026464464650316) (lf 120407194820747) (lf 120407194820747)) (node (lf 1499191) (lf 131956428636256) (lf 1499191) (lf 1499191)) (node (lf 1843417) (lf 6789095450437302304780) (lf 1843417) (lf 1843417)) (node (lf 3416479) (lf 127555160834096) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3350935) (lf 1155205) (lf 1155205)) (node (lf 2617548835) (lf 1080987063388209180) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 1130511268139532302) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798886) (lf 5903651739295679725588) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918813498284261508) (lf 3375485) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11611234467) (lf 8264961095818015064110) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 1130506871300915232) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 8117414151631694954518) (lf 15906676941) (lf 15906676941))) (node (node (lf 47832447000599) (lf 963870384875814966) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651726) (lf 7600977394952135344186) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 1044959920871243838) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 8117414157129253093408) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129237069845) (lf 1144031962157006934) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015642742935) (lf 8265123241897275113548) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020867820241050) (lf 90169349013516) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244303) (lf 8117540273311982485564) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335879) (lf 3211601) (lf 335879) (lf 335879)) (node (lf 8412490009117514285188) (lf 9371783745845017919518) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 1022418280415428628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 8117288049742616723476) (lf 15638257833) (lf 15638257833))) (node (node (lf 113810124955787) (lf 3342721) (lf 113810124955787) (lf 113810124955787)) (node (lf 90673421238057828838834188) (lf 8265060175009817395246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 124805576261668) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 7010483408616565243930) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 13825064965) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 9298239979323086733370) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 120960776290452) (lf 2056272) (lf 120960776290452) (lf 120960776290452)) (node (lf 2072827) (lf 8117360116132747804708) (lf 2072827) (lf 2072827))) (node (node (lf 85837127663780156267462668) (lf 819741997224149020) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 9371981930616901648462) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 104463000387596) (lf 123709890977997) (lf 123709890977997)) (node (lf 3522845) (lf 13288210502) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646725) (lf 3473755) (lf 1646725) (lf 1646725)) (node (lf 8486285992611741450374) (lf 8265123216608507674654) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393167559) (lf 1022425977131155478) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 846758099175309332) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 10604290078) (lf 3288604689) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 9372026949020989390894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 16845684774) (lf 1695823) (lf 1695823)) (node (lf 7584194609) (lf 8560081968405024210970) (lf 7584194609) (lf 7584194609))) (node (node (lf 12416393365) (lf 15436144742) (lf 12416393365) (lf 12416393365)) (node (lf 12550824083) (lf 139651802185806) (lf 12550824083) (lf 12550824083)) (node (lf 118761685926038) (lf 78074720927756) (lf 118761685926038) (lf 118761685926038)) (node (lf 8523800687) (lf 120957419880486) (lf 8523800687) (lf 8523800687))) (node (node (lf 88521357615247) (lf 1035923578652311580) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227823600260169882) (lf 9372026976508780085344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 82472901722126) (lf 53332287299617) (lf 53332287299617)) (lf 3375405))))) (node (node (node (node (node (lf 286727) (lf 3440943) (lf 286727) (lf 286727)) (node (lf 87421577519247) (lf 1008908577555300380) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570745373) (lf 1022399588180606988) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709823844512) (lf 84671925010446) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1646745) (lf 3375461) (lf 1646745) (lf 1646745)) (node (lf 2751782949) (lf 9372080983420424912926) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1022438071759241238) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 8117450179329202356244) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 981871589245796382) (lf 11879456911) (lf 11879456911)) (node (lf 34637904994343) (lf 113261912113206) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920480632667160590) (lf 11811971120) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192074417) (lf 8117414153830718210074) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822190145161576596) (lf 16912449541) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685041813) (lf 131955757547606) (lf 12685041813) (lf 12685041813)) (node (lf 12691792317210438467608) (lf 6789068428839538032652) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204511707326) (lf 103365904662576) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1204363) (lf 3227961) (lf 1204363) (lf 1204363)) (node (lf 10625756950164884652048) (lf 1135019264605519900) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216607263) (lf 1022399588314824718) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598382910851810972958756) (lf 104463134605326) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 7453250302387237781643) (lf 3506539) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637749925) (lf 7896125292435443646508) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 1022435873004388378) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 8117288050842128351254) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 11677319173) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155279) (lf 9298239977124063477814) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553310987325458780586000) (lf 138001326407740) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 792721500716531744) (lf 679987) (lf 679987))) (node (node (lf 981871590588432522) (lf 1080977167783411719) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 30239992635415) (lf 138553766936676) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 8117261023746805940236) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 12348686392) (lf 3178761) (lf 3178761)))) (node (node (node (lf 122887) (lf 3260743) (lf 122887) (lf 122887)) (node (lf 8338730055520019054755) (lf 1080990361923141660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019320927797406) (lf 1022438071222370318) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1071984270166999206) (lf 7305604288900155785236) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 43433863553039) (lf 3506557) (lf 43433863553039) (lf 43433863553039)) (node (lf 11745452171) (lf 9371783754641110941742) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 124805307826208) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 104463671476246) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84023517546404981246148614) (lf 1080963975187660854) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11215841098488869093392) (lf 9298086856935755857978) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832836819) (lf 124807857963078) (lf 14832836819) (lf 14832836819)) (node (lf 15638143161) (lf 104464342564896) (lf 15638143161) (lf 15638143161))) (node (node (lf 33537319477269) (lf 1080987064931844192) (lf 33537319477269) (lf 33537319477269)) (node (lf 855784546461073558) (lf 9298167931624653324364) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555817037) (lf 792710505600253964) (lf 53332555817037) (lf 53332555817037)) (node (lf 3227925) (lf 972881979022901310) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598041) (lf 3473751) (lf 598041) (lf 598041)) (node (lf 56628540203047) (lf 123155906297886) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543875) (lf 1022435872601735188) (lf 15369543875) (lf 15369543875)) (node (lf 16175145129) (lf 6789194534027151147028) (lf 16175145129) (lf 16175145129))) (node (node (lf 7600842263877932630150) (lf 1105948) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915460059277) (lf 9298086850338686091310) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 1022420480646676518) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 90170288537626) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 14362402902) (lf 2214797333) (lf 2214797333)) (node (lf 1080961228892078224) (lf 126457528238156) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106587207) (lf 1044959922616074328) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566557) (lf 120957285662756) (lf 8389566557) (lf 8389566557))) (node (node (lf 18144022421519) (lf 11543085084) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124557991190806554) (lf 8855446079352376918102) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218701) (lf 118756651761676) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178785) (lf 14764703824) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 548875) (lf 548875)) (node (lf 720663361889681550) (lf 14362001436) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 16980091053) (lf 1022408384273760268) (lf 16980091053) (lf 16980091053)) (node (lf 123709823844512) (lf 87970459942926) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1006739467) (lf 3506533) (lf 1006739467) (lf 1006739467)) (node (lf 3288670245) (lf 8264979109117012951084) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1022405086678351898) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 990873288056635412) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 1134993976576671774) (lf 1204243) (lf 1204243)) (node (lf 25841409253391) (lf 125356540198966) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813011087502) (lf 1130506872911527992) (lf 113813011087502) (lf 113813011087502)) (node (lf 1085498367919587504) (lf 8117459189826991996954) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 50031738724379) (lf 17046741118) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416491669) (lf 125358956118106) (lf 12416491669) (lf 12416491669)) (node (lf 15101272279) (lf 7969660049559096819724) (lf 15101272279) (lf 15101272279)) (node (lf 8523751521) (lf 8117450194722365145136) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 1035941170838618140) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866551) (lf 1130491476929937422) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307497435301) (lf 118756785979406) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 8265069181109560524844) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 16845586458) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 747680006884605974) (lf 8389500973) (lf 8389500973))) (node (node (lf 1243006692703223812) (lf 963865986829303854) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015105904783) (lf 119859250413626) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 1130524465366270012) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 8560081971703559094304) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 1144027564110495822) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93696104730988573316399126) (lf 139653412798566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 6789122472035066576908) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 104466221613116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1171591) (lf 3490125) (lf 1171591) (lf 1171591)) (node (lf 11611185315) (lf 94568603549726) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 1044959917650018318) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243881) (lf 84672327663636) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81605370651179753903570950) (lf 3408255) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1417261) (lf 119858445107246) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 15235022880) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 118757322850326) (lf 7584211023) (lf 7584211023))) (node (node (lf 118208171532435) (lf 12483338298) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 8265123232001670463546) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832787605) (lf 16845946950) (lf 14832787605) (lf 14832787605)) (node (lf 15571026104) (lf 990879885126402080) (lf 15571026104) (lf 15571026104))) (node (node (lf 51131384602653) (lf 1080990363466727526) (lf 51131384602653) (lf 51131384602653)) (node (lf 171527639466008) (lf 8265105228598277226574) (lf 171527639466008) (lf 171527639466008)) (node (lf 51133398229021) (lf 8117396131735627300876) (lf 51133398229021) (lf 51133398229021)) (node (lf 3211543) (lf 8560280146579838173246) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3227993) (lf 1187975) (lf 1187975)) (node (lf 100617059377319) (lf 138549069316126) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 1022401787874983958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892971) (lf 7969786154746709934100) (lf 892971) (lf 892971))) (node (node (lf 1140973581) (lf 123151744991239) (lf 1140973581) (lf 1140973581)) (node (lf 130304812916909) (lf 8486511175887282241582) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629901) (lf 1022424878693253158) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 6936768489915630878746) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 15033475168) (lf 5972959257) (lf 5972959257)) (node (lf 1532083) (lf 117661569302606) (lf 1532083) (lf 1532083)) (node (lf 12618104419557713788950) (lf 1044959922884509788) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 114852565098911132447113276) (lf 8117414160427787976742) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636696870935) (lf 819750793317302300) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399583387) (lf 8855446081551400173658) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 8117234003248553295886) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293473) (lf 127558113624156) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 1138821) (lf 1138821)) (node (lf 855771350710796430) (lf 15435874332) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576148511) (lf 1022425976460066828) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876195) (lf 792711605111881742) (lf 1876195) (lf 1876195))) (node (node (lf 10403029131) (lf 3457383) (lf 10403029131) (lf 10403029131)) (node (lf 7046832169) (lf 119858310889516) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 1022413882771505178) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 120956211920916) (lf 2056363) (lf 2056363))) (node (node (lf 10134659219) (lf 11543814188) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 139650191573046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 138001057972280) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958563) (lf 10335420442) (lf 958563) (lf 958563))) (node (node (lf 102815008776339) (lf 1008918475777507404) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167016476820) (lf 139652607492186) (lf 101167016476820) (lf 101167016476820)) (node (lf 15101272279) (lf 82472767504396) (lf 15101272279) (lf 15101272279)) (node (lf 211114689265760) (lf 118759067680816) (lf 211114689265760) (lf 211114689265760)))) (node (node (node (lf 172037) (lf 3506491) (lf 172037) (lf 172037)) (node (lf 123156108132496) (lf 1135026961187029020) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015642808479) (lf 1130504671069667342) (lf 105015642808479) (lf 105015642808479)) (node (lf 1062975421309026468) (lf 675621313334919188) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 112711552835723) (lf 3449251) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959775267) (lf 9298167914032467279916) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 1022413883174158368) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 96767089967126) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253525) (lf 12214902838) (lf 1253525) (lf 1253525)) (node (lf 7010555477762724118670) (lf 131953878499386) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1794259) (lf 1022435875420307518) (lf 1794259) (lf 1794259)) (node (lf 137454121795762) (lf 7010609512704666730528) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 51129505521691) (lf 1080981567373705302) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015777091735) (lf 8043708269816829296716) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733373595) (lf 7969714092754625363980) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 990895278289190972) (lf 3260685) (lf 3260685)))) (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 125905692598437) (lf 102265185058846) (lf 125905692598437) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 1022407285298987028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175145191) (lf 7010483405318030360596) (lf 16175145191) (lf 16175145191))) (node (node (lf 113810124972175) (lf 3539327) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538393350157) (lf 138550143057966) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140421) (lf 1022421580024102948) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 6493974574551758274586) (lf 7449927727) (lf 7449927727))) (node (node (lf 7896026202252887867526) (lf 1135009369739460666) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849681) (lf 9298167921729048674362) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564237461) (lf 124809334456400) (lf 14564237461) (lf 14564237461)) (node (lf 1040507) (lf 118757993938976) (lf 1040507) (lf 1040507))) (node (node (lf 51131384569869) (lf 1144046255204073477) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416639129) (lf 9371927887421373104206) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 8117414146134136815628) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162395) (lf 1044942872669454404) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187973) (lf 3359067) (lf 1187973) (lf 1187973)) (node (lf 127005875298467) (lf 9371864810638310735902) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 1022420479572934678) (lf 56630687883331) (lf 56630687883331)) (node (lf 811083) (lf 7969822183543728963604) (lf 811083) (lf 811083))) (node (node (lf 2214731789) (lf 131950455947292) (lf 2214731789) (lf 2214731789)) (node (lf 130304812884109) (lf 9298194936729743179822) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097464460) (lf 137999850012710) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856716849) (lf 792718202181648410) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393367) (lf 15301927012) (lf 12416393367) (lf 12416393367)) (node (lf 12282388643) (lf 126457662455886) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 6493893502061884063756) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104999932092) (lf 108862791794726) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10551816850933027127310) (lf 963865983540641820) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 9224227824150620029082) (lf 9372081016405773746266) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555735073) (lf 7305586271203111387150) (lf 53332555735073) (lf 53332555735073)) (lf 3227943)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 53328528793629) (lf 927853678659469340) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705567) (lf 15234859020) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 846754800640425998) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3359083) (lf 11476787339) (lf 11476787339)) (node (lf 12416524455) (lf 131952938975276) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 1022421579353014298) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 84672461881366) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 927836090298646572) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155307) (lf 8855446061760190873654) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434569) (lf 1022421581634715708) (lf 62127843434569) (lf 62127843434569)) (node (lf 974931) (lf 8117306070738196004896) (lf 974931) (lf 974931))) (node (node (lf 120409073901723) (lf 963883579015348302) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930791) (lf 138553498501216) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777865) (lf 6936669403027247153164) (lf 1777865) (lf 1777865)) (node (lf 3482023) (lf 8117414170323392626744) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 11208532131) (lf 1135030259721961500) (lf 11208532131) (lf 11208532131)) (node (lf 860289795624386718) (lf 1022425976594284558) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563297027211302) (lf 6493947549655459119124) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550774955) (lf 102266258800686) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 1022421579755667488) (lf 6107521035) (lf 6107521035)) (node (lf 15906676909) (lf 103364159832086) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830836371475) (lf 981884783385329718) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715618958) (lf 8265060181606887161914) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 1022425980218163268) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 103364830920736) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537051025421) (lf 1008926172358901850) (lf 33537051025421) (lf 33537051025421)) (node (lf 855785096552530086) (lf 8855419052257054507084) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1126020867820175514) (lf 8117315066942334484492) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260687) (lf 118759872987196) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598023) (lf 3244369) (lf 598023) (lf 598023)) (node (lf 1368103) (lf 112160789856286) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 1022420479438716948) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175145189) (lf 87970862596116) (lf 16175145189) (lf 16175145189))) (node (node (lf 113811198697611) (lf 131950321729543) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318390292645) (lf 7896134300734210031662) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827885064449117683724) (lf 1022438072698765348) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194343) (lf 720660608143589402) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910037) (lf 13825515598) (lf 1677910037) (lf 1677910037)) (node (lf 1080961229026328744) (lf 9372026955618059157562) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118761350267028) (lf 127558583386192) (lf 118761350267028) (lf 118761350267028)) (node (lf 2089211) (lf 96768029491236) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 837756396002066460) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 9298239990318203011150) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 107761535320076) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 118760544075846) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1253521) (lf 3490139) (lf 1253521) (lf 1253521)) (node (lf 8486322021408760414342) (lf 9371927861033094037534) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127007486189767) (lf 1130512368188047382) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958125) (lf 8117414150532183326740) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 10604306462) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 102266795671606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 1044959919260631078) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584161873) (lf 828746999200677914) (lf 7584161873) (lf 7584161873))) (node (node (lf 14563877013) (lf 16107044869) (lf 14563877013) (lf 14563877013)) (node (lf 12685090995) (lf 119861129461846) (lf 12685090995) (lf 12685090995)) (node (lf 972895731106496662) (lf 5682263784414951669772) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902529086) (lf 828759093828583472) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282395) (lf 837769590141796380) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 9371981942711529554020) (lf 1548349) (lf 1548349)) (node (lf 6510288929) (lf 5903651735997144842254) (lf 6510288929) (lf 6510288929)) (lf 3391789))))) (node (node (node (node (node (lf 548871) (lf 3457327) (lf 548871) (lf 548871)) (node (lf 105014032031895) (lf 1144016568389681180) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107373) (lf 1022401787203895308) (lf 12685107373) (lf 12685107373)) (node (lf 123709823844512) (lf 6493974567954688507918) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1646761) (lf 3391845) (lf 1646761) (lf 1646761)) (node (lf 3288670247) (lf 95669054717996) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 15234940950) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 8117459186528457113620) (lf 1958115) (lf 1958115))) (node (node (lf 10805715085) (lf 1035914784774340638) (lf 10805715085) (lf 10805715085)) (node (lf 26941189316623) (lf 117659958689846) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 15235153968) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057856689) (lf 103364428267546) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (node (lf 12013838485) (lf 138552827412566) (lf 12013838485) (lf 12013838485)) (node (lf 1549287205854838808) (lf 6936642381429482881036) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140204511707326) (lf 8560136023695180660784) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1335435) (lf 3277113) (lf 1335435) (lf 1335435)) (node (lf 10625756950164884619280) (lf 1144026463994478620) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11732696719070564040734) (lf 1130485979371716622) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 107598678076771388835266596) (lf 107761669537806) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155085) (lf 3539307) (lf 1155085) (lf 1155085)) (node (lf 12416589993) (lf 8265060173910305767468) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 1022438072027676698) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 87970996813846) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 11678031918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458762415) (lf 112162668904506) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901283135817486237712) (lf 1022435875286089788) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111830139851395718072385586) (lf 7969786161343779700768) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952621714) (lf 1080977169327194190) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191374922) (lf 84671790792716) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3211529) (lf 118759604551736) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 1135033558256893980) (lf 1351717) (lf 1351717)) (node (lf 9371806279240076607646) (lf 1130524462279262222) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1071983720075411622) (lf 693635711844433940) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 25840603750411) (lf 3539325) (lf 25840603750411) (lf 25840603750411)) (node (lf 12550758563) (lf 112161863598126) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 1022435873407041568) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 107762206408726) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 1135007170716205110) (lf 100615985504407) (lf 100615985504407)) (node (lf 11216124826914795126800) (lf 9371873833230728282170) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564352197) (lf 1022435875957178438) (lf 14564352197) (lf 14564352197)) (node (lf 1900760) (lf 8117450185926272122912) (lf 1900760) (lf 1900760))) (node (node (lf 51129505521685) (lf 1080989262411497479) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515577) (lf 9371954907919625748556) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 8117360102938608271372) (lf 68725987057755) (lf 68725987057755)) (node (lf 3277077) (lf 12751339582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598057) (lf 3490135) (lf 598057) (lf 598057)) (node (lf 88858040197222780681601030) (lf 125354929586206) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758963909) (lf 1022438071625023508) (lf 13758963909) (lf 13758963909)) (node (lf 8855486620552901755048) (lf 6936768486617095995412) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842271574581174406) (lf 112159246352412) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915728511141) (lf 9298122879135705120814) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 1130506871703568422) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 6494001596149522546714) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 14630469637) (lf 3825410069) (lf 3825410069)) (node (lf 1466419) (lf 131955086458956) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 14764761180) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566525) (lf 792724799251415078) (lf 8389566525) (lf 8389566525))) (node (node (lf 34636831121431) (lf 1008900880973791260) (lf 34636831121431) (lf 34636831121431)) (node (lf 105016045559979) (lf 9371981935014948159574) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980353229) (lf 120955675049996) (lf 16980353229) (lf 16980353229)) (node (lf 3211553) (lf 1044956066809086032) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 855771900802187414) (lf 14630469660) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 138551150198956) (lf 1022418279878557708) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859683) (lf 8117315068041846112270) (lf 1859683) (lf 1859683))) (node (node (lf 1812045835) (lf 3359079) (lf 1812045835) (lf 1812045835)) (node (lf 3825541157) (lf 112161729380396) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 1130491477735243802) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 9932767252) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 1144001175697211422) (lf 1543675923) (lf 1543675923)) (node (lf 34637770711055) (lf 126456051843126) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071970524325265550) (lf 1022425979412856888) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507124990128) (lf 108861986488346) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 32437673615379) (lf 17046683655) (lf 32437673615379) (lf 32437673615379)) (node (lf 12684927125) (lf 126458467762266) (lf 12684927125) (lf 12684927125)) (node (lf 14564384969) (lf 8117234002149041668108) (lf 14564384969) (lf 14564384969)) (node (lf 8389533793) (lf 108863462883376) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 88521290481808) (lf 1080977167783411740) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911243935) (lf 1022407284896333838) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062977070778040516) (lf 120955809267726) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485291) (lf 9371873825534146887724) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 1044959918455324698) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 91269531746326) (lf 7315497005) (lf 7315497005))) (node (node (lf 1243008891927830532) (lf 1008901983103090734) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 105015105872015) (lf 123157785346106) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 15235252284) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7969822190140798730272) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 1008923973335646294) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107957927) (lf 138554572243056) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388194831515674) (lf 6936696424625011425292) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 8117450201319434911804) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3539277) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 95668115193886) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 1022399588717477908) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960214593576) (lf 6493974571253223391252) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 81605370723237347941498886) (lf 3441023) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941055131685) (lf 123156980039726) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504331) (lf 16845635616) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 120956346138646) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782210711) (lf 12483354682) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526737) (lf 9298140900131284402234) (lf 97318524526737) (lf 97318524526737)) (node (lf 14161584277) (lf 1044959921408114758) (lf 14161584277) (lf 14161584277)) (node (lf 15571026104) (lf 10738073632) (lf 15571026104) (lf 15571026104))) (node (node (lf 33537050976269) (lf 1135033558995271782) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416639145) (lf 9298122896727891165262) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605853) (lf 7010609501709550452748) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227927) (lf 891820483728162884) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3277145) (lf 1253511) (lf 1253511)) (node (lf 127005338443943) (lf 139648580960286) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1022405086409916438) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 8117360107336654782484) (lf 909411) (lf 909411))) (node (node (lf 2214731791) (lf 123154362794012) (lf 2214731791) (lf 2214731791)) (node (lf 130304007577741) (lf 8855446057362144362542) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097464516) (lf 1022425978204897318) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040714415) (lf 7010555466210603302938) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 15033491552) (lf 5973155865) (lf 5973155865)) (node (lf 1466531) (lf 119860592590926) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 15571116136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104127525053) (lf 7231979452087373643814) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 34636696870927) (lf 11677319196) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911276699) (lf 9298167939321234718810) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321753) (lf 81373390077966) (lf 6510321753) (lf 6510321753)) (lf 3326241)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 16107044892) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 124803965648908) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 8117360104038119899150) (lf 1892579) (lf 1892579))) (node (node (lf 11476770955) (lf 3506535) (lf 11476770955) (lf 11476770955)) (node (lf 7046897705) (lf 123156845821996) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 1022418280818081818) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 6493947550754970746902) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 11543085063) (lf 10403094675) (lf 10403094675)) (node (lf 91277957943850287122137102) (lf 8265105215404137693238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 1022438074040942648) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 1044919782925271066) (lf 958547) (lf 958547))) (node (node (lf 120407194820755) (lf 1026932871938015239) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366039732372) (lf 125359358771296) (lf 103366039732372) (lf 103366039732372)) (node (lf 14564384969) (lf 5903651734897633214476) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 120958090969136) (lf 3162371) (lf 3162371)))) (node (node (node (lf 303109) (lf 3522875) (lf 303109) (lf 303109)) (node (lf 1008894837821472912) (lf 1144034160575987740) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551833775) (lf 1022420479036063758) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273252903) (lf 8117243013746342936596) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959775243) (lf 9371981911925203976236) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 1022418281220735008) (lf 5302231115) (lf 5302231115)) (node (lf 16175177901) (lf 101165136543766) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 12214919222) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 138550948364346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728707) (lf 1130524465500487742) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 846764696245076000) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944730714125) (lf 1135024762902249558) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107859607) (lf 8265069198701746569292) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 8117288045344570212364) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 12617121852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 139271) (lf 3490127) (lf 139271) (lf 139271)) (node (lf 15369314469) (lf 8264979101420431556638) (lf 15369314469) (lf 15369314469)) (node (lf 1613893) (lf 1022408384810631188) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 720657309608706068) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113811198713999) (lf 3244417) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538124849165) (lf 139649654702126) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1022424878559035428) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 6789122479731647971354) (lf 8523735119) (lf 8523735119))) (node (node (lf 7896026205551489900678) (lf 13690830853) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833321) (lf 9371954898024021098554) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832672917) (lf 811088) (lf 14832672917) (lf 14832672917)) (node (lf 1007707) (lf 120957017227296) (lf 1007707) (lf 1007707))) (node (node (lf 85837127537679366701088780) (lf 1144046255204073479) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1515689) (lf 8855446074954330406990) (lf 1515689) (lf 1515689)) (node (lf 68725718491165) (lf 103363488743436) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375389) (lf 118760409858116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1253509) (lf 3391835) (lf 1253509) (lf 1253509)) (node (lf 127005875364007) (lf 8265069173412979130398) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687948871) (lf 1130506870629826582) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 8117396136133673811988) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 139646432673799) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 9371981913024715604014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1022435873809694758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 8117360110635189665818) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563877015) (lf 15435874309) (lf 14563877015) (lf 14563877015)) (node (lf 12282388627) (lf 131955220676686) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 639588118269378572) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548160517701820) (lf 11140726822) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551816850382935736334) (lf 981880382318559260) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150619963546) (lf 8855473106447699329120) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321697) (lf 675618014800035854) (lf 6510321697) (lf 6510321697)) (lf 3260711)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 10625473221738958618640) (lf 981896874993221660) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638307647519) (lf 1044959917515800588) (lf 34638307647519) (lf 34638307647519)) (node (lf 57731139018789) (lf 8117414147233648443406) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624270987) (lf 3391851) (lf 13624270987) (lf 13624270987)) (node (lf 15637749927) (lf 138550008840236) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 1130507970409906202) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 6493974572352735019030) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 963864887317676076) (lf 12013723795) (lf 12013723795)) (node (lf 97318524510351) (lf 9371954895824997842998) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 1022424880169648188) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 91270202834976) (lf 974899) (lf 974899))) (node (node (lf 120409073868947) (lf 1008919575289135182) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930775) (lf 139653010145376) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777817) (lf 7010456379322219577356) (lf 1777817) (lf 1777817)) (node (lf 3514795) (lf 8117423177522647384120) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 11476967587) (lf 1144037459110920220) (lf 11476967587) (lf 11476967587)) (node (lf 1144019321196298414) (lf 124804099866638) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 128108608413863) (lf 6789095454835348815892) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611234443) (lf 7600896323561772761134) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 1130507970812559392) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 7305766419586253045782) (lf 16980484301) (lf 16980484301))) (node (node (lf 47832447049751) (lf 1008906381149601846) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959233624260750) (lf 8855355991966666555450) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 124807723745348) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 855771895499833376) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237069837) (lf 1035951068658057312) (lf 51129237069837) (lf 51129237069837)) (node (lf 855785096552530070) (lf 9298140910026889052236) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9224362949183415074970) (lf 6789194529629104635916) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 120958896275516) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204817) (lf 3293521) (lf 204817) (lf 204817)) (node (lf 56628003282983) (lf 113260301500446) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490495683) (lf 1022421578950361108) (lf 13490495683) (lf 13490495683)) (node (lf 15638241481) (lf 7231862348601457147924) (lf 15638241481) (lf 15638241481))) (node (node (lf 113811198828687) (lf 139647037456389) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915728511147) (lf 8043708253324154880046) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947084) (lf 15235055652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734831) (lf 7969714100451206758426) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797335) (lf 13825531982) (lf 2214797335) (lf 2214797335)) (node (lf 8855234388183685070992) (lf 113263388508236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120960373522580) (lf 1022438076188426328) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056411) (lf 8117396144929766834212) (lf 2056411) (lf 2056411))) (node (node (lf 18144022454295) (lf 10603446300) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124558541550665754) (lf 9298140915524447191126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 990868890010124300) (lf 16980353243) (lf 16980353243)) (node (lf 3473695) (lf 120959567364166) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1384593) (lf 3539291) (lf 1384593) (lf 1384593)) (node (lf 8486322024707362447494) (lf 9371954882630858309662) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127008023060679) (lf 124804636737558) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 103364025614356) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 918821194462494750) (lf 5436219409) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 8264979114614571089974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 1022425978875985968) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161841) (lf 8117396139432208695322) (lf 7584161841) (lf 7584161841))) (node (node (lf 12416458905) (lf 16107217008) (lf 12416458905) (lf 12416458905)) (node (lf 12416606373) (lf 123159664394326) (lf 12416606373) (lf 12416606373)) (node (lf 118761685827734) (lf 5903624713299868942348) (lf 118761685827734) (lf 118761685827734)) (node (lf 17114808558) (lf 8117396151526836600880) (lf 17114808558) (lf 17114808558))) (node (node (lf 88521357582479) (lf 12214255644) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064438813) (lf 124807858315334) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510223393) (lf 6493947546356924235790) (lf 6510223393) (lf 6510223393)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p30448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x604896c10b011133ae3968411082e0ef45894947809e0134028805312aa273c1e0850f0da21ce44a389a9082e1df446888ab112a43c42c889b6926f0f44494c75d13221d844a78929083610fc49b826519d525d634489752257197438451138d1234c6331870892eb444c4ba8d30a227444c3b08b30a2272e942018a12961b2e9c3c58b9692eb25d43a59113174a2c343c5859b172d2c363ae8ba692eb444c5d2875d22361d144ba8217161a2e9a65fc26522552c363c5860b172d25d61ec911b0cc60aac88986890e1e0f443ae876112e62c344ba810b06aa10fc65f512b8eba1d8421f912a8fe31fc43d34b0d8eba1d845988ba7082e2c32895c27f19d544a6804881692eb25d404451278b161eae03487ab10dd447e88f87a8a24b128c0b685fb0b16448e295912190da447e459885ca23b0d64044511b8d121c2288cc6950d12413c0449117809a0cfa3f9c8b30fe54456468910321e121f60c1808883531cec29785a910fa220c41a88d307c219cc3be41a7835200940d351138e5219743a483890c614446371833aa21f0f8488485aea21b14ec2288488a2171d5c1b48191202a16a4884c837107a21fa3c0c75d0dca1e02879c74321e5421e3af9086a10b1d6c8424863916a218a7f9c5351fe5215e4418856a05b1d640c685cd2059441e41e8836a20b206c881c8ab1129424633d9091106542363ac8417211944063ac8369082a0f7287fc4870c8543f681188baa1f714bc2d350f9a1461a6284cc613213143de08280e2a1eb1a3c39785bea1e704fc1d650f188ee18e2877c6b30ee543b60da81c71c8543ae25f84eea1d312c40444ffb898614d42ee85be9fef1d847fb83f91ff60de41bd90ac8fab22dc3ea50e78f5601a27fbc7610d2e0b1c1648ff6904b22cc412487190e220a64408828a1cb14bc2b650d38b1a434a3d1c7a30ff5438e35a8708a1c31b8c38748a3914619ea86fc6df0efd42ee35b84c92175437623b8e28a1571d84399837906f642ac2e048bd8a8200c23cdc79b1179436e1618698a1b31d8421886ed0f0d435e06f8510a1ab11ac27750d38a6615ea868c7330ab5433e4658874a19b1d8416481a107f1432e37087088f0b1b7c3c250c981923832863c13f1d89431608e8158a11f1d841b9908ea18706f46ed50c18a6e14e401843618ec243021aec36100fe0d72860c4330f0942fe3b084330f0542f60a783c4a1771b8434c50b98996131c018463d8c2618f285bc6170dce121c323509f897e427a85ac4370f0142ce30b861b04f522763d1889d0cf542c633d88bb119622727fec87d1ffa19b23cfc79f10f942be45f8876a15b133c855c4cd006142a626284c1006140868108876a14f00b40d244538146114c0928030a14b427446750a38c32186c018484b9156212a850c6a30a3212dc05484dea13f1b0c828480b81be0b0c217833a8f3b184c41788330f361e74401889111460c6431e84ff0cf51e863d0880a900b201484ec8b51125426e15783430625227e44f867aa13311dc31e5097912a22ac432509582120d8a83ec77d20fa0c4a849c67b10f6424645588a2a11f10ac1f9500ba0161df2846c36907b9422e28f83190cf2140a844c2b306d20f92843c5df0ee142162f18770a107169c26f8875119621227cdc7030dfa3e6a840c875119622ea403c8ab100d41fe3aa82b308360c643be907d900e22ac468507b81d2039c012807d02a541e613c86e904f941de02882790dd240d283ac3cb00d2209c3d5c8a90f5541ce1bb873502420efa838c44b091541be0858238a0db014414d832104f102e601d82eb017141ae3e1811b91721f9a08cc11b02321cd2834c36d07e5419e37180c101721ad404c82c50d3141961b583bea0c700fc15c823f06ca197412d50618e6615e282fc03d02f60222823c63f095a411a82ec6170c821a6282dc23d04b54166029844f097e122282bc6150c3211b282accc3092e3312829c4a909dd41463b082bd0d31411e0289046a09f014414e8088a09b10f43768440a0970a4c1e4504989861a6281bd0370689411e13e802f091941160bf822ea087014c25680889ea31bfc3818f50a0830bac1b2503f8eba1cd281ec2f1207140ee083822ea07300ec05c5037901e1fc645c87f0a06701448195035853240d211bc17f046d40d6028823d04f940ce13e8019011140c641788bf0fb919ae3a9882d106a1e8c3cf88bb10fa16a42d587170cd61db2817c419019207d280fc7590972063480f87a3105a21d4816c3e30e4a16b280fc7d71092407c0ec48ad8eb61ae43b9466d8eaa1cf4211877c8cd319a43b688bb0f4620b445683dd0cee1c9a334c6690cda1c9c1ee902b916222d441850298bb2166c30350118a6a17643af9010a04f1bbc28a5025832e066c0185023919620b2810c79b11993fd67fa85c0a017402c1f0501f8bfe137a80ec14f0af5406e1b68396a03318543175017895e1d1a80ac19107c9404e09f81f288c7118c0185011899216e2803c75f200d403e12c900d8c2a11ac31a500b919a402645f882ea00f1324802c53b0b81227e45f889ea0070da41f150018eae06441f04fff919623227fec79f11a53fee2df873307f13fe605481d89fef16fc7fac5410a8600c211ac6170dd209dc3234233846601f411a4491889e12427f9c5df0b713fc625b84770a013fbe03e808306c9) (ReplayFast.packedGroup 6 0x14b42d647ff91561ffa190c6e30caa19141908d249edf166c2b04f598076010427c482f930e1d4c020862f007a00fc41786170e623d644b98927129a25e47b786a50e6e312c1cb8395126a0ff41e3841306d209943a0876d075220644604f6f8e5e00f402085c30abd3d660358079105e42cc30b8075007600fc49389791896447c203893506b624541328ce3181a0b4c6694d11836e323244ac4771a9520be4c380410c5e00f40358019007e01e40d691130ef234444b98927129a184436c82b30836312c13c8935087e300439e836912f209947b78f590c3e18ec4488895117e22ac417881b211a0ea41fe83c7073134468898753008218bc4b989270d4a1cdc36c8c4b223e24d41fe873d0842344288fc03d007e406a88dced51c9e06dc6d54c018caa3002889d0df131943de16f8698a05719546a9c6dd0e113536692825d06820c4a694c6e10e1d349632a8d218dba1c2a68ac52f0b51215645588549a23238c686876d1176232c464877c9a1b00ec02085c30bae13e44ac4cbd98be36bc0db8ed898bf06bc0e18d9c8ae315c439a4c13807a00ec62f8c13038632f267dc075007a00fc161836d067e0e541fd81fb208933d63ac82b308260f72678c60120dd339e01d803f06a20ae417d4c818d1a1c3a63ec807106531de8158726989700f401f8c4786d60f441ca4c43850a33f261dc31f064a0fea61cc6e3058610a419f4c3580ea01e41ad4c338a121c22600c6dd0c8918be30a862e9127224c45a88528c5f197431749758f1625b24a3c5910af1222e455888a835b06b44c3803d00821d74395898d0f1625b43e1c59b0ab91d4621a835a835b06b488d866512ea251c3a887c2911f108c57e47c3a2261a24447870e835b356c88989750c22446c4a386890e1e1d440d687c30b06195433286490ebe1d7434985ff1802041404485990b462dfc5b88b9f17162e6429786d112aa11bc2854c2d8da218e2600c5ff0d1206b43e186930b3630023e1c1ad2226446c33286890e1e25d44a38751127e1a4c3a58c2d0f8604143058c00985b17fc2fe8d528f5322cc3d48068984f2184110883b0fdd14a6294911f00d1308e527841b14a930062888b708fe301a43f8824a953705d404441ad835a356a2c4c32104f506b688984fb223619544ba89470ea216242458029091e1a2438786650e5606b408290f7011216640a4857a835b444c88d8665128e1a2438789750ea2162427d8655091e122c014802d111e17fc49f81ad1536444c4ba911b128e1a2438787510b12199427d8655091e122c44785ff005e199449f86550e5616443a5857b0c1605d40a7808904fa0d5467d8acf173209945854a9b953615d43058a6495371cac4b2c5910af506b63af876103ba06b462581e1195924fe89789190e95223e447874b225e333a447c919199d16264ba911b128e1d44344870f0caa19948898d4d127e1d2c48c8589199d21b643487cb916e1f2a2c4c74b1ab613f448c87610de203f44368359021204142c48477111e103c61c486d8e961f0e1ec80888b13125c27e8c43185a30042fc816d00661624436886b116622e442e87c30a56136426b8c471876155c61181c3025d24fe32a86650b22356c897893f199d25062d18088927f17fc49f8b7f08ee2e6249fc4fd0b4602240828c4a927b440c43d49298fd2089a48cc17f2259223e599840115360f6488e47518d121c3c39b86a50caa192430887510e561a4c027804d00a6143c48c83fd12521d142be895f12f61b4c4b2873f21e2223c4658885117618843b6893788ae170c2ac43a58da61d048788891074a22be45f88af0e4d24a6349804d0d12014c2878051009e1d7c3ae872d0e960f0449489371902309c63e84fd12bd24de349804d0d12014c287895f126e0144026893d074233d427e8c32927b345427e8c34926f014c0288d11074233c2494c583129224f44a089390da224fc2ca893b0a5e11dc4aa49198d26013434480530a1e014402786550e5a24dc1e089191a4a343461c8ce71a4231dc1d084fd12712466027872d00a20f04694840112f624641a889289a531d844a749378caa1d843a28d29129e0144200897b126e0d4448c4d298e56013c029857d0d260134344850f1a4a34a461c8d2118ee13f44cec569133926a611089a90f9d44de89b812b10d644ee45c87c2939f273c1145137893e162a89ac7e9045124fe49f878b1291251e34489470e1d44660bb81508f632094408411b82361ec240cc8b51031445645a88b10e4d33ae459886c997f1f943dcc8b70f71273e43689a991661fa24a3d11b12ea444c4a3874b07b226a24dbcb37082e2c4a4d4c6650caa1d2c67586490c221d4439586930d1232fc1aa91190112410c2088325009e273c2be850f0da21ce44d489b6997f199432a874b19d61d841e88b37131244dc5d58b13083632fa84bd103106533ae3ae8bb292ab1cfc2b590970c71251e3ae8bb322361d1432a86650c9225d43089113128e168c2ca8b87226a1cec3a886930d121d84026805100a625544e78ceb0a1e1b444d4c77d222a26a289acb870112041489a485b90b644e645c87b0a26b1a4c344851116f2123c5d584771a99251e5ce911b0caa1d8434486930e5a1d444ba86110c921d144a39134a26f02241aa8ad4a26b444c88d8665225e44ce6ad85ff199d44c60a783c0a25f)) (q (ReplayFast.packedGroup 6 0x112c246413d82d641d209cc139027a1e5c3cc43a58c260e923cec6db0f39407e2e6901ea0ff012c8b7507d8eb2443a83dc75520f9419e3ab90828cd31d4c3345063809a45aa4aac61312a940b625c902ca083105488541a98eb206a280ac03b20cd3fd63af8ff4a0070a848314ff181fa449268ac73f21e1317e36c907e98771d6480a4c2d8da63fc248cc61322bd236e3af911291b31d7485a48bf838e451245cc761187522de0e28c5e916b184c616458980a21622459c2a7123122ae3aa8d1491531d5c87d48a78d9e426a452c04f20f5228e2099088910f042482043e18eb20f82310c6110c4118e63098638849700dc125445b8072116a22cc03908b1117601c845c815f00cc05740ab806602aa056c0330159051602381448287011c0a14141808e0502096c0350259032e02280ca819f011406740cd808a0332134c04904d1099e0248266825f00d4097412b806a04aa441c759200511e602584788c77184c31d47fd917e1ff2422c8bf110d210645488408fef22a43fb47b591521ed2409c8a910251ef645487bc907b22a442247f591661fd23e7c8b30f9d1f1645987c4903f20f440f4801907a20023f1c83d0fc51f6e41e87da90cf220c433484d910621323f0c8830fc11f6644187d8911322ac4514843916a222241dc83b108521ce41d887290c320ec430489b9076236a423c83b108d2206440889a902b220440a47f991021fe2450c88111b120fe45c883e8f2f22dc3cb4839916e20e233dc8a70cf51ebe452867a8f5b228433d40698f5e01a23d3c7ad00d11e963d380688f331e9403440138f32004a805c41b0db21d540c682b3201520de41b883d11aa1df28bcc41d03220f7c392875507c219e438f86730efa21de46688bf10ee16ba1eec75907b90f963ac83e487bf1d641ef43e38eb20f8a3b6c7530ed91df63aa877c8b571d5c2d545af8eae16ba2d3c7570b4d16a63ab85a88b5b1d5c2d646238c22188a312c6110c49189e3088626a2bb014c8ae51538d6e454a88cc04f223145de35a8d289eb31ad47ac41ad8eb606b2886c05322191e163ae8784a1df1d6c87750df8eba437a83bc29920ed41e602890788173042405c507180a641c2405c6ef1015431602790c4a00b1d7c80250698ec241a282dc29920b5411e14f9046a07b025481e427980a209e213dc05104f509f6028827c85030144140448d80a61232245c053091512260298488891f014c247449180a612423c1c75d0f051dfe3ae877e8f0f1d743c3427f80a209fa12dc03f04b516f63af85bc8b771d7c2dd43fb8ec20fea2e0c75f0b8116e63af85b88b7f1d7c2df4ff38ebe3fca3bac75b0ee902fe01d80be817700ec05d42458c36091222ac61908a9039602680e481d3013407446478c2e191a0a9c04f02a50556027815482b3013c0ac4157809e055a073c04d01cd038602680e081c7013407140bd807602f2060c03b0181054602781508c63185431846338c2a18ca322c6170c89190e30b864288db010423643f38ec20fca1fac76107e90fde3b083f687f31d841fc46358c2a18d23bbc75b0eed1dce3ad87728ee31d6c3b84bf58ea62fd27fdc75f1ff518be358862e99cf1adc67350f58ebe43d2859c0512165415e0209056a2eb064433590008f2f1e5c009516f81fe45ba8b9c0ff20e945c642e852aa2df125c294516d95a609945d4516b81c202748b4c09f0d31459e5d78ad506862a7a8b2c48d0c32114439a51638d220b2416387350a7b14f429f80309f673ecc79b85f91e713ece2ff85fd1f6545863489160a26f05a401c9136a2c31a3c05290a2a2bf1b4431d515d889e122a8adc04d00a20ce2600c61704ee30028acc65d0e8d2fd63ab875517e943fe37086170caa43fa8a7d14f22af014c2bf51558b3e1d2a8a9c3591a5140ce1ea90329fdb3fb47b2861f1fb145462c8874aa29f15fc2bd845109154536299855ca297376474081c31e85452626580db0149451e0c08238928316844a05145835e070c6d2514382ee05d43a551418b46182a89fc54b0e6944f6370912d897e144288fc5990afd444e29a8734a0670f4c0444f6f975611dc5c34ea59d4a071c0e58d909d4b3a540e18de69d1319941e987489c1736c472a81d11e8534367478def09fa3a2267dce251f8e13f47e14c13809e01441e248cb9c0a37bc0db8d7a91933b8475281eb1c1522c600e801f034921d65368b9d043a2862417c59d0e8d051e1ea8147077d20b63708d308f47184c36a874104ca18ea393c03d00823dba2dbc7a310590c86324807b878e1d22035c6171801006e4c38753008218bc01e81ad105e339c4b989150c221a9439b8c4b126a006c4a682b108020da40358785131a1cf4846882d1062232c45a88bb11621db439385c30a5a157a035c36919ce245420082b1008218bc4b987370c221d4c01e841107ba20c445a88b121be263439e878b0e4e25b429687c28037312c49a80410c5e25cc39b86a50dc61d4c03b807500d6006c03c807b058643641b6911f131a0ff44718d0d0eda22ec465887511920c841fd81871826108c47d819d12d234544b185b70c2e1cbc819833f040a037c245858098270b0c1b683fb11c6312c60985b78d32061c39a91130b6e25a2609c07700ea01e403d8617182640cc67d4321a1b2263421788fb0cda1b444bc86170641444e34c8735096a) (ReplayFast.packedGroup 6 0x1a5c16382c91fe94c160859146a60714bc2d753018aba13a42ad52ff8d664bf62048772a32f14cc39a4713a28a172c8cb47118e2619f43884d158c26345297dc17302a54be637e850086c31bac1b0415782ea055a855c5c1099e42aa97bc53b0af144d63d49134a5eb1af417e52f385420d6a978c0f7068a02ac89c880ea5df0dcc1f94d538ca2354a976c22d0c154bae258846ca5d30e2c3a552e78ca61d32972c8550a014b8e358865d0c620e343a752e18eba4b1296fc46b0c5d4b7611e8278a3c31ccc3e491e107f1403e361900ea027108c80952db871e158296cc7e103e54b5e18082fd049a0afc01852d587a2419290dc6bd2435207e3d182651132207c1d652d3a59605dc0a991190ae64b461dc8734a59f054c21c8154a4cb199400d8088a0b31234244905924c94b360aa92cb8242047c39a52c98126040481c80bb251a038425f86ef2461211e008800909fa033423c88470f814b1e0b88151258b0dac39a52c3820607ec11752c1821e04b227cc67d0d1613ca278c4f90d0613c295fc4ed09ce1a62613c0fd184e14923e4c379058e0fe21e4c12b079220a43e452bd8d7a18c295dc0fd0fd22174110852503ba13ec94652b981ea00cc023810f0f4a44ec28949cf8d0a1a5c27a483b82fe040c8744513838604aa033c06700c601844e785848a1b143428947b78096011c764445988b220ec3db52b78a8a1cd292cc08324b1003e0a0800f04cd4ad60bf8238a5670d8c15382a90e9d4ac6256848ea30f130c8c3512d8dd644b2957c6ed08761e1a956c67d0d1613d2918c6c324614aae0858363010608e2954c107228d4a9e24d87a8a54b021c1b152a386d60ef2950c6e904ee191294fc05102e20454044826d02a14a762a38734a537048c04a83eb03554a660918734a52f043c09552958256002405543b187621cd2949c09501754a4605081a4a51f2e7c5b585d117654a36049810101c54a2e39883c0a51313242e052878b96173c51050e9808243a2294c4a30bf603f429452858a7615ea941c09101994a062518d5c9103220442f4fd5893e129c2518fd4a4ff0ed40ab527d8f4e2204327527b8a7a15ea93cc127006149de15983148f2f12a43cb52758476092a939c2e904b549c6192810506b549be020803b09e549b63c58baea48b1d84922526b857a0fda92bc37324ad29263c58a48a4d3041c060526782e6055a073c10301cd1f36095913b0f9949963738698a4c702540d252618136069292fc1010181497636c877ca4b710241b687730d0a0fe23dac7b50f8d496603e8362a4af10a416183faa4ab12e427052538db22bba928d0cf0fad493e360840b0ee5493642d80aea49704740a94b4387a248fa59fcb430a2e2cfa924c2b32001491e3608772a48b0dcc39a507b8db241ea921c67907c949063089114a47f0dac1c948d98dda236291ec37504f548ee20c82b3187548e61e8874aa46f0dac1e88390a46b0ae417e523385720cea918c2b90d3148be2cd8746a45b0a841b1522b89761b6c282522987d61cd2913c21d142d489685c8698a447100c0c6866aa443458c1fc4af38db22bca90fc18d0351465e3559196a43b05c40a8504186da0fe27fec191208216a43398ffca437096431852198e8209943d19105a20a0ea290bc6130e8244521fac36d07e92d7620a8b5ca0eb1b6c83a521585621004880521381921b6c18a521185ba0e62907c36921e548361b383f2a4171a5c17e52098976032436d8502a40f0da41ef466b8cd60f7a902c1f50fc621fa901c10709e5480614e827ea1f306840cf83f121f147fe040846ca3fb11842ac47b18f620d2a8fdc483006147e60c483dea3ef0db41c951f587d2069a8f9c17302a147c612c86bd0c6947be2048776a3db0ac41f051eb8dde1a628f4c36d0e69479e04e80e8a3cb0af483451e3858e478616490c0a3bf025c81c51dd849a0be28edc17f011144962619124a3b317342d5517f8ca645fa8ebcff30d06421a8eac6e50efd474e3a386430b0611bc2b54ff98b8a062c7fc51d18f3e16a28e7c5350ab147363748642a397112c24451c98e6e1a9443d879f11162314311876d048e0ff41cc45e58bca464a8e3c5a10cb21d1a8e2c5330ab1034616280d1067520fe236855888b720fc22d51c3853e09e28e0c3fd0ee546fe117860aa37b116441d8068a3771ae43b851b9895612b43a351b785860cfa8dac09b01c146ce3a491b189661d2a8d7d1a90e8d46b62f08602a35705d40a850fba1f600b424551a98556199a8d3c4bb0a5e224444b90af10ae219c2d7850503d615ba8d2c33b067a0b0413e51a38ad646864318878a33f20543d3519d85860fca8bcc41d106e45e28cdc09b01d146662f0860ca32f42043b64145828a1e663e58798a1ab12fc35d85e121a9465635d90d4a3271afc3b85191823a068a8c7c4bf0a1546362cd874ea31717148c4c4b91151461e2ee91858a6a16e28c1c6ed0efd460637687869ff308747fc517f8d7611ac80c4c2d8a2e30b28bec2b308061db487e83e0a2f7424c8a2516f90aa21ea8b5c6bf0ee5457e35f85e70ee1451629785cb0972169a892c5db0b71444e1548666a21f12ec2d3510b823a054287dc57f0af214fc0a850f18a7616e285ac6a50ed9426e15983e4a1131bac3bf485390a6218c2b55083820a039a83ac2af11111436345850c8f2f))) (q (q (ReplayFast.packedGroup 6 0x4eba438c16f10e149963319264a847185c39a52218ec2488287cc76121f141ae0b2906aa72f057c9cb51bd892a46f21e4c167079114a60b68528a2c71d848b1516580a64592833c4b920cd112624c8448a81b129ca0649a9822626a294cc15f2531211e0798846a573057c95c52c7822a4b1a40fc741103d4a7e01e929ea447173c911541586d2508a097c167025d4eb607993aca74b03cc9d2411b82be046a996c03b2659144e0b2851290770aac41d526d8f1a49b2943c5c7250d4fce2569414a7c710249f953d1898a4f8a9dfc171277d4d7614f93d0a4eb0a1493a52a387a24a8a68ac6d31a29354e3588d52a4e70a84939527f82ea49fa48cc739123122d639c88b48b130a6c2c448a38eb2228a443c2a7110d2036078834926ba2032a0ec10128394e7e049939ea5bb0a6496e536982024da2a13c4392649472e25491ca835b1a040d65077847a41da838c4a920e1416e01f905aa84b1bbc06f833ea8470ac420b83dca5df10b497753ff86e24ffaa10c351246921f60c685aa908344241f14587a0421df222ec2a710f911260b184490ad211744208586a83f153c39a541d81264a3437780e0a837011c0b187a8a833406412d5417810e02041ad86e306c945a6162833122d1505631f848aa8271b8438694118d061442a07c5950afd503614b816f0f51502e35b870ca81304249f45407820a46d2a02c32d0d31500e33e868d05f1204e40987eaa803028c0508698816702cc01853ff86de00c2894c6e1097e1ad434c43ad86d20eb489483dca3d31d848f453fd8cf219cc42a91030a021bf431c53fb86de0dc485c53f98d6a12fc89e93f7863e041483153f582f208ba19ec6b321090cd619e868d06690c563678314a7e741a49f8c6850eed4fbe0648dfb1c5a15a4714466da0261f8c46a866ca7bf4f7c27753ed880228128cec37323394fae08393e9812a40e29f3cddb03a23a0a9f2c6b5055243a427753e3816a4f8615f80a49fbb38b47f184fd1fb94f7e361903909e14f7636e86428f9b043c3e6529782ba4a5a9edc175076a0542806c6bb20194f66041807f04714f5e1718698a7ab077411753d3810601fc11753ad81224eb294cc1af03be088222cc1dd25910c0626b845901590496092929885ef0bdc3428300a7a318fc13e53cf895a12329e6c4e901754f2e08380baa6ef041c81c40ad81f2135c05649a982be077c4d481428fa720a43e947cd82ba1f349bb524b83f2492a9e4c65d0d621c2a9e3d2cb02a54f162558488a7871f9c1145397821e4e5a9e0c093020202ea9dfc1150416054a488c5350b75243e488890f01114a9e02592a6a77b005c00f8088a777005400e8088a7730dfc39a5295a2724a529dbc44d08d946f6025844923794ed63738644a767049429a81aaa763025c04c8698a75f00d411487e70fd244ec3d48003025521c62c5887107994eb627e80cca75707ac94147c7806a1f1a9d4c1ff25914e9e10491b4a74b023426b80aea69f1adc9a753a38bc61dd29d0c17724954e7e0809038a49b00ec08380888a4f127407984d7011a4934293539d8d62432a194c5070a121a6218fc31f06521a629cdc4ad0c7e45729ccc5330b221572494c0fb12514e5e0e3906b844241ac09553958122032a45bc8b71afa06cc6c353938d8210343b9539185f20bfc08480baa71f15a4645538d8136428a996d36f26594e2e27e8b70a713013c028928aa70f2cbc20b8b0aa70b03bc61f538382ce04aa9c0c15d26ef043c0a047f18fe2350c24e8d5c98874ddc6218ce0a6ff05b40b28c648f8f439c3e3812aa6fb04049bdc09301c14de60bc8238a6ef0a441458cd29a7f00e401b8cd68fe312942508d3e847708ec3f85375a6ea07140d98c50a6eb31740d78c98a6e703d407e8c16a52b44ec94a5371876648ca9b7c01d00da02ea9b6cd5d0bf635929b5c049008a30c29b4c09301c94d9e9b38d09050e33f29b3c2950516338a9b2ccc5035e328a9b1c88910660f8a9b0cd69036a32aa9afc173040208ba436c14310da161208dc1b102354d763dc80ca823703d404781df0156046c110535b8d824212660c61f19814d66025804718f54d5e06a8510a44f489c5355355a6aa17ec2fa8d5ea6ab35542f88d50a6a719e42d65349a68e4d229a8c52f0b514d3e1ac870ea0af457c82b534d8bfe35729a5c5ff19b54d2666285f9198d4d1e2fe85ff1aa14d163608770a65f00f499753438e62185c30d83bf078210d413d53418c2a185c03980710ccd4cfe99f8c1b0386319a99fc1c70396300a998cd6d036a4cc2494c7a91251467e8cf8344a67b35743818d08a677444c3a449bf8336065c85148958d0e1a3c3978617009e013402989bf0b0214544d78895133d4ce61a8870ea66f352c6b08569190d4cd61a8870aa66713f483f5331995e35b40e381cb18d6307c997c117265b0254851532b8c2a185c04280830ccd4ca643f910707bd4c9e25d85aaa64b1bac3c347ab8f561612991c67d0d0a0cea420c84110dd4c862bb8734a63f0a7413e531d8c7e1d1a98dc10920714c661b983bea3870de416383f29f0b191c8e1864295b3148c28f8ad89ec3375c7b082d31f094c5e08484f2a62b1ad4989c10709e94c467068ea703e23d12987c04f009a0852984c19d21564c22986d30707f14c2e26185db0b794c260ce930707f542ae39990aaa60f) (ReplayFast.packedGroup 6 0x47e290ac415242933d61b48cf4ab030acc1ee557f86a210faaaec6972ab955f6225846ca48740248579242a66b1adc3719334aaf71b8c38555798a6a4a22912c6e1244921b60b1886c8a43148428055678ab2156c2339566a487490c2d754c38d56530aab9c6110d4e55caabbc46d0abd55d634584f6aae71d6436c82b3111155c6126942aaadf1d6415886a3111155b6466900928294ce635b86e3267155ae21f8210aad312bc2af5021a042554aab3c135011155962c68602aabb1bbcaae48d5a20e235441a879f0a5e1df433885aeaac72e4c0c68a18aac31b8c19c555fa0e21572aaec0df0671556e2ef8910aab3527c2d65557831a52062e69480aaab1b8487155538dae1df2aa7c6d92a9d554615c8338aa9f1b5c572554d84a218d297ac2bd25e9552e0b88154aa9303247125547855e0d0c16c5545819248aaa8bd5170efd550e15e835aaa83437c5cd545f85660ffc054834307ba16dca2f4a7b831a29eaa52c36907c94d4e37093f8a42b0da43ab81912a7652949a950fd8802485487e876ca9eb1b74a7a541587fe505240cc265106220641d4553f8056068a112c07f0447034c8d2405f8446017c1125457a5960562432d45710c954f641b83e4a12f228c84b87a2aa5305d40aa54f58d6253d2a46c2b32a514d4e9a983e498ef1d6415884b7291930ee33c867518ee30eaa9dc41506d20644a4f5539881241a434292fcaa6f1aa43d75535a80206aaa49c3ff05621a8ca495533a0b60f02a98c095279554be88a88790b4d54b606f86ef21ae1a5c19d552b81860cfaa94c6db096e2272a93c403142152fe25d94beaa4b1a3417e55238d624062a90c6b705f552be39994af099a1702a1fd43d287e16e2a8fc6b705f918f6368863ca33b46748e1827aaa3b0acc1f1551b8d3a2222a1bc613286d546614d835ea493106492454af86ea52baa21c2b9288542c625b86db2161545e3459004aa2b4fc438755138f0641343bf55118d661dc21c1c3830e69543e01f803d072d51160b894449f0b121c3738f84aa1b0674a29550b84ca18f2a84c0df22794086810910eaa0f44242d755058426083c04d80e4a1b71b8c86d54358dc650d2a81c4ad0afd5406a0b8710a7f34fe48bb54ff8eba1bb486d54fd8342067c85152a581024a92a7dc4390f0553e60c6907ca9ef0aa43844e6f8866067473754f58ca21c32a4bc6b5292d53ce2288488a9e312fc2794bc18d562f02a77c4390f0d53b6a0094a6a9d7073c6cb456d826e15b2a74c041007e18d2a73c06d0061539626184f4a9c7184c36984bb1111538632892a0a9bf1b8c22254dd86e610aca2a81991826065485154dba76202faa6cc68f0e69535e25387aaa9ab06749855493a9260f8a856c36f2159534e3738642a9a34ffc39a4a378322062451b52858b2a4a12a67c56f0c7a04dc12e83c4a99b0f443a654cb86da0feaa64c6bb09e5531e0db8db6a98b0db4a2954c3896e2222a60c1eb1c5d52fe36d8888a97b014402986468fef1a5c17d426784ce1fdc3e854bb810e09eaa5cc4b909bd52de13288a68ff30dcc1fd40138ff2004aa5ac4c921ad52ce30986d3111152c629d8734a95f0ddc01854ad812a06aaa55c277078152a60fe822ea94f04940d554a5906216b433a9114a947063453e48058626201431d48bda61644940cd8197117950ee1b7943aa9431b94322549f8eb221e443f9115220e19dc1f2549d8f524aea8d3c477234e3452a1dc2bb2875526e160827304895266014802d0345525e25f84f4a92b12fc0618510a9271c8c44450498d6a412216cc0a90d5e0b62a48c08300fa0d6a777ce691dde06dc6e1548f9cfa37540e18f3aa91b1abc444548b854e0d6aa44c11d27b5521e0e781d11e75113622684d0a90b3af40f28e20a9070af41b6840707f1479620391e49def12ec2d74e6f87f61a343c344eb9cde3bdc0db8dc689cb13942758698a4b34964a355481897216b2a3fd3b1017551f69c8809505fd51ee25f90d6a7e30424060514b8cfa1a2c2774effa7e20fe273bce771dfe071c8a544638d7640642318630a8f30944122519d88524672853c029214d51de2179446a8eb0204042822ea2973bfc0dd8ed49c17452c70581c70396362277fce3d036a393a73bcf291cde06bc77b4dcd9cee3bfc0db8dcc890b014c2428030a8e71a2c2e05471a12616b2a2dd05b066e0cfc150945aa8df05dc0a9546d9fde51ae085822ea8d3028c04a84f4a8cf04940d2546585fa4f049195463809e01341095461a0c244642c0545f8d460b62a2ec4f109ea0104854545b820a0d92a2cc0df0421118e1288462a8af440c31e545586e610ac1fd50d78dde435aa29c2c3085e0fea33dc4b90cf62224883887b2059514604a80bea89f1adc387544d85660da4a25c26507520c4ca24c8071035477615d91dca88f0b0c83440d581aa1432986c19d2619511608a8152a8871b8c1a886b70e160be432482470c471a9439b8622a15b1ccc1b890ad0b8151062dd85bd0a8650fe2678030a87b150426685b8a877093412254398dc214423e4d42f0f9150de15986d526c71d649b14d4d9a9a01aaa1ac2b90d6e1a62a19c235254212b424454318a764492a17c02700560692a16c7550db20acc20d8889106621ec1f287250b5950ae01382bb272144163a08265220a50a632587a28273011c09c53af82ca)) (q (ReplayFast.packedGroup 6 0x2e9c5bd8b951542286c39b84bb0b9e16ac840960c9a37571430b861b2cbe593408581731a360a6c13d8351219a103c92b81f9045d43364428fe18e620e4268dd65f2c9a05cc39883bd040251aa41cc73722f9109e1668d1b1a1233846688d3b02d6412c169962f1042307c41c939f1fc2109a442c247007e4e24b2995c50e62185430d965d0726597cb2682a102e2045412d911d21460d4485983bd277e053c2219221219a026c0a98bb3174e061c3118885219e286c5ca8b7b0b9e4c9ab2fd60b2b895976ae296392c171a1c33f870e86970a4c07d834aa23b185430d803f0542447412d45758c2e18642ba848ca77f185c30d85892c9a4e2439886152c7249cc1c98115288a4efcb059160acb7334c30f8cecacb305cc1175657a7121cc41a8835705d642ccb1f83bcacab17842365653ab8a1924b275651843a286ab27c6870cfe1c22b26c7310c2e186c1df8589251533066608cb0ac7f1a44398867f05f659341a883570782110cb1f814b04164582b26c6910cfe0bec1a88357216518ee39f863aac9700dc147913497b71b243668bda9a7b351469e84d7182957161e88bb12c865712b24c78f1765591e30a86172c8b020403f8666abcf185c30c95e6ac87185c30a96310e91590656b8343154158fe39886170c3609ec1de960b088558f6398832506460ef2b1dc11522c158e630a861b05ce58de150825aac6b1cbcb19c4af0ab558c63a584b3222545ce1499172ac5f07a40f18c4d195e4e3608e938ca363185430b829f236158b62598666a36346c43334fe1989a34ec1848d0882a71a1c347808502a611ec2874f539ea617fc2fe8fe09ea73d4c2fc8f4caaf70d54abd545585920664a2a562b897212ec5af56298216522a401c78b17251ff63fe8802ac4f2b341a18a94ac4b2e6c3c48b9cac4700bc13a848aa82319f4a0856218f1225fab0fc5332489587635e86530c61586e2c88746912730b44498d14ac33198c3328088a87f069c0d18535004e50fab0bca8b0152280ab0acfe51c5e13f47ef56138dca52f2a20d43d204a5102b08c6550c8550ae2978891112e42bc433959b0bde15aa127c6bd049e50aab07c04f00a616024d1c9a7134600c2a95d0a311b551ce34595b29cdf0674737873328e5487608a921ca89343cca248318a06340c40f951ed87fe47b28ecc25d2a5524f649e9098862f12e48ec4311862e19cc18843138daa0c4a46ac73b11a9583635684050ed9582e1de82070781483e20a920eac1312ecacd916f0a09581e0e18dceac0b078471252438a5e235492183e5119a580e339877c9def14bc77b56018d66421aaffc73b0ef957f63248d14a1331cfc84c54d18ebe1a3c26794d0a9b31d7ca6c85c0aae755cc468551b8e721df240cc7411031484e26580db0a294006308951a98fb0acc9098c7d200119a639087150e361c8c33454b98d56172ca5c55fb88021ab41588835118a173c0c6876d0e320f8aa9bc6110eb20ac4a9b4313882633d41328c7d062557e6152825a858f0de416383faabef11942af55f5a19e3ffc2d585a90ce21c743be50998da64262af9c4cd08a957c604a8030a9631d7ca58463d8c7a224c282489f883a1df2428c6d308ee184c3d6889f213a214497cd2f91a2957be107809b042553be01f803d07291fcea77868725c1092e8ea8a68800b0a341a288110fe61ea4002824aabdb012411d55e98eb257a2a39d4730f0d57ae29781910b5d57a60c884bb297e20cc43d923b0e4a16ba817c191097640bc3ee90af201216bc392909aa60f0fc498355e7895a122a31cc6d50c71576630895d8a8431adca10548d8eb25232af2c2e12635578e59c95e18806286aaefc2d71541577620d842115f9576e370850aabb31aa483a55d78902142a55fc6d70db22afaaead0a50ef9574e0548d94aba31a5c283833ea99f1b4c23b873f299d52fe15994bea93f527c2d754038d6e500c387486590ca15baae7c73d2041469e39f91a6ab9b061c2d751fb8dce09d4288850b01b647eaae5c34120f557263719048ab8f1ad486d45878b0e22aaae2cd070e063562ae1c59b0e95570632e8710a323026c8c855bf8a1656f6255848ca2571ac489555bb82160d92adbc5cd2b6d56e61c4874eab6f1abc05490669fe713247f955b58b9e566aad9c5350bb216e280ec58d0a664072ad8c55109f1259629989648feb009c01581aa86370a6c120831b04f11f3e42a850484770a1411d400f8f9e1fd400755af811a032aad6c735024a16cc0d555aba5960542ad4c4af00820134082845ca5330baca044cbf83ca03bc94c8cbf2729569e0ce8910ab4b0dec1fd55a382120d92ad0c4090ee9567e05f945105920fe2acec265175947ae16191eaab3714bc88755998bc21822acbc085047156562ec8910a4ab173492a52dba01a11ac96d55938d6a1c3aac8c4b91111436e3b090daab1f1d6c96254878386521a824c75f2091211e24b8846ab1b1cecaa9463d8e7218f2a78c6b529e1537634894dc9077013441d558ba0860224ac4c04d0a192bd625c85c509bd2b9e35a870a95cb2b9c57a847715c95416a82810504253a967528f571cba07446dc481986d2206467a55878ee2561633e877ea1230acc8488cf4ab0708740c488a3206240ba33bc87910fe4454883867707c543f635690fca9d31ae4a74502781be409a8fcc369082a) (ReplayFast.packedGroup 6 0x19fc30b861b07220e4c56b8c972bf24e4c5d9888505fa5084b184c9783061d22555cc9318da0e8464b49d3a43a26ea27bc1530c2e186c181828113a610fc27b8ce893a7054c18186910e622aac4e983f90c2e186c14081830c2a2e9c4c8898d22c2324c50d8cc11966042ca41949106ba58643a44cc1ac7206bc0da81b118ae33e4606855702120bacb2d949106ba586467e4aab8c2e186c0a98303050226444c69161074a111467449d38606054c30b84f70c2e054c30d8303050233a422289d307d22aaa5ffc4b916d52aae0a986170c360c0c1408ce30d0e19fca41870f084d274e34887310c3618641fc8199032a26444c6803093a34cbc03693e8937731d41d08ce484c31d0436a84132899060e130922f0305109eb208bb08307109c0c190570306098480b499b933635124a4c949198526e627d9070935b0a9c347872f0cfe13d42ad810920bd26ae4d584a7094a35424d5d2811ac9266e6ae863719e52526659863719a1109e21382ce927f185c30d931e91bf30e45cf48d78ad21eaa3c8c3a528a5060e130964f0305109e130964e83071cbc30a861b03060e34151825b27261f0c167cbb12c922e7a0c1c791059e098430a8617174e2eb45d8864b0e8e34cc0c1838b110e31ac60f859b0c2e2eb430a8ba70c9641bc2138a1a8f23098430a8617174e2eb45d8864b2679159e6608cd0859f1cc41fe82cf072d0e960ca83a4859f19fc1fe8773059e01c4153829d0ace1a443438339066e00f41fe86870d1e1a44398867f10760fe4217811721f249822b3c2cf00e200f433f83fd0ee6054c348873110760fcc1fc8445022e0e960cc90a2859f19fc1fe877304c21d1c16783a489ef458456b42cf80da02041fe86870d1e1a4439887290cfe185c41d83f90aa6045c99784f70b220b3c17f9165013614545558cdf05ae30721d2c261105e264482f42618c2a185c15587451fc209849a0932b2352591c87491b9074a159c1c6879090772ce4af08bb28f2319fc3b9872f0f2215642f08d230d0e1a3c5d88b6b0a5214649e0850f16f51e46348867f1766221450d82ff080a2a822b3c2ab04c24cac9a0964721d23f8439787c2874b0aac130932b2682591c8748fe10e5e0e2c3e142619fc217ac3a2861702a6186c155827d0c921bc441d81530d0e1a3c39786150c2e013c026805311be25244e489d30a1e15f44d689bb08ee2ffc6a28cef187a351c63d84a304c203cc2b3941b074a235c39b87909077582c3318fe10e8a185c0a9861b055609f4343883b133624fc306922102f6417c88e838b269e04246698ce52bbe30324cdccf30d1e19fc020803b24de266c67684d7181920ee86692710c362b5c4d5861702a60aac13e86870d220cfc3318fe10e8a20ec910860c90773f84397883b0f8526ae30b82ab15ae42c4b0586631fc21d14343868f0e5e19fc192860b0a2205fc49f924d2bce26ac87489d124de266c69e857908ee26e2938d60b0cc60aac82f835515ad43360a990cca4431cbc30a86192caa1f0a8b0d59d1629433686682651629433630b8baca1631a1c33f83550e1d3f867f08b9e846f080c11b508182164ad27f0c7451ab217e46b04d439672104c58a4d3f8556185430b91a9127e582a68fcb1502a7571430a81532726186c744825b0cfe1dc439883d124722ade2a98394955f04249dd90388b5716ac0e181b118a12aae30b8ab715562ac455784771a79346e30a861b2c6d335e66d8c0b09ae335a61cc21d14dd054e1e88152910b26443488731265e0fe4af1460fa60211b2294cc111a3e135c6914427838633421decc09196a0b4c65842cf8c36186403a94e682a722144c681531fc2571434382cf25160ef453794dd2686103c14f940a877b0b3c9458731077e286c4428395131a346c7f093892ca657140ee8529081e2ce4221963f03120cbc9978c6d1852079464642cf9436221439883951766346c0a98fe127121a4433f842714de51141de8cb1196a0b3c646932f05f630241698aa0859f1d4c30a8ba70e6e1a941fe860f030e06240c58b39172a101c92b90f50bba401c5508ad70b862dac5bd82cf21621db2213c98d271222143988395022a428c50d8129176618545d387370d4a185c5d681531fc20ff4b29872f0d2219fca2a814f081e2ce45c482fb016a029c9978b6b0bae1db446188c522061f6468a81db16f606349448b94877b286c10e8b9f077a061c0c58b950bb243d21dec8850e620e544c69389022a428c68d81531fc2594c1cd86870d2219fc30b861b18720bec550840f180e0fa404d83bd084e0cec688c29f04f5301e6488c9505a6301a61cd32f195514a639886170c360efc94583e9085209ec14f8cd11916077c6574153910a3f840a984070a5116ae6888c528a531cc4ae28153110a53bcb2b4153881e593468d88852712594cae2873102a630d4a6e83950a520fa41de829b216514a608a8c3529221a4439886150c320fec29485ab22c249c484180870552525c6688c1f1ada11b49988d4309b6289a2d5c68f02124fc49cf93e519a232bc626933103c2278a294c1150d0e19fc2a985571a7e14a40848589a9ee0d6a294c6170c36162461a86f122c249c48418283055213ec6688cfd1aca01242948d5c82a7495cb26811d030e5714b1e8c3906aa22149c4873129de0e54a6e90a3253e06840a98bb30c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x18dc3cb850a8c6f19fc34387090aa215544e8868f09ea041c0c084af0c2e41c4020859b0e92413c5728c3f187a31346228c310dfa17cc31b8bf695cb060408384af0082413c34386912b522b9242cc555095e185430b874510b2199c1528ade95cb4a349b48203066d2b7e398839490b319fc2a8855513a21a3c27a810703020104b0c804d189120363a5817f1a7e01b411c45ab8b56185c56f8d40811b023440645ab8b563504572885917a6330a515c6870d1e144242cc0c31a821a1c3478617176e1a3c34380c30a1e350442c84b1008223a45158d3f22aa350425886150c2e199c47486870cfe43a4085870e9457030c343869105520a7c67f8cef06720c1c4f9485981861a1c3478bcf0a1e353c34386150cfe185c516885914552f2e1db893e95cb16ac23780c315c92ed66af856919092b9634786870a1e282a4e8c72f0c2a1864b19846c90b3192c3848a2e8b7f041c9fa45ab81863504343868f0e5e27445728c8d0b5633140798bcb199216fc0dd8c530aaa331c2f684a3176a134c5e9850f198613f429288590f724eb40c58b6e97a7030c5e74bb5998a030c343868f0c2a18642368081095203042878cc327262ed25e5c5510aae183c3a345ab991a30242d581bf0aae3322572c9d11a822b945e58557195631a40db8c1c979f1a1c3478617176d2f2e5e584b1105d21b62b4886c976b13f45da4bcb8d1e185433f86191a452ee6020872f0c2a1864042808300de01f40c0956708d92b960618d410d0e1a3c30b8ae5176f14448384ae593a22b925dacbb71772173c5da4bb78b9a175c5e94ae59a821cc439794d9020e32ac6a58d59179634bc5728c69006a06ec6b4855109d2183c6b080c11ade05a49c982f105d617a466f8d070bd60a34380933295cb32ac6a58d59092e03cc398872f29b21a3c34380c30a1e2b942aa85570af235846b485ed179e1f04430852509a62eda5e7c0f325064eac0ee9445190d2ede6b48d591ac217b43018bb6979706e40e08c690aae35a2572c61715bf13ec8388d1e93a3030c6a086870d1e185c4e88ccd0a2241c468f8d1d18ea1cbc30b8d410d0e1a3c061851120e2160468c85b927d64e4c5e59337030235a463a872f0b024fac9c9810718d2352c0e98d2f253252a468380c30d0e1a4430b8d3906760c2457285cf15bd2f2e343868f0186144439785b917962f3c2e78d689a3b350434786150cfe186468e96351a4713d42364d1d81863504343868f0c2e14448388d1d1a3f356427e8d4a9a3b35042a8861720e21cbc2bc8d1b266e2db268dc1732495346630a8619012a13a48ff93cc98eb013c08e8c7497a3041c118412d8f8a04b2307c72f0c2a1864258860e93a3350408b85570aaa011406186870d1e1cbc30a86170c3235846b48ccd0b72356428885ed094603cc8388d4b09fa2744236932d096230746b7803309b207542928d2f10ba0e2ca068d1893a3045c347867f09ea51a44e881ab034a07f48f24bb7976e17345e84d0b8b86180a4d4c569135133f6397804f00a615f2678c5c91431339608a90a2944b4a1c6728a2499db17d40e58a2099cb17242e68bc4944b4a1c51e85c5144928d69369624943f28d42e88a1e977f174c2ea8bbe99a719fc3b84c9d809a334a64cc1ff020608c264bc179020e08e263ac61b0c3200ecaf84c3785360c8c85940ab811e03dc0554c298fce44ec0974c07864a4e9a602c107156f05fca544aab82fe51aa4e9c7312c720e4a45cc2eb06b92216178939e8f2346c43a444f783ca30a20c1c1df03c230920a9c04d00a20cfa06ccd1f01b210440c186910e6253bc0a98413083e29bc59c8991074a0fea0a9cad701b210440a986870d22185c27b9035066e1e4468d44f781b210440a986870d2213dc3c88c9d066d1e461a8879089ef054c64e81830e620e541c88ab701b210443438691066e0cfc0268cd31172103a06cc153162a13dc56b80d9156e22144c887910cfe42c40c187490e9658e4398926502fa0e523c8c1832c850ef63c880510d0e1a4421791170f2103660a98c370d0e1a4406c8c9d067103664428c37077a1cc40c194ef01b22ce40a98c7519321104348868722b61cbc104820b155653645ca818d14350ef60a98c3718ea3264398818329de1a44343915b110a1e441f48a6f080e286c550960b192e1a1c34887310c2a186c4e995f92c8e4cac19c8395045e4e7c90e83bd180d1e46398879081b3060c0a9873101b20e521dec3bd03be06c46024ce382064fd264ec9d3192d0366348868722b61cbc39886170c36186481a838f06720cdc22080d90416082493c4aab99a632741978aaa99a700f430d86190136045c0184a37946e528c4f14c998d0e1a4419b89d31a7519ae0c885c70cd531d63248c96986f13dc56b4ab7a726060c39886150cfe186c3b887490e9657e455b4aeb830233c24e9c6170c3626ee14f827c910b13dc4428d1d15d6054c0c187310d220fe468589bb0c2e53bc1c88393074a40d44e94aeb8306342c4dd81530d0e1cbc34887310c2e334c63a94ef07220e4c81a921d022a077410382010416428c64c94d9197230dc671808b02d603bc19c80cb158a2bac3dc818d0fca087a671c7310c2a186ca778391072649ccb1d4cd38306342c0a986170c360e84672827d19830a7c3a449bb809e01444dd488589ee060c34887310c2a) (ReplayFast.packedGroup 6 0xedc49f83b304f62f2c233825b24e60e24a32446798aa336c66a8c7119b217ec08781e710d90ede30a861b26ce49cc621406180d2019c14581310e9a04ac1db8cf30bf601821dbc74d02370f4449f4061876e018c03082830c2a186c62b9367181a310c63981c304b60b3494a811b0fce324c11081e503ce30c40968ce8876f018c03082830c2a186c5e58c57181a310c12d82cd03860eda033c13100d2018c03082830e9a02cc09586150c364db4635846704b60e241668d33038a019c60f83b7a52a4f0a096c105180d019e0988c6b025602cc3a680691a824db423383891a66071430a861b0c3213a4939846d26ce12a449f8067076e04b2233c06102563504621880d19c224fc1d98303051a0e6c1db8d3b1a12322c0f38c37270231343e88cbf0f7a32bcad78d19183d04c66a08557016501a66a080b30aae01a4632812b26fe1d3423385851a8202cc6a880fd1356124c65281311a323062098c069025635044d5937f18ca354407e874d08ce16142498ca5006a1e9489d8d651a8e4a9c3f481310082070c95c85130442320c08681dd009e4e349ed8c4103d234d2233c1310256350405980691aa203f43a683c71356185430b861920e212a427d846d0aae178426984e926fe31942928c1908ce070c42e88ed0f5101a6095821726923504059812b0afa02cc6a080690aae31a2034c9ab0e9a01a42c2812b02da00d48934467806a00dc0198467180516165dc8bcb26b1124e0d784928afb03ac3e2937301264f32034cd41016604ac30a86170c3241c4254879709f611b42b1855709a613a42f0813126e605b42c2857d10e6305c6318033038623b4034449382221f1a098d347025502ce059812b042e1a3c33f84f51ab204c46af8c1909b2183467641318256356407e8d410c2a186433f80b30d1e13d423684a90962124c4e8935502da04c42c2886f19d61fa4307885910e2072c0e68c151822012c1c785f090e3306c6a480330392012c69590e707160a5c68b485981fa08a2307c12b01fa350430a86190cfe1a3c27a846d096201cc0209331045104c6095816d1ab2350430a86190cfe02cc34784f508da12a42588493010e021403989d126aa010430b856302624cc46b68d4f025a2914a228a2303ba11dc613413182620a443a686170c360e346218cd904fa15a41db8c7088cf302c1c68c0e8263158c2339355026200cc42c838d10e2303a233d359022a53340aa413182da03f49aa9126816704ac6a08041016603ac07e80fb0f8a34040268093214604c402693c108ce26b43a641318c1e0aa409890e88c6f078431b4bb5976a329c0d78c66976b06d40e38c50925335540e38c62816702cc3a347eb809e3392059cd410c1e02cc0bd91548167185430c8d41096211b4269812b26aa185c6b0816d016641c43cb84fb0ac635642bec4a30a4a44842c240b3825635840b686150c323504258846d09a6183c9aa80b31a8a352425189a900e20a0c14f82a5265e33bc66c8ca1009200dc0da91348167358430a86191a8212c423684d30c1e04ac9aa82170e5e02cc3f589a9194631d4997857d18fe15a430689ae8fd71264025816d00e20a0c15282a9265e3254648803712521eac0ee85630ad2511463640b39ac21264025812b02da185430c8d41096211b4269860f26aa02cc0da81b31aaa34ac1c78cdd006e26a414190e70f561fac2b18bb5044e0774a2249a98c2a185c63786668167061c24c804b025605b430a86191a8212c423684d30082185c30d8c2f188a199c37889a9009e045405990e8988b0a0c1528c4519b530be09586150c323504258846d09a630bc637c6f11fe130be24c804b02da185430b866705060a942c5886910de33ac3dc90e725762f3c01b8c2e988b00dc89a4bcf83c24eb24d4cff1194635144d48c7e8be3216460f8c191836302c0b685f105221eaa5dcc04b009233ba522cd5d09b2307a42cc0370066302a406c2832166310a3e2c0fd270918de27e8c268b5700d401b8c5482b71a1c347850b26d104b66b2938f1a9d04ae2d58d410c6e30ac02680410d1e185433f86170c361864662812d025612c4406846d20ae16442cf87450aaa15443cb8cb718a613d4661905502ce0404049804b24ca022401891130506043465a80ff0f8d04ae0968cc5009a0104343868f0cfe186c30c8cd10e8e1c2437e8555095e154462989d1199213d42f98101012600c4086812b196a56a43a4412b89a6331466884a50c2e03fc295885d0f8a04ac94b815b02ce31bc0448cb70aea0a744a48a44825b331402680410d1e19fc30d861910b233443a384a50dfa15542a88c5313a2332427a81bb03a6134c2f98093191a32e4018938d253204346378cb502ba03fc096917090b33314026868f0c2a19fc30b8619096211b482b880d0aaa15442c8859f0e8a314c66484f50f2e32dc01a81bb03a604049cf8cc320aa059c6468cb924ca0b34025903d253246c46588cb5196603fc11d480d8c2a1864258846d09a6415c662804d0d0e19fc30b8cc726921d2c25191a90de21c3c08289ad24ca13a40ad8c090b1603e489146379a82010431b8859177212c44064bb98c6e1d1a42ccd4110b218dc6a08747176f185430c84b12ca9216631b86031772185430c8747096211b442c823895cb1bf499e48598d1e19fc989463790b21a3c34386170b22)) (q (ReplayFast.packedGroup 6 0x37ec1918eb5043e4f0404ec0491d5e01146fd83231d6a010c36186b51d961c0c491405580923abc0228dfb06463ad410f80550139087e02180451bf6012475782cd05a20b547548d9520b61aec92f409d808a37ec0248eaf06463ad4181800100ae016402d8c89190e0d1440a87ed25e2087c22c8d9480ab010c0228dfb039207346ca8ecf09da4f02002c285059a0124757809d206a3aa40228dfb06463ad4181805500ae016402e8004850b0124757809d206a3aa40228dfb06463ad448b82d3273e365204ec0491d5e01146fd83231d6a010c34187b71912321c31f8ed1013a50d435a86b120b6497c7548d9505a6248413dc61f04773b1c06bc4a92af902763db80491d5e18fc76880451bf60c8c75a86ff1301010e0228dfb00923abc3db8c89190e010c0408105013a0cac197833101a6035c762869927364574768870d25421e041108b1113ae108c484409d808a37ec02181011b2a041475a807f00923abc3db809d04f209fc96e82410c8218fc75482fb1da21c34114c2d30442248a04ec0451bf6010c765810500fe02040248eaf0f6e322464382290652588c13d8641013908a60228dfb00860414765807f00923abc3db868d048209ec04ec63f0529010e0228dfb00923abc3db80431912321c114809d0a12141c1949063048208ec1a3863f090e3b44142827904420d241bb893111ba26cc8fd80890e76317c4a9842b263206540bf820e86ef012475787b7191201146fd8229013a0d1c31f8c3286931edc0228dfb191201247578229013a321c2849063065209041428279284e263a142c7b700923abc1a3863f1da232240228dfb045202742848ecb05363ad43868284868f1edc0248eaf045232240228dfb013a321c19482410a123b2c13d829b053e0a5675a870d1da20a1638089808477021c23e827a813b03940148027013a027c82e94bb091508a60228dfb00923abc3db8c89190e0cac191832f066245a41948eb51d8a1a64071939b1da21bfc38587b7089e12d402188dd134a08a411d8491286609cc3c089430062275c20b895304cf06541bd945284770114024804b08fe4abc4e589d70da618f2114c8dd089e4e6c021915d091209bc13992a10f02022493d84851286275c0c08417041e06544a942218dfa3b2a0c1d079246609e20adcad70263107455e412fa09a1dfc220412b8a921cd208dc377024d043e17091de821b3f4c27e8fd080cb017c22b806480cf017c22b872f0ab90196397855e80c71cf41b4924280c3099c0a0405f80be350403085511ad1017e086806700c6017c0328d4100c215442aa812b0c2e16443cb810f125234046ae8d45052a126c9d7410f8c2e350403085910f2e19fc2cd868700ca019c3868ae517ca2fdc4e28a3b0256017c0b2803500ca350403085510082071c9988d031a920a5423b907e80cf01843a280630cfe350403085510aaa274434784f50256017c0b28035095e185430b812f2c8e199c2c8879105060a943cb8bb9021e046c03381c727d2337467c8d49059a125c11d411b8256017c0b28229275e1f9c24b913b0235043e02f8d4100c215442aa812b1252344c614810e825f0194b05411b80be350403085510256352468781c7025d043e031812b00be05946a080610aa21554494822880c7019409580fd01f6340202fcd4100c2185c02f85910f2d017e0958d4100c2155433f855113a21a3c63084f500be019c63a8c4f02be0254269806518b203ec631849718ce17d4087852b10c21fbc42f8815044e07740f28c21020203849cf8303059a0d1a02fcd4100c215442aa89d109a604ac0328c5901f63184631849718ce17d4087852b10c21fbc42f88150cfe1a3c27a805f0452018c0af8349189e0c0c63a8c5103c2056c610410f80ca350403085550e063162032cd4100c215442aa89d10d1e19fc03284f4821b17dc095406580ca35040308551023604aa032c12b00ca01a607e8d5880cb119c94c8d4100d201842a8855513a2134c095810d18c631440878c2103c204c43e087b910c21f9411080650a4a2f4c27e8c60826304ac0f08d4100c2155430b8bcf250626e4630410f8c3618549398d4100c215540868c5518c6119c94c85ab00d215444e884d3095e04ac020872f0e6201340498c372b52428c62b8c5b024e0124142816b0aea318424b949c821b119c94c81091a8201a403084af0aaa04ac02086870d1e1cbc398810f009a024c851810d024e41ac2ba81dd0a16038a087c467253201a4087861b0c2a49cc6a080610aaa042402084af08ba2b7a087c12b02ca013c02981310926043c835818309ed124e6a080610aa215544e884d3025631ec6128c6d092e18da233c61b0c2a49cc6a080610aaa1cc41cb413182561f146a080610aa2355461f8c7f03ca4e5a08dcd590bea35a2059c49b21cd01a66a080610aa21554095933f00ce4a640348c67039a3172034cd4100c2154409581c7038a34aa033cd4100c215442aa8bb5025501860958d410c2a18640598061096211b42ab84d309d2046c154806700d226a463281c31831046e6a080610962185430b874b2c1646a2034cc170386318a033cd41016601845db812b042e4d2450840618e9a01a40308d650516046c67b4061826201a4141874d1a8202cc4d5812b0d0e1a4430a867f0c2e186c30c806705220184274846d0952) (ReplayFast.packedGroup 6 0x53c498b937b06a24e7a283c0072aaa45dc15486e1097e44f428593f9020a410c3978599228615ea27dd55522ee0aa435a86e1097e525c277810908ae017c84f90db06b513de37190350caa4cd4895905a896b06e49c1449b86d6465a23cc6d70a5e12ec810856b0bda140218fc6b5205509a632b8d2081570b540de80aa81c728942de8a32819b04148da80e3097e0c7a009c049002609a2006c7bd107a0334006847889270abc1a188a70ffa0b6223fc533128d119e00387470e960aac8ed445d878648f41df445b81be1bbc21791b688b3001c37784870c8e409c9098273217214f40a6858086ef0f441b98b43072a101c82d4349896e1b34280428586120c1c7b842359c2e383c1828e22805b00a401681aa843f1b0c15f80b505f505468c381aa81bb29fc529841714ad01e60ba95aa80ef0ed4ad54075840e522202ac1630285010616280dd014900fe2918519168100f6204901a8077001c044845d05521d2200dc6b10cba18c200cc44f279d005e003804f1535005633e868d05fd001e00b8007046a312c00a8285131a249c49a8369082600641e39105043d006600a8235124e312c49a8007131a0a1400b803d007e0e641fe8cf51066440ca14821e802b00544a64017802a2534020801723e225ca00bc03f0082005c31a8972802f245402a84011896005401f804112e618cc358865306ee25fa00ac007131a312c01e803f2036101c11a8459002a10cc3c289270692245200ac45900ee005c0a88075007a00fc80d822f002a08d40708079003209e4203803b124e2454471893511f60d0c4bf806b003625e405482651ae636a40f28d9288b308d401e803f2036101c61a807700ea005485f80e1045e422449388e311f625740648e07007a00ec6ba81c31bd110d615783ff05b216dc67a4349868625fa142c28512fd015602a89868037015400d8958850b437c1a44055a726245414280552a1e0d243b9867d0f0e104435f8367007a00fc80d90ef12fe25644a6945f11c5103620685f90bfa395a206ce8b0bfe396202ac0550812253202ac3fd069208d402a86491896249c49a8cf51066440c3d1821fa3aa25e202ac235081a30d41a4821f12fe312c1a4840d00aa10241fe8377846a249c48a834306ed0f260e181af1b31015611a801900f21e04a508279076601521bbc235124e25e44a6893506270acc1894349800e26321a3c265213104360868e2684531d5c33d421f8d661b7c3854007800e261c10f915f12b1087ea74821f12e60d1c48a86a9046a249c157861112fe1acc36c8755007a01043b885c304524e644b489630972424c4544347a9d2087c4b9915f12b21a9c308897f046a249c36c875521de493c1fe894d11c60acc33d822912d10d1615994f8843f001c10f8986865739a46e181c31e45087e3c6821f12d909b62da81aa800f5884195826d12ea010401e93990f86001c399950f12e625a44b183fd05290cc636e9610865758844ac89750bc23d62142c235124d006e35a801a846b08d4020803d27320a1410f822922be312c49a896312b225b44b4878d231625fc43f8ce70d66441c48a88e3282a4bf44a64285808200f49cc8235007e0a1439387c3000e1784399839707fa261cb10896312b225a431787130e6e25ca14ac7370e250a164ba898684f719543a34277867641e419a4145808e0512136c03f00821ac431a42298a6a00f4020822884770b547ae4235a3062632114c5df0abd088672c8db5036e3b7a10fc5e30e4d02f60f58ea6815f1ccc2ae409da65216a202ece5b298e3b8202dc6c305f501666c38e530362390202bc16b1ce901561b594ee80871bbc21a823504ee574486b4007807a01042ec85350abd0016028804d0d2e1a2c19f400380a65622000c049008a1edc7578dfb008600040018d95000e015435a86bb20b600147548ed100ae08a475a4057820a546202ac0430f6e0154358823b1d960124757800700860154358905b1d52000c6ca84d71236265c169861f1d6a1c1c76840559d960154768822100ad015602a8007000636540008043008a37ec0248eaf053e18a43158ec71d52135c48d82d31d6a04141af4057800e000c6ca8923133202a44794055800e000c6ca80491d5e1edc82d80051d523b4411089c71332187c10f957d1d8d001e0018d950086012475787b70d861adc35e80051da2001c10f82211331001e02186bd0d861edcabe8ec71d961edc0248eaf00861adc35e80051da21b0c0018d950442135c4cc40038086012475787b700061b0c17986b70d7a3aa40028ed1044209ec4e34005853e12b431f8666800701149cf8dfa800301146fd80011b2a040402b400180020b3402a8005073601146fd80491d5e0c8c75a8043000e000c02c805d00b60b4c754905b07120e3c30e862d1d6e38e4763904b0792208c054845a80af000416680451bf6024c81c400180aa010c0228dfb00023654080809305ea027405e4001800a0e6c0228dfb00923abc1918eb50606000402b805900b60d149788811101e209489c80af04da38e40e181b71d4e3a7408181fb208a412c75b426d9d96136426b8ecf0aae3b1a10fc4a91d96135c763405580923abc002826d04ee01146fd832f06463ad4181800100b63af48ce821f00aa3a9c1428d9525e2073c0de8e391d3a045c04d81fb03450a160248eaf008a))) (q (q (ReplayFast.packedGroup 6 0x1ec0eb803d15aa300413984f70e3e2cdc836846c8e3f2b9c9e48b69174a035c3aa446d8fae01ac32a833103ae00f44698b130e7a554c5bc84fb09ee120c23e8b69003611b42e28ba51f823d8c30f8fcc87ef075c469888d0db21df439d895b175501ee1fb81d711a601ec3be873d162501ee38f877b00d6097432a83f703ae2074589836900f60ea23aac5c51fd91c7e1fb81d711a6223441a8b210e7a1df433983e5148d0fde0eb88d3111a0fdc4278baa87ef234c38f95530e361b5c25d88090eaa0acc1fb8d4d0d361eba38fc71f03ae234c4468bd90caa3004aa7877d0e76255a38fc1d711a61c7c42486d90efa1cec5c3484983ae213c3ebc1d712251c7e0eb88d3111a43fc5d543f783ae234c44688350db21df438f909b031a291a1f2c369031a0f920ebd511007b22a401e876f03ae40ac0eb88a9007a0ff42e192ff11a6223459988e11099075e454878d03ae0a8e9c98a9c83af22a43c68a17007a20d44b888f8807b22a446990ef0f1a170c41a85a50ee622b4342869b0d821afc5b38a9d142e02a44b3877d0db22b4c4b88b3507ee57d43eb884915ea17fc0eb8129007a51dc8fb82a30f92096a1fbc18703160fdc2178a6a92e306348f649678f1a1cf439d8b11170a24961e89150905f1964417484d91a620d41ef8725109922a649288a90f1649b44adc65512af586c5c348a9924a170c469873b0a5e1df433888a910f2218c936894b8662195423787470b0615aa492c78b1227234c4468baa91f3102459a48e19666063450a488d8da2546a427cc0115a9213604e83e10e3e580a421d58521091af620386bc900312fc98b81050f2e143a3e9c7572b21138647d8454806f00cc01b8039006a39846c084e91cbd137626e84e112b5189e2ca915889c300cc01b803511c2173c313897110861f4c4ab86ab09c2213c3ed880103b6061c0c5818d11f2252c1b6948328a6244c49282af05b51f4e470862712e2210c2e787d289c31aac270484391c20ff420184051296244c35ec259201e0af435e947d2905189e2e78033006a1a9439b8627111a210c3ec884d11821384430960d12ae100c489859b0bc2252ca41818703ae085c3064627806e00e435286268fa717843e949618cba486a4adc96712ee166c2ec91cf202241c497b84dd12c2256c23b88e10a6a44944ab89b38bae3f7a4c2c09503451f4e01c846b0fa63eba312c4330f0913764bb898509ba4d6c48944dd8bca00cc01c833d12fa255c35185e3237625c4312888d109a13744ad901111c249544b349ad8d6e454c4c790ca8c4b1a7431249ab8c92438a4d4c74f29161c4226ec033007212dc350851909b92696115822d01112556368847712a921be32e939c90470f1c3a7464b884221ba270c033007212e42e584e08c4b00dc01c864b0c491f4e01c803508d640341c78e848c4f1cdc313439f83da05841cf88230fa6412a4ccc3a10f9901de0ba820100ed214e39f84770da612ec29788530a011fae51287ed17dd001e00387ea877b001c1de43a5800e0e924cbc0071a7d263e0039618931b001ca954987800e53424c0c007287d25fe003944092f3001c9834975800e559a4b9c0072b1525b6003922492d3001c8124963800e52ba4aec00729b91216003848488c7001c23148bd800e22f24acc0072611254e00390ac929b001c9864947800e4fea4a1c00727fd250600389be927f001c96b4935800e478a498c00723c124a600390aa8a7b001c29e4927800e458a229c00708a5248e00390329243001c4a0491b800e44ba459c0071165245e0038ff6922b001c85c4909800e42a247dc007218123ce0038ff491db001c82748e3800e410a018c00700610226003808891bb1d843af81a6914f1b642c3489f83fa227c9fa8179046651ac040807f0206166c91c92e30e2221b432a95930e1e1a14453827d0672437c22248a7805e50bc23685d9239d227e44f81fd114e0fa411990df0882110c91c86e30c024d3ca88840e914f227c083810b020607f45a1886d114e1114220942107e2406c19c905b29ea40d2453c1fd168621b43bf489f83fa21ce8228233045e168c3a5487180de08ba437c26510bd21b636f94de90c31cdc85a485fa1324294ac6485d84fe480414f874e90b31cbc3959456907b08ac8a0482382c2050235dcd1b0a661aea27bc4f725b9206639d9242902b106463e48118e665182407c419205d203601b95ec8b0f1cec2c347fd8eae52fa1a4c51906911fbe3b091ea8263109409847ed8b922efa11bc103046d1fa636b889e8fcf12fc9ab47c78da6469a25ac4131031044608884b48083132c02047c5820e4ad23e1c4331cdd1f062ec95a68f7b03b4ad747b78a66583a000c04700011e463ac94928a431b3429047278ea6530a386c4252a911c2e01c91bc8e0f001c25982a9225d1aee0fc92c68d530ba4a0446a7880647e233dc00729fa43d232bc36b025518fe39b86208c7b07846fc46378a6616442ad4633932225bc3c5878d131254444c146318ad23f72316c053009e14ec2c0462980a6013c0f2860f9d9213f476545fb809a013c2fac1e903ce37ea2f8c053009a3d3c70684fd1e9516ae06490dc8afb17dc2f98f4e8aeb449498584c32862472c88684ab20a613c430286c327d514968c5916f1859144eaaa91770d6a12fc37086190c2e017c9e784570a1e) (ReplayFast.packedGroup 6 0x4b84a894c6f9b961bf46e240f581ea31c46374a718a46147c5384c7181f203cc6b84c6f9b6603b470440f581ea03f40778d7698db05ac0af8e3298d73c9437e8f2c98cf39cc37e8e6a98cb295420b8a6e98c30a84153839498bf26243c4899098bb2bd43be45cb8f1e2d8c2e58b8a98a3293c5668acb15a21f1c56444b18962112c06b8653091530fe3788c50951f30fc4b7471f8e3e2a3a62dce571c6a07946f54c5989662074a1180610ccd315e532878f14d9315637882cf946a0b3a628d1670f1e30a256cc51916e12aee3788ad915762b6a627c0f11c1131366268a8f0a322a42626c6f106861c7c28c8ac88953014c2548088989700940aa4c459c02310e0f28e98988309f481a8396986301446184c3f8f1e262261ac0451be930ce95780e49863250c018823d072d30be0f28e38985b07946ca40b3809602ca614ca9706862b3a613c11d02a930963818de2873f044c1cf4c218e063a421cec411073a0cd455c4c1f8eaa2b5a60ad1331ab6307c2fc8d630bd630548a34c1f8be635aa60ac75f0d261a043ad85e90aa2480a608c67f0d1e13ca607c385025530366dc8ee3037a3cf2147c3870e690a361478f7f051a3d7a147c28f05263d6a03bc20100ee1d843ae844098170ed4a944c079e660a2478f4c0382d6592a408c28f07990dee1bd8810916f01640e488b6980311940184bef837206f46bf4059997a0162005c307001502f600880bd03be37ea180ca0313be064450740119dc602f47064009a26e0024008830097b335d46f481b71bfd27f601a80f3036e3bc47738ef309ae0a248de49fb9ce237240db8ef893bb36fc73281b71dd5210e3ad884313ba185435c88ad237615442a283830c69277642181810eb6561c30090df0efe475433e86870ee608e4b2287490a8a27ea421c8430e9605fc3a3875b0efe19f436f86e50ee21dcc11c964513ba0df4343913e93f70df439a49f9945228bc50449dd871218d21eed39307ba0cf450b43dd942227744ec8367142e279435990ef05620ff41be83dd106a1e7c8af9151210e2824506918b141d171650485c5141d27c623080308f9f099423b87ce93b327644eec36d140527664ec836b13e227724fbca1713eb28443c78a1893e7242427949f193fe104c95789ee93db27dc4fc89f113e627d429289fa93bb277420b8a1a93bb0dac4ff49d986d627744ec89ed083a105450049ed93c6105c4ed49d986d627744ec8411230127664ec8419082a27b24ecc9d90826276a4eec41106d60db44ee89fd083e108c4f79181140d2f4e0d595f300612f3e29791a32b351e662ca860a82831e640a04bcb966e228c5894bbf884a27ba3e7c0c90db643cca24881b0cf21f3a5dbc16902da05bc7284bb58136028419d4b4da88a126c90e4b41a5964bea05ec1e101792cfe6ff8ed503ca3a5a40cc18d10312cf67218edb0386367a428d3fd10a12cee7a18e81035e3c2213ec24304f92c8609b88c903be07947014b1f9dc617fc78a4a5b946e296a58cc1b5035e3a52420c52f10812ab65568fc695eb1cf439c873b16312bce78885ff1dbd2bc629195b6908306344209556954b148c552497381aa25ca577c1b70362395253dc1050111278650289e114f6295a502caef140a062c5a64aef8312064451947918f22379c6c881bb1b4d1e463c88f1b03a239323c8c1b7037e3a5237ad30f042a083c081808889bf21ec43f884b0ffe441c26f82d90dea1e42573c2b129492b8e36786cd0d922b8a23dc48708f646ba56fc1cf039239724b3d39905a3035c23f423b9ec208ec16882d71b9108ee11d8dba886b0d0c21a484d909a36c479a81cf1ca921364b381c510992b062ff85fd1fc52aee577851915c128be2918517145d2ab62fc8fc8945328ec510851914512aa621089ee8b6f16dc4414aa58a322ab2529cdd71cfe070c79e40dd81ba10745294aa3807e2cfc5a9403f807e2cf428f8b3a95372a6c38186ff1e2d2a6e77a86fd1df529fe37f8f9292ef0ffc4bb4a53963e10545ab4a47aa061d1a0a9c6850cfa054a522ca4516ae2c7c2098af0948b2914560842115fd291620d84171575288e7db85ff1e79275e0c6932693a304fc81848238c92208a4e5caa31552345455249c7831a003a4e2c9c50bfa17fc7e249c59e8217e479f49bfa7764ef40d549b99d3a079470249878dae1df4ac6888d0e7a2c624bbc2b10d5e08a2250c61f094249f24b8c36d08123bfa289c59b0c05141e283851326a5259eb038e7892b74a8c82d8c4692af0dbc12d49138e86099423b942b213123e61e8874891c310b43c148a98566106c1f0487d899a261a2acc7350ab2115c02f48678daa542a427c1170349213672a81c91b110a7614e827888bf117c2ce855c853b0a7466048498eae51c2328d05b0ca240d240ec2a505560e52328c6512a451f5eab4855a8f5f1b443658af281c7170c5128bbb09a6038c2eb87ea8ef7172443e466f8ce219bca974755abba2ae420b8abc89cf1a0c34584e727624f2a0c9c11303d6064a38fcb6706862b1a030c6150e69003e8e8803c80170a1c00787bb01960024005806089ef0e9c2b7447988364972236c4b90b9a169a1fbc2a1072101ee01e886710ae11dc23c403d8f1601ec936878d0f1601ec01e88350ee21dd43608a9d11f225c450b41d78ca61d2203dc7d70dba01ac32a833107ee)) (q (ReplayFast.packedGroup 6 0x1d24324803f050a2b8c4208ca71aca184434e83df16ca20d46b6879f05662b1a01fc783086642248ea9183082200fc50e8abb0df20f7c41991031396517c5b249998ee23a944fa47ed8efe1a2c33e8783230a1dc40d3823307d227da2a3c59b2112167c3bf86870d1619f43c18411230647543ae85470b8615142a885c10e6a0d9c97091e906de17a4966829d10861dcc9c9951307fa0df43f680c317b226622a3c59b0efe1a2c346867d23061e0c8ea89110ee2151c2af853918e228cc6228c6d2a9a1bc495591472c8a29ca638c233188b31144fa45478efe167c343875d0a8e4a7497091e9259a31c42cd877f0cfa1dc44888a3306de0dc4378859d0b3e1a1c345868d23061e0c8ea875d19ee27dc636c6f104064aac8a380a514e601b4636964499ef47a41c1837d081e0bec3a48cf7255608326bec3ef034d35de1ff8403153d0e1e1c386349aeb250c1cb4d738dfa1c0c7c34c8580be44d464284951a892b1e5658acd23162b1a6b8c3ef13091f3e20f87ce9adb4d8c11484b716dd2d965b08b65158e58aca1b4d6596662ca45968b2b0a4a2c9a420c841159e0acc5974c6b83a6287c0dd8ed893bb1b0c172869887930f2488d470198d62a6c4ee81af0e0122fe45f805d036a072c6be4cb18d8632c46b1c55109e5357e36182fc9abb56c49564d4f8cfa55d2621cb370f1e2cba5ddcbbb1a9e07846214d4f9c02077c6fb4ad995b22d8a68cce131dda07ac7584cef82124254038803a99433ae470e81eb1e052c86192908293fb27f45904c8999e633bc79d4c6f870204aa633c9f918ad318e0d881b51bbd309663786ff184928ce3f58a32988b1fac02e4c2198ce1bfc6104bef81760bd49d84b3f87161d22539cc8918c527e64fc8ca1167e2fbc62249fd93fa29cc72b4d0185d64fc2644c7031911313639a837d0e9129c637886170c2a58b457249ed94e227e44f6840b21b231324fec9fd1641328638189f899131bf47cc4c639f221bfc7f34bef83c2077c3818df6967f1c0c5dd49f9967e27e40f081df1be527e670381eb1d3d23264fc88c897b32b8c55d803f2b0220cc403870324ed272e55289ca97773a8c70481eb1db91c066338701184127e63f589f9164101765f7805c96433c4c74681af1e9928a69b28c6293fb071c0da8e4693db29c401f818913d9232662b8a330c7b3464590863d119127e63818e7693db1c0c59f49dd953631ac6a781af0dfe3a422e5c5cb19411fb651492af0fda266664482848fdb12ac378835d13f231341e48bd913ba36ac4fe8e4e850b1bc4957835d03ba27b43f68998846b0a1411a8bbb1f112b9699e8ae50dfe34026add4cb081d353e77a8e6b035e3c9269cca1d1a7131ae7a88c6a81c71fac0714cbd9e36077c7674a25944a15142a88c110e6928960328cbc943f071c0e681b51c81038e5128a1f01c534d66a78d5b039a34d26adcdab03aa3ca26a7cf831e42072c6e04d499a9e35246c181c91ccd353e7908dab039e393a6a6d43d214d352e0b0800a9a93070c0e28dc09a8f081c9d04c33986608324fbc6f1145e27da6a0c4c5014933e61b6959e99e733cc67c8dd503623c1269fc1c103aa365a679c1b3039a33ca687d03504fa0e521e4cd0f079206c46c14c4b82ee312a644cc891a7a362c0d88e469a7b06bc0e18da099133b746d981b7191134ee16480e489df19fc34784ee92af255c1c94d39942a283c5058853141927c648489f109c1255e4ab83989a6b07246e34d3387d2103a519ca25143e28ca691c9e5068627ba5ddc30f1ed11fb61a189e48fd71fb43f585d70b9e2eea690c1b91dc129ce0dd8edc822b0454aa542f387260e6439882f294e329c4539851914ed002e1d0800a986b011c61a4d1d86de0e5268ccb211d35344e0bb8c2685db0bb487b4bef917e392c0d88d8e916f395c0e78db280b322dc02c8bef29d638ea687c3c91c7934266cd81c31c7d341e52a821d165d340e0e281c91b1533fe33e868d0d0e0e0c17d4cf9839606d46ce4cf7855229ea679c1c91b4933be6db81bd1dc133b66d981d11e9921065b18b8b165e21045bf4285850a08d2675cd8b03963a32674c2f719b23352673c67f0d220bfa672c535287a461cabb4ce18c2a155466a863499b70b84177869899b319fc34882fc99ab0e1c0954cc3803a068a660d3df017532fe73d81af1e0532be341920a98ff19f4a924c6d91f632ba517cc7f145e31b46bf81d51cb531fe63f81c9038a07346c74c7fa91e071c0e58d8698db074ca438db6945f36bca438e52945331b463f4a1d8de228a4517851f143912ae255848e997b4a742784cb7836e36ca659c095276532c636184f4911f10744474bdb8d962f6a657d5f700610bce17993d68fef1a0c3fb4ca797422e045b9885317191386270803099473dbc5bc4ca196d2148c5ce4c95875e09f261ac04b186931fe63f8e3102c23942539ca7114e5324e28f852316bd3246080809318664a32024c0470091322e37584c78a22123628684c70919321601c80fd1909079e0ef81e71e1531b60b28c6c989f03fc6274c899cae154c7a64c85893a44d2024c049008a37c2641c52f2429015e5db805698ff059c0b2815d1d4126664cc8e6a94f7013453d4c7d81d603d4026808898f701440444c73a09a501421e49999efa3acc4cc8f6681db03b407c8e1485430a84153839898e3) (q (ReplayFast.packedGroup 6 0x353e39e8b069a8f171c6a1c78b172919be3378d4292e745944b94d4396fe2e2c5978b9f1a7a48e45e4921f142119be91c8d3d18aa2fd45bf8b8b165e2e7c5ce8b9b16162f24297873b0ece10041b4866f152e1df44b088cf24822c3269ec813142134e670681f11d4d34d67858e83036e376a287c6e10a1e45da690d39f017e02642884d098bd233fc9cf913c97772eec27c94ec99ff17a42a894f0801738ac7c98fa51eee002c7654cf789b6154c1a74cef966a06345c848139716173c5ce434b869603ec4094ced9d023c240db8dd8989f02dc62744db89b639746dc81b71dc52ef62e485d31779305e6f08e8f036e3c5226dc4db1c9a06c46c844db838606bc6d344d580be136c26a8c168dbf1b7ca274ceb9d9e530478d4ccf81ae53d483845158dc21452627c6b5189d330e6aa85ff199132f63458708996f25bc1ab450fa7ee143a653ce2f03c23c6a64dc9150a21324e1a9835501113246207835786ae0d640444c71882e2c42637c6830d161c3a636c78b16f131ae10983e90419319e55d86831a51313e27c870e988b0f5c0444c1f966a106c569408d861202325ecc0272a7d2f4e159822897a31ba4a764bc9a70e2e7a5e3c69329d90c7618e83270d312f167ab8ecf03ca38ba5ddc6810d2613ca4dcc7551a86307a4b1c49d101902f62678962802302f44dc801096cb29943c68a6e963304749314a1f943e1e343c78bc895b3521479e405782ca015a05ec18701792b1e3ab94e286f70dcc1bd4077876a01da408c167102109b6051826c95771b849ab445f8a6e117a2edc6b3205515d62ed857494ff0574960466181f6313a273c69309cd09563308254911f223c58a415ba48a56aa098c15b0262106459c49dda7622772539c0fb01fa3e4251fc6f1084e1e346144a1f978a1e245e34a1d8ec248a20c9c76107d60e9439a40918122064a4fcca0f0b8e28624eec9dd207127de25f93de89cb3e6c53f8fe889b313643c7878d1495136651f878914790cce26c8fe51bce135c7ec432d88ae017c199832d09c922fe30c86170d1e1a1cadf48139026089a26cc4d91bba13546f044d989b2136c7e9434f917e0d3c0da81cb1b4d0d3e77181bf1b710d361a7834d011127b6954879081df03f40778e2a839b27b44fb8ee3039a3c6a4fbc1b303823d5a4f6cf3d1e0e06d47df49cb939627b44fb8e5b0366392a4fbca1f038238ea4f6c9cb18d6071469049cb9396394c50f8e7c939731ac79d81af1e0926664cc89cb1dc606ec72e49cb9632071c72649999e363a540d78f5693034d8466648c9999e35ac0da8cac917f379c78d81b11ead22e645c81b3039a32a245ccd2d036a326a420cc9315b11ef69ca87bd1b41017602e88bf1082365c0e88e3a908306fc0dd8d7e8df31be46768e568fdb286c3c68a108df333ac0e181c71bbd095612a92bc8d3b37b46bc81b71c0518d665e8f56807f422401f45cb822e06aa1b1c11724c503de6618980807f00fc378918306c603dc0be859d19dd03de01f855301ed0e1e200831281ef00fc1c383630c6a51143bf867d0ee203dc343868b0f061d742aa85490b3646146a7873518ae35f45dd85cb0c790d8e01f8553007e0d8c1c394450efe19f43ae8687181e1dcc34e8c910d16166c8c2811918ae498c4fc469d82fa2f4463795c286c700fc2a98362870f00fc378838723064a940be8cef23060d743bf86870d1a19f43ae8c0f19aa0bfa1c3c03f0aa600fca7d81150f0610cc3bf868b06c6324434e820d012a045c3f6436386c61dfc33e87710d0e1a2c8c191d5007e1d742c192ad0c1215248c28735070a31fc4208d351a710d8e3bf803f0d0e19f48ea875d06c61bc42aa85490b361cd41c39645228d0d8e3bf803f0d0e1d746378748807f00fc0bb875d0f061dfc9678687259500fe378803f0df2460c45c810905420d8a429c5e90b8314d42e046f98eba00fc37c87830efe1a1c46488530a8a04946b8873490a7166c3bf868b119215142e09089007e32444cc89f90cfa475437c858313be315c8af877313da214a464c59b1191214e52f8a6314d2214c53048c991921dfc33e87710d0e422401f8c9113321be43ae8c67012a461ca3348c98efe19f43b886870d16422401f8c9113321be43ae918511920254a334999807e041c0c086f9045d0bc620782f1072921063048c3e8df31be4957803f21124da4106877f0d0e1e0c21988410eba02548c394a6908300fc8ea875d0f0642243bf8c91086612ac34586870df2083404a88410aa215149b795ad08aa250a420c77f0d0e1d74844803f19221be41068125012a1e0c34584330fdb46140d546f9807e1a762cd92a881ef2c848c0908281db03dc0764635830251aa2a3c51914150f7e68481b1035e36121e4c2850e060f22142c2851c8e34f476e4285850a34f40d88d8a850b32dc72b403f8efe35742cd877f0d0e1e0c8c18547007e1fb42a292e123d210f201fc77f0d0e1d742a381250b364224345867d23aa12ac3c1843303fa00fc3b982850a6a066c46d918506de15445478bd2850b17a44fb403f8f061dfc343875d0a8e167434591d50de200fc29a91d711b646146998cff06fa15448f8933a807f0ff42a3878303fa10cca7d877f0d0e1d740928d47030e166c844867d0822460c8ea85830356009c14e89990a8a15442f48735070618d49c9836706fa) (ReplayFast.packedGroup 6 0xb3c05589410812457c8eb875b1546154c2a4838519a61cd2551d4511d4a0ff42e18545154623e41b58c5895472dfc5cf8b8b165e2f2490f4941a7260b3a44ac89512810d2e9cf931b1896083214ecf971f520d2c7ab424384860a72512c551189e17a24f6cadf1b7207146c847cd821208d2272d1a121c902f6a31853503ae1d7c05e820e846b461c94980bb0132170208dc733158102ae0558745260a1c4408d41d78e622504a6c40bd817a4b3208dc4e5173502ae0ee8235040607f41009305015610ac2179147255201fc08d86f1091a31bc2e081d724b617a45198fe51c5e3ea47678de71f2e0a4c199816100664ccc7bd8fdf04f200bc9e2411b846a02ac21981fd1b0502ae9828235040207f410181dd228e4aa403680ab21be123463785c103ae27b4344868d0d0e1b8c36e80a5087e12ac1cd86570f9a54442a285510e6a046c1ba84e08f9b038c2f48e950f221f3476749ed98de513c38786b301c617a420781a11f7d075e98a86b51ac502ae6a0914700da01fc9548235040207f4101841113da4d0c3a480bd01565044167875b0ee61dc432b83fd0b86284460b89fb0e062fba055d14700da02f403f808125520b3c3ad915f0cae02ac1fe81d6817b170405e88da93db451c11a81fd082210fc3a48d7f144a27b406a90d7208e55724f6d1472c8e01fc04092a9059e1d6c05583fd181e075e50889ed182e170c551884117ca2fec90f8bec81570b3c3ad8adb03ae1dd492385450aa62a9c0554adb8cce22b41674a25a2be0b3a4acc369244511767128fa11f163b147b9833381e2352a138c309061e3daa11dc271276908d60c09147260a4aa4040807f00da040c11d8bc70ec225643888cd90caa322c68d8199074a117411a90ef2a22151450e42358ec2363c1f58a1d181e4a742a28a25066628cc11a8ada9b1f470c47d91e89917363c34887611b1e1cc41fd4bc7a60a451c081823b091a437c3888cd90caa12ac6c08cfb16e108ee8a38103010208ec5e3878119152f1e8a381030476504445f806d00fe02040c08bc70ec2366416787730ee20fac95b4d998ec2363a5e3d147020608eca0880d5117e4aa49828d991b3a00b4ade86e7178e14426cecff3059d3666a0882cf14221dc42a98c1717361c0c4fd4d8f8dea2d749664d81965e2e7c20d8ace84771e0c8a3810300da01fc95493051b02346c6c78761074a08ec1f582cf22be1cd494e85451b270ccc5b14d8f9b0e1fd401693c5059e1d6c3a49647024a06ac6c992d51b1e29126c9ccfb1af22f5a6c7c07f066a362e83c80d09b0f475c1674d81a28e01fc04081811b021bd26c1d25b059d36068a3807f2552060411d82cf0eb6457c3a49647259a360460791bb268a256a6c0c5531422305c552c841173508ee1678775115a491c2a98956815702ac11d8aa49aff556c1674cbd8d0632f26bccfc70e063e2a4aac52f12a935c634486930a21359e7808e79036e373a6a0c03f1735336699190e097df2fec5f68be5243e2d4a500ca0117de0302500c4ed13b9079e50081e71e8930464208c10985f4b14a2b4c1196ee145c5b34b5da48a0dcc5604b5780be115c6084ac1926a0fea553d3b912ad0a3e66c828f05ed1566398872f0ab1117622e827e83db2b04553411182222f040f68dfa81573e4c78a8fb71bc23a3c0558fa495832b045ae4aa795823d52152c2a512ad08fe11f96368f6b17f45ab411183de2f02055c1110f6a02aa246c48d154e504a246c6e10a22504c32a848c985b0b146a04a0183ce28025e0ce251e1607ac7624b5582c605a40b78e3283c72d540f1960496ab3c2c0f48e0483cf2d540f38e9c96bb17e47a74b578bf23b721dcc11f077205625aac1e303be3b1258bcc2f1bdd2ad66dc8c2d1af52ace7128ec503ca3d122e5c0950b952a9e256850c951b3efc79e81cb1bad03de08b80f6947b28f4553840508062a32553cab507fe2d52552caa7154a2aca57fc65908fa473252cc6a51781018e0c6806294af36bc0df8ed8947b28f49f689e681bb03745ab8a5708462bfa1d0c3a11ef1280677181ed1d4d0efe39683be93c71afca7249db93de278c212842113b526364c68a5893c7280420f89e2950714d42ad4a5996222d74541498d9622105c2118a5884e709cc19c49178e761cf458b400f8a5e003a2e2c5c50ba617245b044fb9af235c21bcc36b07a254cc91b419f8eea067a0d0cb9d1422101454b419f89f6359c48b819f034250f40188379131935f616095c89acf17bc6be8d671f7d35f62f78b9d09f628442eb918716c5359e5ce9527165d17be2f78f52988b0f646224401880235dc5458405166d100650189e508022862250c98f0e8d0a4614884a09a8f0aec0184cf187621d32337c75f217513ee1678cf109f619bc5bf8b8b173e2e745b191450a5e1cec43c879f10c6234c91c894b16162e6444684110842511c5674cf199e23d4a27dccf10cde2fd427d8feb1eae359c7df85fd16e22dfc5c58b9f173a566c25d86d70e7614bc3b4876710f621e48108889222a1044156920c99e317bc69e487790ee554a2f7c5ef0bee3d52337cd47166e19bc6a38cf11ae22e4c5c3883b2ac648e46b64cf18cde351c6784d798bde17dc79c4cf199e22e4a6b6c9b700c62c4a6a3c66f1a8e1e2c59c4d479a8e35b46b8cfbb0bfa3cea6b6c4030f16286a6b2c6552999)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2720c9c2592c3904eead985350d1652f443e41378f122e42031ca110077018c09d84330f0a018c01d813b0f8610cc86c9089249e1e043c3867d0ee2170c5c5875717362dc45cc8acf152e04dc25d86a3055e52cc43d413b82764224031413b96fe018c3108193255e04ea0c9d1d7007504ee5978b8b16e22c2c567818d0a5e12eca8388a2807700ec86f8062826f2dfcacd8b70807700ec03183610f8610cc09b89c313822f945fc8bed17ae14bc2e784bb2b3621ec43c88552206218c0c98b1d0e861e045fb86d308ee426468a8bcf2c1214042b7828b094e03cc09d912683271f0c5f6836117ae14bc21983730f02533c5fb4137973a00ec03183610f8610cc8f2819321b21a7c3a981371a7a2b3c5c58b7f17322dc454b8613055e29620c9c66500c500ee01d92af00c502ae0998126807700ec03180ab0f061044844834480772e7459780630076475495784030a6a1fcc8c3875d0e961dfc3c1867d0d1a1a2c343819308221cd42e093b910660df4aa0880728fa294a0c9c68b0d0e170446d818706ce547456741378d9e1b24576406394222e7c09b806325fe289409b80630076245c0d0889506da064c91c827b28a62a5c5cc8b0b159e26f44cc82af08420994ae591769333266443789bc912b245c51281370076061c54681a116fe2e2c69e88ab0f3e4b7c4628894951b06848ac8998922f289409b8063290600ec8f2923904f610bc1048917227a26f248bc03b146617a448b4a598976424cacd4a2580c6067409b803b2af20db4a86923904f626f65678b7f16e22c2c3258b98925f14dc8fe4917a3ca520c2038411085e061c0fe819f135e26f4453892e8327245c6b28192826f018c167840928ee04dc512925b2a721dd45bf8b8b030e10442e1858694a72b3c54b8b0b296e2e62512c19d24b52576215837312ba304c5ae493780361974adc406380c62cba33bc7590ced22060c68ef688d314bcaab4063973e11a43108bc923ae2dfc58580631715188601d923888d302ac5978b9d059e00ec5cf9239126e2f244b788810c422c34358865d0c5e55ec3a7846918891886352827b173214d43a386490c422334446493784f62e645858acf096a0f1c3a5484584ba4262310c737108a1e6c31089370ed9238eb2288e30a191996219878087bf0f7c33244d1805e1ac41288699201a13421e2c36b07892876161954293db045c705434596e22e2c5bf8b2f159e12ec297834491032e2c5ce8b2f12b22c2a327cc631b651296252864f110214aa4cccb8b16fe2e745b18295172d22565ce8861172d204ea80870886974dd465c41938e761ce45f141378d96494a05ecc29173502ae5ce8403165d00ee01d803f2a8100ee5088193026e02ac01d90ef2a22457c680855309b6064c01d95110aa615148af80bd026e02ac8778d010696102e6668c69038630721d2c3e9087d0d2e35990ef0eb62874a768705189900ee0c981370156225401d834b22be167c45f934506ba4fc41d2854900b90d2e01d8193026e02ac2a9834b09b50e963ad80df10250d2e0848998807722540c980bd026e02ac1a5803b1d4a045c9a2835d01be1bbc3ad88bf282247bca9a403b826e064c1a588950eb602f405585530a8a22fc14e876f074a000c2ce859f017a04dc20589ed01aa00ea4f6c02d0eb656f437394ec874b0d7406f86ef074a53b244ac193026e02ac44a8cf7021226640e6915f1a0126662f38955a726030244ac34b112a3a942aa84f11b2522562f38553154a13921a5d299021245ac94941938b3a167c0c982cf026e02ac65b8cf7155e3a241a541938b3a167c1678137015632dc0d0940903262a342a9829c8f9b2cf45778db1035e3622148c16505210396207836f049a0e5205ec1370156475c05e87cd142102f62cf85c1099e1a3cabc85350ebe02f44098105064a03923e6c19d026e1f342ce859f1b0e02ac44a819d030e04dc8c3859d0b3e361c2e185510c5e25bc5ce8b2f172e324c52c8737159e36048be489592de2e745978c9108062a320ebc72f03ad19967288dad036e3b5a272cde11d1e070c7a7429d93da294a09bca110cca1d6c14e80ab107219948af829d2ab602ac2c1855309b64f04106813716fe2e7c5c58b630e7614bc272846c9073073444a89989027084410692d12599199650882cf01560a74332883922ee1ad469287110b06192440948398bd220e40e648959302303a41cc5e9146626646b488c9181d199663785c0853b28442ce859f0156160c551829d21de475c3598d250e221924332881318ce263c4df83e928c5204e5bf8b9f17162e644aa8b7087d710fc10943a5a48a344c635429d954602ac14e81a1074a0fac41c88131f7d20e60d085530bd2342435a8d2514a612ac9cf8fb11c424e2c7db43eb874a0a740d08aa30156461ca2888390aa6294a1d2c29d154602ac0c9429d95461bc405581dd059a0fac1d2829d0e8a1c4214ecd3d053a3d5c0b58fa8874b167c51283a487d72a8c1f5883998de46121f5c8950a6a461c0ce8aa3035a061c2e185510b6a18bca1a873506d62e745cb8bc9159e2cbc52c8838874b1c444b7898e832734cc20794630ec20fac1d28193253a303c2a2862f12b6344c635939f1d492a8e05582cf23ae457c5518775248e1dcc2e1855328a21a6c6a48a5315be2dfc5c58b9b16c614bc38190669547) (ReplayFast.packedGroup 6 0x509c031901101b60f8a23cc1bf1e010f8eab18b8715aa2e4c5b4846922122f2a139c2c104e5006603180c5019600621e9c47d0cb2534a156c213184e084211dc96911e5010e32d823a80330ab402180df21ae143400c922e84df40d4aa84043855a1bbc808861715fe010ca5e826f134a1bbc06f90d728221a4ca7683d284df09bc32d864487a71a4c377947b01be5164106811525964b3448a8c0b00fa0394a3f8058855b1244808956317662e1c56a8b9316d2106c2e688a68197031484480ca81b71bac3ae912d0bc21f9c8c7800301b627dc22b84610f2e017c3c082030c0a250c94e40cb818a018c06581938326037ca088003107a12344168c928327000c41e859b135a4bb44c789a8819711e45d88479167211e441d80cb018a064c0314229988a1d2a0c9d011162a2e245ca83690e860634297822915ae51ec5b5955710f621fc3cf86772206441cafd873707c6481c5508ba7055a19cc208921b0326509432483d3175908a68088b95031a173c34f82b30d9e104c8be86690e6e08a45d390d516d5129e15885b705b112960ba92cc88f3032c06280630f1218848088b1106d2105c5c8881917090f4e12e863a8197032c3108b3881970314031828b019611e406f899107a511e614580cb08062ec456b8bad0d3e0acc367861320222e5411483d589222daa065c7890196037c4c183d281971e245c2901101950f4e2cd95c325da1d1c1e983d51246197c471428b8dce52f42cd95c3105e4bb449140cb88061e245698cef1722307c46a88a8818b032c86f80cb00c60d24062828b176611e459b40c388ee184c297910f2c12296443d80c3055a440c422833e88f32e4c23c8b87031a35b223ccb93170e06343718b790dae12ec440887b10fe1e7c881910726722a7c6bb82b12a6e0f8c5d2872329c225dc7b78bab16d226ac45a428b8dc60d24145847916a22d2c5a385cf2b6a1e7c462883b10c244ac5ac4479965a2cac2e7873b0a5e2ca4ada88790f3e218c462894f0dc606b499c840f08022184598894b094a1854358862f16662c9ca6d91cb08ee585c6e8428b851611e45c48b7b2b6a1e7cafd933915410a2e23c828a894b166c37186b52b2646646988353134911e623c85cf094a2db44eb879f2bf64ce454944a5831a173c20186e311561e7c46295fb10c24ce48958a9888f30d245b784a716fa0c3cac688cd201223448818b09282a166c54a827b266a57f45c7430f882e2c22062c0c5166e0314031834917660c3c5c3873b16f222043cf88d308f22b52187cbdf15d21cec23c88cd215e1992186d099061e48aa185c7210e361c8c33b85ac85170d245ca40c580c6032c1a486f10a3a0c2c5628b5116962d1c36d85cf097656d443d879f10aa440c462883b10c22d6431791cb06622ccc30984771a2a4264915850105160c34062872709490c2e28e8b2b0a3a2afc1a48bf50e762ca4596852f0b9e12ecada902110f61e7c88188c5157a148459886110d4a2184444840106161adc84c902b1665148632e922e8a3b0d2428e8b8916f6100c5ca85cf11021e7c46295fb10c22a844b08ba68a3b0d24253851d16fa353c201900b15951476290851d1599148620185cf0eaa487a28ec73b0806402c23c88cd201233d458444a78b3648e2248c59b2359075e589864b175504ee035826f238e09ec2d189211926034c66c40cb80c604ec0eb849101962d245a28b5b169e00fc25392af1585129e8ea94fb16662c041329099112242bc685959a819712440658bdd17d22fcc440887f220e129c9578af8894f063445194fb1649032e0ee91d509ba2e1c5c98bab01962de2248cb37170e2ebc95791d529f62b8c8c3875917562de456a8b1316d2184c15982650d4212dc3d6909d2131075e031813b03ae0d2459592af23aa53ec5c284030d3e2df45c18b6d15962c1c0c684bb06d250da0ebc0630276075c1a492af29f647545998afd16522af425382651279075e031813b03ba4abc3c194fb08220d240eb8b1106d2488c5c841d7807e1a7c3c1841123aa1374201922f2b8619241e381d709223454065889120121e6c30185c30eda1c64ac08acc89232c3c1b49223171d075e2018b75160a12d4564413b82762e2409d8b8702760d12065c4770da61cfc309852f0976220443d887910aa440c43185050a02148468a856b0ade1bdc28e864d28361ff456387bb056e032a09dc1d71766018c09d81d717621a7c5ed875306922dec5d686130e7e11dc5ca85cf2b6a29649fe887a8693176428941d789222ebc031813b09222cdc5ed81d70cca2eac6518b79172621ec25d885522064be20ebc75f16f22eac23b855907fa317c6bb81d70f8626dcac6885f11a2097442a943b069222f45b447c3a472195c5a146c98aa6182a2accbab0d92156458946c988ee1cec20b958d11a223349fe9009211913de27b9098892304ec03184910f122ddc2cd8b912b6a21ec5d491032bfa1d1a248c7890bb256cc8c3849116ee2ea45b38477136515663af85d90a6a166c2ac92c4827704ec5c48b87068b1e245c2413b80c60d145d9883b16f604ec5ca85cf2b6a1e7c462859b10c21d1c3298ba6868b018c1a28b370276570cab18b9307a235b2332cb7911022e4a1a2c3450c431e2459a44a7965256d4596434580c6100c2cd813b0f1248e45c88cef162214bc2e78369082e)) (q (ReplayFast.packedGroup 6 0x120ea48906e88c70cf401d444d8e7e113222dc5c92b35113623b84218976566c5e7887b0bf24b92202cb7b08ee2eb20ecc1d917650ef61ff82b101521abc80f4361ac4e2e4218ac1cf1f790a7e3678bd2853717542e48b928517387c75d8f9d1f060ccc7b6423b809a014c28a41d7a7ce3f2a0cac4092745064e7e58f0b037e376a06dc13b01b6051e1b080188277018c06d8019028e018c06d81930032036c0ca813b05360d748b381d70516006406d8063032a04ec14d81d70476104457a916716262eac56a8a9f04ca0abc83d423b82760a6c8b3835d04760a2e0ec8f8a847704ec14d8ad50536459c1ae86d90822185c8f486e7297a2e1c5d78a9f0e761a8c157823b17261df468288d1100e1f4c18a949516d108ee54f8baf08220db43b0819d099253542a084df12f22da469083fd22921a64249823b0d8a0974a3c41d7832a2eca09dd1e50d7a04ec208842f17661ebc57a95d5175e2c4c5d28bab28522b520cac06301b600640ca814788560db43b08147254623e491c828b053e12cc4b9419580c6036c0ca819301b600641de80db00c6075c1eac78915a5075e36c81d70f120d14588873b08421df446690af228a16b20ebc78903ad065603180db032600641de8063032a1d4c5d88ad715421a7c3678405055e40445ca85cf089a0f543fd87ff11861db438a889d21aa2ffa1ead54707a9113615786cf0d3e2e9c308886111861f4c1ea419580c600648f286bd290604ec0ce81fd030e2e245ca8bb115ae14bc0ca8891215e52042b6429b885e037c405829b08b504ee8f2842f0c2e04ea1dec42f01be202c22d91e505373fbc14d95bb0559065658a8bad28522e9a09dc6e7297a4794a41909f032a066410483bd0c8e50ec09d43bd880e0af496e941127210c3639f87431645075e8088b908277120c01840db803242fc09d8bb302762e1c06d80190a3a04ec0eb86e306da514c0c3842f058614bc5bc84bb0dae16bc43d88790a0a218c39d894b1755075e5c3836d28a606640c3842f23ca0b0c1de852f0e762de425d86d70b5e21ec43c88552206218c5d78c5f03ae1ba48e9865328b647a4a4d88fa84cf11dc42841d797563dbc97c40db8276147400c80631766036c1868b8715aa11345bc84bb0a5e2a7c0eb958d03b2099c4ae887b2b99075e25d852f0eae234446695d9215e2e942d78d53030e25740eb444d8b864794a4181fd0c110c3606d8b872a9e14bc39d844d0619036e06d8b8715aa1734297873b16f2118caa78b69175e2a7c15784bb0e761d5c2cd923903b2075caa9917f11a240045d2446389764794a418411030e21da06dcb870a5e1cec5bc959b204221e443184110e76036c0ec444da3ca520c20881870b0d0c365bc959b204221ec56a8267a206215425d8757153e099caec8d531749099e5d58f6f0619076656a8421162504ee28e801900c613dc0ec8b8906da514c0cc947707fa10bc8f285cf16f656d443d879f1096231443082670dc610bc1de85a5089a2a644e486ad0276030c5fe444d8dc61ac432e862f21b6438c2264267a8ee0ff42e78861085e47942e78aa1174e2ec48508b6b0b3615620ecc01906da514c0c3947707fa173c03181d916da4c9c1a2879f118a21842cd89371701076600c836d28a606640c3947707fa10bc13382c3077a173c2d287610a5e1cec455887b10f21e7c43188c510c2134425d86d703b21b8c282894b174225ec358865d0c5e118c86d41d980320db4a2985cf28ee0ff40c388ab0f3e2314430887f0fb61e240318ba30b3607642acc5e125b5076600c842f23ca2a74031859b06da514c0c3947707fa173c5b380a903b2140610b860a89a3257c2d18b730dc61342231c463089913de28e801909ee14045c48ad716f656d43cf88c50ab22a82280c06300322dec8f286bd290610ac0fe8b8915ae56d443c886310f6440c29780d9174e2c543a18347175a252c8f48bb10a0215b6acc8b6a8a0356d43cf88c50b9e218443d884b0a3252e456f81c90a9a3d5a27bc5cf09ee2db42808acb152615b42acc4bb0b9e1d5c356960d0ab21c5c43d910e8adb12ec3ab88c31176433c2d387210ade2a4a280c2bd23ca101ca41908f0822061c993879f11a6353caa944f78b9e1d5c297873b0f12140425d95b5204221ec43c879f0822218c46291e52206104439d80db0ada2b4c55c894b09ee2b422b6c4210ada2a22280c52f0b9e1d5c56485a30db2140454884050d5a0abc2db960d10c21c545b992df16be58ac8bd45b78db21cec46088bb10c63ffc3be84110842036c5824501a3ca520c20881870a0116b62488b668b471e245bb456f8d5a41d22b6c6ad0ab31564b0644f788ee13da2acc71520e9147600c80630a3a1f045c9451d8032018c2ac851c8ad71ad427a45598032018c3e0878916de2df45c8855909222d822acc5d7096e25ac36b836d0ec2166c91c827b16122e3c3258acd077a0b0c133842f28ee514c37183fd033214144618861171a13462688c010c5d141623b8855220614148ec90988a3b1f045ca40c38eae1b4c061450196da229c56444df833a24a44a6447d85620b643fd90cf204640b2234c6a30562063423485cd097202a426f43e3897225dc1ff80c486170d0c56540dba4724b542c1856c8033006403180cb8bc6144a062c715061500660658b3700324abc06580c50032) (ReplayFast.packedGroup 6 0x285a034c0670e8a0e2400386870c2a19fc384806902da05ec07a8a4082f7017c22b85672696187c9a6406980ce1d141c486170c321654ade858500d105b60038a3b01eb1fcc3f6406980be00e46668d591ade31a466f80690dfa0a42033c0670e9501160228c371771019e033817b193a185c30d83d1263e4dac08b838b071a182c003850b01ea4d24673805f08ae1a3c33f84f30c16001c30a861b0c32288451c88ef13ce335c294803104920b5c0458c09183205b4380450ba65e4d24477417b800e182c0bd934911121a4439883f90cfe1dcc033838d19ce017c22b868f0cfe13cc5108a3d0a5105ee033860b26921d1c285817b000e229c47784a11476001c4fa472980d2331407f8cb48e03122c003805f00721e9489391391aa202b460c450b8d0e19fc084885e895b283c50a89df141a1f1c505404b8ee6001c20540458096011461e448b80be127424f8d5088f70364205ca170f1228621a5c77f059d001e33f800710ee0d2c98286870e1e102c3a49647228d102e343834b0cfe001c43b93050e1e164402f845708161a3c27986170c3256f430d874507a24c7c57291471752040c4cd8a2b0ab1102e1a5800710ee4aa21a5c34b000e21dc02f84570d1e19fc20584f308f6154c8c28777146634ac66481c9183511ee1a5848b167d102e003834b0816001c1a585531301102e02f8457022e154c285434b800e1644205834b10ee11ec01d86170c32001cade848b0d0e1cc433f861b0e121d2447c83d7263e12b45d48a71110e1aa41cb44ad895a266a1a5c00710ee11ec01d86170c3256f41a5450b89de4cb21a5ca290696122c343867f0c2e186c384874911f2221c98f8701175212b62ff89488917001c43b805f08ae1a3c33f8745091645442a991850ee212b401d84ef1466330a256c5530d1e461402f84570cfe12b427987eb1ad112b634787290aa646141b188388917001c3a283b78d0e1cc430a867f0c2e0eda23dc40b000e21dc2c886170c3256f445f928d189233346348d591a3e06bc2ff8cab14ee31d444a43b7903a0e54b1689d30e1d001e3a5889d0e96019c003838b071a339c9a488770cfe1dcc0d08d2e800f019c43b872f000e4cbc63a80532c1e4cdc9a489ae800f1d2c23d888900ce0e3443b872f0c2e186c9a4848b007648dc2b1857b263e001c1db80930fe22204666448b8d221cc41fc872f29b22784655447b91121cbc43b868f0c2a185c30c82ab2692142c01d8579002e12b42458abb08f5142e033838d10ee142c91b921c91130e2c033450b8e5e15ec343868f0c2e18649e7850b266e4a344448bcc914f19fc1c58772913b2274040806d132e1d1a44ed2b510ef166c301860b113a178c43b489d8e961d1c3978cfd113a15e243bc8770c1522768dc899690ef1a1c3bf874b0e8e17ac09d817f0d0e19fc43b904485f70e2417d489583ca321a444cd1f189122060b68ca50366349a3f8d36b00be115c3f880391102331c6688cc5185603cca6b4881a6d6017c01c80690f5635821a5c34b26ea32340dc8c528bcb17944aa4877a8d6217e387964688fb0ffc23e4851823a2612174c2e925e5212e45c8ccb191e070465d4845834e4a44834483f8dc6469241ed2dd1a3a09e2417c9e30fea517240cc40f1ab60db4a298d3a8fa3062c0c48b2c80ab1f4402a464586d64b32134c4a30c890906342824104d1156e47d855a85370a6c69e41238e5a048ca9a480b8f6a2bca3edc18d14c519de1278fb30cee10342fc87da8ff7457c3fd46778cee103212ac80b04aa06cc0e28e3c90173c8473381af1dd91fee8dd883e8fe7164401f450fa9e212fc3cb850e8fb706e476f47c19ae63ee437f8f8088cf15fc0298a4708cd1ebe49383fa802f2594b0d847f095a005a3d6d399096211fa3cdce8303863d123becf270bf23c922fece6d0bfa393a38cc75b0e311c9e56a8ad70f162b3a38cc1ad059d1c5e2c9857e8def1b8c649870e885f10bc373c2c322211b1619a89b88d7b39ec6e981c31e6d11ae235855c844314ccaaf906081af4c8c06b41b183620882334c6691f51129e1ff84a68d4b01f411a4285850a17e42ff822084d309a413c46938d0a3202134c269050119de2ff85fd035e3c42339c109021e51fa334ce2f1f2e3b3c1998f7a8ccb14cc2af465f9d2a073c6f3408d9f3a3e0c70f8dd50526023232dc9b91acd0bd617282f50d3106fe6e6865b037e06ec6c2465b9b36074471f40d78572035c17d46599f12388c7cf8ec306663dc2326cc8919e634fc52b464788964fca2d7cedb037639520e3c6c10d7e51420dac5af038e06d472245af9d0e06bc78645a39d4e3cac7998f1f066638320d8c5a31b1a06c472445a3838606bc6d142558b463b52127c56f0b5d035e91990770669015e02b8bb70c8d02c622580d726de095412784a9016200c2323cf2f02ce05ac72c46458932127c7e7463b96162e7c5c595cf16e118be2cc85970111188630b8bd08c273cd478081af1cf116de9b4956a8b5f32fc79b45ad9a0622da2d3cdd31e0606c479b45a38372393a2c3d07116ae2eea2b7c56f03660714723456f9dba06e472b456d8aa615ea2accc111549150625187aa8a3b4e64838847e8a2b0204acb45059e0e39fc0db8dd6821f042408792be89c7156c271855c89ef42fc00c44df82f241bc38744d182e64b32249c5f91f4d))) (q (q (ReplayFast.packedGroup 6 0x17ac300857f003213dc92d813a8c8740d411e90790c85201636a82651009248e3a18c82922f187c88c4673807e182a0bdc595007d043e339810f02f523a68a1885e90ab013c8ab43b18c3e0aa43d683b124390aa63a682a923550ec61d89150901f187c0ac479b8a661e6a3f0c6db0fc1095e12b801a8fc31d648484531915a491c54c41f78a7621f4802415791d204ea0a2c159023e055a074c1fd2905027e8f3809f01d103ee25d86db019249241598419032220544078833106a41f407d880710aa1f8429883192a8a48240fb8287092e057c0a240f7ab2a176407b8a8291eb4b544dc46c582f248fa1e1c3c30d8923c68e0840091df1ccc2a6839291d700641b5913091d325c400c43d595aa0f5457d878915ad239e15f8d4683c339746f781e11c99003607984fd00190c3651b8a07061a2d42471c6930671236e630835a91ab0d145f548c18b36182a45fc6e1098d22f623b8bce82af48740ab83928a531adc29448b9922a575c01848b787b21d2a187c30f165922d629e82ee813f027c28546af8a5e4082350c6a10d5e2a723e9c2b324761c8c3e948ab9e1e3a742b48f188f63526423d43cb85261ec41e5464b941628343258a1482471d2c1be8734802f586c8a882ab002d001e00381228a1f001c2874645800e19122b8c0070ae1043e003810e8ce7001c33942f5800e0bd2268c00709a1129600384a49153001c5004657800e195a453c00718991f0e00387c2913b001c9684895800e30ba449c0071af9222600395c8910f001cac74881800e336a337c0070cdd21de00392c4863b001c18e4865800e277242fc007278d0bb600382ec90b7001ca764839800e33523f8c007181d0e0e00383828fdf001c6394077800e01da3edc00716811f460038b4c89cf001c2734079800e01e2066c0070199126e003849a8d77001c35d47af800e1fba3d2c0072b8d0ec600383b08f37001c81f412b800e04aa3bbc0072c3d1cd600394b08e63001c4b6472f800e5002394c00729fd1c0600390488dfb001ca1a46e9800e507a34cc00722511a4600393b08d1f001c9d44125800e0492194c00706511a1e00393b88cff001c990467b800e465a30fc0072595186e00392c88c33001c82c4617800e48c230ac00725c117de00392448be7001c96945e5800e4a722cbc00711b51616003913e8233001c08c4567800e4052295c00720e514a600390508a17001c34c44ef800e1cd20bac18b264d056e00385330ec245444b2817502b5107e20f8b1489b311dc50a44d7a672279226acaa913fd13361b687ae89671a143468708892b1bac64d43e3831a0f8a232c46504b5122e5378a6b0f1229b223dc029005e1334479404b8e4a012a234c7d10fb62952205c6d918b90ede4c3888d14590e7614a8a3086b30fa4710434b86d60f020c2c13503090c6e1cd813f218a3a9a133c73f04cd0c360c58a5a8617001c1c0873485df001c8f442dd986250ea06dc5eb01b5030658b8e5c817f03049f8807f017d0b5e2018b348553001c678429186162a4a05fd3c1017e030419a80271b150a0e62d8273838a3d3a0f1c27303c63b8c0f78e0c84e7078c7a2424993be1074501424193be108c4ff423f8f36376a0bdc2ef27e105b62118ab882d7102c50d411196d62da43c48b66801312740044017802e454207cc3ff08d1038e0c3811081b30c6c12040ad86b2313a03dc597148d01a639d830c80cf1ba4139406585ba08fa02fc25d0739012e39f8864808b17244e340398e7e01ea004c4d701f202b442d852a800f00e402f845709de00240268045145601b400e80070d1e166c66088ef11d2239c28b84d51aa900e6022800900e200e400386870cfe2bac3878a7111e901160048cfd00a6013c003933711d500260048039008a012c004859b008a00e40c086870cfe1d243879647047101162cd804480971c1c3a440458072420403440098e961d1c343877f01b200e44cb8663001219fc0254009808a0024032867f0ee21a1c384859b06950196343867f0e1200e40038aeb15ca285a022c0090b2200e434386150cfe185c383870f2c8e58b4022867f0ee200e40c080070d0e166c11880630efe05b2022c0390c024f62004c7470e9600e4022810b02fe128400440458e8e1d2cb058009871600e4b23817f0916001c02f868704721dfc2f580d9081617946b08c1d1ab200246344039808a019401c8067000e1cc430a86170c361d2432480e3009a28ac1c8927316ae05ec2c888e711de23ac478889311d1038e03280450e92019c259964300721cc41c9839102fa4472022c0670e8a1a1c33f870900721dcc003804480d31d14b058ae5000e285a032c0390d0e19fc3b9870f000e1a1c022c77f08f500e602f8457049213bc0348b3f0c2e186403385912b7a01940bd82490cfe1dc401c80691a0205f40229639000e18543a284b322260aa463e80e309aa28cc473867b1921038e6648cdd1a2e330c601406580be125424e8d44807300e412487490716019201cc7290492017c22b84ef02f6185c30c80670b2256f400386870c2a19fc3a287710e1e58b49a091b105062ee4032803901c613540b585f70be633120b5cbc30fe6287a071c68f265e43d407140399986017c01c8cc91a2e05ac642424980ce154c034c0690e92019c03483b682f7166c033416d81b2136452440f58fda) (ReplayFast.packedGroup 6 0x2d9a47fd315047123f63ad867a91f71e1450d465f8cbe3efa18acde5062a3a4a18bc18b062d23ce10185ee91cf310c59a44a18452021425048e58316173c9a848b98a6622e246fc545247122e644e8964916b0b944e74195816a0652459c8df1dc522c60b981c28b5f2cec87685ae90fb3b6c0dc8e5490e304944c2485582fe4114a35810326e25542098c131184629ba417c655245d1ede3c58a648c2f014430b47b18a664544185863687a71764301400380060f4a0fbc00303ed1cc600188e68e53000c45c4707800622d237bc0030ded1a4600187b08c67000c4a9447b800611ea24ac0030929133600184cc8453000c1144631800620ba2adc0030ab518be001862e8237000c08d44a180061282316c0031889067e001819e8c53000c649435780060d5a1a6c00306991816001945c8bf7000c6ba44e1800613822f8c00313e114f600189ac88b3000c22c450f80061c1a229c003131d0f16001887c874f000c4bf435f800625d21acc0030e6108c6001894683cb000c4a141c3800649320cac003127d030600189348177000c4984089800614f2039c00308a501c6001892080df000c48d406d800622ca029c003122901460018908809f000c47d404d800623ca018c0030061008e00180888043000c2ab813313e5007e14d89f8803b1a4428740058b2e17a2001c0c12c2602ec02680530a1a000c03988e5003e00740108023000a24044d189a1078a4abc85f9393127224ac4a8891d06860ffc189400581821edc001807311ca01bc036800509ee0654485803f237d001606087b700a2001401f804e80a30304b0980bb0f6e000c039806d00a201c448189b5078a4abc28f939306be24b449d891f06863d9a060c1c30182065647280bb0f6e17ac0ca801881771edc00188e5017608c40f2813b0e51079647287b7000608c427b835903ca036c481435991ca1edc001823109ee0134029850d01b624020f2c0bb0f6e584c4728003046213dc029804d06b2243448381e508ee58547ed85190bc223fa1acc8e50f6e000c11880db09ed013e029804d009e147c318860e800b0134029850d00e6269c027860f0006242c3db80512c260f1400289cd128a3dd41d3826519f610ec499423180e617ac4b541e58006239448285d71162461c47f41c3800623f2060c90f017701cc4c1400580e626d44b489a68007000c03680bb00de23940ee823100a6013c002857f03ca08744d780c1133d02ee00281dd009a013c05d80110c0a176445841a59b2a07ac6bd41539e2a1c0c77c40c1800a0774037806d00a601340278fdd0c1e15a47148629045e3d2a002c005230e0774037806d003e0074026804f034a08bc00840bb80de01b49ea400580060774027804d10e20044458862d003e00740d180730b3602ecb0987f3000a27344da893302a6269a05dc06d009e0134008801d017618cc2a980c080e701b40e188e500de0d642f590df00e61d8c168813b045d149e0f88e9c86b301bc0368239038508ee0958392838701cc3b1897912da24a447281c3003a007c0d290df00e61d8c2f588548387070c2e1918511ca01cc0e185d70baa130c8148994838740a40e141e580a6013c7a58ea71eaa17c44ce41c391ca070c4bc89770c5a13da0e1c9290de201b4026804f178a16d411d81c3046a239400f801d03ba068c029804d009e030455a85570bba149c30785f10bf607940e483588a4f2394026899f132608740548e0d1e92149c7a741c38b6a56ca060c8e5003e00740ee81a3009a013c55a80c1053a070c1f4931090ab215409d4979a1be2642482c8e50bae173c47f8ffb120925de3c5807292530134027820d125125ce219801889ef00ec53240739312007c97f801d00e6068c4b94073ac025444036806f00e24bfc03989bf009a013c10688e500de01b4029804f09ee08e24b9c06d00de08bc494c04d009e24a24b8cecd03d638b24b7d0af260525b64c4878b12dd0f16028804f08720f12002c431000925ae5478982921f26443c6896e8e5301bc036807100e6243c3c4890c82a70324029804d21b9001600281530e5124ee49d892d04ca26c22fdc04d009e2acc2fd85f091c71b8c471496988ee2732318c6311fb511262248fda92c315a471644fd9c2213f47bb495f92aa3e3a1a5c3d1069521562c6885490e301b44384079876a01e21d8d1870a761d7c2c883b112c9219e3a0886680c314ec3af806092ab386427e8f92870f0e1c5cc45ed8bda3e5a491c4bf12450f4e4a184ee85771b0c15d850a84d73e1485b848707a609ac63d8149223d248e361850a8ecf1b64aff44ab89564ac43a3409d832214bc1b4841512461d9c04e494f827e183a4a6ca6b082a2cd2091c591024520de75e81df1e79200e0c58b8a83c300443e881e087c717341f14379a5ce0de208ec11d23e51e9e251816f0f4d1dee1c284ee852f05cc64c40b3852e02ca227c029089e3302392c12529591c7670d8fa509fa3e8a307c60f1bf519e64018b94808b0634022803d0e3a1c943cf877b0cf219c4a9e43e5882e1cf401e879f0ef619e4338883707c922060c685c926a1189e222886d06710b463138491035a570c16885330b2a0c2c8a648058e822012348c6b5097e1b848bb869111024c6a4a4d5f9072924de26d91f505390ba608482e89253004447e492798ca108c20a8b3889ef)) (q (ReplayFast.packedGroup 6 0x82e2988062839b08148c841b58e5a19120d9c6bf0c6105c63f88ce882bf1d5c52c414785ea0bca066c09b019904f64ab865d0e9104062ce859f0045024e09e8e0a8113454408a40878e96143c3a440478a1e180a01bc0370d3635ac30d4037810e0d8c464869b010e4e7c023803723ca221408080890126051c0af8c470949057e9cf8363268a0bc432281770bdd024e34d8047010e00dc044809327821994299812788c2000a044c3850cf60e141b18101028e04ac2f74087806e3f2c0af8037041e1a6c9cf804705d60b940498101024e17ac0a3808702e202241158466811350ec19b80890d1213ba0b8c69b0202024c01b820f008e4e7c17581270bd6051c04388850d420e52043c73303ca021c2c04127a56a049c78d415f806e083c34d939f23ca4f04361810126d2057c0b892b520ca06ca0b8c20f0bd608ac8758147264a26e41b59065217a0f3c47684a9095e15fa0afc0371f95049e1cf8ece810f112c22740478d364e7c01b926b008e186c3af84691951011e023869b273e00dc935808702be05c4093875d137234da0b8c69b010e057c9b48363273e011c01b926b0202142437589b91e123eac0dc8e8102f208e42f5940f028d049e9e09369097e0d8c9cf93450126040415d81710bd6051c3948133024d05c611c92b502f20bca0afc15f0d3635ac1b1939f27821b0c0b893450202185c08c812786e20e4c09392b50a7e036a0afc69b273e4d1401b93c102021a2434586ed0dc6021c347815f04560b3a0afc6c304720ae42f590530e2e051a043c15f008e1a6c9cf803724d63d0c04389ca82bf011c34d939f006e49ac10b89cb02be021e043820e82e34774191943a810f4e7c08093c1022a05c4299808705724da40d9d3251371021e043858f06bd057e78481b31f55011e02383630399011e01b869b273e011c30d937d283a212c42a83be808f1a6c01b8101041e011c11c92b50d89011e2f590d3028d00de34d8f1b0db2080c7ab869b1e361b649e081010126080c9cf93450416164ca418325087e0dac9b484bf0e2a1b0c0d7832d10ca452c01b86e905e20ecc73140378d360c949b4939f27821b0c38a832d097e0404432914b05ca0ca417588851e3606bc04986d90406082c2c99483087e0e6c12e849d006e39dc0da89fd1c6e0a1c24b815f008d12761c588eb0aaa23ca196cf1b0d361b6410181cc864b1a6c78d86d90406073434d8f1b0db2080c9e0820b0e2a0cb4192832f06064e7c16688851ef63b3c38d8f291e8e3d3478e849d01fe20340b0815d1e620e2c72d471b94e6057c38d8287206e49d47b2471b9eb63e444b18f8c8e2b1a6c78d86d90406232236cc61b0ec21d7c2344593a11230ca233c8ed0b26119a34dc34f0d361e440818179040608ba34dc34f0f22040c0bc869b03fe08e42f581470d9b165423346a182f2040c11c81ff21a50e7e7cb839f1f511a6e671879082af36f40db8e62828f051c1fa8018828f00640ab93e32906051c40c463f82fe06043a54363820607fcb2c400d892e00320a0c107046a0d8a07ec287224d011e089804703be03f40a0446580a25322199cf791c5a3b347ca83331f4d086e0178464823b07e408e421998c20d9209ec46b11ba299490e8233027a072e559861b1bb504f6119921d08d629945088ec50396154c7a28033043608640e48fad15663f241c58fa10c7e04f414982891f163dcc19194068c7f128c7e3413d808e18fc09e41cb94221a6c0e58fca8d3708cc7a2446b846611aa2b6c15d006a011c24c88d688d729942358a110d361f442b687cc8d37079c532463f827e1eaa2b6c61b03c511ae3b0875f08d5071643e81b3038a390a25ccb9f084a10742118acf165e495c585446b940a327a22bc5330fa215b205ed08901790ec644e843c817b02f429883b0817b437c35083030a62284422b846b171618fc0d384b9272602f225cc84321120c0c53284b91daa420c6fe80c916e112e65328d0716e2241c40a869b097118fe22b925b0eba1e0c1f7867a88d714c453288031421115e2988a651422200c5ce8b9b0fe614cc5088b8b0b9e1a7c3ae908922a2586c5b886490f620c2c99385e9229a11ac43d8457172e222c31f46a1a3062b3a298d541255e2b3c2988b2f0ac314cc177453194224754a7d90890f061dfc208867d09720acc3ac8b9916162dc418982650e8233d437d879c89730ff420187731739106e8a891590616259a14fc34d031a173435084b9053e0ffc5438531084e50b420d87210e2a1c6c39195588a630d3414f83ff153a2a1c1ed840107fa1a842b08530853f0d3414f83e30db21b3c36586cd15ae422456446d9869a0a7c1f18ad30db21b6c213908916ed0a7e2e684b9031a03143508a9d053e2a1a2b0c2b30d9e12e42e6818d0eb218448008849106614b4451861515110d366918a1685730d3415c86c31abe0be405b845984a6008a135c26b08b21bc40b545478ac2157429a85e888b31fcc3ae84d30e961d1c22c853306161eb222cc7f30e8e151c8ea92b1141a13647ed404b8f9e04fc23b804a84d71164508826b2109116622c8843090f1fcc0f644598bd61fb2135d58501961fb206ac48708b2035413545438a8600c2483c41909760644af487210e2a1c6c391949e89b31364505490588c21cc22c4c6e10d6a16248bb490386a20ae4a904901a2be) (q (ReplayFast.packedGroup 6 0x12ec1548a6d0d3e1d5cacd887b04ce092a03cc3a105521bc4245874b0f061d7403c90d2879f173c4ef43a198ae0aa63ad807b0bc6179c52e83a10a6619ec2bd8457023e0aa43d6908916c90e8653289df017e298c530852f15e24e4c52640bf879e02fc1d0841714d61fcc1e98c56882f437c1d043cf87420f3c86f8a6a879f17642ef8c5687430e848eb848a874358045368a6f0742166c3db43a18f1629941cec0c72b850e163c58307a1be29ba134c2ef0d22000a131c7610a0d07d6063874e83a3197c73f81d11bad073e1838b7682c7308461281cf0f810506a41808b23ca07f4602814123ed04de2fc849307423b32045c08b0b36098a045c39d070a0af497a82f706fe0fcc1fc8ab7020603ac0fe8233042e0a1ca8f93930ec2180c2e18caf18fe17ac17b838d030e10441bf8247049a0f4422283032aa24c7c98e825d0c9213bc2c281250a5a16cc270808b02d6122c18a826902c61f7c3ee888b215e16a45c98623026e2fc20b1c1f503e6058c2c5886910d61ee489d80cf14fe34321cec60b04c50e16ae18262860f2de43c48b7a852b51dc21592dc850f31fc3bf426398fe1dfc15e951f1281097e35a84f2845f15f45e24151822e4faca98809523ca05420f8c24d009d03f64938a50818f182c16880c701fa042c081848c81fb1b840bf8453045e32f486b8384818f182c0bf80c701f904e620b8a0281fb114c91740dd85a217ac23180da818f182c075810b045a040c06e8295018e0b443888655256206b44748c3509ba17ac52f8fdd0c1e058c53084771f1e3f6c7ba84a301f9031e14a860b0216040c06e88e30e2208b416881ad11d2195426e92b101d6437c1e780c7186a19242f58fdd0c1e34340b1813903e2097c4aa856d050e13f212fcf8f1fb63dd4143854083e31b4c23b8d151c5242740f888cf2bfd04e65c485ab15ad031e86f8b7b052a182c085810301ba238c388822d05a206b4474865509ba19240758b6d15921ce4212876711a2440c48c863904be098c2388475073a0c1c06381391d690e764b08dfa852b182c085810301ba238c388822d05a206b447486552562437c5348b75052a2bdc9f78be6852b0a541e88444852b1c3456840dd8c16180c0858711045a0b440d688e90caa4ac432495c10d26040c083807f0102437c0bf83cf0766124464a84ef0a5a0f4481a885d1882548466c86f707fa104444f876f0a6a0a541ce8435095a2a5406e95d316c110d657a9021095a062c4558b6c873b113c21a839d1495113e58d8be1129e2f521cec43514860e74513443593f6062c4558da71dca0b4c5584295886a29d453e8a8515020a5453c443595ea298c8108a5e82af055c77443cf835a0c2c2a68602877f1adc17f43b38b86144a1cfca1b0c9627ba1c2c7110e121adcb1443658c02230219dd187141d0be617c90df06761784508835f8f1e285a19dc5e714310be650d85e71432178419b42bf925e1b0c8ee82f9057e1cc4099855a85f31b0c8ee82f905fa094c05a80b7009e0d7a00ec6b500390cde3c58a108653179c8ca432583da2842191d28503f21e6218ed205260503d618e835c81bb298c584813f16f90356365873b22f101ee289807a817f01eca1e859b0a6a1feca3a860c81274044507407b8ee21acc03d958501e901ee03d87710d661dd420491bb0eb6024cac380bf0f62018a05fc75b0882110c1b583d111f248e432b91b30be62074a55866681271dc433e877f00f61dc435986830eea10248c99345017e10448c28092817f1e345b58aa116720ef48c28b9481272e4459a8045176101ee9a291bb0eb60bd43b8867d0f0e1dc435980f50ee21acc3ba80d50b22024c8c980bf064601ec68080dc86472d9c2e98fca817f1dc435987750812464c9a289b9017e037459a8c71176103763ba80d50b22024c192840923264d1403d878d06822c545508b3916d6129c29180a90c9d024e3ba840923264d14508803b012503563ba840923264d141948a1101aa024e119832301ba514404940d5865228443b886b30eea464c9a291bb00c645443a383d707162e6c03d95bb1a020d9437c964501aa1562194c5ef0bd64d148dd875b05ea0c969a287710d664f64add9193064a1a14341867d0eea1024194807b230a4f64add8bbd066e0cec4dc8fca866f0cb401b4329864a4d143b886b327b256ec03d8a16864b1dc433e878686471dc433e878706461dd4204832501a608cc8c9875b1a0217bc48b834f03ce277a192d34523761d6c17a4323a68a46ec3ad82f504661dc435987750812034c03d898d244e3d1203dc77508121dc436086850cfa464c3f6807b06460c941c591510076034e06e846a80f71fb43b886c12326514403d878d16d62a8429185d30152377a03dc7710d82464ca2887ed0eea1024342867d06520cec5da81cd065a01ec0d180dd13d901ee03180d322a201ec316432d83f608ca194ca45147e3e2a192c7ed0eea10243b886c10d0a19f48c98323064a291451f85af24d23bba192c7710d821a1433e9193017e0cec02e823302064f6428a80630c5e08a2191c78d16d62ce45508b150ba610d401b833b15ad0c063ad875d059d0bd691c865712b50bce7b98f8b060e389215dc4b70fc1007e2f5801e85230a445c241c5838a184a15cc0370d390a66234830084bb0a6432140c58cea0312115c54905dd) (ReplayFast.packedGroup 6 0xff421c843721de277c4f78a170d9e1a8c3e9916b14110be61a689ef05f24bfc50b434d8862286a17cc6f101964e4c181834d06ba0be484487ec85f33e5c17c826a889f0f6484081c3246910168eb81a70809104e3758922880b0a6476f43ad845e00721d4c75b09dd0c668eb81a705323c2a189c0cb0ab10c3e7c985ed1f290ba61be874a858f420438842a38f1a0a8a153c5b1078905b6153816c855f2534588423b880a2e2207ec927111e03f20c4c4450f5e11020a1c233064903ee4dc843f138903c65948ac908262c1206cc2c7055e0fea059c30f1729024605990df012102ce3c583db0ec620ec18183db01f626e43c5898b162a02441598cf51066441c4039103118e03645d686d504ca1d0425a83130f46219c18c83ad052603c40b080b3104e0f3206cc5eb0ec61b7403580d922562e9c43085c7251e1c045ca40918f1e1e2c0488bb0822720d409f8189043a4b62048c0910f1e03ec8448b771622560c1af4091a3aa1e3c07d830321122ddc36d8b1108260da4159875317520ba43a080910c921d241e383a9096a206c3b48807220652cc18c84ff10cd0246209836905661b5440f9219212e201413287a302c20a4c1e681131122226441090090f421ee43e587d519ea0c640a1840301e24a0c489809081f717ac2278763059e185429a85eb0f1e113c3b182cf060208ec47c864912fa0e6c5c8908923aa53ec5bb8ba9003a1f1c07d423ba4720f441b583fd0475113e86f84350f1617ac5ca81ad0b8e24945c48a1b110221dc1e888f92472192432e854923922c3221ac75f0a6a21da20cc40308320acc2e79174884314cc3ad85910835107e2e191930b89105e208878287ef2c7c5cd43d381962842023c60918de011c65e43cf942e09ae1358a088747007410e8b8a874300ac012812500990e7e59c8789166d0e1639f88bc867b08c43394323a2be2d8a179d15f141109d6a39877e813b1d0c3a9809d0eca0bca00ac6ed245a00520fbc275064607da13ac53b0ebe4a143cc811d23e611ec012800284631764878853b0789052e6b885110462052c27741b58a1a35c41e8836b10ee0f048b282750c8214440a5c4cb009d008e0b98297040214346b88149036a13440a592a322ca09d43208022829314342408577029219fc0fc8003038608c419e4317a5ee120418b434186fa19ea19ec5110d1a452218bc53b200e0c1e0cd800285e70da420a852f187657ac297953a84e309c417940e381c62f042938e04848b0e249008244860b386c0f58eb682bb00d40ae919e85f7128ca0d42e9a2da2c4216cc68d0cfa0bec17e40ef81de3d3c0798e0c80a715cc43b404386fa13ba011c04300a6008c08185108593126424f8fdb0c8e3f4a154c2f90bd10a9e212841e82db05b456b41c7840e259401d92fd038e1dd414a829d0523154c0f6400f86c2109c0078290852b08cc92d81fd2a7108be10e8ee283833c2c8618fac817702ec7848dd9037a3eaa05dc0bb1b9e07046cf40bb83aa11e2032c06506da1c443b080bb0ac20194117836d25fe182c38786b521be0014164422f80ca1c4432a866306da1a4c1fc90690dc208bc91c886d040e453c125422f86da1c443b080bb8e8a08ea032c0bb0e8e08ac03240bb8ec2019409a87c30ac20db42298355017641a486f84450256092a05dc36d0ec20304277407586da1d8405d84ee80cb437c1b6839700ea01941fc407586da0e5c03a906900cb1a34895806480eb08bc1b6839300ea2592117c36d0ec20c1411784ef0a8a1822117c30506da0e4c03a812d072e0a540ce82d905521aa414e822f13bd0a561828295054d0aa61b6839325fe2d0c3a28445197a1e9400242a786da0e4c1cb82a70f922d0c3a2886d197a44ac294825a852b0c14096836d072e0e4ca3b842b052a0ba4035829d0e8a32f4a1c82a8860b0db41c992ff0c1607b403181ed0c1601d40968a6515b248e4222933903410b6650886a905390b26303819e8437086c018427184e238441828e188437086ca0c42af859200c2154c39f13fd0a9e15383f68497182c0f68062843308641e88138843310448f289d90496511c1c582a90216318410c8071018d0aa60bf84110496511c20491e50586356c96191110822092ca23840902d5092e50d83d109a904e650d813913fd07d626a8a1a817f114c3884079862e49447fc401d8552092c03c8a6b035a0074530853305a229943c582d8803b0aa4125807914d609ec53487390da202fc53182af0a5e007452f910f08ee21ec210910314ca345432481f4803b158c125807914d609ec0d6801d14ba0c1c536833d14ca08cc0f64307817e298c03c8a6b0552092c13d8a6913be14bc236879f11a6223443d910310f21d5c3c58a650a4207d491c8a670c92294439b89190746485a16cca6d22be106a157c9df00f229ac05f8a630b9e1724536833d14c90aa603c830714d5099e2a6830a8497167c2ce807914d6099c52f86e10495099e133859114c1099e133915f14ba01e4535833d14ca02fc53185250bb629a2125c26722be297403c8a6b13be43bc1fe833d14ca1acc05f8a630b2229848c5887b0ffe092c3878a4d068218a416c82af149d099e03c8a6b14da166c1c28a6484970d5ca27407980f2166c3f98b6480f31bc4154848b00f20aa453680bf079e298a03cc0bf14c601e4530908914be))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba059c041272602cc2f39450816702cc14e8138816702cc069876f0b86151444380d50eb6229c0208d1323ae1d6c3a2812510b6033c0d540d5815e01040c3803902724e4c8eb835d137210fc007832a819f010404d80af23ae04e40d381dd0fea033c4dd821309ca0c9c2ff85a281a702cc8eb80410496069a067c04123ae1d6c31040c58e163d2a059c31922d622b44b340af819604e48eb8041034e00ec016875b00f616443a3874b22be19ec13382e9015e22b497540a7a3ae032c5e4863a8083010405380b30eb601ec2a6855306161d2a059c03902724e4c02c82a12b45029e03d8041014e00e49c9835d2306032c3ad80c50b22018c1ee80b2818b032c09c9239018a0c6401d40c5819602ce22080d2814f029c0208139047633dc11d82850271029e148807a808302cc0208139018a033c05387f30e9603541c585fd035e1df206ac07b02721d6c1338254819f02cc062878d008204e48eb8b951672063405340c580f6010409c939323ae032c54b8b2f171611f42f38b628167010401c813923ae032c6778b9b014f3b542ff8ef4808302cc9c981390072032c0628041152e2a2c151818d15421fcc4054041a726010409c80b3018a1bec38186f3273e19848eb80cb0686029c55e80d50532341c76e40c58e0600e409c939323ae032c1b08b8b0f1a2e54957829907463b72053c13907fe0ac49c9807b0b864e7c05380cb0ec61d6c0c680c515363b747008f0301f220cc41a87ff2ade1f6416d84bd0976076c12380cf0252059462387bb0f7e1ee441288a10fca204477e837d0e8a13bc405852d16161e547fe822681f304e40c69393273e47b420881e904220072059c1390072475c0658cef07ed010605980f9035204e414a80410b064ba41e440418272010497481b080831bec37983fd00f6170c09c939323ae032c3f9859100c61e345508b9517120ac40c680c502be01045bd4295807204e49c991d701962a745c88b9b077a24020d4c03902724e4c8eb80cb22d60a540d48a9d17222e6c1de8b66852b00e49c991d706c20a7c38f41a980724e4c06592af03522a5c1518aa083531c0c09c83ff0b4d03e6059803927262a2c59a8343157a035601c80cb166a2cbc3c692af1671010609c818d056200e49c9875b084e2e2402086ef110203e443f8b6b220e1afc25f88830a162c54160804f10ed02ce0659393027202cc00e821d152e00e45cd8d0723ae0e8c37983e3064502ce09c91d70532365c14a82d505a63b4c1c7838900ba38ec1ef85c302ce0a4c00e83fd0072475c3b19151079a20ac44d80b317222cd43c98b85083a06a2059d151003a0ff406a878d01660be63f9874a81ab475c0658763165e1e545c580d516fd0b569c980cb23ae0a6454b83ad02710a569c980cb0272475c14c8ed91b2e0b5402c864d0aa610143da8a9684774e4c8af93f0826f17fc27240b38272475c61c81a7061a3b8a022c0cb052900e686f823b05e654442e185db0072475c02280b30b062e545d68b7b070a2e22059c0cb21de08ec17981370166018c20486b324721c3c37189b9087e2ab2179c591094104de11d80b305e64e4c3ad82f929221b8c2b383d9010604e406580b300c608ec87784090bb6544401c86b32726475c895834105d2092c0bc81731a1e0e5412d87f5182e04dc58a43418272475c065875b0aa6451c42d84da85f31acc9c98453102618b43a442f3a7263a243a882f8847743bc204951101961d6c040807f00fa0bcc86f83dd063208ec3148a7b20de10fc156423b8bb643bc20482f321be1d6ca8883dd044a1acc18c80391a5208ec870843e84770204247823b1f85089603e80810822089218cc75b06824542112c9b90dc618a411242f3a1be02ce8eb813921de10240d380cb046600e418688b280731d6c3bc951121de102401c80b307ba1102059d0ef08120be407e8318808b011405940dfa2ee20042c440b38d6620b431684530e9101161ec91548073176c8eb8039171e43bc2048b2d2a221de417981390eb60f740598b092ada223201cd0ef081254442e181390196037c01c83d30842018c022803d164e2cac3cf918887a71b849c995090fce162201cd0ef081254442ed83d30272032c031804516662ca401c8b2a87a71d6c8a882670a39037e877840908220be43aa83d30bb61acc41680df2a12108445f43d385e604e420882f921de102406587550ef22f241e986e32a221acc9c98b290bce2c9ca8a80a90a2e37821e9c5db2a2204e41f28b0f0da20f8c2f38b0285e74bfc9c980cb152e4e4c8eb8a9505e60f4a1eec8df10ed0f4e9c990df15410bce09c9393151601141f2841105f22a2209cc2f30272283450d879b07ba457c844826a85e70bcc09c8a0d0a660f741d442f38f1a0f4a09cc2f3082e04e21a6c03f247104e606582f3082254e45088a1b02721e3417c8a1685e7475c1798a0e85f34e4c3ad88f90cba0bd2179c2f9069a0f8406582f314210f860658a110f3e00f447d434d8196285c17c87830fd90be60658a1105f20d3401e879f05e7462c179434da3ae283a17cd1d7141e0be450d818724b64e4c4f2852f0eae475c5018299211210ec21c8a0b13de27fc25d807b0b86443c43d887f2bb2441c5098cf50d7223c217cc0cb1422475c20f82f9143614bc2d4887f220e21ec9c98a0313ca0ac457383e113fe) (ReplayFast.packedGroup 6 0x21ec44587fd288627ba0e0ca03042a12dc86f83a70382092499c86d72bfe55cc4f742dd8d561db446188bb21be523450d89ef0dae31dc26b42db818e05aa16ac2530b790b3e064908a85970dc41b781e5089617c2164c93d2b35039e073860a858b032425d831d042f085c46040d181a2182a154c21d06350a2e154919b07f502ae1b880aa8097099436a804a82e3042c9594155913e0192074c0e923c904662cd854902f20b2c08c887702aa0b242a482c50aa6041c2aa84f10b360b2c27787450fe2042c0b8822b06de08cc10a828b00461dfc33e86e519c25912145c1dd0206042c63786550b7226ec0ef828a85971d7438c42c98b360b1408587110e920e04180812a858b166c9bc42c196c606343c58b6a856303443c142a98586479a151c1dd047e1f4455942a18bde284214fc22d0d990a6e98080f8852f20dc78342958ebe150c001402b804e00ac16e40a5858a0292148c6d50e82512a140c78703fa013213ec14902ca059c1a38138801f003c15441cf801e073a088c00f02210016007800484cf003c2a34255801e239a00fc00f003d094e007885284a3003c1ea40db801e036a123c00f091505ae007816a8477003c393413b801e04ea072c00f01c908be007829a844f003c67f41a1801e068210ac00f0801084600782f08407003c61f4201801e310a0f4c00f13e9077e0078a3283b7003c69941d9801e1faa0ebc00f1795071e0078c548383003c41d41b5801e28d20d9c00f22cd06c600788748353003c5d24193801e103a0c6c00f16d1059e0078b1282cb003c56a4161801e2e720afc00f13d1053e0078a18829b003c5d5414b801e2cda0a4c00f16f104e60078b86826f003c5d94133801e2eba094c00f172503e600785e881eb36e46ca81df1b4d037e4e58871145d03561ab8629059500362b4800c8173003c1cf8b34812f003c05c82eb012e356a069d27f288a48fa056d239001e03541e880d3247e0b9c12982cd06d61bc41cd8597020203ac0d683dd0bca02b45198f971f523a540b383ca81a7034c91c40d5a4720f441b5839501a706b432b40d18eba460c06780d1117210f2068c0cf0b1a475484488e128ea03448a7807d21f647ca068d47526be453a067c20121a50056345867d0eba03d40858014819750f429a85fb0fae094467240b3a3862f62053c8a52336079a04cd2590679015634980972bc90036006884700a901ee01b863c80d34794a41840703fa0192022d3dd29e60bba020c61f28dd00f61b68597001e1d841b6867b2906170c15485e900825314031895d007a003c167831f008a31b45bd40458d6a1b8406f403d80464b7c00780450cf2003c22d879f118a00f45d98ba715421cdcb06403d801e1e2c0ec803c808b003c5c3878b1711010600785e905521d841b6867b0466008c2e183dd0a0e0c7c00e8041031608bc5b88b7f173e12e403486ae8083003c5c98d431715008e167800f801e496c00795a1001e102409c80cb008a4e4c0e3915f19f2008c8eb8041126d0116a9c800e808315341774023808a003e0078041019608cc011803984022592011c02312ca003a011c00f00720ea42b9852d00460104421813901964f6428a8173038608cc0a7875b052e05240fc807b0b86305c05785f9014d00e604c80cb008205cc11c800f0466053c0a6803927b24e4cadd836f04f209f483c80d1090a1644830409980460104421813901964f6428a81730386003c119814f052e07e401c93932b760cd4033c9b91a69008e0078041108604e406593d90a2a05cc0e18233029e1d6c14b81f900724e4cadd85910a6623f423f877b06de0e043a6935d066a26e40e0400f819601049ec85150eb6008c00781731a36070c067811501a621da007c067001e0104421803901964f649c995bb25aa26e4059832d01320cd2059c02300ce032c02093d90a2a08cc9c982150dea4e7c0bc80ce8133032c033800f0082210c4dc803927b24e4cadd91d70eb60cb43fa932320f2216a011c067001e0104421803901964f649c995bb0a2a08cc011952d11e9019e02088430072032c9ec93932b7614541198201040602640da843f0dde131c033814a813304e4065804127b2145404c8179038608cc0fe803922be0c4c0598f151bc20e2c0de8fb68167010442180cb0132034c443843f060605e411c80eb27b214540e182330402000410181fd00c6077401c93932b7602cc1898f931d9638ac6f08fa50f7a3f94019816105261eec2a9855700161ea47f182c91fa9034e065804127b214540bc81c30466018c01c854d0a9e13c405983131fc902660658041046607f49c980cf24d24ddc08392a9004e026495a930106521ccc4a4874c819f04e401c8c170f22179c18940af9e323a4c0db8de4801f010409c80cb046600e49ec93930a2a003c7e38313015e033c06993eb0bce075a069c215116234d2067c139019601049ec851502f204cc0e185e70366064a057c0cb027208cc9c9939f020607ec9bc8d34801f01044218139019608cc031803927b24e4cadd851523ae008ca968f8b06c217240078187042a1bd49cf81791a690106020813923ae1d6c05781250356026c9c980390196069c957835d0e4a082c03d81dd0fea1e0c3bf81ed23aa53ec103867d0aa615141408773008604dc2d140af815e01ea059d1d70b8902be059855303da)) (q (ReplayFast.packedGroup 6 0x173c0b2409d81c22b3a00fc22f003e284204cc11b05dd012e75a8ef903d63862011c02321120c0c3c18433002605ec068842d003a012c5b68b05027e027419e809923aa499c42e8b7504ca3ab43818eaa813b03448448b6d003a04fc0098149141605ec3c1841116de23940c5887f0fc6018628081f280971e0c219801d0192008c8448303002605ec07380d123aa182c0b884ab12be1c0c71540238f0610b4219908923aa0074030802316e22e64585804b16fd008e8ea8783085a0184219908900260274011801d0026091c025878f027101863c18433003a42242168411002602f412a8259042e09940ad8867285211bc1bd8061019204c40a4406180261b3c188880910ae027409984bb0f1e04a403081a884b3008c0094255a3aa091e3c7814c842f1e0c219801d21121044132815b0dfe1e8a0adc6cf112e226442b87a1059e0272099c51f0a0504c63c78012813b1e3c0a44091900a208c14840238f1e059a009c02303ba024410b8783013a10b458890d915a6004c2d281330efe42240ad91d50d8e04c45f28bd700962fda04ec09d042e09a45a9409d81221e0c208875d002604cc04e867b06ce488c50b409d804604cc0098247162202745c242478122008c1ed80130266236456984190125085eae183d1012203445c28023162204cc009809d012242243c184110026008c5bb8b3521b22b4c50b818b058905163af8316812f4a6404b40d381a605120fbc75f074107863ae8412815714e405541c9884a1d9a0dac4110785063e0ee81e081731dec1474091976204cc3c5809107a2570c5cd40918ef205ac0da80130266008c5888423031625643bc80b90ec20db433d8345042e0722011c01d004617ac048816b0276044e00b822d0f3102462f58783217e03444b98092804702441808023211247548a8867b07021472048ca6b00c60964011806302660954957809080272e4429a82ef166a07dc5c2828b14d604cc0098b91050e0e6c0fb828b04ea0abc0898b9a8027008c143839b051626345c8875f03ee04cc220824701721764808859b239e203c0e791cb11aa0da409987530e8604fc7608ebf1d8631e4239856508ee1dac3b29115115e20c446788172202481c67a87e9241e0eac15a82b7031e275400941138126044c353428b83ee024c06d8023172207dc04980db05164224957918704aa0a1c0998b770ab22d9c5698d570d560aea145c13303ee0b5c04941f7972207dc1434289a30e1eb43a341f78a760bbc1cd81f712ca1e0ca8982072a2d07de1cd81f6850f2e4421a8b1080270a2400942698bd6095212cc5eb217e008a121c2e90f3507de0fb80228393404c33687dd0ce225ba0d1c36d072106861d78242826f1d1c3a582ab254a42540b8835d0bde444c8f882590a96010c17f41318f1e2e445bb8b851752171c22640e18f1e059203cc0e100f21e0c09b407980f206843c2823b01c200740b6813106e61e145cf81ad003a286c11996510baa3d5c002850716f60a2c86441a18f06008a096cad30f1e2b3a03cc0792302008a03cc01d01c21e145cf9339025a03f458a82c3288e08ccb2894cb00f21e9444484c5285e1c1c18d8b8880f32e7c00e823314362c5455082c100f22e5409182a9171104b60d680f481c31de400e841d084a108c0968b2f047606d40708b0a825b007420e878b084610943bc814b047606d40b380e18dc6038207ad2d52472014c47440e1a3ca1d8489582f480db01b466c40b38e62357a045c61b052e016467183fd0c3603843268d4d0136045c01881a3016604b4045860904d60682070c0e10136213c2d9826881c3338c1fe861b01c203d40e48c0c81eb2c7c3e880f50d922992070cce30fa2186c0de80f50039036608181ff01c200a401280d906e647ca12ec9df177e23da03ac59b00e904be0498019025d01d63a282c700461e0c03a92b4846f00fc0e3409181222b4a03ac74502161c440118107021601d411981fd08661dfc34582d9032617046ae81df01f23efa03ad2b507fa08cc0fe807504660a1c083810b07fa08dc10a8c7f195e14443a283d107fa042c083821505ee0dfc63f807f010208dc21f844f2aa21a0412e868708a215c42444287820e042c1fe90bf050e0852164d5c30e8a031a135c57d1eae17fc7f2424985de064a0aac15502d5024e0498a0c8457329c7ab419586da1d8491c88f907a208ac020865d06ee0f0207bc6c323ba0654018409381ee024c0b540f781ee024c50b40f7829e09244ef8563140600fc34f82c9142203dc4f7908901ce282c13589070192283c8ea857509b238a207bc2c914221e0c2b1803f029e09244ef8a03086e27fc07b809d141d0b26378835f029d09263c185630126285c01f9089079e282c95789ef029e280c21c89ff03d2182c8ea874b03fa28541e3930b096a0994507876b05910706042807d0b3208a2068c7830b2a0342049ca03038227bc0498a110122053a0e0d339029e1b8c89580931422280c10a878b1436284c4f2878511b24abc39b841113fe277c1b4866b21fa174419d8a088127024c0a7406f818e1d141eb85a100de1c42049c0930922282c50481c106ca0e72049c8c10a420b4450684911412284c049863f0a79024e39b82150e26024a0e0c6ab05a2283424883b31406148450986110e6e0b741fe82150d6e55c40e08a0f2b36) (ReplayFast.packedGroup 6 0x4400e805f1d9a02bc0f58ce31c59017e9e99475003a070c30d817312e1011e023832280af0044007805707663c6c300805b818e1d2a02bc15300222aac043405381c20ac4049404981b2495c161826080831d843af8299195900c6011816a80232304007c031002201243e88233001e010430f805300ae03e402d805f0c3601640c98081101e225446c8537114a1cc40f04081850a02f202fc03100ae03e4020800f0466004402487d1003a078c02f8533229a19ec14d83b1185a0b2a02fc61f27b61f4444a80d3032603949e8804e80b7015c029800f0092004430f804104661f44018801d00b6078c9ed805f0772034c10884da80bf03e4299914d0cf6126c14d84e305960294223405b80a608cc00880490fa2186c26d405780a6003c02480110c3e010411987d1003a037c02e861b03c64f6c868821080a7050c020c011009205dc029885e801f0124008800f00b6245c00880490fa2015c30d823300820174150404180220124007805b122e010202dc89d0131010611981ed001e0204508400f8022012402b861b04661f4401885330082136c508800f0bdd015e1198031003a016c0088233003a078c02f8049113a00c407c84d3046600740f1801100be0ed41dd92570092063c3e88533018214dc2a2854b10be015c042808b09b605ec27680ef0c32143404f821d03d20324567409f9e92301c062408b8062003a02fc2330022012448b832500be00440458859010301240188011122e03e411987d10101022e024803100be004448b80f904661f442998081a602136a02fc0310466007402dc01f045501263b08031182a2784656403f807e014412687f6807f13cc482850a8023017c11980810eba00740188049002206bc055896504ca024c01f808b03261b0c02d877b10ee138c3f7405b8eba186c29b873103c22c8402d838f0791020600e8011035e110c220832f0695017e07081c700620074119804901c21d84008861b035e052401e826309ea2c8416e404981f2077c31a40318b8208cc264875f00621a2c341801d035e004459082dd02be027a018c031024216ec08f84c3000900c623d84cf006201241ba859680931d7c3e884c902b24464144400b82ae01f4613805f020e040c08580eb00fe02042da85b30466077403181970336064c0728031059a035c0c18049037e1e0424a848f08aa1544199827108ba2d54078800b0c1e257c38e8d0d0a360a4c0ae41bf937211720abc05f046603941d3405f8206042c03f80f903be017c0d381f90fea07740c981830cd1017e04981070206042c03f84eb19da06fc15c83090326039402f818302ad09a60ef8376836706cc5594261823a56948f9416d8f0605b2107d10b0d4a2c62101ccaf27c107a6505821d16e1079e555946b02f247da0d9c5f51a71014e029891681731a5405c41af83ce083c00e417b9c1a06bc702415fa306071a068cd190e063282067c1e901a205aa04ec9ef0686057a048c091013a17ac0e3409d812200740e3816b02761654067860a8123007421d8023087202443c7877f0dca05ec101809d04022a5c1c38b0a812310e421d841104c21dfc21d81b308721044372809082f710e401180d1025d02460118165029605840b3814d05660da40bd809084c306cc011816704d20594159877f0dca0534130832110090dde07c88411f690d969e787972031004eab0801280471bc401143618c4a004a164c2c9002501b60368012826f1bc409b426384c6004a056c0ad00250d7ea01801280df01bc0094195832a004a00ac6f100290116022801280d301a400940d581aa004a112c2250025015602a801285e70bcc0094047808e004a1aec5210025037606e8012839f1bc40e741118de2044212fc25f00250d663138012818f031c009406580ca004a05fc0bf00250d5e1df801286ab20fc0094353905e004a180c6f106010d4620d8012868f12cc009413d827a004a12bc25700250d16378946c86835484009433d91fe004a134c6f104d10cee4818012866b14a400942d185a2004a198d5db00250caea1c801286534ce400943238ad6004a0b5c6f102d50c7eabf8012863b1b9c009431b885e004a18cc69300250c5e26f80128627547c009427b84f6004a188ccd900250c0e246801285ff224c00942f19112004a16ecc6f0025089e113801285b319bc00942d7999e004a167c35700250b1ea278012858b1b7c00942bbab82004a15bc86f00250ad64a58012855f1944009401b8036004a155c7a500250aa644f8012852f0cc40094291a842004a147d59300250a2e1ac8012850f141c00942758dfa004a132d0df0025096634c801284ab4b7c00942519a62004a123cd53002508ee37892aa83671bc40d9406b80d6004a0d6c1ad0025085e3c2801283e7197400941a98caa004a0c5c355002505d6382801282e31b8c009415b8d6e004a0a4c6b5002504ce358801282630d44009412d86a6004a08dc70f0025039e388801281c3437c011406181c217ac0308625047503864f7806101ba2b3a030c25100471e0c84480e704ea008c21889ef01c20182073c7830862008c0734061804627bc009811b026204b485f801d031604cc43f87e3159e1e0c47084111572034401f8acb027e0182099c02313de05d44728ae101a22b72096c0231599046e011816481cf04b40b240e1959a))) (q (q (ReplayFast.packedGroup 6 0xec46e800f00461fcc0d3853500861d2a007c087001e005400d8011070200a40e3875d09de04ac2cb85330a9a045427d820b09ee069c00f807a80530054007838100220c0410084ef0256100c2a685ef02c10046008801585f2071a008c1c7001e05e411981dd20de14549ec81c3071a0bdc0488782801f0054119801103ba00a4029802b002a00a4007851527b218fc11c906f0386040c63f8203195e0132014c0150c7e0044007819d002a085401593d90a2a066c01485b520de070c63f804d8502071a014d43d074e17ec1268214802b0054007875f0a6a00a42ee8a2f0abe02540934029802a003c00880290b5a4a4ca2893c100fa01341338069032e02c423f806304e61032034c5ad003600741078282809b1fcc0e3402980d2003a00ac00f002201a42b7400f802a003c4e5805901f213a49cc8011009a0854015823700510136011803c801f021c00a8301011e03e40078011042a0c040e392af0fe6082c092802d0e621b0c026885b0dca04da026c011042a0c04026405381220fd410a4015801e0054017c107256a4aa43a54015802a1e0c0e3401583ba024401781c7002a31fa017c77f038d003e1198087001d00a607c829b016a013a008c08100e2071c011875d005203e400887f3255e00bc11d804d0a0a041c14d92b511dd0136092802d0e4a02ca017c1c7004600447d9820a8053020403881c700a600bc014804d049e025435e404d854e07dc119805f255e0b5411d80f6805f071c0408023054e01c40158295009a526410581c70f0607f4511402b805e00aa040c071038e008c3ae808101260e9c01380ca8127071c3ae802301024abc844808f047609a404989cf1abd024e95482be811f272c3928a2e810308cc06f4071838e006c011951300e21e0a00dc09f011e006c0c987610131006e00d80a50466024c32b88dd0101024e1b58093003602941198597022e069c94892ef0eee17dc2a6819e814b023c00d809311ba02141b988c1013e1aec32b859725aa0f44a66942f07d210a41e083791a21027e049808f003623745a181db01e9027632f81d103a607546c8408f8036024c46e808f0f85024e00d8000811f023c00d8407046610d4007408f8036101c042401b811e006a043c023038d006e043801a81171f14108401b812610aca2a808b080e1d8404e813307a24a8c12b801b03e614ac11e821a813b022c049842b080e1d844ad80998fe248e2049c08b015a064a045cb430116023e2f594fb203a04ea045c08b24720c0432b408b835a48dc41c9238810f53ec0e3408580920002040c553109501de0f6855304d501c60ee809080d3014c0e3405f8ebe16cc1834057803a06cc0e382ab050e029a029d187211221041324031829e015c19b805f141e00c41d9849100e2024c04282c300d2015c03b873b0a5e0204504914510f21e7c43188c511a6021c5098053056e0ad412083b6810f01c404980570ef21d4c39b8861222a0ff41b383f902aa0fca042c07113de12440428a0d00d2007402b81c9119a42bc8a28a08810b017c5074081806218441ae8a1280bf0d2402f406980ae01a419b407780e22832034c03100e2024c03b806913c901de0188071012601dc166876113fe0d7421582f480ef0d2402b839b0e7a12441d980770d5a01c402b8779006228345078a09141614bc8a2902110f210440fa886302e2030c15a8a1480ef0d24018849100ae1cf41cd807101261de415b8a0d141e2824509852f228a1cdc43c879f0e26218c46983fd28ee0ad44f781f5081501c602b803105a20cda02fca110f16015e01882651435014e16881948063033c01880928097042c98292b50e9501261a481a6808305e4a35403598c2207407340118466003e0d380108013173c2eb8b6080030044007800100ee00242c1874a801f00440008363001e0044000817300821f4402b801d006a07bc81d8d34806b003c02080010fa200440b9903b1195003e0078057003a00d45018093032208c45074035800200d4008817328d63e2c3c1804905860af44f78319068602743c489ea80931fe41304035801e1e0c008800102e651ac02087d10012015c10c804b009200d2025c01d1406024c20e8231061900d600e81ef0f0637bc70c8e1b006a05a471584a30e060c444ed825d073645ca000c001003a02040714001802201c400080570022007402981b9037a012a029c0090b060044029800e800300440048583001e0004029c05305b605ac164874e809706942df80848003020400893d328ea000400480570082003c2f5801d010e069408385bf038641145aa8085060a00d40dd8ceb09ce017c75e8dfb1d9622a425180f30116012c149912680bf139c08385eb03d63884454805f1c32022e19382eb2921021e04080110012160c02b800f0bd6007401981b7010a05e4a35804b01da021c182838b01a2031a043c00102de0a4c1e6805f10521e9c76540859bde07ac71c4081802201c6081887280bf0a4c0b781eb1c56128c07f87ab027e45ca004c011001e17ac004878301c20ac4132834d025d002600893d30082003c00e80090c0201c42ca81030fb60ecc675400980ae0104008805f001202043e880ae80133f8c02b80110082017c6f2808f28ea003c2f582db02d61d3c168849106ba06a400486491fae56543cb93b7066212b2040c0570082) (ReplayFast.packedGroup 6 0xe4c1b7837100020e9ca56400783ba0e4c1b8872d00260004001801b04da1644613800700320074a2893c104ea0faa00ec1dd053a0066000801300361644613800305520cb498293d9062220f40df40078aa21cb4000800302921774003872509f1004e001808307b2004c0c981350279004e00d800302b60094009813113720c7c1ec8001003205d40d688b7030205f400e885b0e660f140a382ed109900761ca82e7072500661ec87488027000c01283d9002a004c0d4859f0e990056001800101ba0122009c59f0026003c00180830002006c0e0803b002a0814103835501f500561ec818480270f6404180010006006c08e82a902f20cb41198d0f07b207740018217036a1172008cc150002000c16e826b01f215442a2825f253613ba007c00f00361104008800f000252645ec81a7003a06cc04d82948023000400788dd003a006c0e68851002203f4151401180361104007c0030002003c1f48064801f000c03283fd23ca0db400088dd118201e433d801d000223744608003003643140d981cb001e052406682dd00ad003e000801b218a007416080a91512431c549400586521112000c0030022003c00a8013000208cc074800501164aa4174400f80060004119801301d2003c002801b04ca10fc03340158032004c000800302b6005401782fc8033012c000400f8006004c098800f05ba09d2000c00f00260004001815b002a0064285801f05b9006601280132906000c345817104a6008a000c02500260004a4180150006006c12c802702e216dc00c40278006007c14740258006099200fc0030026520c0988265003d008e002801b137210fc2d7401f80260014001801b063e00644dc80970389004e00080130326000c06e8361003e001401e8790803f000400980050006037400f926926ee1f14013819327b20db41ca825504b5007e00981930ac2000c06e803b04d6004c00180dd03260d8401e4013800a008c02c89cb273e0054820801f0002000c00d802507ae0f640d6802901ce02fc3a281a90cee31041058013044a10fc0e24029821e505c5574025800a000c1cc874903e60a92011c01f000a000c9ec8023020e4aa495a895703e61d32011c00304ca00548208025000605c400f93d9002a001400d813d00ea420495a827b0206310419c401f8002005e00180dc802b00140018015002e015402c4017800601540018015000a0174460801703260f9c10b803c802f005434b868d0d2a000c19a8275002e0b9416f82c50033001400d843f13721f3200bc003002a001402c82e105c60d7a00ac0050006000406e8015002e007c00c4017802e0056001800101ba00540028001000603740118018804b001400d843f042a196a011d0810906042c982839920061d3200fd081242100660018318802f000c16f8318802b064c00182c309060c62008c0dd000100160088381000a153400784ee802300142a9874a801f000c0d640098ebe0c2a002c009000a325c00780090b7e0012004c0010012182c00480030bd609942c6813a8013006c0048115002208340004011800a4f0401b8ffb045d002600181ad0f6100161a78003000a011c002800302924ab418b400580020024326838b000a006c044820c80130024007d56501b500260048179000a000c837800f0a6600441c782490ef61a541a040118a660bbc0018015042a34b41858010802b02e4189401183ba000c04680390175003e0028063001207740078fbf1bce06f478d400f8006046400d811502f241bc1c7838b051a08e4187830301d6379c7678fe51fd638bc7b2803305a60bec00687b31fbe4e9416b8fd88013244400481290b9a0632002c037000a07fc48881df21a6036a002c0371222077c3cc80da8007000c0028011001e1d842cd860306da15342774011800a000c00d921d02260452007c5eb010a434c00c4005800a000c04285eb0032003c1168016801f000c00280850bd61e6400c40058006001401180030bd6003c0ee80e9027602442668023000617ac007813b0036047414f400f800651d400786010022040c11440118046006c1b6800306920004a1790a7023a51d49e9800f0c021d8400891f703ce0e5c1ec814104b6070c30e816309de152c329812500e6119431588450222062433d8365039e3f74307851908920432008c00306920004a17801b27a600748fa840707da0d1413b816d1af1003e2898002800b182c2cd8003838e004400780230fe6007c28a93d90056000c0e1804d02f21ccc319829a800700ac00a801f0046003c0c987f30022000c013802500521ccc00286c300a2010a014c02303261d7427783830c6603e410f92af0475000e3ae80030a6e00a423d80f88007064c3ae81e500060014361803f0087152c279403f83261b0c345854d0a72013c01f908101c900ae00f85150046003c0c987f30eba00ac36188b50086142c26084c503ca000c02681f10fee41bc8408179072901369ec8515038605e40454043a55a02dc114402ba11200443bf868b05aa07644208fe480531dec27782cb0ab9007e00a84870415005600880008017006c0fe80750016451a008c011038e003c2c882428023071c0088015036200740118187001e0ff400d814b02ce04e420a89d123f10056011818700364224957816503ae20cc881827d23aa0532008c78f038e)) (q (ReplayFast.packedGroup 5 0xd54030885d04e1002e03a8003018e08ca004c00102f2001c1b687610cf6000c00d800901b607ec28a93d920de0c6c181806104e209fc0d48044801300040bc800706da1d8433d81190006006c02092c304660c0c18e80c706a646341a4885d0c9209c462840078002000c003800900160aa40a8400b800e000400485cb0ebe004c6598025002a0064001801b230e08d49e0945102120b742dc82750aa610fc1a882ac801300040038013001614d400a800300360074006811d05520cb49ec906f0472002413d8015004a00640ee800300360d54112827f08b9007600580070a6a009400a80190ebe154c1d3836f09dd003600591870a6a1d7c01280150032000c006835100c5003603b80068017000400381170356026c0518003065600740018001000e045c0d580a300160c8c006872b003e16448e2874d096215e200fc025002a006460a803a801b000c0008007022e06ac05180a1003a0054005832303b21d2c41c87f10019007600a80030002001c08b81ab0146002c19181d901420e2c1c6800d86ae08547df400b80021fd40038015000603e40a48020800f000c0d68001000600340b8800b000e4a4c08482c728a1002e0018171002600040a4800b0e5e0bc417f811b04a20352003c00d004a005400c8007003a03e4a5a85910511007631b8007804a0054003800d003a006401d809d000600340128015000e007414882150032000407c805f1446117c154832d00d90076001819307120cea006c025002a001c00c8003001a007439a8123034201ac00f81450441007e012801b087e26e400a800707ae000c03a87450c5e213408480e6803b009400a8007003610fc4dc83d70032004c0008003184e00ec55680750e8a0ab40738347020a0d6c16c9504801b000c00e8149001900760128015003610fc4dc81d901f23f2a006c025002a001c0058001024a06ac04d800301460cac39283d700361fd413c806b087e26e400c81dd0026181412f85871aba161428e837d184e3f1c7628e251f86003418a400b90b60002003c74b0032000400180070326164400e93052552002c16e8cb0803b006400385910002004c00d8c270006064c0ad80e5003a084494d82e50e5a1ccc1b8828b078a09d421f93690425007600c80070002006c0c980031d4a00743af85b504ea26e421f823e803b006400385911d4a0004009801b184e064c001802d044e4f142ce8297059e00741d2820902e209bc19d401d8026000c00d95ef047e0794112845907290066119800e800f0e4c1b780130002000c00d81dd000e0064517811d05520cb498293d9074e0b74188833d137220f40ec86588033) (q (ReplayFast.packedGroup 3 0x42fc09d800500ca23040038001033a0014008824a80130014012800e800b001c3b080010006006c00481fd07d20fbc1f8800b04ca003400291f70346338c1ac86e9055d0016000800903fa006c0018265000900360038001001207f41f481e68013001c000800300360024006801302160054196823327b203a450e835b06da0e540b8833f206a091c82d40158026000c06e946b0302016a009c00d0012001c000800301ce004c00a82bb06da47941ca95f9069250ba00ac0170027000c0068009000e000400d832d04664f641888061107a09c2006c00900360004003800302fe01d4005836d258600d4037827b20de) (ReplayFast.packedGroup 2 0x62001400380030002101c0324001800e0004004819906da0014001801b00ca0fb41f4800b0e0e0bcc8a8859100fe09ec12281710316088a005c0030012002c006812d03160014080824a801b00240038003217e04ec000800500ca0fa41b6801b29220ab4082807711b5002e00480070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30448 : (runProg 6 (evenMask 217) (s30448,get4 s30448 0) p30448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h90 h96 h104 h106 h111 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30448 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3534,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z737,(R Z4812 u78 78),Z737,Z737⟩,⟨Z1509,Z5956,Z1509,Z1509⟩,⟨Z2493,(R Z6926 u104 104),Z2493,Z2493⟩⟩,⟨⟨(R u68 Z170 68),Z3756,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z969,Z5046,Z969,Z969⟩,⟨Z1802,(R Z6212 u104 104),Z1802,Z1802⟩,⟨(R u117 Z2739 117),Z7141,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4080,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1128,Z5429,Z1128,Z1128⟩,⟨(R Z1998 u47 47),(R Z6470 u104 104),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2878,Z7353,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4455 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u90 Z1317 90),(R (R Z5619 u32 32) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6734,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7646 u104 104),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z780,(R Z4842 u78 78),Z780,Z780⟩,⟨Z1571,Z6030,Z1571,Z1571⟩,⟨Z2581,(R (R Z6998 u47 47) u111 111),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z218 65),Z3805,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1008 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z6266,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),Z7191,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4167,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1160,Z5501,Z1160,Z1160⟩,⟨Z2040,Z6544,Z2040,Z2040⟩,⟨(R u57 Z2926 57),Z7424,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z645,Z4536,Z645,Z645⟩,⟨Z1349,(R (R Z5638 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u124 Z2285 124),(R Z6773 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3339,(R (R Z7702 u47 47) u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3637,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z849 65),(R Z4890 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1602 u96 96),Z6082,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2658,Z7058,Z2658,Z2658⟩⟩,⟨⟨(R Z280 u78 78),Z3876,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1062 117),Z5228,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),Z6318,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z7260,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z514,Z4352,Z514,Z514⟩,⟨Z1182,Z5535,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R Z6618 u47 47) u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),Z7456,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z662,Z4657,Z662,Z662⟩,⟨(R Z1391 u123 123),Z5687,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2347 u111 111),Z6819,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3390,Z7772,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3696,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z926,(R (R Z4982 u32 32) u96 96),Z926,Z926⟩,⟨(R u106 Z1743 106),Z6142,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u124 Z2707 124),Z7091,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z328,(R (R (R Z3997 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨Z1105,Z5261,Z1105,Z1105⟩,⟨Z1949,Z6394,Z1949,Z1949⟩,⟨(R u117 Z2835 117),Z7303,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4433 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1232 u96 96),(R (R Z5590 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z6678 u47 47) u111 111),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7528 u47 47) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z707,(R Z4744 u78 78),Z707,Z707⟩,⟨Z1471,Z5795,Z1471,Z1471⟩,⟨(R u106 Z2385 106),(R (R (R Z6871 u47 47) u104 104) u111 111),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3465,(R Z7833 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z745,(R (R (R Z4826 u32 32) u78 78) u96 96),Z745,Z745⟩,⟨(R u90 Z1533 90),Z5970,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z6940 u104 104),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3778,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z978 4),(R (R Z5089 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,(R (R Z6224 u47 47) u111 111),Z1813,Z1813⟩,⟨(R u117 Z2743 117),(R (R Z7155 u47 47) u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4107,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1137,(R (R Z5435 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2022,Z6486,Z2022,Z2022⟩,⟨(R (R Z2906 u104 104) u128 128),Z7366,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z602,(R (R Z4464 u32 32) u96 96),Z602,Z602⟩,⟨(R u90 Z1325 90),(R (R Z5624 u32 32) u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2267 u60 60),Z6739,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u64 Z3266 64),Z7656,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z784 u32 32),(R Z4852 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1590,Z6038,Z1590,Z1590⟩,⟨Z2598,(R (R Z7019 u47 47) u111 111),Z2598,Z2598⟩⟩,⟨⟨Z248,Z3823,Z248,Z248⟩,⟨(R u68 Z1015 68),Z5133,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z6280,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),(R (R Z7212 u47 47) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z440,(R (R Z4204 u32 32) u96 96),Z440,Z440⟩,⟨Z1165,(R (R Z5510 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2055,Z6552,Z2055,Z2055⟩,⟨(R u121 Z2939 121),Z7430,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4548,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1363,(R (R Z5643 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2318 u47 47),Z6780,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3353,(R (R Z7727 u47 47) u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z877,(R Z4899 u78 78),Z877,Z877⟩,⟨(R u1 Z1663 1),(R (R Z6090 u47 47) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z7063,Z2666,Z2666⟩⟩,⟨⟨Z301,Z3880,Z301,Z301⟩,⟨(R u117 Z1069 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),Z6334,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2807 53),(R (R Z7275 u47 47) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z526,Z4368,Z526,Z526⟩,⟨(R Z1207 u32 32),Z5557,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2166 106),Z6638,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R Z7465 u47 47) u111 111),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z666,Z4692,Z666,Z666⟩,⟨(R (R Z1415 u26 26) u32 32),Z5707,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2352,(R (R Z6826 u47 47) u111 111),Z2352,Z2352⟩,⟨Z3418,(R (R Z7788 u47 47) u111 111),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z940,(R (R Z4986 u32 32) u96 96),Z940,Z940⟩,⟨(R u106 Z1752 106),(R (R Z6158 u47 47) u111 111),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2722 53),Z7109,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z333,(R Z4008 u78 78),Z333,Z333⟩,⟨Z1114,Z5290,Z1114,Z1114⟩,⟨Z1968,Z6414,Z1968,Z1968⟩,⟨(R u117 Z2845 117),Z7328,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4438 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u57 Z1248 57),(R (R Z5596 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R (R Z6690 u47 47) u111 111),Z2198,Z2198⟩,⟨(R u64 Z3173 64),Z7574,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z713,(R Z4766 u78 78),Z713,Z713⟩,⟨Z1476,Z5812,Z1476,Z1476⟩,⟨(R Z2398 u78 78),Z6889,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3471,(R (R (R Z7840 u47 47) u104 104) u111 111),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z755 u111 111),(R (R (R Z4831 u32 32) u78 78) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1553,Z5990,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6968 u47 47) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3786,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z986 4),(R (R Z5116 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,Z6238,Z1817,Z1817⟩,⟨(R u117 Z2748 117),(R Z7161 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4120,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1150,(R (R Z5439 u32 32) u96 96),Z1150,Z1150⟩,⟨(R (R Z2027 u104 104) u111 111),Z6508,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z7383 u104 104),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4468 u32 32) u96 96),Z615,Z615⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5628 u32 32) u96 96),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z6745 u47 47) u111 111),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u64 (R Z3285 u60 60) 64),(R Z7674 u104 104),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z806 u78 78),(R Z4875 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1594,Z6050,Z1594,Z1594⟩,⟨(R Z2608 u122 122),Z7038,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z257,Z3837,Z257,Z257⟩,⟨(R u53 Z1032 53),Z5164,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z6294,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2780 117),Z7228,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u106 Z470 106),Z4239,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1174,(R (R Z5515 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u57 Z2102 57),(R (R Z6560 u47 47) u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2943 121),Z7440,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z654,Z4604,Z654,Z654⟩,⟨Z1370,(R (R Z5649 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2326,Z6784,Z2326,Z2326⟩,⟨Z3373,(R (R Z7751 u47 47) u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3682,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u90 Z899 90),(R (R Z4953 u32 32) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u65 Z1700 65),Z6106,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2693,Z7071,Z2693,Z2693⟩⟩,⟨⟨Z310,Z3884,Z310,Z310⟩,⟨Z1087,(R (R Z5242 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1919,Z6342,Z1919,Z1919⟩,⟨(R u53 Z2817 53),(R (R Z7290 u47 47) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z540,Z4380,Z540,Z540⟩,⟨Z1212,Z5565,Z1212,Z1212⟩,⟨(R u106 Z2173 106),(R Z6654 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3105,(R Z7477 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z670,Z4706,Z670,Z670⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5725,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2362,Z6841,Z2362,Z2362⟩,⟨Z3427,(R (R Z7800 u47 47) u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3730,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z952,Z4991,Z952,Z952⟩,⟨Z1773,Z6178,Z1773,Z1773⟩,⟨(R u53 Z2728 53),(R (R Z7115 u47 47) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4032 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1119,Z5297,Z1119,Z1119⟩,⟨(R Z1972 u104 104),Z6424,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2859,Z7335,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4445 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5601 u32 32) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2217,Z6716,Z2217,Z2217⟩,⟨(R (R Z3205 u122 122) u128 128),Z7601,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z722,(R Z4772 u78 78),Z722,Z722⟩,⟨Z1487,Z5827,Z1487,Z1487⟩,⟨Z2467,Z6904,Z2467,Z2467⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z759,(R (R (R Z4836 u32 32) u78 78) u96 96),Z759,Z759⟩,⟨Z1567,Z6010,Z1567,Z1567⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6979 u47 47) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3792,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z999 68),(R (R Z5121 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z6254,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2752 117),(R Z7182 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4140 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1155,Z5476,Z1155,Z1155⟩,⟨Z2033,(R (R Z6522 u47 47) u111 111),Z2033,Z2033⟩,⟨(R u57 Z2918 57),(R (R Z7389 u47 47) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z639,Z4499,Z639,Z639⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5633 u32 32) u96 96),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u124 Z2278 124),Z6767,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3325,Z7683,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3606,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4883 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1598,Z6064,Z1598,Z1598⟩,⟨Z2634,(R (R Z7050 u47 47) u111 111),Z2634,Z2634⟩⟩,⟨⟨(R Z275 u78 78),Z3868,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1053 117),(R (R Z5209 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),Z6310,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2784 117),(R Z7251 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z500,Z4328,Z500,Z500⟩,⟨Z1178,(R (R Z5520 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6590 u47 47) u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3010 57),Z7448,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z658,Z4618,Z658,Z658⟩,⟨Z1379,Z5661,Z1379,Z1379⟩,⟨(R Z2342 u111 111),(R (R Z6790 u47 47) u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3382,(R Z7757 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3689,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u90 Z908 90),Z4975,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1734 u42 42),Z6122,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u124 Z2700 124),Z7077,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z321,Z3891,Z321,Z321⟩,⟨Z1100,Z5247,Z1100,Z1100⟩,⟨Z1939,Z6374,Z1939,Z1939⟩,⟨(R u53 Z2821 53),Z7297,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z545,(R (R Z4422 u32 32) u96 96),Z545,Z545⟩,⟨Z1224,Z5576,Z1224,Z1224⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R (R Z6662 u47 47) u104 104) u111 111),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7492,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z676,(R Z4734 u78 78),Z676,Z676⟩,⟨(R u124 (R u90 Z1436 90) 124),Z5745,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R u106 Z2375 106),Z6852,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3456,(R (R Z7812 u47 47) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z964,Z5028,Z964,Z964⟩,⟨Z1787,Z6197,Z1787,Z1787⟩,⟨(R u53 Z2735 53),Z7128,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4069 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1124,Z5308,Z1124,Z1124⟩,⟨(R Z1976 u104 104),Z6434,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u64 Z2873 64),(R (R Z7340 u47 47) u111 111),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4450 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1279 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6727,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3211,(R (R Z7624 u47 47) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z732,(R Z4777 u78 78),Z732,Z732⟩,⟨Z1498,Z5848,Z1498,Z1498⟩,⟨(R u64 Z2471 64),Z6913,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3538,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z739,(R (R (R Z4813 u32 32) u78 78) u96 96),Z739,Z739⟩,⟨Z1510,Z5958,Z1510,Z1510⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6928,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z171 68),Z3763,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z970,Z5053,Z970,Z970⟩,⟨Z1803,Z6214,Z1803,Z1803⟩,⟨(R u117 Z2740 117),(R (R Z7142 u47 47) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4088,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1129,(R (R Z5431 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2001 u47 47),Z6478,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u64 Z2879 64),(R Z7356 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4456 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u90 Z1319 90),(R (R Z5620 u32 32) u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2242,Z6736,Z2242,Z2242⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7648,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z781 u32 32),(R Z4844 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1572,Z6032,Z1572,Z1572⟩,⟨Z2582,Z7005,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1010 68),Z5127,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),(R Z6270 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),(R Z7196 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4175,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1161,Z5502,Z1161,Z1161⟩,⟨Z2044,(R Z6546 u104 104),Z2044,Z2044⟩,⟨(R u57 Z2927 57),Z7425,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4538,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1352,(R (R Z5639 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u124 Z2287 124),Z6774,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3341,(R (R Z7715 u47 47) u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R u65 Z851 65),(R Z4893 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1603 u96 96),Z6084,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2660 u123 123),Z7059,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨(R u117 Z1064 117),Z5233,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),Z6322,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2789 117),Z7261,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z515,Z4355,Z515,Z515⟩,⟨Z1186,Z5538,Z1186,Z1186⟩,⟨(R u121 Z2128 121),Z6622,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),Z7457,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z663,Z4659,Z663,Z663⟩,⟨(R Z1392 u123 123),Z5689,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2348,Z6820,Z2348,Z2348⟩,⟨Z3413,(R (R Z7779 u47 47) u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z930,(R (R Z4983 u32 32) u96 96),Z930,Z930⟩,⟨Z1744,(R Z6146 u104 104),Z1744,Z1744⟩,⟨(R u124 Z2709 124),Z7103,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z329,(R (R (R Z3998 u32 32) u78 78) u96 96),Z329,Z329⟩,⟨Z1108,Z5263,Z1108,Z1108⟩,⟨Z1955,Z6402,Z1955,Z1955⟩,⟨(R u117 Z2836 117),(R (R Z7304 u47 47) u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4434 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1233 u96 96),(R (R Z5591 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,(R (R Z6680 u47 47) u111 111),Z2189,Z2189⟩,⟨Z3158,Z7535,Z3158,Z3158⟩⟩,⟨⟨Z708,(R Z4750 u78 78),Z708,Z708⟩,⟨Z1472,Z5797,Z1472,Z1472⟩,⟨(R u106 Z2386 106),(R Z6872 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3467,(R (R (R Z7834 u47 47) u104 104) u111 111),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3543,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z748,(R (R (R Z4827 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨Z1535,Z5974,Z1535,Z1535⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6942,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z175,Z3780,Z175,Z175⟩,⟨(R u4 Z980 4),(R (R Z5102 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,Z6226,Z1814,Z1814⟩,⟨(R u117 Z2744 117),(R Z7158 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4108,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1140,(R (R Z5436 u32 32) u96 96),Z1140,Z1140⟩,⟨(R (R Z2024 u104 104) u111 111),Z6494,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2907 u128 128),(R (R Z7367 u47 47) u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z603,(R (R Z4465 u32 32) u96 96),Z603,Z603⟩,⟨(R u90 Z1326 90),(R (R Z5625 u32 32) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6742 u104 104),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u64 Z3267 64),(R (R Z7657 u47 47) u111 111),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3587,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z791,(R Z4853 u78 78),Z791,Z791⟩,⟨Z1591,Z6042,Z1591,Z1591⟩,⟨Z2599,(R (R (R Z7024 u47 47) u104 104) u111 111),Z2599,Z2599⟩⟩,⟨⟨Z249,Z3830,Z249,Z249⟩,⟨(R u68 Z1016 68),Z5137,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R (R Z6282 u47 47) u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),Z7215,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z462 u42 42),Z4212,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1167,(R (R Z5512 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2056,Z6554,Z2056,Z2056⟩,⟨(R u121 Z2940 121),(R (R Z7431 u47 47) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4550,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1364,(R (R Z5645 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2319 u47 47),Z6781,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3355,Z7737,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z885 u26 26),(R Z4903 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1689 65),(R (R Z6092 u47 47) u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z7064,Z2667,Z2667⟩⟩,⟨⟨Z302,Z3881,Z302,Z302⟩,⟨Z1070,(R (R Z5238 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u117 Z1913 117),Z6336,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),(R (R (R Z7280 u47 47) u104 104) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z531,(R (R Z4369 u32 32) u96 96),Z531,Z531⟩,⟨(R Z1208 u32 32),Z5558,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2167 106),(R (R Z6642 u47 47) u111 111),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R Z7471 u47 47) u111 111),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z667,Z4695,Z667,Z667⟩,⟨(R (R Z1419 u32 32) u60 60),Z5717,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2356,Z6827,Z2356,Z2356⟩,⟨Z3422,(R (R Z7791 u47 47) u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3726,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z947,(R (R Z4987 u32 32) u96 96),Z947,Z947⟩,⟨(R u106 Z1755 106),Z6162,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2724 53),(R Z7112 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z334,(R Z4016 u78 78),Z334,Z334⟩,⟨Z1116,Z5291,Z1116,Z1116⟩,⟨Z1969,Z6416,Z1969,Z1969⟩,⟨(R u117 Z2846 117),Z7332,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4440 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5597 u32 32) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2210 u47 47),(R (R Z6692 u47 47) u111 111),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 Z3174 64),(R (R Z7575 u47 47) u111 111),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z716,(R Z4767 u78 78),Z716,Z716⟩,⟨Z1479,Z5813,Z1479,Z1479⟩,⟨Z2454,(R Z6895 u104 104),Z2454,Z2454⟩,⟨Z3472,(R (R Z7843 u47 47) u111 111),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z756 u111 111),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1564,Z5994,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6972,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z987 4),(R (R Z5118 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z6242,Z1818,Z1818⟩,⟨(R u117 Z2749 117),(R (R Z7164 u47 47) u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4137 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1151,(R (R Z5441 u32 32) u96 96),Z1151,Z1151⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6510 u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z7384 u104 104),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z621,Z4472,Z621,Z621⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5630 u32 32) u96 96),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2273,Z6751,Z2273,Z2273⟩,⟨(R u64 (R (R Z3286 u32 32) u60 60) 64),(R (R (R Z7675 u47 47) u104 104) u111 111),(R u64 (R (R Z3286 u32 32) u60 60) 64),(R u64 (R (R Z3286 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4876 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1595,Z6052,Z1595,Z1595⟩,⟨(R Z2610 u122 122),Z7042,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z258,Z3854,Z258,Z258⟩,⟨(R u53 Z1038 53),Z5174,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z6298,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2781 117),(R Z7232 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4240,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1175,(R (R Z5516 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6562,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2944 121),(R (R Z7441 u47 47) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z655,Z4607,Z655,Z655⟩,⟨Z1372,(R (R Z5652 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2328,(R Z6787 u104 104),Z2328,Z2328⟩,⟨Z3375,(R Z7754 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u90 Z901 90),Z4959,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u65 Z1703 65),Z6110,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2694 124),Z7072,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z315,Z3885,Z315,Z315⟩,⟨Z1088,(R (R Z5243 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z7293,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z541,Z4407,Z541,Z541⟩,⟨Z1215,Z5568,Z1215,Z1215⟩,⟨(R u106 Z2175 106),(R Z6656 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7479,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨(R u124 Z1429 124),Z5730,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2363,(R Z6842 u104 104),Z2363,Z2363⟩,⟨Z3428,(R (R (R Z7805 u47 47) u104 104) u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z956,Z4995,Z956,Z956⟩,⟨Z1776,Z6182,Z1776,Z1776⟩,⟨(R u53 Z2729 53),Z7116,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4035 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1121,Z5303,Z1121,Z1121⟩,⟨(R Z1973 u104 104),(R Z6426 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u64 Z2868 64),Z7336,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4446 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1274 121),(R (R Z5602 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z6718,Z2219,Z2219⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R Z7602 u47 47) u111 111),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4773 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1495,Z5833,Z1495,Z1495⟩,⟨(R u64 Z2468 64),Z6905,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z760,(R (R (R Z4837 u32 32) u78 78) u96 96),Z760,Z760⟩,⟨Z1568,Z6014,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6989 u47 47) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3799,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1002 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),Z6256,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,Z7184,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z422 65),Z4143,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1156,Z5487,Z1156,Z1156⟩,⟨Z2035,Z6526,Z2035,Z2035⟩,⟨(R u57 Z2920 57),(R (R Z7392 u47 47) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z640,Z4510,Z640,Z640⟩,⟨Z1341,(R (R Z5634 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6768,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3331,(R (R Z7685 u47 47) u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3613,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u1 Z814 1),(R Z4885 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,Z6072,Z1599,Z1599⟩,⟨Z2635,Z7053,Z2635,Z2635⟩⟩,⟨⟨(R Z276 u78 78),Z3873,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1056 117),Z5215,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z6312,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),Z7253,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z503,Z4336,Z503,Z503⟩,⟨Z1179,Z5521,Z1179,Z1179⟩,⟨(R u121 Z2121 121),Z6594,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),Z7449,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z659,Z4620,Z659,Z659⟩,⟨Z1384,Z5680,Z1384,Z1384⟩,⟨(R Z2344 u111 111),(R (R Z6803 u47 47) u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3385,Z7759,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3690,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z913,Z4978,Z913,Z913⟩,⟨Z1735,Z6126,Z1735,Z1735⟩,⟨(R u124 Z2701 124),Z7078,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z322,Z3892,Z322,Z322⟩,⟨Z1101,Z5251,Z1101,Z1101⟩,⟨Z1942,(R Z6378 u104 104),Z1942,Z1942⟩,⟨(R u53 Z2822 53),Z7298,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z546,(R (R Z4425 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1229 u96 96),Z5582,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R (R Z6664 u47 47) u104 104) u111 111),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7508,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z677,(R Z4736 u78 78),Z677,Z677⟩,⟨Z1447,Z5746,Z1447,Z1447⟩,⟨Z2376,(R (R Z6853 u47 47) u111 111),Z2376,Z2376⟩,⟨Z3458,(R (R (R Z7820 u47 47) u104 104) u111 111),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3738,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z966,Z5029,Z966,Z966⟩,⟨Z1796,Z6206,Z1796,Z1796⟩,⟨(R u53 Z2736 53),(R Z7131 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4070 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1125,Z5309,Z1125,Z1125⟩,⟨Z1977,(R (R Z6440 u47 47) u111 111),Z1977,Z1977⟩,⟨(R u64 Z2874 64),Z7341,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4452 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1280 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z6728 u47 47) u111 111),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u64 Z3216 64),(R (R Z7627 u47 47) u111 111),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z733,(R Z4779 u78 78),Z733,Z733⟩,⟨Z1499,Z5849,Z1499,Z1499⟩,⟨Z2472,(R (R Z6914 u47 47) u111 111),Z2472,Z2472⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3539,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z742,(R Z4819 u78 78),Z742,Z742⟩,⟨Z1520,Z5962,Z1520,Z1520⟩,⟨(R (R Z2502 u104 104) u111 111),(R (R Z6929 u47 47) u111 111),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3775,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z973 4),Z5056,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z6218,Z1805,Z1805⟩,⟨(R u117 Z2741 117),Z7148,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4092,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1134,(R (R Z5432 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z2003 u47 47),(R (R Z6481 u47 47) u111 111),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2892,Z7358,Z2892,Z2892⟩⟩,⟨⟨Z595,(R (R Z4461 u32 32) u96 96),Z595,Z595⟩,⟨(R u90 Z1320 90),(R (R Z5621 u32 32) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2264 u42 42),Z6737,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7649 u47 47) u111 111),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3583,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z782 u32 32),(R Z4847 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1573,Z6034,Z1573,Z1573⟩,⟨Z2583,(R (R Z7006 u47 47) u111 111),Z2583,Z2583⟩⟩,⟨⟨Z225,Z3808,Z225,Z225⟩,⟨(R u68 Z1012 68),Z5129,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),Z6274,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),Z7198,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4201 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1163,Z5504,Z1163,Z1163⟩,⟨Z2052,(R Z6548 u104 104),Z2052,Z2052⟩,⟨(R u57 Z2928 57),(R Z7428 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z647 u78 78),Z4539,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1355,(R (R Z5641 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2295,Z6775,Z2295,Z2295⟩,⟨Z3351,(R (R (R Z7720 u47 47) u104 104) u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z859,(R Z4894 u78 78),Z859,Z859⟩,⟨(R Z1604 u96 96),Z6086,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2661 u123 123),Z7061,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨(R u117 Z1065 117),Z5234,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R Z6326 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2805,(R (R Z7262 u47 47) u111 111),Z2805,Z2805⟩⟩,⟨⟨Z517,Z4356,Z517,Z517⟩,⟨(R Z1203 u32 32),Z5540,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2163 106),(R Z6630 u104 104),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u124 Z3098 124),(R (R Z7458 u47 47) u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z664,Z4660,Z664,Z664⟩,⟨(R Z1393 u123 123),Z5691,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2350,(R Z6823 u104 104),Z2350,Z2350⟩,⟨Z3415,(R Z7782 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3721,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z935,(R (R Z4984 u32 32) u96 96),Z935,Z935⟩,⟨(R u106 Z1746 106),Z6150,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u124 Z2710 124),Z7107,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z330,(R (R (R Z4000 u32 32) u78 78) u96 96),Z330,Z330⟩,⟨Z1110,Z5266,Z1110,Z1110⟩,⟨Z1957,Z6410,Z1957,Z1957⟩,⟨(R u117 Z2843 117),(R (R Z7317 u47 47) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4436 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1234 u96 96),(R (R Z5593 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2191,Z6682,Z2191,Z2191⟩,⟨(R u64 Z3170 64),(R (R Z7561 u47 47) u111 111),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z710,(R (R (R Z4755 u32 32) u78 78) u96 96),Z710,Z710⟩,⟨Z1473,Z5798,Z1473,Z1473⟩,⟨Z2388,(R (R Z6875 u47 47) u111 111),Z2388,Z2388⟩,⟨Z3469,(R (R (R Z7837 u47 47) u104 104) u111 111),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z753 u111 111),(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u90 Z1544 90),Z5978,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z6943 u47 47) u111 111),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3782,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z982 4),Z5108,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z6234,Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R Z7159 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,⟨Z1141,(R (R Z5437 u32 32) u96 96),Z1141,Z1141⟩,⟨(R (R Z2025 u104 104) u111 111),Z6496,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2908 u104 104),Z7379,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z609,(R (R Z4466 u32 32) u96 96),Z609,Z609⟩,⟨(R u90 Z1328 90),(R (R Z5626 u32 32) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2269 106),Z6743,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u64 Z3272 64),Z7663,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z793,(R Z4854 u78 78),Z793,Z793⟩,⟨Z1592,Z6044,Z1592,Z1592⟩,⟨Z2605,(R (R Z7028 u47 47) u111 111),Z2605,Z2605⟩⟩,⟨⟨Z250,Z3833,Z250,Z250⟩,⟨Z1023,Z5141,Z1023,Z1023⟩,⟨(R u68 Z1854 68),(R (R Z6284 u47 47) u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R Z7221 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4220,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1169,(R (R Z5513 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2083,Z6556,Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z7432,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z651,Z4552,Z651,Z651⟩,⟨Z1367,(R (R Z5646 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2320,Z6782,Z2320,Z2320⟩,⟨Z3357,(R (R Z7738 u47 47) u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u90 Z895 90),(R (R Z4908 u32 32) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u65 Z1692 65),Z6094,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2673,(R (R Z7065 u47 47) u111 111),Z2673,Z2673⟩⟩,⟨⟨Z303,Z3882,Z303,Z303⟩,⟨Z1076,(R (R Z5239 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R (R Z6338 u47 47) u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),(R (R Z7284 u47 47) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z532,(R (R Z4370 u32 32) u96 96),Z532,Z532⟩,⟨Z1209,Z5559,Z1209,Z1209⟩,⟨(R u106 Z2169 106),(R (R Z6644 u47 47) u111 111),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z7475 u104 104),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z668,Z4696,Z668,Z668⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),Z5718,(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨Z2357,Z6835,Z2357,Z2357⟩,⟨Z3424,Z7792,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z948,(R (R Z4989 u32 32) u96 96),Z948,Z948⟩,⟨Z1761,Z6170,Z1761,Z1761⟩,⟨(R u53 Z2725 53),Z7113,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4023 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1117,Z5293,Z1117,Z1117⟩,⟨Z1970,Z6418,Z1970,Z1970⟩,⟨(R u117 Z2847 117),Z7333,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4442 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5599 u32 32) u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2212 u47 47),Z6694,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3183,Z7593,Z3183,Z3183⟩⟩,⟨⟨Z717,(R Z4769 u78 78),Z717,Z717⟩,⟨Z1481,Z5819,Z1481,Z1481⟩,⟨Z2465,Z6897,Z2465,Z2465⟩,⟨Z3473,(R (R Z7849 u47 47) u111 111),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z757 u111 111),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1565,Z6002,Z1565,Z1565⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6976 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z989 4),(R (R Z5119 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),Z6246,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),(R (R Z7167 u47 47) u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4138 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1153,(R (R Z5442 u32 32) u96 96),Z1153,Z1153⟩,⟨(R Z2029 u111 111),(R Z6512 u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2916 57),(R (R (R Z7385 u47 47) u104 104) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z637,Z4488,Z637,Z637⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5631 u32 32) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u124 Z2274 124),(R (R Z6761 u47 47) u111 111),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u64 (R (R Z3287 u32 32) u60 60) 64),(R (R Z7679 u47 47) u111 111),(R u64 (R (R Z3287 u32 32) u60 60) 64),(R u64 (R (R Z3287 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3595,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4881 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1596,Z6060,Z1596,Z1596⟩,⟨(R Z2611 u122 122),(R Z7047 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z264,Z3861,Z264,Z264⟩,⟨(R u53 Z1041 53),Z5176,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,Z6302,Z1871,Z1871⟩,⟨(R u117 Z2782 117),(R (R Z7235 u47 47) u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4318 u32 32) u96 96),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1176,(R (R Z5517 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6582,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7444,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z656,Z4608,Z656,Z656⟩,⟨Z1373,Z5655,Z1373,Z1373⟩,⟨Z2330,Z6788,Z2330,Z2330⟩,⟨Z3376,(R Z7755 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3684,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z903,(R (R Z4966 u32 32) u96 96),Z903,Z903⟩,⟨Z1706,Z6114,Z1706,Z1706⟩,⟨(R u124 Z2697 124),Z7073,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z316,Z3886,Z316,Z316⟩,⟨Z1090,(R (R Z5245 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1935,Z6366,Z1935,Z1935⟩,⟨(R u53 Z2819 53),Z7295,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z543,Z4416,Z543,Z543⟩,⟨Z1218,Z5570,Z1218,Z1218⟩,⟨(R u106 Z2177 106),(R Z6658 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7480 u47 47) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z672,Z4717,Z672,Z672⟩,⟨(R u124 Z1430 124),Z5731,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2364,Z6844,Z2364,Z2364⟩,⟨Z3441,(R Z7806 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z958,Z5001,Z958,Z958⟩,⟨Z1779,Z6194,Z1779,Z1779⟩,⟨(R u53 Z2731 53),Z7123,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4036 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1122,Z5305,Z1122,Z1122⟩,⟨(R Z1974 u104 104),(R Z6428 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2869,(R Z7337 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4448 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1276 121),(R (R Z5603 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z6719,Z2224,Z2224⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R Z7615 u47 47) u111 111),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4775 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1496,Z5837,Z1496,Z1496⟩,⟨Z2469,Z6910,Z2469,Z2469⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z762,(R Z4838 u78 78),Z762,Z762⟩,⟨Z1569,(R (R Z6018 u47 47) u111 111),Z1569,Z1569⟩,⟨Z2560,(R Z6995 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z213 65),Z3801,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1004 68),(R (R Z5123 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),Z6258,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),(R (R Z7185 u47 47) u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4148,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1157,Z5490,Z1157,Z1157⟩,⟨Z2036,Z6534,Z2036,Z2036⟩,⟨(R u57 Z2921 57),Z7407,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z641,Z4520,Z641,Z641⟩,⟨Z1346,(R (R Z5636 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6769,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3335,Z7693,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3620,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z840 65),(R Z4887 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1600 u96 96),Z6074,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2639,Z7056,Z2639,Z2639⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨(R u117 Z1058 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),Z6314,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2786 117),(R (R Z7254 u47 47) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z506,Z4340,Z506,Z506⟩,⟨Z1180,Z5525,Z1180,Z1180⟩,⟨(R u121 Z2123 121),Z6602,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R (R Z7450 u47 47) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z660,Z4624,Z660,Z660⟩,⟨(R Z1389 u123 123),Z5683,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2345 u111 111),Z6814,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3386,(R (R Z7760 u47 47) u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3691,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z917,(R (R Z4979 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1736 u42 42),Z6130,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2703 124),(R (R Z7079 u47 47) u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z323,Z3959,Z323,Z323⟩,⟨Z1103,Z5259,Z1103,Z1103⟩,⟨Z1947,Z6386,Z1947,Z1947⟩,⟨(R u117 Z2833 117),(R Z7301 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4426 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1230 u96 96),Z5583,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6666 u104 104),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7509 u47 47) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z705,(R Z4737 u78 78),Z705,Z705⟩,⟨Z1469,Z5748,Z1469,Z1469⟩,⟨(R u106 Z2379 106),(R (R Z6860 u47 47) u111 111),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3462,(R (R Z7824 u47 47) u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3739,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z967,Z5035,Z967,Z967⟩,⟨Z1797,Z6208,Z1797,Z1797⟩,⟨(R u117 Z2737 117),Z7133,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4072 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1126,(R (R Z5418 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1984,Z6442,Z1984,Z1984⟩,⟨(R u64 Z2876 64),(R Z7347 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4453 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u90 Z1315 90),(R (R Z5617 u32 32) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2239 u123 123),Z6732,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3237 u47 47),(R Z7637 u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z734,(R Z4799 u78 78),Z734,Z734⟩,⟨Z1500,Z5856,Z1500,Z1500⟩,⟨(R u64 Z2473 64),Z6917,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z743,(R Z4825 u78 78),Z743,Z743⟩,⟨(R u90 Z1531 90),Z5966,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6934,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3776,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z976 4),(R (R Z5060 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,(R (R Z6222 u47 47) u111 111),Z1808,Z1808⟩,⟨(R u117 Z2742 117),Z7154,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4104,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1135,(R (R Z5434 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2016,(R (R Z6482 u47 47) u111 111),Z2016,Z2016⟩,⟨Z2898,(R (R Z7359 u47 47) u111 111),Z2898,Z2898⟩⟩,⟨⟨Z599,(R (R Z4462 u32 32) u96 96),Z599,Z599⟩,⟨(R u90 Z1322 90),(R (R Z5623 u32 32) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6738,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7650,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z783 u32 32),(R Z4848 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1578 u32 32),Z6036,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2585,(R (R Z7013 u47 47) u111 111),Z2585,Z2585⟩⟩,⟨⟨Z228,Z3809,Z228,Z228⟩,⟨(R u68 Z1013 68),Z5131,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),Z6278,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),(R (R Z7199 u47 47) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z436,(R (R Z4202 u32 32) u96 96),Z436,Z436⟩,⟨Z1164,(R (R Z5509 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2053,Z6550,Z2053,Z2053⟩,⟨(R u57 Z2929 57),Z7429,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z648 u78 78),Z4540,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1358,(R (R Z5642 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2316 u47 47),(R (R Z6776 u47 47) u111 111),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3352,(R (R Z7724 u47 47) u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z864,(R Z4896 u78 78),Z864,Z864⟩,⟨Z1605,Z6088,Z1605,Z1605⟩,⟨(R Z2665 u123 123),(R Z7062 u104 104),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z295,Z3879,Z295,Z295⟩,⟨(R u117 Z1067 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),Z6330,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,(R (R Z7269 u47 47) u111 111),Z2806,Z2806⟩⟩,⟨⟨Z525,Z4364,Z525,Z525⟩,⟨(R Z1206 u32 32),Z5541,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2164 106),Z6634,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7464,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z665,Z4679,Z665,Z665⟩,⟨Z1394,Z5692,Z1394,Z1394⟩,⟨Z2351,Z6825,Z2351,Z2351⟩,⟨Z3417,(R (R (R Z7784 u47 47) u104 104) u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3722,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z938,(R (R Z4985 u32 32) u96 96),Z938,Z938⟩,⟨(R u106 Z1749 106),Z6154,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2715,Z7108,Z2715,Z2715⟩⟩,⟨⟨Z332,(R Z4004 u78 78),Z332,Z332⟩,⟨Z1113,Z5283,Z1113,Z1113⟩,⟨Z1959,Z6412,Z1959,Z1959⟩,⟨(R u117 Z2844 117),Z7320,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4437 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1235,(R (R Z5594 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2193,(R (R Z6689 u47 47) u111 111),Z2193,Z2193⟩,⟨(R u64 Z3171 64),(R Z7572 u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z711,(R Z4761 u78 78),Z711,Z711⟩,⟨Z1475,Z5810,Z1475,Z1475⟩,⟨(R u106 Z2391 106),(R (R Z6878 u47 47) u111 111),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3470,(R Z7838 u104 104),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z754 u111 111),(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5986,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2507,Z6967,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z180 1),Z3784,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z984 4),(R (R Z5115 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,Z6236,Z1816,Z1816⟩,⟨(R u117 Z2747 117),(R (R (R Z7160 u47 47) u104 104) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4118,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1146,(R (R Z5438 u32 32) u96 96),Z1146,Z1146⟩,⟨(R Z2026 u104 104),Z6506,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7380 u47 47) u111 111),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z611,(R (R Z4467 u32 32) u96 96),Z611,Z611⟩,⟨(R u90 Z1331 90),(R (R Z5627 u32 32) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u106 Z2270 106),Z6744,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u64 Z3278 64),(R (R Z7670 u47 47) u111 111),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4855 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1593,Z6046,Z1593,Z1593⟩,⟨(R Z2607 u122 122),(R (R Z7031 u47 47) u111 111),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z251,Z3835,Z251,Z251⟩,⟨(R u53 Z1027 53),Z5147,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z6286,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),(R (R Z7224 u47 47) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4228,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨Z1172,(R (R Z5514 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R (R Z6558 u47 47) u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z7439,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z653,Z4596,Z653,Z653⟩,⟨Z1369,(R (R Z5648 u32 32) u96 96),Z1369,Z1369⟩,⟨(R Z2321 u47 47),Z6783,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3359,Z7744,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3679,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z897,(R (R Z4924 u32 32) u96 96),Z897,Z897⟩,⟨(R u65 Z1698 65),Z6102,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2692 u60 60),Z7070,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z304,Z3883,Z304,Z304⟩,⟨Z1077,(R (R Z5240 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u117 Z1917 117),(R (R Z6340 u47 47) u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),(R (R Z7287 u47 47) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z538,(R (R Z4372 u32 32) u96 96),Z538,Z538⟩,⟨Z1211,Z5564,Z1211,Z1211⟩,⟨(R u106 Z2171 106),Z6646,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R (R Z7476 u47 47) u104 104) u111 111),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨Z669,Z4704,Z669,Z669⟩,⟨(R u90 Z1422 90),Z5723,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2358,Z6839,Z2358,Z2358⟩,⟨Z3425,(R Z7797 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z950,(R (R Z4990 u32 32) u96 96),Z950,Z950⟩,⟨Z1765,Z6174,Z1765,Z1765⟩,⟨(R u53 Z2726 53),Z7114,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4024 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1118,Z5294,Z1118,Z1118⟩,⟨(R Z1971 u104 104),Z6422,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2848 117),Z7334,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4444 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5600 u32 32) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2215 u47 47),(R (R Z6702 u47 47) u111 111),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3204,Z7597,Z3204,Z3204⟩⟩,⟨⟨Z719,(R (R (R Z4771 u32 32) u78 78) u96 96),Z719,Z719⟩,⟨Z1485,Z5821,Z1485,Z1485⟩,⟨(R u64 Z2466 64),(R (R Z6898 u47 47) u111 111),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,(R (R (R Z4834 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1566,(R Z6006 u104 104),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6978,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3791,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z990 4),(R (R Z5120 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),Z6250,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),Z7176,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4139 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1154,Z5474,Z1154,Z1154⟩,⟨Z2032,Z6518,Z2032,Z2032⟩,⟨(R u57 Z2917 57),(R Z7386 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z638,Z4491,Z638,Z638⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5632 u32 32) u96 96),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u124 Z2276 124),Z6764,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3317,(R (R Z7682 u47 47) u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z809 u96 96),(R Z4882 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1597,Z6062,Z1597,Z1597⟩,⟨Z2623,Z7049,Z2623,Z2623⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨(R u53 Z1043 53),Z5186,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),Z6306,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2783 117),(R (R Z7245 u47 47) u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z493,(R (R Z4320 u32 32) u96 96),Z493,Z493⟩,⟨Z1177,(R (R Z5519 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6588,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2951 57),(R Z7447 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z657,Z4616,Z657,Z657⟩,⟨Z1375,Z5656,Z1375,Z1375⟩,⟨Z2339,Z6789,Z2339,Z2339⟩,⟨Z3380,(R (R (R Z7756 u47 47) u104 104) u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3686,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u90 Z905 90),Z4972,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨Z2699,(R Z7076 u104 104),Z2699,Z2699⟩⟩,⟨⟨Z317,Z3889,Z317,Z317⟩,⟨Z1093,(R (R Z5246 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1937,Z6370,Z1937,Z1937⟩,⟨(R u53 Z2820 53),Z7296,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z544,(R (R Z4421 u32 32) u96 96),Z544,Z544⟩,⟨Z1221,Z5571,Z1221,Z1221⟩,⟨(R u106 Z2180 106),(R (R (R Z6661 u47 47) u104 104) u111 111),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7483 u47 47) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z674,Z4719,Z674,Z674⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5734,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2368,(R (R Z6845 u47 47) u111 111),Z2368,Z2368⟩,⟨Z3451,(R (R Z7809 u47 47) u111 111),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z961,Z5005,Z961,Z961⟩,⟨Z1782,Z6196,Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z7124,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4047 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1123,Z5306,Z1123,Z1123⟩,⟨Z1975,Z6430,Z1975,Z1975⟩,⟨Z2871,Z7339,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4449 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1277 121),(R (R Z5604 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z6725 u104 104),Z2230,Z2230⟩,⟨(R Z3208 u128 128),(R (R (R Z7620 u47 47) u104 104) u111 111),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4776 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1497,Z5843,Z1497,Z1497⟩,⟨(R u64 Z2470 64),(R Z6911 u104 104),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z779 u32 32),(R Z4841 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1570,Z6022,Z1570,Z1570⟩,⟨Z2576,Z6997,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z214 65),Z3803,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1006 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z6260,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2755 53),Z7190,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4156,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1158,Z5493,Z1158,Z1158⟩,⟨Z2038,Z6538,Z2038,Z2038⟩,⟨(R u57 Z2922 57),(R (R Z7420 u47 47) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z644,Z4528,Z644,Z644⟩,⟨Z1347,(R (R Z5637 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6770,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3337,Z7701,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z843 65),(R Z4888 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1601 u96 96),(R Z6078 u104 104),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2649,Z7057,Z2649,Z2649⟩⟩,⟨⟨(R Z279 u78 78),Z3875,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1059 117),Z5224,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),Z6316,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z7258,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z512,Z4344,Z512,Z512⟩,⟨Z1181,Z5528,Z1181,Z1181⟩,⟨(R u121 Z2125 121),(R Z6606 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R Z7455 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z661,Z4656,Z661,Z661⟩,⟨(R Z1390 u123 123),Z5685,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2346,Z6818,Z2346,Z2346⟩,⟨Z3388,(R (R Z7763 u47 47) u111 111),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3694,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z924,(R (R Z4980 u32 32) u96 96),Z924,Z924⟩,⟨(R u106 Z1740 106),Z6134,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u124 Z2706 124),Z7087,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z327,Z3970,Z327,Z327⟩,⟨Z1104,Z5260,Z1104,Z1104⟩,⟨Z1948,(R (R Z6390 u47 47) u111 111),Z1948,Z1948⟩,⟨(R u117 Z2834 117),Z7302,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4428 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1231,(R (R Z5587 u32 32) u96 96),Z1231,Z1231⟩,⟨(R (R u106 Z2187 106) u122 122),Z6674,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7518,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z706,(R (R (R Z4738 u32 32) u78 78) u96 96),Z706,Z706⟩,⟨Z1470,Z5794,Z1470,Z1470⟩,⟨(R u106 Z2380 106),(R Z6870 u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3464,(R (R Z7827 u47 47) u111 111),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3741,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z968,Z5041,Z968,Z968⟩,⟨Z1799,(R Z6210 u104 104),Z1799,Z1799⟩,⟨(R u117 Z2738 117),(R (R Z7134 u47 47) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4076,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1127,Z5424,Z1127,Z1127⟩,⟨Z1990,Z6466,Z1990,Z1990⟩,⟨(R u64 Z2877 64),Z7349,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4454 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u90 Z1316 90),(R (R Z5618 u32 32) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6733,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7639,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z736,(R (R (R Z4800 u32 32) u78 78) u96 96),Z736,Z736⟩,⟨Z1508,Z5927,Z1508,Z1508⟩,⟨(R u64 Z2474 64),Z6920,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30448 ok30448)
