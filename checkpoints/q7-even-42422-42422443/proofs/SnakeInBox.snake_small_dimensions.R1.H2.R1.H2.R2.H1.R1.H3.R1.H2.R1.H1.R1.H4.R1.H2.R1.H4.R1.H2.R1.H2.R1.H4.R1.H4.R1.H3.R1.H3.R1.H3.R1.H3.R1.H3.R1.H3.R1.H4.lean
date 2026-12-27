import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s21955 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506535) (lf 155653) (lf 155653)) (node (lf 3825541159) (lf 8412724198492798189612) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784583) (lf 8560009903114404757516) (lf 52232238784583) (lf 52232238784583)) (node (lf 811083) (lf 8191345279398627213400) (lf 811083) (lf 811083))) (node (node (lf 1006739467) (lf 837765197128482862) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 9298077849736501100602) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 8117288049742616723476) (lf 52232641372183) (lf 52232641372183)) (lf 974931)) (node (node (lf 1220629) (lf 138547391594580) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 1135030259721961556) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555767837) (lf 8117306067439661121562) (lf 53332555767837) (lf 53332555767837)) (lf 8523849825)) (node (node (lf 10805797007) (lf 1035930175722176540) (lf 10805797007) (lf 10805797007)) (node (lf 8486466157489704943750) (lf 1044959919260631078) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332287299617) (lf 936839987327336486) (lf 53332287299617) (lf 53332287299617)) (lf 3260721))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 9297996778346138517550) (lf 3959808043) (lf 3959808043)) (node (lf 8191291231262545068174) (lf 8191237151226128269324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056363)) (node (node (lf 112711552868493) (lf 100061195714565) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 8486484160886587736122) (lf 11879686313) (lf 11879686313)) (node (lf 8191327264458147414166) (lf 936830091722735636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8389566549)) (node (node (lf 2214797335) (lf 1035947767908483077) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 9372081014206750490710) (lf 16980091067) (lf 16980091067)) (node (lf 138553297944780) (lf 8117504225823265783834) (lf 138553297944780) (lf 138553297944780)) (lf 3244301)) (node (node (lf 1297054836503805968) (lf 123151745450012) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14027399365) (lf 1130525564877914172) (lf 14027399365) (lf 14027399365)) (node (lf 1013430876934635680) (lf 990888681219276848) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309887))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 9371954891426951331886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085573265) (lf 8117261024846317568014) (lf 123709085573265) (lf 123709085573265)) (lf 16980484301)) (node (node (lf 3288473615) (lf 1135009369000722437) (lf 3288473615) (lf 3288473615)) (node (lf 12685041829) (lf 1135019264605585484) (lf 12685041829) (lf 12685041829)) (node (lf 1794139) (lf 6125039690877872898070) (lf 1794139) (lf 1794139)) (lf 16577781975)) (node (node (lf 50031738724379) (lf 1144039658738401380) (lf 50031738724379) (lf 50031738724379)) (node (lf 1540256) (lf 1022424876948422668) (lf 1540256) (lf 1540256)) (node (lf 123710025195727) (lf 972865486348288032) (lf 123710025195727) (lf 123710025195727)) (lf 3277079)) (node (node (lf 8338730055520019054755) (lf 1135033558256893980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698537163) (lf 1130525566220091472) (lf 14698537163) (lf 14698537163)) (node (lf 1062977070778040516) (lf 936857579513495608) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3391829))) (node (node (node (lf 1187975) (lf 139646903238684) (lf 1187975) (lf 1187975)) (node (lf 130304812884109) (lf 1144014369366638646) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 8191345238716696985614) (lf 14698569875) (lf 14698569875)) (lf 16040911023)) (node (node (lf 14027071633) (lf 1144026464464650316) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 9298122896727891165262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 846759197478977558) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2072701)) (node (node (lf 33537051025421) (lf 918829986595848220) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026930679425286276) (lf 1130517866014703642) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9371954918371161194702) (lf 8560226086891635212320) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3309861)) (node (node (lf 88858040197222780681601030) (lf 8486340038001930223660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 7674512144379207122956) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870067985174806694) (lf 999906875724562494) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3441003) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 9298185928430976794668) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465414) (lf 8117315066942334484492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1958125)) (node (node (lf 10403029131) (lf 981880382318559237) (lf 10403029131) (lf 10403029131)) (node (lf 1071953480082866318) (lf 8486430117691059191866) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 103367511432038389123694614) (lf 747678906165018644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056439)) (node (node (lf 1237015) (lf 139647037456468) (lf 1237015) (lf 1237015)) (node (lf 1126003273486450858) (lf 1144040757645852756) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718556749) (lf 792718200973688858) (lf 68725718556749) (lf 68725718556749)) (lf 3162371)) (node (node (lf 14966595727) (lf 112155823800348) (lf 14966595727) (lf 14966595727)) (node (lf 5973286983) (lf 1022438073504071728) (lf 5973286983) (lf 5973286983)) (node (lf 123710025212121) (lf 936839987327385638) (lf 123710025212121) (lf 123710025212121)) (lf 3178809))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 8265069182209072152622) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092016033906830) (lf 8560226075896518934540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 893029)) (node (node (lf 1171471) (lf 1008906381149601846) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 9298167921729048674362) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 1044916484390240276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523800663)) (node (node (lf 3825410069) (lf 1144034161046044762) (lf 3825410069) (lf 3825410069)) (node (lf 16980091053) (lf 9298194960918998990938) (lf 16980091053) (lf 16980091053)) (node (lf 53332690034767) (lf 8560280126788628873242) (lf 53332690034767) (lf 53332690034767)) (lf 3211535)) (node (node (lf 1297089471455625232) (lf 1008923970718318620) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638077641) (lf 127558583386174) (lf 15638077641) (lf 15638077641)) (node (lf 1892579) (lf 8117504237917893689392) (lf 1892579) (lf 1892579)) (lf 3227975))) (node (node (node (lf 1368199) (lf 102263507337244) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 9372080992216517935150) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 941365585509941392) (lf 8191075022739054264334) (lf 941365585509941392) (lf 941365585509941392)) (lf 909415)) (node (node (lf 5435957261) (lf 1144016568860000314) (lf 5435957261) (lf 5435957261)) (node (lf 12617924772) (lf 9371909871923351961676) (lf 12617924772) (lf 12617924772)) (node (lf 104576584825608357357895706) (lf 8117306065240637866006) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16510681304)) (node (node (lf 14698111123) (lf 1144040757645852677) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 720657310883774484) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 882793492458749984) (lf 140202833862863) (lf 140202833862863)) (lf 3244315)) (node (node (lf 88255274378863047984037892) (lf 6862972516317008347180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 1130525567025397852) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 999920069864292408) (lf 1892455) (lf 1892455)) (lf 3408215))) (node (node (node (lf 1187973) (lf 837764097616855084) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 9298140897932261146678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995510293) (lf 675621311724306452) (lf 51132995510293) (lf 51132995510293)) (lf 1144045712428351662)) (node (node (lf 1812111379) (lf 1008919575289135182) (lf 1812111379) (lf 1812111379)) (node (lf 135252212596886) (lf 9371927887421373104206) (lf 135252212596886) (lf 135252212596886)) (node (lf 53332555817045) (lf 990874387568115734) (lf 53332555817045) (lf 53332555817045)) (lf 139105000063164)) (node (node (lf 33537319477269) (lf 981880382318559260) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687899719) (lf 137999447212064) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338141) (lf 8560280130087163756576) (lf 6510338141) (lf 6510338141)) (lf 3260711)) (node (node (lf 100617059377319) (lf 9371864818334892130348) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306155323533) (lf 8117243009348296425484) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257893) (lf 990906273405468734) (lf 15638257893) (lf 15638257893)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 9372080991117006307372) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 8560081960708442816524) (lf 114912858300559) (lf 114912858300559)) (lf 1941675)) (node (node (lf 11476787339) (lf 1135002772535476270) (lf 11476787339) (lf 11476787339)) (node (lf 3288719405) (lf 1135009369000935482) (lf 3288719405) (lf 3288719405)) (node (lf 122610110881991) (lf 8117360107336654782484) (lf 122610110881991) (lf 122610110881991)) (lf 2056419)) (node (node (lf 10256777044238889312262) (lf 1008923973335646294) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1126002723126591642) (lf 9371927891819419615318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890977997) (lf 990876586591322138) (lf 123709890977997) (lf 123709890977997)) (lf 3514795)) (node (node (lf 14966513807) (lf 1135019264605519900) (lf 14966513807) (lf 14966513807)) (node (lf 7047028805) (lf 124807723647032) (lf 7047028805) (lf 7047028805)) (node (lf 123710025179297) (lf 8117504232420335550502) (lf 123710025179297) (lf 123710025179297)) (lf 3309881))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 1144009971320127534) (lf 12550758563) (lf 12550758563)) (node (lf 6510223439) (lf 6124985643284297842702) (lf 6510223439) (lf 6510223439)) (lf 8389501029)) (node (node (lf 9961593105863934074886) (lf 1144014369366392837) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1532083) (lf 9371972912422530613306) (lf 1532083) (lf 1532083)) (node (lf 103971162662587912732344344) (lf 8117504222524730900500) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 7986667575)) (node (node (lf 10268893333) (lf 1135030260460388448) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705583) (lf 9371972933313251541088) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 747685503234785312) (lf 69825498701903) (lf 69825498701903)) (lf 3178773)) (node (node (lf 1843361) (lf 1135026961187029020) (lf 1843361) (lf 1843361)) (node (lf 6107537483) (lf 1022438074846249028) (lf 6107537483) (lf 6107537483)) (node (lf 57731139018789) (lf 8560289146082511536176) (lf 57731139018789) (lf 57731139018789)) (lf 3440973))) (node (node (node (lf 204805) (lf 119852807454725) (lf 204805) (lf 204805)) (node (lf 103915460059277) (lf 9371783759039157452854) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 8117360104038119899150) (lf 1728595) (lf 1728595)) (lf 8523735143)) (node (node (lf 9731956877) (lf 963882476215304197) (lf 9731956877) (lf 9731956877)) (node (lf 12617810068) (lf 9371954907919625748556) (lf 12617810068) (lf 12617810068)) (node (lf 122610379350219) (lf 8191102048734865047574) (lf 122610379350219) (lf 122610379350219)) (lf 1024123)) (node (node (lf 981886983751221386) (lf 1144052852743716988) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624729795) (lf 124804636540950) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612375) (lf 990879885126254624) (lf 140202699612375) (lf 140202699612375)) (lf 3490077)) (node (node (lf 15369281699) (lf 6863008545114027376684) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114947140) (lf 7305550241306580729868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407277777095) (lf 1044938474622795836) (lf 131407277777095) (lf 131407277777095)) (lf 3178841))) (node (node (node (lf 1253521) (lf 1026915279751708677) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 9371954895824997842998) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974708232082422267924) (lf 693635710233821204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7315726417)) (node (node (lf 12013707411) (lf 1144027563506122757) (lf 12013707411) (lf 12013707411)) (node (lf 171527639580696) (lf 9298194954321929224270) (lf 171527639580696) (lf 171527639580696)) (node (lf 51133398294605) (lf 8560226081394077073430) (lf 51133398294605) (lf 51133398294605)) (lf 8523604031)) (node (node (lf 51131384602653) (lf 1135002771930857500) (lf 51131384602653) (lf 51131384602653)) (node (lf 127007486189767) (lf 1130525562998865952) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332690018337) (lf 990882084149510180) (lf 53332690018337) (lf 53332690018337)) (lf 3440941)) (node (node (lf 6715398561535624495238) (lf 1144008871808499756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707854109071898132676) (lf 8117261023746805940236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241481) (lf 999920069864292414) (lf 15638241481) (lf 15638241481)) (lf 3424613)))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 9297978763947629002798) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945487) (lf 936825693676224524) (lf 122609573945487) (lf 122609573945487)) (lf 1958059)) (node (node (lf 42334217805837) (lf 1144009971790233646) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 8486466146488078221370) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415255) (lf 990873288056438804) (lf 135804250415255) (lf 135804250415255)) (lf 1859763)) (node (node (lf 14429905047) (lf 1144031961552699397) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 9371954913417183887446) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520908) (lf 999883785980330010) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227913)) (node (node (lf 122056529363086) (lf 1008919572671741980) (lf 122056529363086) (lf 122056529363086)) (node (lf 13490512069) (lf 124807186726972) (lf 13490512069) (lf 13490512069)) (node (lf 1013431976714764496) (lf 1044931877552980016) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473723))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 33538124898317) (lf 8265123225404600696878) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858317001) (lf 8117243010447808053262) (lf 114912858317001) (lf 114912858317001)) (lf 7315497005)) (node (node (lf 13892968591) (lf 981886979388424197) (lf 13892968591) (lf 13892968591)) (node (lf 12282388643) (lf 8265069198701746569292) (lf 12282388643) (lf 12282388643)) (node (lf 14564384921) (lf 8191345242015231868948) (lf 14564384921) (lf 14564384921)) (lf 2023607)) (node (node (lf 14563877013) (lf 1135032458745249797) (lf 14563877013) (lf 14563877013)) (node (lf 1432213954964668462) (lf 9298194966416557129828) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 69825364418639) (lf 792721499508572192) (lf 69825364418639) (lf 69825364418639)) (lf 3293461)) (node (node (lf 11208532131) (lf 1135030259721961500) (lf 11208532131) (lf 11208532131)) (node (lf 13893214411) (lf 1022438074980466758) (lf 13893214411) (lf 13893214411)) (node (lf 107598678058756990325784612) (lf 118753161887800) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440975))) (node (node (node (lf 598033) (lf 138546786828293) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 8265069186607118663734) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 972855590743687182) (lf 14698602707) (lf 14698602707)) (lf 8523735087)) (node (node (lf 10805715085) (lf 1135019264605519877) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 1135020364117213262) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066907) (lf 8560081966206000955414) (lf 122610245066907) (lf 122610245066907)) (lf 2072827)) (node (node (lf 51129505521691) (lf 1008900880973791260) (lf 51129505521691) (lf 51129505521691)) (node (lf 55531042086981) (lf 1130524462816133142) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579599) (lf 8191246169420499304480) (lf 140202699579599) (lf 140202699579599)) (lf 3178789)) (node (node (lf 8412490009117514285188) (lf 9371765739143089799212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114897932) (lf 5903624713299868942348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805189808295) (lf 8117540273311982485564) (lf 135805189808295) (lf 135805189808295)) (lf 3359067))) (node (node (node (lf 1646745) (lf 1035922481221517356) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 9372080996614564446262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232775721031) (lf 720657307998093332) (lf 52232775721031) (lf 52232775721031)) (lf 663601)) (node (node (lf 14161207443) (lf 119855693643860) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 1144031961552699476) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133398229021) (lf 720660606532976666) (lf 51133398229021) (lf 51133398229021)) (lf 140204511772894)) (node (node (lf 51131384569869) (lf 1135007169977434140) (lf 51131384569869) (lf 51131384569869)) (node (lf 7896134315035445444742) (lf 124805710282790) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510321753) (lf 8117360117232259432486) (lf 6510321753) (lf 6510321753)) (lf 3408175)) (node (node (lf 8486322024707295297670) (lf 9371909854331165917228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 720652910354235404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893003) (lf 8191327260602071187536) (lf 893003) (lf 893003)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3539303) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 9298167914032467279916) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 8117306059743079727116) (lf 44535523106831) (lf 44535523106831)) (node (lf 811051) (lf 8560289170271767347292) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 927837185984806917) (lf 1812045835) (lf 1812045835)) (node (lf 792729753094504590) (lf 9371864826031473524794) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 103367511432038939215151174) (lf 8191075026037589147668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 974899)) (node (node (lf 10182728842672787832836) (lf 138547525812308) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124557991190806554) (lf 1144037459110920276) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 6494001596149522546714) (lf 68725987057741) (lf 68725987057741)) (lf 1040481)) (node (node (lf 14966595739) (lf 1135009369000722460) (lf 14966595739) (lf 14966595739)) (node (lf 1646665) (lf 1022424879364341808) (lf 1646665) (lf 1646665)) (node (lf 6510288929) (lf 990883183661088806) (lf 6510288929) (lf 6510288929)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 3959775243) (lf 9371783754641110941742) (lf 3959775243) (lf 3959775243)) (node (lf 8781587041621250719886) (lf 8117459182130410602508) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1663147)) (node (node (lf 774698310208405636) (lf 100064618512438) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 9298140900131284402234) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571222) (lf 972858889278570516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852564565)) (node (node (lf 3825410071) (lf 1135026961187028997) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 9298167939321234718810) (lf 16980091067) (lf 16980091067)) (node (lf 138553499295948) (lf 8560226083593100328986) (lf 138553499295948) (lf 138553499295948)) (lf 3260685)) (node (node (lf 10625756950164750401552) (lf 138546787287068) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270277) (lf 124807723647038) (lf 14564270277) (lf 14564270277)) (node (lf 827491) (lf 999895880608235568) (lf 827491) (lf 827491)) (lf 3350935))) (node (node (node (lf 581639) (lf 3211649) (lf 581639) (lf 581639)) (node (lf 90673421184014633310388236) (lf 9371972905825460846638) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709085556881) (lf 6125039686479826386958) (lf 123709085556881) (lf 123709085556881)) (lf 16980484269)) (node (node (lf 5435957263) (lf 1135009369605242938) (lf 5435957263) (lf 5435957263)) (node (lf 12685041813) (lf 1144026463994544204) (lf 12685041813) (lf 12685041813)) (node (lf 52233044189211) (lf 720658407509721110) (lf 52233044189211) (lf 52233044189211)) (lf 16577781943)) (node (node (lf 10404368996933625331722) (lf 1135033558256893957) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12617908384) (lf 1022408384407977998) (lf 12617908384) (lf 12617908384)) (node (lf 140202833862875) (lf 990879885126205472) (lf 140202833862875) (lf 140202833862875)) (lf 3293463)) (node (node (lf 1351717) (lf 1144040757645852700) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 1044959922079203408) (lf 13893197963) (lf 13893197963)) (node (lf 1062977070778040484) (lf 999907975236206648) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424597))) (node (node (node (lf 1253511) (lf 139647037456412) (lf 1253511) (lf 1253511)) (node (lf 6936768500368374268044) (lf 8265105215404137693238) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 64327672078421) (lf 8560280120191559106574) (lf 64327672078421) (lf 64327672078421)) (lf 17114718415)) (node (node (lf 14027202705) (lf 113255335444485) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730988573316399126) (lf 9371909873022863589454) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224362949183415074970) (lf 8117414151631694954518) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 114852565098911132447113276)) (node (node (lf 51129237069837) (lf 927837185984806940) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026932878448541828) (lf 1130524463084568602) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1843297) (lf 8117540257918819696672) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 88859811084653856798556166) (lf 9297996777246626889772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 8117234002149041668108) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 936857579513495614) (lf 1908841) (lf 1908841)) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 9371972904725949218860) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644899552838074382) (lf 792710504392294412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1941731)) (node (node (lf 11476770955) (lf 1008901983103090734) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082833550) (lf 9298086856935755857978) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122610110882003) (lf 8117315071340380995604) (lf 122610110882003) (lf 122610110882003)) (lf 2023651)) (node (node (lf 10256632912558071889926) (lf 981902372551442437) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1126003273486450842) (lf 1144052852273938516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 51132995575837) (lf 7674638252865355120666) (lf 51132995575837) (lf 51132995575837)) (lf 3195139)) (node (node (lf 10403111055) (lf 963882476215304220) (lf 10403111055) (lf 10403111055)) (node (lf 7047028807) (lf 1130524464560963632) (lf 7047028807) (lf 7047028807)) (node (lf 123710025212113) (lf 972868784883220518) (lf 123710025212113) (lf 123710025212113)) (lf 3211577))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 9298086850338686091310) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 8191327223218675843084) (lf 1712209) (lf 1712209)) (lf 1024109)) (node (node (lf 9961448974183116652550) (lf 1135007169977434117) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959840803) (lf 9371954898024021098554) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 8191237155624174780436) (lf 1777753) (lf 1777753)) (lf 8523800631)) (node (node (lf 3825475609) (lf 1035951066443415557) (lf 3825475609) (lf 3825475609)) (node (lf 16980091053) (lf 9371981937213971415130) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701915) (lf 738678303980027936) (lf 69825498701915) (lf 69825498701915)) (lf 3244303)) (node (node (lf 1319065) (lf 1135024762163740700) (lf 1319065) (lf 1319065)) (node (lf 15638143177) (lf 1022425980218163268) (lf 15638143177) (lf 15638143177)) (node (lf 1859779) (lf 8191291214212866113584) (lf 1859779) (lf 1859779)) (lf 3260743))) (node (node (node (lf 1630343) (lf 112155286536197) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 8043618185729653817398) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 8117315068041846112270) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1040495)) (node (node (lf 3288604689) (lf 1144016568994218042) (lf 3288604689) (lf 3288604689)) (node (lf 12617924756) (lf 8265123241897275113548) (lf 12617924756) (lf 12617924756)) (node (lf 104576584816600607743361050) (lf 6936723451720333836310) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2015464)) (node (node (lf 12550627467) (lf 1144040758115811430) (lf 12550627467) (lf 12550627467)) (node (lf 4765294659) (lf 81370504740884) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 891800691847708704) (lf 15101321423) (lf 15101321423)) (lf 3277083)) (node (node (lf 10773348921001831055364) (lf 8412499018511429255212) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 5534662810227242549260) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118798918) (lf 1044956066809086008) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424599))) (node (node (node (lf 1253509) (lf 918828887084204037) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 9371927874227233570870) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632900) (lf 675621312126959636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 909417)) (node (node (lf 1812127763) (lf 1135020364117164037) (lf 1812127763) (lf 1812127763)) (node (lf 135252212498582) (lf 9298167932724164952142) (lf 135252212498582) (lf 135252212498582)) (node (lf 53332555817037) (lf 999881586957074454) (lf 53332555817037) (lf 53332555817037)) (lf 139104999932092)) (node (node (lf 51129505521685) (lf 1008901980485435420) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687948871) (lf 1022424878290599968) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690051105) (lf 8117360116132747804708) (lf 53332690051105) (lf 53332690051105)) (lf 3309863)) (node (node (lf 100617059360931) (lf 8412643133699505373228) (lf 100617059360931) (lf 100617059360931)) (node (lf 130306960629957) (lf 5903651734897633214476) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108608659657) (lf 999913472794427454) (lf 128108608659657) (lf 128108608659657)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 7527091332868290822190) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945543) (lf 990868890009927692) (lf 122609573945543) (lf 122609573945543)) (lf 1958115)) (node (node (lf 7453250302387237781643) (lf 1135002771930857479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288702993) (lf 1144016568389894202) (lf 3288702993) (lf 3288702993)) (node (lf 135804653084887) (lf 8191147083631627206676) (lf 135804653084887) (lf 135804653084887)) (lf 2056403)) (node (node (lf 12282175639) (lf 1135024762163740677) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 8412724221582542372950) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 8117414153830718210074) (lf 139103322218715) (lf 139103322218715)) (lf 3547567)) (node (node (lf 87971266216078) (lf 1144026463994478620) (lf 87971266216078) (lf 87971266216078)) (node (lf 5973352521) (lf 138002668585016) (lf 5973352521) (lf 5973352521)) (node (lf 123709890961617) (lf 8191345251910836518950) (lf 123709890961617) (lf 123709890961617)) (lf 3359035))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 8043744282121173909550) (lf 12550758539) (lf 12550758539)) (node (lf 5436465169) (lf 666610814337318926) (lf 5436465169) (lf 5436465169)) (lf 7315693645)) (node (node (lf 13892722831) (lf 1144014369836744758) (lf 13892722831) (lf 13892722831)) (node (lf 1466531) (lf 9298194943326812946490) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438467608) (lf 8191291198819703324692) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089207)) (node (node (lf 10805780631) (lf 1144037459580928096) (lf 10805780631) (lf 10805780631)) (node (lf 69823216672815) (lf 9298194964217533874272) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 7969741125347505913888) (lf 52232909938767) (lf 52232909938767)) (lf 3195157)) (node (node (lf 15100813457) (lf 1144034160575987740) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 1022439174357893188) (lf 6107553867) (lf 6107553867)) (node (lf 107598678076773038304280644) (lf 103358254252088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457357))) (node (node (node (lf 335877) (lf 123154362794012) (lf 335877) (lf 335877)) (node (lf 103915728511141) (lf 9298077847537477845046) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 8191147080333092323342) (lf 5839167571) (lf 5839167571)) (lf 7449927759)) (node (node (lf 10805715087) (lf 981896874993221637) (lf 10805715087) (lf 10805715087)) (node (lf 1499191) (lf 9298194953222417596492) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 792716001950433302) (lf 122610379350171) (lf 122610379350171)) (lf 1040507)) (node (node (lf 18143888236565) (lf 1144052852877934716) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 1022424877619511318) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 999887084515213344) (lf 14967070935) (lf 14967070935)) (lf 3178785)) (node (node (lf 11611218085) (lf 8264961094718503436332) (lf 11611218085) (lf 11611218085)) (node (lf 100344237589254090412032012) (lf 7969633027961332547596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 135805324288199) (lf 8117459208518689669180) (lf 135805324288199) (lf 135805324288199)) (lf 3227993))) (node (node (node (lf 1384593) (lf 1026915281966759980) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 9371972910223507357750) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726246480931749908) (lf 6936669407425293664276) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 860241)) (node (node (lf 14161191059) (lf 1144027563976278094) (lf 14161191059) (lf 14161191059)) (node (lf 1405154423445192728) (lf 9371981930616901648462) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 68725718605909) (lf 8117540252421261557782) (lf 68725718605909) (lf 68725718605909)) (lf 115457101795695841518534718)) (node (node (lf 33537050976269) (lf 1144009971319816220) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151171) (lf 1022413883442593828) (lf 118211393151171) (lf 118211393151171)) (node (lf 6510338129) (lf 8117504231320823922724) (lf 6510338129) (lf 6510338129)) (lf 3457325)) (node (node (lf 8486285992611741450374) (lf 8265105209906579554348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8117504253868195217548) (lf 8191048000041778364428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638241449) (lf 1044956066809086014) (lf 15638241449) (lf 15638241449)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9371765740242601426990) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 990868890009976844) (lf 131405666967695) (lf 131405666967695)) (lf 1859787)) (node (node (lf 80999653353768227677749252) (lf 1144009971924451374) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524526737) (lf 9298122885732774887482) (lf 97318524526737) (lf 97318524526737)) (node (lf 118211661586583) (lf 999880487445397524) (lf 118211661586583) (lf 118211661586583)) (lf 1728691)) (node (node (lf 7896026202252887867526) (lf 1144031962157006934) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570745373) (lf 9298185951520720978006) (lf 68723570745373) (lf 68723570745373)) (node (lf 123160135155916) (lf 8117450182627737239578) (lf 123160135155916) (lf 123160135155916)) (lf 3260681)) (node (node (lf 122056529330318) (lf 1135020364117164060) (lf 122056529330318) (lf 122056529330318)) (node (lf 14027399367) (lf 1022424880169648188) (lf 14027399367) (lf 14027399367)) (node (lf 1013431976714764448) (lf 7231970450385677025328) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506491))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 9298140893534214635566) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 6125012664882062114830) (lf 123709085573325) (lf 123709085573325)) (lf 16980484325)) (node (node (lf 7600842263877932630150) (lf 1008908580172857402) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 9371873843126332932172) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 8560280123490093989908) (lf 15101272265) (lf 15101272265)) (lf 17114783975)) (node (node (lf 14563942553) (lf 1135032459349426276) (lf 14563942553) (lf 14563942553)) (node (lf 12685025441) (lf 9371981942711529554020) (lf 12685025441) (lf 12685025441)) (node (lf 12913153249393756520526) (lf 7674638256163890004000) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3162391)) (node (node (lf 11476967587) (lf 1144037459110920220) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 1130522267685158992) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076771388835266596) (lf 120952453578808) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457359))) (node (node (node (lf 598041) (lf 138547391594524) (lf 598041) (lf 598041)) (node (lf 130304812916909) (lf 9298086854736732602422) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134467) (lf 990869989521604622) (lf 14430134467) (lf 14430134467)) (lf 7449731119)) (node (node (lf 11879456909) (lf 1135019265209892940) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 1144027563506171982) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 846759197344727062) (lf 122610245001371) (lf 122610245001371)) (lf 2089211)) (node (node (lf 15944730714125) (lf 1135001672419213340) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 1130491477735243802) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 7969930276531855818784) (lf 14967038159) (lf 14967038159)) (lf 3195173)) (node (node (lf 1368103) (lf 7600896322462261133356) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 666609714423037964) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394310) (lf 8191345264005464424508) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391835))) (node (node (node (lf 1646761) (lf 1135001672419213317) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 7600977394952135344186) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775720983) (lf 6936696429023057936404) (lf 52232775720983) (lf 52232775720983)) (lf 13577299093589848621104)) (node (node (lf 12013756563) (lf 125351037140997) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 1008926169741606996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 6936696432321592819738) (lf 68725718605853) (lf 68725718605853)) (lf 140204511707358)) (node (node (lf 85837127663781805736280076) (lf 1144014369366392860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 1022420480646676518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510321745) (lf 8191147093527231856678) (lf 6510321745) (lf 6510321745)) (lf 3440943)) (node (node (lf 1384489) (lf 8265123224305089069100) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 7674566187574735667212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 892971) (lf 8191345275000580702288) (lf 892971) (lf 892971)) (lf 3408231))))) (node (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 9371954890327439704108) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784527) (lf 6494001588452941152268) (lf 52232238784527) (lf 52232238784527)) (lf 614443)) (node (node (lf 1812062219) (lf 95663149137925) (lf 1812062219) (lf 1812062219)) (node (lf 1071953480082866342) (lf 8043708259921224646714) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 103367511432038939215151126) (lf 8560009907512451268628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 679987)) (node (node (lf 10182981046451145187332) (lf 139646433132549) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103916399648923) (lf 1144039658134208596) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555702301) (lf 747682204699901978) (lf 53332555702301) (lf 53332555702301)) (lf 1024097)) (node (node (lf 10805764239) (lf 1144016568389681180) (lf 10805764239) (lf 10805764239)) (node (lf 4899528773) (lf 1022431476434206768) (lf 4899528773) (lf 4899528773)) (node (lf 6510223393) (lf 1044926379994841126) (lf 6510223393) (lf 6510223393)) (lf 3408183))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 9298077843139431333934) (lf 11745468587) (lf 11745468587)) (node (lf 8781650092566125297806) (lf 8191246158425383026700) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9224444023323630321834)) (node (node (lf 918813498284261508) (lf 963870381587218437) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 797232803100295312) (lf 9371927876426256826426) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076770979996205891734) (lf 990873288056487956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023543)) (node (node (lf 5972893719) (lf 1135026961791287386) (lf 5972893719) (lf 5972893719)) (node (lf 1548461) (lf 9371954915616207143002) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 8117540254620284813338) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 1297089471455658008) (lf 139646433132572) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15638012101) (lf 138002668585022) (lf 15638012101) (lf 15638012101)) (node (lf 843875) (lf 8117450194722365145136) (lf 843875) (lf 843875)) (lf 3547567))) (node (node (node (lf 1171591) (lf 138547525812229) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 9298194936729743179822) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1008921229322191048) (lf 720654009865863182) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 15906480301)) (node (node (lf 2214731789) (lf 1135009369739460666) (lf 2214731789) (lf 2214731789)) (node (lf 12013838485) (lf 8265105227498765598796) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357961290) (lf 720658407912374294) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16577650871)) (node (node (lf 10404369013426299748362) (lf 1135033558861054054) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1441952) (lf 1022424877082640398) (lf 1441952) (lf 1441952)) (node (lf 15101321435) (lf 999887084515164192) (lf 15101321435) (lf 15101321435)) (lf 3326231)) (node (node (lf 55528357437477) (lf 1144052852273938460) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698504387) (lf 999920070199853148) (lf 14698504387) (lf 14698504387)) (node (lf 1044961022799544484) (lf 990906273405468728) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473749))) (node (node (node (lf 1384583) (lf 783720902088310828) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486564) (lf 9298122883533751631926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133264076821) (lf 5903633724897170210836) (lf 51133264076821) (lf 51133264076821)) (lf 17114718383)) (node (node (lf 1204243) (lf 113258623828046) (lf 1204243) (lf 1204243)) (node (lf 100617260679318) (lf 8265123242996786741326) (lf 100617260679318) (lf 100617260679318)) (node (lf 9224371956382669815962) (lf 936831191234363414) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139104127525053)) (node (node (lf 51131384569883) (lf 95663149137948) (lf 51131384569883) (lf 51131384569883)) (node (lf 1026932878649892996) (lf 1130506871300915232) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690051161) (lf 8191327234213792120864) (lf 53332690051161) (lf 53332690051161)) (lf 3211559)) (node (node (lf 88859811120682653817520134) (lf 9371783753541599313964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960662733) (lf 8191020978444014092300) (lf 130306960662733) (lf 130306960662733)) (node (lf 7047274597) (lf 990900775847247934) (lf 7047274597) (lf 7047274597)) (lf 3277151)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 9298194935630231552044) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300615) (lf 7674638245168773726220) (lf 114912858300615) (lf 114912858300615)) (lf 2056429)) (node (node (lf 13624254603) (lf 1026916381478387758) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 9371873833230728282170) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748167) (lf 792714902438805524) (lf 119311441748167) (lf 119311441748167)) (lf 2023635)) (node (node (lf 10256777027746147745798) (lf 981902375571374166) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126003273486385306) (lf 8265123247394833252438) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725718556701) (lf 8117360110635189665818) (lf 68725718556701) (lf 68725718556701)) (lf 3416479)) (node (node (lf 14966546583) (lf 981896874993221660) (lf 14966546583) (lf 14966546583)) (node (lf 5436416069) (lf 1044959919931719728) (lf 5436416069) (lf 5436416069)) (node (lf 123710025212065) (lf 990883183661137958) (lf 123710025212065) (lf 123710025212065)) (lf 3227961))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 9371873826633658515502) (lf 12550791339) (lf 12550791339)) (node (lf 5436465229) (lf 8191345237617185357836) (lf 5436465229) (lf 5436465229)) (lf 893005)) (node (node (lf 9961593089371192508422) (lf 1135007170581987382) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959840787) (lf 8486529196882861523002) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348821) (lf 8117459186528457113620) (lf 53332287348821) (lf 53332287348821)) (lf 7986798679)) (node (node (lf 5972959257) (lf 1035951068658057312) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148527) (lf 9372081016405773746266) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001999) (lf 8117306070738196004896) (lf 53332690001999) (lf 53332690001999)) (lf 3260687)) (node (node (lf 15100813465) (lf 1144031961552699420) (lf 15100813465) (lf 15100813465)) (node (lf 8560262142083443769540) (lf 1022431477776384068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859747) (lf 8191345257408394657840) (lf 1859747) (lf 1859747)) (lf 3293511))) (node (node (node (lf 598023) (lf 5637373957) (lf 598023) (lf 598023)) (node (lf 103915728511147) (lf 8264979114614571089974) (lf 103915728511147) (lf 103915728511147)) (node (lf 1008921229322158224) (lf 8191102044336818536462) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 909391)) (node (node (lf 5436088337) (lf 112155823800325) (lf 5436088337) (lf 5436088337)) (node (lf 11946721428) (lf 9298140910026889052236) (lf 11946721428) (lf 11946721428)) (node (lf 104576584825607806998102042) (lf 7674593214670058078230) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2015448)) (node (node (lf 14698111115) (lf 1144040758250029158) (lf 14698111115) (lf 14698111115)) (node (lf 13356277955) (lf 1022424877485293588) (lf 13356277955) (lf 13356277955)) (node (lf 17114603743) (lf 936836688792502304) (lf 17114603743) (lf 17114603743)) (lf 3375389)) (node (node (lf 11342749859) (lf 9297942734051098345516) (lf 11342749859) (lf 11342749859)) (node (lf 51132727140365) (lf 6124958620587021942796) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563847118798886) (lf 936852081955291196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473751))) (node (node (node (lf 1384581) (lf 94563637493765) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 8486511180285328752694) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 8117243013746342936596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 909393)) (node (node (lf 10134659219) (lf 1135020364721520718) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 9371954909019137376334) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057755) (lf 8117450180428713984022) (lf 68725987057755) (lf 68725987057755)) (lf 1139548160517701820)) (node (node (lf 33537319477261) (lf 1026916379263352860) (lf 33537319477261) (lf 33537319477261)) (node (lf 98530627489893313900199942) (lf 1130517866417356832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018385) (lf 990882084149461028) (lf 53332690018385) (lf 53332690018385)) (lf 3375405)) (node (node (lf 127005338427555) (lf 9298086849239174463532) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793800333) (lf 693631312187310092) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257865) (lf 990910671452045374) (lf 15638257865) (lf 15638257865)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 8043600166933097791534) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967751) (lf 999876089398886412) (lf 131405666967751) (lf 131405666967751)) (lf 2056431)) (node (node (lf 1155085) (lf 1135002772669693998) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 8043744288718243676218) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 8560081965106489327636) (lf 122610110881943) (lf 122610110881943)) (lf 2056371)) (node (node (lf 12282159251) (lf 1135024762768031830) (lf 12282159251) (lf 12282159251)) (node (lf 33539064438813) (lf 8486511197877514797142) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766861) (lf 972862187813453850) (lf 139103053766861) (lf 139103053766861)) (lf 3383707)) (node (node (lf 999887088542466190) (lf 963883575726948380) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047094345) (lf 138003473989688) (lf 7047094345) (lf 7047094345)) (node (lf 123709890961569) (lf 96761184452656) (lf 123709890961569) (lf 123709890961569)) (lf 3391803))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 9298122879135705120814) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 8117234003248553295886) (lf 6510223437) (lf 6510223437)) (lf 7315693613)) (node (node (lf 113811198713999) (lf 1144014369366392839) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466515) (lf 9371981919621785370682) (lf 1466515) (lf 1466515)) (node (lf 15101272279) (lf 8560226080294565445652) (lf 15101272279) (lf 15101272279)) (lf 2023655)) (node (node (lf 14563877015) (lf 1144037459715145824) (lf 14563877015) (lf 14563877015)) (node (lf 1432179320012849198) (lf 9371981940512506298464) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 69825364451415) (lf 8117315077937450762272) (lf 69825364451415) (lf 69825364451415)) (lf 3227925)) (node (node (lf 1335331) (lf 1026943867054456860) (lf 1335331) (lf 1335331)) (node (lf 6107521091) (lf 1044959921273897028) (lf 6107521091) (lf 6107521091)) (node (lf 107598678076773038304280612) (lf 990895278289027128) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490125))) (node (node (node (lf 598021) (lf 125351036682245) (lf 598021) (lf 598021)) (node (lf 97318390243469) (lf 9371864823832450269238) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 990869989521555470) (lf 6107603027) (lf 6107603027)) (lf 7449927727)) (node (node (lf 11879456911) (lf 1026932871938015237) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 9371981929517390020684) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733439131) (lf 7674638250666331865110) (lf 121510733439131) (lf 121510733439131)) (lf 1007707)) (node (node (lf 18143888236557) (lf 783720896249823260) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 1022425977131155478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070927) (lf 1044923081460006944) (lf 14967070927) (lf 14967070927)) (lf 3211553)) (node (node (lf 15369314469) (lf 8412535047308448284716) (lf 15369314469) (lf 15369314469)) (node (lf 100344827939109294114947084) (lf 8117206980551277395980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805324288167) (lf 8191246184813662093372) (lf 135805324288167) (lf 135805324288167)) (lf 3277145))) (node (node (node (lf 1646737) (lf 1026915282100977708) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 9298194941127789690934) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400518164) (lf 8117261028144852451348) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 860209)) (node (node (lf 10403111059) (lf 117653516222469) (lf 10403111059) (lf 10403111059)) (node (lf 171527639466008) (lf 9372081009808703979598) (lf 171527639466008) (lf 171527639466008)) (node (lf 51133398294557) (lf 8191345243114743496726) (lf 51133398294557) (lf 51133398294557)) (lf 1148555360443678942)) (node (node (lf 51129237020685) (lf 837769590141796380) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486173379) (lf 1022424878559035428) (lf 127007486173379) (lf 127007486173379)) (node (lf 53332689952801) (lf 792724797640802342) (lf 53332689952801) (lf 53332689952801)) (lf 3506477)) (node (node (lf 8486322021408760414342) (lf 8412679162496524402732) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707800064226900869260) (lf 720652909951582220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1049465172316979368) (lf 8191345268403510935620) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506533)))) (node (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 8043618181331607306286) (lf 3154485291) (lf 3154485291)) (node (lf 131405532684431) (lf 999876089398935564) (lf 131405532684431) (lf 131405532684431)) (lf 1859755)) (node (node (lf 81000833945388945089052676) (lf 837769595174993974) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 9371909862027747311674) (lf 11879702697) (lf 11879702697)) (node (lf 122609976533143) (lf 8117414150532183326740) (lf 122609976533143) (lf 122609976533143)) (lf 1126035161941164210)) (node (node (lf 1253401) (lf 1008926172358901850) (lf 1253401) (lf 1253401)) (node (lf 1548475) (lf 9298194958719975735382) (lf 1548475) (lf 1548475)) (node (lf 138553499295962) (lf 8117459189826991996954) (lf 138553499295962) (lf 138553499295962)) (lf 3293449)) (node (node (lf 122056126677134) (lf 1144027563506122780) (lf 122056126677134) (lf 122056126677134)) (node (lf 14564270279) (lf 1130517868296405052) (lf 14564270279) (lf 14564270279)) (node (lf 1013431976714698912) (lf 936845484885524528) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522875))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 33538124849165) (lf 9371927869829187059758) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858316945) (lf 6493947546356924235790) (lf 114912858316945) (lf 114912858316945)) (lf 15906676941)) (node (node (lf 1140973581) (lf 1026922976333217797) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 981896874993287244) (lf 12550824099) (lf 12550824099)) (node (lf 15101272217) (lf 8560289130689348747284) (lf 15101272217) (lf 15101272217)) (lf 17114783959)) (node (node (lf 1269787) (lf 1144039658134208517) (lf 1269787) (lf 1269787)) (node (lf 12617908384) (lf 9372081021903331885156) (lf 12617908384) (lf 12617908384)) (node (lf 12913288357932668993614) (lf 8560081971703559094304) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3211543)) (node (node (lf 12013838499) (lf 1135032458745249820) (lf 12013838499) (lf 12013838499)) (node (lf 13758980235) (lf 1022438075651555408) (lf 13758980235) (lf 13758980235)) (node (lf 130307766132933) (lf 122052099424312) (lf 130307766132933) (lf 130307766132933)) (lf 3342673))) (node (node (node (lf 598057) (lf 138547525812252) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 9371873831031705026614) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 999877188910563342) (lf 14430134419) (lf 14430134419)) (lf 17114718439)) (node (node (lf 14026940557) (lf 1135019265344110668) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 8043744299713359953998) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 936831191234314262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056411)) (node (node (lf 33537051025429) (lf 1144008871808172060) (lf 33537051025429) (lf 33537051025429)) (node (lf 918844288368394372) (lf 1130506870898262042) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114587351) (lf 8117504229121800667168) (lf 17114587351) (lf 17114587351)) (lf 3227941)) (node (node (lf 30239724216359) (lf 8264979109117012951084) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 6936642381429482881036) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394278) (lf 8560280145480326545468) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440987))) (node (node (node (lf 7379454317793767374980) (lf 1135001673023848492) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 8265060181606887161914) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 720657308400746516) (lf 48934106488855) (lf 48934106488855)) (lf 958547)) (node (node (lf 14161240211) (lf 126450682986501) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 1135026961187029076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767885) (lf 8117288053041151606810) (lf 53332555767885) (lf 53332555767885)) (lf 1148555360443678942)) (node (node (lf 85837127663780156267462668) (lf 1008908577555300380) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 124805710331942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510321697) (lf 8560081975002093977638) (lf 6510321697) (lf 6510321697)) (lf 3457327)) (node (node (lf 2751782949) (lf 8412697176895033917484) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 8117288045344570212364) (lf 1695823) (lf 1695823)) (node (lf 909387) (lf 8560280156475442823248) (lf 909387) (lf 909387)) (lf 3424615))))) (node (node (node (node (node (lf 155659) (lf 3391851) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 8486529189186280128556) (lf 3825541157) (lf 3825541157)) (node (lf 52232104501263) (lf 747674508118507532) (lf 52232104501263) (lf 52232104501263)) (lf 109412288176133264657432618)) (node (node (lf 9597722763) (lf 963865983540641797) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 8265069188806141919290) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511405016791359471638) (lf 747678905762365460) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 111830139851395718072385586)) (node (node (lf 83572884127876) (lf 139646903238740) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 1135033558256894036) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 8117315074638915878938) (lf 68725987057693) (lf 68725987057693)) (lf 211114689265760)) (node (node (lf 14966595735) (lf 927853678659469340) (lf 14966595735) (lf 14966595735)) (node (lf 5436416071) (lf 1130517867491098672) (lf 5436416071) (lf 5436416071)) (node (lf 106389051217826615441096736) (lf 846767993571999782) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3424567))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 9371864819434403758126) (lf 11611234467) (lf 11611234467)) (node (lf 8781650092566125265038) (lf 8117504218126684389388) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1941613)) (node (node (lf 918828891648401540) (lf 981884780365135877) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 8486511182484352008250) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 999880487445446676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800679)) (node (node (lf 2214797333) (lf 1144034160575987717) (lf 2214797333) (lf 2214797333)) (node (lf 2072765) (lf 9298185953719744233562) (lf 2072765) (lf 2072765)) (node (lf 53332690034775) (lf 8191345245313766752282) (lf 53332690034775) (lf 53332690034775)) (lf 3162383)) (node (node (lf 1297089471455658000) (lf 981902372551442460) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14564335817) (lf 138003473989694) (lf 14564335817) (lf 14564335817)) (node (lf 1876195) (lf 8117459201921619902512) (lf 1876195) (lf 1876195)) (lf 3162439))) (node (node (node (lf 1237127) (lf 139647037456389) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 9371981913024715604014) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8265082710607389065360) (lf 8117288046444081840142) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1957999)) (node (node (lf 3288473613) (lf 1144016568389681157) (lf 3288473613) (lf 3288473613)) (node (lf 12684927125) (lf 9298122895628379537484) (lf 12684927125) (lf 12684927125)) (node (lf 104576584825608357357961242) (lf 8117288050842128351254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16577798361)) (node (node (lf 12550627475) (lf 1135033558995271782) (lf 12550627475) (lf 12550627475)) (node (lf 12617908384) (lf 1130517865209397262) (lf 12617908384) (lf 12617908384)) (node (lf 15101321431) (lf 8117414157129253093408) (lf 15101321431) (lf 15101321431)) (lf 3195163)) (node (node (lf 10773096719422698307588) (lf 6715398563727063498796) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698504331) (lf 1022439175968505948) (lf 14698504331) (lf 14698504331)) (node (lf 1062975421309026468) (lf 990910671452045368) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490133))) (node (node (node (lf 1646727) (lf 819749699107340332) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 9371909859828724056118) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 6124994653782087483412) (lf 48933972254741) (lf 48933972254741)) (lf 16040714415)) (node (node (lf 1543675923) (lf 963883575726948357) (lf 1543675923) (lf 1543675923)) (node (lf 135252212596902) (lf 9298140911126400680014) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810525) (lf 972859988790198294) (lf 1810525) (lf 1810525)) (lf 139105000063196)) (node (node (lf 18143888187405) (lf 963865983540641820) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 124805307678752) (lf 1630279) (lf 1630279)) (node (lf 53332690051153) (lf 8191345248612301635616) (lf 53332690051153) (lf 53332690051153)) (lf 3227943)) (node (node (lf 127004935774371) (lf 8412634126500250615852) (lf 127004935774371) (lf 127004935774371)) (node (lf 121510062301325) (lf 8559955859918876213260) (lf 121510062301325) (lf 121510062301325)) (node (lf 7047274537) (lf 999907975236206654) (lf 7047274537) (lf 7047274537)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9371981911925203976236) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945547) (lf 8117360102938608271372) (lf 122609573945547) (lf 122609573945547)) (lf 1941707)) (node (node (lf 10403045515) (lf 1135002771930857477) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1035930175722389562) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 7674638249566820237332) (lf 119311441748119) (lf 119311441748119)) (lf 2023603)) (node (node (lf 84023517546404981246148614) (lf 1008923970718318597) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224218816401005428890) (lf 9298140915524447191126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718491165) (lf 8560081968405024210970) (lf 68725718491165) (lf 68725718491165)) (lf 3449251)) (node (node (lf 14966546575) (lf 1008918473160097820) (lf 14966546575) (lf 14966546575)) (node (lf 5973286981) (lf 124807186710584) (lf 5973286981) (lf 5973286981)) (node (lf 123710025179345) (lf 999890383050096678) (lf 123710025179345) (lf 123710025179345)) (lf 3277113))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 981880382318870574) (lf 11745452171) (lf 11745452171)) (node (lf 5436465225) (lf 8560280119092047478796) (lf 5436465225) (lf 5436465225)) (lf 892973)) (node (node (lf 81605370723237347941498886) (lf 1135007170716205110) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1499315) (lf 9298185936127558189114) (lf 1499315) (lf 1499315)) (node (lf 53332287348809) (lf 8191246162823429537812) (lf 53332287348809) (lf 53332287348809)) (lf 7986798647)) (node (node (lf 5973155865) (lf 1135030260326170720) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705591) (lf 9298185957018279116896) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 747685502832132128) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 1319057) (lf 1008926169741606940) (lf 1319057) (lf 1319057)) (node (lf 5302231115) (lf 1022435875822960708) (lf 5302231115) (lf 5302231115)) (node (lf 1876069) (lf 8560280138883256778800) (lf 1876069) (lf 1876069)) (lf 3375437))) (node (node (node (lf 139269) (lf 117653515763717) (lf 139269) (lf 139269)) (node (lf 95119232770189) (lf 9297996782744185028662) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229187940496) (lf 7674638246268285353998) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 909359)) (node (node (lf 5436219409) (lf 112159112200268) (lf 5436219409) (lf 5436219409)) (node (lf 103366039732372) (lf 9298167931624653324364) (lf 103366039732372) (lf 103366039732372)) (node (lf 122610379350227) (lf 8117315072439892623382) (lf 122610379350227) (lf 122610379350227)) (lf 1900760)) (node (node (lf 14698373275) (lf 1144052852273938437) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 1022408384944848918) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 972865486348337184) (lf 122610245099727) (lf 122610245099727)) (lf 3440925)) (node (node (lf 11611185315) (lf 9371729710346070769708) (lf 11611185315) (lf 11611185315)) (node (lf 51132458639373) (lf 639588117061419020) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563297027211302) (lf 990895278289043516) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490135))) (node (node (node (lf 1646725) (lf 981879282806915077) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 9298167919530025418806) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726248130400632852) (lf 5903651739295679725588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 893033)) (node (node (lf 10403094675) (lf 1135020364855738446) (lf 10403094675) (lf 10403094675)) (node (lf 1405154423445192728) (lf 9298185947122674466894) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332555816989) (lf 8117504223624242528278) (lf 53332555816989) (lf 53332555816989)) (lf 2089087)) (node (node (lf 51129505521677) (lf 1035923578652311580) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768159698950) (lf 1130524463487221792) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510338137) (lf 936838887815757860) (lf 6510338137) (lf 6510338137)) (lf 3391789)) (node (node (lf 127005875364007) (lf 1026915279752036396) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629901) (lf 6936669403027247153164) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257833) (lf 999917870841004094) (lf 15638257833) (lf 15638257833)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 8264961095818015064110) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 8117414146134136815628) (lf 114912858267791) (lf 114912858267791)) (lf 1958091)) (node (node (lf 24740957921293) (lf 1144009971319816197) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524526761) (lf 8265105217603160948794) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 81368021663764) (lf 119311441649815) (lf 119311441649815)) (lf 1859795)) (node (node (lf 14429642899) (lf 1135024762902249558) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 9298167937122211463254) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 990876586591371290) (lf 139103322218701) (lf 139103322218701)) (lf 3211529)) (node (node (lf 122056529363094) (lf 981897974504865820) (lf 122056529363094) (lf 122056529363094)) (node (lf 7047159881) (lf 127558583386168) (lf 7047159881) (lf 7047159881)) (node (lf 123709622460577) (lf 990888681219227696) (lf 123709622460577) (lf 123709622460577)) (lf 3440955))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 33538124898341) (lf 9371909855430677545006) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553310987325458780586000) (lf 7305586271203111387150) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8389500973)) (node (node (lf 13892706443) (lf 918836587491065914) (lf 13892706443) (lf 13892706443)) (node (lf 12550856883) (lf 9372080998813587701818) (lf 12550856883) (lf 12550856883)) (node (lf 14564384969) (lf 8191327227616722354196) (lf 14564384969) (lf 14564384969)) (lf 2023639)) (node (node (lf 10805780629) (lf 1035953265466703877) (lf 10805780629) (lf 10805780629)) (node (lf 1432213954964701238) (lf 9372081019704308629600) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 69825364451407) (lf 8191102054232423186464) (lf 69825364451407) (lf 69825364451407)) (lf 3277077)) (node (node (lf 2617548835) (lf 1035951066443415580) (lf 2617548835) (lf 2617548835)) (node (lf 6107521035) (lf 1130517868967493702) (lf 6107521035) (lf 6107521035)) (node (lf 107598382910851810972958756) (lf 114354578505784) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3408207))) (node (node (node (lf 204817) (lf 126450682527749) (lf 204817) (lf 204817)) (node (lf 130304007577765) (lf 8043708257722201391158) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 936826793187852302) (lf 6107619411) (lf 6107619411)) (lf 8523735119)) (node (node (lf 14026940559) (lf 1035940071326973957) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 9372081008709192351820) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733373595) (lf 8117360108436166410262) (lf 121510733373595) (lf 121510733373595)) (lf 1007675)) (node (node (lf 33537319477275) (lf 927836086473162780) (lf 33537319477275) (lf 33537319477275)) (node (lf 1613893) (lf 1130517865746268182) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 8191237162221244547104) (lf 17114587355) (lf 17114587355)) (lf 3244321)) (node (node (lf 15369347237) (lf 9297978762848117375020) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939107644646129676) (lf 5682263784414951669772) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608413863) (lf 8117504244514963456060) (lf 128108608413863) (lf 128108608413863)) (lf 3342681))) (node (node (node (lf 1384601) (lf 1035922479140667397) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 9371981917422762115126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 8191048004439824875540) (lf 1761367) (lf 1761367)) (lf 7047094321)) (node (node (lf 12013723795) (lf 119852807913477) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1135024762163740756) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 8560280124589605617686) (lf 68725718605901) (lf 68725718605901)) (lf 140204511772910)) (node (node (lf 51131384569877) (lf 1008906378532012060) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 1022413883576811558) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510338081) (lf 792724798043455526) (lf 6510338081) (lf 6510338081)) (lf 3522861)) (node (node (lf 8486322024707362447494) (lf 9298122878036193493036) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8707854109071898132620) (lf 6936696424625011425292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893027) (lf 8191345269503022563398) (lf 893027) (lf 893027)) (lf 3539301)))) (node (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 8264979110216524578862) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125297862) (lf 1044912086343729164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056395)) (node (node (lf 81000834017446539126980612) (lf 927841584031383557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702673) (lf 8265123232001670463546) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 891794094777942036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389566565)) (node (node (lf 1677910037) (lf 1026940568519524357) (lf 1677910037) (lf 1677910037)) (node (lf 12685107373) (lf 9371981935014948159574) (lf 12685107373) (lf 12685107373)) (node (lf 1135030266232520908) (lf 8191246166121964421146) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3195149)) (node (node (lf 1318945) (lf 119852807913500) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 1130524465366270012) (lf 15638012103) (lf 15638012103)) (node (lf 1013431976446263456) (lf 972874282441359408) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162431))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 90671650296583557193433100) (lf 9298167915131978907694) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 123709085573321) (lf 693632412101591054) (lf 123709085573321) (lf 123709085573321)) (lf 15906676909)) (node (node (lf 2214731791) (lf 1026922978548154426) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 1008918473160163404) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905540248) (lf 8117261029244364079126) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17114783927)) (node (node (lf 50029725442067) (lf 1144039658604183652) (lf 50029725442067) (lf 50029725442067)) (node (lf 1540272) (lf 9372081023002843512934) (lf 1540272) (lf 1540272)) (node (lf 123710025195735) (lf 87965091430432) (lf 123710025195735) (lf 123710025195735)) (lf 3227927)) (node (node (lf 12013887651) (lf 1144039658134208540) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 1130524466708447312) (lf 13893198019) (lf 13893198019)) (node (lf 128108474179749) (lf 990899676335603768) (lf 128108474179749) (lf 128108474179749)) (lf 3375445))) (node (node (node (lf 79791760605869320014184452) (lf 139646432673797) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 1135007169977679926) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 8117504219226196017166) (lf 14698569923) (lf 14698569923)) (lf 16040911055)) (node (node (lf 11879587985) (lf 1144026463994478597) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 8265105228598277226574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 990874387568066582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056379)) (node (node (lf 51129237069845) (lf 837765192095219740) (lf 51129237069845) (lf 51129237069845)) (node (lf 8412634141899923931268) (lf 1022424877887946778) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587343) (lf 8191291205416773091360) (lf 17114587343) (lf 17114587343)) (lf 3260709)) (node (node (lf 56628540203047) (lf 8412553061706957799468) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301381) (lf 666609714825691148) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076843046387410583718) (lf 990899676335603774) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473755))) (node (node (node (lf 1138699) (lf 1144008872278605868) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 8486421110491804434490) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641470535) (lf 7674566191972782178324) (lf 52232641470535) (lf 52232641470535)) (lf 958515)) (node (node (lf 7748434236364146507923) (lf 138546787287045) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1144034160575987796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 8191075029336124031002) (lf 68725987057749) (lf 68725987057749)) (lf 1040509)) (node (node (lf 10805797015) (lf 1026922976333217820) (lf 10805797015) (lf 10805797015)) (node (lf 8486466157489772093574) (lf 1022424878693253158) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510288977) (lf 846767993437749286) (lf 6510288977) (lf 6510288977)) (lf 3522863)) (node (node (lf 3288670247) (lf 9298140892434703007788) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784587) (lf 8191075021639542636556) (lf 52232238784587) (lf 52232238784587)) (node (lf 909355) (lf 8560289163674697580624) (lf 909355) (lf 909355)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p21955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cbe02584a09e5b195435386f29e57168c2d28b389e531a9c3548b1c9e4b3c94298852f15c13c965758539162d3c8e7928f229e4f19643288a449e4b14c42958ae69e472bac29b8b229e433b842d04f1f983632940b38d509e3b0e741d183549dc312ec7704f119e22264456084f515993c6e0a9816717e13c6625e859e9e2f3c5c0b5816f17c93c5e65c816718593c565fc8c7d02ea354264fcc331942100c64f4deb98ba37ac2018de69e27352c62284031a993c46788850b09f22bf2788c9a309e226c2787c6b91e1b044c1744f0b8a1a241a784c331065a22ca77ac86710ca0cb443448cf8b4a195435788ce90f321e4433886510d2169432a86af03be088477a4f078d720b9a782c1b10689233e0ef85cc8f2704a473043cf879e233a38ac7150f253c0e24786cc8f0f1dec13b42e18f2e208c3c382e08ee720543b94e0b8766382a780c24d0c493bfe22b8535098d1eee40a87ba9dfb3bec5fb815b19f53bee0a9816717dd3be601b803905993bde36b8221065a0bea77ac5cd1d820bea779c77d0f31385670a86869de300dc01c8eef855e0b32776c6b7096a1b22775c6b90d951ff63fe88230f711fce40a87f29dd319442e5471990421c6402f4ee78fe2208c4174ee58922125c0cd4ee38fa21cee412873a9dc312f403e4edf8ffe1f7a40dc82d10361a1a762cec50e7d1cce41387328fa71f4c4108edd8eae06a276bc4ed1dad3b6e3c187e70e5d3b6657d850915953b5e27b84f3157d3b56073810c9da31b6c7688ed39da6149c294852b15c53b4e7698aed0a662c62769c5350a6e2b7a768c6dd0db63b445928ae595ca14e45864ed18dba1b6c56e8ecf962214b45744add8a5e14c456e47558eaa13ae2758acf09e22c02275c4e909d62b023aacb23159a13f457e471f8eaa1c7a766c33314413ad65278eb514f13b2e35386af14f13b264118786903b208c40e86869d8f20843e94727904a1c9a762c8210ead3abe7628eaf161d3b1629a853915cd3b0e3538651084a108c29283670de63a242e54ec18ffe1e6275fc32d14f139e635684831cf2172a75ec8270e3d3aee16c8e609d7304ec06f807c9d6f0cbc75ac33114313ace1d386c88f0b1e543c2475d90421d724a0c93f128201f2758c18706891f86354853508ae131c3f087eb0f3620fc17f85ff0de53abe29b8ae0840b08140e34ea38dba138426f86171d4538de36d8e368f3b1e743d287e29d5b1b6c35d865d0ded20ae41586f68f97208c3e547918c9a10b4303879108113aae071807c9d531e943ce4ea785320a123ffc8150ffd39d63038e750f3139ce36b832f1ce508f62d187ed0f5e16ec11e83d89d4b389c4144ea38d1a1bf273dc5a51cf53a8630d869709c53a7e1b585ca9d1b0ee41f84e09874a01f238dc71b00bd201e36f8623046208cc704478d90421e323c8c807105a1eda3b6c7e70f211c5638a876c90571a3c184480b9016181a15fc6df0d360af415f8e8d09c91c36386882a9d3b1b7c116830c9d3702e421247d9906e1f6274cc28f06793a5e36f86fc86231b7c18844a78362066a250c4a70d1a128274ac3c3077e00aa2e7c5a50b9d1bd635e86f49d27084c10785c29d2316a42d681f2900b1c5440286069d1f151c2cf47118e221f823edc82d0fb53a361e2802a8897112c3ed4e8b8bca1732744ce7f10753a1e2d585ad00553a1622c855309c91ece40a87b29d0718bc21683af01320f52740c45509e213123bfc6c502320ba213dc5a50c0e201c38687790ff620e413d85cf080e1bca389c7130efd1dee3bd8e7f90461ff273ec21d052209da707ce0f0c0d39ee1b585ce9cf31ffc40a87cc9cef181c3ef8e75902a202a710ce210de539ce15482fa9ce3088415483029cdf114c2414e6d898a0f543ec88370f5d36c633c86731b6139ae3ec883710511df640a877c9cd31df440a883c9ccf034c06a83449ccb07c433081f49cc701240f886611c753986179805f0f1e1c6e406871a9cbf0d341bd40a3806a09640514755904e1d5272ec45909bd396e06281a081e303cc078869c9cb30ac41844e57855e0ba272ac5d7073e390a729c1b903b13946025835107720de2207c40f0b1e111a1c5cd4b07163552727c211041e0992726c63d0be9392e1cc839b07e1392632f83b90c49390e0248e429c8f08241774e458dba38f405282250c8a0eec3124e4383ea00a41be4e4180960e7c03e4d618cea19e46b04e3f84ba38f601a80a28eb7209c3ad4e3b841e01240dc81f48f4f20943d34e398db61acc71bc6650ded38d636c863b0dd138ce1d4807c8bef17dc37188290e2a1e4c40c82fb0c061a1a2fbc5f70bf61a1c17d8e15903a208c3cb4e118dba150470a470f8a160d6435180990b4616ec3f8870f0ee21ec4708860507ad38c603884be9c5f114c25684829c5b199c2144e2b8d6e12dc24f4e29829205340154e27906e1e4a712c1ab0226066a225c70d1071111622280750895118623084e49c471b7c114831f0619384631c8e109c43384c17f4e1f8dbe0c84374861106113876320851a859f0ac416745c18b4e170270dc73f10421caa70cc6dd0776138a70bc3a30d9138561e084dc9c2720e43cac82d0f29384604c82469c1f20b440346fb8db61bea706c2a90601382e36a845509e6131241ac83710693826271846188be11840154e0786a20e02702c6bf0df9) (ReplayFast.packedGroup 6 0x1cfc08582d305b239546984fd18102016c02c8477092e3314056872b0e7e043440a80e5020e31f27e7c21906893f360758143021a1cfc3a44fcb87060ff45b38b69070e0e4c1ca8d4b1a9e35540258e5f069a0de42e9848d092e12446a98405188a1a747e581968b7b16f41b04fcb8076023c07d8fc9856600aa7e3c3c10aaa1392704c03b1c113f162df8364946714ac5194fc388ae114c57e4ba1974215b45ce4fc1810a02b27dfc45708a62bfa7dec0ff00553eee11082789cdb0e647364fb9844e18920e3c1b7038d3ede12a81d89f6b178c367430d84520c327a8c5a31ea13ece06c80a68e671ccc39e4fb18cb21bca7d7c31b1e871a847a14f978c663e5a7d6c3b107ad3eae35c86cc85db07bc1764f6389563d8a7d4c64306521ba27d3c60506053e9615782ca9f470c741a04f75863e3dd2413c321104e1ba27d0c3270dd13e7e15c81f29f3b0abc1644f9b844a0a227ccc455098d3e5e1ac85ba9f2b0c1434e4f93896a3e227c8c6b30df13e3e35a85e09f1b0cbc18c87e182821f827c5c6b50d993e2635b86cc9f0f1acc3664f8583ae170a7c1c5a50d5e20721f5c3eb0c4908b61168f689f031c5c41442fd85520bf27bfc0d907e9209e3048611104d3df60eb8f7b8c7e171a7bcc63d06c13dde10f82fe9eeb08a41844f7384523da27b8c08b1c793dbe0e782649dff0eec77f4f6d88763dae288859c8bbf1ad42ef417b8ea205ea7b4c31d1cb13d9e35d865d0df93d963ef87f30b653d8e2f186c88bbf17a42ef4f5b8e22131a2efc5db0bbe18243308e931eb607c27b0c6e30f8e20ca7afc6b51ebb17a43654f5b8372170a7acc34d06f1145e28b8f409eaf12ec2f686c89eab084c0f84f538c761b9a1adc63d06b617027a8c81b10713d3e3658f4d87561b327a5c289051608ac0fa4f49845a0c2273ec6331cf93b0e2788ec30fe13d1e0eb82c89e8b20e43ed87f09cd739ac3714f438c6e1b8a7a0c6410dcd3cfe21d83b9083d3cee356883d1e7620ea79ec29f053a01f279dc7ff0f96204c24185e31e7312ac3674f358cca1bea796c6650df93c6e3e387f49e071eec3ef46f58cc61bd277fc51109b93bee10c85f49deb1154774c3b309893b5615182a100f93b0e23587c30fb93a7e29f8e8188b2137273ec3590b6539e631886e29ce31acc33186fc8f731ee43e584828843185c2104e6d869a0df23f8c3b10fe121e677a887884f7196c13d4e458da63b0a11ec63504791e461d787909c1b1b5473645f78da217da41bc5a51cf11f8636b87e088c31b74230482d806a3912415c6ad1d3d209e36d882a8e1f18e438748258b4a3cd2411c6d31e5920863468f02903f05ac78d481982d23bea40ac03f1da9204e2d28ee8901b0adc173480b8da63bfa102c031040920263278e7c8ff30cb473847f18daa3a02207c3a7081d0bfe36b82fe8b67168c2d94103805e040a2e5c5a50b95072601881c8839700c40e541c78062071a04fc02d013d026e016809a813b00b404e410f807e043a086c03f0219044601f8110821700fc08540ab807a02aa057c03d015d02b601e80ac816300f405841e38082078a0f2c04103c9078602081e0820b00bc08247ef8dae38321b6c04306d90dbe021836e8b9b16942e6476f905a1dba3e0c82d0f811fae41687ee8e2f20dc38b47ab906e1fe23b4c80d0ed11d7e406875e8e4720343914781901a1e02396c80d0e591ea640687aa8ecf20843b3473f90421cfa39ac8210e691e9641087a88eef1e943bb47cf8fd61f3a3e3c7eb0f8d1ed63f587b48ea31fac3a847e7902a202a3ebc81510251f0e41187c28f7b208c3f847a38f461f5a3d0c7a30f791e7e3f387a08f071f9c3c1476b8fce1daa3b0c7e70ec1003e413800e8e8f209c3a34709904a1c223b1c8250f3d1c7641287628d0f207c343471790321a1a303c8090c0d017e38e805e8e171c5c02f400f8e16003a710c3310cb21b4c0a082211c413a2e32485a51d150bee36b82fa86071b5c18142fd8dae0bf2180c6d706011b8e36886e28de71b4c37944c98daa1322266c6d50999131636a84c4898f1b5426344cb8daa132a2dac5a30b6916e62d185b88b6f168c2db45bb8b4616ea799c04b1e653c762d58f1c8deb1b6c37a4e63841e398a732c0491cc9028e06d80a29d27169c7494e5f8096397a742c6dd1d09397636e8e5c9cb31b7c72c4e53841e394a72ac2131ca93cde0448e3e83e301240f841f3809207ca0fac04903e907e602481f886fb012c1be438180960e021bdc04b06f50de6025837886ff012c1bf4e078096381a37cc6db0df11bde36d86f68dfb1b6c37e4e058db638120fbc04903ed076601c81d889c31b7427044df8dba137a272c6dd09c9137636e84dc89c71b7427146eb8db21baa052c035014907062d681c086ab16ac1aa4107806e041a05dc045017517862d485e08237011c08d40a7806a029a2e1c5a70b8517162d385c48bbf16a42ef45dd8b5217722edc5a90bb50d7e01d835e86bb00ec1ae436380760d8a1b0c03b06c10d9601d836486131b7c184430b8dbe0c2a186c6df06190c3e36f830e8b8f169c2e346ed8db21bb2374c6d90dd11b9e36c86e69e631b447984ea18dba3a82748c0491d211c26384800e86a70df42d583530d39117622d845d0055024e30e861b01263a1a79ac6510b993cce206835106f53cc636a86d31659)) (q (ReplayFast.packedGroup 6 0x747e88fd8803b078c69c801701c635341c68d4901b62fe406a8c451f960e546aa83871a9601646a7804d077210942e88fd11cd9005e0f18d3900b2353c0268383003a35241c88385071a35546a58d4d0432390401a805d002e113420a8417081a3f541fc86111c9a19142eb828d0549005e02e804d003a35241c28d4b072235540f18d390432390401b8c7d002e0e346a680591a9e0e0c21d858f020a0de41bd8d53091a3ab477f890711ca14dc47c405d809a00746a483851a960e446aa81e31a720864720803718fa00d45fc838d1a9a01646a78383089e164c08283cf1aa100760f18d39009a00ec00e8d4d070e0e546a58d550432390200ec03b03c634e4026838303760e2c10c807d009234c41c180591a9e00740238cc51aa201341ae83e100ba12fc35b86e705d634fc16c88a30092011c16c82eb115213fc457405d808a011c02e438b8076078c69c804d07060e2c025834d00fa085424e83e10b860d820ddc0591a9e0e0c0dd439781f60224182815086bf1cd439541e3851e0d120e4c0fb0d3906ee2c983df089d041602c8d4f071a11a46a685931aa102be077810680bb163c0cd405980b6016402e8383072e0e4c1c4838f1aaa35346a58d49069a02bc66281e301ae03740718c4517f234e404081bb06be04142d785bf07fa104c6958d53047611ec056872b0e7e1d74086800d039106ee1c98d4d03c603745fc80d7188a038c69c8073071e35241c48d4b069a0e5c6aa838316ce2da41e483db07c210f41bd85c90ba2175c3128d310376126c0db8d2b03cb16fc1b041bb846a08ec69585bf037607620f1c0af198a0e3c6a483891a960d3402583931a9a0e5c6aa804d00b601741c18e090426085c10c8d311a5634fc69c81b705b23f5c1e483e317f208ec0f18c45082e0de41bd84770b9207943b587430221078e02c805d04e2020420c81e0820b0e5c6aa838f1a920e246a5834d07060d7c2df8d2b0b5e0e4c6a6805d06f611242e485d701ba038c6988bf91a7206dc13881e2815f02bc6a8838f1a920e0c1c48d4b069a0e4c6a683df06b902be1c48d4b00960e3c6a483931a9a0e5c6aa804d00b20e0c0828e5f07fa105c62285d307920f8c21e8bf91c1202041098217043234c46958d3904e208ec05787099fba027a2e9c3891a960e3c6a4849d87063f5a1b7c72d0fc904162738383072635341c48d4b071e35241a681050956166c1b741e38476078c38481c88937016402e82710102078c20cc09f1d7a1d921b7c3891a960e5c6aa8383072635341c78d49069a04146a98565009601341b784191f9e382220cc3931a9a0e246a583971aaa0e3c6a4834d070610f42f4835e86df0e246a583971aaa174c2e88383072635341c78d49069a041437e85d71a6217246a9803b0096016402e8379089a035c06e80e3188a0a2c5fc8d39010209c45148a410a6e02ac51c8199022e1cac0a6802b0ece06d40f14105882612741bc404d870601346a78389071e352c6a4834d06c201346a783931a9a0e0c03883891a9610642268413082e066c0268d4f0712352c1cb8d5506de175c698838f1a9216fc69581b70b5e0e4c6a6838300e2106422783df1aa20f8c0988c7d1e2a04121b7c36f083201346a7838f1a920e246a5834d072635341c18e6d1cbe104c6a9835d07c60f7c6a886b70aca128c0988c7d1e2a11944d0436f893610640268d4f0712352c1c98d4d00e20e0c1b7844c893710640268d4f071e35241c48d4b072635340388059070604c424d8f5907fa105c6228fdf089d1c7604480a4883301346a7838f1a920e246a5834d072635341cb8d5500ba0e0c1ae8361087616bc2df837b1a5617242eb8d31036e106463e8131198a34fc16c871c883301346a783891a960e5c6aa8383071e35241a6837b0bae34c40db83931a9a0f7c6a883e317f205d4082c46500b601740e584190209013602e8383026a331469f84b91fb601346a68387071a0e546a58d491aaa39b41ba85d70b9234c416c83610b5e16fc69581b70e3b072c0f287098e3a1d6220cc7610e71013602681351fb601c41c184bd089e0f8c6a483851a960dbe20984170335013609c8135198a3f6c7f083fd097231f40738d3f00e201dc1c18bf90e42352c1c28d4908320d741b28fc5005216bc69583490e1201342408d530b1e113a026c7a71fa601342e4836e8e1331f402d83830e62040c78a8593089d013602d8055009a1cec384810f036e0b4c3914fd380b60174004800b03961d643d3873b06de043c2e482d305b21c8e0fa8d30883331f47f08bf90e42352c1c284191a911c861fe8417188a02047e9441988760f245fc8fe118fa039c02d805907060f841ef86e71aa23c547f18d4b0e4617d47568fe51aa6106462280810e4202727f2c4810ad22c5c37f8b188e47016c02c805d0e453f8e1a68e6d0bd20d827f0c3fd00b20e0c6aa838b0722105c6a48c45069a0d747efc3c907c60f7c5fc8f15010202b404e8fdd9d7a1ca27edc4b907063f646a68071097a1132390c7210e6a040a399c1030e660432391c5af0b7e34ac08187370e461d7c04e800903953f661c18387071a352c7ac8d489faf0d341ae40af810202ba7eac3fd0b260f9c1ef8bf91a920e146a58417188a02047ea81350272331469f8c7d09723f4a7eacc4507063f4425f4fd380b6016407380ad0e56) (q (ReplayFast.packedGroup 6 0x240c48081ab035e402c03e8e090e060ea458583f10c121bf2805c2170599401e2ab870316151b2634686c88a070dac2f2883689fb139c28184ff09fa26c44c883bb200e1a34804c4e303061372803c4ff1312401638189c4a00712fc1d383a307e13a062a98e809313155c37c450389ce267c4d1850313120eec80285572005401626e868d0df2400e38089a49fef3fdc4dc84f313413fde27d84f5160139b638d87d5096539461ed8e6d1fee394432f8424881b01ec03b84be839310343c440fd81fa0722127c24f0c49006e00d801302720e9c03e5001873a01f27e9c0851fa51c7e38f809c9f0b03747c24491873a04ec2488591097d09ae3b682f484c7098c308826a9fff134c28e4ffd9d8a06a27fdc3a506c10e7e1cf837c9ff3036471e4ff7869a0e641ae4ff5874612fa7f9c123041a3fc60858fef85e63fb63b687429fd702047f4c0bd01593f9e04380d10149390610b8e409fcb03bc69540198026006c03e40118022006403e4fe181e2041a21bc387080210da7efc6b70d6a0df27eec4411dc13f6e32f85dc8117022c04686249fb30e9c09a8495097d3f5e20280ac83cb0e940f24fd584ea02aa7e9c40301593b660688e3c8deb00d406c807c8ab3104420d86248657156437a4059865601623aacfd30eaa3b6427f850315793f4e76b87549e233c447e98fd50a1a14244c64fd59fa6267c2878abc9fa713ec27984f713113d962aa84dc9c6311f40864bc381d2040a124c201178508fe11f85fb049134ae09c810684fb01d471841cb83fa06dc0e540038f521c6c001836c8197032c6954091812209f405d4e3381c638ca40cc08501551fae40c8bd702ae2f722dac5b50fd61fea4dbc08f1d0d26d64db89b496cf3d945b34fd1823e039c0854bc385aa0bba1cac395176a0e345e14fcb8c3a1a641338b6905953f161d183609f1f04c407681069f0b0f9c0524f7f806600c45ba4395872a0e445d64f65803201840524f59810e02ea6a5c39d1a953b763a0810c9d872dac0a98b5e9d671f9c3cc83008963043477184b08e3f1c7c0d14e8d882e0dea5aac12102191296021803f16a9104e34586970b5216ac25284a308260dea726c0b30849392618086050995385e22b84c69b3716145d64d558b4e16ac1b04d4b8b5216ac248837c96d300dc5b44d49874203741f1844e9a73169c2d4806700ca17d24dbc5e5136d34ae38c8edc971b2f0c33c8b8c98fb1a2c1d48eb2988b05340a48e8695cb1bbc7698ae496d303bc5b3c0891d0d2a7e03c80770be92a561d48a2981c611324b7c6630abe38124b6c5350a562a5a4b4ca950a5e2a7a4b3c6090c220a224b2c135092e046a4b1c34d06c125861e0842492ab036c71e48f9857a08c418448e58bc23d542ed48a38c8a09a2415c6b30ded209e0708f7e900f011c022819c8fcb053c15fc2bf0fc920161dd851109c11f960a787e506210afe34d82be8fcb188c118823308c10c8e19186e88f4f1ae417447658b4a20aa26cc69b099e136440383108cdb19b411bc23712e61cd62a68f908dcb19cc204466d92d61c144b88237104e25ca335c6bd0df10afe27283c7057d08de381896b046e1bfc4b845b388b2127a262c14f06150d962d48e4886430eec742423d8a7e3bfa11bc51712c225943b084e70a2625a436a8455076208dc374836506ae0d644b6823d0b8213142f487df0c5a25bc2d286490fce0c844af821f065625521b2c51712c218b428b89610ec2144c4b483b112ca11542738735047a131476187df09561ecc1e8842b085a0d944b145498a9239c21b2c54b047108f611e8f9312cd08f629285350a6625cc7388962847306c42cf42378a2e25843b0851312d20ec44b2845509ce1cd4313863b12da0d6411b86b30d6e1ad44b9896712de14d42f28f65098908de4b2851712c218ec4b683590c8625543b086e50c4e144c4b483b10daa139c39a83650eca168c3d382390b7616cc11b866b0ce6201411e42398fea1ef43da83d107ae19b411c86068f4f366c33a86790b660f443b5c7b50fe91d9631d896d06b2144c4b484550e6a3e4c36686cb1e9e259c25585891df63b0c7b3853512e50d961b283a51c2d1d662a186fc8e6b1d6439a4761864e1baa3acc75912e21d7631d8fa08eb31a844b2473592da1a8c4b24723855e1a72390c6411f411c260dc81f08ddb10ec74645d78d6a19a22e9c68f0591174615882c88b93075c31f82648b7f1ae472b45bd8c7e3e1224ec6c70d39126e0788418891b046c07c80f70d3911a6304861707e9109e7c785f487f70fec30783f28843040c177876d0e71106609b8106881b1cec08543e18752113a1edc421084d0f3e071844e871703742264379821600340f042eb810a1c247e042e58c12185c1fb41bb80f601cc2264105855e3c1a02ec6bf0df1016632186ec809b081c018803f02461c6a00ec2eb0d1e0b9200bc38303c634e400b80e31a9a0e1c1c68d4b1a920d341ae81e31a72005c0718d4d071a352406d8bf901aa31147e583871a9601646a7804d00ba04142c4801c820b0e0c02c8d4f03c634e400b80e31a9a0e346a483951aaa0e1c6a5834d00ba16f406d83f71ca212442ce405d83c634e400b80e31a9a0e1c6a580591a9e01341c1805d092212fa02ec1e31a72005c0718d4d071a352406d8bf901aa31147e583871a9601646a7804d003b) (ReplayFast.packedGroup 6 0x408c3e650bb8782155405c83671c59397622c84e52176397285ec7f91d82233a85dc3bb0a4542e628683190bed42de14182131e9542d671d82848b9308942e450438dae087c1d79042a167198c2af86faa1631f043fd50af855e0b9a32dc3b30cb542b605c819a9d273dcc15b90ad063a08b47b486c311f20c2c2e8861105963a4c7c7801ca037406480d84dc8b9f19442e750ad856e0c7481541f383e60b32855c6290fcd42a610882a485770ae415d44e18782155427050a78aa63972160c2c10d39429628589b891cb0ddc360865f11c907ce0ea81d103e5428e05c82829deb14dc77a50a188563a6a84fc20f03e5112e2258ee8a13b066c0cb808f0175027e04080bd013d426e2ae86f8a1331af42ae8e96a12f0ee41fa509582e62faa242c1090909424e1dd83f6932714242868992a123169432983b30fcd423e12a82d0a11b08ec6b6508b8c361a722fbc2a90d4217da844c14f20b9421e2889050a10b1ab474550338a9640ca841cfc90d391dee35086d108a61dea2fbc4530bed42062998e0aa0ff3e3c2df507d9ca60b3283dc4bd096a046a817c4f3205d41e6279850d136541de0ad8bfc87a30d641e85033887640ca2edc6b50bb5196e32d87e68bef1ac42fb5075828241322f0c04900961782839c1e10ed21d02826c455209920260ef8808a0e306e40f9506f806600b41ec471f810603140aa871ea0db18f42e0506b805e00cc239506982b611ba3bdc5a50ef5419e21683d0a0cb0f0474d505587764152831c54509c1417e3ff87648ed71dac82f506188b21a7282fc4f11f5941762a2880485770aec015505b8fb61e54265860505fd416604481509c931f647138e48a0af007c083505588761504333841ea0a703f40a850518a8a201480c8e28a09f132c809c60110391dee356881c8d7709dc3bd85cc8cbb0acc80945dd8cba1aec2ee435d87460d7281bc4f1206d41361d984ca991b13c41d88c8ca027089c80942698c1e188c134504b807200d41314e058cca3812824c0990c720912823c3af07ad323673b903698173234684815b1815411664e8c1702ce351a821c6390fcd41060b981751a8d40fe1d984cca07b324481dcd0d02b6303a81bc455206d40e66888d4302aa304a81bc3b1099540d604580a4a0670ee474d40db81b6029a78fc6090c2e0fc278ac5e90bbe170c2e28399069a18f41ae4bdf9e3e3c540b5816f17bd326664c8d1102b6304a818c5e5167d203e3d5880e85db1b0c176502f88aa132a816c047008a066a815c2cb1f1e395a814cb2b163e14cc5794e939d2607ca813c62f04890afe0a78545057d40962a580b90331408e3ff85ce9d37199c74d4e1f8562387a2e8c2b10ba203bc16545d1856217440ec8077020e0b2a7b7c2271edd408605983daa03f0eec270501d8212065280dc3c70055406622f83c509b9404e0e781c08f0f077c3c38fca9d671b5c759423d88b208f2806c6d30cb2088419887e70f321f7c1818685099516d631485e50b6a3f2e2f288ce868706c41a1427b8da609ea722c5a51c8938363058fca8007010c0014421825210821a9c04b06a51e46316879092db0ec4706496992da25a2175c0bd05d53f8e1549012978704a45e14fd381863f4a7ebc0c31fad38c60928e3096cf00d45b34fd9874a3f8a7abc6b51ead3db62a08f6c9f6f04d48064f658b1e3f620fec3c11ec9071e0fe81c68ecb194c3b24faf8a1a3eba4afc2151f6d20963538824902b047c40a48138d4e204a406c6b910191fe636b87f88cdb19b44af4ed9810e3b62384c20f0e11405e09b80ae8123035404849638732258a7acc0d11eb135561d18d549e670e6c7994e638372398a72fc3991cbd394e01c8e52a02b199c05c828ca027087c19782fa9f930ad47e444c9828213223cec79d0601404622586f2a01f1b0c2f0500d8932046a38cc03f024a1c62803c6670845400e06d84ec9fef186431184289ef303741f3871c803704e400d8106933f13a44d7899f09fe26c2719c6b70951382610c8e328f0b038422742e385520b8c3c282fa9a2b18142ff87bb0ffe102433985ca90430acc15a8e9487a30ebc1e844a18d1a1b3224fc4a10d6e208424f4ca38b5616a434b868b093e0a2e1cd837a85070a2c30c828284f3193c13c4b4b85620c74165490192020fc257dc31712f92b067bc83f687e70fcc1fb863d12c52afe15b82e8934304dc08380af01e6138a27ec0d909db022471e44638362118c274cff709d213bc27689a288c706c427e846309b326bc57d850d1645118e0d884e708c611941dd90090d1a2684286898909b126861dd90090d1a06c437f8989160513660d886ff1375119623289a10a12263a232c50f0a1a2afa231c6dd036206ac273892f13722c04498850b159e0eec7409009162e114434d868d0d2e126c56085250306061c2ab855509b22cdc5758aa90cae118c25584bf20060e741d586090c7a176c59785031665118e354846305d229ba231c6d305520cbc379883b08ca2d2c6518463103911960af84651a292b0627381b113722c042858acf077640243468e81035606bc270814d1c121b32364cf25166d13f60d881ab035e139c27e85050a0e140457e8ac10dba0eec74090090d1a1a5c24d900709c205343648e09897e400c1d383a31203191471e83fa8d93140428285071582139c364868d0d36)))) (q (q (ReplayFast.packedGroup 6 0x7d2184cb9905f61a641648309061f182c1878e0d0ba20c6418a86e9142117467a485d114453d2634c860b1e922794374911a9c1b1a6470689851e9225ca773c6130c3a0a12706c30f1dce182c37489c4861f44542d48699059238ec77c86130c3a3ea40e98b7d1c1a0c3c142911d9492288c18c897296fb3ea43458299054629243828a411dc21b32184d1150b5238ec309861d0b4e16b403280451136076414c828685f70c2417d85a90b5a445413681f9224a2df24a5cb6900c213b217dd129055216a42d6911504da07e4896831305f61e643ff88cf129a2cfc4a58b7c929b182c7d0494b8b52252c2d38b3b129a088415485ad0b561a7c318909909ce44747148ea0a23b44542d48b2b09e64472896c33f22571a2c36586cd075616a42d38efaa2531a2c2f186caa24f0cb4892c36303be288a891d11b12b9153e2d385a9148e17945214309863a0c221bdc5a90b560df42a7837a89ff448c4d289c509fe26ea891d1231606143459b51238a0e1404585512186f62eaa2e8c61d0d32169c2d685d1061d447e0a3814b1d0d0c2630e86990611447658481df14c1446e88d8ab70636261288dc317062a2712884c5a70b5a44221e6cb41079a2eb25b9c20704122dca88cc68b0d99445e2d485ab092e0df2818d0311679109e1d58426a22b3bac34c91071e0d444e05b8424a22319243268af2a21f1a2c34c82e8a21b01d403985f4a217169c2d68253221308540ec49b781ea26da883c68b0b4e16a41098f4ca20b0eac2fa4f4d9e9a17d2881c68b0d9543b61d3844c933f43b4274899f0a022bf2880c63f0bd2170a35ec6bd12d943fe21d83daa1fb1af422c9000a19f019c03184be9c833a6c84590de97a7115c3fd88010fb61f3c774857909052f4601c8e4097972f445e9896517954006023804b09513dde025900086170ac4185417b862a02640bd83151eed42ae32a90fc9e0718dc18d86e28bff1a3434d8f0c899b0ecc7748f0308150c0e29a8457219e133418188390bfe1bca81fc457207d422e1cd837ca10706141a24e7b8d5a39ea1e3c6dd0c360f1c8414e138dba422c272482d8d4e1bca0d2c6af034917e670990c887b3168c85543d387b217e41e9464f8dba20b213bc64f119e077c33a82768f370c5c31b821f0f3620cc27d81410dc619fc18050fd865a3bdc0ef8ef304ed3a9e1128ea6a1f31c2416450f5842e0762118c2bd04620c42830c52317bd1c86390851a9cf7194c73d43c5878a0d52753c6651d4d1ede36e90608c0f194c1b585a50c0e383c73f87b70dcb1b943b24e4d832e023c0cd443d887a3932767ced31d9d42be157877ea0fb0abc72b90af03e740ac7c7832503e641f2876c507133d404619282d09dcf0c5c4ae4e7d8c12107a6fac3bb0a220fc255ac4e71dd10dce1b9841e9567087c3f7465b8442196a556ce0b09e639aa553c54b07b51dae29181fc86b30d643b58f96954304240ed87cd8f9a122254cc6d3055238547394279852209e2547c5e50ec92a262848e7d1dce1b8a53fc3c109c927861dd84e4930300bc019847486170c74185480b8a6a4044405496d8a9a1be23d7c5411dfd1d6620f8641873a0df227cc4f912d9189e1e090de86c72acc7d08363151d14560d8859a86c72604559863b155a190453f835906c62a84278864313c2189c87a8a9908ae02647d690ed0f5e19cc3ec896d1dd214d454490b315690d8e87c8aa7156614542a285130eb229fc80c8f5313022ad45568a8f06c6142c1ac8df50de2377a87cd0f91f422aca4b6c639013225b287cc6090e0620ac55a4ab3956643e43828aa6a1f713ec77450f98dfe1cd455a41f383e60b9a87bc5451dfd43d687a8f93154d43d616f8703156943ce09d807d073a0e9c1ed50f1804200940a843798e7e1d9c1bc50ef810202aa26ac69d01fa13540a8500384b2400a876ce7d06b21daa774c4570a663ba27d6c4f91f591f9e1d887e6a083059c82045c9864a1722864c6a921913e5e3518f968b9f1a9c2e74e7d8d4639f2832c55520c9434614c90d0a13b427406a819a9e2f3c5c6b38c8302ea2ffa875c5130ec1069615481a51ded1d6628986e70a86182430787590d1a1372874c3250685439e08d801f0175111e1d384468a2b190428a86e6a1cb085c16850e3a1c61434284898aa1c726ac2858ac6a1c32c3c27a89aaa0c704f48314ea59d4a1fba86fc0b91c594376215859e9def0aa477b473381ce1cca17dc22105f513363ca87db0999436e2de8b2e9f4f148c27044b1824a12c2219c433081113367d384cca1ab168c31990d4a1b30f042a084e4a1af185c1fc50d58dae196411087e6a1a720e43ca81a69e8b3d14379444ba19614dc22550d1844a09927cdc0b90532199c7cd5025836240924ffc32513fd433e75488410f361c4422b85350de617f426650cd8c460a1a416c08b1059413e0a0904ea0eb13d483a50cb8cae14dc37950c98cae14e437950c58cb243120bdc17b0f35431e12582570c49431632b8a2a86870a641a141318262046a861c21d05224122860c221062a026414882fb0e2a409a70ec3271f4238743754243843a0a4412150bf85520c0a84cc2fb1d4a1b8a40dc7c90b46206a30cc6192131426e03882a49d930dcc1aa45c98532172216fc6bd2135069e18a8fe2834b077c3cb8ec905bd015e0d28057034d408e18c89ba8f9b) (ReplayFast.packedGroup 6 0x2eaa0e2cbb307fa02041b7853a81d316a42d5908a812f0b9c5d7800d176600145a6868b0d2e169c2d68f8f0a3a03a45a9838909463ea45a0803f06be0494259890f13522c4c4f987d5012e1c6c0fd81c503b22dd2173c005169a1a2c34b86991fca071e70981a18e421472074c3e70a3500360068bad176600145a6868b0d2e1a642ba856d16d62ebc7f280e8801b00145a6800d16d6068480b8b5e834300145a6868b0d2e1a6409e80e99c2603a2087c0eb06be0432081c037008e03b40c2809281d3186c30584190a3a146c00f8fa907ea209c71e400d800a2d340068121019f3e3c5a9400d97662eb40668005169a06a43a987570e763b1c0068baf1a56026e0028b4d01ca03b45a9835f16a900365d68bb3000a2d341c984b306be00340768b52801b2ecc0028b4d006e184c30d85a90b5611dc1af847916a62eac023838122263a1a002c00d000a026c76180cf16822dac0b58bb11ef22eb48958690813706c45d1912b17062e44094868b0d3203a416982e705d2391c04d81850f122d7c5a28727018209cc40c40e9819e2d0401a912b0202184c34b861d0d3216a42d685ab01d2012404d81f90512021c0c28fbc81d344ac5c18b91174604a4080869916fe3b9c13782d50492285c3c482cb064e1d8c50c87010671033e006800502b62d7c0b3858d16d5026e34586130c3a1a642d485ad030205fc14482e903f100365c881010412081c5c1894d16e900160068bad172204a40028b5301ce040c39b809b0ebe033c0e38b8316fe443c184409b81ce00fc5d68b91025200bc2d485ab0e621cdc39d871b07060e541c38bab06fa11dc08782d305b217445bf400582021a64166800d175a153c01781a1172204a43998b45007a1c2c75e80050e6e011c08085a70b5a16ac01c894d1706040c072800701d200ac5af80891682026c11a90f50cee2ed2399c0050e6e2e445e1818b16bd153e06180cd168a06145b54005801a2eb43af8005019e030c0e38b83168a2dfc108827f1d210016017800d175a06845c88129000a1c6a210cfe7168100160208b7f000a2e4408086990b520b3421082d31c7506861c18393070e25545d7400d801a2d7c0748b910252040c39c876d02021a641668b430b5210841698e3b16fe09245d1400d83422dac4db8b410e662e44094868b0d322a245a2817f05d22e8c2a7800c951306840c08b6a936f06845b580e102021a641668f3705951cce05e8181168906865c881290342031405f8b41168a00d4022818f136e2ecc5a9835f0e6506865c88129151206825a1c5a70b5207ec1068bb5075217d2544cb91025204043ab878d0ece2dd44a68b8304120bd23b3c7570f1a04a410382f48b1b1a2c3098ba303062d0a145c58d1511071e5d685a70b5a033c06180c917062d145a0895f05162dd411a81c68d2319e45c1438987061a2c34c86910b522ebc1c484130ecd2d3e34586130ded2a265d98ba30d16184c544435f88ee16a42d5847b09022ebc3208baa801b2d1400690ef06be040a4aad1171755253634c910b05950a2e0438954810302042d485ab1fae3fa45d683fd080e0a2c5d5476786a62eaa0f0c20105b20782006c6130c3a00341468309051100365a28ba30a9e020405e894d0e561d9c00685a90b5a07e45bf8b4f16a60b740f0820117212d3e0728095008e2d3c5af809301d200dc5a64b4f97461a2c309818d16872ecc544c6fd0de20bea2a7c5a90b5a09b413a854e929b16a42d680ab1faa09b42a7c1f916fd0c3e34591070d950bee2d485ad222a2e5c0fc86991df22a2417d861d0b4e3da45a88b7905ae0b545a78047129a2d0c187832521ea153a187cb970b5216b488a81f90c3a0bec7b48a8916f20b5416b8b4f0d323be45a88047129a2d0c1878b7a96872ddc17d827321062d0a4a6c1c3129a2a2417d85a70b5208548848b7d065a2adc1b18ab10d3e16d25bccb970b52187417d8f69151216b488a81f916f2449c5c7854f8a9e2e025c7c5a9222a2e5c2d681f916f2187417d8f691512449c5a8894d0b4e43d4192911d171d2d4617d85a90b5a44545cb81f90d322a241668ba916f20b747c78b5097531a6416685a90b5a44545cb81f915120bec16b82d51f1e2d3a5cbd12b222a184c30e82850ba2440a5c0cb9705aa2e02544d12b222a169c539868b0c36182c2d5833f068a0c4c36586cd0bc62ea4314894d14f21a7c3828a710b2a29847fd83f115112ea634586cd222a182c2cb8a710e0a3e8453c4a8995122952376c3f50a450bee896832705f6445453c91150b4e0bec539869f0c6244b4189868b0d961b342f185a914ee184c30d860b0b561bb43828a71096a29847fd8a67073e2a2452a83f11bea41e42c486e3083e20c482f8a5c8ddb44543768b998e0a29c2376d1150b4e29cc34f86310bc616a453b861b0d2e182c2d584b50b1e164c5308ffb14ce0e7c26e8a8914d6295427986ed17720dac52e42fba2560bea184c5a90b5a08440fa42fb85f644548948308913700dc2d685ab011e03bc01543098c26187414285d117510bee184832505f62e6452485a7148618c434f83090626273c44d8a4112e6141c18e8a230552087c84c489b85f625cc17d89cf173229242d38a430c621a7c44c889b06120c4c2d6831d14460aa410f909909ce13ec2878a3d20a2289a5ccc327061117462d485ad0426)) (q (ReplayFast.packedGroup 6 0x6140c080fe81031bfc537405f862e1b8a02bc45308e50006000868b1aaa1b32006c2d71fe5001656e8ae4800302040008b5f000a3f945a6400181062d140408001176200342b1805f0b22163c6a58b6b175a2eac0ac80571fa5017e0008083168a02045d8800d0ac616a42d58bb300be2dac0ac8097074e026c1fe84072241026e05f8fc100af1c9c02b40978002017c2ce800c80bf0204006859700bd020e0408001176200342b18005169a011444d8b5f0106025c5a9809b176616445b58121013a2d041e6871e813b020c30580010c360fc47f3409b81360004305861b01060fc40228005169a226c5af8bb102c6108204dc001176201140028b4d11362d7c261860b0c36020c1f8869709c63f9c1e6898c812f020c5d68045000a2d3444d8b5f010200045d8800d0ac600dc07681911d0e2ecc03f808716820f340b180c9013a1c943d0843717560e7488b40838102003434586130b1e1bf45d982fb0de22e8a02bc75300ad02065d78005169a3e3c5a980810136020c0728389012d026e23b847d0611025e092800d0ac6021608687450f4612ca041c0010d2e00145a68f8f01020e245a98baf176200342b1861b0832041c5b58079082603a45d5847d01062d7c27180eb02b2269c25884f109e6262c28b90e081072ebc0008005169a3e3c5a98081020e01e420980e9175611f45c88b4308322dac1c48125007e2ec4006856307ce040c5a2884f017e39b2040c00100be1684006405f8002182c30d83f1176200145a689a10dce3c42000c00d00020a2c5b54001800a2d3402f8b5f1fca2ebc0008393175a3e3c1c44001800a2d3402f8b5f1fca0f9c5a281c5033e00340008bad0b163de45d98b4101021cac7638f8f010500060028b4d00be2d7c7f281c5085600145a683e7168a02fc5d7813f16a6025c0028b4d07ce2d1404d87d1010a1cec000810c810b00f42d485ad0fa21f54393873b0e36044408681fb05a6001c0fa80ab03ba2dfa02fc1c5001a017c2c58589175a0334042809b975e2eb41c9800d0ac600145a684b31f1e2d4c04bc39f0ce62ed2042c00d0ac61f4a02fc005169a3e3c5d9805f038a067c5a9810f0e8a1e8c041cbb316a60d7c5d7800d0ac6167c1c484b280bf07140068563000a2d342c98d2b175a026c0668ffc801b00340028b4d0b5216ac04b84c100be05142698b5f01062dac09b80cf0aaa06240c38381168a2d4c5d5808501d6050c3a4874b0e7e1cb47188fd3175e2eb4096c3a7097d033e0068553012d020e0028b4d019e068c5d7812d001a025c0a284d316be017c2608553075a0dec5d5847d13523f342c0807f01062eb47c28b40875b31f41c181a3175e003404b814509a62d7c2d485ab175a1604275855507020eb20d1c00d012e00145a681390aa612fc1d3805f0b4e16a41d58bb51b3626d20a2cbb1028a2dac2be8005169a025c34b861b09c6017c01b85ad0b56214c7144145800a12945a64103800a2d340b8816f17362d04192894a80bf003404b805f0d16169c2d48c7d0d9615540dd85f480bf025c260800d000a2d342d485ab175a068c5b5851b09a62d7c02f80d9030e15540c4855316a60e045a28ba301d62eac0428fd30e521d1c0a282f908322e6c00f83251c79017e00680970a36134c5af8005169a068c5b58bad1682040c01680c902c22d4c5cd803f067644646a58bab058e0e1c5c88b730246017a28dc005169a068c5b584a5812e186c4d041a3812e00145a6861b0d2e182c0d18bb109c60fc40b780ef16ce2d020d1cbad012e00340028b4d09a62d7c0ab815517362d046cd81a3175e352c7c78d2b175612945a9801f058e0e1c0908b9101463dfc5c18b73019513ae09680eb073e12cc7718b54873f16a42d5847708fa0e7c5d54097969e025a251ced709d50e5682b8e3c812f0bec04b8005169a0c3c5bf8f8f17222d4c88782d90e0625da04bc097220504fe0028f8f1699025e04b800d000a2d342d385a91a72068c5d783ab0bea3bec5c8830f03f6085c5c18b7f16ea06dc09f8b4504e2033c0f0c12305b2078417987690f1d04fe0028b4d11362d7c09f819116a6048c16c8ff083471a2c25586cc80bf09ac02f4097812e06845d84097812e068c26c42e78a0a141c56641a3933e025e30584e70dcd003630d8697176600345d884dd012e2d7c26181a31682058c2b489ae83472ecc0068bb1012e2d7c261861b0d2e13740028b4d006e1a2c30585a90b5a16ac0d18045010e3b647f3802b1f520fc40768b5306be071c254839b1d19071e58689a70a0e2c3a0d1c005169a3e3c0ce80978c361a5c00684dd176600145a6868b0c2603bc1f3809716822da40448047009640040a88b5308523a5c1af8ed31219025e0028b4d07ce025404b861b0c1600341fc8b4517622ecc3098bad084a0f342b384051571025e0028b4d07ce2d1405e800d17622ecc04b80e116d615ac0b780810e4e1d4c0d181c582562e4204bc097074e186c305800d012a0fe42274097801a2ec45d98005169a1a2c34b8baf072a159480b8f8f16d6128c0b789a8801b2ecc0028b4d001a07147f28096838b1a643458697038d025e2b78bae801b2ecc00682e7175e0e540028b4d0d161a5c34c80970982384c7bc8b4107ce07145a243e7808a226a1cac47708f20c260748baa838b2ecc2d485ab038a328c56f8381080e) (q (ReplayFast.packedGroup 6 0x1c3c18a8e1f117119f601680331f5a1ec43de85b68c8743ac28b88d3064e1bac46684e70b6e1a8c78d87448b6f00c401985e50b6d0c8e018873b12860c8c49088570cfa24ac289851711ae1bac7a986e7062624dc32188fd0e1e21da33ec67d0e06252233ec32312421acc4c44323864623f427a88568647215c39d8943064619f470f83628cfb1cec4a183151f5221da31dc68506010c8e39d89430e7e23f435189370c7619f419183628cfb19fc33e802d005e05040be8e490e991cfe016802f0e7e05f43a787c311fa1d1622a906a8e7f04f40a0830b06c51a4632286dd077614447dc86908e771cec382892a8e771bfc39a89488e7300b401990468e6f00c4019869f0b75090e016803104851cce09182d702163fb472347318d5a0dac32985330766115c3dc84088947128c1738b228027004c88f43c780260f1a394c0131eed1c9600990f28e43004c3f242bb80260aea38fc0131c511c2e009901a8dfb004c84346918026414215fc013057d196e00988208c73004c7e4462780263f7230ec0131c1117760098c4488bb004c22e45d180263cf2049c0130125171e0098ed48b1f004c790458d80263b822c0c0131d29118600984608057004c015407d802601f228dc6590a3515d634786cc8acb077c2b2456b93b627b418c89568acf1a7c73c45659cf63a24864455183ee084c36741ad835a3c6222fc45f08b20e022a7c013074e3aaa085c123021514f603b807b020e009c0ea836083c308040f044cd8a661332181c6a906050f4631983d08a77158c767451b8d52202a278c6d50cb513ae3508aac887b1a4c1b740978856025a02fc63700bd0b9e27782e6870b0ee421e43598c660d620d2c32d034902761c2809c80730e7401c410f84fe043a274c5550c4d136635f8e56899702f487744c38aa243f20f4c29d03d20a0a258c2af205509ee353827a894b19243c344338c9a10ca23ec62d20cd11d600983ab04323ae2065c2090195002e08f80e70902002c76e446d8dfe24c221bc70512a51086304860f0845104e025804708b238ca056c12902ce1d9c72d400b8e5a1ea4056800b06d9100e31c8141043e32321e5c5cb075b1ff4204437d803a3e7c174437b9bca316c2018de886df04e47f0430984020b64179c2f31fda0442167c27304e23632131cc51189609bc62d42298c5e08741488240838b008c0138150828703040638bd480df004c347869b20023b24015406d8de202b41b7853c80d710d42168a8680d311d433e846c8077004c03e82190d9500e624b8965004e0df201bc2d71fa100d66f48c1b0796377a00ac6a109e639ac8174013806a3bc413180150d3e18c41148013006e00e477c82d1054e0c4c192837b00d22264784803b10c101a677c868f002a16bc036806f059d00ee7859098806b071411488c90d661b2c0e28229119200542d7806d00de108200ac1c5002601a401a8015007200ec036806b110222fc77883ad0b8a3df40f8889d116e21a415282910bd221241b1809903be3012035c03700724044114806b00d200e401d806d00de050c2e389410d660b3e21086ca8287050c4398ef110ce0aa401c803b0b8a178c0e282630da2004c16785e910f1050e20982291de20c240a18861127e3c241d690c111c1104e1148013007200ec44c888d0b8e0c26304882a84c70714209830908fa236c00988911186088477888ad04c63bdc3cc8773086e21f4252904910b512961848413086e21f400982911121098e18488c3082600d401c831304c621f418a885a882700ec209801300d201b415244139efa104a23ec3ad08270c24009889108260a3c148887d086f0c948254413802601a401b803900da104c80882a488270c24778822912a224ec036806f0826108675685f488270c24456806d002600540f88891045225442ee89450bca077c6be43e78c460fd21e6c45709950e7e37486090ded0e2611090aa86f7004c110821f10c90d7e0ef8e7a84d313d477a42298dfe004c1148309112108a618486ff071201a4009806d054a0e7c49d85a30c5208a41af88da845301a4009806d054a0dec37f8035007200ec114864511860c9413483f907ea139c288843b10b624944768141076640321c4cf0506f50d7e37f803700723bc40e28ef9115a230c153885b05a20ccc19290c110f908a601a803904520c7c45142cf806e00e418982d0838b00dc01c831d059d004e1af8012827f1aac1c44013845a004c18488c28027004c1848ef11159004e009803700720b42009c1c50c960cbc09f86ab05a6004c18983271df221f43478fe306f63aa43668f93108241ec48a86f32192149447680b9094d04fe192813e875b00e401d863d0b8d0e7e01c803b1ef50e2610f8a9886f71bfc381892e861300dc01c830886bf1bfc0e2434b8d562a620d1c1a307f10c2619382d0838b38e40e2428b990241dc67e41dd8a1a17da0e2c22d119200e401b82d1064a21fc1938951120e21842868ef111663be434d8313043e3ebc4148e270fde04f40a089291f8e23cc41887b30e0a3a0c499905d11c1068e1dc844c828b2f7463d815518e5050e1538ef8827f0a64825410f81aa42a2081c52313c21472074c99f09d21362041c0350105033e09d812c819b1aac1548302813b0d2c1b6409ba0e6042a04bc6731719020e2d685ab008a021c01586970d32) (ReplayFast.packedGroup 6 0xb4063871a824b0b5c0d48ec5021502160928084851b13bc264409b8b4a0dac3c8400992fe0c5c4de400783fe0de439580ab000e002404d422f82723fd208ac65f201e0dd405c828d045e08ac15d802b022a0bb21acc3311f610d4e19f821505910c8e36586cd08ea0d0215bc65110590a1e27983b3002a41342fd879c848702cc0d7819a847f083c838423d8282267205acf0d1c4a02dc15d40699c363faa02bc5d51c75014e0d781ab00f9014636a87e68067038c54a835b089900c641786e280070c8c201805107c60c8c201800300a224e442286a70ca23e4c4898031095612f425d88ff08a6015c2f185f30d8e16340d98053115601a4475862700660d142e880d5111e0cc44608aa70dbe0adc1a94033895623fc2298069006623aa034c65106d614e441b4033908a16340d988ff0956194435386270066204c1b3854b204100ce019802f0ff639fc3e0883b00d21bcc27385250b39014e422858d036623fc25d84bd095619443538033005e3e8c460832f00a61fec73f87c1107601a486486f309ce23ac29286270b39014e42288250eca233c0ed88eb00a6223a02bc8ff095600cc0178eeb11561b2c2de887b016a1efc03484e710f61a340d88fa311820cbc11e88390f2a015a11ed0c90de623ac29a8e11124502d671381b11f46230402bc1a710b100c6191840300a21b3c7c989130ca200b401885e30d9a1ae445581b100ae23ac3b2804f0ff6223c3b78f05051e0a641a0887b062608fa02bc1b1005a00cc2a5859b0b3e139c215843b11b20f4c31687b5102e015633d828f1e09014e333807d0ba2110405a82870c463912028c00306461bfc39a893d00a23e4c48c405180aa178c39a862b00a2241439a81b100ae23c42a580530b36167c3e284e7085610ec3d9906f11bd015e3508033005e1d943fd87db0f82420402b892709ce15142cd40518bc600cc01784ab00a2241447886a108a61d94858847080ab1cd40d885a51dd622c43578eed1232241402a82a91f46231a02ac4530d421b44019802f0e2e1efc79c847080a71a84019802f0c6a015a028c8470be617c42f186490da21694019802f095612f425a858d0c4e241448c86a108a611c435687c50f7e1ffc38b85cd0b960a9c0ed836700a2225c33385d1016a43348034051919e3c1c458404f86661592001c23d0646090c1ac84790c661cdc3fa87b507621f1c3f687ab0d3e158c016803308fe0f5c39c85fd07da013c028805500a600cc017898108e612cc34087d5000617942e5447f89ce142447a88f7096a1adc74f853f0b663ccc2cc44798c661cdc3f687ab06462a3c34f86330e6e1fd43e3847911421a7c31987370fea1f1c23c847f11c61a7c31987370fea1f1c23c87b5076200b401988f709ee0f4c215906489ef143c42643b1805a00cc1d884f707ad11fe34f86330e6e1fd43e38479110a1a7c19180310b6911e6019802f08fd0d66121869f0c661cdc3fa87b50f8e0d643f687ab08f111fe284805688f304140ed8e8a87db3e4c47a43598d021a9c3568359120a142483543598066152435e88e711ea142423e42438806090c35386ad129e1af4489424388060fb445582430d4623fa121c633006200cc2dd87f50f8e0d6412188fe86b323fc3198033006216ec0168359124616dc4a785450fda1eac36785e310260d9c32887f50f8e20d4019802f0c86223c2a1849f0de6244c23c847f08e1190e3f687ab0b733ed446745b7806238e42da888e87db100c01888ff1f2e1a8c3fa87c71f56090e019802f095612d42388453122508f619184030486236411e8e39129e1a9c31485b70fda1eac74585b907da22aa2dcc23d1c72253c2f286290b6e1fb43d5881306ce1a9c41a86510a861bcc7c989130a6a0dac491905511d5150e197822d11810fb60ed8104847b223c11e85250a9a253c35386290b6e1fb441a87ab10463f2c74583311156076c40688c0847b08f41f1c735129d08f611e8f93122508f6447823d124614d40d88543005a00cc60e8de107da0f8c2ce454386623e8c460423d847a244c2a1894f211206c42a288c11eda16e419890c911d516e641d87c3107a1fcc0188033005e3bfc47f84510d1a1a8c2388f630b71150e2a18f908beb1a8c2da4243806600bc318869f0e6e1fd43e386430cfa090c33f85f5095612d4238845108a643dc48545f58c621a7c39b87f50f8e19fc3f687ab064612842fa8889047a1ebc4438a8f110517d636785e30942233c7d588a7047a1ebc4528a8f113d090e31887370fda1fdc3bb87ab0b5e0c8c44282431f9621b445086b9064a1b347ce8eeb0976074c2fa467d8c621cdc3fa87c70d3e19f446684e7006600bc02b8f9311a119f631887370fea1f1c34f81b1119a19fc33e88d28cff13cc3a2467d90961434019802f1302015c25588d10a7e166a321c6431c721bfc46f46438646179471c86310e6e1fb43d586ff0c92190c33e8927047a24643568a8f0b9623c41b390548c87190c42f467d8c621cdc3de882f0ace13ec42f4643863208b44634635920a143442f4403a1d618d4201875d123d100e31a86431f52169436a875d1c3e21c442a88fb117a192420146438a2e1d7446a46359f52145c32186330c6a21aa321d0eb1f5200b401886430cfa21bc1ac886c8cfb190c875802d006219f44288359109919f6018867d11ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2ff23c3cbf7208231ea090c1210f0d144e28984350862261a3e9c39d06fd19967b386651c0a42d23e8c16b02de2f9a3e3c16702d62f523e2c17518011f0610f8eb28f7b168c2d28b3a8f73192c88847b1942610d450b47af8442129212fccdb1b660b746bf424f84be093a3d4c02503f1010e1b18a9b210a2aba01ec04300791e1e3c38c65024631e20ffc1fb03ee07fa020c041007e33020d1c3a703451e8e3d18db719ca0b646c447a38f46337416a8ccc8f470b5c16e8d808b6333b467b85b119911e8616b82dd1b051e7616b82dd1a5d1d262af8f588d7f1afc4b780d1010e1d22093c2d51981048609381208a07192428140498092084403e45178aee145a236c70308d9196e32d8f1c8f231d2c2e847878252049c08f8cc28b7b01142de477783a60b423b7c0bd0192313a3b4c67319b11d9e6088673181907360e682cc824304ac0908c688ebf0114068807c8ebb34ec3398d3c8e9f32543398c8e8e9b085416641a38346113a1fbc60d0c3e0fda3a5c6610bc10e66025839900f900f601e8c368e933cb405d474581ea046a399c26f04e630c231fc0dd089d188633c8c288b0b03ac399457b8cf232d2298c63f0b8108f611e8584858b0b5c535423d847a1b7436c85630a3a0b12295c13b1fe9101e164895f04aa00847fc42c58af60b1211ec23d0d2a1a2430f8615080e10940c282e8880f2f042b18ed1047a1a543bf423d97821b7436d823d030a2e945ab84070e9214a4298874514d5101e11e818116c206145ab8ba517821b7436d861f1d36101c295874514d605044bd452b9782101c5ab86db0dbe1d1452844078dba1b7c295840714960ccc50e4407865e0cc450a423d97821b7430f86150dbe10943a5817f16c22e94203823d0a56295c1978a84847b1b7436d86df15d208f454644078e962e940bf8b611782158c30f8615084a3b445a386dd0db6188436f84070a5214c45db8aa514d6125c17c832d17762e8451e833b05111d2e5e0861f0c2a10945a386dd0db6188436f86d90e9214a42988aa5165a26cc18c8b9d06762e1c1448ba504e628f23a4cbc10ac61b7436c87490e023c8a3a4c6db14ba2d5c5d2874585ae2e4a2c2c7490b0a1d123a4cbc10aee2db23a3c60b0c360fd23a2c57316e10b162b98bc8841b0b1434e420b808200f46214203840e08246b541ff841a080c10581ff1b09080e1068d7504063662106c201041a08246be473f9a8a080469b473b826a1ca239cc27f042207c239bc11f05ae3fbc01b4715828a05b43f5438782ba05845ec41459dfa0512003c271000d0c26091830880170e1c200800a8cdb070422e439f8e123f6a0dec2af056206f44ba87150cda0ccc4c2839f13061a3c4b6870512f90e7e3478327073d1c5615881bd0b66260c71c86ff130906f60de86eb8d1e1b2a0dec1bd0d1e0b7c4b68e391f0e0eac13e867f097e0d041a280770d7b0c9415241bd8d7a0cbc0de8327138a1bac38289ba8e1f1a3c36585f10be601f20dec6bd065e1bac4dd81bd0e0a2712375c6bd065e0cb44b988630d1e198c36646bd855e16cc4bc86ff12f50f160a883c500550e4e25a8e8e810b03ac1c980848d0b185430f84228d03186c30984228893038c1d484488cff04ec25f467d80ee426a331c4bb0c850c0e0a083028c8712f42e88f048c770cc486045998cce166231ac32d218118ce68a860687db14d43f843ad875a0fb2302c15902a632e22fec193032e02e42b045fb865a0cc452a43ed87da27922eac2910711173654e8527154916f606a807c8b7716ec6168be502be2fca2ddc5bb1a4e05d463b45bb82b6058c65c42e185521aac17082fc8b6f011c024801c8b670c9c0de405180a21f7a109c049042601f22ccc0b91e95032e09580ca8acb192c3794543843e42fa29fc441087e01f229dc5350a6e265228bc5850b0637e2289c98f085a26620dec6e90c161b640de85098ba60b441b786cc89ef1c543f744c98b62076a03ac07500f60a92035c06b14fa10c453d44b3896619e433a8d228967342c3398d0e88ff02e44b344798cea36aa0dece351f520cfc1a0821503b200940de8419059511c6238847306d6298c1978b1888e729641978aec88e329b41978b3487db272419989d0875b0eb41f6440388062aac538832d1481100e2018a1f06662932201c331065e285a0f0c5770ade353a002ced300090046008801902a10016002853b164906de0db81e087db276419689ce875b0cc419789c6851b1e543ed8141051a131c302863a86473e3c1f641db83b628241d686b910ea0c9c19141db83b61bfc50543ed820a394c77743e38a8e166a1d6c1db14161bfc50487031402192c1d683e30ec2144c4fe85351f2627d21f1c51713ce27bc0ed8a0b13aa1aac7a290eb13f90eb60ed8a0b0dfe28244ea832f1c3e277a0dfc1bf0c49076e0ed8e391395076e0ed89d51f2214942a6855d0aae157c50089f513fa27ac1d68ead140d0eb635881df06d62f4c73d41db9f220eb40ed801d1dd60ec410c8eb0875b1afc37b866313d6191c7568a071f22149439a82df131228044fa89fd08620dac73d83b307590f5e110833105fd0c8e191833e87631acc7568f4d0d950e960e182cc86f304f455941eb9c82188c2c081eb20290d861978aa883df14bc29a8b22822b07bc08a4317874a0d3c1b042ed9f3a0b2415981f08577) (ReplayFast.packedGroup 6 0x7ec0f286cb042617cc7fd826306920a4c058872b0c121e9402d836c80ff32b403f8d1c815b1c0c3c1409f80d20cac145809f0166144c7a0880c80271adc36585f3062e004a04fc32b0ab60a2c1bb880c80d301a4222828b1e82022616f880c80ff056c611406d88b612a2034c3a701c2113201bc0ad1a9900660c984950331002e00581810689002e16f800b1d02154c80c845908261adc1e3401392c612a2005cfe5096e12e400583fd0ab60ddc1a2817f01d2004c1cb84fd011203643bf8235063e09747cd8151004a006447281fb03f2098c0db8737018202c476d8294802711dc7f2800b07fa0d140bf855b06ee03a40348675086e12e425b81af0e4a208c22783c9006e084c10b8013050601b2009c6df02960c1c18280130cda127201bcc2f19ee318c65d8dcb1be6027c01b406d9fca11dc1fe806907920f8435b84b9096e07140fd806902861b2c10982172016098c31c807f0e6e02c4304806d194a047c674406d8de201b43c1c70514911cde62d8c39186a1cdc62a46098e561cbc3c6878305ea0a548468c1287c330b4630809f10bd01a66078cd7192201a462843778d6e1b2c7a986e71e821824307842508520f841bb910c80d301a440a486f959e1bfc568486b8b662032005c00b02fe0d12005c5b310d612e425b8fe5068a060c0d7846300162132436c679171521ae87680e1068921a623686ff147d141627785050a022af2056cca1183236dc0568d6e90cf186c3098424877b0fec3969059077a0fdc829472d8dbe3e5204fc73d0e823af4396809f0522132a432c4ef0a0228ba430c2d705aa333a42fccb91b9233d401b8df090b709c4603484b87723c7c20f48279096209c33c903a909f213c71e48598772240242ac6950d320dba411c5190426085c411876890a300741098eea88db28141488a40886f11b421b893488f336c423c8dfe8017084c005876917a2208e33c81b6901b0eb43acc70520090eb64dd86ff1371002e28c83ad1096084c3b4867918a2335c0058da6875b36b433c8dfa85270a4c06080c7075a2f3a33bc2090e6d14ee33b853b132e14e44d34677935a26cc299899c853716ac2d4861b0c261d6214bcad1159614d4562417785360a5c03e415382a605dc33b8c8102ae31d233bc82302ca31ba0bbc15302ee05a4406415382a631ec4118c9c82a705dc6a381531a2518166498cbd0cee32ca0b5c85102d633fc0af8c8282d718140b58c7690a3349c65c81531acd207e40f815702e22d8a40fcb9f02b22d723f3c70903f20acc1644421877210841f8428b8516207c3f38beb02ea31ba3f3c16302be2f623f2c7e50fce31fa3f2c7e502ce05ac6134793805e1e4a3e8c6290c5e076a3e2cb8b17120dba1c5cc3517aa056c62040c3874e165c1c5400b8186002a3b7c7d11ad21f14642434f818e1dba0f2c2c1069e0794365483784fa43b204bc0971f210d761ae875c8e9f1d3c66a435d8c42059c2bd40978a9a21441ae80970306215a1aec83707561acc04b81830aae38dc75686f706820d1442a82191df609f4152831f04a607141ae8f7a857b052c15e802a90af0d04801834490ab16cc7ff82e482ef05dc411815f19f5025e2a6809710a309f485990ec909f191412886248e930ee480340978d66025c2ab8e37109e1d242d986b30dee1474428852b1e3d213628e884c90a31acc0c981351e9e12fa427c6b30aae025c2d986f70a3a0b92426c0e90a31207e40f828b02b205bc5eb484b996219e4648484782b6057c0ae8c1684cf191413348458c12435a3b4cda90ed2030462f41b799ae365c1318d79036e35aa04bc845012e0d023fac3ab0d951fb63f887ed1a8d1da63fa8da88ecf19e43b446218ece19d4310474f8cea33c2173c2e7051515ee3a786750af50ca605282610115025e19480970d661b6c895836e812f0ca435986db21661534222840d012e0dba28cc519108d21261b7860b0dce1d545c486791779036e12c80da8a3319e44244513874e113a04bc5a90b4e441404b43878b66148a194c6b3216638dc2ab854d088a103413e884510960a9412c8253065214643aa83871aba33f46408bfd02b6144a1c3c445070e144c6138cb11b8a02b46b9484b908a0d12424c6731b5d211e6d486751bf921162a6867f075620de35986ca905b035401d482b8e0a25c2251cf5f1c750a2e1c3828a859f17bc03e4263859e098c2518da0812f2e3404b86751709209e6588c2702b634823aecd610eb9208e0b5817102b231ca120c21f048120866548167183d1fd66778dc51b22317c003c123000d0fae6aa83ea87f7355440c43bd87f6008c1de8ac087cf0a244b383e68fe31fc43fa8c1702aa344a0bcc16502f22faa3f8c15702e21fc23e8c7d11976059c61747c78f8e30d240cc60b0c360fc240bc60b0c360fe2119c2330055128e13a8d7885cf0b9c251850f09f62b2a406c15d19f9202e31c82ca826303b4098400785b2001a3fec699218d00f601f803c8fef04d43a241a383460fea38ac25b1e010e1e40f8c7502aa2f8a0a2c715028a0e1c84a8c6e8feb05bc0ac8bee8fe305b45f847ed97fa058467e47eb97d2059c63647e797f605d46ae42cf859e098a340cd4b0d011f965f0816f19611f5648080a48f0f1f943c387d517b205e464047e58fca05b40b4817117c51f96822816b02de2f723eac1772082)) (q (ReplayFast.packedGroup 6 0x7d66e886731b9901ae2918dd71b9e374c238806a8043033c01040fb8dfe0d8404040218cfe0eac365833b031203ec4b3840d035e0ca41c580970ac20a0c187864f0cc21ae40fa8021064a3fe21d0cb1915da2c0c59a8b3106ef114c281432981f60ef419d818912ce16cc291851d077614ac37640fb81f606841de4235964a050455540fb830606bc2aa83bd099e134436e8377012e06240c380fb046a1a2c35a866900b7016c19480a680b70fbc02d40fb81f608d636581f7875619fa07dc5b30d1e1ae435a83a101f503f62bd82350c4103ee19d867f081a3c740fb80fb08060eb460580fd00fd0dde1de84e7012e0cec189818708320b0c33f840d004a1e9c1d581f10d9616cc18e86b508060ddc58c8a7116062cdc1e3c5f715550dde37f837716650ef619d85b30cfe118c1d58518874324b448888a9126a23a4027888a872f03f4605438b9f36199c7b8828886ef01fc04083330f46077c33c8d7686db1b743078617077640d21a4c00106ae1d1a03cc07900e2113215cc2b90a2e0d2215cc5171aca15cc6ad420185721e9a020c6b90e45005e0208bf9002e331469f8d4d1a62080401680c91d75080669882011a7d0d262bf856f1abd042e16b810a865709fc00e430986120c86190831b06322772190ca03062a2aa218bca0513a60cbc4ee40cd96462c5c5548a6f02820332128c251166d0c465fb816319f5073e0e78f9c861326e457d8958860f1ae455f430588ca2b3c8528b0083db07b480a42e984aa0cf2006c0eb00190b96344869505d10b064b485cc817f031405f8bd4857b18ac317895a806700cc22240dd81ba1c72159ccf505ba364a149c6cd0d1e0b2a142c3a107360d52130cb0715a63e5c59c425d84ba09842b785771ac509762b4825c84d7073c16442619c02160c6b3425d8af215f46b24251964a13ec4dd423394923afc55b42319a32329c0ad8c1c82d73c5c276816a839b0acc0e641e58fd6331a0c9c7c7188d050e6048c8b02ce34d208bcca51a2e056c60d40fd81fa045c13782731799045e42d8bce81fb03f40ad80ff81fe09bc1398c3a81ff30fc1388d0481fb1ccc6448271186503ee07f823104660c42071c04500960f6a06dc5670c6213c441840198bd214c2005c00b22560c9c00c4083808a20b201dc0fd012610c455d40198032002c19d80830ab6036c8168e670075036e2ad81428033002c071801880df3e3c05781968033002c19d801905be01bc06d80830a463f944068129037610b43f2406f801601bc071ce67008a00ee25b86b7097200ea037c4b705be01bc24984950916002c19d81930aa6002c8018083101a14747f283f70fca19cc3b7849d01f60ef2037c00b0676066c005833b010612ac023848f093204d424b85d101c639748018e5d01ea3e3c36e866b021204640a782c1101a01bc01b8117037706ec382870315e906ee57686ff15d5045e6f58c9f1e26101420081671795038e005833b0106045c0cc8499091e14741de40838972002c1d38a290ab6002c19d86b701c60e9c816803a80df0204041807e801701bc881800b00de34e42d685ab0b66094438f851c83473b0440940fd886a024a037c00b068a068c09d825103060eac2d9852303ca1adc2d9851d08b21cb436e80fd08261edc29183bb0df211dc0bf81af029a214425482130e1e01f44b1828300de020403f87a30cf206ec041c403065a0ccc04141bb99a636541848d7680df0f9403781ba837f183430f83f480df10540df806e84a3002c1c3800b0642068211ac15b0965082676c84ed033907962d98181064214720dbc5b31ffd068e35b86ca82971d9c3a741439dca0f6a094c86f0e061c1456b40e5828e0af206cc6d52121030e340886681630c943bb409f8d1a10f204ec6530795024e576842d15a1022e59286ff1645022638186ff1601020e3828ab68103020c381808081072e6453c406980fa18e4805405b8116213a009c19b205a03d4015400b80b6004c049800b214e03a409c81070d6e01a404f884907f603c2034c13901ba0c941ca40138126016c00590a7096e12e435b834501b201a40c48185010e020c3af8ed91fce004c13082510112213442c8f1f04260a147ac40898186105c2ac8693095101a61a2805b05be024c00590a701d2036425c84b700d22134109828304c601fe0568a3f0dfe2902034c34500b60b7c049800b214e03a406c84b9096e11dc6a4863f01860f741f483fd0ab6201c0ce86f50232125c0fd90df1fee01fc1b280691922365c6d38da50252027413587ac80d30c9471e802103f2098c056886880b701a4044805b0016429c04987550d6e212404fc86d177d024e00590a71c39022602d800b074e01a43c28513088a035c2ad8f8f032901fe30a861f085101a6005805b00fe429c23b86b700d204e47c7810701d203943e2836f16b22e54091810d04123fb417a407f8db21adc1b780699aaa205a02dc5b300b6002c85380690eaa209c04440698b66002c034846300b60b9435b800b0dee209c40640698516022202dc00b074e01a42ad8807013e04ec070807d0a261adc02d8185016e105c00984a903461a6c22e86110d96084c10b81c080b7002c034809f01c2144c1dc83a70ab6201c09d807d1e821adc19583fd08ee067408c8497022e10a471680930c2a2114231880d07160c9403f903d063a) (q (ReplayFast.packedGroup 6 0x10435286b50d8e171407d86f30dfe06ec094883d1e562aa48218a02817700a42d98523060a09f405ac00d016a02de145815304b20d1205ac139020e0c9400f80a50fd900ee37986ab010100a6435803b002e04f4292802916062c9427a8f990e2220cc05b8aab016a3ebc05d40b789ea028c05ac5b3166d028e18c862b0d421b8a014c0a305ee033c00b803b1fca09f40c6818f001a16cc18380e9016a13b45ef819303ca00a41368121016e132c05e872f0e4e1e7c3a9833503520b5c6a140b797c62ff460980e7017e049205ac0a3019e3f94006831f10ae1e1a051c0cf002e00ec2b08fe504fa0634292800d0b6603942d98f9b01160c4c05a8786811702dc354808b0145033e0db80168077005c0c6800d09a615540a7814d09b63f9413e84ab106e033c58c8b031556114c01d83570b6603be5818b3709fe18ac18c86a11ec211aa01dc7d5120200ec3f240cf8b663f9413e80cf01cb13b45ef85bf01f5033e41b8fe504fa033c3228857212502d6189908f0169033e38e83250f0d03060ef814281773dcc50240b78dfe2c5a045c08b1c4201fa05ac313068d028e37f8aa8802f3e4400b40938d2e1a2c0604091a11e0512047cb17166e2aa45808b2f0d621b4c17e82a908a6168c3518e1480e301fc040807115522ccc2ea8a0280e301fc04086ff15562cd4236838880d712cc3ae81550c41005e00b800d0682033c10c83ab0d8e40b42d9912b014601c409a8139032e066c42b806b1452104420d90ad054a0c7c12d824d0e2a0eb404786dd080614745ef406b801a04d409c80710682086403590ad0d79023e1be80b50bfe0b941b2876b038901ae006819710ae066c72683410626086484e808f01220a0414c827f1f460eb4049806b000a0692035c13d075612ac36e83bb0c4a18f4213836707e6139c26a82a7016e01ac07d808116322cdc5818b3108a61ac43688e6f0d42206a035c3170d921b440358473043e03ec040864d0fde2cc43d1879907fe0f62035ca9700d62aaa05bc081016e2c5c59b8b2f15522c0450184530b461a8c09f40b78dfe2c641e38b028127148c0a587e501f6024a051c017006f0eac25f40178176033c0068017074e0f3c1dc8037026a04e40cd90ad083619f405182cb05a21a543fe40a3a2561c5434486ca806f04b400bc0bb019e003400b8037026a42b433e831f068100de00b80bb019e003401b81991c4602e403a84be806f003481680171dd602ec06787f7028e42b4121840d097e1ca415283a3063e3dd447c869b01ca16041aa402980fe0ccc040401781763bac067800d0146047409a8139032e066c856867d0682100c2d9900304b6094c07783ad0b8600dc7e280290e72005c3398820814702ec77580cf001a05440cb8199026202dc05141519dd602ec067800d205a16cc3fb8e4d033642b41218403081a12fc05782a5074603bc165880b0d36196a077d00304b60eb484b814a81470d042d980a30042054205dc0cf01760e9c51440bb819e00342d98eeb01de065c0cc8135023604c406a801f01f202ec14c8ed902a30eb4081828a81df3bac067800d0b661fdc726819b213a035414c84ed02d600147d18151075a03bc0d2c51d1e2d05ae0068341062600840678eeb0fee066c06a909d053209fc14e82810122393409e902d0b661c840a483ad0d961a3c35a81c10b7a04e416681f50e1605ac0e881a483eb1b743fb813d0956148c26b83eb20da07d20e0c5b30d961ad43e9868f062600843fb813d09560e8c1e281c103a207d60d2830f010200f66de803d19d506963e887b90d9202040dd86ff0f460ffc55587bd140a0aa43e0408f811e03540c5832b0175052e7f39060819f00341a240c18d321774709400d819e003201ec2d91b1d001e0608006805f09cc13a8d7a801b00340fb802e801b00347c8402f807a003401780e3035e052c185403d801a00bc07181af007a008420681a503021c920d2c5b3035e103423181030e4a37c40c280b90b7e100a01ec00d005e038c0d7803d029706042068724807b00bc0108fc70b66003407181af0cfe1034295846302060e74392884b017202dc0528297006a3bac201402f807a00bc09d80af023f1bac165406b8a722a1a01ec00d0b660084231810309be001470186731bf500be2d9806b06760034017814f018500be006833b00d604ec33f90cf015e14ac1c1839d018606040bf803d08c600840a4814d078a080423c814b0af61464364802f023e148c0fa84690bb60c4c234862107ce0d3c0ff871b0f1e01fc37f808115562cd417a81a483eb0c9427e406b8b6601aa061c00508f101ae006833b08c60084081851880431a34365400d819e01ac2af8555004206bc0c18189030e0c2c2d9833f027600341d5847510a2247449889111152214c49a88bb09f63e32006c00d0b6619fc295851d073a1082006c13b067e07d42d980c30a3e1d5433f839d00ea1a1400685bf0a12100c1d682551836058468b41f58b660a6414e83090e521d2428f8755001b37746e78d131b6a0034671406b8042060c29285b3012e19fc206852b08c60e741d5806b0d9616cc2318561035e062434784c50d72100c35a868b0d1e158436e833f054a19a429885d3080e431c26883bb06f600d455c406b87560e742d9833f09563a7414c83090d961ae435a806b06b607d4187c0fb0741) (ReplayFast.packedGroup 6 0xdac29c811d15223cec510826909ea0adc3ef84cd0ffe09d473d40938a8a2a2c1b1836b0a721aa40d8809101de293c54884531bce370c16b82d50f99006e3dc80930362006c189834080373abc090812906d6039c00d8a69076600ec3ef87bb0ffe1b9200dceaf02420dac7e1801a82531aa4594803b1c421c44522883f023a43241978a7482431aa45738e211456047452d82a901770cbc1814093817614e4049836b024206c4094413f8d723eac1b78fa4825315140778d5902e2055c0b681691bee347c6128caf02923de4695859e8243024c073836b0a72151435486d3036202440778a5f115e114c09089d7043e026c79d8a5306b243dc50c868d01f60d12090c3251ba9039e1b585390d520cbc864883d107234543ca8e728127151436e8947012229d419790c9107a20e43f98795034e2834073831306861f9c32e80930dfa049428481c304c1039e3ca8ef721d2291205dc5450dba1ee44778af10362024452d832f01760c4c18a856b06860d1c5158093051e088409284a515dd02ee19781b10b4a23bc2a286dd0242024c05d8aef024a27b47f1862f0f321df43eb880914563c14147829d053e039c33d4125864a075c28440bb95b2114c2d786a301760d2c782821f053227b2090c8ef0bc619d41c48a2b0cc61b3a08ec6b903620d142db80fb853a0a7c2c686cc81df1f4c1c08e0706fe117c142859e81cf163486e40918d7215140d8902d1f5612ec321907c80330034048801901ce2a74588814115c60ecc59083190c5603a600a8af881cf1bfc5878eaf15c2195c54d801714ca0cbc35586f3011f20e43ed907515ed006600c8b21153a0c6448d8af90a1a028c4148e27002e299c77b808f146d006637f8a9b002e299457b891715c215140d8808f146a006487b8511019e166c221858d01cb17bc0104019958e438c15489170c7627dc00c87991dee0c4c05b4019875e1ecc86a847d16360d5c00c40918122003206dc1d7220100ee299803a819f15147b540cd85521ac418c8829014e389c77b8a3c81772b645158aef08a608842d186a3069502de7c58f57068e12f42e340a790521f6441786d108ae13ec8274091836216a435a809105a61ac405d8f8b1eae3d7c1a284bd01061e4405b8f311f86029c57a8ab7167a2c2c5248b2d0552168c31486a309e21a1a053cfc30d62431475780a715162a445108aa3066613d422540a79f861ac4154832f06061bcc57e80a7164d02ee04882d30d6a06c42d483411f163d5c1898f5f068a12f43158791010602dc37f80bb15262a3455280bf8a6613aa05dc2a9011a13ec0a080bb0bee0a1c1968a2c81772b6c5828a310b46036a046caff011a28f2048c6b5036216a404883411f163d5c1898345097a005c0418791149e296c53c80b7143214e43548e2114d1024635a81b10b520d047c58f5706263d7c1a284bd002e020c05b86ff012102de36e8545091a066a048ca6b14ba29cc27d809121f5029e3518f50802f1ad47af8016811f3e2c7ab8642802f16fc00b832280371ab40828aa10b7d003600d800d1f0d023619681dc803716cc00d83ac81170ecc73b8ee880e3077c13d401b803600341588f7505621b3c18e822d05923e8c19f8217035e0a9200dc5b3003500ee0a0903e803700ec58c8aab00362cd4046808f14e100ee038801b011a022c292864b0dfe03ec01d86f3162e2ccc0668a03107a15543ff81bb0eca178c2f290da80e3006c046807116322aac5388b35011f0aa459b8b0309fe1dec41780a280e3006c046800d0d9a1a3c37f8aa914de2ccc07d807106260c8419f8f47051e0a6459787af147d01c6006801b011a1bfc07d80cd0c962ccc5378aa90d9e178c2508071005204f404782fd0b921e6450187ff0076204c85d86c880e32ccc5378a3f0aa201c40ef83251b0d02360068faa80831c7c53f40298206137a00dc6b5001a1b3200bc3250961003604b85b3075a16cc00d8b190052005c292800d09562cdc13e8b0309fe1a842298041016e281418d8f43106220bc3b987c308de04041458153012a38f4046831d166e281431b831b1556029c10f84e3048e1a6c1d240b78956010458184ff08a62cdc3508e231556028c41787c308de040405b404196062cdc35084ff0da2149428e86dd0aaa133c57680411e0602ec502404188a60bec41788290f96010453886b11cde0d9c1b58b350d6a177c34e8b31054e168c38b40bb8a3a133c36e8b0308a613fc59b8e23155603bc1ab84530d421b4417d80a3105e3df40208b3114e2168c05ac6b105522072053cb37164a094422b8b25155608d47ad879a81231c44419856681171aa43538b14803700a418585b3002e02442b0840d04fa00a4292800d00360c8405383b9011617f43338f650e7602e421140a78a3a103413e800d0a26029c1738f8f027217f425f82a5075601aa00dc51d002e1584014800d016a0ee4322801b016d02d6074851d04fa00a405a401b881a09f4117801b07e1024604880290615024600b86dd04fa149400680910b66192c37f8a03068a44ac01d8eeb008204142ff83ab009100ee37f8aa901f60204869803a812302ec1dd80170aaa20dc36e8029001a1914192834722560244284822f04aa0fd205dc0290616005c2aa864b0dba09f40148525001a16cc29183051d4202ec053828b0fda08bc1b7809f058e)))) (q (q (ReplayFast.packedGroup 6 0x1fe432087991e7e43fc3be86470152078c7dd4073801a06c4039403b87ae00ea039c019001a02ec7e780730a963db40d6802121b202bc38e86cb0d1e1d341ae40bb801a00642a5859f035a01c4071858d016602aa05bcad321862832055c19b0e8a0662051c65f0d6a17842a581b10126029c21d85210b36028c31340a78a9606c432f86b50bc216742cf8521070a1634051c5ef0d95024e0498f8b0cbe1ad42f085930c4e03940fe4093878206c432f86b50bc2152c212859f083e02cc2c683750bde00847ed81e70081024653c8ad7011a2842045c2a9149228d405d8a3a802b299453c8a1914d20cc40a0851a801f003400c85490dfe022c00680190a9606c40078a9d11962a4c00a90330876288c048831b13ca167c25e84bb0061024621d84530a1a1a8452886b1119618ac36886e3106220bc41487730f861f647b6859f154a12ac25e84bb08de040401889e5043a0a4411490270386056c16683cd054e404a018c3250b8e0d1a00ac8cb0362152c00a8313063627941a380b705420a8c2c686cf0d9a167c1d48efb03ae174a00aca831526114c28686a114a21ac40d8862b0a961b8c418882f105220cc3d987cb0fb21d4400a80b91f3640940cd89e5027a042404c903702fa2a94274906506ce10ac0498486802b2a4c350862b0a1a1b8c41887ff0ee62a0c4658a510362288c86189e5064a0d1c05b82a105460d8c2c685b8801f0c640078a6715f2143405188291c4e3bdc51b8f9b204a0de44fc400f863206c42a5800f20663e6c81290ad027a1fdc00a82a90d6200c4782828f011a27c422980e71f161694507408d843e13dc824403186322b0c4f4850d0146087c75240158632298452a89d90a1a028c782821f013220c41478773204d003e18c800f002a3efc04684fb006228c435080cd014500c6315814109f60aa418c8221065a42642fb905b0d3e1de43fd8b0504ee3d7c584401583621b740188f6d002900c635882a9006228c422980e70b4616945218a471e2a17a435a839e8063143c15483190c560bec110832d0c6a42642fb89f10d3e049458240158062289a007c319036218ac2a58a1b116222d453082210d42143422980a3105e20a43e187cb0fb2389c0538a6b028240dc00a830114aa0edc1da868305560ab421d800f0b3e1cf4255846f08d63f441ab848706ce3cfc87f846901223b62053c1b1014e3db452a40a794c2143405188310ee60c640d890c30122276204ec48702fa024e23383d281230c941a0404f8d86013a047c54b036240b405c8667011e07a4712853f12c1023e2a581b1205a409485681c501ea07aa045c00d00e3047400bc0170d7241f2027c74b022900ee17e8a1880632b0c2fd90b914a9006600687350031006e725837e8033003400c801b00622c8454e8ae30c560c6401d8b1102820ecc074403b963e16945908a9d063218ac3dc8ae315f20244350850d14ce1b8c35782a9106220a40738e2708a23bdc87b8a371592410c87489f88063006c00c800d0dfe2b8479480311d5e2c3c54d803b21960d641978a35023a299201dc08f161d00c62a286dd163a2a6c48b8ae103620244532803121ee144437e80cf0d1a1a5c2cd844306de07342c64031958e18b42d286570da62b1c1d78031146a43a44fb821f1cea069a018c32f044201c200dc019003600c459f8af5129e2adc01d804f165900ee1b586530d5a169422b8533076600ec3ef87dd0f761ffc3e5840b081210cc3b28483091219c421785e70e3213c406c872b044602aa027c01b0062006400686dd156e2cfc048870714f2210c3ad804f16160bec189831514221424092834303862cf42fa8a48809f2adc0d885450dba254c57a804f0f323bdc5248f05053a0a7c07d858d0d1a1b3c2cf90f70891013e3b987ff151e1d9473d86750cde2cf417d8125039609045084031801a006400d87b900622a341b1808b009e2a92045c36b0d5a169431586d10115013e0188363151a18ac17d86dd15260244350850d14a2013c7d786e313ca0c4c09283430a122ac451181c30b69013e229836b0d5a20c441787ff0f961dec3b28e7b05b6178c79c8486806300c4027809d0125022e27d808a813b1ab42d283190c563efc05380bf0552039c57f809d1dbe43ea073c6d10d4214347c080a2817f29ac05f8a60814f1ae408e907c811714cc87d808b1a2a1f7a049c3190c5640a459584eb1611013e5798ae90d5a13ec56d86a10146029c15382a914ba04142df86b9023a07ca018c031009e169436e87b905f60244049850d014620c441787ff0ef62a3c3b282a914e6178c092802113b243dc8218a54812716942a286dd063218ac36882fb14c20aa40498b05024a27c410f809d0ff61e547078301027a20141d78ac2813b24243b28e7b0bc6077c36786631461024e18c862b0d3e2a3c3fd87950e1a3bdc3718a31121206c4273859d0b360e9c321404f8a8a0c6431586d10362024453b8b090d620aa4350850d08a61b8c418882f10521ecc40e8e270c061804180813d100a065c56a8131085a0f540aa815b169100c618c862b15e6024452e8adb05521a84286877b0061006e37f8019001a1ee400d8a8b06c6024c55183b306d614e446286a90da606c40738a4f009e28841a08f05064a0a7414f89e30b1a18bc36786070bc6345404e87df08562ad42d040e788ae) (q (ReplayFast.packedGroup 6 0x355a074c133098200c42c5842b09ce03a44e28521134610ec325899b076614dc77a87df0f761f5c2048367093e1b3c4d585e306d627041a285e9051e26f4314867a81d304cc018842b024a10ec7c484c10a761b3c2f186ff134a2674705864d0c561f7c27587d706263a6433d4001800203a2035c00100d5016e000805a827f000409f4157800208320a8c0010e450536000824e813f000404f414b80020dba0a4c0011fc1051e000849a828b000424e40f1800203c20a1c0010c4904e6000869c8267158c7c98014824f3e2400a412589821482082c353054900c60828511024e00c44d881250a221bfc4d94031824a00c2096c2a91f5625ea018c12709ce3e8c01889c5134611541c9859f1356260c354854b1336112c1978fab12f100c6093859f0dfe04b40188547135900c631585250daa152c4ce83b31c161f7c3668f8b0d4a00c44e1412d8dfe2692094c5630a8e0052093c5631d1e0052092c54d0b3d036606c8c1c817f0bdc05f401b9c0e006a020c5550081048619281ce822b1ab43e641058b3e1514290400182421a2c000860b0dd204143098114824306c409040018242446409d800b0002165c0964001a232002c093860b0dce04143458613022a182c373800106ae206409081050c26164437d829b0249049e09081050d16184c2ca86f710d5049630d869709ba3c4429d8bc6824344ac1a2400b896a002a08ac6f7101904168818115223204e41d581050d32169c2d484bf00160b2410b9104822b446434c85a70b52402c88241099d6a02fc7664105a23212d4080c563002903ee2d9852081eb207c5b78b5b02ca2d92077ce571f3a0074361909e81d31a3c157848c81cf155c28e40e5871a3982071c68f10a9037669f82d91a61036665381671aa5032e065825f19c20b646c340d799ce31646dc8d8b000e367a067c167185503366b88da10476306a065c25f05ae0b5466540c18f42218466f40a5814a344205dcdb51a22058460940b798d2321c16e8c9680ef01dc64d40b385aa3342057cc2102ce32aa053c61b06d901ce60b80731a25029665f8c411a1a001c68340a39932028c0b1815f17b5028e5f6817518e102763f687f102f20c42021c0d70085026623483e68087105c0214093897212dc03e40918bda0b3a047c127198502362188aee81170d240df80f080ef35140b38c1480e7056c64e406b82661232034c39b0f09013e277850115fd012e277828c80870e6c226403b8be20d6a01cd039007205bc0ac8bec807333e40b18bf480630dac3194015800600540064019a0fe3bba00ac1b11f45004e3308288800716cc001400f9f5616fc25584848007003400c8549001e000c00c800d156e004c8198a8101722a6c354854b03623e6c81289e3215a04f404c810901ea0054274906500962a441b3842b087e023c229850b015601dc2cc8e4306820a3c80a8313043641243b887750f961d443da809c802b231455190f108ae14d42c090a109f1004e0078003001a006455b8a21002600541b1843b03622a6c462854b00e206b45278f6d0b3a167c19981df1546139c25d851b006204f446780430166178c31e858d03aa170a00ac43b077223142a585a90cbe0e1479f8371002a029a009ca9b156e2884548803b06c62a040d88659118a01c4527833303be004c55186dd007210fc03486cf0942178c86c88250bba200c0188713153e202409289e280732a6c32c8a911502152c0388a4f0666004c55183c100760d8c0ef81b1118a167c0d684bb0062173c467804306ce178c81080390b1a39f42e085c30a7a08541ae4031918a200c38988090062278a01dca9115022a6c32c8071149e0ccc00980931545004e35485351e89000e00680030a920062001c00f00320034001803b0025012e27483750096409438f822b03d9004e0d890330026148405c854b0b3612f4055401389d2012c1b38013087e10ac81981b11f364094049813d1e0a190c1a086cf051e0c4c07d85e31caa1a9480a821b0122013c32885cb0ff639fc3ca88111ce601ca027ca7515a6023450640138172152c74d9065077e0f0c0d8902521e2004a01dc01900060034027808e80733f9c38e8038802b1444402869109da0fca001c00d0032003c2a580a300d6110421d80031e22148403880bf002a0aa404580bb04423b2c0ef85150b2e12f401d80af020e009400f81f91a0e34d40aa80a5181102be0a9828b06263f9c80e82e2807743c406e80af03f2050a001c00d0362003c006801900d601c405f843b0856028c001854b00d2166c27386cf0942178c86c8341027a0c4c05b8a49146a224c5128a19148a3c9c794803b0c5a1e6475487ff0fae2104409867b0de60da4240832505c22734065817a816f0c4c09e822105fe1e643b987ff064a030446780b68183294c86189d6817f3adc119407394a618b433d40698b2607f4010859309c212f4057843b01ba05342a59019087e11041098069112a22bc481894711ba142c060406b801a006400780730362028c2a580710b3a139c00a806b011502ee58e8b3f06062ca2035c32d0a961674290859f0976139c0d680e3017602cc2c6803900d608642f1834706263bdc3cc87ff119e2c7459f87e1165101ae01886cb1db21a3c035874d0262065a01cc03907b502ce0599021007300e40ca40bb865a152c2cf813d038a) (ReplayFast.packedGroup 6 0x2a32039c6f1179101367b7827f0cb900fe00a8ed9009a067c01f404d802a3b647f3804d19fa06240c28d27203e1afc85781210362001405c80ee809b005476c830d1fce01347ce90af0242395c26c8255000603bc346833d0ac602e470c8189000a37246f88dad0b0a33d2026c0151db2061401fc2e91f3900b67f383b91db20c94043841d029a064c0934015802a00b467e8073013a344409582c71a02081c1618bf1018a2d8c01f82ef0f1e1e343ab81a90ac6345c05d8d27032232fc2df80a3009a12bc692809f02fa051468d83911a5102ee67e8b630a4a15c40cb8d2501da052c35c8fb6807f00540398d111a2e0b5c7c78cbe805b00540398f8f1a2e32fc01682d71a2100b60638073026e034c0d88189017600546938f8f1a2232fc01f8bf1005a048c086848108f6347469280430e5208bc69081fb1a360324072410d997e048c68b80a30222007472b84d90d861d0c002876d01720bbc11f82071a01031e0398137002a2d8c7c78cbf1a2e11dc06381511a220b5c051c12302221d0c3b68e4705de092468680a31a0e09fc09640eb83f6344409182d705e5028e10382c71a0100e66c680c119d20b646dd4015807201cc60d81551aa23e3c67480eb02c2373c1638dbb01460b646c680731f1e33a4091803f026e034c0c48df1002a043419d8d71040e306c0978da0802b2e9c23b847b090200546f68de50ae6052c1ce85d906fe105c6f4412f8e820aec1c18675042637ca051c03900e6306c7c78ce902c2373c6dd8123058e35c410380eb1fe100e6051809d00e60b1c01c8149040e042c7c7812e829334b40aa8c02825f2fa40aa8cc68017002c7c440a380e6062405d80a2818f1a340a440bb8dba137c3468146814706240c281a50de20c2c0d8807302b215bc0d880c70146304c5ca80bb1b2e0b1c16183251ada08ec6e3817d025e36fc6e585c50991056600682df046904be04f8144818f06c4063833b025e03ac16b8158825f056c5f440c78ec2068c19f82c705860c94101810b16b2335c66480c7047605dc0978cf3013e05f40a285c50b62076a0bbc10b02ee0b4c43081a705e906b61d58212834f1e2c3c7875b0f02081414a81b50cea09b47aa8cf682ef0c9417787890ec60ce419b826d028205dc38289fe821703ac16b81231fde042a0d2cc2d19ea05846ed833b02e736b42c28dc882b7058467140a3867602ea039c28b02e601cc19d903d0146045c2c2818502b501ce039884702c22f8a0adcc6d02b62fa20b9cc7517e205cc039828b0676061481e80a3022e19dc65f41a397d2303c5f88c1b0b0a304a0cac5910cfd064e15a82c880630f7c01883ce82d70e9c2cb867e82cb16cc0b283ac814305ac112864504ce099405081d300c1019e2d9899a80cb01940188066827316cc4d58195032626b404b8138832b1c144d441398a9a06c409c859a832716cc37f89aa82ef28e414889fa82df05bc5118177143e16cc3808a2082ef05dc2b181930006058a0c9c1b100de12d41f1416f82de1cd450f41778b6628820b7c5b302dd05463628150827306c416f809700610046008813882eb00440ba416d802205b2093c011024d0496008812480df00440374031802200c2048c0110121024e008809280a700440294041802201020b5c01102ed059e008854e8253004423a40dd80221c9206cc0110c7102ce008861c811f004422e407d8022171a033c0110b1d0196008858c80c70044230402b802200aa030c01100f9011e023879d01b9011e0478cc4808b036403b82d701650046032801100c601140308047094d018603085b3086e0196008816680c7065400640618252064a008c16b0b6600442ae8436802316cc00884c3086d00462d9806300c20194033880700220c7472c8619086d033e6b280cf196d06562b185b3086d064e0c985b310b9064e0c986ff10c5064e39a870510a5063e2bb8d40827318e409c418d8c8a089c0a1417b8a4e05ea0bec00b045d021623d856d0109008e01183510fa902f606280bd189105ee0a084ef1c2d05ae25a854702d505c6357817082f338ec0dc8e650bb505d61d590e500f905c632a81df0d7505be3828a2082db00c42cd412d842204b20b5c0471e5d05a616f8167812e3e1a0b2c2df001902262d9808881b7154c2a3855d164a156c57685250dae16cc59b8b030d4211542798e0b0fba1c44419805f140a42bc53882a91f062cd406d8b312046159a01bc2af1f563bac787803682c716cc11b882b12d5056609181c905e104b638482ec80df01bc01884bd0976005c092c5d1068901be7d18031097a12ec25a858909ce0d142e387350202049405585bd037a01bc3a641258dc2049437f9122824b1bfc09241278b020dcc01540e982620b2a02ace930ac642bc00140318b6600c402a858b1f21015601884e701d2015409389b10a2204b44e289a3057e3eac21589911336260c4bc832f02b23e4c4d54159875e195c8648539107a1ecc3dd83d1081226f41b58f5f138104b6093805501d226c44e280310b160afc7d5898312f21b3c25085e314fe04f40968f8b138104b619790bd12e23e6c274895b06ce068c2a141278ac6049a092c9ad134a25ec2fb898480ab3e2437f810101d200c421589b3134a26b431582bf130a114c35086d11f5604b44bd8f8b0d9e270c2f186491f06204402a40af815e))) (q (ReplayFast.packedGroup 6 0x1a43f485870e0a023438180c7018a030c1bb80d280d320d43d58705010e15940638069018500d680b80350db61acc0a540358002038c00f819d0f4e0c74192800d045e0044163806b0202158401a80950e0a024a04ac137072a068a049c3b907920ff404a83f908fe021c62d8d17019a0baa01ac3fd002200047d981a30e0a144c01a80872146024c28c403598b6345c066803505d50406071819d013e1b7470c84e3028a103c28c401f813e06240c08101003e003400184df1f221c0c027401f8b66007a036c5b300d902762d9809c80b316cc02c410d8b66448a046c5b3011902fe2d980be821716cc7d340298b6600a2084c5b32061021e2d98086820f16cc15e41058b6606ea03fc5b300fd02b62d980ac810316cc04040098b660022081c5b303dd03fe2d9810281eb16cc0e340f38b6613fa078c5b31e4903be2d98f1081db16cc59e40eb8b6629a2074c5b31361039e2d9895a81cb16cc4bc40e18b66260a06fc5b3138103662d9899081a716cc58540d18b662aa2065c5b3162d03262d98a48818f16cc59040c58b662cfa061c5b315e903062d98ad6816f16cc50840b58b662cb2058c5b31405029e2d98f25164102862d989a2812704ec0d6405f905e017a047c181000501ae2d9846280d316cc5248a7906be2cfa032c1e11aa6160c6f740638d460132015c02b016101862d989c480a70ea40708060805f00bc047402380ca008a00fc09f0205004e00581ab035e1adc36686cb012605d410b80b4800302ec00f81ab0002004c09882cc802706ac00080131e0d00ae07f8d0304ea30f200fc0b7030a00440098283005605fc0c381b1035606bc029802f02c6046c07c801f0262029c71f8327020616ea029c1ab023603dc09882cb02fe0c2c0d5811b01f206c400681850022004c141802b030e0c9c7c880531f8e0284160832d0101014e0bf81871f2206ac08d80f9036200a40024013830a05fc0c381b1002206ac0d7803f016e01ac19280bb0262046c0008025003e0b3410787091cc638ec0ec805312ce004c2f5835b0b82188c034839900c610a406140bb801600fa035cf351ece19ac03540b78362046401b40a7800203a2015c02b007d01ce2d9875880d71ea408d402b82fe061c0d88327016e00ac40680b700d60eec0d780a7036205fc19385231f1e01ca035c1b1030e05fc05b86dd09ca3a14346803700d500ae37c802b1d4502de0c38f910362002c00683270eb206ac005800103620034192818502fe061c00880370262046c166801f01463fe41418397014208c2017c02f189a09bc62940a1814214bc51940b583261062058c0ff1a1101a603484290889028651e8527146d02764c989c4811f363c6d1827118b9021e0848232809b1b5c05a4043841e05e2000c695000100fe19f8341002306c419d8011055e0d4c3bf800d1f4a04dc2df813f010a061c11e4011802206c42d9803f0101004619d81b1009a0b4c0088299025a3ea4047804305be04c409b8463020e005407980e70205010e00881b1009a04dc19d82d3053204b432e8fa9011e010c164824b04ae3e3c2318107002a009c07981030a3a010436e84d102ae175c0a14011813a021c0d8804d05a60cec01f85b300860b2405180a106121c0c00840a38946394a050cf8f0195027606f833b045a3dcc1588104811f405c02640878b6606c401f880c810b02cc0b386ce80e7118c08b406d80b22cd437f8b3280b31c0c3828b3e809b0cec08f8129052500fe359803f1f0d010e2ba868f007f04a436540398e0a1c0c016c5b3156d00ae3468102804716cc71c880c803702dc00d8c8905b231aa00dc2d705aa319a00ac0c10071004688d89e506322842001c0151db20c9400a8ed91fce021c06880730022006c0cb80031a2e373c6748df102ba32940118f590056014c0e985d3028d00ae21c88591bd20e8c0428dec80473b6414c833e8007005476c8fe70c8a00fc0398011003600b40cb81ab0362008c1868087000632fc693802b010e03447f38f590806010c3af843910b234841d1856d1a49010e0758d110a4e14bc1624003802a00fc03980110036065c011808701a23f9c0018ce31bb6010c7ac804d00a607ec0858db4809b10e442c8dd7074602146ec40439bb63b647f38645005a065c0d581b1010e00ae05c804d00560282016cf67216601b47ac8e3b21a1008e7f3901f003706241a04003802a00fc03980111db201641868fe70c8a000c1a08189036206ac00d80b905320134050802303620624377808700570014016808f1c55008e0b98cf480371bbc0848701080500460c28f8f02a5000e1a082f902ba01cc01f80151db20c347f38645010e03440c481b10022000c04e80b10e72028c02180231caa036401590f901720894868801b0cca17642e680f10c0902c67b7804d0259028e76c830d0312004404e8fe70146051c0588cb903e23cb42e640a38c8a1a3c87c822521a2393c02b8178813b01b452885cd056501b68598ea71eb100460c48ed9010e00b435b806d002100b60d881891db23f9c322808701a2010c01180110d8200b47ac8e5f053208948688f1f216900b676c8fe7077210740c6802c80230364008826b011d008e1a6802280e7005476c830d0d121a4c36d86dd16c62e9c07a8b9f05f206240c281b1179201cc11a8aa5047a173429484a9082e) (q (ReplayFast.packedGroup 6 0x164082852d0eca0dac40087cf1c5e0072001c03f02d2008400080190d9a1ad400886cf0052003400383250616000c04087050e060164009801700fe02fc013821f0045000e05c802480030084002800d00061b3c80581ab00a6000416680290d9a015c0b4800700d602043d18015086206847e38104800700fc00780028027004c5028705016d001e01f831d02d20c94007802b005202ec0018345001a0b34002817f0356060c0c080a30d9e0a0c00d900b00a6001c3828086805700fc0079017068900a60148055004100a60028faa80271bfc00940098052017c004402982d23e4c4354007800e15b406b400799ca362462b8d9d000e36da013c0b705220322012c667216d008e7da8170803b02240694017802e007200fc023003e032a011c6ff0e0a2c62010c03f001e0d1200fc703018d000e1a285750016000a00ec0391555005e381802480271c0c058400f801e1c0c013400f82d2004c007831d1556036c006400f82d200740078f5f051e0c4c382832501da02dc18e800b1f1600b4255821f0dae031c03985a301a600dc07986a308a6020435882a9009a1c5c3b887970f7e09148348300801f05a44358169003a1c1419280b700da19240098525051e0c4c18e800b005a031c36b821f0d5a003c05a8555006e030c04084310136030400f81090cf6203c00b401f818e030c1b58525006600ec1bf80d31bc6370422982d705aa0452007c457009605ec0a087c90fc6003c75487ef01010076315862f064a02da00bc5530aaa031c3b280c28027004400b866b1e6a01747388325213a004c33e80d521cd005e013800b00220c9400b819b032e400c00f810f003a02040208047004615dc7f28044803f004400b819b064a009c15c8021003d005e00580270022005c801818b0052097415c806500463eac36785750d9a3e3c1d482cd00ae00c401585830aee033a015c20b005601dc05780cf17fe34dc641873f071e0b5405e8792805715bc0c78d3305aa0202014c0370fed008e0d0814f0011005e19280270022066400b8135057200860108078802f00440cc800b002e046c09880f701f2008c3a685bc804700a4008819900f601d404280d50022008c76c80ff051500a614c802900f9005e008819901aa00ac0248016805700440cc802904fe005a014c32500e9009e005800c802f3c1c35c80170105009637f80d0804302e433e401f81661b3a009c2df00ba19f405540058026000e00181b10049000e00c81af003e000c0158005007e04ec04680010b7e009c0088189050606c4206816b0cfe0eac1ad80210d960ec434485610cd20eec804805b01f900160158003000200640d781b100523e44002803f064a08240d085ba805300ac0d880288057000c00c81af000216fc01381b1001a00440c181811f2205ac00d87050ae6029c07887a30a5a297200dc2830035000e0d781b100a2000a00dc02f0159000e00c81af000216fc0138011214642cc5a581b1001a006c0c480350056000c27780f50a0e013c0818087007a03aa01ac0190362003400d8189005300a433f868d0fe900ae0d881a0803706bc00085bf004e00448518b4b036206742aa801b034200d200dc4ef10ca141c01580eb02be006a01ac015014a098c50a814102dd007e0218019035e00d400880010b7e009c85181b1001a144c030810b0a0a000c00f4061835e06c4028c1830302103406e404383620e1a01ac043036206bc2238001003200442df802700d60e1c01a801e808706bc0008019036200442df8027050600d60358387011d009e09d81ad004e010c1078728804f1bac16640178aea0eac375400982720024192803e8013022c43580710012022c4ae810d002e022c4bd8069043e01840d8806f134a009c01a809d0f2e41e43f783bb20c5005e045886a8013022c43580170dfe039c0338093014201a4072832f219220ec10f80510a72114c048836b01be3d7c0318008812714e435480a108a6024c41d87cb001d024e29c86a900d20d6408e816280a30cbc2fc8e72802f1bfc00b806901ce087c32581070a96024c06c80e90a6a028407780fb07da2f14028409388761bfc00b80e900d208e421d84570a6a039c3548477095602840d8859d09ce024c04a83671cde1f243e587db1076131c1ac813d204a058a04ac43b1e7e43fc76c8468812712f425d843b043e394405480931e7e199c0b1833106b239a413c40939fb20d347ef808308f1024641d87cb08a61aa479d8e6f01be12ac7c5401783621bfc048816300d2150423b816d002e039425e80e703620cc42a0821f015600fc054831304f23bcc77b40918a8211dc274906503624094856839b02da1fdc08981248117022c39a870502c9022e85980670e6a059475680df08621acc4c480e90e6212b405040638b46018a034c08b02ca01a439a8984811b1ad404886ca81171c1407040698dfe038202fc31d007d0106023857d002900d603086a100be009e4bd82a9134a114c03086a1004e01343bd85a313863d744df402780c21ad435c89c312f60aa43bd4019803206cc13e401983620064012c165012e01ca00fc769002a098c3d84019807e06c400f82c7013e12ac09b819f002208bc0068325063a00d4273841903423f941c380ff072a06540b584910032009c012808b0082155c29283ab007611a404c85db0d4a) (ReplayFast.packedGroup 1 0x4813300021a3401080050d99000601f800b0042000400c86cd0d6a1a9436785e3000600340b48705003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21955 : (runProg 6 (evenMask 217) (s21955,get4 s21955 0) p21955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h56 h64 h78 h79 h90 h95 h96 h106 h120 h124
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21955 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3791,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),Z5172,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1982,Z6791,Z1982,Z1982⟩,⟨(R u53 Z2731 53),Z7843,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4198,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,Z5530,Z1165,Z1165⟩,⟨Z2207,Z7078,Z2207,Z2207⟩,(R u57 Z2921 57)⟩,⟨⟨Z440,(R Z4582 u106 106),Z440,Z440⟩,⟨Z1472,(R Z5772 u106 106),Z1472,Z1472⟩,⟨Z2361,Z7316,Z2361,Z2361⟩,(R u64 Z3267 64)⟩,⟨⟨(R u79 Z733 79),(R Z4821 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1817,Z6442,Z1817,Z1817⟩,⟨Z2472,(R Z7582 u92 92),Z2472,Z2472⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z5233,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2025,Z6860,Z2025,Z2025⟩,(R u117 Z2750 117)⟩,⟨⟨Z270,(R Z4329 u106 106),Z270,Z270⟩,⟨(R u96 Z1219 96),Z5561,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2237,(R Z7139 u95 95),Z2237,Z2237⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z551 4),Z4629,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1530 96),Z5816,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7384,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3375⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4861 u78 78) u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1857 68),Z6560,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2506 u128 128),(R Z7656 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z5297,Z1098,Z1098⟩,⟨Z2065,Z6928,Z2065,Z2065⟩,(R u117 Z2787 117)⟩,⟨⟨(R u4 Z340 4),Z4413,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1319 90),(R Z5670 u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2295,Z7189,Z2295,Z2295⟩,(R u121 Z3039 121)⟩,⟨⟨Z609,Z4692,Z609,Z609⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z5998,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨Z2429,(R Z7439 u92 92),Z2429,Z2429⟩,Z3427⟩,⟨⟨Z859,(R Z4896 u78 78),Z859,Z859⟩,⟨(R u117 Z1911 117),Z6664,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2607 u122 122),(R Z7712 u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4046 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1122,(R Z5472 u106 106),Z1122,Z1122⟩,⟨(R u121 Z2128 121),Z7031,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z378 68),Z4510,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1364,Z5723,Z1364,Z1364⟩,⟨Z2345,(R Z7248 u95 95),Z2345,Z2345⟩,Z3158⟩,⟨⟨Z660,(R Z4772 u78 78),Z660,Z660⟩,⟨(R Z1762 u106 106),Z6272,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2448,Z7477,Z2448,Z2448⟩,Z3495⟩,⟨⟨Z938,Z5110,Z938,Z938⟩,⟨Z1962,Z6742,Z1962,Z1962⟩,⟨Z2665,(R Z7773 u95 95),Z2665,Z2665⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z5181,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1998,Z6814,Z1998,Z1998⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z206 65),Z4221,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1179 u95 95),Z5537,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2215,(R Z7098 u95 95),Z2215,Z2215⟩,(R u121 Z2935 121)⟩,⟨⟨Z493,(R Z4588 u106 106),Z493,Z493⟩,⟨(R Z1495 u95 95),(R Z5782 u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2365,(R Z7334 u95 95),Z2365,Z2365⟩,Z3317⟩,⟨⟨(R u79 Z740 79),(R (R Z4839 u78 78) u106 106),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1827 4),Z6478,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2481,(R Z7599 u95 95),Z2481,Z2481⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z5261,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2029,Z6872,Z2029,Z2029⟩,(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨Z281,Z4344,Z281,Z281⟩,⟨(R u57 Z1248 57),Z5570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,(R Z7143 u95 95),Z2241,Z2241⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z560 4),Z4646,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1541 96),Z5830,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2403,Z7393,Z2403,Z2403⟩,Z3384⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4869 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1863 68),(R Z6594 u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7674,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,Z5312,Z1102,Z1102⟩,⟨(R Z2079 u120 120),Z6943,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u4 Z347 4),Z4418,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z5679,(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨Z2319,Z7211,Z2319,Z2319⟩,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R u79 Z638 79),Z4705,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1659,Z6109,Z1659,Z1659⟩,⟨Z2435,(R Z7453 u95 95),Z2435,Z2435⟩,Z3445⟩,⟨⟨Z887,Z5059,Z887,Z887⟩,⟨Z1924,Z6692,Z1924,Z1924⟩,⟨Z2613,(R Z7727 u92 92),Z2613,Z2613⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4134,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,Z5486,Z1127,Z1127⟩,⟨Z2154,(R Z7042 u92 92),Z2154,Z2154⟩,(R Z2857 u120 120)⟩,⟨⟨(R u1 Z392 1),Z4528,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5731,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2349,(R Z7261 u95 95),Z2349,Z2349⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z664,(R Z4776 u78 78),Z664,Z664⟩,⟨Z1773,(R Z6316 u95 95),Z1773,Z1773⟩,⟨(R u64 Z2457 64),Z7484,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3503⟩,⟨⟨Z948,Z5137,Z948,Z948⟩,⟨Z1966,Z6760,Z1966,Z1966⟩,⟨(R u124 Z2694 124),(R Z7783 u95 95),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5192,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,Z6827,Z2007,Z2007⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z213 65),Z4246,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u56 Z1186 56),(R Z5549 u106 106),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2220,Z7114,Z2220,Z2220⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z518 u15 15),Z4596,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1499 u95 95),Z5795,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2376,(R Z7349 u92 92),Z2376,Z2376⟩,Z3337⟩,⟨⟨(R u79 Z749 79),(R Z4847 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1834 4),(R Z6502 u92 92),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2487,Z7619,Z2487,Z2487⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5276 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u56 Z2038 56),Z6888,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u53 Z2758 53)⟩,⟨⟨(R Z306 u15 15),Z4365,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5576,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2264,Z7159,Z2264,Z2264⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z574 68),Z4668,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1568,Z5842,Z1568,Z1568⟩,⟨Z2409,(R Z7414 u95 95),Z2409,Z2409⟩,Z3412⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4881 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u53 Z1879 53),Z6614,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2576,Z7685,Z2576,Z2576⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4017 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1110,Z5430,Z1110,Z1110⟩,⟨Z2083,Z6978,Z2083,Z2083⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z361 68),Z4477,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z5692,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨Z2323,Z7224,Z2323,Z2323⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z650 u78 78),Z4730,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1698 65),(R Z6190 u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2439,(R Z7457 u95 95),Z2439,Z2439⟩,Z3456⟩,⟨⟨(R u90 Z899 90),Z5088,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1945,Z6724,Z1945,Z1945⟩,⟨Z2645,(R Z7739 u95 95),Z2645,Z2645⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4165,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z5493,Z1135,Z1135⟩,⟨Z2160,(R Z7057 u92 92),Z2160,Z2160⟩,(R u56 Z2871 56)⟩,⟨⟨(R u65 Z421 65),Z4549,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),Z5745,(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨Z2353,Z7281,Z2353,Z2353⟩,(R u64 Z3221 64)⟩,⟨⟨Z668,(R Z4782 u78 78),Z668,Z668⟩,⟨Z1797,Z6340,Z1797,Z1797⟩,⟨Z2461,(R Z7535 u95 95),Z2461,Z2461⟩,Z3530⟩,⟨⟨Z964,(R Z5156 u106 106),Z964,Z964⟩,⟨Z1971,Z6775,Z1971,Z1971⟩,⟨(R u124 Z2706 124),(R Z7791 u95 95),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z5220,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2012,(R Z6850 u95 95),Z2012,Z2012⟩,(R u117 Z2745 117)⟩,⟨⟨Z248,Z4250,Z248,Z248⟩,⟨(R u96 Z1210 96),Z5554,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2225,(R Z7124 u92 92),Z2225,Z2225⟩,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z538 79),Z4617,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1510,Z5801,Z1510,Z1510⟩,⟨(R Z2395 u106 106),(R Z7367 u95 95),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3353⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4852 u78 78),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u68 Z1848 68),(R Z6534 u95 95),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2501 u128 128),(R Z7641 u92 92),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1084,Z5285,Z1084,Z1084⟩,⟨Z2057,Z6913,Z2057,Z2057⟩,(R u53 Z2763 53)⟩,⟨⟨(R u79 Z327 79),Z4389,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 Z1276 121),Z5656,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2278 124),Z7167,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u68 Z587 68),Z4685,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5855,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2418,(R Z7425 u95 95),Z2418,Z2418⟩,Z3418⟩,⟨⟨(R u65 Z840 65),(R Z4887 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1900 117),Z6638,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2584,(R (R Z7700 u92 92) u95 95),Z2584,Z2584⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4041 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,Z5457,Z1116,Z1116⟩,⟨(R u121 Z2121 121),(R Z7004 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z371 68),Z4505,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,(R Z5715 u106 106),Z1349,Z1349⟩,⟨Z2334,Z7236,Z2334,Z2334⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z656,(R Z4761 u78 78),Z656,Z656⟩,⟨Z1729,Z6220,Z1729,Z1729⟩,⟨Z2444,Z7471,Z2444,Z2444⟩,Z3488⟩,⟨⟨Z913,Z5101,Z913,Z913⟩,⟨Z1950,Z6733,Z1950,Z1950⟩,⟨Z2659,Z7759,Z2659,Z2659⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4170,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,Z5508,Z1153,Z1153⟩,⟨Z2194,(R Z7071 u92 92),Z2194,Z2194⟩,(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨(R u65 Z428 65),(R Z4558 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,(R Z5760 u106 106),Z1450,Z1450⟩,⟨Z2357,(R Z7296 u92 92),Z2357,Z2357⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z672,(R Z4811 u78 78),Z672,Z672⟩,⟨Z1813,(R Z6406 u92 92),Z1813,Z1813⟩,⟨(R u64 Z2466 64),Z7574,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3538⟩,⟨⟨Z969,Z5164,Z969,Z969⟩,⟨Z1975,(R Z6784 u95 95),Z1975,Z1975⟩,⟨(R u53 Z2724 53),Z7834,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),Z5176,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,Z6802,Z1984,Z1984⟩,⟨(R u53 Z2732 53),Z7849,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4209,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1176 u95 95),Z5531,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2210,Z7079,Z2210,Z2210⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z461 u26 26),(R Z4584 u106 106),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1473,(R Z5773 u106 106),Z1473,Z1473⟩,⟨Z2362,Z7320,Z2362,Z2362⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u79 Z735 79),(R Z4824 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1818,Z6462,Z1818,Z1818⟩,⟨(R u64 Z2473 64),(R Z7584 u92 92),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),Z5234,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2026,Z6865,Z2026,Z2026⟩,(R u117 Z2751 117)⟩,⟨⟨(R Z275 u78 78),(R Z4332 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1222 96),Z5564,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2238,(R Z7140 u95 95),Z2238,Z2238⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z554 4),Z4641,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u90 Z1533 90),Z5821,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7386,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3376⟩,⟨⟨(R Z780 u15 15),(R (R Z4866 u78 78) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1859 68),(R Z6570 u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7657 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3888,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,Z5302,Z1099,Z1099⟩,⟨Z2071,Z6933,Z2071,Z2071⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z341 4),Z4414,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1320 90),(R Z5671 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2299,(R Z7191 u92 92),Z2299,Z2299⟩,(R u121 Z3040 121)⟩,⟨⟨(R Z621 u15 15),Z4701,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6050,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2430,(R Z7440 u92 92),Z2430,Z2430⟩,Z3428⟩,⟨⟨Z864,(R Z4897 u78 78),Z864,Z864⟩,⟨(R u117 Z1913 117),Z6666,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2608 u122 122),(R Z7715 u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4048 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1123,Z5474,Z1123,Z1123⟩,⟨Z2148,Z7032,Z2148,Z2148⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z379 68),(R Z4513 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1367,Z5724,Z1367,Z1367⟩,⟨Z2346,Z7253,Z2346,Z2346⟩,Z3183⟩,⟨⟨Z661,(R Z4773 u78 78),Z661,Z661⟩,⟨(R Z1763 u106 106),Z6280,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2454,Z7479,Z2454,Z2454⟩,Z3498⟩,⟨⟨Z940,Z5113,Z940,Z940⟩,⟨Z1963,Z6744,Z1963,Z1963⟩,⟨Z2666,(R Z7776 u95 95),Z2666,Z2666⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z5182,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2003,(R Z6820 u95 95),Z2003,Z2003⟩,(R u117 Z2738 117)⟩,⟨⟨(R u65 Z207 65),Z4228,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1180 u95 95),Z5540,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2216,Z7103,Z2216,Z2216⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z514 u15 15),Z4589,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1496 u95 95),(R Z5788 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2366,Z7337,Z2366,Z2366⟩,Z3319⟩,⟨⟨(R u79 Z742 79),(R Z4840 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1828 4),Z6480,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2482,(R Z7600 u95 95),Z2482,Z2482⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z5266,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z6875,Z2030,Z2030⟩,(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨(R Z302 u15 15),Z4361,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1253 57),Z5571,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,Z7149,Z2242,Z2242⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z563 4),Z4653,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u90 Z1544 90),Z5831,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2404,(R Z7402 u95 95),Z2404,Z2404⟩,Z3385⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4874 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1864 68),Z6602,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7675,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4001 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,Z5423,Z1103,Z1103⟩,⟨(R Z2080 u120 120),Z6967,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u4 Z351 4),Z4420,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z5680,(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2320,Z7217,Z2320,Z2320⟩,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u79 Z639 79),Z4706,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u1 Z1663 1),(R Z6133 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2436 79),(R Z7454 u95 95),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3446⟩,⟨⟨(R Z888 u26 26),Z5067,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1937,Z6714,Z1937,Z1937⟩,⟨Z2634,(R Z7728 u92 92),Z2634,Z2634⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4141,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,Z5487,Z1128,Z1128⟩,⟨Z2157,(R Z7044 u95 95),Z2157,Z2157⟩,(R u64 (R u56 Z2864 56) 64)⟩,⟨⟨(R u1 Z398 1),Z4545,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5736,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2350,(R Z7262 u95 95),Z2350,Z2350⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z665,(R Z4777 u78 78),Z665,Z665⟩,⟨Z1782,Z6318,Z1782,Z1782⟩,⟨Z2458,Z7508,Z2458,Z2458⟩,Z3505⟩,⟨⟨Z954,Z5142,Z954,Z954⟩,⟨Z1967,Z6764,Z1967,Z1967⟩,⟨Z2695,(R Z7784 u95 95),Z2695,Z2695⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z5210,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2008,(R Z6835 u92 92),Z2008,Z2008⟩,(R u117 Z2742 117)⟩,⟨⟨Z225,Z4247,Z225,Z225⟩,⟨(R u56 Z1198 56),(R Z5550 u106 106),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2221,Z7115,Z2221,Z2221⟩,(R u121 Z2940 121)⟩,⟨⟨(R u79 Z525 79),Z4613,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1500,Z5796,Z1500,Z1500⟩,⟨Z2377,Z7358,Z2377,Z2377⟩,Z3339⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4848 u78 78),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1836 4),(R Z6512 u92 92),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2491,Z7627,Z2491,Z2491⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z5277,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u56 Z2040 56),(R Z6892 u95 95),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u79 Z316 79),Z4366,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5579,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2267 u60 60),Z7160,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u68 Z577 68),Z4670,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1571,Z5845,Z1571,Z1571⟩,⟨Z2412,Z7418,Z2412,Z2412⟩,Z3413⟩,⟨⟨(R u96 Z804 96),(R Z4882 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 Z1885 53),Z6618,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2581,(R (R Z7688 u92 92) u95 95),Z2581,Z2581⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4024 u78 78),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1113,Z5452,Z1113,Z1113⟩,⟨(R u57 Z2086 57),Z6979,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z365 68),Z4481,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1341,Z5700,Z1341,Z1341⟩,⟨Z2325,(R Z7229 u95 95),Z2325,Z2325⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z653,Z4732,Z653,Z653⟩,⟨(R u65 Z1700 65),Z6202,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2440 79),(R Z7458 u95 95),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3469⟩,⟨⟨(R u90 Z901 90),Z5095,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1946,Z6726,Z1946,Z1946⟩,⟨Z2647,Z7750,Z2647,Z2647⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4166,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,Z5498,Z1137,Z1137⟩,⟨Z2161,Z7058,Z2161,Z2161⟩,(R u64 (R u56 Z2876 56) 64)⟩,⟨⟨(R u65 Z422 65),Z4550,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5746,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2354,Z7283,Z2354,Z2354⟩,Z3237⟩,⟨⟨Z669,(R Z4783 u78 78),Z669,Z669⟩,⟨Z1802,Z6354,Z1802,Z1802⟩,⟨(R u64 Z2462 64),Z7553,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3531⟩,⟨⟨Z966,Z5158,Z966,Z966⟩,⟨Z1972,Z6776,Z1972,Z1972⟩,⟨(R u124 Z2707 124),(R Z7792 u95 95),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5221,Z1023,Z1023⟩,⟨Z2013,(R Z6852 u95 95),Z2013,Z2013⟩,(R u117 Z2747 117)⟩,⟨⟨Z249,Z4252,Z249,Z249⟩,⟨Z1211,Z5557,Z1211,Z1211⟩,⟨Z2230,(R Z7125 u92 92),Z2230,Z2230⟩,(R u121 Z2944 121)⟩,⟨⟨Z543,Z4620,Z543,Z543⟩,⟨Z1520,Z5805,Z1520,Z1520⟩,⟨(R (R Z2396 u78 78) u106 106),Z7373,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3355⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4857 u78 78),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u68 Z1851 68),Z6538,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2503 u128 128),Z7644,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z5290,Z1088,Z1088⟩,⟨Z2058,Z6919,Z2058,Z2058⟩,(R u117 Z2784 117)⟩,⟨⟨Z330,Z4396,Z330,Z330⟩,⟨(R u121 Z1277 121),Z5662,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2285 124),Z7168,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z590 68),Z4686,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1646 96),Z5856,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2423 u15 15),Z7428,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3422⟩,⟨⟨(R u65 Z843 65),(R Z4888 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),Z6656,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2585,(R (R Z7701 u92 92) u95 95),Z2585,Z2585⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4042 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1117,Z5462,Z1117,Z1117⟩,⟨(R u121 Z2123 121),(R Z7005 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z372 68),Z4506,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1355,(R Z5716 u106 106),Z1355,Z1355⟩,⟨Z2336,(R Z7238 u92 92),Z2336,Z2336⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z657,(R Z4766 u78 78),Z657,Z657⟩,⟨Z1750,Z6236,Z1750,Z1750⟩,⟨(R u79 Z2445 79),Z7474,(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3489⟩,⟨⟨Z917,Z5104,Z917,Z917⟩,⟨Z1951,(R Z6737 u92 92),Z1951,Z1951⟩,⟨Z2660,Z7763,Z2660,Z2660⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4181,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,Z5521,Z1155,Z1155⟩,⟨Z2196,Z7072,Z2196,Z2196⟩,(R u56 Z2882 56)⟩,⟨⟨(R u65 Z430 65),(R Z4565 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,(R Z5761 u106 106),Z1469,Z1469⟩,⟨Z2358,Z7297,Z2358,Z2358⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z676,(R Z4812 u78 78),Z676,Z676⟩,⟨Z1814,Z6410,Z1814,Z1814⟩,⟨(R u64 Z2468 64),Z7575,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3539⟩,⟨⟨Z970,Z5165,Z970,Z970⟩,⟨Z1976,Z6787,Z1976,Z1976⟩,⟨(R u53 Z2725 53),Z7837,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),Z5177,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1986,Z6806,Z1986,Z1986⟩,(R u53 Z2735 53)⟩,⟨⟨(R u1 Z186 1),(R Z4213 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1177 u95 95),Z5534,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2212,Z7080,Z2212,Z2212⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z466 u26 26),(R Z4585 u106 106),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1479,(R Z5778 u106 106),Z1479,Z1479⟩,⟨Z2363,(R Z7323 u95 95),Z2363,Z2363⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u79 Z736 79),(R Z4825 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1822 4),Z6470,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 Z2474 64),(R Z7586 u92 92),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z5256,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2027,Z6866,Z2027,Z2027⟩,(R u117 Z2752 117)⟩,⟨⟨(R Z276 u78 78),Z4333,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1231 u120 120),Z5565,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2239,(R Z7141 u95 95),Z2239,Z2239⟩,Z2999⟩,⟨⟨(R u4 Z555 4),Z4642,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u90 Z1537 90) 96),Z5822,(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2401,Z7388,Z2401,Z2401⟩,Z3380⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4867 u78 78) u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u68 Z1860 68),(R Z6580 u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7663,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3966,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,Z5305,Z1100,Z1100⟩,⟨(R Z2077 u120 120),(R Z6937 u95 95),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z345 4),Z4416,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1322 90),Z5673,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2316,(R Z7193 u95 95),Z2316,Z2316⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z625 u15 15),Z4702,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z6070,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨(R u79 Z2431 79),(R Z7441 u92 92),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3430⟩,⟨⟨Z877,(R Z4903 u78 78),Z877,Z877⟩,⟨(R u117 Z1914 117),Z6689,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2610 u122 122),(R Z7719 u92 92),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4122,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1124,Z5479,Z1124,Z1124⟩,⟨Z2149,Z7038,Z2149,Z2149⟩,(R u117 Z2847 117)⟩,⟨⟨Z387,(R Z4514 u106 106),Z387,Z387⟩,⟨(R (R Z1388 u92 92) u95 95),Z5725,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2347,(R Z7259 u95 95),Z2347,Z2347⟩,Z3204⟩,⟨⟨Z662,(R (R Z4774 u78 78) u106 106),Z662,Z662⟩,⟨(R Z1764 u106 106),Z6312,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2455,Z7480,Z2455,Z2455⟩,Z3500⟩,⟨⟨Z941,Z5114,Z941,Z941⟩,⟨Z1964,Z6745,Z1964,Z1964⟩,⟨(R u56 Z2667 56),(R Z7778 u95 95),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),Z5185,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2004,Z6823,Z2004,Z2004⟩,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z208 65),Z4230,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1181 u95 95),Z5541,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2217,(R Z7109 u95 95),Z2217,Z2217⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z515 u15 15),Z4592,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1497 u95 95),Z5789,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2367,Z7339,Z2367,Z2367⟩,Z3331⟩,⟨⟨(R u79 Z744 79),(R Z4841 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1831 4),Z6486,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2484,(R Z7601 u95 95),Z2484,Z2484⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z5267,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2033 56),Z6878,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨(R Z303 u15 15),Z4362,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1254 57),Z5572,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2243,Z7154,Z2243,Z2243⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z564 4),Z4656,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1564,Z5837,Z1564,Z1564⟩,⟨Z2406,Z7407,Z2406,Z2406⟩,Z3386⟩,⟨⟨(R u79 Z791 79),(R Z4875 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1865,Z6606,Z1865,Z1865⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7682,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4009 u78 78) u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1104,Z5424,Z1104,Z1104⟩,⟨(R Z2081 u120 120),Z6968,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u4 Z352 4),(R Z4473 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5685,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2321,Z7221,Z2321,Z2321⟩,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u79 Z640 79),Z4708,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1689 65),Z6138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2437 79),(R Z7455 u95 95),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3451⟩,⟨⟨(R u90 Z892 90),Z5071,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1939,Z6718,Z1939,Z1939⟩,⟨Z2635,(R Z7735 u95 95),Z2635,Z2635⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4149 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,Z5489,Z1129,Z1129⟩,⟨Z2158,Z7049,Z2158,Z2158⟩,(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨(R u65 Z415 65),Z4546,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1393 u95 95),Z5737,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2351,Z7268,Z2351,Z2351⟩,(R Z3208 u128 128)⟩,⟨⟨Z666,(R Z4778 u78 78),Z666,Z666⟩,⟨Z1787,Z6328,Z1787,Z1787⟩,⟨Z2459,(R Z7518 u92 92),Z2459,Z2459⟩,Z3527⟩,⟨⟨Z956,Z5146,Z956,Z956⟩,⟨Z1968,(R Z6768 u92 92),Z1968,Z1968⟩,⟨(R u124 Z2700 124),(R Z7787 u95 95),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),Z5214,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2009,(R Z6836 u92 92),Z2009,Z2009⟩,(R u117 Z2743 117)⟩,⟨⟨Z228,Z4248,Z228,Z228⟩,⟨(R Z1203 u32 32),Z5551,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,Z7116,Z2222,Z2222⟩,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z531 79),Z4614,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1508,Z5797,Z1508,Z1508⟩,⟨Z2382,(R Z7365 u95 95),Z2382,Z2382⟩,Z3341⟩,⟨⟨(R u79 Z753 79),(R Z4850 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1837 4),(R Z6520 u92 92),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2493,(R (R Z7634 u92 92) u95 95),Z2493,Z2493⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,Z5283,Z1076,Z1076⟩,⟨(R u56 Z2044 56),Z6897,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u53 Z2760 53)⟩,⟨⟨Z317,Z4367,Z317,Z317⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5580,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u124 Z2274 124),Z7161,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u68 Z581 68),Z4672,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5846,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2413,Z7419,Z2413,Z2413⟩,Z3415⟩,⟨⟨Z811,(R Z4883 u78 78),Z811,Z811⟩,⟨(R u53 Z1888 53),Z6622,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2582,(R Z7693 u92 92),Z2582,Z2582⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4025 u78 78),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1114,Z5453,Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z6988 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z366 68),Z4489,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,Z5701,Z1346,Z1346⟩,⟨Z2328,Z7232,Z2328,Z2328⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z654,(R Z4751 u78 78),Z654,Z654⟩,⟨Z1706,Z6206,Z1706,Z1706⟩,⟨(R u79 Z2442 79),(R Z7459 u95 95),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3470⟩,⟨⟨(R u90 Z905 90),Z5096,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1948,Z6727,Z1948,Z1948⟩,⟨Z2648,Z7751,Z2648,Z2648⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4168,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,Z5501,Z1146,Z1146⟩,⟨Z2162,Z7064,Z2162,Z2162⟩,(R u64 (R u56 Z2877 56) 64)⟩,⟨⟨(R u65 Z424 65),(R Z4553 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),Z5752,(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨Z2355,Z7287,Z2355,Z2355⟩,(R Z3258 u128 128)⟩,⟨⟨Z670,(R Z4799 u78 78),Z670,Z670⟩,⟨Z1803,Z6370,Z1803,Z1803⟩,⟨Z2463,(R Z7567 u92 92),Z2463,Z2463⟩,Z3533⟩,⟨⟨Z967,Z5159,Z967,Z967⟩,⟨Z1973,(R Z6782 u92 92),Z1973,Z1973⟩,⟨(R Z2715 u120 120),Z7812,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),Z5227,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2022,(R Z6853 u95 95),Z2022,Z2022⟩,(R u117 Z2748 117)⟩,⟨⟨Z250,Z4314,Z250,Z250⟩,⟨(R u96 Z1213 96),Z5558,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2233,Z7133,Z2233,Z2233⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z546,Z4624,Z546,Z546⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5809,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z7379,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3357⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4858 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u68 Z1853 68),Z6548,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2504 u128 128),(R Z7654 u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,Z5291,Z1093,Z1093⟩,⟨Z2060,Z6920,Z2060,Z2060⟩,(R u117 Z2785 117)⟩,⟨⟨(R u4 Z335 4),Z4397,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5664 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2287 124),Z7170,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u121 Z3037 121)⟩,⟨⟨Z599,Z4689,Z599,Z599⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),Z5862,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨(R Z2426 u15 15),Z7432,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3424⟩,⟨⟨(R u65 Z845 65),(R Z4892 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),Z6658,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2598,(R (R Z7702 u92 92) u95 95),Z2598,Z2598⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4044 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,Z5463,Z1119,Z1119⟩,⟨(R u121 Z2125 121),(R Z7006 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z373 68),Z4508,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,Z5717,Z1358,Z1358⟩,⟨Z2342,(R Z7242 u92 92),Z2342,Z2342⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z658,(R Z4767 u78 78),Z658,Z658⟩,⟨(R Z1760 u106 106),Z6256,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u79 Z2446 79),Z7475,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3491⟩,⟨⟨Z922,Z5108,Z922,Z922⟩,⟨Z1954,Z6738,Z1954,Z1954⟩,⟨Z2661,Z7764,Z2661,Z2661⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4182,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,Z5525,Z1158,Z1158⟩,⟨Z2198,(R Z7073 u95 95),Z2198,Z2198⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z431 65),(R Z4569 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,(R Z5766 u106 106),Z1470,Z1470⟩,⟨Z2359,Z7303,Z2359,Z2359⟩,(R Z3263 u95 95)⟩,⟨⟨Z677,(R Z4819 u78 78),Z677,Z677⟩,⟨Z1815,(R Z6414 u95 95),Z1815,Z1815⟩,⟨(R u64 Z2470 64),Z7576,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3540⟩,⟨⟨(R u4 Z973 4),Z5166,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1977,Z6789,Z1977,Z1977⟩,⟨(R u53 Z2728 53),Z7838,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z5178,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1995,(R Z6809 u95 95),Z1995,Z1995⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z202 65),Z4217,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1178,Z5535,Z1178,Z1178⟩,⟨Z2213,(R Z7096 u92 92),Z2213,Z2213⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4586 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1481,(R Z5781 u106 106),Z1481,Z1481⟩,⟨Z2364,Z7328,Z2364,Z2364⟩,(R u64 (R (R Z3287 u32 32) u60 60) 64)⟩,⟨⟨(R u79 Z738 79),(R Z4838 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1825 4),Z6472,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2476,(R Z7588 u95 95),Z2476,Z2476⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z5257,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2028,Z6870,Z2028,Z2028⟩,Z2753⟩,⟨⟨(R Z280 u78 78),Z4337,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1235,Z5567,Z1235,Z1235⟩,⟨Z2240,(R Z7142 u95 95),Z2240,Z2240⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z557 4),Z4645,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5826,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2402,Z7392,Z2402,Z2402⟩,Z3382⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4868 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u68 Z1862 68),(R Z6588 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7669,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3970,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,Z5306,Z1101,Z1101⟩,⟨Z2078,Z6942,Z2078,Z2078⟩,Z2806⟩,⟨⟨(R u4 Z346 4),Z4417,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1331 90),Z5678,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2318,Z7198,Z2318,Z2318⟩,(R u124 Z3086 124)⟩,⟨⟨(R u79 Z637 79),Z4704,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z6080,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨(R u79 Z2434 79),Z7449,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3443⟩,⟨⟨(R Z885 u26 26),Z5058,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1917 117),Z6690,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2611 u122 122),(R Z7723 u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4130,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,Z5480,Z1126,Z1126⟩,⟨Z2151,Z7040,Z2151,Z2151⟩,(R u117 Z2848 117)⟩,⟨⟨(R u1 Z389 1),Z4517,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5730,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2348,(R Z7260 u95 95),Z2348,Z2348⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z663,(R Z4775 u78 78),Z663,Z663⟩,⟨Z1765,(R Z6314 u95 95),Z1765,Z1765⟩,⟨Z2456,Z7483,Z2456,Z2456⟩,Z3501⟩,⟨⟨Z947,Z5132,Z947,Z947⟩,⟨Z1965,Z6746,Z1965,Z1965⟩,⟨(R u56 Z2673 56),(R Z7779 u95 95),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5186,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2005,Z6825,Z2005,Z2005⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z212 65),Z4245,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R Z5546 u106 106),Z1182,Z1182⟩,⟨Z2219,Z7112,Z2219,Z2219⟩,(R u121 Z2938 121)⟩,⟨⟨Z517,Z4593,Z517,Z517⟩,⟨Z1498,Z5794,Z1498,Z1498⟩,⟨Z2368,Z7341,Z2368,Z2368⟩,Z3333⟩,⟨⟨(R u79 Z746 79),(R Z4842 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1833 4),(R Z6494 u92 92),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2485,(R Z7602 u95 95),Z2485,Z2485⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5269 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u56 Z2036 56),Z6879,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨Z304,Z4364,Z304,Z304⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5575,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2247,Z7155,Z2247,Z2247⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z566 4),Z4666,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1566,Z5841,Z1566,Z1566⟩,⟨Z2407,(R Z7412 u92 92),Z2407,Z2407⟩,Z3388⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4876 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u53 Z1874 53),Z6610,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2560,Z7683,Z2560,Z2560⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4013 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1108,Z5429,Z1108,Z1108⟩,⟨(R Z2082 u120 120),Z6976,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R u4 Z353 4),(R Z4474 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5691,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2322,Z7223,Z2322,Z2322⟩,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u79 Z641 79),Z4729,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1694 65),Z6182,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,(R Z7456 u95 95),Z2438,Z2438⟩,Z3454⟩,⟨⟨(R u90 Z895 90),Z5072,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1942,(R Z6722 u95 95),Z1942,Z1942⟩,⟨Z2639,(R Z7737 u95 95),Z2639,Z2639⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4157,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,Z5492,Z1134,Z1134⟩,⟨Z2159,Z7053,Z2159,Z2159⟩,(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5741,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2352,Z7279,Z2352,Z2352⟩,Z3211⟩,⟨⟨Z667,(R Z4779 u78 78),Z667,Z667⟩,⟨Z1791,Z6336,Z1791,Z1791⟩,⟨(R u64 Z2460 64),(R Z7533 u95 95),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3528⟩,⟨⟨Z961,(R Z5151 u106 106),Z961,Z961⟩,⟨Z1970,Z6769,Z1970,Z1970⟩,⟨(R u124 Z2701 124),(R Z7788 u95 95),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z5215,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,Z6844,Z2010,Z2010⟩,(R u117 Z2744 117)⟩,⟨⟨Z242,Z4249,Z242,Z242⟩,⟨Z1209,Z5552,Z1209,Z1209⟩,⟨Z2224,(R (R Z7119 u92 92) u95 95),Z2224,Z2224⟩,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z532 79),Z4616,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1509,Z5800,Z1509,Z1509⟩,⟨Z2388,(R Z7366 u95 95),Z2388,Z2388⟩,Z3352⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4851 u78 78),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1838 4),(R Z6526 u92 92),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2498,(R Z7639 u92 92),Z2498,Z2498⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1081,Z5284,Z1081,Z1081⟩,⟨Z2052,Z6910,Z2052,Z2052⟩,(R u53 Z2762 53)⟩,⟨⟨(R u79 Z322 79),Z4374,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1274 121),Z5586,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2276 124),Z7164,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u68 Z583 68),Z4673,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5852,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2415,Z7420,Z2415,Z2415⟩,Z3417⟩,⟨⟨(R u1 Z814 1),(R Z4884 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1891 53),Z6632,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2583,(R (R Z7699 u92 92) u95 95),Z2583,Z2583⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4029 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1115,Z5456,Z1115,Z1115⟩,⟨(R u57 Z2095 57),(R Z7003 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z367 68),Z4493,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,Z5707,Z1347,Z1347⟩,⟨Z2330,Z7234,Z2330,Z2330⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z655,(R Z4757 u78 78),Z655,Z655⟩,⟨Z1712,Z6212,Z1712,Z1712⟩,⟨(R u79 Z2443 79),Z7465,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3471⟩,⟨⟨(R u90 Z908 90),Z5100,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1949,Z6732,Z1949,Z1949⟩,⟨Z2649,Z7755,Z2649,Z2649⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4169,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,Z5502,Z1151,Z1151⟩,⟨Z2189,Z7065,Z2189,Z2189⟩,(R u56 Z2878 56)⟩,⟨⟨(R u65 Z427 65),(R Z4557 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z5759 u106 106),Z1447,Z1447⟩,⟨Z2356,Z7288,Z2356,Z2356⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z671,(R Z4806 u78 78),Z671,Z671⟩,⟨Z1808,Z6402,Z1808,Z1808⟩,⟨(R u64 Z2464 64),(R Z7569 u95 95),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3534⟩,⟨⟨Z968,Z5163,Z968,Z968⟩,⟨Z1974,Z6783,Z1974,Z1974⟩,⟨(R u53 Z2722 53),Z7827,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z5228,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2024,(R Z6854 u95 95),Z2024,Z2024⟩,(R u117 Z2749 117)⟩,⟨⟨Z251,Z4325,Z251,Z251⟩,⟨(R u96 Z1216 96),Z5559,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2236,(R Z7138 u95 95),Z2236,Z2236⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z548 4),Z4625,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1528 96),Z5810,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2398 u78 78),Z7380,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3373⟩,⟨⟨Z758,(R (R Z4860 u78 78) u106 106),Z758,Z758⟩,⟨(R u68 Z1854 68),Z6556,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2505 u128 128),(R Z7655 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3606⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1097,Z5296,Z1097,Z1097⟩,⟨Z2061,(R Z6923 u95 95),Z2061,Z2061⟩,(R u117 Z2786 117)⟩,⟨⟨(R u4 Z339 4),Z4398,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z5665 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2290 u106 106),Z7184,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 Z3038 121)⟩,⟨⟨Z606,Z4690,Z606,Z606⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z5868,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨Z2428,(R (R Z7435 u92 92) u95 95),Z2428,Z2428⟩,Z3425⟩,⟨⟨(R u65 Z854 65),(R Z4893 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1909 117),Z6660,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2602,(R Z7708 u92 92),Z2602,Z2602⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4045 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1121,(R Z5471 u106 106),Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z7023,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z377 68),Z4509,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1363,Z5718,Z1363,Z1363⟩,⟨Z2344,(R Z7244 u92 92),Z2344,Z2344⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z659,(R Z4770 u78 78),Z659,Z659⟩,⟨Z1761,Z6262,Z1761,Z1761⟩,⟨(R u79 Z2447 79),Z7476,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3493⟩,⟨⟨Z935,Z5109,Z935,Z935⟩,⟨Z1961,(R Z6739 u95 95),Z1961,Z1961⟩,⟨Z2663,(R Z7772 u95 95),Z2663,Z2663⟩,Z3738⟩⟩,⟨⟨⟨Z175,Z4186,Z175,Z175⟩,⟨Z1161,Z5527,Z1161,Z1161⟩,⟨Z2200,Z7076,Z2200,Z2200⟩,(R u57 Z2918 57)⟩,⟨⟨Z436,(R Z4581 u106 106),Z436,Z436⟩,⟨Z1471,(R Z5767 u106 106),Z1471,Z1471⟩,⟨Z2360,Z7304,Z2360,Z2360⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R u79 Z732 79),(R Z4820 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1816,Z6418,Z1816,Z1816⟩,⟨(R u64 Z2471 64),(R Z7578 u92 92),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3543⟩,⟨⟨(R u4 Z976 4),Z5170,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1979,Z6790,Z1979,Z1979⟩,⟨(R u53 Z2729 53),Z7840,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21955 ok21955)
