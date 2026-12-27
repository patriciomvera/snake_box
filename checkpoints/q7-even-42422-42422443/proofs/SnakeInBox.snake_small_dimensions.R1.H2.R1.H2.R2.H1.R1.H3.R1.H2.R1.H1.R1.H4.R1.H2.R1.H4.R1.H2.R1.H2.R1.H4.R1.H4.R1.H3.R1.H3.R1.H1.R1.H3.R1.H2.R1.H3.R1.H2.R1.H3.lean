import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s39961 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 6789140486433576091660) (lf 90117)) (node (lf 6641602578041397330052) (lf 1135026961925505114) (lf 7969930285327948841008) (lf 6641602578041397330052)) (node (lf 1026932878448541828) (lf 9298086850338686091310) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205487591464) (lf 1144040757645852756) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1646745) (lf 3424615) (lf 6493947549655459119124) (lf 1646745)) (node (lf 130304007577741) (lf 98962489376796) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 9298086853637220974644) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 1080990362460094566) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 117653515763717) (lf 7674737329858134196246) (lf 1812111379)) (node (lf 1532083) (lf 125351037239324) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 1144016568389894202) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 1022435872735952918) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627475) (lf 1080962875541815348) (lf 990896382364074016) (lf 12550627475)) (node (lf 1024059) (lf 981879282807242796) (lf 1024059) (lf 1024059)) (node (lf 16913244364) (lf 9371972922318135263308) (lf 16913244364) (lf 16913244364)) (node (lf 17249059056) (lf 1022435875017654328) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1597573) (lf 3293511) (lf 7969930265536739541004) (lf 1597573)) (node (lf 1384489) (lf 126452763656294) (lf 8560262128882793775160) (lf 1384489)) (node (lf 8486430125394151096454) (lf 8412697177994545545262) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 9298185951520720978006) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3359091) (lf 8560009907512451268628) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 102262634922012) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 981883681256456244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 1022408384273760268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801122323) (lf 9060679708) (lf 7969786158045244817434) (lf 46732801122323)) (node (lf 101716973625493) (lf 1135039055815114780) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1026922976333529146) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783975) (lf 140754333941786) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214830093) (lf 1026922978548154426) (lf 1044956070567280672) (lf 2214830093)) (node (lf 1564735) (lf 981879284820557868) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 1144027563506171982) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 1022435875957178438) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3375445) (lf 7674521152677973508110) (lf 1155205)) (node (lf 12416524453) (lf 837764092583575580) (lf 140752253911108) (lf 12416524453)) (node (lf 14027399367) (lf 9298239972726016966702) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 1144034160576036954) (lf 2056395) (lf 2056395))) (node (node (lf 9961448974183116652550) (lf 3441021) (lf 7674674278363839266836) (lf 9961448974183116652550)) (node (lf 8781505959783715651726) (lf 981897974504865820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 9371981916323250487348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419117745) (lf 1022408384407977998) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253527) (lf 94567060471852) (lf 140752253567002) (lf 1253527)) (node (lf 16577405095) (lf 7600869300864496861228) (lf 16577405095) (lf 16577405095)) (node (lf 66526426882133) (lf 1135009369001230394) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007707) (lf 1022418281489170468) (lf 1007707) (lf 1007707))) (node (node (lf 1269903) (lf 113258623828046) (lf 8560262117887677497380) (lf 1269903)) (node (lf 516145) (lf 1144008871808794668) (lf 516145) (lf 516145)) (node (lf 9003074085041039229124) (lf 9298194954321929224270) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293463) (lf 5460875833932270125068) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598033) (lf 3440987) (lf 7674638246268285353998) (lf 598033)) (node (lf 12550758563) (lf 95663149137948) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 7600977391653600460852) (lf 13893214411) (lf 13893214411)) (node (lf 16980517101) (lf 126451891093600) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288604689) (lf 95666437472284) (lf 1153049057888632852) (lf 3288604689)) (node (lf 797232803100295312) (lf 139646433132572) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595473) (lf 927843783457488954) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007267) (lf 1022418280415428628) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 1080959577141149742) (lf 6789194540624220913696) (lf 10268893333)) (node (lf 12416622745) (lf 837764096744439852) (lf 12416622745) (lf 12416622745)) (node (lf 1558312547387064394) (lf 8043744298613848326220) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1720444884832141422) (lf 1044959919260631078) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2617548835) (lf 126450682986503) (lf 7010591507102250238000) (lf 2617548835)) (node (lf 14161600707) (lf 837765194645454894) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 119854821228628) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326245) (lf 5903651734897633214476) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 7010555458514021908492) (lf 155655)) (node (lf 8412526040113757855876) (lf 131950455947360) (lf 1153040263674527792) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 1080959575597416494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 138546787582036) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 3342697) (lf 7969687075554907602964) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 98964099989532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 98962489638964) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 1144040757646000230) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 8926265372) (lf 6789122479731647971354) (lf 10134659219)) (node (lf 12550824083) (lf 138546787385372) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 8486466146488078221370) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564565) (lf 1022407285701640218) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698373275) (lf 1135006071204577332) (lf 7969876233336327274528) (lf 14698373275)) (node (lf 8389091373) (lf 1135001672419541036) (lf 8389091373) (lf 8389091373)) (node (lf 17114554575) (lf 1080976068808933452) (lf 17114554575) (lf 17114554575)) (node (lf 3293443) (lf 1022424880303865918) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3457357) (lf 8560262104693537964044) (lf 1204363)) (node (lf 7046766631) (lf 1144040757645852677) (lf 7969885257028256448574) (lf 7046766631)) (node (lf 1646665) (lf 9298140893534214635566) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 9298194958719975735382) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 7231862348601457147924) (lf 80999653353768227677749252)) (node (lf 105015240155307) (lf 112155823800348) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920481182758551622) (lf 981883682867068980) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488242360368) (lf 1022424876948422668) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 83418980840616371656237060) (lf 139647037456412) (lf 7674674281662374150170) (lf 83418980840616371656237060)) (node (lf 828761849185206420) (lf 1144052852273938460) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384967) (lf 1135009369001033786) (lf 14564384967) (lf 14564384967)) (node (lf 2023655) (lf 1022418281220735008) (lf 2023655) (lf 2023655))) (node (node (lf 12819112091) (lf 102263642062906) (lf 6789194542823244169252) (lf 12819112091)) (node (lf 69823216705583) (lf 94566053838892) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 963883578008715342) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 124809335406672) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3490133) (lf 6125039686479826386958) (lf 122887)) (node (lf 15637881001) (lf 963864884028997660) (lf 8560262142076933308496) (lf 15637881001)) (node (lf 14564270277) (lf 9372080992216517935150) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 1035947769116541018) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3383707) (lf 7969849205141493235732) (lf 11745222795)) (node (lf 3288719405) (lf 1080977167783411740) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 1144013269855305780) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464107209818288) (lf 1022425976594284558) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1761431) (lf 94566926450732) (lf 6789140497428692369440) (lf 1761431)) (node (lf 855785096216887446) (lf 8412526040109193527340) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526963769417) (lf 7896134317226884448332) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056411) (lf 1022431475628900388) (lf 2056411) (lf 2056411))) (node (node (lf 1564823) (lf 1080977169192976462) (lf 6789194543922755797030) (lf 1564823)) (node (lf 4228259873) (lf 810743596075876398) (lf 4228259873) (lf 4228259873)) (node (lf 9003074083391570215076) (lf 9372026966613175435342) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 990869992742436876) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187975) (lf 3375457) (lf 1153025967741452302) (lf 1187975)) (node (lf 26941055131685) (lf 1026916379263352860) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198019) (lf 918833286473154612) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 1144046255204073568) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715087) (lf 98964972404764) (lf 6789122477532624715798) (lf 10805715087)) (node (lf 1080961229026295952) (lf 1035945568885194780) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 941365585509941392) (lf 8486430117691059191866) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023635) (lf 1022435872601735188) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 837768495663366196) (lf 990888685782564896) (lf 10805780629)) (node (lf 3959840795) (lf 7896125292435443646508) (lf 3959840795) (lf 3959840795)) (node (lf 14832853203) (lf 9298122895628379537484) (lf 14832853203) (lf 14832853203)) (node (lf 14093884496544902529086) (lf 1022424879364341808) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476983971) (lf 138547525812308) (lf 8560118009296671146032) (lf 11476983971)) (node (lf 55531042021443) (lf 837765196256067630) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 126450683084884) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260711) (lf 7969687071156861091852) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 1153018271025725452) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1035953267547095140) (lf 7969849224932702535736) (lf 88859811084653856798556166)) (node (lf 113812943986883) (lf 8043744282121173909550) (lf 113812943986883) (lf 113812943986883)) (node (lf 8855486620552901755048) (lf 981902374564741206) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9597722763) (lf 3506539) (lf 6125039689778361270292) (lf 9597722763)) (node (lf 1433647) (lf 927843783054671900) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 98964100251700) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 9372081028500401651824) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 125353386082332) (lf 990879889286758426) (lf 10403111059)) (node (lf 3557187605) (lf 125352379449372) (lf 3557187605) (lf 3557187605)) (node (lf 12544182333624451366932) (lf 9371909862027747311674) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980549813) (lf 1022421579353014298) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888236565) (lf 927843786880041018) (lf 1153030366995988512) (lf 18143888236565)) (node (lf 1024053) (lf 8855401020266358947884) (lf 1024053) (lf 1024053)) (node (lf 1761487) (lf 1144026463994839116) (lf 1761487) (lf 1761487)) (node (lf 3383707) (lf 140750239850558) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3457359) (lf 5903624714399380570126) (lf 1597587)) (node (lf 3825606697) (lf 138546787581957) (lf 990910678028714046) (lf 3825606697)) (node (lf 7047028807) (lf 8486529190285791756334) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 9372026971011221946454) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 3449251) (lf 7010510426915794632724) (lf 112711552835723)) (node (lf 105015240155279) (lf 1026932871938015260) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448519) (lf 1035926877187604532) (lf 14027448519) (lf 14027448519)) (node (lf 141303419363537) (lf 124809334849548) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 810731505810817156) (lf 837764097616855084) (lf 990896381961420826) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 7895990184446622285868) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430134471) (lf 9371972912422530613306) (lf 14430134471) (lf 14430134471)) (node (lf 66527500640313) (lf 1022431475360464928) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319063) (lf 1144016568994218042) (lf 8560081973902582349860) (lf 1319063)) (node (lf 12819325103) (lf 1026915281094344748) (lf 12819325103) (lf 12819325103)) (node (lf 1859747) (lf 9298140911126400680014) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 1044959922616074328) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3473751) (lf 7674566188674247294990) (lf 1171591)) (node (lf 3959808043) (lf 1080958476085461020) (lf 1044956074325377112) (lf 3959808043)) (node (lf 15638143177) (lf 7896044232040197341236) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 9298239996915272777818) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 3506559) (lf 990906277163565076) (lf 1187857)) (node (lf 7583703087) (lf 117653516222492) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192777) (lf 7896125300132025040954) (lf 62128917192777) (lf 62128917192777)) (node (lf 958547) (lf 1044959917650018318) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 837765197128482862) (lf 990882088712699936) (lf 3825410071)) (node (lf 1107989974287171734) (lf 7527109346167288709164) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103972048137830297584074776) (lf 981896874993287244) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304224719069) (lf 140752723410980) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53328528777241) (lf 117656670355540) (lf 8560081975002093977638) (lf 53328528777241)) (node (lf 3825606689) (lf 8486313017503677579310) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798886) (lf 117654187327572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 6493920523659648335884) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3490145) (lf 990910674807488526) (lf 1187973)) (node (lf 3288702989) (lf 1135002771930857500) (lf 3288702989) (lf 3288702989)) (node (lf 14698504331) (lf 9298077846437966217268) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 1035953266674679908) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 102263507337244) (lf 990879889018322966) (lf 11879456909)) (node (lf 3557187619) (lf 1144031961552699420) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 9371873833230728282170) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1022401787874983958) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 927840488210939956) (lf 7674674284960909033504) (lf 14563942553)) (node (lf 102816351084699) (lf 927836086876094508) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698504347) (lf 8855419052257054507084) (lf 14698504347) (lf 14698504347)) (node (lf 141304358887615) (lf 124809335144496) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88253503491431971867082756) (lf 1035945571099918422) (lf 990896383437815856) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 918829987132964910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 1035953265466703956) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408175) (lf 6493974566855176880140) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 7969849200743446724620) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 1135032459349426276) (lf 1153030368606601272) (lf 11745419427)) (node (lf 127007486173379) (lf 963865985822670894) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 1135024762163822678) (lf 909421) (lf 909421))) (node (node (lf 10403045515) (lf 3441009) (lf 7231844334202947633172) (lf 10403045515)) (node (lf 34637904994319) (lf 102261024309276) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629901) (lf 963869282746941492) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 1022399588180606988) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 131950455947292) (lf 7969741122048971030554) (lf 14161240211)) (node (lf 31339638464533) (lf 126451891093532) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486509076) (lf 8855419042361449857082) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147479) (lf 1022435873004388378) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378261) (lf 963872583899070522) (lf 1153035864554209312) (lf 1946378261)) (node (lf 3557138461) (lf 981879283209945132) (lf 3557138461) (lf 3557138461)) (node (lf 53332287299617) (lf 1026933971449708622) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 124809335308356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3244369) (lf 7231790287708884205582) (lf 106501)) (node (lf 11879653543) (lf 1144052852743716988) (lf 7969930296323065118788) (lf 11879653543)) (node (lf 5973352521) (lf 1035923579860729902) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 1026940568519573594) (lf 1958091) (lf 1958091))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7674638249566820237332) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 1135019264605519900) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893198023) (lf 1026919679140855860) (lf 13893198023) (lf 13893198023)) (node (lf 141303419347121) (lf 1022399588314824718) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1252013892092182534) (lf 94563637493767) (lf 1153035864151556122) (lf 1252013892092182534)) (node (lf 12819308711) (lf 9297942734051098345516) (lf 12819308711) (lf 12819308711)) (node (lf 135804116066455) (lf 9371981919621785370682) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543862660726840) (lf 140752723378208) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403111055) (lf 1080976069681348684) (lf 1153022670682914852) (lf 10403111055)) (node (lf 17114325167) (lf 1080958476622889004) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 9298185947122674466894) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 17181671523) (lf 3162391) (lf 3162391)))) (node (node (node (lf 139271) (lf 3277145) (lf 6125057700878335901710) (lf 139271)) (node (lf 11611234443) (lf 810743593928343580) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 8855274923874838855732) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 1035953265466703968) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957263) (lf 94566925828124) (lf 8560262109091584475156) (lf 5435957263)) (node (lf 132503030849709) (lf 126450682986524) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298454544) (lf 8855355991966666555450) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 1022405086275698708) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 963865986829303854) (lf 7010510433512864399392) (lf 5972893717)) (node (lf 8120639529) (lf 8043618180232095678508) (lf 8120639529) (lf 8120639529)) (node (lf 119311374549144) (lf 1080976068271833164) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153060609606975708) (lf 1022425978204897318) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6509830161) (lf 8926265428) (lf 7674728331454972461094) (lf 6509830161)) (node (lf 13356277955) (lf 7600896323561772761134) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 117655797940308) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 990873291277369356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253521) (lf 3424613) (lf 6493929535256949604372) (lf 1253521)) (node (lf 97318390292621) (lf 927840484519739420) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 8043708256622689763380) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 9372026978707803340900) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 5637373957) (lf 7969786155846221561878) (lf 14027202705)) (node (lf 1482931) (lf 1080983764853276700) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 1026922976333430842) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 1022413882503069718) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 981883683739484212) (lf 1153022670414479392) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 8855364991469339918380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832845004) (lf 1135019264605683788) (lf 14832845004) (lf 14832845004)) (node (lf 141304291885296) (lf 140754334122032) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 99517413499043) (lf 1135024762902249558) (lf 990899681972748336) (lf 99517413499043)) (node (lf 125907840344261) (lf 927837186387722286) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 1144039658134208596) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309873) (lf 7969714092754625363980) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 7969732107153134878732) (lf 155653)) (node (lf 8412490009117514285188) (lf 125353386082400) (lf 1153035865627951152) (lf 8412490009117514285188)) (node (lf 1026932878649892996) (lf 963865983540953134) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751488355205353373736) (lf 131949449314388) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1646761) (lf 3457383) (lf 6789095454835348815892) (lf 1646761)) (node (lf 130303739076749) (lf 1026919677798285340) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301387) (lf 9371873829932193398836) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735119) (lf 9298240003512342544486) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422724115) (lf 117653515763719) (lf 7969885235038023893014) (lf 3422724115)) (node (lf 1466531) (lf 126450683084828) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 8043744288718243676218) (lf 14698569923) (lf 14698569923)) (node (lf 8389566565) (lf 124809334931478) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 1080962875676033076) (lf 8560145022098342395936) (lf 14698111123)) (node (lf 3959857197) (lf 94564443127852) (lf 3959857197) (lf 3959857197)) (node (lf 14698602703) (lf 1035940072535146572) (lf 14698602703) (lf 14698602703)) (node (lf 17249042672) (lf 124809335210040) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1138823) (lf 3342663) (lf 990906276626694156) (lf 1138823)) (node (lf 2751782949) (lf 1135033558256893957) (lf 1153040264211398712) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 8486484154289517969454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 9371972927815693402198) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 1153009475469443092) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 1135009369000722460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 8412697181293080428596) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 1022413881831981068) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801187861) (lf 138547391594524) (lf 990888685379911706) (lf 46732801187861)) (node (lf 134702591025317) (lf 1144046255204073500) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511405016791359471638) (lf 1035930175722487866) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 1022407286104293408) (lf 17114783959) (lf 17114783959))) (node (node (lf 1946329101) (lf 1080966174076698682) (lf 140752253616160) (lf 1946329101)) (node (lf 4228341807) (lf 9371927868729675431980) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401054597152) (lf 8412679181188222074958) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244301) (lf 124809335324742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3391829) (lf 7674539167076483022862) (lf 1220741)) (node (lf 15637749925) (lf 918828887084204060) (lf 1153040265150922822) (lf 15637749925)) (node (lf 14564270279) (lf 9372026949020989390894) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 8486529214475047567450) (lf 2056363) (lf 2056363))) (node (node (lf 9961593089371192508422) (lf 3473789) (lf 7969822183543728963604) (lf 9961593089371192508422)) (node (lf 8781505959783715618958) (lf 113256140750876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1080962874669400116) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 1022413881966198798) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429659287) (lf 1026915281966759980) (lf 1153049058291286042) (lf 14429659287)) (node (lf 16577405079) (lf 7896017206044386557996) (lf 16577405079) (lf 16577405079)) (node (lf 66526963769431) (lf 1144016568390189114) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 1022421580024102948) (lf 1007675) (lf 1007675))) (node (node (lf 1564827) (lf 113255335444487) (lf 1153040262869221412) (lf 1564827)) (node (lf 516129) (lf 9372080991117006307372) (lf 516129) (lf 516129)) (node (lf 9003074085041039229092) (lf 9371981930616901648462) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326231) (lf 5903597691702104670220) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335897) (lf 3473755) (lf 7969786151448175050766) (lf 335897)) (node (lf 12550758539) (lf 963865983540641820) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 918833285667848244) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 1135033558256894048) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436088337) (lf 95660598853639) (lf 7010456384819777716246) (lf 5436088337)) (node (lf 1080961229026328744) (lf 981902372551442460) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178579145) (lf 7896134307331279798330) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007251) (lf 1022424877485293588) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 95666438078510) (lf 7010555469509138186272) (lf 10805780631)) (node (lf 101716906541208) (lf 9297996777246626889772) (lf 101716906541208) (lf 101716906541208)) (node (lf 1558312547387064346) (lf 963882476886474828) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 14093884496544902529086) (lf 140752723427366) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422871587) (lf 131950321729620) (lf 7674674293757002055728) (lf 3422871587)) (node (lf 14161633475) (lf 8412553062806469427246) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1135026961187029076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162407) (lf 6493947545257412608012) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 7969786150348663422988) (lf 548871)) (node (lf 1368103) (lf 8926462048) (lf 140752253747248) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 95665565368366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 139646433427540) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812045835) (lf 3359083) (lf 990876590349172756) (lf 1812045835)) (node (lf 1062946280693907596) (lf 1135006070465789980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793849485) (lf 1026919677798547508) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734831) (lf 9372081023002843512934) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 9060483100) (lf 7010483408616565243930) (lf 10403094675)) (node (lf 1482805) (lf 139646433230876) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 8855401027962940342330) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 1022408385213284378) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073868947) (lf 1144013270325116980) (lf 990899680899006496) (lf 120409073868947)) (node (lf 8389091357) (lf 1144008871808499756) (lf 8389091357) (lf 8389091357)) (node (lf 1794255) (lf 9298239989218691383372) (lf 1794255) (lf 1794255)) (node (lf 3416479) (lf 1022431477373730878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1153040261258608652) (lf 1335435)) (node (lf 3288670245) (lf 1144040757645852679) (lf 7969930293024530235454) (lf 3288670245)) (node (lf 4899528773) (lf 1080959575597514798) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 9371981935014948159574) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 990882087907393556) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 963882476215304220) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758551566) (lf 9298140896832749518900) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312604388730732592) (lf 1022425976460066828) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 99516071190675) (lf 783720902088310828) (lf 7969822186842263846938) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 6862972516317008347180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16577667287) (lf 1144016568389992506) (lf 16577667287) (lf 16577667287)) (node (lf 2023639) (lf 1022421579755667488) (lf 2023639) (lf 2023639))) (node (node (lf 1319067) (lf 1135009369605242938) (lf 7674638258362913259556) (lf 1319067)) (node (lf 12819325103) (lf 1135001672419639340) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 9298122896727891165262) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 1044959922079203408) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3359063) (lf 6493974567954688507918) (lf 188423)) (node (lf 1400875) (lf 981879282806915100) (lf 1153040265822011472) (lf 1400875)) (node (lf 15638012101) (lf 7527109350565335220276) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 9298194960918998990938) (lf 7584194661) (lf 7584194661))) (node (node (lf 113811198697611) (lf 3408255) (lf 990896381558767636) (lf 113811198697611)) (node (lf 62125695688749) (lf 113257751363612) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 9372080995515052818484) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464106941382832) (lf 1022431474152505358) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1253401) (lf 1135001673023848492) (lf 7010501426313609642016) (lf 1253401)) (node (lf 1107989974287270054) (lf 8855247897879028072492) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769369) (lf 8043708269816829296716) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056379) (lf 1022435873675477028) (lf 2056379) (lf 2056379))) (node (node (lf 1564815) (lf 1080977169327194190) (lf 7231916401692590342182) (lf 1564815)) (node (lf 466993) (lf 7896017207143898185774) (lf 466993) (lf 466993)) (node (lf 1892455) (lf 1135020364117508174) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 5682263784414951669772) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253511) (lf 3408225) (lf 7969876223440722624526) (lf 1253511)) (node (lf 24741897609229) (lf 1035923578652311580) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 8412634130898297126964) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 138546787582048) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456911) (lf 98959536390151) (lf 7010483406417541988374) (lf 11879456911)) (node (lf 1080961228892078224) (lf 1080981565829988380) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823360118928) (lf 8855364999165921312826) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023603) (lf 124809334915092) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 918833285130780677) (lf 1153018272367902752) (lf 12416393365)) (node (lf 3959775259) (lf 8043699245025388494892) (lf 3959775259) (lf 3959775259)) (node (lf 14832853195) (lf 9371909871923351961676) (lf 14832853195) (lf 14832853195)) (node (lf 17249067255) (lf 1022431476434206768) (lf 17249067255) (lf 17249067255))) (node (node (lf 8338730055520019054755) (lf 117656804655190) (lf 1153022671488221232) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 9297996778346138517550) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 8053850196) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309863) (lf 990876589812301836) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 7010591487311040937996) (lf 286739)) (node (lf 10847144904496058220550) (lf 1035953267681312868) (lf 990896383974686776) (lf 10847144904496058220550)) (node (lf 118211393167559) (lf 963865984212058158) (lf 118211393167559) (lf 118211393167559)) (node (lf 1049465172316979368) (lf 9298140915524447191126) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403029131) (lf 3285391) (lf 6493974571253223391252) (lf 10403029131)) (node (lf 26941189349391) (lf 102260219002908) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 1135006070466052148) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 1144052852273938552) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 126450682527751) (lf 8560009910810986151962) (lf 12013723795)) (node (lf 29140480991253) (lf 1135032458745249820) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623764) (lf 981886979791339578) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443547829) (lf 1022424877887946778) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236557) (lf 102263507550266) (lf 7969930276531855818784) (lf 18143888236557)) (node (lf 368669) (lf 963864886311043116) (lf 368669) (lf 368669)) (node (lf 2089175) (lf 9372081008709192351820) (lf 2089175) (lf 2089175)) (node (lf 3178761) (lf 1022425980218163268) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3490127) (lf 6124985643284297842702) (lf 1597603)) (node (lf 7046832169) (lf 138547391594616) (lf 8560262132181328658494) (lf 7046832169)) (node (lf 5436416069) (lf 9298185929530488422446) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 1135024762164019286) (lf 1941675) (lf 1941675))) (node (node (lf 112711552868493) (lf 3473785) (lf 7674593213570546450452) (lf 112711552868493)) (node (lf 131404458762415) (lf 1035940071326973980) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858267791) (lf 1080962874132398132) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419363505) (lf 1044959917515800588) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 98966046916740) (lf 918828890909671468) (lf 7969876230037792391194) (lf 98966046916740)) (node (lf 1098979476296204436) (lf 8043564137036567134252) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211661586583) (lf 8855473085556978401338) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 1022435873407041568) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819112079) (lf 963882479369502796) (lf 1153018272636338212) (lf 12819112079)) (node (lf 140200551866543) (lf 9371972904725949218860) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 113257751511118) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 140751984681048) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3490135) (lf 7969714093854136991758) (lf 1237127)) (node (lf 11745468587) (lf 94566053412892) (lf 140752254074968) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 8043618184630142189620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 9372026973210245202010) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 3539327) (lf 8560226080294565445652) (lf 1140973581)) (node (lf 7583703085) (lf 119852807913500) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192721) (lf 8043699252721969889338) (lf 62128917192721) (lf 62128917192721)) (node (lf 974931) (lf 140752723230734) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 918829990421299246) (lf 1153011675298037792) (lf 5972893719)) (node (lf 1107989973884518550) (lf 7600896322462261133356) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14564376776) (lf 112156629172300) (lf 14564376776) (lf 14564376776)) (node (lf 141304224653533) (lf 1022413883576811558) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53328528777233) (lf 117653516222471) (lf 1153018272770555942) (lf 53328528777233)) (node (lf 1441185969377509408) (lf 8855247898978539700270) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563297027211302) (lf 1026938369496236116) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 6789068428839538032652) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3514795) (lf 1153040261392826382) (lf 1253509)) (node (lf 3020201997) (lf 1144009971319816220) (lf 3020201997) (lf 3020201997)) (node (lf 8043708269824413548682) (lf 9371864822732938641460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 9298194966416557129828) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 102263641554972) (lf 1153009475603660822) (lf 14026940557)) (node (lf 3959840803) (lf 119853210615836) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 963872580610719802) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 1022405086409916438) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 98964972666932) (lf 7969822190140798730272) (lf 14564139161)) (node (lf 1126004372998078634) (lf 7896134299634698403884) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224362949183415074970) (lf 9298140910026889052236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067199) (lf 1044959919931719728) (lf 17249067199) (lf 17249067199))) (node (node (lf 88255274378863047984037892) (lf 117656670634070) (lf 1153025970023153712) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 7896125293534955274286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500754985) (lf 1080989262411497556) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 6789122472035066576908) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 990896381021896716) (lf 1138821)) (node (lf 15503515811) (lf 1144039658134208519) (lf 990906279579484216) (lf 15503515811)) (node (lf 127008023044291) (lf 9298122879135705120814) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 8486529212276024311894) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3457393) (lf 7674566191972782178324) (lf 11476787339)) (node (lf 34637770711055) (lf 1026922976333217820) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 963869284357554228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040714415) (lf 1022401787203895308) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 8053293061) (lf 6789194537325686030362) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 1135033558256893980) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 981886981401952314) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 124809334964250) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946378253) (lf 981886982408585274) (lf 990910676015448096) (lf 1946378253)) (node (lf 8389042221) (lf 8412697176895033917484) (lf 8389042221) (lf 8389042221)) (node (lf 193520556769360) (lf 1080977167783460942) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293449) (lf 1044959921273897028) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3260753) (lf 990873291411587086) (lf 172037)) (node (lf 12416524455) (lf 1144052852877934716) (lf 8560226106682844512324) (lf 12416524455)) (node (lf 7047094345) (lf 9298194936729743179822) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1080983764853325914) (lf 1958059) (lf 1958059))) (node (node (lf 918828891447050372) (lf 3375485) (lf 7969786154746709934100) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 1144026463994478620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893197967) (lf 9298185932829023305780) (lf 13893197967) (lf 13893197967)) (node (lf 141303419314385) (lf 1022401787338113038) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256777027746147745798) (lf 981879285692973100) (lf 990910675612794906) (lf 10256777027746147745798)) (node (lf 12819308695) (lf 9371729710346070769708) (lf 12819308695) (lf 12819308695)) (node (lf 9076770979996205891734) (lf 1080966173204283450) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496542763149099064) (lf 140754333990944) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12819062935) (lf 112159112495180) (lf 7674728330355460833316) (lf 12819062935)) (node (lf 2089151) (lf 9298239971626505338924) (lf 2089151) (lf 2089151)) (node (lf 107598678076771388835266596) (lf 9371972923417646891086) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 17181728988) (lf 3211543) (lf 3211543)))) (node (node (node (lf 139269) (lf 3342681) (lf 6493992582353198022670) (lf 139269)) (node (lf 11745452195) (lf 837765192095219740) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 837768494790950964) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 1080989262411497568) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731789) (lf 94560953008135) (lf 1153040261795479572) (lf 2214731789)) (node (lf 132503030849681) (lf 131948912214044) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901350691461164236816) (lf 918836586618650682) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111830139851395718072385586) (lf 1022407285298987028) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 95666437881902) (lf 7674593220167616217120) (lf 3825475609)) (node (lf 8120639513) (lf 837764095133827116) (lf 8120639513) (lf 8120639513)) (node (lf 119311374549144) (lf 112158239785036) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153060609606910172) (lf 1022431475763118118) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10625756950164750401552) (lf 6443139079) (lf 7969876236634862157862) (lf 10625756950164750401552)) (node (lf 13624713411) (lf 837765193840148526) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 1135024762163740756) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 8559955859918876213260) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384593) (lf 3457381) (lf 6789077440436839301140) (lf 1384593)) (node (lf 95119232770189) (lf 98961684070428) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 927840485727911988) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 1135032458745413732) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674638256168252850316) (lf 8926167068) (lf 1153018271696814102) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 119854821228572) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 1035930175722389562) (lf 6107586627) (lf 6107586627)) (node (lf 8389599349) (lf 1022424877619511318) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738707979) (lf 98964972765236) (lf 7305766425083811184672) (lf 50031738707979)) (node (lf 483381) (lf 927836089292013612) (lf 483381) (lf 483381)) (node (lf 16913244378) (lf 1144026463994642508) (lf 16913244378) (lf 16913244378)) (node (lf 141304291885296) (lf 1022424879901212728) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 125906229436579) (lf 119855693693018) (lf 1153029268558086192) (lf 125906229436579)) (node (lf 918844288368394372) (lf 8043708253324154880046) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738601) (lf 1080990361923141716) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277107) (lf 990879888347234316) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 7010510422517748121612) (lf 548869)) (node (lf 8412526037914533249156) (lf 126452897726560) (lf 990910677089189936) (lf 8412526037914533249156)) (node (lf 1630279) (lf 95663954755630) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 1135039055815114836) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7379454317793767374980) (lf 3228009) (lf 7231817312605183361044) (lf 7379454317793767374980)) (node (lf 792728653582860428) (lf 1035926877187244060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 963869282075836468) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 9372026979807314968678) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 117656804573212) (lf 140752253534230) (lf 1812127763)) (node (lf 1466515) (lf 131948912312348) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 963872581281824826) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 1044959918186889238) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627467) (lf 98964972961844) (lf 1153025968949411872) (lf 12550627467)) (node (lf 3959857181) (lf 1080958476085788716) (lf 3959857181) (lf 3959857181)) (node (lf 17114554583) (lf 9298194953222417596492) (lf 17114554583) (lf 17114554583)) (node (lf 3195139) (lf 1044959920468590648) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3375437) (lf 1153035863212032012) (lf 1204359)) (node (lf 3288670247) (lf 1135033558861054054) (lf 1044956072177893432) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 8855419035764380090414) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 8855473100950141190230) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 3424627) (lf 6493992585651732906004) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 1144016568389681180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 8486484157588052852788) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 1022418279878557708) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83417800140907063963435012) (lf 138547525812252) (lf 1153018271965249562) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 138546787581980) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419007622332438) (lf 1080966172667281466) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 1022408385615937568) (lf 2089207) (lf 2089207))) (node (node (lf 10805797015) (lf 1080966174210916410) (lf 1153049058693939232) (lf 10805797015)) (node (lf 8523341883) (lf 1026915279752134700) (lf 8523341883) (lf 8523341883)) (node (lf 1859683) (lf 8486466157483194499150) (lf 1859683) (lf 1859683)) (node (lf 3260685) (lf 1044959921408114758) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3424597) (lf 7969687072256372719630) (lf 1351813)) (node (lf 12416589993) (lf 927836086473162780) (lf 140752253927494) (lf 12416589993)) (node (lf 15638012103) (lf 1135002771931463726) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 9298185953719744233562) (lf 1663147) (lf 1663147))) (node (node (lf 9961593105863934074886) (lf 3506557) (lf 1153022669609173012) (lf 9961593105863934074886)) (node (lf 8781505959233624260750) (lf 1026933971449659420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 9298239976024551850036) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464107210014896) (lf 1022418280012775438) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237139) (lf 1080958477495304236) (lf 6125057710773940551712) (lf 1237139)) (node (lf 12819161239) (lf 8043591158634331406380) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348761) (lf 9372080998813587701818) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072827) (lf 1022424878559035428) (lf 2072827) (lf 2072827))) (node (node (lf 12819030159) (lf 963883579015348302) (lf 1044956070835716132) (lf 12819030159)) (node (lf 4228325425) (lf 6862999539014284247086) (lf 4228325425) (lf 4228325425)) (node (lf 8707908163813707907236) (lf 1080977168320561230) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162395) (lf 6124958620587021942796) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598057) (lf 3490139) (lf 990888684574605326) (lf 598057)) (node (lf 6862972516324592599178) (lf 981880382318559260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 7896125296833490157620) (lf 14698520779) (lf 14698520779)) (node (lf 16175177901) (lf 1144040757645852768) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 95666571690012) (lf 7674539171474529533974) (lf 5436219409)) (node (lf 8855234388183685070992) (lf 117654187327516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579089) (lf 927843784262795322) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007219) (lf 1022425976996937748) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 1135002772535476270) (lf 7674638256163890004000) (lf 12416393367)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 1558312547386998810) (lf 8855401037858544992332) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1720444884832141374) (lf 1022418282294476848) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11208532131) (lf 8926462036) (lf 7969822198936891752496) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 8486340039101441851438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 1144034160575987796) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 6789095450437302304780) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 990888684440387596) (lf 155659)) (node (lf 56628003282983) (lf 138547391594592) (lf 1153049059767681072) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 1135002771931168814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 1144052852273938516) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1812062219) (lf 3391851) (lf 8559982885914686996500) (lf 1812062219)) (node (lf 1062944631225090188) (lf 1144013269854748700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301381) (lf 1035926877187506228) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194319) (lf 1135039055815180400) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 125353251864604) (lf 7674566195271317061658) (lf 12013707411)) (node (lf 31339638579237) (lf 1035953265466703900) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 963872582892437562) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 1022413882771505178) (lf 7852433461) (lf 7852433461))) (node (node (lf 120409073868939) (lf 918836587491065914) (lf 1153029267484344352) (lf 120409073868939)) (node (lf 434221) (lf 8043744281021662281772) (lf 434221) (lf 434221)) (node (lf 2089179) (lf 9372026965513663807564) (lf 2089179) (lf 2089179)) (node (lf 3514795) (lf 1022435875420307518) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3408207) (lf 140752253452300) (lf 1597579)) (node (lf 3825541157) (lf 1135039056419192944) (lf 990906279982137406) (lf 3825541157)) (node (lf 5436416071) (lf 1135002771931267118) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 1080981566367072342) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 1153011674492731412) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 981896874993221660) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920480632667160590) (lf 9371927873127721943092) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419363561) (lf 1022431474018287628) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 810731505810817156) (lf 783720902222528556) (lf 990893083426488346) (lf 810731505810817156)) (node (lf 1098979476296319124) (lf 7600842279266732589100) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564384919) (lf 1026922977675739194) (lf 14564384919) (lf 14564384919)) (node (lf 66528440295513) (lf 1022424878290599968) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805764239) (lf 1135009369739460666) (lf 7969786163542802956324) (lf 10805764239)) (node (lf 1564859) (lf 1144008871808598060) (lf 1564859) (lf 1564859)) (node (lf 1892579) (lf 8855419053356566134862) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 140752723771472) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3408215) (lf 6789122473134578204686) (lf 319495)) (node (lf 3154485291) (lf 94564442800156) (lf 1044956073788506192) (lf 3154485291)) (node (lf 14564335817) (lf 7600896326860307644468) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 9371981937213971415130) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892968591) (lf 3441023) (lf 7969876226739257507860) (lf 13892968591)) (node (lf 3288719401) (lf 1135020364117164060) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395921) (lf 7600977394952135344186) (lf 53331750395921) (lf 53331750395921)) (node (lf 9445818463007429755056) (lf 1022435872199081998) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1677910037) (lf 1135001673158066220) (lf 7231862355198526914592) (lf 1677910037)) (node (lf 1107989974287270038) (lf 9297969755648862617644) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103971162662587912732344344) (lf 9298086866831360507980) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072701) (lf 124809335046180) (lf 2072701) (lf 2072701))) (node (node (lf 855771900466610318) (lf 113258624122958) (lf 7674638259462424887334) (lf 855771900466610318)) (node (lf 466977) (lf 8043591159733843034158) (lf 466977) (lf 466977)) (node (lf 57731273252903) (lf 1144027563506466894) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 5903624713299868942348) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3440993) (lf 990906276760911886) (lf 1384583)) (node (lf 3288703013) (lf 1080959575597105180) (lf 3288703013) (lf 3288703013)) (node (lf 13893197963) (lf 8855355988668131672116) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 139646433427552) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026940559) (lf 98965106622492) (lf 7305631311597431685142) (lf 14026940559)) (node (lf 1466419) (lf 117655797940252) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 927843785873408058) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056419) (lf 1044959918052671508) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 918833288956182580) (lf 7010591498306157215776) (lf 14563877013)) (node (lf 34638576115739) (lf 918828888426643500) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853147) (lf 981896875395989580) (lf 14832853147) (lf 14832853147)) (node (lf 141304358953151) (lf 972874283179769904) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351717) (lf 1026938371845161046) (lf 7674701315354766327856) (lf 1351717)) (node (lf 55531042086981) (lf 9371783754641110941742) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 138546787385428) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 1153006176397639692) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 990893082486964236) (lf 548883)) (node (lf 10847144907794660253702) (lf 1080989263820882020) (lf 1153025970560024632) (lf 10847144907794660253702)) (node (lf 127008023060679) (lf 8412679163596036030510) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110232232) (lf 1026938369496318038) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476770955) (lf 3375473) (lf 6789122476433113088020) (lf 11476770955)) (node (lf 34637904994343) (lf 963872580610506780) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793800333) (lf 1144013269855010868) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 1022395190134030348) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 126452897726492) (lf 1153009475872096282) (lf 14161207443)) (node (lf 3825639461) (lf 1144039658134208540) (lf 3825639461) (lf 3825639461)) (node (lf 102762974708232082422267924) (lf 8412697184591615311930) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523817079) (lf 1022425977399590938) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214830107) (lf 102263641767994) (lf 990906277968871456) (lf 2214830107)) (node (lf 1024045) (lf 9298122878036193493036) (lf 1024045) (lf 1024045)) (node (lf 2089167) (lf 963883575726997582) (lf 2089167) (lf 2089167)) (node (lf 3211529) (lf 1022431477776384068) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 6493920524759159963662) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 138546787581959) (lf 1153040264614051902) (lf 7046897705)) (node (lf 5973286981) (lf 9371972905825460846638) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 1144031961552978006) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 3506553) (lf 6789194534027151147028) (lf 774698310208405636)) (node (lf 96218744414351) (lf 1080976068271767580) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730831) (lf 1135006070466150452) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 140752723214348) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 98966248267908) (lf 927836090164428844) (lf 7969885237237047148570) (lf 98966248267908)) (node (lf 12819308723) (lf 783720899605282860) (lf 12819308723) (lf 12819308723)) (node (lf 16577650887) (lf 1035930176930496570) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164280) (lf 124809335013408) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319055) (lf 963882479503720524) (lf 990893084097576996) (lf 1319055)) (node (lf 17114325179) (lf 8855473077860397006892) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 1135020364117311566) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 140752723837016) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3178841) (lf 990879888481452046) (lf 1368199)) (node (lf 11611234467) (lf 1135001672419213340) (lf 1153049062452035672) (lf 11611234467)) (node (lf 1663051) (lf 837768493180338228) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1135026961187274842) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731791) (lf 98964972404743) (lf 1153035863748902932) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 6443139100) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553310987325458780586000) (lf 918836585008037946) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 1022399588717477908) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 95666437783598) (lf 6494001599448057430048) (lf 2214797333)) (node (lf 1515577) (lf 837764094328520748) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 1026932871938080844) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345131228) (lf 1022418281623388198) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830173) (lf 119855693643860) (lf 8560118003799113007142) (lf 6509830173)) (node (lf 1597507) (lf 810743598491795502) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 1035945568885194836) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326241) (lf 7010429357724455305228) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384581) (lf 3375461) (lf 140752253468686) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 837768490630152220) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 927840484922605620) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 9371981942711529554020) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 112159246352412) (lf 6125057705276382412822) (lf 11879587985)) (node (lf 3959840787) (lf 1026940568519524380) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 981886979388637242) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 1022407285433204758) (lf 1728691) (lf 1728691))) (node (node (lf 7969822190145161576596) (lf 963869285229969460) (lf 990893083829141536) (lf 7969822190145161576596)) (node (lf 1126004372998078618) (lf 8043708252224643252268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766861) (lf 1026932871938179148) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445881521099734106302) (lf 140749300326448) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414891845003001860) (lf 1135024762768031830) (lf 7674728336952530599984) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904068) (lf 918829987938271278) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 125352379449428) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178801) (lf 7010483400919983849484) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1153025967607234572) (lf 1204357)) (node (lf 15503581351) (lf 1080990363332509798) (lf 1153035866164822072) (lf 15503581351)) (node (lf 127008023109831) (lf 9371909855430677545006) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 8855464093750886432854) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3482023) (lf 7969714097152671875092) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1035930175722176540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 9298122882434240004148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 1022405085738827788) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 8926461980) (lf 7010555466210603302938) (lf 1220629)) (node (lf 101716973740197) (lf 1144040757645852700) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 9298140900131284402234) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 1044959918455324698) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 102263507648570) (lf 8560262115688654241824) (lf 18143888187405)) (node (lf 8389042205) (lf 8486484153190006341676) (lf 8389042205) (lf 8389042205)) (node (lf 193520556769312) (lf 113257751412814) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326217) (lf 140752723673156) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3293521) (lf 6124994650483552600078) (lf 303109)) (node (lf 15637749927) (lf 783720896249823260) (lf 8560262135479863541828) (lf 15637749927)) (node (lf 7047159881) (lf 9371981913024715604014) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 119854821277786) (lf 1859787) (lf 1859787))) (node (node (lf 918828891648401540) (lf 3391869) (lf 990888684977258516) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 113255335444508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893165199) (lf 9371972909123995729972) (lf 13893165199) (lf 13893165199)) (node (lf 141303419314353) (lf 1022405085873045518) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1252047977019793414) (lf 981879285827190828) (lf 8560262112390119358490) (lf 1252047977019793414)) (node (lf 16577454265) (lf 6862999537914772619308) (lf 16577454265) (lf 16577454265)) (node (lf 1777753) (lf 9298239979323086733370) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 1022408385884373028) (lf 1024123) (lf 1024123))) (node (node (lf 1269911) (lf 1135019265209892940) (lf 7969876235535350530084) (lf 1269911)) (node (lf 17114325167) (lf 9372026947921477763116) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644005) (lf 8855473096552094679118) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227927) (lf 17181925596) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204817) (lf 3359067) (lf 7969741115451901263886) (lf 204817)) (node (lf 12550791339) (lf 918829986595848220) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 9297996781644673400884) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 1144039658134208608) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 94567060045852) (lf 1044956069761974292) (lf 3288473613)) (node (lf 132503030833321) (lf 8053751836) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595533) (lf 9298077849736501100602) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 1022408384810631188) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 95666572099630) (lf 7969741125347505913888) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 8412553061706957799468) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564262040) (lf 1135019264605585484) (lf 14564262040) (lf 14564262040)) (node (lf 1139548161054703836) (lf 1022435873809694758) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805772432) (lf 125353251864660) (lf 7969930279830390702118) (lf 10805772432)) (node (lf 14161584323) (lf 7896044228741662457902) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 1144031961552699476) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 1153002877862707212) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646737) (lf 3506533) (lf 7010438369321756573716) (lf 1646737)) (node (lf 97318390243469) (lf 963869282075574300) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 8855364995867386429492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 1144039658134372452) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 5637373959) (lf 1153022669743390742) (lf 1204243)) (node (lf 12148170915) (lf 1135026961187029020) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 102262635135034) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 1022425977131155478) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404224881745549475850) (lf 1026919680013271092) (lf 7674701306558673305632) (lf 10404224881745549475850)) (node (lf 483373) (lf 9371873825534146887724) (lf 483373) (lf 483373)) (node (lf 138553297944780) (lf 8486529206778466173004) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249059068) (lf 1022425979412856888) (lf 17249059068) (lf 17249059068))) (node (node (lf 99517413531813) (lf 1080983766262743130) (lf 7969885249331675054128) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 927837187193028654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 126451891093588) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277113) (lf 8560009903114404757516) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 6789194529629104635916) (lf 90119)) (node (lf 8412526040113556504708) (lf 131950321729632) (lf 8560262124484747264048) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 1035923578652622894) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 1144046255204073556) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 3309929) (lf 7674539170375017906196) (lf 1138699)) (node (lf 1062946280693907620) (lf 1080962874132037660) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793849541) (lf 981883680853753908) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 1135033558257041510) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422773267) (lf 119855827861532) (lf 6493974574551758274586) (lf 3422773267)) (node (lf 12550824099) (lf 8053850140) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 8412679170193105797178) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566517) (lf 1022405086678351898) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111115) (lf 1135006071070359604) (lf 7674728328156437577760) (lf 14698111115)) (node (lf 8389091381) (lf 94566053740588) (lf 8389091381) (lf 8389091381)) (node (lf 1794263) (lf 9371981929517390020684) (lf 1794263) (lf 1794263)) (node (lf 3260675) (lf 140752723574840) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3391821) (lf 990910674673270796) (lf 1335431)) (node (lf 3825541159) (lf 1135033558256893959) (lf 140752253812792) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 981880384332185646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 1035945570093285462) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 3473779) (lf 6789140490831622602772) (lf 42334217805837)) (node (lf 97318524510375) (lf 927853678659469340) (lf 97318524510375) (lf 97318524510375)) (node (lf 43435743043599) (lf 8855419039062914973748) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510795824) (lf 1022421578413490188) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980732527781374738436) (lf 139646903238684) (lf 7010591495007622332442) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 139646433427484) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384979) (lf 102262635233338) (lf 14564384979) (lf 14564384979)) (node (lf 16577781975) (lf 1022413883174158368) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797007) (lf 102263507845178) (lf 6494001601647080685604) (lf 10805797007)) (node (lf 8523341871) (lf 1080958476085887020) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 8855401038958056620110) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 1022435876628267088) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3473749) (lf 990876589946519566) (lf 1613957)) (node (lf 15637815465) (lf 94563637493788) (lf 990910679236673616) (lf 15637815465)) (node (lf 14027399365) (lf 1144009971320422446) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 8855473103149164445786) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 96216999387275) (lf 3359103) (lf 7674701299961603538964) (lf 96216999387275)) (node (lf 1450033) (lf 1035941170838618140) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 9372026952319524274228) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 1022424877082640398) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429642899) (lf 1080958477629521964) (lf 6493992592248802672672) (lf 14429642899)) (node (lf 16577454247) (lf 810742497369554988) (lf 16577454247) (lf 16577454247)) (node (lf 66526963769429) (lf 927853679062138956) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089211) (lf 1022425978070679588) (lf 2089211) (lf 2089211))) (node (node (lf 1237135) (lf 1035941172919189582) (lf 140752253648932) (lf 1237135)) (node (lf 4228325409) (lf 7600869301964008489006) (lf 4228325409) (lf 4228325409)) (node (lf 9003056068993060733092) (lf 9298239990318203011150) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 7010402336126691033100) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 1153018271159943182) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 95663954444316) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 8043699249423435006004) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 1135039055815114848) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 98959536390149) (lf 7969687076654419230742) (lf 9731956877)) (node (lf 1080961229026328720) (lf 1026938369496236060) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080978823360118984) (lf 8412643141396086767674) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023651) (lf 1022431474555158548) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 1135002771930857479) (lf 7969786161343779700768) (lf 14563877015)) (node (lf 4228341787) (lf 918828887621337132) (lf 4228341787) (lf 4228341787)) (node (lf 12765696388194831515674) (lf 963882478497087564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832075838) (lf 1022421580829409328) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11476967587) (lf 138547391594580) (lf 990893084902883376) (lf 11476967587)) (node (lf 1613893) (lf 8855274920576303972398) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 125351037239380) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227943) (lf 7674539165976971395084) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3195205) (lf 8560081960708442816524) (lf 286731)) (node (lf 10846892702916925472774) (lf 139646903238752) (lf 7674701319752812838968) (lf 10846892702916925472774)) (node (lf 98531217821735768226848774) (lf 1144009971320127534) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992019110461608) (lf 981902372954128470) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033385995) (lf 3457387) (lf 1153006176934510612) (lf 5033385995)) (node (lf 1062946280693858444) (lf 918836583665713180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 1080962874132299828) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 1144046255204139120) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 125351036682247) (lf 7969714100451206758426) (lf 14161191059)) (node (lf 31339638579221) (lf 1080989262411497500) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486623812) (lf 9298122885732774887482) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549861) (lf 1022418280818081818) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983751221386) (lf 927843786745823290) (lf 7969885240535582031904) (lf 981886983751221386)) (node (lf 434205) (lf 963864884700430380) (lf 434205) (lf 434205)) (node (lf 17114521807) (lf 1135019264605880396) (lf 17114521807) (lf 17114521807)) (node (lf 3547567) (lf 1044959920871243838) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3440975) (lf 1153049057351761932) (lf 1335443)) (node (lf 7046766629) (lf 1135039056553410672) (lf 1153035866567475262) (lf 7046766629)) (node (lf 5973286983) (lf 1144009971320225838) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 9298239994716249522262) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136398098436) (lf 3424633) (lf 6494001592850987663380) (lf 81000834017453136398098436)) (node (lf 97318524477583) (lf 112156629106716) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448523) (lf 1026919677798645812) (lf 14027448523) (lf 14027448523)) (node (lf 132507192074417) (lf 1022435872064864268) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83572884127876) (lf 810742499852582956) (lf 7674701303260138422298) (lf 83572884127876)) (node (lf 9002839869819446395028) (lf 783720898799976492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 9298185936127558189114) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295481) (lf 1022425977802244128) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12819112087) (lf 1144016568860000314) (lf 990888686051000356) (lf 12819112087)) (node (lf 17114325179) (lf 8855464070661142249516) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 981897976518230094) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 124809335472216) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3424599) (lf 7010483402019495477262) (lf 581639)) (node (lf 3959791659) (lf 1026915279751708700) (lf 140752254009424) (lf 3959791659)) (node (lf 15638077641) (lf 837768492375031860) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 1080983765390327898) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7969930269934786052116) (lf 7600842263877932630150)) (node (lf 3288719377) (lf 1144027563506122780) (lf 3288719377) (lf 3288719377)) (node (lf 62127843418129) (lf 918836584202731578) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 124809334865934) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 810743599364210734) (lf 7969732118148251156512) (lf 2214797335)) (node (lf 1107986675349635222) (lf 9371756731943835041836) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103972048106303450790821912) (lf 963882476215369804) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436586065756268) (lf 1044959919126413348) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1318945) (lf 1135020364117164039) (lf 7969786164642314584102) (lf 1318945)) (node (lf 401441) (lf 810743596881182766) (lf 401441) (lf 401441)) (node (lf 108203214782563847118798918) (lf 9372081009808703979598) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 6124985642184786214924) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3473761) (lf 1153035863346249742) (lf 1646727)) (node (lf 26941055082509) (lf 95665565057052) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 918833288083767348) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 1144052852273938528) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715085) (lf 102258473926661) (lf 7969714098252183502870) (lf 10805715085)) (node (lf 3959857203) (lf 1135024762163740700) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823225868432) (lf 9298086856935755857978) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056371) (lf 140752723279892) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 918833285130780679) (lf 7231952427191074488352) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 9371864818334892130348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14698569883) (lf 8486484170782192386124) (lf 14698569883) (lf 14698569883)) (node (lf 17249067247) (lf 1022435874480783408) (lf 17249067247) (lf 17249067247))) (node (node (lf 55528894341157) (lf 1035945570965700694) (lf 7969849220534656024624) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 7600977388355065577518) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 139646433230932) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359023) (lf 6125039685380314759180) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 7674701295563557027852) (lf 548899)) (node (lf 10847144907794593103878) (lf 125353252028516) (lf 1153029269094957112) (lf 10847144907794593103878)) (node (lf 118211393151171) (lf 8855401021365870575662) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080992018976014504) (lf 1080981565830070358) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13624254603) (lf 3408241) (lf 7010483405318030360596) (lf 13624254603)) (node (lf 26941189316623) (lf 981886979388424220) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 8043744285419708792884) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 1022398488668962828) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 131950321729564) (lf 7674593216869081333786) (lf 12013756563)) (node (lf 3825639445) (lf 1080990361923141660) (lf 3825639445) (lf 3825639445)) (node (lf 12544308434414017740820) (lf 8486484160886587736122) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147495) (lf 1022431474957811738) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 963872583764852794) (lf 8560226086891635212320) (lf 15944730714125)) (node (lf 1024029) (lf 9371909854331165917228) (lf 1024029) (lf 1024029)) (node (lf 139652608213198) (lf 113256140800078) (lf 139652608213198) (lf 139652608213198)) (node (lf 3227913) (lf 1022435875822960708) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3211601) (lf 7010429358823966933006) (lf 1089541)) (node (lf 11342766245) (lf 138547525812344) (lf 140752253861950) (lf 11342766245)) (node (lf 7047028805) (lf 8855473078959908634670) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 9372081014206750490710) (lf 2056431) (lf 2056431))) (node (node (lf 918813498284261508) (lf 3187075) (lf 7231916391796985692180) (lf 918813498284261508)) (node (lf 105015105872015) (lf 112158239719452) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448463) (lf 1144013269855109172) (lf 14027448463) (lf 14027448463)) (node (lf 141303419347153) (lf 1022398488803180558) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 94566926155820) (lf 7969930273233320935450) (lf 1237015)) (node (lf 12416606359) (lf 783720901215895596) (lf 12416606359) (lf 12416606359)) (node (lf 14430036119) (lf 9298194943326812946490) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466033208) (lf 1044959918857977888) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1564833) (lf 1035940073407561804) (lf 8560118002699601379364) (lf 1564833)) (node (lf 1564847) (lf 9371981911925203976236) (lf 1564847) (lf 1564847)) (node (lf 107598678076773038304280644) (lf 1026933972792016974) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 127558584336488) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3227993) (lf 1153009475066789902) (lf 1630343)) (node (lf 12550774955) (lf 1144008871808172060) (lf 140753059414120) (lf 12550774955)) (node (lf 5302231115) (lf 8412553066105004310580) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 9372081016405773746266) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473615) (lf 94560953008133) (lf 990910675210141716) (lf 3288473615)) (node (lf 97318524526761) (lf 125351037141020) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553901283135817486237712) (lf 8486421110491804434490) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 1022401787740766228) (lf 811091) (lf 811091))) (node (node (lf 3825410069) (lf 963865986695086126) (lf 6789149504627947126816) (lf 3825410069)) (node (lf 8120639541) (lf 7896044227642150830124) (lf 8120639541) (lf 8120639541)) (node (lf 14564376728) (lf 1035940071327039564) (lf 14564376728) (lf 14564376728)) (node (lf 1153060609606975724) (lf 1022424878693253158) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6509830169) (lf 6443139077) (lf 1153025969352065062) (lf 6509830169)) (node (lf 4765294659) (lf 9371756733043346669614) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 1080981565829988436) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178789) (lf 7969660049559096819724) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646725) (lf 3391845) (lf 5903633724897170210836) (lf 1646725)) (node (lf 97318390292645) (lf 918833285130780700) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 7896134304032744914996) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 9298240002412830916708) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 113258757996572) (lf 990882088041611286) (lf 14027071633)) (node (lf 11289668610479358230546) (lf 1035947767908483100) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5704933395) (lf 102261024522298) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056518695862450) (lf 1022408384944848918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 963869285364187188) (lf 8560118000500578123808) (lf 1269787)) (node (lf 1126002723126591642) (lf 927836087681400876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553297944780) (lf 1080976068271931468) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304359002353) (lf 140752723509296) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88255274414894044227608580) (lf 1135024762163740679) (lf 7969876242132420296752) (lf 88255274414894044227608580)) (node (lf 125907840311491) (lf 9298077843139431333934) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 1135032458745249876) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211569) (lf 7674566187574735667212) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 7969876222341210996748) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1080990363466727526) (lf 990910677626060856) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 981880382721572910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 1026938370838528086) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3506545) (lf 990879888884105236) (lf 11476885643)) (node (lf 91277957880799342247591950) (lf 1080966172666970140) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 9371909858729212428340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 1022407284762116108) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509587) (lf 8053293063) (lf 7674638252865355120666) (lf 46731190509587)) (node (lf 99517816152213) (lf 131949449314332) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 9371927876426256826426) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 140752723329050) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830101) (lf 102263641866298) (lf 1153040262600785952) (lf 2214830101)) (node (lf 8388976669) (lf 8855419034664868462636) (lf 8388976669) (lf 8388976669)) (node (lf 193520556703776) (lf 1135020364117213262) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178765) (lf 1022431477910601798) (lf 3178765) (lf 3178765)))) (node (node (node (lf 565253) (lf 3342673) (lf 6493929531958414721038) (lf 565253)) (node (lf 11879653541) (lf 810742494416699420) (lf 1153040265016705092) (lf 11879653541)) (node (lf 13490512069) (lf 1080959576134516782) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 1135026961187078234) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 3416479) (lf 1153018271562596372) (lf 1171471)) (node (lf 8781442908838841073806) (lf 963883575726948380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040714383) (lf 1035926878395613236) (lf 16040714383) (lf 16040714383)) (node (lf 132506789224625) (lf 1022407284896333838) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1252047976952643590) (lf 94566926254124) (lf 1153040262198132762) (lf 1252047976952643590)) (node (lf 12416508055) (lf 7527082324569524437036) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348821) (lf 9372026955618059157562) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 1022413883442593828) (lf 1040507) (lf 1040507))) (node (node (lf 12819062927) (lf 1135019265344110668) (lf 990899681167441956) (lf 12819062927)) (node (lf 516153) (lf 1135001672419835948) (lf 516153) (lf 516153)) (node (lf 128108474179749) (lf 1035941172046774350) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 140753059471464) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3391835) (lf 1153012773601722382) (lf 335889)) (node (lf 11745452171) (lf 927837185984806940) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 9371783757939645825076) (lf 6107521035) (lf 6107521035)) (node (lf 16175177957) (lf 1080990361923141728) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 95660598853637) (lf 140752253517844) (lf 5435957261)) (node (lf 132503030833297) (lf 138546787287068) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595529) (lf 9371864826031473524794) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056437) (lf 1022413882368851988) (lf 2056437) (lf 2056437))) (node (node (lf 5973155865) (lf 1080959577006932014) (lf 1153012774809681952) (lf 5973155865)) (node (lf 12416622761) (lf 8855274919476792344620) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1144026463994544204) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 124809335062566) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 126452763508820) (lf 140752253665318) (lf 1335331)) (node (lf 13624729795) (lf 8043618181331607306286) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 119853210615892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 7010438364923710062604) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384601) (lf 3359079) (lf 5903651739295679725588) (lf 1384601)) (node (lf 130304007577765) (lf 981883680853491740) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 927840487338524724) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 9372081021903331885156) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 9060384796) (lf 990899680227917846) (lf 1543675923)) (node (lf 12148170899) (lf 1144034160575987740) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1135009369000935482) (lf 14430134467) (lf 14430134467)) (node (lf 8121131093) (lf 1022431474689376278) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404368996933625331722) (lf 1026919677798285319) (lf 7969849211738563002400) (lf 10404368996933625331722)) (node (lf 483357) (lf 963864884029325356) (lf 483357) (lf 483357)) (node (lf 138553297944780) (lf 1026932873280389196) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304291885296) (lf 1022431476971077688) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 125906229502117) (lf 1135026961791287386) (lf 1153030368069730352) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 927837188803641390) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751456828358694338600) (lf 1135033558256894036) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473723) (lf 1153009474932572172) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p39961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1414281825904aa00d29c4c309060e4c7a998c7470d324cc29c3c7470e421a443ba53858b3e36f66de885c8ecf1d043b3484f9162213a419c8731065220e44e8882a7070b241504767874a1d9a9c0c86b0b394dfe35282c705794df627c8560a6f703e4277937981060baa9bbc74b0eae1b941b953758ca24be2413c82726e722fc43552e98b524ba29b8c71b0cfa1d829b7c63d0de215ca988c4070b9d1e463c89310986f19740538c36a6db183c9b5c24506c54da605383ed08fd4d9e29b8352a6cb432c0cf9180a6c71374260536188c2126a991c4c30bca1b0a930c74b24be0ddc930830706124c8a9afc6610f011f1645b87c4a6bb1e64033525f8e961914130826324bd4d6e27c8520a6b3175c30953578cc61b0a9aac6770ec1223e34786c88c53223c314478b8f1622f29a9c4c70d4d4d4618092eea62b097498a534f82ee1b5a97fc74108b2196497f534d84ba191a9a5d31f0c8d4d26464885ca6231d042b285630c424c429a3c73f0ecd06363a58263031a0dda9a2c41d24b9231e341876690e31a3495b47918e7a231c46587910f1622ec42f93448f1b1e34438527b8e9649ea9a2c5650ac6186c368874ea6870eb498652738a7e148236bc74b06020eb41ba45578e9649ca2a9c3a70dad0b9e2a980810aad0b8e173807b05c54d06395814906a54cfe42e8791112a1a9a99ec72b06a511a6236846900694cee39f874f25b21d8e39f871b0cfa1d8a99cc2470c25174e2d485d2a66f16b4349841d0e4e178a99ac46126014cce3bb8774a6630ecc3ba532f87721dd2996c5ad0b62087a445c791111618a2995c665257e0a1c16c821e90cb1e344325315860205dc3a59314a6531964993c73f264e1d3c45d879110ba231c941532788b61a0c39f86cf0da21d842758560a64b22fc42f532388e211bc01a532184ae4b9e3a5830125cd4c7e233846300694c763b084eb89d6217a1f1c0a107c6046401a531b8cde0a1a98cc2ad05d14c5e16986a4a62b0ec41bc531391022332988c6d30ec14c3e2d785b100694c363a5830106f14c2e38e87609053227441453098ca2131c22b80a708f94c1e3529305917a22fc44b5303a4ce2252980c671256d4bfe465878b10be231c3c888bb0e9e1b442b052fd8cee4bee39f8762a5f30b4c35352f78b561c3c33385c2a5eb0334979c25d07620b02978c5ab0cd64ada977c72b02920d3296cd2d9118d1da639f8768910322c444052ed84a20a72975c24d05960a72446c88d0c514ba620385d2a5af220c44e88508ed309341d382c90ed24b5c14e52e7875a0dca149c61d0c4e1a9c14984aaa5cb13cc28f47618e7e1d82970d2e110b94b8e46392e19192209296fc17306c54b7612882d105394b6e42e92d9919222ea3f9c89d0fe54b5e3f9889d119d1e664498798a5ab0c1437b811506994b4e1ec84208667011411b81e504090ca619486e506654b4607a81dca59f043c08686f6a59b0bec1b940b58d1e02f405a8663012e097c32352cb85f20d32096c04305f20c14096525d8e524972964c5270a561bda8cbd197233a10ec8c95197887a10e48cb52c7808605ac04252c58b5a176432352c383ca080a960c05707be118420f52bf847208dc14344b989720f7c20f52bd83d2099292dd25b2576109421184b107b2126a95dc43f0882126a92dc4b924b54ae6119822f22c209f48a452b78e96095c32352b58d2611843235145844a08ac8a252b380820a0c24980b8a563015411d8084a55f042c09652ad821605ac09652ab84a619c4954c4650c8d14d629a85310ded4a9e22084b109d94a9602b844501094a8e8d286a123314a862d687470e421bda94fc7f7016e19c4143529d889e1aec30a47f7808202d2000c00f00020b540f887f70fb322e43ec500781de03d4803529b8022001c000806708121e4c40cc8b710314a6612b828d050e0ddc04980f1016d4a5e3a286670e1e1d5a94ac44f01094a4e0848132a52301e42aa4891905618a43c68890a51f13cc29f851e9c8f498c2cd4dbd919221a2275c78b1195139e273807d09d530de262845708f9287e7428b1703aa287c7238dbd0b0e231c712879110d230da932c4c50b3d30de2ce853f1bf5287e58b8a1f02ee05e4699874b06020e4c5da825706ed287e58b8a1f06fe34ca50fce8506021cfc50f8c3711961e2c42f9264a51b0bec198528b8a7e166a2e0c5ab0b814a263de88a90f554a1e39586f6a50b1d242328572a5071cfc341845b0ec21b4c2b04dbd8e7e161c2c58e251b7a1c74341876090131d1433684650eba1b8c2b9478f8f1e2022940c3010ded498e9338868986f1cfc9318c36a4ff0fdc01a527d8e960c041b9527b860209741b94c37875630da93cc4c50b3549de2258614a4eb1cfc42e885f0f221e2c45d88cb0e9e18643b052718f4e22dc41a46d78e7e1d94465878b10be116432e92710dae158250fc74b143e0dca939c30106e949c639f8685049a1d8c937c6291196223645f888ca4db150c38c926b8e020d5c39b52698e8213d42b052679192231a50fc74b06ea05dc3a08a1f24cb158c27a8dfa943f097461b826110be1e2c46592631d0a287c39281bd06a60d3411d821ea4c71a141d38766a4c315cc37a8376a4bf15cc2818505006949762d68695043a178a92dc3df084d496622b84070951183e03c807f05d5183630680830c1d) (ReplayFast.packedGroup 6 0x1e1aa13c70f0b8150966de859ca84716dca10c50f283f212443e541d8cb21d3aa0dc66d0aea1d52458c4c51161506637d94178cb25034a0ad2db0e9d504e3368756a823151c2cd540f8f1a166aa06c4f9281711642b053f9847e08229fbc2470c214fce22d8560a7c7143c4228860a7b31bfc2a38732a7af03a404253c987da16da9dfc5430e654eb6128836ea71f091c30a482f905e4e2e427851ea6fb0934314533387b2108a997c5e90e654cae2a08732a623116493452eb80724f5a96bc74927150a4e3438292a5331d2c94c52b98b564fca94fc5a925ad496e39e938ea4b3015499540b5808202d2000c22b00012326020929e917f1c7c98847698d0a1da245cc05724b522de11a92b8916319fc92c48af89064fe2454c5a927ed229e3a3932e91431d2c9ec489d80964efa44dc5a927910ab602a82ac912709149d648898e7e4f8a443c74126f9221633d92ea90ff1d1c99945b78b4e16da092c03b0249173e2d485ce83e700f40f941f5807a07d20f8c03d03e10fc601f83f087df00fc1f743f3807e0fca056c039015902a601c80a8815700e405540af807202ba09dc04b027504fe025813e827b012c09e4139809604e2060c0490181030e02480c2818b01240624211809a0842109c04d0425083e026820e842f013410b4129807604a21fac03f07e907de01e81f6842b013410a41278076049a205c04f08151036027840c8813013c204440f809e103a3b2c73f0ec917462d485d0908722fc4214877917e21da3cdc8c90f3521e6464887e90972324425401991260062409c89310251fa644987e88fbb224c3ee47a591261e923d6c8930f5920ee449883a903f224c40f487391522212408c8a910211f9e45487e68f7b22a43de47b591521ed240ec8a91039214e4398852909321cc424482b90e620aa314c89d0c51219e44e889a90b722c445748459162211240bc8b110f120164028816907f20144444823900a216a407c805107d202e40288228ff7219c44347f990ce1fe23f5c8670fd51f7e43387de8f0b22e43c247e39172203a3e3c8b90f8d1e7645b87e28db7229c36d479b91421b6a17bc7fb05ed019e3ce80668f2b1e6c03347938f2a019a3c3c79300cd00663c380188f131e2400c47858f0a0062401c8031016234c97d485f919622fc42f8566918f1cfc463436f8e860dba3a7c73d0e9d15963a085648ac31d042b045638e82158a2b3c7410acd16e62d385b88b77169c2dd43df80ae0f7a9e8c74727a145de2d69176a7d7198c9f5538d80ae4e329cac25327294b4e02b92d2a637095c98d52f58d364bd2a04c68326154b363a592cc8973015c25c52c3846e4b0a956c04325594abe02192aea56703cc959529d84924a7210fc055043d108e02b8422884f015c213442180ae108220fc057083d109602b84248eeb1d1c3ba4203808a080a1bcc74b06f115ce3a48572901315d440447598e8a1d6205dc041017502de02080b683d716c40f543e58b5e0f92099c043026504be021812e819f014406745e38b5a178a949c043252502e602080b8817b010405e4131808604c209ac0430269170e2d585c28b8f16ac2e345e18b5a17822efc5ad0bbd17762d685dc840301141004209808a0822102c0450409081e022820687fb011c1fe43fb808e0fea200c04708010ffe02383fe8807011c20143738e960dca1bac74b06e90dde3a583768b8b16ac2e245c98b5617223aec7450eb91d6e3a2875a8eaf1d143ab47558e8a1d529efc66527bd4dbe3a4936ea65b0154996409d813a191aa03c067024a1ecc3ca4b39a80e0b441698b38a80f31041648bbaa80b31141688e8ca807108c2d783e10ded500637b811b27f54ffe31f826304c21bdc9fec4ff0a0200d29fdc63f0c7a028c98753b1a7620d2a9fcc4af09d14fde33e85d087bf0f7c21053f586020eb49a053f38b6218fc1028288a3af41a414b91d6a7e31a1433e8c3aa7df05c40ee53ed832206747f553eb8d1a137436453e98d1a13843645373a4ce21d245ed37311791fb644e87eca7cf116c93453e58f8a05f29f1c4f90ac520c644e8830a7c30e9c1d28950a7bf010402282d904a60a229e7c2c9279d4f7631d86c88fdf23243f753db84463d829e0d3c100cd4f6615582b106f14f5e03393c1015d4f5612e83ab05894f4e038807505c14f463458774a2ef1a242ef516fa2ee16d48b753cf849a0a7242ec85d119221a42cd53cda5c211e29e5c301069521ee44e887aa79319f42e7479791521e5c03353c7907e076c40287d489b313649ced39d00cd4e7e033939f03e14f1643c88b111814f0e0b28084855b0ab410f485590aa1ee645b87b8a75b05bc9d648a3917e228c36d49c5894a14744e253b783b64edc3de47b391721eca9e0c7a10f294efe07f813aa77b014c02a8352a7771c2c452c8b1114a1b6a9dcc7cd0f4f22dc3d3485783b6215c9dbc8a90fa14b5e38f851f25ae173a9dac8370f4322e43d053b3839613029d8c1c9069d4ebe0a4834ea75b03d404253ab80a601541a753a987120e1c49753a781ee02129d2c3910702315a9d1c3e70a1d4e8603381f3273f1f643ca479980ce1e6442c539d8f2e22a441c539b85be02129ccc05105891f6e45487daa72f05cc042539585b24e4e34782c0a72305440af8520a71f49a4382861b0e9d4e3627e83e1083d4e2e9b785730c8e)) (q (ReplayFast.packedGroup 6 0x234e3ca87fb0c051e3eac4866309ba11842e594290a364ccc24e849b0e3e101434683a106aa1dcc3be87450aea191c2d885ab0de6070c0db956306ee020c22286c7058e55d4abe958d0ec62334469884f0f1e563cac895931a4f2c1c1bf8d26ab2717a42a08de6ab2314fc2a18add03aa0f4aac7c5ab1e663c647cb8f4b0a3e06542da84f915e956362d5958b2b1a2c9c1bf8d42ab1b16ac2a185e91e66075458a558b9cda17a472e557d9f623cdcabe8fab1e3a16640ca8b0aab13198c26e84610b9650a428d9333093a126c346863f012a1dccac2877d2b121fdc03e9402ab1318fc33182790d8e1114a01558780f601e41b155858ea21df2ac1c4f909e63792a14c4dd0d1a198ca1486c70b9611141249581aad6184aabfd57f19921c34705557f8dfe1c0464a557d8e361d8c989889aaad716ac23087730efa1c3ca01c745067a0cd429a9402a853172c26e866308c250a403e80f1093a0cd43b9933307b21df4ab487452ad60ffaa14c3bb285155ee12882a0a66710fc99955798e361d8ca24957390b62332a14c77d0e8a0ce412286bd00ae137433184612aca1a3419a833b2ae60d843888085087e127409f8647055209e4170413f83ba198c26e84612aca015c042843f093a104c1fc842908ea1a742d89575066204bc07e810b027e3c5c7988f951e923eac0ca85b515cd04fe251813f097a50a2abbc1e103e104fe02e84d710721ef409f8f0102ba3bcaa14d5771d723b0475e8ec71da2012c09d822901c600fca14557781b2135c41c88350f7a1e9c09d80c3011a3bc2abac27d040555ce19a833d0efa1d142e5824509ba198c23083630102500c20b95692ac614d2ab8ceed2adf0c6c7a7556d86f60e341c78a40aad716ac29a55698ea21c3c1ff849aa8071d1402b940326661d4424d5567872a0e041c88b3caacb011c020849caac716bc2c88422aac348d491183c52411557e9a3955da4c6167aaadc4050a49556612b95532a09555e0b68134aaab095c98655538dca0ddaaa8c45726f9553e1809528aa9b0f2c8bc554b8a7e048caa4c4f30a254f5e9eb82c0aa8f03bc05e5545824a1ecc3dd554387ca00d2aa0c0e7017954fe34292faaa7b1c4417d87570c660dda6b2c4c51ac954ee180834caa731e342ce5537845e4d72a83c301075e541ca84553586ea4c34375863b0ee954ce18083af06e954c629f859caa5f1954a72552d86fe0e4c5af552b80f20ba2a94c3ab2a4f09741bc552587c2141aa91c45908fd153e9ae854eaa430b248b5551f8e2a1d92a8ec17706ed153e42c854eaa3721b42ce5519aa2e375c2a38e2caa2f150c29f8e02aa2b4ffc1b95513843a0d4a9dad3b50159544636986210ac1543e46888c5268e1d9430c86cf0e9d543667584c519b1542e34b95098e4a0ebc3ba55078c760de2a82c66f0ead540e03c812eaa030bec08e8355065953fe0f685b8a9fb1a4c393841d0bb91b5622886168c471d9431186d506dd53ee27a871528dd53e63429346a9ef1c443ab54f586aa0d32a79c725114f1a6445354f18606087aa77c253051553b612982c0a9d71c4c37b54e984a6191aa73c4f50ac553961f685baa9c707fc19854e185f64ffc96654df89d61592a6ec4690c8d50ce3899432a9b71d3c96c8764a9b34ffc1bb54d78e261702a6ac6250ac1534e2a08520a9a307fc2e154cf85f60dd29bec68726f95336131930ca99717942ef54c983fe1722a63c6fb0e0a380aa62c79b1175530e3cb87aaa983020c03f855ca97f082c2f1527389e649caa5ec6fb283952ee322828aa97313e427a8dd6a96f03bc24e54b580fa0ff2a59d2db0ac952c603c84eea95f0bec196545789e6515aa56c7b30f2552ae0ff866b0b9152a638294a7a83a4b6c98854a58c361d3aa51c69b0c8d5286279850ea93f1c7429f8765293b498c2ce549b84ae0dcaa4cc2fb0ded525e45e859c861f211442d88a50a260c3c39b5495887608d49ced39d09ad524e43288d10ec9524638a86fb28f9523e465878b0e9d523632987030e9d522e12b92cca91302543fb548783f20a1aa42c4f528dd520e382871d0a7e5206a3a859ca8ff0f741fd547da4ea158430d86210e9e51ee96c8760a8f31c34452546f8e0a496c93a8561119651baa3bc5430b3951d643588690f16499ca39c74f0c321d82a38d2670ac251be3108760a8db101428f546b87da1954423c70909e6143c423884110f6212c2db851f28d3179420285dca43321942b150fda432147487e546790922312a32c3d9083d518ea0e84c5281f503c46254538caa14fc38484f307da143c23c8829108d50fe37d8719287e1504934840510c2514c2ee54618dfa13e42a09434818f097c06382c0a8bf21944689370a8bb4c942b0545b8e0a5072a2cc3ef100a019aa2bc5410a3d515645f873310f321e4455545390b617943995191a33e464428e90f287f319a41fc85c0a8a30d54195544f8cce509aa1ac3ed286951363c588aca89705cc2ae461184921842a24c6fd0bd21cd2a23c53f2703496c9c0544590b62182a21c6fb0a8e496c4568736a8831e543f5820ea87f13e42a09269287b147c4278860a87708a43cb413182d604c2a1cc25d06e550de2f493c98caa4f22a1ad3e3262150ce0ff832aa863232c9929310a4b74c943c5925aa85f0fb429f84f30e12143aa16c7850f5150ae09d94298f72) (q (ReplayFast.packedGroup 6 0x58461bd8a5aac1f1cd4b06c85b1131582e08c8506ac1305dc2b356078e4e1772b02c3a124f94c5e3289316ac070f2c35254d1a9a229a2b00c47909861b0aaffc6610ead57f630286890d8557ee398850e8db718a436d55f990c61582afbd57325f557d6a848a72abe721ec43155f188fe57be415887c8413090c104529f880e4a7aaf6c7470e4a4772af5c82b113d57a633b864f09961a8aaf3ca6f0dfe2982af2c7290ded214645988510b26298c38c85430e661cdc2f285ed06aa0d5c5358a590d221c841dd82f90bba4b2c9508405026e13c429255e38a8e2982ae4c6770e2a17d4ae492faa8a3233c466887b10b616e439a81ed28a1575eaeb88ceabc30bec946832b02d604ba43bc877112d417682e88ccabbf17d42db55dd90ee22b2a7fc87b29fd576e163828eabb30a3c14581f904b200d2aebc8670d49575632695c72ba70e5c53055d1a4ce1d82ae7d2630ec14c0e9818760ab9b19aca6854e18e965382ae5c3a102ee0d9ca678bdaab934c0c35155c78e0a1d3a50fca1f1cbd571696795b8822b0a6c1074113822a044c37b55c388c21a6cacb47af90161ebaae0c695057956fead98786ab7b18ac31c849c893312642458646a78f038c9e384d4ab770c1c1308376ab7305a409755b78fbe205215cc2b92b2d08462e68210ab6b038c3e881daab671ee409c55b18c66191424f55af8202064409355ad88a2184c2e486150cbe184a3fcc7130b911f0e40587c28bef047418c850d065e322a16ac7950ff20b522f7c04d007a07842f782110f3a1f5c3c385f703e55696ad28614ab57124427755a981e613b2ad3c0832b4b01fc2aa552b80fe54aaad1c1390026083aad0c16f03b9567e11492eaab3b05c49d0959b80fa0772accd5990a8e150c5bf5599970e14fc5c955978ce253a29d0c1710ab517be01e85ef0bce4e82acac08300f613b2ac9c109025d564607a82e92b1f01fc0ee558581de4fba852c64d214956062188796aad703e4276808305d1558e3948695043a177aa01c6310c8a0a1a375c66f09271c443ae4351890a124c323434986a21bac1a446d584921b52983c15901fe49c628e813aa3ef045c37b51f581fe049a8eec2f90ded16f6121802f259e0c9c2de8204a3b7049400680a8a3b3042c09751cf86860cdc37b51cd8b7e0ffa8e5c093016d46ae109879d0fad469e04480c301561ea63d087a8a1eb0c1401a50b7a0721eaa3e2c10502fe04ec3de87c88f3f022c054817f0f8a1e7a859c13702ee02fc0e650af8de61b9c1a750a9847e0812852d3070e9d41e61208202a0d7053c3c781050f561ef409d4015a6ba019c3df880b0276005420444d98872166407184d8a0bb216c39a470b8e121c2c37e8c90a0b713e42798de2a0b32d6c1ca8d28a0971c642a1851ea0830dfc546503f8dfa1c5439a88b3115621ec93385b7107b186497d40658f3622aa02dc1cb09ba1a3423084c109ba1a3433180650d8e016c41e9035867a0ce48bb483d848a1dcc230877d0e8a191c15490352ad620f281ac07d087e0b8413c849c907b11843b9877d107a5614a01483d88c222e424d841707fd0196230866309ba1a3412481cb09821114ac084dd08c21a340e584c10ee6107420c85d50bae18140e181b70b16019241ac10502711f5606b80d522c91e3e04680c2842f038c06c904a80cb1184346866300b61df43a2864709ba1304222956904920cec35e878f2aca11d4251869d07fe127404a83ad066a0edc37b8507021e00bc07e826504ce02cc13d92a50662052c0328835042e20f481f9035228e1f548d6503f887210cc8fb5035a06a038c3ea84d721f220e481cc7bd027140d682591550092558a3eac0e30b32135c41c880f0f7a1f5409c81db033e41e241ed201223e46ac8fa91652172064418d87f58a1a29ea10bc2170fea0f3c8ad47f5906a03943fa8049206a135c9ce883904561ef409c90f4906b00ec01f803d21511fd6072905d207a41643fa8439009608ac9ce4217809a089414b821701ca1fd49ce8439086641aa3fac03b007e40e210bc3cf20a101960328217107a08943ce87eb0fea1f0416a813901ae03948204217906a47748ec911722b6085c859483581ca20d426b9035887210cc8ed4835907220d43de87a70272031481e406580ca472c8e791cd215e45548d3850d0b320c6c6444065a06a0194900911f23ea459410bc1910a1a2982032d03f042a085c02f80650446003c26b905b24e2030a81fc7e70fd61eac3e08139207e03640625035809a42dc85d90b9206a5654852556381b2564a41ec225042904fe39485e280b7118426e868d0b5a16ac02d82490c2611149d9405b83961a7434684dd0cc61e3c36385ad0672091437985ab0b621b8423084a30982558c0e4807d010210fcac7849d2aea016c1b1813f0a82150c6f4405b89ba16b40db847509461a7441e805b1cc22c640ea8f3690e710e47d5405b809a10f4114860110e61fec41c805b1e623d24765815d007a03543ca405b89ae017402d9590907b3cf47ad8f611d8208bc21c80d90c02135c3fd883cab2b036401f84352b27088c9ce5591a73a03640718ebcab1f09142d585b108ea3e9c7ae8fb1045210ec76680d909ae20e43f395892aea3d2cac6c1e1042556262d585af093a10fc1ff478f89ba1184346878f276555f67d08f5d0b9a3ec2a14c7df0f29) (ReplayFast.packedGroup 6 0x1bf4aef55cf81e203e424e54b781ee52daa3dc54728df1c54ae7859ca6c303d49f74a6b82ee238e27c85668d9b09240b7836286270c4c53686cd14c64d8453996412bc629bca3d88e32bfe29c2471c6cd14c64d845398a6f2c86233442d946f0e4e29ac530871514ce151cb0b88e2a8df4d845398a6f2c8658ec53485ab0d9a298caf1947b0e2a0bec47088e50e96536437b84f10ade51bab21c6cd14c64d84539964314dd58ee329936114e629bc3668a632bc651ec38a82fb062629b4af3874b2c76514453585e50b5a1c9c3449644a8f71c54388871314e229845348653290a29942c18a5f2b8e1a0ca3d55e394b2578c5375647a81e571aaf1ca6726c229cc38a86cd14c60d5cb2188cd10b6578c47156438e2a590ab20d36114e61b345318a612c822964537871514ce151c1ab88e31156499cb21c7610d06164452f5641ac82590ab22c5350bb9590e9b0877cac830bec53086cd14c62384472874b0e22299c53785472c8229ac39394e103865362b20d36114e629bc38a9371119a234442d878d11c658fe1e6859cac77194c2f49450a6c31b349b053818a8e4e02366c6cd14e616342ca8a6714ca58ec52f563d91561cdab1dc4f92bce4fcc430934910b621a453794770e32150cb1cc3cd0e6d51f638e84f928f958d62b3886511a25022366c71d0d9a1d8446593250b6e29949a788888d9b0c4c53695e70c321884366963914e61a0c52f858b14ca299c53784f90e3a158443088652692216c46888692c6a1d92b1cd5e70b1a16543bb8a6514be29c4b1bc4f925f11b363668a73076a16549c38a5f0cfe29aa366c68314be162c53295e70ce61b3453384f90c42158443088652692216c46888690eca29bcb1ac54328ee57d61e387368d9b1c74afa46cb8d9a18ac36548bf8b5222fab15c68b2a11588637a9620abab116caea562984ae0ebc9665625a64a4fca97cc74f25b64fca6dec85d27e5237e6de94108627579cb128a652c56298c27c831314e2193497c88df14e61c94b1456338e32150cb18c74f2c5f5134399562991be29ccb128a6508b6297c34b831314e229bcb158a630e32193427c95e714ce150c3a788c1109e216c8258733080a17942f685dd14d54be63a7847da5b61582189c47d11be29ccb128a652c56298c53384f92bce29bc38c8543252e29a432585f50e6622b4992940b14ba19b43ad875706261c4452c447d94ce237c5398a6f08fa28f42ca8a5f09924be4b14562d85ce459ab15c8df0b2629ca23ec66f08f958a6a088a608bdf08bc2f75281a61e4a02b13d60d0d454be632884c90cf221bc43392f8a2e345948be83c522e1589646f858d14e5515633c85a90bda5152b11c8c310ce1a8ab10c5030a0a06241bc826104c600d2a37ca6528de2982b0fc5f50e65237e46f871514dd237e46f8a6eabab49a453048df8cee1d84465878b2baa29c4466885b0ebe1a743c0929714d217d438a8a672bce237ab0ec0932619586e264845b09514ad62d692b4ac33161c2bd52818e964a02b0bc3552c2e194c32d8a69147a29bc1ab8a5905f250cab0bd5e7077e4ceab09c7770ead584639296058d160eec43f55dbabba16e2ae8c23f05c1238eaf3873690a3299caf3847d14da1ddc53987152ba21d94466885b10a21bac471485194ce11f4536877714e61c54ae88765119a216caf3875110a2237eaf1873290a329ccae8871514ce579c2f288df10a2186432a92fb14d223342e1885b03fe238e52c83572bc61cda46fc71514ce579c47188df14ba15d45308a650a8e13d4a8f88cd11962344422885b264a1e34287873727e650442ce843706b60d640ec939c90a3574438a8a6710a2131452f876511964c94aed8a63281a162c53255db88ea160c2bc54c985f21cac1a648518e2a214431094c90ec957461d28a5b04ae5812a64c5e5119e20a4a64847890a3179442894c987ce170453483ed14c12146428847508f2115c2bc858b14bd214638a86a9aba220922dbc1890dad121eaee873288fb1a7453395e70f0216dc3a8847d14b2121c35481ed03fe29a432585b910f62142354ca670d521324b0a52f18e6621e42e746a98d5229a4325847d14b2121caed88672c2d1aa623e8a59090e16dca6496112bb64bc443386190c9e1aa452e82c7092a0a3ab08c5c32992112c2d5869d14ce1d1447088e50992132c52f8a5d0d2e11841fb84950c8e0a3c12a8259271e00d439094d185fe4b3c19852f188fa296424385b72c26576a243c5e50bea534223ec5b708fa29a4b0885e50bda170453586910e42177421f83d907f6121c978561186ae16dc53395e72c32584430d864f14ba15d45308a650a8e13d439d945d1159586653395e71166578c39d561188fa29a443396112c2f1a8c33c96158b2a297ab08ca670992132c52f8a5d0d2e1184978d2f12c21584e1f3886710521a8c3558621058e11e4147849514b911f62db8a672bce17d4325831314ba132caed887b10ce16e435181ed0c4211f2aedca672bce214223ec82910ce11f435580a52bb50c4e2d3835714ce579c2ba8a6114ca151c3a084f50e7622cc45688ab10f6210c2dc851306261e6c38c93618b26298a2dbca672bce1d74375870f14c22964534854706ae17d4325873b116621ec43385b70b720f9c1f681ed14ba584c16386a50d5619e4261936114bd584e3758a592636)))) (q (q (ReplayFast.packedGroup 6 0x1b04190877706aa18f42d585af04ce0f9cb8484752b120ffc214844927825bacb838ab12df25b7c0aa9705122616642a38ead1eb6247cacf49138b5a55f47ae8eaf1226567a9e0cf371d3a3b647988f251e6600e40d180df015e0134114815927815c262d585af08015b96b728792ae0f5bac55896f92dbe00ec0aa81290f6e1eccb7d970581b6038c75656fb8b5616b4b7d8b11121e2c342f9935cadf75bec58c891f0bd64d72b7dc5e90bf6244c3c956f99cbe2c1a558c5ab2cca2c1c5808b0b078640fa106c5b10b5a087c31e849d21665bac5588eed1d663e6c7d58f6102aa036c23b8433009a4bac559820d14b92ac6b758ab12ddf5b8c7738f951d5a3d6c0aa843701b65bba558d6eb2dc6038c21d8ab11dc63aa47ab81552ddf013411491db8f2e1e4c3d18ea78f66476a558d6eb0b565bbc5808ab1122216641e18477098a02147578ea7158a110c9d956ef8876038c2d696f9160e2c6448f8ab70bd65bbab7cc43b01c616b472f85e90bf6244c55996ef83ae11dc1f687931d2e5b963d98128a16716ac2d68f371d3a3b647988f2d034611dc55b8ed5956617a455847f582de077407a80ef05150ac633786e10eae1d74373863f0de616ac2d796ef05620a1c146824501e20ba43fa816b1c3a3b542488781025e0ee4085810906a60abcb7290b32df25c1ab72c6350c7a1304379863f06e616ac79b8f2f1e463cb47838ebd1e563cc42da8367094a339a76ac66f0dc21d7431f82b1051a5bbc14382450fea05ac07896fa9c4b00a40974e1d892a10023fac6f30b5616bc37083312d9e0d8c0b981650f4a12541fe47a58dce1bc429d85ab0f4a1fd47728eed1daa3b8c7748edb0a3a16d47128e1f0bda38723fac6e10de60cc43fa4dd39ba637623fac19f2cf63e6c7d895710fe91e9637886e10dce14ec37983311db23cbc7918ef32d2a3ccc28e831b19090ac633786e10eae1d7412096bd06420ac43d2849109ce15e42c48780adc700ec01f8ee28f4b18fc145970501f25bac3c082e92cf60f0c1dc8f8e85635af4190830b0482099cb72827d2e0a5b8c07196eb2cf63bb4759815507863e3c19d8f0501fe04943db87a50152022476880eb05620ba2b83c5ad0b620ab41e18f8eadd7067cb7557059e6e3b6474e81a32cf55b96b5e832104820114b77866f0dc21d5c378863f0de60a2cb7280552e070cfcb808091261e070408d56e58b5a5b8479b8f311e5e3c9479385cd0d42287c3b983c11e555b86b7296e12dcd5c0631a85ad0b62087c19c94ecadff59ec78e56fd86425af2b7dd6b9025d5be60ea967aaccb3eac2cc8fb0a167599478e8f0521663b42b32c6f30c7e0ddcb3d837f2cc95bbe33786e10eae16b42d796ef084e5bde2c98780adeb0f0479356f3809a012476056f18122033ab77c66f0dc21d5cb76c5950f015bae0d08e96add31a84b4656e7879e3dcab47c4432d1d5b961e78edeadc73eac77396e1833e59eab6fcee90b323b9ab6ec17308861572b6dd35d0fa6076ab6cc7bf02755b5e79681911e255b562d585ad15b22b5c2f48adcada759ec7df56d1852e3b42b67c0812d9d38962d585ad1c36389c2fa8e24ab93192cae4567b8b5616b4b3d56cf81060d8a95cc07125715b3656e8de102f233f2b65c1a9034a0d32b64c16902695b1e6fa85e71bf9355e6ad8d570bd23552b53c13b10aa1532b3dd67b2d4e330e2f685f5161932fe65f8cb90bce330ab62c10b02655b0e2da8cb8ad83111cb4856bf8b5616b4124861301020d8ab5ec5ab0b62597a72fc5ab0b5a2c0c2f48b009cb7143456a4e599cb639642fa8e5e9cb717a42f68e5aad773dfc7bd84771d495ae601480b6ad6f2a142f48a82ad6b16d479656b3829e04eab58c8130f7d5abe027804b1df95ab656c85e915ad374e2d585ad1baa17a46e956ab8dce1bc42d685af0a7612c421056a99f5e1cc47c14f879f7e3ed43988f86ad4f16ac2d696a5962e17a458756a383aa2c32b50c6e70de616b42d8821f07720d32b4fc7730f015a7679a969b9f5216647d756998b5616c41218204a84719541f69422ad2f3e742868fb4ad2b3cb42868f32ad2713e42b156918b5616bc1ff47fb8ff61e52b47c5ad0b5e14a4211568d852e0b52b45c8e911da0212472c8e111ca0212b44cfb51f5a166479c5687891a5a1622383fcad070b7412486c4a7571b9c37993aaacaf010cb2b568183ba01fc0b1967f8dce1bcc2d685b1069a0d3c1db821eacfb01c403981dcacf716ac2d6967996222c7c2f38b18acef05ac09a567580ce20141fa56738b5616b45438a850bce2a0ab38c44701e6123c277566f9d620674775566d9f0a0f447b9566b8b5616bcb34c44907fd599e7a085b51ef559962d585ad1a4634842f38d24ab5703ccad5566381e613a29d9c6350c7a4ecab30c18703064c3ab2fc241040959767948f2306323b62b2dcf391f0e0f447bb565985b21b12b2bc10b01264c3a95cc07b01ea03bc95c565580f60772b29c45b0ac938f62c68e3caca3113c35f80f909d9593e387875cac9b19dc38a92faab9b1c4cae65359888a4d623ccc7990a99592e315863305814d6611e93588a730f641ff45338a6614e437b564983ca0802b22c0f10fed412e27c904aac870c04b20c729069958ee183826106e5585e2e482430b812fbe26584c917dd57fe33483f70b91578e338828cabbf) (q (ReplayFast.packedGroup 6 0x3b640cc96b68c07084c226844308a210a404185af0b5619bc3709669010e18f437985b108ea1274301832d040a2ac47968f2f2cba3c8c1eb8f3704ce22dc2da81f72b6e0fc2558c0812b35180e2d785ab0cde1b8410996690c7a113424e875708a2020c04386350de616c4aab82d7065655d436386e70de65a7c1a64213810e19bc370875d0dce1bc42d585ad0b6216bc13382130c060ffc03e8081010610a4223844b087e2ac4156840108ea12540ee8f291e663cdc7928f2f27821cc42e682d71bfa398429d853f1c4d2ac62d785ab042610042d785ab0cde1b843ae821307fe020c04386e70c7e1bcc2d88495051a0814266c4cd0659244e19682048c0718fc2d585af1c3a0a2a266c34d05af0584ac94213810e19bc3708757041a133416b8f3304263cb216bc6f30dc203d40ee82d702d20cb2109c6f30b5616c4370803f086a084c185832b065a07f402295750c06214607a87f582d20772301c5ad0b5618347948f371d3a057c11a87312cf6066c783810b025e01ac0b0930f1de602640258ebd01a6180a109c5ab0b621fd416b8f29062e0c5476c8f230426081216bc6350c7e4ae4ac881dd0f020b5c1de81632d4206d416247f590a21fd495c958e8feb21443c096c90c7e16ac2d88205051a03c40ee81632d421fd2428c5ad0b56183479489131e6d1fd62d685ab0c1a214448987f51e6d244e2d585ad0e6232fa428c5ab1dc23e1428696671915133610680870cde1b843ab85ad0b621af416e86c105be0b6410f84cd0feb07740b190ae8fc30c5c18a8eda899b16c42d6821f0b563ca47998f2d1e6e3cc48cb8f2502be00fc11a8731009a1334aba82051d3a0c2c06f8603a6ba1ff41ae44cd9e521bcc2d586e11e460cac18a96c2841b021c337863f0516083409083f582d20ac607781dc842701fc0fe8134841b19bc31f8287010e1b8437985ab0b620cb4102807b00fe0774090cf2907963c9a043c66f0dc21d5c31f85ab0b5a099c3fa8121253a092430686130d3a1af42148451088a112cb67828706425b8c10980871e623c9c7998f2f1db23c940728159009e089416a8297052a3af40e58f2a810f084c09085ad0b560924309844b08a21b8433787570c1a5b3c31f86bd050e0c84b71828b088a10a403e807700de1ddc34e929d06aa1b9c37982670562021c1a9820d2dbe0fd40588145261d0fd60aa863f0c6a0af48e580b701225bcc1fa8f5b1ed63e9c7ca8f8b1e2e143414a95ca810f1bc4b71869d06aa1b9c379826706765abc29d81c302364ecc9878597010e02442af820d2dbe05541fa8fa71f3e3bfc78b851d0f890fd607185991eba3dbc76682252d190ac637386f32af2024c987811103860d4a109c6f1024216b42d582490c261b8433787570c1a5b3c31f86bd050e0c84145807700de1bccb81420d8b5616b448941218cde18fc370875d0fea18d42d585ad0b620ac4106812124b24afcaba97010d8e03b40488129892202da090c66f0c7e1b843ae87570fea048410682b10c6a3c9409486c1092203cc1438f27239602dcb5e83211e0e024476c8ebd057e066414b885114dd04a6337863f0dc21d743fa81211e6e08a4026820d00820ac434e863504ce1b1c798824504fa0b7c21d8f232dde078479685b503e61f5c3f087d90fba1e7441f88050f6e084c30185cd1e5e015c09491cb2cae11d476c83f52dba5a52094c0571e5a00f431f86f30b560ddc7838129010a110c79984cd121f2c041bf8d20899b152c2a38793099a0fd2094c14b02d605cc76c969503320c6c0944121841a010433786e10eae18fc3ae87f505621b9c31a86f10de616b42d8826715623b7c363824504fa0b7c92c957d2df2075c0ec8f432dde5624acf890f06160d8c035816b02e60594b6f83532daa04840e1811b261e072c04380b12de615e49ae855f0f7e1f2c0bf81391de1243eb7786e10de60f0c48796b706620d848ec56b78b5616b4b5b8a88addf16ac2d78e1c921f3d0cac4890e9e8708bc1148f3c921f567c2d58f431eae3cf42da890f285350a40fb559f807e00f47a24f43809a1e1c3ca87b90fbe55dc7848f43067620d477a5589887610dc7ca557d8b5616bcabe816b1c3a0d8c18591d92b1207440e981951e123c5c785803d045e10ec026939f83c24e7aac4c63f0de60ddc2d5819506fe3c2478985b51a4155f63bb86e70de21bcc2d685af0dc20cc4abc96cf06c6472c0b981650aea0d4c02d84210a76165a76fc63f0d821244079828723965af4190830b1dbe55e60cf81951dad3b7e07991cb079e3b7c786815500765be407980b70122040409287b10f6e1ecc3d381d9079e5bec761878f0852128cb314ab18cde18fc37087570fea0ac455886c12dcd2ac6106866f0dc21d5c31f87f505621ddc31a85ad0b62099c363824504fa49647a78f61044601340f08ab1033e06547768f1d1cb705ac8ec4ab1807a3eac07183550b5616b4489966502e60d8cb47830b1f4a07c421687d903ae1e4a489cb0716062c0458583c32af1083633786e10eae18fc3fa82b10c7a16b42d88267051a0a2c02282412d7a0c8436082df05b20c2c10f8913093a0834859814b02e65bac5588eed1f363ec4b328e5a95635bbcb7c80e3087616647cb8f5d1d5e0134114847725d5244e2d8866f0c7e0a3412085ad0dc21d5c3fa82b105160b6410f96bd0616) (ReplayFast.packedGroup 6 0x1a9abbbc2d10d4942de220842085871e3c08290b685770b0c31d82baaeeb1654672577388ca19b4bb086e30eb9593e333964eaee34b34388976f8c661d72bb6c8c310f616eabb5c6e506995da604987f6a8ab1c7c2a09454aecf02c4bb2c25901455d8e34485dcaec306ac2b9575fa4ce50228fac14d23e95d769ae88590aa147de182811a823304648fb575b81125d6ab2ac07f2ca95d6e06980aaaeb309ec3234017802e07cababc1e1041d5d561a880b6aea7128c3c7575188860212b84c08d2e115d3e01c80e3029e5d3a3e7c7cf03b55d3e02595be825303cc094574d8322076aad9d5b302495d2e0b8855c851f1efc09c4285850a18cc14757498a3604eaba3c7c308195ac685b9666a60f14341eb93072d620fcaaf2c02f043e0c14af245bf8b7e184aba2c0290fed5d0e2b6857aae83065cb97573f88960ffab9ec44508455cee24a80b6ab6756cc3d8573981de02da9dac4a527695cde07787f6a9d70be4a75573587b210fc1fd5733891e13a2b98c0df08ee02aab97c08b01554ede0a793b702755cb61248084ae57022406980c2ae53197c36257278122039c05b4335867a0cd437b572584864a92b91c09311915c8608596c2ab03013cac0571f803a0094042571d8036008c042571ba59e04ba753c7a11d4d5c6603c807d0ab95c5e02783d728b15c5630782532a555c4e1248612ae231a4c2ef55af82aa56bab87c095012e191ab86c44d02ce14b42aa51cd88964732b85c29b0181592611b9648ae1312940615707852e030208fc03b023d5c0e54d8a83070e2c4ab80c3d70b9a102ab7dc0e70fed5bce02080ef01094ed621980d908ee02249da84d6adc710ac1eb840907de1f8c40d56e182020c6409240ad84de02b21efc4450bae0f7aa9bc03d02a6012c21e9536adbb053c08293b702715b56212842700fa00b406756c382da04ba948c07d25215ade11181e103e9001640f935d000a1022b50c4ed09d2198c25042ab81360aac0675695887e12f4a32529581f24a52b46c2af043e00ac0675669807e10d49ae5667811a0302192c3252ced3f2e0cf81951f955976388870f0409572e0d081951d3556de143828d01e202daacdc51d1e094afe95f82ad0699564e75685991d5d3e367c685991f15563e1bd8a8eab130264987506b81aa41aaabecf190b323c5a99cc63f267150a62bc875c9b7b13d46de53db8b323e023f0c7e11e820c6c77053c181aa3b2a9d9d2670ec94ce61468e6105154ae63508f30a53b0b5c77951979db205647994df18bda37c2859c47701be02ba854c31702ae04927a1c14d01fe04e276fc6e70de60d4c9de8d83828a4fea65cc6e70de606cc0d683529227179c6c148b7ab123e6c2198faa8f4b3d0c9ed8f4e84270c6cabb420d8d7a1832093c15d02aa3ba208fd35d0f6e049a043c087023e07dc3d2866f0dc21d74106811f010e32e43798087116e09f431f87a506ee16bc2d5821307fe083476f86f30dc20cac2d58f852cce5adc1bd8a9a916f1e94109820d023e021c33786e10eae1d7431f86f3051a0a2c730832d19723b7c65f90b28f4b18fc33788b70f4a0a3411f828a8f4b19bc31f88b700fe01ec03685af0b561b843ae821307fe083408f81cf12fe1d5c31a80932396595c9878491022215743d2823f0d8e5b823d2c63f0b5a16bc14382dd0f021e94211858f084122de33786e10eba021c31f86f3116e008c01280691226472c2ba818f03860dca489c06b004a19bc370863f0de616ac2d8828d1bfa081245bc5ab0cde1b84043863f0de616c445b891300f203c48cb49138cde021c45b85af0b561b843ae821307fe083408f863f12fe021494e91cb0922244c8549589079a3e12489d1cb0922595c0cf89131dda10ec773529d8cde021c45b85ab0dc2083408f863f0eae1bcc2d8828d040a0cb40b6929d079a0684752529d879a42ca4bfc04500820a32109c20d023e021c33786e10eba18fc37985ab0b6201bc03e8081010610a410988b712fe42a48cbc28d040a476419650b39f0a3e04b3d96f90d8216647bf50a98de61b8413e832b12260f347c28f4106365ada4bfc8b7033e244c8ec96ea92271bcc2d586e104ce09f48e5965706563b6c24a84912dc63bb47708ee71dc608b418a85b502b6038c4bf9428916f18fc37985ab0b621b8414582872cae244a109c11f010e084c1e688b6997322dcabc86f30b5616bc37081a1032a3a6c78e827d1c3a0cac7848f132aae0c542da8f190e6232e245bc1951e1d084e3798083041a021c37385ad0b62084c76f88b71f093b7e1e6811e916f59ec16c821f27611f5e06d8603811602a2109c11f010e07da106c11f010e19bc37087570b5616b430686bd03ef0f341e78f64823f16ac2d68603041a4ce4043866f0dc2084c106863f0de6180c65f832d1cc20a3407893ef1e523b640ab965d1e4616bc2d596691e5a099c79b88b70b6a5adc0fb8c8b05ce15743eb811f0a36059c3dc813b1de539862d585b1215132fe0b6855c8c0716bc2d5866f0dc2084cb3480870c7e1bcc2d8807d0102020c3018cbf05160a1c05b8205005237f6097832c997f113422184510852020c040807d0b5616c41338ab11e523cb479b8f311e5e08d40278cbf2aea42cc74e80df08ee0b5c0978ef302160544783819b25d532fe794863f0de61b84146832b1e46472caab83151e0e))) (q (ReplayFast.packedGroup 6 0x1164327887b105218a49e4869f08f161fe1db9512b0fb0cb4c3dc11d0a2561e63108566af571c4cbd55809917e3a2aaf7d5ef2a454036c04900cb0ef13f437b532b8dfe4caabf8d7f1262d61d63078134b0271bfcc0958518dfe6142c39c67930b561c69a49310b0df1a6c2358646b0db0fb4aef586b8126063ac34c21d0695619e1db8348b01302f4aa380bb00f200a4049812f30115f9eab197e724b961961f3811d0a2d4cae38c932ab0c7038c9db58618232063a85ed0bd303a3f6219ec33d0009617e32585f50d45617637f83ed2bbe507c28b585b898e1a8ac2cc6790bea192c1f684c72bbe21de43b86a2a0830dec8205857832e145aa65c7f310ce0a74352820b299561561bf8b24a6ff19d42fa864b28925fd4459820b10ce4dfac29c20b06aa0d2ac28c5a90e2e5fcac27c20b06aa5fd2c26c5410a2560a627a9828b09718c4322828cb093011402082848b87082c2ef43fb8ff20fec2e1584786fe0df452a54d38e32534ac22d4ab2b9a0fee22583fab087118424f58418cf64c5aa71c71329c560fe1e783c1230160f644c885b0e754aa633192a8b07711542b358398e4e45dac1bc3ad06e960d603f807905c160ce1d6948ab06338dca308d92b05f19743144473848a0b821edc3db08e560b612b82fb06ed60ae0de834cb053116c2b353538cf24d4a986c3b304ba4c32c13c71324fd5fa622d97e89cef39dc2f48e82afd30934328867b2fd1609685e9123032e403224bc489092e191aa93c3b32a4d16ee38483ed0b76608e27a98229fb7067c0d08fdab04711642b351e1ae1e02da8b6d1e1079e45b2c10d5b701260a32c0fc64b0bea577c43b86a48b7757cc2dd581d81e202f2bb7d76f06ed606e33d86a4a4ff19a42e0927f0b8549ee1d5927ab0330ec4bee5817a20e066c7f85815871a295ac09c7190a821cdac04d169217a06448914b3bb0122cec5de581180ae106c01a580f8476087abf4c5ed2fd160360799768ab830874ae0580b878e45a2c04c2d30592310aa89c7292a2547968f283c5078e459ac03c5ed1ce9601603e9378a3cb47941e49172b00713d42b3580185165c9ca7657ff888a585abfec079019d5fee07c82ea96770b4459d5617ac2e18542e057f9a77a00d2bfbc3c322cd5fd638b86750bda174443c8734afe71d0427a88a2a4ef170c93b85c8afe3583439957ef81d60baaa2ac6ff28a949fe0fd927ea40b481485e850d23f15fb638a871d1bb1517698584f928ba232abf5c09301755fa698b94ff91162252946c5f50dfa192caeb964d058e233ca7f82869bfb0bec6fe810b251a41e41964dfd85f65784101807f048237f2bf3c249088a185abf2c6650d91521e12a9486afc70be40fc81eaafc308743949563069617941aa8734afbf179435257dd84ba4b32bedc2d12bad5f662fa977683d7096c10c81eaa71b558c92e8445271a12e42b957d795ba356c0538b86afab194c38185b8aeef19ecbbb57d388b252cca4657d1abae1c541e585f52f9f4174b2657cd8cc221fc36e8756af97092430b55d78cee192cb2685f52bad5f261c68a46af8f542431d97b2af8b1a54ab1821d0bca4dfabe1c68f04a60b6433282bd06660a1abe0c25724f95efe12986650c8d5ef692e95632f77111420f46818d02179cbbb48718cca11ac43857b98eb61d6431586dd0ee91ffe32a865716cd0dbe39f868504a20ea431487ff10c60dbc36c8566ac1f583c352561d81760254b0e53778cde095c9bb4df18bea37c2001c04b000553663a594d8aa2b1d2ca8a571788565c5aab4c66d2ad113660ae84d8a7ff1d2c9ff57b18e265ec2bdbc07923b15e5621e9794a9431c14a5057778c9a5dda9dbc105276d579699695e4a60f10bc983574f820a5d3ab83c08d2e0d5d360a7974cab5b0924ad655a588a25692a1ac70928694e9e02993a6aee715d4bb956e182ae5b82b84c0d92e1102b606e80acae0310dcb8054eb8b5653aa938c15324e1084e1118212ad1b03acb4656838cca5a0a8d3c0d3234d08461148210a8931c5ca2456d981e25b6200ac24300295e662229798aecf119cbb35577844655daaefc64b2bbd4ce631693388faf064c3eb48bf8cfe22faafec65f2bf955d611f95748fab03643ea421781ca085a454c71b115122760a6889c91371c6c44d42ad84720ab243fc68b10fd296e1898a5aadf70244b7d453982d24762155c0eb055510fe21f8538ade3039cb7854ab8e2652aaa32c43f28c94b4e21f92d2a587011496157b58d36033416257b3875e49f2bc1c2ff2f055ec60ff94ab092a578abd7c37f15a95eb616c94eeaf5718241fc57a9ae6a1772bd3d05d0ec15e961d097a38e4a1dd2bd0c4eb25f55e7e228855ca6cf497410e9366a72f09149cb56d9847e09f4175400582d600122dfc0f301790c9622084b10849005622585be800b0c94b8d4003802a001400196d8af3b020c03e82e8af37012c0a98796a9af0804a6b820283e708a42da81e103e5027607580cf05560272bccc5d708415e5e34d84c0af2b08d4bc9c15f0f2d5e4633286c6af1f00fc408879700160fbabc6c0f12ed15e2e07b81dcaf1303cc24891caaf0f18ac31d8286af0b03dc9f75295848e4a52050c0a1013e191abc1c2fd00695e0634684610cc6191abbfc65908b211e29d3c163274d52663a59498aefb0bf417f8468aef7115c23c5779a60a) (q (ReplayFast.packedGroup 6 0x58a4403c39317310f4e3c18711104e19b41e98d2505f6281c1aa8806940f281c504872516d60ebc2a094e11c2d0f4e3c1871107a60d5439282f907761332403c725075e13321e9c783104e43443368cd907a6150440398d69fc3068c7f048078a821e0c388866d0e8e0becc7b96290e4a0ebcbd99533277a58ec31f826302ee37f4af6811929ce636c9fe886324fe2e3c609886730810f4e27a87110cda1d1c39282f9283e2dac85e97751a42201c43083d30b2a33940ca982887a716ac17c83d307260e845ad84cd000a538a5b5c3af2a66522cb1d817716d637f2bbac66d0e8e0b1c16982d116b62f8404386992843094c24c828aa1a31e0cc7d866d0e221bac5ad90d10a82635a868c6ff2fe2348c868835528420f1c1dd859305ce48c2a10c7210776164c96582e7321d434685e886127ce5dd285ec6ff10b64e8c39d85f51a413366388890912162a6417d8cd90a822b9439183af2a29336617d84f5283e2c0439283af2a6613340bb835516d74e8c43094e6904f1e0c2bc882716d6336485e90d0a4370dec53f50d18a8e15e46538af906ae048c0ea90d0a17b151c2bc90bd03aa508490d8c66a84363a41c7964f194542f62a38aad14fe132cc74835715ea1c3c33393a310da166a66cc54719b264342a39421156a638cc814cd9a842151cc158ab519b231b40ea8357024642f418083af31a659dc86b582ba842151cc71990303aa486cc76542191be151cc6f990503aa63c490dc3570246434685e96772896435a85ed21f321645d25b5cd6f16d540361bf8aae9b5b0dfc5794d6f86fe2de61bd8a8096d72dac5bbccb3071e2c125b5cb6b155e0e3c6344b6b8af22ddc5798ca102462dac5cc82d3014e4034c3a90bc96ef1e0c2bc8b6b16ee593c43a4b7789ea1c942bc8301075e2de46b7854116ee0b4c053900d05c635c69b6982b2a9d2dde3a38b47171e0d5c091858f30ba139c5bb8ba5098e16ac90d800521a135be27a878328420e4c5a38ba506ae1c3c33393a310c24f9c2ca8b7696f329341c68a8096d76214c6a48278af21e0c37598fb16d635bc2a398e1104e2ad4c868d70904f2de45cf8af903aa16546d684c5186e209c2d14b79b1c60df45bc59038b2a2b225bcc59516f1638666c8d1931c633aa6b7cd251a970dfc5824b6b8f0615e437587110dfe0be4c81854731c264445b597f11ade16b43a3859509ce352cc7284c9248d64462a38579099616542c984e705ce491ac87c1b123356386c70854711be637cc82990d82f20754c84590bae324fbac84d42529cd64162ca8aa6b1bf151cc6f58e18a8e1e0c2bc98fb0dd664146698b59152e193c26582d303aa6384c7585a2b20b1e0c2bc98fb0a8e237cc8298df8996637ac83c59516a564162ca8cccb20715e437598fd0af263ec3759901953263fe1c98b5ab1fb0dfc1be8a4cb1f70ed4bb848df8992237c9f358f9ac1a606ac7bc3b3287163d6a22932ab1e71a442ee54e98cde021ca7458f18b2a3182c0dc2d1303563be1dd834aa83f1bfc2fa864b31de1cec1aa832b283e0cb2c77c8b3115a21ec42185b90a2607b408e833091232244bbd58ed8b2a31f2c75c86710dd5fc633a85ed0e2e5fc2c6ec2d131b963a62a386ff30da17d4a10887b0da6639e4598732b1cb4b2417358e3898a637ac70c6a70d5619d433d85e51a2e558c5ef4ce78b2a339ac6fc85d2621637633d86a6b1b7011c02285c8a83f04740f68513283e16e2c6cc3b32fb9508637f83ed284261b2c6acd1318aa0d5cc6a885b3026635e2c98d04b1ab2184988587185a24d4cbba4ceb8b2a33aa43acd131a4a3484c36987110e94e8e37f884510b61cec39b85e50da64e8c2e0543589ea50d2c69c2e725de512eb67944aa67f0b4433d933eb1a301a401a584d89e66132a69c4f329a5633e232849eb19b211428758cb84ae62720a3c1470a02046ac64c3b7272957ee9e483ed2bf5631e3029562b18b150499598c3b136143ac60c72b275d61962f48d868ff307fc3fc986529c51cb642287050e7a169c9e483ed114a1cb428758bf8dce0c041d69343030a4ef40c0930eb17b1cac9ff58bbadf61302c5cc8bb269262de0bb94e6b16b1b842d58dfcb1675c3c05d585791764d24c1184f511822114461882930ae548ac58d2db291962be0c4982cb15b0edcbe258ab8d261772c54c2c70511629e09b820b06a5479ec0591e6b14b19a424e58a38b6a0fc2c50c6e30ae54a060cb8ffa8317062c2b79280b13f0974c4ec1892685626e2f283e70b810a8e026804905456266203938ab12f1a1c31445098e661424aef58958322144ac49c5e52ac51fa602a80570bc5083e10787e90f7d6246041821eb11f1eec3e3817cb11b0d5cc094c25973e0b24612588b87da145ac05d80b23e1622632695c6b10f05dcc1657d982ee60a241bc1e5069d20460f2821e8f3719ac2e2472fa772076a2fec3c507a24602081c7050c9a1d3c23a88bb269249a433d84f50c4e189422e845b02050bde0808124853f00ec01f851683c720e440883f082070d5c382864d0e9e230442288c310ce1fcc45d873d2fb25ddc16885fd0e621cbc353850f0a261e6c1f881030fc6204c17b883703c6135406c829eb10b095cbd951cd87ba47322e1c5c30539620e96781328f131fac3c441eb860607aac40c25f04b600d2c20c5e530811a7e1f687090b4e) (ReplayFast.packedGroup 6 0x33927c8cb7906fe082c1aa8b0512122c0c3478763119e2334441885b115251242f296f916020fe437b80c7a5624ff416d80c696f3040cc6b49fb8e56040c3be89fb0d3a2de47c8830127ea0eb49de92ef0476561cb6792c729f60ba47de877d291e47cc1688c2ca9f71bfc1d6830125de0d549fa820b2fea05242bd951319622c0c09190de9f232de44fd81031f2253eca478c2f985e34ac1d38be0a9f763546944f9193f62de408183b71f2263b41d294fa9f23040c3be86ff1f22618471f8d29196a39bc17787152c9a5fcc465586187026182c76c10331c334acc6bc37f1615523e37f864d291e5f8e1c88cb6ac4b0e841d29625185d523ea47964cac4b544c7325509ac4a232a4fdc1032a122de4081877d13f65f8c9fa83ad2fd262e47dec3ad31ae5f047de58d79cde0e9c61658b98af648dabf4c0550e96198c347954f04ba08640c098bf26955f8e08194fb2f7b0e04c6a54559f7a32d41c68baa9f7b0e441ca8b4696f3040c3be857b16f205248828fbd1f760be4185872b0a365ef4bdf93f5075a082c977948b000a437c0a680ff113a1eec3d98125072e5152bdfd8b91a514d36347934caf7b6064a7dcd131a5253ec69555099cd238eca7d8e6696f3052418581030efa1cac28d857b1f763ef48828b79000a437c0a680ff113a1eec3d9837f0249541e34797be96f3052417c872b069a040c3be857b07423ee42c88b78a94b11242ae54559cde2eaca2a8c2c985f0e941d18c2ea8ab1c543b44f7584720b825bcc6ff070238fc7378db50e2a1d9422d94a5119527ee5078a0d29f627ea5bbc38106fa2eaa413c7470d324d3234bcd0519ca515469143d38b125ef2081c58d2fc6040c5bc8b7731ae209c3a083d329e6637cc42950905c6339c34886971eea541c0918bcf168e32c4bf48c7ab1bf0e3c62a482782062de441358d796ee0f4c6508d1315e6048cc428b9905a6541ea79950705c65b1485f4b7986fe2de4081c1032fc60f4cc7098d71b5a53cc2bd8d2931be30b2c70d7e307a6040c6d6837f1611635e7338dad8cda53da081d7e307a61bfc0818d6f31ae19346d6874f11764d24c5c98b72a0d62e61cb8a9882075f8c1c083d30dfe635c32698e102061d3cc5c9506b1c353cc3a6857b1a26307cc6fc3af05a2522c171920ab1af0e5c5824103afc63494a798be10cf60b4439287470dfe1934081874f214a23042f285f50bda216c6908d23302653acc7985311a0963561bd8cb4b1a71c44a0d57e3afc6610639283bb27a15f8e3bb97e3161261041c78cb4b0831634bf18777308234a42c98e19076a38fcad9c76b0b2a36d49f395b310c161062c6857b1c7e164c1dd984105ce38646168541074648c2bf1d7e3311b0e5c1c88a80b1030e5c57957e3872a0e5cbf18a4cb0eb18143635861872249ec62a585d9a0a623462a56a18a061414c408646aacb01dc023804100e25a84ab258438cc61374c2155b390b6213c2a087192b65610627a85950b2636d470c93e70a821c64a1e8405080e4974731582b872a1d3c32c8b6cafc71ddc584962907022a62a53c6ff294d58b626e8461093956ce9ad9813173f04dc5cf54a589ea4c94bf983690acd33ae27a93250f16608c2b394a51af10f4e1e9893d19d658b4ad9838f07262d12ad9c38f0a8e0754a1295b32a6605dcc84562d99d658b41c7988506fe314abbac179321158b61c7854703aa5094c4295b386fe16546264cebab6633ac53f838d149533aeb168a8706ae33acc81562dab6658b446f838d217958b646f941eab6756cc53f837b310a2a5aad9d5b32c5933ae9f3886110b633aab16ca87310a0dec54f55b391be507c1bd988519b1507e2ca8a789b5b32841c78af2927b0f4c6b7893c99cf0b4c1688b34927b0f4c413893d14130e4c1c78b46927b0e3cc428c54904f2a0454c9885099b0e3452643d3904e0f4c266893d14112e7e1aa92ca94132be4504837f1a31282657c962907262e7a49ec4cd0f0624f41bf854714120df45254a0985f21c943888747010e57b450484f1283e2bd25b5c773039924f626685470f061bfc5b581d50e4a0be4673893d077263645ac859d2fe221b468b885b2fc24d9c38c8d02927b1e0c2a386ff16d6339c0ea82e307261c943888b59127a24ec59983af2a660b44a7081ab2c59339e17c87250e221d1c0439629141257b468a84f1283d2dae3c187110e8e2a5c17d98f72c520c4c52582e305a25fc457b85ad075e54cc0d598e522ce0f0c8f744cd8a8e339c5b5990d0f06640c9f3886110b60eec17c87250e2213341aa8cebb026164c5754b6b99ce151c3c1866d1b5a0754a128b6b19d55096a1293e69b5b151c3c18b6b153d339e2a38ce7321a151c46f84f50f0636b41be90bca1a303fc0a695b2a17b16545224dad85f21c943888747010e2824a0f8d4b8b2a2b12673c8df09ea151c3c1866d1a962dac6738393320d339e17c87250e221d1c0438a09283e339a6a5c8df0a8e1e0c3368cd916d70be43928711075e2dac1aa84cc99b316545484b6b8e222daa1e9c82707a636b46a5878306fe336270bc32b000a0cc266cc2f90e4a13d438887471212242cc7e80872bda282458085a70bea192ca0f854115ca140466c8a670d325f8c98f94e899b31d0c128867b3036225c446845b0b1e2b0a504d4e3000a50ca503c0a130c10f4e1e98af31a26))))) (q (q (q (ReplayFast.packedGroup 6 0x22ecc16934902ee608a584cbab072e29324aec875018e15dc3fc836f0dfe54cc1d7988502ee608c43297eb0356231480d918130560684584487586de390471f988512b91fe60638d7b06de1fe443a893d927a5f1a43acc69072235e23fcc0c71af61fe449e871120b11fe61b780c71af20e54c428b6c86df0dbc68980c719aa21d45d286850cee19f43418be10ff234925d2c0c719aa1c545a3d31d26211fe66918ce5318e4974690841d28c2341236dc66b0ff10dbe43a93b31aea0dec1d287150dfe328427a845906fa35bc94b8ba50eae1c445a38caf0b4e19541b78bcf1aee094c9468cb286df1cfc128868506de0da436d4ba58cc219bc5d38ba52c9a4dccc364d6f90ea1d7c3c0837d276632846ba837b074a1c546b78b4729aa50c497d54d58d0a19f45e78cb1318e4032a53c60529f935be3af8d6ea8531814bd485c09c73033415d4ca186f60e94650871128524a5c3ab8e390cc219bc71d94d5173150a6063837b285232826bbc65507da19843a2868f05b253a4129845528060a2c0f680a52be253926bac0c706f631a438883a5294e4a5c3ab8d750cc219bc6bb8b6d29ab0b4caeb54a7818e0dec63494298e221d7c3c0866128514ece43a80c70aee4ecc37f80c70e2a1d7c3be83a5246e3ee439f8381294e4bec34283b71859529e27a88cd119622941b48ceaa7670e0471f487590ea6382806c3b72f8535be3c08661018e1c44a144af3818e403243acaf3127a031c37f9297276635bc6898cd51a4221d4a47c65507da116434586612622218c43d8829291e4f226b7c7111add523e2f29600a8db219498853b395e649fe49e80c720b315e43ac493d8eee24f2673cce7174e0b246154e0f87da615a579ce0f018e2abc58494a715e5383e1cb837f1a512dde5bb9058996b094c33282d930013156c468cb5071e2c2260fc39507262c224cec1892a5125761ca8b9892b7229499294d48a071a3426e86c6830719b41d6830108ca62740c4857504c609842b9858b0dd2140c28295652ff1031e0c180c718a921e6202925c830f4ecc4554183818e21e2081cd6f31bd031e063948f03060eb4a458187074e040c388977124f64b9c36b963b0aea25744ad8c1304c605dc0c08dfd183e49fc44485e531e9040e0c180c705ce040c3be899d0a8216dcb12499da91e061c1d381830e2a031c70c8c132a9e0624a428e0e830f060c2db8183075a522ca478715018e0b9c08181870cda1c44a7b878124f64b9c36b963b04c605dc0c08dfd31b626742a0946d07262e64a49d493111151b64858a67149a49fc16486bd23dd26765728393171d061e3be98b88307523c38a82f90206562c27985412f561d14336871128da0e941d3899f133a2f84c2884650aea634c3c0868f29f6060c0c396612552096c01a85030b161bdc67287292812348cc4c88ccb0a3523ca3683a5074e5eac063810317c22a643a2839316b6021cae18596a8db5eac388866d2b16523ca368a9930a261862ba875cb0a3150427987150dfe344c3b288cd11962114992851303322222a36d7ab0e2219b4081946d0f021d5aa36d7ab28da15d437598fca8db5eacac5854109e6523c38a82f9018e040ca36837f0e22150427987150dfe299c34292fb119a211442d981306aa61f2a36c68f0eca23342cb884f08c2033426e946d09815eaebdf96f986fe5a861c08b08ac4b15ec929558b818e34141bf8ae4a9f74dbcb508572a9d70edcbf0548f820663b458583ad29164aae1c98baca06b1374c5d98429f7b08dc10f40c78b0e031a7c8c3b7259527ee3a4868f2555031e06389fb18ab0eb4be084cd98aa0e3c2664c5594122a024fdc0c713f62de6336871106021cac9fa83ad25ce1b5c02a948b2c764ffcc6d8dfc856332dc1c78b0a818f27ec0638c55056227ec5bc80c698ab35bc5bcc1030d3a283e3c08dac818f031c43ccd6f056331541c78a98818f040c0638c2f020627ec06381490dfe21e46898d2b1a4a2a645f084f50e2a1a1497d88cf119a232c3f9888310b64c941588b790386283a5bcc71506aa1cd42f290351a4617a469095cd31fd283e342871505f21cac1a7820b141e16b42d58d231a4217a42e84a0f8d0a1c443a286f7141e189c2b04a0f841626744cf8711053a0a9416480bf16b65d9c9fe81e506550ac65f0868525f6232c99282f90e8a1cac9a092ef04760d84996800529ce2a640cc819b032a425c1588fd490f3031c0a48b79141e0dfc4fd8b790e2a2c145338af30d0a4bec46788cd11961fcc42d932529ce094437f817710f20d5439a85e5206a0da4c288b0290f3242c484871105f21d14395834f04160a7415282c9017e2934bb38087065621e437b4a0f8e2a27ec38882f90e8a1cac9de934125de082c11d932d000a1bdc1bf84ff0a021c44336890914ce094434292fb119e1fcc14e82c705922934aec8331016221e60fc93fc818f0be44fd87450e56040c0a483b72a264b2c1a9835504163e445078d2b1a4a267469180c71a4217a4a2488791151283e17c872b06a6082c965835513f61d1408183a52c4a39a45078e4116161c5c27a8179018e3974ac59449116622b4441932530f21742063c68f04320d8439582f9277a5eac06394ea9f230be439589fb076e05241a9821925960d849de95130e221d140818f911a2634ac69184f50ec6232c992859127e6) (ReplayFast.packedGroup 6 0x35cb8358458cbe6112b9cc71d2e7154be384952e8ba71c6c2e9562d8cc658b2a74c74529d162fe31f98bea7931c249e457cd8eee5f32c78c04d2b7d17de1aa85f6a8a31bf4a28430f8e020c3ac76c5e50bd2177474558e18bca17a42ee8e84b1bf01ec30b55ddabba5122c6bc6553175635639098f2b19b1794c4d58cb8986166ac63d325110d148e027804b0a453866422885b1c315136a26948cb18b199cc6d58c38bea626ac5dc3ed2ef562e630285c4b16b01e427458ab8bd24e34aee93d8a89b17a4a26489188ae2242bbdc4c52ef558362fa961f2c1a626ab13c6750bda589ac4dc67909921a8ac4cc6750d455086330868f0e8a021c37582d92841625e2f2885b27b11f1604687c4a89b51349ec588d8cce1c3c2a386ff108a216cc3e588187ce1794a275627ac4e4f62c3ed8c327b101962d380652c3d4d4e3279352b0bf19e4264985eb0eb0dfc1c08b289b6b36d40ea8accb0e30dfc1bd8a7aa4370dfc90d586f86fe0dec54556598cca1a3cb2c58618d1a1302c2ec5e527b1615e26486a6b0a3132c32786a6b09b19dc35153b38d064ecac22c68930e9170634486050b821234363483d915a22ac3c592671079537634694dcad4f054cb53582f9016102a23dc6a3313611eac15c5a70caa607e3a1868504a218a2c00c7110eb1587e37e961e98c3132c63057f98d0651eaa84d5092e715f8e1299800af8f19bca7b57c38d3653b2bdec5430b350af6129868f05b20af2ae4c4cb2b915ea6264859aaf3f1a0c63e57398d064beab46c6852d1909fe13b827f0c8d5a860cd8ffead1b1a0c6005625880a12a270cc6ff1c31581e33685750eb5580612b82e0abc315e4c7d55d7838620226bac4611ae956ce12682cb04e9562e0ff94ab092a0a12ab2c6952c0d5476a0d84650aea1b8c0e18572aa031a2439386050bb9535696c948ca98b1a241b754698dfe6132a2fc64d0e9d515617d833102165782a1bc5a7298a5232a18c05300a20732243c5f5090e577aa14d2cd0c6653daa13c743049e4ece22b982ea71b1bfca1b538ba8be22229afd3fd302214ecbcf85dc8b9f17b42e7531d8e2a4d5293fc68523032224275930aa1eb1c44a7050598cee4c2a7dcc0a1031d256e3a08761119a256c4654e6f8b5a18347df4e3f8e5262aa70cc4f3318935e604997389aef4ff429d4d758d1a137481a843f093535be23285750ae534ae33698609a0b1cacc414ceb8d121ca41b745098322436a186c5f50c961c5437f88cf119a142443d885b0b720c3439a4cb389d6158a658c8a510c21582284c5f50b4e1c5439f86ff119e233443d885b0a122292657c68708ae222a64cc45b312d31ee394976298d34e2c4664bcf8c760a2a585c65f0b8120f641e874e95e70fdc1f2493f841622a62f488a88d2f199414545d38cfa174a2b8d27b2c76087a27ec86106df1c642a084f3109e216c28f946926550ac611c968c831b24fc63440c7831a031cc6582b0818f13f40c682b10e9233ac1b78d050e322bcc694866f010e031c695985d1156499ca048ce510ea2f84129986e818f0dbc0638cd519d613f4c2e88b310ce15c45f086971a4a193cc38469786de2bccb088d288ae306341b78af31a52021c3378ceb05621d24129869929e661bc32387770ad615c4692938d0d2d2bce063836f19aa33ac27e86ff283a5134c2e436f86de33ac585837b031a021c3378af309fa0ac465b8c990e2a0e94279854118f62f3c34292fb119e233443d884510b6604c99585e50dfe143cafd83e7284e32ba63dc74904a661bc63d9409119a213c28f8405080e49746584b0b89fa5ef2487c30321e913f60c682b13196031c0c68cb3056235bc1b787110cde1d5c3c0808709fa1bfc4878d7507da35dc61786ff16160dfc6958d051af22f82585c6ff1616299c5728d798e2a1a14279854125f663344664d75955e0dfc66a4d6f85f26114a1994e300620d840974cb3831a0ac4c6597aa974b5a8454c49418caa2e9249fccb3098e31ea484c7230ded13368f29210831b35bc15886ff24f62c242668909127e250459a8a4d171e282427985410e321c440c5818d17592426158927b0dfe0e341c98ae51502299c484890b09e6150438c871103162c2c0c6c685074e4bec466884510b6144ca80981283170c040c695330e4a062a266c4cd060213f42d8863f316a0dda6b7d8fd320135b616b853a89fb1d2427e872b1a25348602280430661344e38891dc99d7161c1584c2d8cf6607a5d2c35507da1bfc40b884529ca4f240f687310652047428c495d8b1a1df21b7c58d05630dbc99082b0927b15e43754875874e54fa158c2b1099915dea188764856315dc158875f018e1c44689457786de15dc99094548aef257449e80c70aee0ac43af877d1f721c541b786ff1612095ca45982d10ea0e840bb941d19d6232c97d8685303230b2584cc1f161124f615880c70e2a35b4a428d788ff31a24a1442b1974a0ac43fc893d06dd2e963fc80c70e222e94689c57919431d649af875c974b1fe4388927e8ff30dbc3fc8ba5310a51525d2d7e31cdd21d627a8741118222ec452934905da5474c1147f98ff20dbc43a83a129162e94737839517592e961b782fb07420dd40bb948b018e1bfc4ae982310ca2314c1597c70b2656cc70c495db10238fa43ac7f906de1bfc43a895d1cde19641ca874f175a)) (q (ReplayFast.packedGroup 6 0xe9c4424dcd8cee4d1a6dcd7d93059345626495c7117a4a2a340c7110d023a4c68a8c4730320e046a14daf8bce6262696c713076e5f9c41e4d158d023a3c3888e9303c6192c705877b0df21b84148867b05a20e046a18e6d2b8e429446185e50bce219c74498dd099613246c88dcd0d2653f499a8e3505ce0b8c29f920897631cf42d38c9911865232340c1e30e221be436e8783114e2ec42ca86811b8a380c7468c3589ea194c97c46818b2a078c38886f90c961a046f58e6b1b66305627a92f88d03078c32586dd114e1c442ca86811c1231146e584c9267e4f9a340c59503c6192c36e88a7291a230c45d8867269230549f38bff0d0236fc1dd9386982b302c6ce84c931b92ec65d88c15186716347274c159c7a194ca4688c310ce163461398dd0b2a13246d74bb18b1a39520f1c71303c658c46968c33075a522c1ca8bb083c7078c3898c33072e2b5a2e8c8c110b6230c44187170df21b9436e85d130a61cd230cc68f2551078e61981e3018e3054ae386190e2a151c37c94151c421d8260ac6f903c61c5461980c70a8e230442d87371176499c38a9415078e1d925cdc20b2d8d2c3622282430c2d1d3e37c86dd287e0dbc30d88c10e9d078e06381e3161a30cc61a87130702163468a47f1893a16020f1c71318661fc461a8b0d0d221b742ca859303c6571c30d943f0702341a0f1d3810a8e496c435859b01c652a437c86dd1182078c1b784c91b452c362a38c33186a1c4c3888593076a1634173948b0af648c458683c327012c3657a839f173521c6c1192db28b520f637286dd30d11fc606387f118661c4c6188713186620f41c08df6907b1c4c6198c15161a0e9c38b8c33290a1be42a38db90e261b8499d883d0cb61cdc1cb8af5161e293c1e688712ff22b12934c03b007e1462739c2c725d9078e27a88c1117621149a4850f27e649a421984d708ba078a3f8cc1518661c4c18586f9018e151c9f283812c7207540eb925b1ce61fc445695c70c3a18641e183cd079e1cdcc09829d0e2e082c54e93f51c3558e69c080c6a7cb16346198713072e2bd2739c4f5118222ec42293490a26539c9348101024a023c9f287b0961b0e5c5864c15982a031a61ac713186230ca610c663269930566198713182a308461a8381282a075452d4c21982a308473987132c6249ec6985631870230ca73dc2e7246939ce37c8c330a8e1c5ca0a93711c43233442d963898630e5c58a4c218e2639d461996a3282930563898c151c4230c260acc330e261c5c71083bb182a0d54a218c20982b1b9436e834d026e3054610c58d1841305692d884d29a6164c60a4e458a5a0b9a710cc330e261b941c098f71bef0e5c54d4db98e2e19342f696309a5f13f49f34c339a5e1c4c3888c331cfe39ec6fb80c70a8e16342c985951c8a38846dc84f50e324f9c5cf88609a5f1c443898c33077639fa619c7130e2239ec6fb80c71a5e30cc342947b03aa2c4a697c7130e2239ec38a8df7076e39cc71098190b2234bc6dc8587074a391427a95089ce71c4c3888e7b0e2a37dc06385470df21b942798b9f119a4dc473997e12a2622ac09b884b24e52e7e37c86dd109e216c2908b9f0e6d5e86341876091135e84444575f88b63422b63c355069d4176baf88aa9bf71c5482e931c9be737cc70185e91bf537c66f896c6ae5b381470485f51bed36666cd8d9d0bea3662a29cd1d19fe34bca1a8cdc84d709ac23f47fb898a115ca2946018ff61802186c30d2639543e98e84cb1c8d520698895f32a5d505638285470e2a520269cc443084534de16893529a6b196436986cf282a502a699d2ff2a1e1d9443286d32815348e227972c9a2f0d5c3808734953b2a746914d098d06517267dc67728b933a62a1926a99af0b4c9a94be5898a4a2a54eccd71a122a749a4926717ca34cc82c8d3919f634d467493e70b1a345a69aca9d17ca34cc66b8d0924ce41642ca8d3897cb2a749338cd71a1234d438c8d371a7250243b08ce917ca648a69bd6111a6d58fe0ea859c953b335c6848cfb0a7e21a454e859c9a6f335c6848d371a4658fc69c8cfb153a520ac92c4c90c9a166c45e874eac7f34dc69a86fb19ae342438c8d230a8616542c68ce91a2e63fc430934910b621a4b1f8736b23f1c543b04cd78b2634e466b991f1a6a1c543b088cb264a161cc928d16b25715ec24d5929a68e496c4655927a5b221d2c92d3e719f5648e2c58d16b24300ac017818eb23f164c69c868319af16446744be58cfa1a0c67486771a661a145f2991f19ae50349a4886928ee2a760ea8a9cb23f19cc310846109ba6474202904b318e2132c8ec0cd0981646e36386cb0cc21df29cfc223273d568e3de87e72b45646604480c0ae9b1124023805101d64e5a9dcc0d52e9a4ee4b335917a41242fc28691fab22b46348cf850d214548561e49214b22703c417559118cc6643e3be86c4b21b118426e849ab20f150445688b5264a210c3c694e728d206442ce590581765fac13183768f971accb87401980321f2c0be53898cc654a437993892699640626e868d26ad528e12e94a2b1ff13e49f958fd9c4a5912991c5430b364c8c39958f582f2594ac79c37f06fa295aa72c4590c5139be2d58e6ea69b1d2c9a64d138e8a344a384c70929c9628e21b98a287a716141e958478702611a954c74925515f6e1d397daae0f) (q (ReplayFast.packedGroup 6 0x19541f698bb0e1213dc6e04bfb8f221c4455187110f2233fc0528d290b160754bfc8cee8f23078ca4687910b6e02941c08715118222ec42d926726e21d843b28a9d0742162c38a86f90dca5f845ff479197f6334c05287150df249d49a7879097f72fec608c39715a52fee66980a50e2a52145fd839715592fee0528715290a1be40f18c270ca6516ca6d88c3118222ec1d083a710f6499c9e487610bca1a0c51b981918463044a7e8bfa99a7078c05283810ca61c5437c86e51c42309ca428a9d19a6516ca6d88c107420e9c42d97e117bd388667a8ccf0e2a4ca4a0c94db074a33842c88cf29c13151c0634c27a9aa4dc2454d371115223325ffc6830d0a2f62454c85b110202940f186e50dba22a4c299448946f02942a084f3173d27de105821d115237fa49fc0a50e2a078c38886f90dca5f8415e893f1bfd273e1cb8aa88c031c5498e95732c3d13de93486010f264e743d983ed2bf6146427b81248c0327dca7e89ce854b1a2434a8c4085271c542a395f52829029605282930716382430080a5054a078ca4688bb24ce28dc51a8c0a946f0a4451b4601a4f6029430082a503c60a4ca4688bb24ce4d2451a81d5290630642c8858717fe4f9c6134e09814a180415281e30526523445d934919fa0754a418d0d0b2233b49f385871a3528de51b8cfc9b972b2c2c88aec9b671c745764293814a0e546d98dcb014a0a940f1865305261b8436f8afb14a62b7499394a904ae2b2cbc08ab69b9762bc5294db3814a363e1c08aa0988b16049204bbf8ca6571a313c53f2a9109ae313826a946f49ec6054a35874e53e2300cb07072e0292253c257094d0a9605282a5072e2c9a292c17708aa600a28bd8a70a49129e332982130590a9605282a50b1a0e5c57d42a583c60294329873d0b4e0a9422d84a70a2e180467e948d118622ec9be9349170e621c2b24601854a02940f186530df2305228bc4a7054a078c05286530df21b9460a845b181633f4a93948d02ee52ca253c381014911fe1288c98854b165405281e31b3a36cca4688c50f1a164c5658da90a7e58fa052c711014a3a4c7048e6b0b2a16342c98b251caa38cc6e581d50a7e5092052c7110a2e31141d387110c0235040f18e09014a145c6228685054a39542538dcb05261b8436f847f2f020984131846109ea28cc51b86f90dca1b8c2c88e6b1c6614fc38e92fb111223340bb8845109e1c2428992730a3e0f9c08e8137080a046caa144a78e7e169c22d84a70c52195cc198bbe894f116c27a95f8854b162c38886011a82145c6228685014a1cfc704829303c6169c36e8dcb0312161cc168e6b1c662efc29f871d09e65ce432b88cf119a18a43f9884f0a3e101420384a71d0e0a9434494be94630f9c384c4f30e111806388985488ff078c3888d8f0caa38241f680a5146a28c4149869d0b4e1be4300847f1ca92dee27a988a91233d0c07f95448e1314fc28745178e22145cc2a8d408c03363c39f8e6b0b16372c34184c51121145e38880a50526078c37c86e50e12145c4ce8e548a2f38246c78a3514621a7423fc45909ea19541f6873f0b4e5204988943510c6218443d88290c5221149e4847f08f219f428b822f0876037c0ac86008e130974149868f014a1cfc3888e0903c6169c37086df2f024aa46e58e550d06116c1d593e72916218c5df86570c511a06bf4834a8b8723449a340a58e2202945df824d188a093c93d8d40814b0a4c3888681188a0b6436f86e12a0e1a3c3328e090b86395427a86270c3a092c0f186f9050e0a2c0f680a50e12363c24297910bca1584af985b88e130fb4af7952e8d031c4412898331a81170e12587110b8662746a045c38e220a4c1258251188a093c5df86e10cca1b7ca838e0903c627ec6c783ed05b2189c30e9403051607b405295f10e110a4e14987111c120e5c56e42938e22388473585c30526372c2648b7b11a21e342cf81d516490a4e3888e211cd60a4c34085c30b0638cc82c88d10f1a161c2c58e331b9614fcbd44e2183c6523434085c30cee22ec9339371268e1d8438e8e211c4e0e9c6968c189c43161c149c6810b8619dc0f1864b05261c4472a95c71176499c9a382930d024dc472482930d0234b41d38c269bb352340f145c383c61c4474686530526393c34095c71176499c2e18dc5281222162c38e2c8b870a4c2c58e4e85271a040f182930ca6170c7018df7264e38b42c88dc48b87170c340829303c6194c37c947d1bb24c9c2c88d9c8b871a04149867724b6232c0f185c30ece22122e1c2930d0219dc92d88cb268e521438d8df70ece0e9c2e18a9d303230e22e1cd2d0b223062149c6810e7e078c2d387111c123a34735864b0cee38846c785c31b96116c26493e728ba218c4328e331062219c31488d10952626c1499371080a179462295651d0d388632583ed08b24c4426593cc8b871a043888e8d03c61d7c3bc855f0e26170c3068e870bce15ec92b45c38d261a043888e8d0cee078c3258e0909ea1b9437086df0dba170cae18bbf31264c5c44b932506fa539c6a081772a51170e7468677188a50141d39347119e232c3f98867264a606c2b085e50c4e170a6fbc71d290937ae1d4934696f71a0438888c726e20e9c7438d2d188922163299327291a371467688c3117619dc3f99267261636a41d6981927ea522c5ff820b16f6) (ReplayFast.packedGroup 6 0x164c2ca8c150e9e352249fc6dd03c602943ff8bbf11821a442c9858d06de35823ffc0a50e22357436e86910b1a35cc2c985951ad234bc6a647918e2202943c882931b261ffc6ae8e09018e35cc2ca8d4d157222f60ea94248fff1c443c882930b1a364a3c8c3ad05261e44a458b6f073e2aea3c8c7ff0b1a1e42454c8bd29191ffe1d7948b16ce0e4c554479183c6029436e8691291a230445d836f269216542c98d4927ce358239ac47507da3112340c5410a2b0fb4a2d9467294113de2f492f0895b082c73942f58ca60bd21f4d3c528b50a962fa985a85270a941ca839705260e045499833148d0bd698e86770bea233c6fd82f390ce580a149c0a5054a078c32987150df20bcc3b280c72b8e230442d829285e7078ca6a82a58e6a029438884f70d020bcc15285410f210a9636e871103c6029439a84f7074a547c466871510b6211c17982a50d0a233c3f986f90dca1cdc1aa851504164ec2152cc1b0a820dbc30082a485e7029438a84f7074a547c466885b108e232c9928845119e20c43f9873503c6169c38886f90dca1b740a48e090c021ccc39b85e50bf217ec1aa835b29fa0d3cb46820b0a2a259c1528c010bba10142c38c2909ea5fcc22d82f305ea12a42b384ad01b205ec1f44515874a0f2c97643e987d200ec01f851487d31e4c3c283e90a1d1a0634080a509ee0e94a8f88cd10b6233c3f987350e2a1c4437c86e50dba1ffc71481491c12253439b83b706aa30ec9f8834f04a2082c1e5829c8fff1c443408a23144e029427b83a52a3e233442d884f119e1fcc39a87150e7e078c2d386f90dca1b74279932b146e604ca6988a5272217e42fd83b706aa04dc17a8c3b27e20d3c09c825104161efc14e82cf26b91a0605284f7074a547c466885b0e6a1c540f186f90bd21a023c8c37f15dd13de39a80a50e2a078c37c87ff09ee2a742f49371119a216c340ce090e6513de05284f70e2a1c4c38883ad29161a04455926710ea60643c846818e2202941d688a9144a522c39a84f70e2a078c38986e50dba25347148541265628dcc0986011cee23341aa88750d021e423ffc735014a1c5438887ff2a3e233442d893f075a522c51b894d172a0e4c577494d8df21b94694493f814a1c543ff951f119a216c42388cf0fe61cd427b875f03c61c4437c86e10dba2fac34297db1a7a1a24a628d0f1c121ccc2f285df322253f410582c719de0a7412592a90aee3472423c6f90dca53aa3ffc735014a1c5438886f90dca0e841d387ff17d65f8410e925d11564d04202884b28ae343a3ffc3a1074e1cd405284f70e2a1c4c388927b29161e4446688cb146e4c9460d8587185262dc36b47918e2a4c743b08c412d1a198c6ba858b0af51cd605287150e221cd43b28875074a303493d8cfe8e6b13dc3ff80a50e2a1d7c0f187110dba233c3f987350bca17a46ff868922ee644410582c72ac6303434283a70ed24bb45c4983319fd1cd6466885b119e029438a86f90e6a1c4444183550f22303449f83ad108d24fe27b87ff0cc61c444f489e7014a1c5437286e10dbe1b74454834b259637fc10581450d12086c3b4931f1712191c12b884799fe0dfc56f4791814a078c38886e50dba1e423ffc0a503c61c4c38886f90dca1b74b968e05263a37ecbed88cf06aa30344418791876e27dc1a5457fa69251c22bbd3e709d713acbd044f78f22029438a873f03c61c4437286dd09ee15dc4ce8189305a162cb468761119e15fc49f87ff137e26f442347ff8e2a5a343b088cf10f61cfc2d393c930da4e342f287ff1802627412593b2927f0624c16894b129a211ec4e858124bd1ffe39f8769049a082c9d98dc122ee371a2bfc5a71aba30343ff8b892aa2367a2bbc4f7014a1e4438a87110aee35746f183ad29162e2493d8553181915de27b87910ebe1c441d6857f0aee49ec5fb83a70efa48da2bbc71109ee15fc05283ad1152522c3c887150ebe078c36e865507da15dc49f854128c218047258e510d12211a49fc6551c262e54577931108b24b849b445778dba1b941d693bd0e2205249fa92ef04760d8436b981925ce58ec10f8181030a18ec3be935f008e490227bc791014a1c4c388893f17f613dc704945289ef2fec49f80a50f221c540f187110dba0e943b288cd10b638841db857709ee36142f48c23a7b2031a27bc7110f221b740f180a5127e2fec1d287151c420edc2bb8bf72fb6362c1bf8765119a53146b48591018e382427b45778e2a1d94467887b119a61b49c685771ca2308ca628c269c43029438a8765119a216c3c881e30e221be437288a9146e308cbf08c271ad234a6977835519a7382439b4c278eca233c43d93c90aee17947098c2929fa60ac22b8db0984736142bb8e4a97f724fc05287910e2a078c2d387110df21b946ae8cff1bc6195422c83a50eca233c466981f10b6308a49fc93f17f5308e60683b711525f846ff493f814a1c541d28765119a216c46788830f22078c2d387110b16308c6ae8ded1b3e1954ae4868308ae509c702981f171230341db893e9847162c0528715074a1d94468878d018e38242ce81d509ef029437c8715074a1d94466885b0e6e0d6c0f193d90bf617a42fc85e50c0223443c688cf0fe61e44388830b0dba166c2ce81d907a213dc6c58d851a9a45dcab1868304164bb45fb44f7919a2114467882910f6)))) (q (q (ReplayFast.packedGroup 6 0x5f54399873b03da1b4c1aa8513023a0ca214ec2930e22029406383271cae041c0f186f91c1213d4a118d93053a2ca42bd847d117a373a23ec6630e261c4437086df0d1a1374bc098431aea09e41f443278e22078c1498107014a031c1938e09053a1be42c38e37265622cc45688b51106210c3c6870907ce632c23e868d0d1260246e7447d88ca198c24e86e10dbe4aa4b87847d04f2591223ec71107d31df436443279b26162c32a93c907da373c43e882b2ef50c8e1f493c8853b078c14e8327020e0a4c05283231c62129c461886708fa30741db8d2d1c5619d42e8447d8ca6606a191c1e3053a041c14980a50e221454191847d13d10c8e456878b064514560a480a51c120a7408382930df21b7425388c110b611f439d8355259614541db838117d9145608381e3053a194c25388c310ce606a253cdd9053b0c9c0838293014a078c38886f90dca1b747488e370c96129c6a28e0902921454624867b04a2606c1d182d11132225442d87ef0e762e6c14e45158e220a4c74880a50df21b941db8d2d26824bbcc278e8a894f078c38882931d22192c1938e37020e129c44c981b30323122253c107014a216c23ec6f90dca1b747048149075a53d439d432783c61c440528293020e4cac456878b0646192c45988670a82146c389877905ce571c92a860d1a5a606c6244323a91a3a42083c0a503c617d414981070ffe14946c685e91d0a381c2f286811c6253f42538dc8820f0a4c37c81e3014a1ffc1918525020e1e44be986f903c6029414987ff0646149408387912952169c39e865308b2523446183270dca05dc4df8d0102f22b82193c1e3064e16d429286f9014a0a4c3ff8323020e1e44a4688bb2692230c3f694a908b217942af86530e7a1b946d094fd1bba1c64ac194370ace05dc23e8515305a54a45c58c0f049a0b2413a447d8646149437c81e3014a0a4c3ff81070f221164a4688bb2692157ca5485e529fa3774ac185670e7a1c64a1b817708fa14561b48d0088fb60b45c580a715c10c9e0f187ff0646149437c80a50526041c3c8948d118620a4bbf94a90bca157c19395831bba53f46d084c51bdd0c9ea46845908f9041e2fd85e90bf20c2c6c38a2b145238041f684f50ca6516c43888c31182383c43d8829108a1cb4bbf952316f6143c08380df02b2501a191c52503c61ffc32980a50bd20a4c1918d871c9a38047328e092b8e14544618e2b105262ec2c18dc286471c4439a877d014a1ffc2928791052637bca5e88c50f1a1c4c36e86890bca177421f917703c61c442c08ae1248216d48e38323064e4b0c91390df0cca1cc40cf8a230d851cd638986dd0d1217942ee843f0a4a1e440f187110e9e1cd2292c1e30ffe194c05285e90bca0a4c3888967143e14944548de51c9a1a24ae388c50f1a1df45134a378c8a126a454c1e3014a0a4c2f287ff143e149451b85e91c021a243a786630d8637bc26188a90b3d28de29281e30ffe02942f48293146e1a34344868f1b8630f4329948d176222ec126825126922edc6dc8a9c946f02942f28a1f0a4a1ffc0f1948d118a1e343a78a278cc61b0c0638e091447130c2d1474f8e221df2292c96703c61ffc329873d014a17a42fa85e50526169c7298e850e9e3724a4688c30a4a34fc23f9563188514960f180a50bea0a4c70387ff12ce394c372874f1b92288c513982902ee5234461845b0ca61cf42d386e10a4a54a45de937d1885289e0f198b10ffd288e3ff80a503c617d41498e070bd23a14329873d0b4e523446188bb2692288a3a7c0a503c617d414985e91d0a1a4c2f294fd1c62381c3ff89670e9e394a50fc96703c61ffc329873d014a17a42fa85e50526169c36e8a27143e381c7298e69177e230c46088bb109e4d249f38a231b926384a7e8405209638c2513c5e512ce078c3ff8653014a0a4c38886f90efa640451b80c7144e075457f4a379bde07545704a27818e075460a8ace94471a4c34a8dc91886116cc14847f26fa05dc69f982d177927de8fd85b5236527a61c08d3e8a4b60b42929300937f60b4a948b8b26fa303a4b3c9bf03c602942f4829312ce39940ea8b1c937f02940f182930bd2259c70087ff0ca627a4732496783c61ffc32980a50bea179414986dd12ce17743448e0713ee02940f185f505261b742f289670bba1a244df8b2293ef39a44f4ce09292e571a4b3c0a503c617d414989670ffe0e5c59149bf814a0a4c0f185f503aa39a24b3c713087e11942f286df0dba198c3449177258a259c363849d043a573c13c8f7492cf161c26181e30ffe194c14980a512ce031c704964692cf37bc6ee8543281e52323ffc7110efa029414987111c1a382406381e30bea3a442f48e8b0d1217943ff8e5712ce373c9f3943526921e4443486630d86130ca084967a9fa6404c1847ff814a0a4c3888e0d1c12031c36e81e30ffe17d474885e91d16161c20286dd0d120a4c3888e0d014a078c37c8e370e3213cc28f8967109e212c3c8886d1156198c99149678a821c64a35494d81d60abc7ba47ff8bd217d47488e8b0d1263b2253c1e308ea0a4c052948d30b2230c43d952f03da0e041ca839714ae2a942538b228f230a4c3ff87111b261e441c08cde927f029438c8a368fff078c37c87ff0ca624fc2c985950b1a353c6a396371aa124fe0f187ff0ca61a4405286f9127e) (q (ReplayFast.packedGroup 6 0x30ce5938b150bd22c72614c6330c761b1260ecb1d164e17b45914c1b8d1e4bca606c0c71bdd15c629d84050ae1174e07a84728ae34dc498985d286f3306c2b883ad26a205ac0b98bf727ea08ec3958301277a05241bc8c0d028e098c60e4571875a4d4460d817317ee4fd411d872b06024ef40a48185030230742b84c27818e1cf260ec72b043660446bb4c1b8e560eb418093f526a208ec1b18bf7277a0294a704c11a346494c2cc924e981b54a441d821e980300cc10d842097f7250c50b8a1113ba1bfcbf849d9818e27621cfc39b073e5a2a5fbc3ad26a24fd411d830100e60d8c0528d2097d70b24169895e977b1c5437f8e090afe58f25dcc90f250d2ec627c94908cb3196437d85ed2c4650725d4d37115392e7e992878b28161b44a0e4b9b90ba50325cac68d00ae0144230936296cf2d9c4c8806b00de16442aa4b898e2e4cba5bdc683323d2d9e4cf806b00de14f42aa89950b0e266c9f3934910d258fc4794b1f8d221c843f442f38df6193433b871505e60efc1e0960e85e71bec32686770e2a5934be782f3119d2c360229724960f09349c149e98e2e62aa4e5c9cb139200d245ec0a50659229605b80bd0cca5c3a442c0572ea121c607880f92b611aa658f88a51a7622f47278189117a393c2c686a91b1222f47278e8f0f0221c439e88bd1c9e380c0ea8e8d29062212354c9e9177222f4727873d163e16342c585871d1e37147168683186e1c743544a298cde1d72513d01b0346432a4f4c8a51a76095c45e989d1c9d229645288bd0b0e393a452c9e91d1e1d0c45e8e4f0e7a38b438e8e0305ce545c2798a271d1a1de4a638fb31452494c466856d114a0da489f4a279c0638b445e8e4f0e7a2c1c2ba8d89145223443c68be5144d2c1e39e8e2d2a2e0b9c4f4878124a528ae3c0941a945327a47478e2d117a393ca048a278b1637124f4cc33117b2c7c4f48e8f0f0222f44659325072e3a34513817702f234ecaac83931771289ea738e029447561cad049e9963e1cf42c989e91c5a4d2443495172c7d22f645e937107420e941d38e811a7630fc1808a1faa9e097434a821d2a2606e416249e98b26165471698ff1b8926fec17806692cf0b248f9493f8cde095caa9875c83770d2c0dd834e917b4d1c3b28763118e1a1438e8e811b8a30fc9a28e2c8e9f1c7c3a748a989ea51e2448c5ad0b56184a43ed387043d21c6a0d84650aea628239ec73d1a4d211e121820290770c1c13083789007591480e47ffa6620b8a3f7c7810eb51e46933934909f261e4985474f8cfe4ba239ed32117520e4c5834735b05a0beca718e5b28651c4604980348e131d24c3b46d98d3a1e02369c6d90da60ea440193ac8d033824736853f1c69177ec3a8aa5072e351227ec0a5008a010c197447f814a385a149d2c30bc62c342ef41e387da1c22083d38727a23a0a052c1070776029423f829303c624fc4608bbe814b029414980c7020e165434080a5052611fc2a081e30e221be427e87351c9613dc6d84735852613f423f80a503c61c4437c873d1b821cd42f499070a491cf623f829309e6029438c8541020e4f9c43083bb173d1cd627e871108fe0a4c27980a50e32150408381e306161be46e085e90776149449f88ad115621b4421884b0b3a51a429081d7112113f6388847f09fa0a4c05285410dba5314430886d0e6a4f9c6da859c8e6b1b74052847f052613f43888681298a21b42a0859d03aa2bf227ec681014a11fc38c82930a82041c0f187110df21b743c18595114e1d3c39a873d0d2213f23a7c64b0bea5834b0f98f918011cf66e393e71ca11cd674184f71b8d1cb60f091ab2aed1746026939e88ff029414980c708fe02941498547020e078c2e8872d177e23143c6858d0b3a0754571472d8ba211fc08387110b1a384a2e8c593020d144e345935688ff11fc14993e7269221a437c81e3186a02942a381070e2258fc2c98aee88ff174414980a503c60c2c37c847f0a8e13d4422850f07d6144c42d94350ca652349c0925b11760554435889726925044a73856101c662540808621024a1edc41d84d70bea1a941e8873a8ba30a4c0f1886111824f9c5df847f820e1c442ca85931b550a4e08380a503c6169c37c82930e5a1cf43298735291a230c46088bb10b64d242ca83bb0b261e443a78d9508fe4be460186d3108e17423a7c10707761cb40f180a50e9e1cd4a4688c10e32150c27c8b9e8f233384c7f8cf28e9f1cb4149838119ed1cd639a83810e5917466ea85e90cfe174239ac293020e163467a472d820e164c08385950e2202946f68ddb0a861a0482d87191bc6041c6cf83bb173e2184c7f44f78e32101c33f84f685270a4c340c58d020d0a4e149872d0d02574a396c293020e02940f18c110ca6169ca4688c3117623149a4878d0e5a16542c98abd31fe2b42396c73d0b2a0ed42c9948b0e6a093464c8d950e5a365a39acb8316fe1cb60ea947685271c44340829318191a0608386e531ed0a4e0838711014a078c6f1874115be169cb148b890cae09346f681d50b2a164c6cf8ddb193221bca3b4107820e0a4c5708711072e38322b3d4b72b41149638c93be854b19e41524515888a1082253c6652f5911f638b944c864f4f2443d88b30a8e4f643699422853b079c1324107820e02940f186f91c120a7432995c71186230443d884510b6) (ReplayFast.packedGroup 6 0x38f62148dab086236266c48f92865b1bcc370832d1cc138ce07f94069c6316ac2d6820d1f3938b604896449c570ff413381a1015138a61e88f2c9c433e1418a8f4e9c2f03540708ec29c2717a42f386a89c1f014402a82c49c073e347954d779aee015431a863f07624e646bbc6f31aed380602185b10b5e026408580349bff3bdc78285cd1df93796b2b80692ed137666ec8f9e9b7736ec797487390e610f421d8fa690e721cc7d84ddb8b5616bcb434dd99f5617347ad4dc982de4b426ddcf250b9a3cda329c6530e065db4a464dab886e10f47cb4d938b5a16bc21185830841364631a863d0c5a1394ae786c68acf18f431685669b0f09c41398f3e9b0b16d47a5850d1db536067548eaf0a1a3a5a6bbcc312a513546316863f12fe18d404282df2f22364c1434d4dacae0dda624c2452ff5310e7df8f9d0b6a3d42619cd511e6d30c60c08185261d2ede0e1837683771b9c37985ab0b5a1144b89889100fe08f49d7855a827b06ec09e808714ae249cc5f8bb386fa2a922f8c4511435169616b8d72827b169409e83e90be22eccb738f36976704f41f485f10242310c09e83e90be217cc35d81bb010e16ac2d888470b5a1b84b5f8c492e260c2cacf95ad0852111460681d51e623c8c7938f2f1e6603940278bc317820f042a58f2b273e0ce479245f38c6a18b436286c92cb6092461d45f18b4a310c2f886c10d7e3efa2f8c13d07d216940dd80870be617c450dc247112117ce09e85a507d2310c31a862d0be61b0c2288de48be706ec0438c430d7a17c679b81d5255516962d685ab186606ec04383930b5616b45db8bb287fb16ac2d88d2687d35684b40413d8376021c62186350b4a16ac31685ad0b6216bc03e807b00e20344101861307d230c436380f309ca03dc27083fd2b3e353450d8e75176639f472e8d811b76373c2f885f303ae197433f845726ba62fc3df8d310e86093c446882d1162388c09e81491d323be41378ef49a9b16ac2d7807d07fa16c4043807b040616b45db8d871b22353474f80a7186535362da8d84986301f42d685ab00f616c40dd8087040618f431680f101f230c45db96912b9e361c6a285b504e63aa26a2cf491d3e11dc7a24c318b5601ec07880f50b6206ec0438203176630c479182731d3930c62d585ad1cba075461943e980fa16b42d5807b0c2616c40dd808704063d3c1f480f501e203e479b8eb3186209cc5d64c3180fa16b42d5807b0c2616c404382030de61b840ea9665197e0cc4ab88a8c87d301f42d685ab00f6184c0dd8087188618d431686c71ee603dc1f48f37175a075452b4bc384da3c9a1f4c5ab0b6201ec07982031a9906ee3be81bb1aee3efa0ddcc31178606ec62185ab0b5a09243098c4908a20fa41068d451bc638326a2ca3b1a890fa61248c3b0c6a18b41f44c31978630c41cb89291a8b18fc379965706ee177a624c5ab0b5a09246ff4c3198622f0c62186350de616ac31685b10dc20e441cb8a8d066255d4c874c3183762f0c62182490c6a1bcc2d5862d0b621b84b5f8c3b066255d41f44bc3989206ec6e48bc303da0d546bb85ad070230c454e8ddb1a8531262d885ab037637246d5835f1786080c62184a706420c2c6bb85ad1a8a31241d1837f1c0200546ec4e019dda3e3c19d90d11e0937666e485b10b5606ec6d5835f1786080c621862d0c7e0a2c1b08a3b1b160c842d68c3b041a11446ec4bc39b920a345e18381072a2d926ffc44b0c25376631e862d093a3eb475a8f9d1bc63762146c63f0c5a0a326f2d6891819378eb4b8eee9b5706ec31f862d2d7a0a346d54ddbabba5f526ecc4771abd373e74e8f2704de3c8a6e4c63f25cd37162d885af00e263426e1ced903463a726e0c28b0405365e0d283528377365c0dd877d2cb536e611e821e837706ec6b986e10de60cac94987e1151a332e1cb8cca9b6b11444484db184724cb26cbcc431b2e33bc2d685b10472087c16c8d73068a06ec31f86f30dc20cac93e8dabaace2f0e5e1837d1a89365e67786e70de636ac1a681632cfa077403e807b1b2d36ae1a296552cfd367e03e807b112134767b88f4d04de3ac20ddc04518861b9c37985ab0b62347411f820305b24cb40dd834a9a3b35dc6cf82431a3a04826cfcf8507963dca6cbd3ab19de0d1461f4d93808a18fc316828b03fa03cc0424d919e7e16d47b44d8d891e0ff26c5c5ab0b62011411f939b040536262d685af0a5e108a0ddc5ad0b620ab46b993ab0dce1bcc2d586e11cc255d41968109038a06ec9fd4d87b0ca36426c2c26f1d512ede5e085e9176d35de6bb85ab0b5a0e5c6194c318b5630c26bbc5ab0b5a39fc74585e91d2535ce37386f30b5a16c41a682ad215d3546b5a8f229a9b3d3c1378eb29a530c647a54c438f0216ac2d6860d188634a47df4d3f9ea23ddc1378eb49a7708f49964d2f8b5616bcb9f45158b5a16bc28a4d2d8cea1c0c8524d298b5a34a42fa85e71d1134a62d585ad300e39f20fbc6a11eed04860fb81209a4f08fc1014d1d99de4cb431a863f076e59fc0d682c099df1b9c3798cee99ff3cdc95c8f26988733fc3c085ab1cf216b46218e8499ff16ac2d6860c99df0d2c0d7834e99833d342da8f989933127c2004c4582225622621c6a90bd23efa61fc6350c7e4f5c9964c3dada23d82606cc0d0e7930ee2278890986b332465e85e91981))) (q (ReplayFast.packedGroup 6 0x3160048ee30c7e1bcc4908a5306fa03145508d4d1d511c4602185ad0b5e138c26e84910b2e108438896ab00a604240de93fa8faf0024771804302d206ac0ee81b5036e01f403d806901de03d43dccc3f1dbd084e0048ee32e4215e47898213032a3cb2388c6e70de2165c308c1c70a751456185929287d31aec306435d86323cb40048ee3010e07d60fa8ea90356066c78942138012084c7714319810e002477181a11d5237940ca8f1284df12442df42138c7a18b40b494b703b907d607787f7005256e20f8ce250fed06e62268cbe836705a4bc540dd80a23802062c27304e23d141fe8f68802715347048550801303147bd80dd1ed238a40048ea901de0fa2004c0c5002600240cb8f13033a3cb437386f32d950376009800901ba3aa40ce8f2d02c703d41f440dd818a3dec0b18cef01ba3d5a0b1c0130012067c79640dd81e203147bd85ad0b620ab47c48d73078e3cb40b181dc802703147bd811d046208b47b4832d1e89002606e8f95018a3dec0ab80091df603fc0d98125002603946b98f68802703fc0258f95018a3dec0ab803b0b5a16bc3d887b70f724d74214842d1f265d24211400981ba3e540628f7b02ae047401d86f30b5a1b8402982130a2a1ff43db861100123b1c02487930fb206e47a2832f06325b840928f1301fa004c0f881f5057e3aa41378f69150a0d747188e48857f16c42d780410e2106e606e8f950c2200ec10980c51ef6055c0048ec700921e4c3d085150f6e014c08e86350c7e16ac31685b10b5e01141968f6903720c2c09280fd001a040401a8f1301263aa40548267108e4b0c7cd86c71eae0afc350829714d906e6062811d065a3da40248f7b02ae00ec2d585b106665a641038f571f36099cb7440098a2a1edc02980c51ef6055c0048f45008a31147898101062e0492004c5150f6e06e47b480dd1f2a18441098053018a3dec0ab803b06325b840928f130012004c622879300821f64754826f03e106e60628f7b023a0cb47a296e103723c4a308c0d901c63b1c0d68f2c8a2b03747ca87dd0a2a039406c86111ed23b1c7ab85d384720abe157932c8a2b03747ca8213018a3dec0ab803b0c6a18b49ae804f009a01247c98f571d8e14540418443088a4cb47cb8f9b055e1cc47b486c70d421aa228ac03b01ba3e5410980c51ef6055c9ae80491d8e013c7c985ad0b5e12f42104213885210e42168d891f2d06ce06283171ef505961398a3e81bb037479680f707d1037606283cd1ef5031606e8f690366031407b95a081bb031407c816501ba568479640dd81ba03140ce8ea92f123e620b2c0dd02ca1ecc08e86f30b5616c437082131d52010404995751e8a0cc418d8cb91e5a055409280fd01fe4c3c0298efa8427037410980db01a63cb40d38ec6842703740b287a1042602a404481c11d8d084e06282670a29037606e81651e26084c7548197020203143d9812502b205347cb970d1df503760b287a11e26084c754819701ba1f5c7b440dd81ba174c30147d78fae3cb41858cb982de4daa3ebcf1304263aa406281650f421f5c13385d31ed2145612280f905d61b047ce42138426031407995a084273c4c08081650f663cb4b6b8155024a0c2cb5e831b1e8903161098f69018a06ce1e78f2c818b56841098f69018a3d5c0d981650fb218443d086e70de603bc0748ea91d8e174c04480a9032e365c78941b3818a3d5c1098f69044a05943ec8611009a145401d81a91e2606bc0d98efb1d8e0534a6197068ba716ac2d8826704de41e47a2421384263724796421399723b1c1098ea9011205943ec80c51eae184402685151f2a1e8401d81551c5606747a2975b04461e5c3e887ab018613140ed42138b6216acaba8f45197203147ab81650fb21ecc31a863f0636084c133964501263c4c0808199024a05540a68f2d1df6174c19d82c4997305943ec80c51eae18443d980511b163d1465c8f2d02aa38b40208091261e03f418d819f024938b60628f5702ca1f643088d8b0a2a32e479681550c7a18b424e8e2d010e16047cc4e2d9e8a088c075824505c20a447254d8b80a209140b287a10b5616c402296bd040655d418582671d52068c7538603029a3c4c6228efa9973031465c46119f2a16ac2d880e501b2037c7b48ec71d5255d47168f4504ce084a062c5151f2a08ec99680c501ca03647b482af1d8d14562148610818b031419f8efb029a393401d935d0f7e3d0a062c23b265a0a442d585b11caa1efc3d68d8b1ed20abc7639919018a3aa425184a52aea3e4c7a28515045e3e6a6c5c33907823e220b2c7bb1caa0592308c5ab0b5a5c4c45b41659eae394c0b2815503623cb20b2c33b1f121f9401d85ab0b62362c0b28f9b1c7a393c73281e11e8a0114b5e82410406522c3088ec701ae034c72b461180a616b42d78c451e260d9c54e85cd1f2612f429b842682cb184419d8f8902ca014c02687e51cc23d140f08e65822a071c7634e61849216ac2d88045010a30ec2148f950f26037c0728e579d5255d47b44d8b844a08a47b48e311f3518460b280530b5616b403e8e57044608941148f451ed23e6c6c586109caf034403e804d0b5616b43c98e3d2e263e6a729c7bb1ca5395619f8e539e863bea727c04d04521e4a726c04d00963d5c19f8efa99df082c1aa8cee9c9701347a2959f03c25102724c5e91f35) (q (ReplayFast.packedGroup 6 0x14c65c410980121ea44398003008e16c42d78fb11b2e057402981090f9a00d40488ed08e5f00243d480ad10e6000cb4d80470b5616b42d885af0fa636946dd8dc51b4659ec02981091e3a00d40488ed10e5e1f3414895751ee63ef461e4dc580121ea431a86f30b5618b42d886e10d8e55d41954dbb800636ae0ca8f1a9b4b1ee409a4da3adfe59ec6cbc003001216b47828515276e146c99947b98f7200226c9c2231ea5364607080db1d4534be0ae814f1e0133fe027804d1eb12ed63fe8fa28fa705740ad8f808f9b012400180090b5a1cbc0ed82910f9a1f4c3d3878f09464b4c5d7935d007a3d24b848f46975f088499687a48e5f1cbcb33487f81c64f023edcde90bd2379a3cac0c71911145678e8fab1e0a0abcc3142b78dce1bcc2d685b1043e0adc1a642af9f62566c7d241ad8d821e0a001c00910fe000a056cd2f0011026608296a68007000c00485ab0b5e3af4b9f96c11e6e06b4791822f007a01440238f3108760264b358f330f2a3c9c15780e5015a1f6cbcd8ef302124c3c0488dcf067e3c9428a9576815b037478387a31e6a16ac2d78e1d08023a7423a808b01591e562d78f310f2a037c74e85ab1c3a3cd23ebc3a515391e560d685d301323c940268f371e6210ec791822f007a1f5c3ca87eb1e4a3cdc11785ab087e36ecac647d7acd63ccc0a9929c81333cdc798843b1db21f5c74e80df175e02640ab81591e525d347994099835a3c8c2e98f25009a3cdc117803d008e16ac2d787930f4202647838d892e8102662e98f2500a216c42d78099188a00d477980fd31e12ebe3eb8f37035a18d431f85ab0c5a16b467f86c71b9e0a245d78e131769362623a8400837f06fc1a947d7ae4e125479a42af9e523cdc39882ae835b3cdc0d68f29046a5b04798843b0b5616c42d7966b1e66057c39882af065a55d41fe80dd1d3a099c200843f1e0e037c23a8f2f0336013c97542af8c6a18b467f86c70d5106b679b96c11e6216ac2d882412d7a5bf4101830b1db259ac79981591e6a06b424a9726835b00ec133843b0c7e18b474e828b01be068c7538e4f055e3c920d3c249258d046e2d885af00a2024401a86f10de606b40d3811a8d87136439e43198c6a18b436140038012000c18c87d690ff2ac4b4847d78b5a128c9698f2f094a3622001c0030fae0024b6085ab0b5e0024b9f80bf0c6a18f44e284c11f4a16ac2d6887e8d871b0cb694d8d8b5610fc7cf47d7800602fc00486350c7a16ac2d684050fae34bcb6084c11f5621fe563887f1589362e2d585af08023ea423a84952eb63ab26c1c5ab0b5a360a217c42f2f253626b608f309b071afc9fb47d7880a000c05f86350c7a130c26087d7001216ac2d7973f0b5a2b1c2d58ac51e6e21fe2f48aca8faf00243eb800303560024202863d0c6a02fc26184c111ee011c9fd8d830dce02fc37886e111ee1bcc02386ed10fd360e20286e70de216ac2d7966b021214ec55f8401157a2b0c23a853f234e3aba3fecfaf0a3a3c0a001c00900061ff467796ef1e6933be783819b1d391ff600180090ffa33bcb48807d0fe907de7df81f71f5933be00480bf0c7a18fc05180470dce1bc437986ed0dc233bc08d94011b8a353603581dc99df02fc02380531b0527162d5843e90ff06c4a0047fd80121f5e07781dd0f730204b4847a98b5616bc2238d8c863316ac00485af15620ffa15fc5ab0b5e024c24a94b52e7504460298111057d000e00496c103560024b3580bf001218d431e85ab000610fc26040039e623ccc21c87a91db2056418c80d900121b9c37885ab0b5a4b4c79784a50f720afc088853b1de614746d18da51a5e3cdc2f580028f73370c3d4c21300110c667988f33017e18d431e805300ae031477984c1138a3cba109c10b2d22020409741f58b5e00242d5840081531ea405440c58dce1bc402980570a7500260048f9d042607d2004c7d71e5a1ee47c980c50b0e0b9c7cb8e091f3203142b68f1300123b8c16b8efb0a3a2b446e881930b320c647548f950fbb12442c047b98fae3cb410980c50c6a18b43708d932d1e01f422284411f2e3e6c7ca85991cbe1364361877d1a56021c0d08cee8acf05b41aec44d0ab5084e2c680c5842603143ee421386ba16ac2d68f9d042618343bb87dc84273e741ae8f9b0426159cb3d80091dc61e0c0d983191e59159e3b98f8900123b8c36081b31ed20f2479642139f36084c7cb835d1f3a1dcc7c48f950f721ddc2b3857d1f31159e3988f7b0ace0f0c79647b980123b8c3988f7b02d6010c26c85991e5a07740d583f500fa01ec03480f501d21ee2109c35d1f3a1dcc37387dd10fe59ec1098f988fbb15ec7cc435d86ba3e7226cc5ab0b5a39621aec7810fba04f426c835d0ffa3e742d585b1010e211c7a285e50b5a08347b4826d149e0f2c1e0903e86bb0d743fe4cb982124c3a3fec77d1f39136626c8f988e2316ac2d68ed489b30024771863d0c5a136465f857b2d8601f422680870af200a43fb849c89b33e6c3ee80091dc618f43168f971b561cc47ce8f7b1c9a05acb7e8f452b3e08bc26c8d910e2212743be808703e113663ee8e090d3a15f40438cb90fae3cb46a6851b0b2e128c26c87fc9a9b05743cc80d101b633be05e8ea899731f5c79685990ffb3e5436083cf1ed11f767ce81f58efa031604380091dc6031418c81f51e59) (ReplayFast.packedGroup 6 0x240568ddb0006084c7ad859900c5084e0018109015e076c11782b7044208cc15f96eb00be0cfc10942bf8c7e16ac31685b11b823cfa109c5ad0b62087c14885d303ea3b6c74f8ef51d7e64649448f4283eb16ac2d88203094e59ea031c06300be08842d585b11dba3a843d2819d2d7a080c185826703e9076e08480af00c6017c11082b7001202b46ed80030b5616c4b328eed03b65af4101830b04ce067c2178eb303eb3a9c3e741db80be000c00487a5175e3d3c148822b067e3dcc78285d31e863b443df93b90f5a3c74c8c82bf1d65042605782b7001202b46ed80030b5616bc70e96fd02d610fc3d291d9067e03ac08496651d66084c28a4109adfa1e9419f805f045e042474f87b91dea3c242cc8193276d03ae7d8822f1e9502be15b8009015a376c43980030b5616bc0758fa7015e38740b58eaf23b23c64ba782d71e0102be0758cb91f4202bc0018009015a376c7d380e31f6216ac2d781271dd200ecac087d1080212540ed8eae815f00242d5843f056e0d5421787a901d63abc0018009015a376c7d380e310e61ff40fa84752d2202bc78c974f138a3c043d1879705ae049a057c009015a376c43980eb085e3abc15b83550f521ff40fa847500063e9c07185ab0b62020404191d9024e5b7c3c9819d0f4202bc133820304e63d2a075c009015a376c00187d3000603ac15b8009015a376c4398cb90ffa16940ae85ab0b5e136401d87930f42100400480ad1bb6000c2cc815d08ea1254756819d19325d6c0e08eca89b3000c0758599056e00240568ddb10e632e43fe815d06aa16ac2d796df1c3a05ac2008d290f523ab423a84d58f261e844e240eb801216ac2d78d89001202b46ed80030fa602b40048ddb10e60adc2d28cb909aa1ff4001815d06aa13642ff87a901d61e4c03387a1101e271426d8ee51cb63c5226dcddb0ca65bf40b596911a52476403e808309b612947848ebb0d3a1a8478682eb0ba60ba41338f0b052217ba329cee71dae12940e08eb681d71ff4001815d06aa1ea4033880f104620fc07545ffadde002226cc0ad0012376c43982b70b4a32e426a87fd000605742d585af0076019c3cb880f104620fc3e881db1c3a03ae001815d0012376c2d68ead1d56136c252869d0d423a5475180eb048a0bac2e982e90026136413380871d420a4420385ef0bfe194c73141db800606740ed44d58ffa000c0ae83550012376c02385ab0b5e5a44200806f01021254b8287a90f26019c3d0880f09aa3e7c75689c51a523c5c0ce80ab2eb64a6c765851d188a3bfa4e2c1932e5d1ea601d803d00721ea474b47fd99fe0cfcb57411f8322047a3e9c0d110fe5c14048973a8b4b00242d5843f000600240568ddb1f56038cb32815d10e63e94027842f1d6600e410996da885f0024b7780ac823f040408f42b7801202b421782b70b5616bc20084950ffa3a92217c6e70c7e1bcc2d5862d0b5a16c4110842f046608d411782291eca3d047aa8203065a0b5c95f442f9f0a08c41168f731e9e169419642b7856e000c3e98009015a376c43989c51f623eac1098f850006036c01c80090b5616bcb488401087e01f404184751f4a013c21792eb107259b413384db0d3a0baa109c003001206740c98eed04263c724e2c00300121ff44e2819d03263b841098f0e938b00240568ddb0ffa3dfc15b800301b600e43e98873138a3df40279581107216ac2d79691080201f4041847525d6136c13382d30d3a0bac7b24d299dce476478b47fd879a000a15bc0030fa600240568ddb10e616acb3287fd2dbe0adc7c08d29087e3e82694c2350006067406d80390012013cac087a300721e4c3d985ab0b6216bcb488401010611d405592eb001a099c09282031a510ade0018009015a376cb3287fd2dbe067406d80390dce1f4c43980470de216b42cc8f7f0e6208d464c8cb91f3e013cac087930f461ecc6c6853f1b165a44765806f0106311415b853b1bb2389a6c6d1f5037a3bfa65cc9c500113266001819d001202b46ed80db2afa363404580390b5616bcac087a31b1202aa3fec00301b600e43e98009015a376c2d585af2d22100421f808108ea4764abe808b032602ac3d187fd2b023e842cc8f9e8ffb042411a93da815b0024b6080ac8f735bf43d28f470a3a0cfc77a47a99d3e5bf475240ad801216ac2d7862d015a18f464c4109846a08bc7bf96fd1e9102b600180090f5202b40718fa8815b02b40848fb68e5f2b4456c84071579042639785ab00121bc4084843f0006049c3d480ad10e65a6c3738faf1dd63e8c01d804f19723c6c088853b0ffa1ee265cc5ab0012042421f8fa3009e3bac01d8faf0f523ea43978003024e5a6c65c95b52b025e541148f83067e3d7a3dcc5ab0b5a2ba43dc8ae699733c0c3fe93b68e5f042439780028f9b3c6c0c88eea8f7317ac2f4975c8e5f067c77541098f7247643dc8135000636ac31686e10e5e1d7418596fd00121ea4056887300065a6c0848d970f9a0b5c69747cd8c6a18b400487a90d8e1bcc31f83770dc21d7418596fd00061f346d18cb92e4e5bec23a82d92de2128c9e38fa899733afc65c8ec09b47174c19f96dd1d71365e379863f06ee3c64784815d19723c2c19c83c31e2132e601e8cb8821302b408496fe997301349cf839506fa2a8a084c72f2dfa00243d480ad00065a6cb3d8108987b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c40208021008e01d403b84d910c22304c44808b0c2a185c193925d07a64a9c4ff84f5262215844de84553149022e25b84d91182622444c886d00e601dc2ae85470a2a17d489e80412052022c02190d90202065c02291c1008e48f403980750b3a166c0aa97310f461ed409296e106160d8c9104515808a011cab185150c9219442e28943057e286228ac5470082011428a832714222fec2f6867504a619bcc5486a48a2b01d403b8a2514321c5cb138401099626f226cc4b710b6136c26c44fd93420c9c4d544db8e2e17b49ec44d98a8e1bfc26c84db0bca17d4ab18a11064e289226dc3b90a4a1cec1aa84db0b2627ba26dc07500ee558c92e821d0c2e0d24193853713e9136603a80770772151c37f864d2b8e6494462878d0b36132c26c85250e760d5426d956324ba087441e86170692636c29b86691365136e4e3858f13dd136603a80770bca17d4ab18a11080226da25bc3b913ca1a6403a8077096e13643bb832713c6277430b86fd0bea192cab189df0e2e19d49bf960f04a60b4c49b44b786aa0d5c25b897289b327944f386fb0b2616542c6878313a227044ea93df2c6e196c49b44b785f213f2259c6fb2c6510be04480d301526462200c045008e19a430a85c487d31cac05282f90e110c9e38798c4861f029417c8d20857f094c337897e856f015402986f50dd20d4a109c05500a2191431c82c4802f16d400b98a2838b06041849528837f309c56a411b82362a9455081bf152a071454880a514ea2a4c2c18a97041f13d41ab8bbc837f2a8408d8aa5014a29d40df8a92838b071455041d384f252220e2c1c502362a940528a750e2a2dec466885b24d507165508e091525046e54980a514ea083c0e28a9f15321be4387877715422a6c704858d152e046ca478a8e838b2a840528a75038a2a4454981d315361c3c107c3911545074e70480a514ea0d5c54c86f90dc21b7c32585f5071a0c9c39d8a41151e22ccae188673036296a0e2ca93014a29d41ab8a990df238240e28a9b0e1e649455141c58c9617d4c1e98c2837f1c541ab98131156499c425887526e2515c52d817b90f22a7208dc4f50e82169c0528a7502362a942c98a950e320c3c43093e719b1046e27a87150c0215dc2bf8a9f152222acc2e9900819f021c2c040ad9ee2035c76740618082046a02ec6e70de214ec22096aa80b3018400180db01aa02b402c97051d2a076c2e98eb31d42017475583d70b9a05ec74c81c11d36041406781bf081a1f0cb5941bf80ba3aac28d851d0ace3aba067c05901b605ec74c80612e0a035474a80ad0ba63a840ed8eb300ba3aac2e681bf00060f5c02880d11d2e071428e8eaf089a033a0e2d747113906fe00185ab0b5a011450885b51d3d05ee02c80db01aa071c74a405981c6016443f817b038a0f0c7c5417b80b202b443f85d30dce1bcc0e5835280b316c405685ab2aea035400185ad03b601647688ebf0b6a03ac76481bf02f63b341078055055a084c19f8ec503a61cc46db84070292387a109cecd1d92073c0018eb9260e3adcb2b81cc841f035402c817b01d63b2400180ad03b63b442d885ab2aea3afc2da80d11d8217340e982450c6a18fc76986c118920ba404382c507721dea0e9cecd1da216ac2d68ec50e6239c20bdc0d500b203ac7648003015a076c76885b10b5655d475f85b5008203442d6844d2e1a05ec76085cd1426033a0dfc0d500b203ac05685b10b5655d475f8041037e5c3402080590b6202b42d5957501aa3afc07581bf00a6128c764800303b63b442da806101a21bcc3708ecd03a6083c7608239067e021476281610bee3ada107c00307ae16d4b80881b0fb21f8cb5b83f3061614349498eb683a7010402c85b1015a16acaba80d51d7e03ac0df811109463b2400181db1da216d431f86f30b5a137c0e9833f1d820ddcb8085cd10362a743ec96b7070607ca0e9c0d500b23b3400180ad03b63b442d885ab2aea3afc2da8ec50d861cc40e98b10837f128c06a8ec9000602b40ed8ed10b6a1b9c37885ab1d7206fc2268ecd0a76147470a81d315cd06fe06a8eb900060f5c05681db1da216d403080d10b5616b40df8ecd2d5614742048e1b13da206c2e687e31d820fcc11c850d1ae602140b58eb6837f035400180ad00be03440bd8ec12e02173441087eb2b1905ee02a80ce81d712c40fa40cfa72e35ca02ec4b303e9016602c86e7022202b437985d3037d0166028804101224c3c05685d303b616c42d5957500b2034437980eb096e033c14888a100ba07d40a280fd000618f437885ad1de23bd477b8efd1bfe04a40f083d704222a742b9817b0fc907d62d685af216d0176056809101a212dc067829101d60144020930f01fa174c0ed85b10b5655d402e805f1e0a3d8478e8f4f187a3bb40c881f5024a1ec43ce975683eb3bb42d885ab2aea55ba0bdc003007e16ac2d681e10b6a1e140bd8e4283b7113c6c140eb815a02440288041261e16c42d5957501fa04a4075410987ae1022075c0ad0ba6017402f80d11e9a3d7c0f084b7019e0a44057c20f027102b607080e31c2e36447b5809102523dc2031c5ab0b5a0fa2004c6bb09d9000e004966b001216ac2d7973f000616ac2d685b1015e088408480631f6203ac11982291ede3d74aba96eb03ea087a031c009015a16ac2d78e1d015e076c1148109056e) (ReplayFast.packedGroup 6 0xe34384439b86f61c221c2c1af134626041c2891687330afc0d78a2d05960b4415f8a33073661244a58715057e06bc51682cb0d0a5f6c1c688751432261c46780a510ce0e621cdc1af003a01c403a82e88733011402398db0b8e1924bef434b8086011418a831721590bd6021804523720c6c86241af85ea06bc039807100ea01dc1c9830f2d150bd61c681af857e0e64330830f035e0d2c4bf825705ea25a21a5c2cb061e24bc4a4871510ea233442d926b1c1224da0d7c30f035e24bc1c288d8835f0afc16583990cc26124020804530960c3c193804706f625f44c2871510ea233c0d786c1093a25b4c15845908ae25e42c58970835f612416382cb07521a1415f8399061e0dec4c2871510ea233c3f992ed04162334422807326d61984021804700ee1d5c36e86e5069e0d2c4b98149035e25d42ac991528d2067c4744399929619944bf830f04ae261c1c3c37b13550b2e18782ca86470ba4c2442cb857e00744b2894f0596257c33088e1003a0e64495801d070a25fc12b8950859700744a782cb071a24aa165c01d00e201d434e82e9057e2594022931b0f090afe1cf8387057e0b2c34e8537003a0e5449542cb861e15041cd839f0c9a19dc2a082cb070e0c8c15f945f1186219c35384c30082011c2fb897908ca1274319989c8bef25cc15f8df717ee25d22a0c39f0d3a0e1c15f8537072224ba15fc2bf061e15049d489308a830e1c191839f0cee19c43268041008a011c142984b058e1274261977928bd0c8e37c87050e060c8c4ee4537803a01c4020804500ea19c412b82e905110e1e2a083a7073e19a41c389e50a6e59321c3c5f70dbe0e1a2fbc3910bed1b7e1cf945b1176499cb2692fd0e3a1e6a334c6fb0e0a27922a0c387073e00744a9895528b622ec933854125fa1c7436f4541873e00744a983870d3a1d343af807300e2010403a807707421504a4582e91256239416980a70ef640422a0c01d12c61c544a7895312aa516c460885b070e49ac2a086de870f00741c3895327c20e7c00e895528b622ec9338668870f0e041c383a7073e264ca2d88bb24ce230c43387050c9a4cec97e8a9d0e3a265c168977726a61794a7e898e870f26341c385f68cd359344b1439f8e621e943348937061e01cc038807500ee0e7a3d2c30f070219944bf8257072225a2398c66913c517fe32f85fe8cd319a4398830f07221e761c089688f0b00744a8837b129d1cc61878041008e1cc41d38785118622ec43d92672a7e1d8c38a8a210f3a1c744e689f32c5a53f4a5389bb0bca4f2450b479da8121e6e5fb89f28f0b0104022945b072a0e444b6892f04ae578a398c01d0722253a36fcbf712ad19a61cb89168bff011402398b88bdf4d5429bd2d928bd14560a483488973233c433984c8713252c19389428647011402386690b910c3633b86a485eb0e3c47842f384ba0eacae042bf861e0e2200ec6df05e614dc00e82bf061a1c541c094851262627c49d42f38a6e0afc186807500ee4f7c17982f50ce219ac4dc84b90c2e0c8c2f4956314390bd6129897e85e7094c4bf93df003a0afc18686fb00ea01dc335861705ea007415f830d0a2a0bca29bc30d057e00740228047126e4f7c4f182f30bca17d43cd89dc897312e44a1430d857e0c341ca8948861b0afc4f28041008a094c186945b2bc626ea186c2bf27be1aa4326801d0cee094c46188bb10ce499c9b88dcd14420e84be242bf808201142f786df057e26ec3c28948857f17bc36f8731061e1e7400e8715064e0afc49b8943061a24cc36f8945126e1cc400e8041008e17fc49d962d0aee14da186c30d00391e7615f892e8f0b094caf14731a4f626ac1bd830f130d1b7e1c686de8e130c3c4c245ff8cda010402385fe8dbf0c3c1be927b12d1196e9338b7a8ca70c3c4be45ff88ca15d425045f7861e25b22f7c5ef0bee17fc93d89928bff0dfc47d45f780e601dc2ae830f0bee24744c28399057e25222fbc327008601040238e090bee17fc8668fd707da029c15f89428bff0c9c0208047024625f41f681a3203d17de193807300e2010c022804700ea01dc486968b07da433418d91bc8bdf17dc00e8a3313ce309c704950f145a4f7c2f7894a8bef01cc03b8a3313ce11d4020855d1c12160481345ef814e248a1c4c39b071225a22e2c97d0bea26022d2c04b2855163e5bd92d92979159e93c926316f514de4e493df126914562f695631421142e32f85c889b3169c9dd44b9a7be285225bd385281910060ea938531fd0f4e1c0986e8773193468a436da13e4a04888412580e6010c0238077218a485c286855d2445007600e927b061e26bc1bd898a8043056c861401da4f6008400e801b0b1a063a010d4f3096e008493d89a7024a1aa403980710086011c03a807706da28cc1938617142e157450595631442179c2ca84ed139a132491d92490a1a434a1b6c1250e9a1e0a092c777070228ca045c40725c9008693d80210eee4f7c04589ab06fa252a045c30f2acd008693d84b70dfe01cc0388041008e01d403b808b13460ee4392855d13b238240928327145a00844dc84010cd24974c6d92a70dca12749b384b88043007400d801f004252a4a3189fd0b12272a092c7430dfe010c023807500ee185c50a95630b4e287438b85e927b2436491e913d246622b4285836d1145022e25b80c7096e)) (q (ReplayFast.packedGroup 6 0x5fa4a2d2190b8524eea3685c281831c6c38e8715127502be2e18765268e2194a88400f85f20caa006c2252b461eac060800d001e02ba4a1c693027e106406683b7058a097c12d88e5006a0514c3f4801847e0caa311c5290b2d170e4688765268e1a1438e88c70b86547c311951f0ec636fc2c88e268c4720044a1817915962bb49a28a6e8b87170c468951f0c46547c4638765268e1c74342880112872fa4686934519d92006342927b06f23062311c5c311a253e43b18a9d24f630e22e1c8d11002188c2e1493b86f2389a49bc54730f924d611b881092671d1434486610c8d24c609588bc925f113c2774789809a1e243c2492b8e8253921f2c46307c902ee05d80bd0052540a48bc651122d249e33e930a924722fc9899408923b061401a429f89ea0a7a48bc039007a56ca254c71f080e19fc22d84f9105e12a200dc01b187d243e00d8c3c921b006c6bb4909803630c2442c01b110923ee00d8bb891e3006c9c448e980365372472c01b121d238600d90f491b3006ca7d48d5803662f20c5c01b0315231600d9810915f006cc1348a980364e9a450c01b2ef9224e00d97829113006c9cb487f80364a5243ec01b2cc121e600d8ede90e7006cb1048578036576241fc01b29b120f600d95149047006c9fe482180364ffa40fc01b28010f8e00d83e29037006c449480f80364b5a3fcc01b24c111a600d84688fcb006c98f47d380364ac23e8c01b25491f3e00d9298806b006c01a4085803602123cdc6850f351ee63a389088f6b006c3778309060e095ca6e47b18d061c743b0926317c91ea6a79887c8f4b054409c479d8e8222a200bc22f002d18766c280028ba300f42e842a58c960a92135c61d04d513de37e84f68f371c74444472d8e0a3052334c68d0cd11b4e3a594a28cab1a1436945bb84461cb227ec6550b7511b608084fc821310ac084407588da01d23c2c2232ead1cc606a9666828f0c140a34713814a52ba384c0a529310cae052832a8663029419846df814a514234fc0a51bf919a623090348cbf198c6ba45c18cc61702329c0a528a9121e37e84868c93197c3fc45ff8e821a7a1fdc71307f517f62fe980a8bef1bf4be8401d807e5c5a008c0a529a1001e23b978f0f4602ac00380110039172613e978c87130e5c1c445c78cda4ad22e2c70d2a95156698e93732bbd150636e86e30a7514de0ae815b0e6d146616c96fa8a2364049f5824709ba198c34684613086126c07883e700064cd49a682e0897f12fc25d864689fb0664854432f814a0cba009c8570025135600d890f2681102600d92d526950fae00d8d22873f00e426a439b96262ca459097db14e10e261c88387872a28fa1adc7ad103e030c008840886b305b4a52434b8e56052429d4327880e412a191c34929e20d32187c01b252a1afc30742f5819a1a6c9ea42cb8c961c642a1960c83df1c642a1961e835f132ca06934910d25ef2016c02d0062063a09dc13b230a0f148bc413b87a24852092c43507dd032e05282ff066101de0a9813a80eb097c06580a280e7132c2638ce480e314643688510808f19bc021c2850516079c1024041a09a455c14b9160803f006c02993c2803b00fc23b843328b1006e187801d00e201d400f82e90082006c0398043008e25145f5836300ee1aa2021c043003a01c403a801f05d2010400d807305a20e441b18a3300ef0d5c3c191ea808f00740388075003e0c8a021c01d0036010c4b240458c8a1272021c391008306bc4c58595003e260400e894f0036261c326897112f61324c6e88970f1662244b9401f803e006c4c3879d003e006c4c38395125e199412b897e803f006c0d7801f072228e201bc725075e4f2a00fc39100ea01cc1b1801b003a007c0228047006e286432f85ff0b92087c36e839e806f006c519835700ea01cc1b1801d12ca00dc4a58043070e006c00e8965006e252c3328041008a011c12b8289124658ac35e8a0d2cfa07548b740438cca006c039804300820114853900106f626ac12b8289124606749689148806f00740228267059207bc9e991a88037006c03a830f00e60d8c1c4834b05e9006e00e807100ea006c174839b2f9a4f4c1c481cb09fa01cc03b855d061e0d8c13383270086010401b804712fa261446a89730a8e049491f90db205641cc1ac835b03460fac06991da8037007429b801b17d60e240208045202209cc8d9401b80820114142838907361d1400e80710036007c03a80770cc21a2c36482cb2f9a1d6c61d88af0c8e0ed4132453780820114142838900e601d4187894906c624bc1ab82f487130e6c193874d003a01cc0388041008a01d403b8777061e185c1748363050a14dc4a48389125624bc4a2835705a217d48f44537861e14dc1c689848a6f01d41cd8077064e1ddc30b801d00e20ba41878beb0a6e0e342e24537808201148d88273201d13f64ec8a0a873f1b94c7741238246151c86b439b835e0e6c187898a873706bc1c789268733635c97093e6870b0294af642cb8cc21a2c36242bf8c9616d4c0d41af857e06bc1878384835f0afc00e807100ea06bc1748399008a4c6c4a2838d061e260215fc39b003a01c403a81af05d20e6419382cb057e0114bed839f09fa4c6c4a1838d0ca50e7e165839b2fb60e64193837b0ca50e6e1cc801d00e201d40d782e9008a0e6c4d3931b1292) (q (ReplayFast.packedGroup 6 0xb4c5984d7d9afa427c0ca908a9afb067c6be4e29af1a3122713d3030d4d3876325865112fd386e096834c9aff40ec7e48197208d232601581e91191244e4898d7e9c2f042c0c74e15ad7256e26d2cda522d5384e06c80e520cd383e0d0819f1fb938064498330937f53cc10f455582e61552268c4c909a226fa6ffd16b20ae43cc006915e860f061418380349bfb611c5208395154537de88a81992145379623097969bb745ac1e391ea9bb31b8437986f1103d30560d18fe6955f4e1c60a4217842e2aba6e7d56d07262cf23c4c1e10f11371606b81509b8300fc01e91ba9b7f05b45a44b05960a45ac1e691ea9a2b468c0ca914099ff345467f46a1a02240bc3509024982b53cc60a4dbba17e438435090d48f3f04143cf4d2193ee48321b6cd2106d936de86f91a3032245026d2d0bf032244926d1d2a322d52d765ae819f03423f425aecff10346424a0a8c151001902e604980b8808b18cc0224739a2e21ce45ae4d9785f6641268ac1951a292d8e1bf839707262d8a6c8d5630e752a9e7ed8aa69b1f18b431e849a9b1b18b431e84a0943b58ec1848a1c9b1746540d090229b1315b42be4d8585f222f26c1c747076a281a6bec19922210c5e3799579062d35de44988bc9aeb22f419486f3050534a62c6857a9a4b013c02590ec9a470f249094d21a7da422c0c98fd894274adc50349ff942627fc7f0907e97fb0f3c5fe4d1583423faa67fcffb0336444267dc1732d9e156a4f2d68f13c9339685c8199223d33567fb819b2219334e13c82810c8d330e316863f051532e68d0819f21b9318631894ba979f18ac5e74c4998c2312484f4cb19b1e2c9264cc3d3153931860d0819f1fb131260d18ffa954f42840d18ffc8fab17d42f68d7c8e771a7439d414d8faa05324d9c747023216347dc49af8d3a26bc4d984c9154d1cee66196788e730f441e4920e893f19c424f46cf8e721b3c39d440986061022622c64b0dfa576cb0f4b3785a62cda234c469098130fe1d7953a85070a0cbac4c3db1d61a9a0a6c14d20ee054484a4c3b809e012c880418d8d3a06342648c6098735654bfd4c3180060a147518f7313563cfa5f7cbef045a08d48e24c2b8b2a5bc251bc633146d3056392832297eb012c5fa421781c2085a557caaf042d2ff61e690b48fab05543ea4aaf81ca2aba5fdc22d046a46c25fbc03d0b6a10dcb3a4bf5809a012481e4befa36a08bc912440f8b9a103a5f5c1bd0a752ef601d96e48043279c010414d82ae05540a690e8977301540424baf847e09141944b5da3c60f1c8f647d582b6053c83d40e780a2039c04242178faa085c8304b4988a2156a599c2d305a22cca59bc2d1166d2cb616982d116592cbe34a87e8960b0f3caa647b78f6e43024dbc69d17de26dc5fa4aaf81ae4142527d24d0b324942054c0a92e55204e16982d112591ede1e290c687df0a5414c9032823f198cc86400b82aa56bc08f87b70016204c1f7452f888614bc51cc1670ab528ce01f9458862f3c1c7948ed90c7e22f41bb8317033229d4505808707a51ebe3b9877c8f4718b431e849c82131294b8487af021102ae06f87870f2e1e9c3d1972b098a02aa516cff90336443a512c0a5063e1bda510ca21144a08cc11291d4944b28848e4822923d128861138235046247423e1c10b1f71103e28e92710f86103a50ed4cd0069286638786672ffe513a46ac30111a9285e27a8bbc942b13d44a24a1383423f2a508c7270a752836a6f991e941755b453a837d147d27fe0cc819b1f99003614b800c93fb419c25291fe800f10cc003485d8a862174c7f495b8e86094433d94ff31b9187e30f895a8cff19fc94f49f589f250f4c7f49f3931a2dea4f7c2d3165d1b4e48686d288f3193c433882908f2620435149ed814a16b439491dc8aa31f9498043eb82de03dc1f5420184f6079c1004099820a10e404c8e090aa1279e0ac815d02be42524f2c63d0c6a1302205c4a52e121ebc20541a780ae11140d349e381e6111cb994009889e002249bc4f50dfe24da4efc59b0a6e16724eec53f1c8e41624ecc69b32392756828915b052e45924e8c1cd019a165a4e6c5992271272e8bc92230b3248724e4c6772f3d271e230869309812716029805506912706434859c937b1794af449bb80aa08f404249b9a82615e24b6c96d1fea068c84b496d833e25b24dbcc2b098e2ff24d9c4cb098a2b224d7cb05155e131c56149ab84e616d44bf407380e65434692407380e633542648ccc934f449489c86a12285268e319862b1c1d26860bc9180932f05e44a24993ae3a5c7c0c748d38b6a10dc469498f908e0caa4c2c0a505f65dba4bfc98516ba0eb44bf498d91a21e34932498b899655724c3c1d5293d25fe4bf8b5d130b0dfc52749818e3a524a4bfc3012c760dd434f8a4f071e2d224bec0a5194125ee2bf884092f31324200497588fe029403f82412e3622f2184c30903020dd24b9c6ff19a525c6c46886c92db425c0d08fd492d342440d08fce8d57193c26586aa92cb2114a8d4963810252c2197c24304920cba4afd26720b1136617784d8928708744a149578962165a4aac72b0e524cca4a9c3dd07fd254612282410509253e079827b10ab5c3cbaa455182a6154442a807692970ddcadd86f3061223a24a4c45919f514de07187370e6614dca4a461f8c42187c658417f820a) (ReplayFast.packedGroup 6 0x1984613849319120e345c14311ac9e28a449f86eb0cde095c37281770fde526c39e8c0d184e5fb41d08ddf1ba232246f384f90f220d5c45587652892232c6f49325307624ca107cba717322e3c5c18b6d0cee1c745a341e38d6a037c2ef812399421cf405280c719ee0dec64440df8bbe048c06f81e30fdd037e2ef874502460c44330875b09263284372964f0b2e037c32f868d3166189c34095990dae070cb62943918920c4c1d382c91d0a083a313c6610eb61b5c0e1919b307e3a12188c6b50245083eb1d8ff5040e09cc8a541e38c664b9a091c5df2c9e048c0f1820f1a3e34446988d010a7e466ca1a8597079a0f0c66f9253243e48c4336805b0fdd083e4be81e30e160c446798c51041e3432188c1e30e161c741888ca10df2189c29f919b030e2d841c68c5a8c4f2d541c68c4e862313e438e873f2c9e28a433786f90fde25ac29f861f233615fc0c3884118b60c44313496b8e3a313c67e8ce911564034933887517b51c2e681897d18a61c2c1c68b588e17314c38e964f0cde1fbc68d8ce911564034933887517bd078e4be81e3208113661bd8c9483c7593c0f1866d0eba1fbc36e86f9014a136438583a519b6265c404c37b14f91c2e1d285c310a6212438e837f0eca233442d837b0e160e0e1c192728e17322c648904b0a4a10142f285e92ec6323226cccf1074a1c743b288cd10b613641bd8ca919461494a6285e9194913666438ce91bc1078e4b5897d03c50e0e868862683c70e94b2781e30b86219426c8c6b26222dfc1c18c8489b30e942e188650e3a13e4a068765119a202426c837d167d078e666870b03c525ae1d2964f14521bac33786f90fde1a740f185c310ca25ac988940d19b70dec642496b98d60e941bd8c6318de14fc4b541e399b6078c678c37b192d078e1d2871d0eca2334422837b190e078c6514cdb86f6319a635c37b18c913663a184d8901320246354ccd994620261c1897e8bfb19dc8c04123ac9e17f46668d111a02336c6958809014a5b1462f8d4302462a9266dcd011a62337c3fd858b19e133362fe98f30dd633346888d011a86317c38c8ce9115a210c2e28aa4999b1bac8204bff993e32f46418c730ff632522fecbff19b6333469588092bae0294b62811b1c523124bb495870bf933365ff8cdb199933b629f9246999b593c65086f9014a162c6664cdb99b634ac052837f1415336eb278ca10df202942c58e7f1d152ffeb278a290dd619bc37c87ef0b163a1c66689fb02362ffc0ea838f189e51ec62d4ccd999a338c6688d0719e634345bd92e331ad33366668c4f189a1ec46254ccd8e3a3a3c29f8ccd0f6233b40c3919a999b1c7466d8e8d19993a3e38e8cfd19c23a3682e8ce89d0f28a437c86eb1d0e575c1bd837f14fa1c741d2837f30e22a2429f818722fd3a1e2c586eb1d0e3a2e1bd8c65193632147398c769d0f28a437c86eb2c9e39fe1d2871d0eca23443c688cf1052162c1bd837f1cfe29dc54198d714f139fe38e8c6318ea32442628543030e1682739c5470acd1a063408ddd1c17150c29f8e0a830f0f341e181870e6d177e73986b52f5639cc35a8b630bbe1dfc6088e730e92162c27384650ce2468c73f83cf24160aa4ab545df9ce61ad42ef97bf0bbe5be26fec2d92fc5177e73986b50bbe2d8e5b18dfc8ff3139427180848f3f0204c5a45df9ce6177c35ac1890ff1177e33282671ce61d242af877d1cfe30440e181c90bbe191431c846508e256dc4a791a32282441467f902d03b21e7a2efcc11098639fc0e183a10cca203c2ef86730d6a557c1e7920a91a708bc4694e85878648c48f885990d8248b2740c255006939fe8d183c3246d39f61e692229cf339e41e083bf22c139e68b683cb22c539de0fc847e81bf037c2cb4e739c962c249908e7281bf1d2c12b866501be252c0e1949a9ceb503443285c29ce75eac725c77d2346494c1e18599246e493c4ab8597248a070c0e481cb0946441428e8e4a8d6f1ac435b4e718c6218e43644e2da93a2dea317c62f2b7a281a691d0cb2262065c80d43ef87de0a5414c8fc487df38b47e3429787de42c414b90368bfb17f469191749cdb198c3228263146e128427287f68c3f13d430f47ff8f061ffa735c68b2fc939960b9936a8d6f1adc3234d238bfa348c8f349df88a21134363496f800610dc2158fa492d713d438a857f115615dc37f85c312761e344b7896b13bd398e3958f909cc3086c01a42dd85ba0b7c04245038cc6140a72cc4f527c64f9a72bd267250539562bf88689ca70e941d38be6932f13d44cb4e4f874e0e8c552494d929a0d22726d6fb0399392e83a9105228241ac8d142b38c1e5c649bc855c85530aa41598646938f16ac2d6869d0e7639ba320d1d7052a0a6482f440b885a102a317c62f0c82127220ec41d138d354e39e80c71aa522762c3857886b722741ad87be944308bc11a8a21066646a2724c1052d651ed6472834c81bf1bcc3da400781be001a183c181060d38ae11c931880430554010409b813638aa70ac0ef1c2930fe3928c3e97f708c45fd49338b5a24ca579c46315e511ee327847a9c8719eca6540658dfa01921cfc0db073d196633a865891b31d2446c4e3d81ee13b26edc13b1bb647ca718c6e525dd05fe046817e9c5b0a5c802487790ee16e2715c2b52579244e1db964a8fab1f544894b3185a2)))) (q (q (ReplayFast.packedGroup 6 0xe3c2b9839326422d0a2b9c183071e1c742b98ca709f215fc434963f0a7e323a2b9c183071e1b8c2b98881269e17f2440c1d5179a0e9c4b2457383060e3c2b986e28d4f19b436945738762416446788670cee5f04aa781770bfa2d14169865130a21a9c63384c90cda1b4c63c418d85a6194461e4183831a38fc0c686e30312060c1d6954f2f821e0460b8b910aa70b8c4b34183831a1b8c0c18677031207544af955f074255542a9954f1661154e2cf886f10ce614461e865116d10636371818d0aa6331c0ea88808aa71b8c0c681d50aa615cc639864f0996260c1d88bd70cf60b4461e4983831a06242c59555169e320a2a9c6e3031a07542b985c5031207546af864f0996167c437886731ba303c1d8858b2aaa36842a98b8a8ae7060c371418d83aa262c63185730b16063463e4573930606242ba8465191e15cc1d0949e98c707542e2858b030635646cd89f30d51262e0ea905911a21e341c781831316167429f8c629c7f0e3c64f46e38dc60e3c705c37f18a132f63c09296990f13242cf886b10d24c9472b496392c65e2a4afc58b1ac91b8e4af86e303aa317e1c78c5f192a189cbba8cac92bf1b8c1c78c6c8dc71e040ea895f0dc60e3c6638c950c4e31cc26585a310da2114a17929719791b8e2ba941b08ca1b8c70582e72ec2467a4afc78103aa321c1c7895e990f15d4a0d84652a3a1b8c1739761233e48dc29f83a519b5022e38f808a987b30f42cf48818b8a381a28bc6f509e2101c38f884f1102145a636c1d50e3a0dfc6298c4f09f214fc4e0c57f13812596a4f8c8692bf259429f949f0b3a0e94434895f18b12596647898b18c517162e2853f12c9262e4c59058969f07540c68cc7169e154c639418da81223443c6859f24ca06346364d659aca35242658da69acb13246b24c378ff630dc4bf4e2989925ef270bc4c913b91416b6281330a0a4a12681c53f1a05186e264885c8967149425988ad0c36631a6f7c5e5080a635454e4de9819a63226f0d3770386556243bc64b10ed35ee01689c5031e05143da449ba8ca126c23392c100fa1fda693d817032a06847f14cd786a60d34b6787d2988b0b245c840418082067c5fe4967874e259a60fc71f0e323a22609c7291c7e5c4420c8e6096db0c045b64c0d8cee4c548c044eb89d6594a602c0292ff92eae016960a971f4f9c43288d116f52e0e2fa8c44965f0b5c4ff487faa5621fa4a1c729165e250a5b6d25d1af6544a59ac3a52e711d3e0df847188e2349c39e80c7310a2e0a28bc5170e9d201e3388283093911c60df84711819154e66b95eb261111c669384710aa660646138dd11bbe3014342934f2301154e2a98471014a34ac6938471031260b460f83971755154e2388de91a4e0bec6f098192642201c59a8b8f1ac6154c6094b35900e13e459a817706ea0e843b288cb264a502c1c98b6c966b46043428393166937860c4982d1bc137a638a873c88df24340e283b108de4d326f0cc27170520ee48681c507623084b1d82130fc911be41d846e9af704dcaad4619921a097430c4a09b01e0d4a369c4610da511c650493211a4d11be238846f1af50ade15b88729af7084c01a4d2786fe349a5c1c393170534c620289d89a4f309c67b4d1f817a1fdc4b58499092e198c04b849a9a370be41a94c6b84ba58025fdc8e904320bd23e6c4830d6d0fbe1f78195033242821f7d08d033e444a14bc7cd1e6906465fe819118d5067614b819d07dd223eb25888e94432fec51091b7045647a22a3cd950a8e36a2688c03b295a11b2683c2452fdd28861198a208f47000c1f387a28ae721cc2b94d039b3a150c6ca4cf1938a0d343da86f507c933a637983fd066133366548543192d32366468ccc99bf020403c84ec99b733f42a18cf2999b353c2a38d66990b32142a3853f1935321664285431921306660c917f077e45ca4a8c951050a0c841b149cd939a4452305c60b0c120212223c44728fd18c631886390d8d32de26e868d2e525a12652c15302b241f2266c4cd23ca45fc1e891ee925f03e435f892e99472f3cbc84c938c6618ec3634c8d8a8614fc6ad4c8b992614fc64e42ab8e9215ac2c582ab0c8d32261e783c323e531ae1e783cd223530661e183cd242102a604480a8975b024c70b4ba783f2003a5a3c53f15d9265e4cb8adc930b054c4c24a4f847e09fc69392c305ca079cbda4a138a8e265e2a18ad092d703cc4b585be930b057c8744151807e00f48a640e181c2459c829917321de05448ae48d991b241c24b5d48906a124fe5e78a1291b341b42cc905490fb13e422d96348f97468c0d0902c8e17468c0cf90de8df319b4c6746dd8dba5daa25cc4b91b991ad607991ca8cbf01f4c6f4627992a14fc64f45ff814a47722efca4f234109c6138900b04e646b2138c27104da400a070c5df01c2035483145dfa2ce035c82944fd89fa151c29f8c1889fb302c2a18c0286271f2cb2243118d1e2362135c7b11595083e323970f0539078e38a97a681bf078c06f86e10de618b43ae863f2f5624241bb41e381be1b84316875d1c96037c43e936e8247137c270971e81bf177c06f81e302460c4418987ef0cda083cb278e411cd237bc72e8d7b175a0fb4313898502ee608c27e8863105209ac2ff4627975a0e3465b420f82460c4c3f7866d0622083c6508c27014a0e3464443138622) (q (ReplayFast.packedGroup 6 0x1a3cb2492f706f200b4c90989107fd120e331849119261b1c34786890efa12542c3944f06665c8c03d821f06f264820a6c14d09064a4c4ff4483829a010c46481832c32015433187450ea227fcaab8133026a00c4014850100fe579434786c700ba23ea0a6c491030612542c388c90cc61b1c2bd8043289e0cccbc381908087060c0a481832c32232433180430d1e1b1c24194e910761e7a021c14d1192139402195a1060f06dc1a44043829a12440c185871102070c46484e3091a140c184877d0ea2513c4a5852b0c46149ca60855d07ca010c03583070f3d252e3a288c90d62198c0c1805d13ad2206464814d09c612440c198390a0627fc0999557006214044ed414d829a06dc51183488c6f0c243be414d9192060c0a68ca303230de43cf414d829a070c0c185871192198c3638c930af61d44440837903210b560cf90bb0b3242e20c8c0930306161c31a863730d600b401288fa829b2324281814d039a5bc44ff8133180a04d20a6c1830b0e232433186c70c6a18dc0a689ff0af61d44682414d83060de40a640418322259c020894a829b060c46486630d8e161c24a857b0c6e18d43a88d051212513c3cf81cb042e099c0c18587119260e434e830907de279c119843b029a0d541c7837f186a313c6298a1718b505365fa814d12ce01061e5804105a927ce3448810857b0aec15e96fa92ef16640ca912083a325dc0e880e093cf252c0cf81952101276e210834a93af1cac1bc8a069393198c318849c860f0c1c41e4223a28a45541119146931b067c864498b966e1aa2440c6f50a0222024c4cc492d8a33fa3ccc73d018e275c4ed87988f2b04cc09a8031005e00a4040807f00f202dc3fb964f145208143ca498587b25e623cad4032ad1055e0ab8795249210dc91c494b9296441a4b2c965232610d48c34965887210cc8c4415788722592010c02113ce055a4bbc15d130925c6897819b202d259e01d803f17fa42620abd17302ae056c84e4965886610ec91e4795886a10f491d459f8f2a259c4b284c90b3e21ac434932524ce25c49f38c87192925c6656931d1951259666386a912ca323a3dbcce50f6e066460a49678f2a320c63f8c7512cb2724a3d40ed81da4a9a4afd0e5208644a488f8dc5222d252e0cc9092921b33540ca81a11fcd232618487808c5f079446441f5805a108422092d30c5e07d43d14909921206540cf9086921344340cc909a88d70e3c23547958f2a1cf2478c75d18921b94440c09306e6063a3ccc4390f311e7e1bf8dce8c3358ecc904551888213b2184c5930307060c2c6830888030b9c8cf430988e20c240c19841030616540ea879f0c320c241c783bb29e622048c283a308024ddc2a882e32a4122065e98bcb179a25e45e3479f8306288cb2a8309036206dc55746198e9e186418481d50af6468a30cc38f0612060c0d581b72a6a11aa184c74f071e060c2c6859506121ddc1c9837f080262142a8cb4b16862d044bc8b44880331646288c4d12f2314a184c1830b2a16343a7838f06120e5c64e8cab18e21004640430983061dcc3b7838f07260e5c2358989169a0c24b1d85512aa9074e07881d30931154648485508b8b0a6427e412dab0e4a4c0b5812d19ad010e3388042801b45fc8b190eb209e4564652800c873b1e7cbc541838306186466581830c3217141ce8e368f231a3c65a45c5873a18640c1874f03aa171470646198c320e3c0c18397193918661cb871d03061d3c1c78619195613e42bf8869191658fa30cc5b7071e060c235c37f072e31720c1c4710e8a07540c1846b027a18641c78c9f0f2232b4664947710da21ac422884f264a412ca06888731fe1014639845519061374bc0986104ae5becb168c952afe28c23c8c5b70c311b8e0348d4c8c4f065c86b4401898a100230cc46b03aa317c235838f0c3233242c58c9f192a13cc38c8c7319062ffc4b88be48c3311ac0ea8c5f071e257a237cd430746311a235c1830cc207543a2838f08d6186423786e30c4e25dc64b8c651796116434283a72abe170c262886518ee15941c981771686095c4a546278dc60e3c30c818308d611bc0ea871d2642189c43a88cb07264c945a2940d167d189e38e8bcd0c4e2f52371c38f0c32060c23583b111021b8c1c98b428dc711ac0c186610c320e3c23781d50e8a1b8c38e87911316189e27c8e5528ed11be33081d508de162c3138c65193627cc63b462783aa262c3138543074e38b45e34619871e060c0ea861911e22f2c64d8685190a51ba478c1d50e3a32142ce886d10d2499c9b8887517922f546758bd08f2333346548e2d18f11866235838f030607544868c210c320ec43538455042623c40bb87911936325c63b868314191e464b2854328ee38b4434879118f125966548d0918fd11ae1c7846b1c16259c0ea86278e3a1d94468878d293e51dc648446b871e11ac6368e0a88d7060c4b2838f03aa11ac6328c9b13e6162c63b446b83aa1d141c9837f167a312c04395070c4e11ac626498b98de189c63f498385ce037a4b3c3a7074a2f124b2c38f1c160e3c636895f83aa15d4bb98c8505ce466a440c68f0cc237f2371c3b1121a4d34109825d038a2fea237c18908dd189e4c69408814f323405395988ae701b403583631389060e0ea8573071e060c65686e3192a189c9a79908896f132c25b45738dc6) (ReplayFast.packedGroup 6 0x5ca8242ad83060de43cf83d1002e125c0a6866f03060de43958587002e03c413e92972a0a1d6c3728579008e4bbc9d784951c561a2435782ad005e04cc1ef837f079a0e3c1f79153231a16d462b4497892e5a8488a4497832a06847f644898d961b2422286890841120e39587b488e72edc1b94409980202421f2c25729110f7e8bc819f21890f4600b8b0486e35e24199436d833e066488a43339c1e3ffc0d190a2862f40940cd91388613065484742a1a82622743ac422fa1be06648a040d981b2480a0abc5990a1244fa0a3c6850541042632091f323a60a6c83340d9a3fe419c8fd81092249035e31993dc813b44148ef92272416371483a40478e8a021c010c0f101ad005e00b8047004206ac62496c50043011c00b809d0042060c1b68dc9062d027602380170042214467f4047830616442c388c900421ae4359809d048a036402387450ea25b3c96f872b06f2050c4eb802d08421bc45f540d9804202746e480172cee27fa04ec1830b0e232401086b90d6615ec3a28751013a06f46b989d6813b060c46480210b0e15ec3a88745002e036435c86c10d6602744ff80f503625954371814705c215e43d1872b25de0d241538408828f060c01088c9002e1af42c3809d13fe59540d881b501b2129c2bc97670e564bbc191814706062314bb1412d825a066c0d19082825b3f4c0cc8fe4813b008442892930306232401085870af61d1400b80d90b221ae435981cd129a129c99c809c802f03640c185910b0e232401086b90d7a1b0435983090a3603c409a812d048a0524ad081cd2f1a472c956826704f24e5413e8475066632e43be8745010e23c49b592df092e03f40c0814b02ae4d9461788d900920dc4117801686e342ac0cf9150866715ec3a2808703a504b60c1812d062f18dc06c83091c62328209ac5192de104b60c1859111920084359813515624d840d896190e8a04b40e985af0b5a1bc437383e4826b060c2c388c900421acc2bd8745025a074c04383db2f1a0c5a096c74501e2607404388a481b300840db81c301b204b44ff816b26d504b606c81c3036e04b4b3b8d7c825b0edc01080d901e211cc46486b90d66011c3a2808701ad03660e181b701b233fc01081b701b207246b981830e56070cb0c87450ea2620c4ff40d9804207246b9818306f2072c0e181b70b22161c46486b90d7a1b04359851b01e204b40a6874506265c3c8f08d7d04ce09f4669837108ea04d4aab8133029603f40ab81030bbe23645f78049002f005c06a80d92329005e19987930b4a1f643f190f7002e43fa199c03f007a46fa0a6c18306f211aa096c0f12c321d1406bc1d323c100860c18587004102462eb8db8804302440db8a23004223240c192ef0dca18dc330875c8123008431b80910382070c4c488c90ae6060c1bc9921005a1cac0a480210612146cc358bad012603f42808d7b09aa561cb67823b06c64b7cb2791cb029a052c5f5965f07fe4d6423a8cb926ca30bc096823303aa035a096d06523f248148d79169009203541178bf68123232431b81830b220524010830907a2073467f85730e8a1cacb9396fb01225bc404382530d1e0af410c94e90666646c24b83df0fca33c40968146866719843a2833287a3072c46486370cc21d140c185910292008428d964f0eba26246be9677026a04ccaab83db0dc21e540a586b10d76278c4a78a2107a244b40ca917487a303f424183d101af4154878918b2336054406b84350b49120e891819522d10f96210853a87b704d409980792e890dc624483da833b067482443338d620c1e0798854840344b40cd901483231ac44b5414da72a52249c941438b5a1a244eb40218306161c0104041828601047f94021804215e20a1c19503423f92021d655156203bc44888a48043232402186bb02861e8c01086ad0cc60c240c1877d0e8a161c3a889d68287008446480430612060c35686630e560de43be87450b0e1d445038143010e5da20a1c4950cc601f403d806911221264100872706e2281a010c1830292008455888c90306010c0a196192e961d443a286cd0dc61aec3568663029a1cac3d18591036e0d3437a84090a762614022414d8d9a0c1a0a1c04300422ac4b2a86e30306232435686632b0a0fd424a96f32c32050c3a2875111225c3c24c973704aa08044118a11028e2312010c8c900861aec01087a3030658643a287511a0a27fa020c19b221100864648043030600840a4849509161ab433196190e8a1d4402094e9076e3932020c72b00aa34ec323970f310607a40a38db9104600d42eb83e48043060c0a488c900420edc15e40219192198c02186ad008e1d140c18751029a5c3c39585912de200843f485e30836239429a40218306232433180430d5a011c0c88bf50d761d443958745029a620c484970f0916191c24a869d040201ec110824929821fdc1338021042e01044b28433032a067c84242018402142c30941918e56277cb67844527621bd429d414dad7e42ba023d6190305010e0a68ab12caa010c46481830666120c24681832c325954a2780470321120e33186c713921a3c344821f00660794b0c92f707fd0cceb2a866301de1244363868f0d1218bc10f414d83060c244648043029a120c3be84e5091a513c199828503210dc61b8882089cb161c331863119261b1c4e48ca31266))) (q (ReplayFast.packedGroup 6 0x5c05281430cc61d7406896f12df6541c129877d0c71034600b800d014a050c331875d01a207320a1c00d1afa005400b80a52e4e02ec0e68a2901a1040e012806b025d03463d78d14813703c40e988a480831ac407984911149003600a801700821d2c17d81c1038606242399819306658ec31983e5301a5e3403c80d123b21a7cb8c8713308a603c0a18471001a07541e083932b32459a006c157131a0032020c015002e02940e181c100825e242b68bad30d6648401680cb0b925d0c2bc87450cc2122c02381430b2e1d64bc04041802e029402091d9175a5c84035858701bd0106650877d0e1500560818cff002e029400a8d29005f1984b09401582061b5c0818017014a125c3be8cff002a1b0448687450d721af435989ff05f263941a78439005e010404d835502d600141a0812f0e5603f42cb81cd13a211c425184bd08de16648bd81932306103c8ac404185560732017c2f9014a0cf4195823f005e15ac2bc8461076e165c395831b0a6a1e52017c64704fe0aa40f38265306a389200ac0150206005c014c2fb306d00560818cff002e005401497cd0d6d00a608189ff008200540fe816b12a2125c3be874519fe15e4002812f0e560d0401780290b2e38e4132978083fb005c24b877d0e8a026e96586e92992003c1a489ed03ca08dc4e8821e802b040c04d810313fe125c3be8745067a005c0528103092e1df43308745008227fc17c800f076e0054395831b0a6a4b3c512897500aa079410f84ff2a02215c10140158206005c67f84970efa1d1400785970af258b428191cd13da0052020c04102061b3467f409b8ee6125a020c10319fe15ac4ff8017092e1df4330804103fa04bc0b58749001e0d240e681e5013507f60818017014a33fc3a489ff05fe63941a7812b005e010424b877d0cc215ac1f481cd013625440abc47102470e4cacc409b822e0d24253868f013501060818cff002e02942b48749066a040c02083cb1a4d040e0e1852702065f34ba141038386149c00b81030246055ca4597dd306a47620abc10b002e055c0fe8663021615b48ec9743306a1d143478fb883fb362433081fc82af15b408586650af61d140ab97c6853b029436095052e8507f62b68d89055a1d140abc6b31f71048e00b81c30a4e15b408181c10c32055c60d81228343646c07d87d130c1055e2b681c10c32188c9c981239cb6045e965800f06921ca47de41038a4e15b40e180170382045c199877d0d821af43a286610d6602845d7861905f2050c19885970206522c966818118d6535c322806930c2304c999410385f20cc46c28aa7175e25b430c80a5140e0d04394812329ae2554c308645058a040c1bf83931655048e4b682d903fe040c1bf8a9d17d217a45f141038246040c14d903103463f0a091c19f034225a414d8fc0822f045c5ae8017014a0ccc3be86610e8a070c29381c112da15b430c82f91b0a050c198835f06c2165c101868d02464b3460d864503fa0d040ab829d323603ec5869860853b138426f8085072624b20fec59f0b821922091c68d0142281c1a082bb053a191c257863101f61fa208bc1c30a4e07042b68017014a60cc3328c610d2e2f3c14281fd04b200b408b8643031e22f449f86430c320d840a1859702461d62293c017014a149c62481c31cb61d52293cca10a4d20862e689f08137026c323481f9c12336a408c73d140617a450247e9b242264c304820285bb310c69f897e82c31b8c0da881e81470584487805300060f9c31e863f0c5a0b743f4849d1b12071c05147e989c6071c6c497648f871f0c08882d7052d14b631a862d0a591f0e16b85188bc71e0c79c85e31cdd1ed6037806d112111be23783a7074a2f7c5ed8a1717d111be2378e09181e0e8c6804795aec620423acd86107be5cf464947558e4a4b2a39bc3e90af11c9e91785992469050e05282f913ae050c395868f0b3d054601f803d1b8205442cc91bc8d87013c0258c3b1a4a166488146278d8611c2311c63b0c8618cc2b687c28a5b14b431145479a06151a2e2cd7f1a4660942e290270c4e44ea366c0170ad20e1231cc639060e39c2361d29118211ade1c286b58ad215ea08bc6ef022e3ee2357c2d7039918de84e8195211118be36497e50cc65faa1a8c74b301a1ad412b8350832743ac7ef819321c5188e4ef8a388bc7075436145d7add6370a2cfca090699149e3be87ca8a3359bc79a450b8692590c10f44af895e1ada284c9cd227d14163be830886db15d4282430986da0c248514501b1421d52272c4912cc510ae21584351f411356b20821e89131b2436586890c250f7e64985d530c10d3e51681a1032a3fa218dc72b069d0ab62bc875a84774aec210419d923a28720c1c7152bee1cda0abc299052a0672081c96903463fba00bc18306f2005c3cf4047823261aa00bc017055a040c95681ab06660ab408192ad002e060c2c981ab03860de4ac381bd0e5615cc2c3802d0126239466b81732d9e1644c9088230696108423584d5047616b43a288fb2cba472c2ec86710eb65e2402384891912167c8a9831b2145040e0818a230559040e0c182ad28960de41ef8587002e27fc6be85790922242408181571bed0f7eb3b82ac87a3020430942ad83060de43cf8183002e053415681b725de1b94a8242ad83060de4156879f0306070c97786e5029a) (q (ReplayFast.packedGroup 6 0x15ec2c687791dde3c7c0cc840e840f5e1436342058de616ac2d88335040d07f60f3823d0c6a1bcc2d5862d0b6210e40fe88bd0f06277c363846f040e081466195a7092213942c1857c83fb079c11e86350c5a05cc22889df08de07f4b5e82411aa111be31686350d8e18fc2d5828708a709bc21944518f0610e2136c63f0de618b41988287002e59ec7b98f4f2ae209b451f44398c6a18b4214c6c50bc6103e31a862d0d8a5b4a11ec1e708a2224411e85ad0b5618342969713215d0d1e1e183cf1ecd079e37985ab0b6210a40f3840f010e0d1cad080ef01c306ac07041e788521bcc2d585b1081e021c0f38347917a005c10387e114f62a245418e090c3a3ec20f3c6f3081e021c21481fd0662005c1a386350b5618b40f386c701a210ce61883cf01f9079e31f87812f66079a214c42908572ac4b2a88908853103c19ec087067a0482207c3ef068f18b431a83470c5a1b843ab97430c6a16ac2d6860d0d92034415e835087df25742bd43478d8a0d1a1a8c5ad0b5617cc30640938126364c79f434780060f9c6f182dd1cdd0cf637985ab0b62211c19896be85bb16ac2d68df105b90cd60fe88bc86370e94550400780063eac0038eb2862b5bf409043079e723ed47a88f6300b205742e842ff9e72065478f42dd8b5616b46f942cf8de60cac00183e70b563e0c7db8f4d19820c549d28cba857b1b9c37682bc851318fc2d5862d051234744bf42bd836a06c46ec42b98b5616b45418a85151659cc6968a86856b08b45de42ab851a0aa600185ab1f7e3ad44d58f508543310c587415b82aa056c77042958c7e18b4144800307ce16ac16e40e78de601fc073427f80060f9c31e862d0fe1089e19592931ae5089611382251ec909ee7918c33178625fa13cc2450d825fea11bd665135608da07ec28d000616ac07e42379e9616647a4422b8696165a0e8c059000600fc1f387fd03a21e4c97587b31b023a5cad78e9a844715b400183e70c7a18b4ba18579010e1e8cae79768819f000c1f3863d0b5618b42d8800b2aea0ff424e80ce801718fc379837702c2000c1f385ab0b5a0cc450580870b023264b81847518660164b6f96652afa17ac30e800a842f000c30190b31e2d083eac98e9c83fb000c1f3862d0b620904a6b41e78c7e1bcc3168331050e282a072c0591e62039479341d18856000a0c9c3cd1f05032e69780ca82c3000c21984351f4d054637386ed00aa174c19f8dd8824f049c8cb4143ae4e279209ac6f30b5616c4043898e81fb3c8c74e89ab1e6d039e121832b255d038637386f10de61bb437081b102c103463ee808704dd032e79981531de502d6abc8f0703323b6204dc0870179024e11582251e79011eae58cee808301bc03484ee801b07241ba4001802e0294006802f000206f42c682d70af635f2006c001037a010400082d7001a00040de8d7d008e124424585050aea05240e38017014a165cc308d85239e0514a924047800206f400b80a51afa36148e780158ad215e2006c001037a2cba000c0150002003400b80a5005e1a2c3a3858d0b2a164c23880470cc65c3c0499645013604d413c8d7d16d60c1c2898dbf1821024e00a8001002e0294017800d0b1a164c02386630e8e15ec6be8103012630acb7d94872a0e094ca0184850c7218c43f2876b0b79024e5b58d14808f1a2c3a39727114a15f45b580f30c4d003600b80a5005e1a2c3a38093001a0d44b15876b0ee60464384948b259a58ecb0e858d2ed218cc3228069006a0f74c95400d81261a2c3a380a50b1a2eb4c35804701961dac2e4862f301a4acc4a74001801a1b5c006800100831d143be8f3b032a3c82000c015002e029405a8001013618ac35987572c3200340008015016a026c3468135039a005c34785970ad203c405282f9066a0cac13e95d08003005c05a800d0002586405282a10b22161c07080150082124424a848b05f21cac1b0835f259214d4689800508fe13c406883b72a0e3932068c9090cc65bc40a181cd0ce61a2435683a107de2c2c229805b01ce03441c9837f16c22d54a3d8b6481cf02cc042837f136226444cd89a90e2a542202dc73d018e1f6a000c2e701c202d400a80410916003400b80a500b60734b7d800105720af2000c01701c20d7c1b08015001a029405a804109220b9c238805b039a039c21486632df6521c13382f906aa125423a869d06165bc425f84bd0946162c281827b0d86181c6dc833102a204bc07e81d50446000423784fd22c643ac8be82cf02a64e72000d19322ce45fc8c7915d2312453c07283d7052a00043c4405b866a0cf42b4830900b6165a070c0b5002a010424884950916005c070866305f21cac731831b001e25d44f9814281c3010405a800d002a038434783b703a2619a070c017001e005400680b5008211c41738491092a122c33181430d1a165cb78857501c207320a1c807041d038600b877d0d6a050c1a385fe808302d40068015002e0294b9385810af2073433085690b0e162c3ab82e708e2010419a81cd076e17fc1a3819301c2151c27e8c8d098a27520e8c1cd056a12620c9c19512be16644bb912b208a44646e290e68287085c0e88509032a37fa068c19f0b3218da05ac00d002a005c6be81031306164406880f1026a07340a181f1016a60d20a1c27d067a003a068c00d1afa040c4c18591002a) (ReplayFast.packedGroup 6 0xb743608f710466019c405880507e6031428d854f0bd21032062c013000e16b42d5805b2d3a3ebc0758dd3176a150c3e18adc816b001c2d685ab00b65a7479a8faf01d63e8c027815d00b2000c01f80930faa14347048eeb11a63d34b7e81928027004c0038fb68027001c00183e70026026e6c7806380c63eea009c01300c6002a009c0072d3a354c0b085ad0b56000c2d78f351f5e3ea402c815d08ee3ac404d80132e7a11149ac851b14365c4c7af82250f31026e6cf809a8027001c39e80c71e6a3ebc0ae80590dce1bc405a8dd10a761f0c00940b58e7a031c0038ded000616ac6f384771d621bf45da811126de505c6ef40a3818a1ed402b805500a6001c2d68fb71ebe3e8c5da8820812716ac2d68d568103001c14b91cb0a31011e2d685ab0c1a001c0018faf1f6e3bac28682dc80173eec003c00b000e01a4ad093aa8017001c035806f0aba002c043800700d2008c3fb80470101002e04980070046002c09480468127001c2d585ad124a2484488891501021beca4687170bd214f4b174047800e01ac034806d00de18fc379804708e6006a040c0c50f6a015c02985ab0b5a24144908911122a17a4157400b87de002a00dc56d1325002e00387b500de0c640058cbf01ba10e2005c7b500ae014c2d585ad018a5a244f58811055d001e00d81630102006c379862d0dc2002c0498007010e1d5c1fe826f0d8209e4195967b1e9e38840b28eb2800f024c00d800b000e06e404080b501960ff40dc80cb0b5616c4aba81ad138e3e1c35480a31ae5032e16380cb0d82033a05ac0930102002c075896f0036001c0dc96fd035a03440b596fd051a000c1f385ab138e02d415040938016006c37985ab0b62005c049832b2aea0ff40238087053a178a049c00b003618b43708093010e09e43ab40938016006c0d680072dfa002c040809301a309bc1544093800e5bf4146965705fd002e003801b0de6024c04383fd044e18b437080930eae006c04383fd0016001c04080030b560d540b5824531fa03f40688777027a0384b9080e50b5616b439e8b011606397c37e867d03c503863d180e1113a0b9a070c63f0de60ddc07e80030b560384072c237041d0386526837d153103461fe967b2fde0b8c7a78eb31da20a44139842e819f1bcc195967b1c420ae2049c08100160c6400381e700361ebc3be82d70de61b9c1a985d316d5002e003801b0de6005c005808707fa0cac0b598fd008e088c00d400b802e001c00d86e70c7e1bcc2d585ad0b62079c023957501e20cac0b582ff0bc61ebc16b835324b207c2003c081003618b437080dd000e002c043875707fa33a413782790d821f84b3d8a3f1e9e09cc759400b800e006c0d680070036020437980d1001622f419693390551002e00d80dd000e034407580810016049c2c0974308ea05447b182ab07fa099c79c81d104523efa005c0f90125001e00d80dd0102000c1f385ab0b5a033c04383fd19d2002c3d180fd01c21f840ad8a8115122a0c5428a770bd227a4b5d8d45045a001a070c2452b0e0b8493d8a0a8017021c67483fd01ba000c1f385ab0b5a5e340df800b0fc235cc5448a83150a391461985e92cc9002e732800a819f006c04085ab0b62033caba827e819f000c1f388b701ba1bcc2d585ad0662033c3f088eb15022a2c5448a83150a30cc2f4847d00b2056c7768f4f056a3e12067c0dd1cca3154ba180ce81bb1bcc2d585b1002e175caba83308197000c1f385ab1f0e310c5884093889a2222040c01b1436020496885ad0b56006c106862d0dc21d5c50d808103b617c4306863f0de65a2404981e706ee2ddc31f86f306ee18b437087572d12058462a80cb008e2e92065c6f30b5616c4aba832b016b16ac2d8957505b236c4133936b06160c1a049d743016a06fa00dc0e10dce032c0b4823d0c5a18d404986c701c2032c0b4814d0dc21d5cb4f965503ba2ac41fa81ab01d2006c43c40cb829a03840498087019609bc09085ab2dfa10ca065c0e1029a024c31686e10eae18b431a86c72d3e0c541a381fc812716ac2d6821701c205340fb862d0dc21d5c03185ad0b56183401780932e4215b406e80cb026a039c1e892ae819703ec2d685ab0c1a18d431e86f102d609240d381a10455024e070814d03ee1b842d685ab010e16c4423800307ce18fc3798377008e282c09a95ad01c205340fb80470c5a1b843ab80630b5a16ac04385b1108e5c4c2228093037e0d1cb7a8e0281271ff40b0804701ca000c01f86e70de20cec19c80cb0a76024c3c987a1040a1d3a0fbc0870b5616b41ed813502d65c4c03e81f0829b0384373814d02d207dc11ec0f70362568412141f783ee08f431a862d0d8e1e0a0fbc0e1029a06cc11e80e1029a07dcb0c82e683ef18b431a86c503ee1aa47c396fd07ea0a52121c1b71c3508f6215814c842f59545588612840b083c6c3821683cf595c0f341fd8c7e18b4143800307ce16ac13d41e78f4636220a6c14d01c21ebc09086f30c7e0dcc31696fd050e2d8a0a6c6350c5a0d4421440e183ce0534ac280e0829b053431680870c6a16ac0fe833d0d8e081422941fd8b5616b4306820504d905360f381fd0c6a18b411e89df2742053436385910356139415e414d8c7e1bcc2d5862d0b5a2244b89832f04861f840a68287066b0e1c545423d83fa16ac2d6860d0356))))) (q (q (q (ReplayFast.packedGroup 6 0x4b41428bcf0f6e07e4a768349063e1352097c6e32caa2ac40b796f30f020c5a096c26d2de5048e6e492d12b2203d40b4869b065222f40ff86ef1142074205bc7812f8d0276aa38043002a005c0db81ab299e258c3c0831700e61644ace812304e5010e00a8017036e06ac0d881b50b1a010c2bc94cf0eaa027418e80e50dd22d8cb2792c306a502763a394cf16c65ee43b5809785f20542039c37f00e5010e3a386e32caa2ac402180ef016e5bccad0809702d235d43b78579045d010e0218285179e53b43a39655014a15e40968169064203ac09786e90ed6579404e412db04a0f0451340439b924b440b483292db204b42bc8198802b005c00081b7035606d40d88031014e00543a3858d2f9a1a2c2c985950afa11c41ce804305be37249688159040205a40ccc3bf144d010eace97cd0afa1a2c3a38791014a39acbc8876b008603ac2e24015acaa2ac43c8866502ae521c08b816f2b425bcc07b828b050a328c06b864303fe5c4c3be89ed002a1baa0abcdc90485029e37180008063000411e8dc902de08ecaa38017036e06aca6781b50d3a02945b18745005e19846508ab12b4203dc00184710af2162c2b489ed084a029c19080310806048c1388157033644dc8999045276a44d20abc4710246055c1e0900a814f11c4053819902af055c80c419984f206641e08fd084f30f047f14031864204bc01883fa84e744fc0cd902a847b000411d8017047a090e4288d84814f066c0d180a7211108f61218471000206dc0d59547047a09cc0cd83bf07964022139c3bf0796447211ed547025a08f40b481dd04e644ac0538fe484e7066c1e0900684db05a46c24243802e00040db81b1299108f6809819b224d08eec858000846f1c7498584f918d108ce33c888a83070d5c0c1422d81262bc438c8b2684570964740422795fe2b3c58e8af1044b101c4fa422389e2582210bcb331849083e16889ee840f2d5cbe38c50840b53dc02342038e1e1ca432441fd86e20c220fbc15b002d07c61bc8a908007000c39b41e780061f32000c0030001074e00181d28043000c0104191800606420f1c0031a3d076e001880683a3000c52741bf80060c4a0ddc0031ced06e60018cd2835b000c4b541a7800617fa0d0c003316506760018d828327000c14141678006281a0b2c0031365058e001897482c3000c3dc415b80060fa20acc00311490546001847e829b000c474414b80064cd20a1c003269904f600189fa8143000c05041358006209a093c0032b8504860019506800b000c002411980065e02089c0030e110446001970e81ff000c08c40fd80065c6a07dc0030a6503c600181128023000c00840eb80065712073c0032b2d0396001838481c3000c24c40dd80064b3a069c00325a903460018646819f000c37b40cb8c9a6132063d58b0d7a5732062c8ab0a6d02ee3b093710e3a2ba205ac3a5152d02b658c8923159502aeb1d819c815319d42e740a38176125a04dd30530e5024e38a8db2810f1c1453d408185026072033d8711525018e4e2848280c332dc365405d84ae39b202dc6bf10fd016606980a8809f052473140478f3e282a003c67b000d00fe2ba86f8803b4bfc69a935480270124055400b89a61342003c3a325b9000e0098003000e18d4316803f1f6e002c9b0820700264d843c180130b5616c404396552b0a080c00e403f8376000e003801300060f9c01f8d8f009e06cc0038fb700060f9c6c68d8f08ea3ebc009863d0c5a16b42d78eeb008e14340ac811f04763e8c00586c1018a0184056404f80060f9c003809a807f001c0098003009e3edc02c8e151d6200fc23b81b31f5101660038fb700063ebc0098eeb008e143404980591d6211dc7d480f700161b04ad096a919865f5a02cc0071f6e3ebc0018eeb02b2011c21a801301de35e4b938f1b1d9e012402c800b0d8256847b880ad1f0608cc68840598026551c0438d7901de001c31a863f0de616ac31685b10d8e5684aba8377059d013e00380131b3e013c3fa8eea809f001c0278eb10006016423b80631f5101660038faf000614340278eb103462aa2027c5ad0b56183437680130c6a010a01fc007002614e478d819b0169004e009806b00de1574051401d800e000c1f38cc10511004e0038f3500b2004c00183e705ce5c64a60851b003a00fc042844d1b1e16b42d58007298236d47db805b1f52000c02e804f0e220fb42628477158a050c758403f8006001c6da8fb7086e00fc0a5816d02e6059c7758f831e0603fc11a85a480bb013c00185ab00ce2ada027d719000e020479a401d800e004ca608db51f6e3cd402c800307ce16b42d782dd009e11d46c787f909c6047c0a5817308423e0c7d182350039013e009805d000e53046da8fb72e323cd4027808181025c84063405d800e004ca608db51f6e16b42d5805b000e3cd40ea8adc809f16ac2d696ac8027000c1f38007009e363423a85ad0b56004c02d969d1f763cd47d7805902ba03ac7d180c50a7e14347048eeb2cae031c16b805d15d9031e0038daa818b001c00182dd003a1b041198f70816b1c4455b404f8026013c05a406787da2c42027c0070b5a16ac009805b2d3a3ebc07580030dce1bc4027853f0a1a38241f68eeb1ada387a027c003000e16b42d5801300b65a7479a8faf01d63e8c1eb804f02ba01647dd8437007e) (q (ReplayFast.packedGroup 6 0x18603e93ee807b06d483381ab224a018403f9209007a087c2e580c3089a112422180b8818701dc28d93a0807b01fc90480770a3606c487d81ab224a04140da9067009600cc0ef81e5236600f410d8d3923fe4e84046844d0892480c8fd970907ae50b205cd1ff240647ec1eb840a80ff06ac89281b121f604140a9828f00ee146c0d890fb0a3a47fc0a981ab224a06d483380611ef21eb404c8ab1020a06dc03f821f0f5204e43dd87c7083e165c1f0855f13da005c0bf4099a0ce128c258878f1c26480a03fc0330436108a03bc1ab224a06d4833808d036243ec08281b723e601fc90480770f7e1eb405c92031c265c24b859667018647fc8e982910946036408a8409035644940d890fb020a01fc90480770f7e1eb40da90670172480cb8491ff1c2606dc8f9808d2e16474cb33829101b214c42c98099018613247bc920d0d9654dc8d9893506f227b47298017164504562228415241a24d4a9b91b281b306ac89281b121f6041403f920900ee1eec05c9203013206d483387bf0f5a023470980c3098a128c0db91f32e16474cb8491ff0fc60a1455891fb24123de420f842507aa0f842ed8125034e5b24c8b40b98356449403f80b9241101fe0d59125036e47cc0da906700c205c406d807f01ee02145dc91d305760a6c4ac837906ce2d9a03fc17100c201fc4428529252101fe0da92031c2606c487d81ab20ce47fc06c807f085a0d6c1ac90be81b71134224844301b102e60d890fb020a01dc3dd87b301ee56840d991eb08da42fa044c355160901860309655079a45aa03fc1b513f9018603f807b010647ac3e982410492474c8d9920d03c259548b5808900c202e490180db23fe045423a920b092a47ec69083d707e2205440687eb10320844b80829109465bc44fe4115a40609240308241236601ec041807f0fa6474c110807b2396449408a814f02aa0a2487d411581c600f402687870f4e5c2414140dba3d659548b580b92406038c124808900c209048d9803d00f6020c03f87d323a6013411080db0f261f6408a9735241a46cc8fd81f304ce02f208ad1eb04820924044920b241a045424a89f6822b47ac124808900c209048d9803d00f6020c03f87d323a60134b2a916b0172480c071822101b61e4c3ec96b70616005cb6d8599241214a42aa40db829e057408a40b98112020c05c84e5241502e68f5808901b6020cb2a916b017256ac90540b98946090412491fb00c246cc01e807b010601fc3e991d3009a483411093eb0d1a5a0c05c82872a824494833878f0f5620743cb9701029e05748ff8115a1f614bc90440db93c659c4346815880c3483421d84370862480c8fd91ff13c659c41ec8060811347acb2a916b048246cc01e807b010601fc3e991d3009a09249069011011204540e481c3039643ec892906701b610ec21e84370862480c90491fb23fe14a414040db81b6088403d80830f0e5d3c1cf87a7240611d4b9584a309d104568b5814f067643ea044d65522d6404412091b300f6020c03f87d323a6078411091f30112419c08a81c721f50456110807b010601fc3e98249048246cc8e981e12caa45ac80891f30112419c06d920d029e530490495370f7e20d40e091248113036c8e980892e161eac3f3811485130b5c85f428781b60354808954120cd0a16b4a946520ce384cba94283ae4e419a140c4b128c909fe19c91d282b33de4079848f02b1004e114801284f70dfc55b4279874a261a139c0a511c220fc0e8c3a103a109c63af82910ef6154a024c393071a0cd201cc66308c21a349f5811103725912009c0890092036c01c80132db50086010849683a7545c73340218042074c040426d984e090ebd78cf715aa0de4238423d86f21d3a047c71924e61d0437f84f3264a210c047856107060bbc31288a2811f13cc99288430ac61584a34808f020a623c7a1423baa3e5314466422f898627620e8c17714290666185801682df359c0cc8d6b02de1d2c38a8aab136a005c17d81d130322fcc43a88cb264a0e4c5b497c70cde095cc1687cf0f0205dc0c4818103f235840a696531a91074655583971ad106660e88aab033216342be41d19ac60b9c64681d124a505be0b78cd0840313d44e041d183a21e0c00a8aaa83a32aac0ccc01702de33441da858d0af25dc20b7c37f155504be38a951f2ae64f62096c68922ee12b4362407394b601cc1c08a7080e704b45328073014a04bc6958a5c825f02745398a67025a2994039815b14c61c7452d83a50eca233442282f92bce04bc53084f3285e1b6c534412f94b60df451e412d94b6027453983a514ce170c42988492bce04b452f8a6106f61644531871d070504b604e8a7314b60e942e188652ba90276b0a812d013a29c4537877714da299c2c68a6511be2982096c58d3082299c5308a6514da164c531853f0b2a297c091c4c91b7902761c08a5a80e729641bd8a5a8087005c0db81ab008602743a78073299e2ddc001897c80e7005c0db81ab299e02743a78591008600544b181b1036a01cc0918dc92991048ea67812301de5684a644123979e25c4a768c2e813b010c00a8017036e06aca6786e32caa2ac40d881b5013a04b4039858b0b22048cbe1812f02de5bcc1428321274215e42e2412faf8609b4b79828503f2045a091c6e30246005a096c96302ae1b8cb2a8ab1025e) (ReplayFast.packedGroup 6 0x6c13941fd803608aa055c01b015507ce00d83ea83bb006c234405b8036016a0e1c01b0c15065600d831081bf006c06f418f803635da0c5c01b1c01053600d830e827f006c0a6413580362392094c01b11c1040e00d88d481e3006c0c540d3803622ba053c01b1125021600d96f280df006c41f406d803620f2035c01b104501a600d83e280bf006c40d405d8036203a02bc01b0fc900d600d803480ab006c0424053803658ac3a387730ed6044c43985930eee4b3400d811305f60294130825d00aa15ec1ee850701a603c41b0835f0b3e1fe4029807d10e261141ff40558af60172029c3e52b6101461e39190804f15140eb859c804b0dfc1c98b5280475954558861480371b8c00d81c3004a015c0818308803701440128057004611c4013806b00d201b403794310036156c608405180ae005cc19806d014e01a402982e5004a014401e405380ae005c17d802300aa04d417a899d0b2d00960ee802500ad01460538194804b04fc00b40238dc60094011805100a604a40f9858500be063c5b5405f80be07ce09481dd814e1e02094c6e306f2015c035806900da01bc08183090b0e264a013c027014e01ac034806f09da04a40ee806b00d20144029806d00de07342c589928253015c0138129014e005c0f98781285107ce053806900de16542764129814e015c09481f3134a0e2c51741f380d201bc05384ed025216540f98a3b0cee26b402b85910b1627e44d08a0083e701a403780a709da04a42ca84c303e626c44cf8591133227744ca41f38716015a094c0a700d201bc276859500d2029c013805500a201b43bf821329160bac15d803d0c82204c4b0404183fa1c2a013c1c30dc6008c02b81f30252009c020849683e7009c02b81031b6e010605387730efd009e1d680a700d2008c013806f0e8a084c276804108c212d433680d104221bac0f9421180ae008c09482108427005c02b40a7814e015a108c10313fd07ce1db826483c319dc71341df9caa166a0e4ce470ec1065640989470592258209fc05500a61c941dd8d1a826b0ecc09a405f8e4a0ebc02f41358426268c09a405f86024ef202bc05700be0eb4479405f80be24941bd837d11da237405295051452072449089290e2a015c1db807310ea232c99288cf1062242c3c0813f122a065447a8003120a22c4a0688f70b16241a0cac05f124a2e542ba88f7120e4f9c47f4057832a23cc02f89250e8a01ac02b8025004601bc490890b0dc650c40c7858d0b0e162c2b78929120a156c47b83a50ae6150c4f69229080e24520cac06b00d20774a1881770312241c490819512521c540ef84eb11ed077e02a82f50b2201cc93f8904832b2c7c2c98595122a242c48288f70e3e150c112405f8392077c48c874d032a01cc3bd805e832b06541c088f30312241c0ef89190c9a015417a88f70e5a23fa0cac6d70329077e0f988f703be07820f9c1c9125204fc48a937111962e542c588f5173e241a0f0c90512160724494813f122a4dc4466884f0e36101c94788fe83bf0de40ca413f80ae0154344813e8393242c58f89150b26241438f858d0b2a241c47b84071242150c4fa4195870223ca02fc69d00d201b414882d100bd06363268b9f096e225c1e7817f8cf2615a0b8c72106dd05b61718b3b00790576658839706fe35020acd5a725220b820aac2c914a1054e6228c1682730b440394133814a224c0674125899611644ad41159c122d1a087c3d3021e11ac551410f88d60e441c08a74820319e422b84c7095503ee26486790319036e00b8a8881b308c411a86a481ab1c9c8c24075822201d2061d33729fa197c4dd40b985c600f204cc20b0ed1022607d933c80bf0ba401e404d809a50ea01ec03d22d6017c83381cb1911017e02f9125038600f4644916a80bf00f48b58195017243ec01e916b00be01de03f87c880bf02e487d8105011a05f403b80c3013202248f5837d064246cc18590fb007a45ac02f87c10fbe55dc13f4089807a022203bc03d22d6030c05c90fb002e01dc0a780d50776017c16187bb09461f1c2cb855f02fd01de00b8177017e00f405c90fb020a45ac0a780c30742026403b808d01aa146c2c98e49276e41ac3e287bb0f8e05f4080810f08b61a1c28d803d22d6045406c816d01b6157208ac82d10664c942e193e709b10406099809881b348241a585992c49030e04c8177017e00f43574099813243ec05cc077039200f48f98ddb05360cfc8e94099a17e040401e916b02aa05dc6d2808d01321f240be80b90f761ecc1bd82f6817300f402f916a813300f48b5807f8f7a017a03bc03d22d61cc43d587bd00ee017c87d407780ee00f403f833f1bb501fe1a28077817e01dc1db82ba80ef01cc01e819522d5017e0a78834807b06c487d81ab036a06dc892906723e6041401e91d305760a6c02f87ab0f7a1f9c3d28f430f0a47ac85f91b30642018600b807280bf06c487d81b5035644940db91f300ee00f48e9805f241205c4833829b0a36599c709835d2405017e833829b0a36054c28e883523fe1f043df87eb0f5a599c02f8e13042a480c2e58324807b018401e80c3241100f6030803d00ee146c0d890fb0356449408281b502a614748ff821d027210943df87ad0131018601e829100ee06c487d81ab224a04140da906700c248240a9851d23fe11049018e132d61))) (q (ReplayFast.packedGroup 6 0x2a405283790dae05dcb498ddd005e375a054c01714f64c84be4401180226214008866f0d3a1fbc0318578802301bc054801108ea5782054c06f002e090c13f8add002206bc06e406f80de1a7465e897f1bf20a6c6fa871505a6194412184cb03c101be12180a90d3a01bc3c0927b02d901be008827f00de2e1c0d7837916fd01be037801108b20b4c32585b30d3a4c340bb856510c6219c0bf86ab0b2a3662037c2d300de19ec12680110c96169c3a0845929fe6142037c2d3181617d41c68bc9014a0bec0088459035e1aac60188970e4605840379325044502a613f80d90cee057cc8f85f5119e219caf482870cda02a206cc27f02be1bf406c829a82bf2e1c14d84590cee192c2d3874124f6302c126926f146903664a485f50c96169c33b931d0c0215646fd88cf086a057c43d8867125615342dc86a3061a036442c84cf04d224e4b3440a988ea192c2d386770e7e1c54c8f86fd0bea18042ac88cf119637ec2a1854b0a920f9c43d888310ce4c9406c85b90d46617c18684c309a65b8c05482a908aa117424e8a332df6270c4e9841d13c10aa6314856104d213ec49c8a32830b0614069869e829315dc37f84f5029208020fad5390b8503b65f08be903ea03b45ee8bed17b601cc0ea947b28ee19dc33e886d17ce0a366758a9c8437150c37f871928ea07f20fac58d00cf019c5ef41cd8e32511c1e6944280cf01cc0768bdd17c213e45f485430e320754b1f89c110d62fb499293f300cd03b6076859317d9066637e871509ea0804a1a81498afe03140ef40ed81da16445ec40ed8b0e2f7c5ed8b8f17d1030e34e82d30171019e2ca8bd880c71a74337806300ce15d423287810a01019e23a80c300ce1a7405b8597029203b451186dd056903b603384750186018c2cb8149039a0b64395828d033209b434e81f5043614541a6820b05621bd42b88611158e03b4154421b88ea030c2cb814905b907d603384750186018c2cb8149039a0b64337874505ba05243958515069a086c37a83050c22015c46282592589018e03397c108ea030c337874503560b3c0168597037a1cac16c82dd0a2a018c1a686dd0162028437a834b0bb207d216ec2d908ea030c146819904da019cbe0869d016e19bc15a87ef023615043a89587074a154406a42d980ce1a7405b82b528961b72167c69d0cde063a154c4c90e71019e34e80b7002e1a743378067031f15d43f7406788ea030c146869d016e4c841d08dcd11964c94154818f00ce4f9c1bd8a78856b1a7409442a9952e2a449f38a92851b030c0cc8acf15c22c9c34e826d0f02237cb038afe8187030c0cc828d26420aba146c69d016d066634e82a8822b1d3c08a899681874c840618198831f486c54b40c38cee1d14093869d0f025f1c00b807304da0e9c14680c3056a233442d82bd0dfe382426d81831509030e3378745256a049c03997c70d3a0a34168803d2e2a5e74968929726d615740618115031d0af606d82b986f62a8215ad64d0ec62c62157caa506f62a320ccc69d016e4c8400b819914ed0aa63c097c7002d06660cc958e853b15e43758016843f01ac106408f9096023a106c72b034d07f60c3859c831f39f48cf40e1898a2172008c29b0022005c07041298f025412070cae114f60dec54998852f9103762c98ad080230a6c14380dd15c219b424987250022090c56e857504fe0a3c1d781290b2a2b4430d8abc802302941218add0d3a1d14375857504fe58a454980e1013a063c56b95cd2b1652ac0ff95ff2f62112c0fe938f0e4200420c7c2510cf61d042d3864b0bea606c44b888d08b6165455e40e18d32049c1298abd01c25ec433c84c92bc62b5c0f686fd0bea21da06ec69d0cda1d146d682a90dd615d412187812c520a7434c825329d20384bd8846308ce3184af180a703f2087c06e87230e420b9c1068df1055e372449892d081bb02943a2816701ba27fc6e4818e853b1bac2ba869d0f0258a40528745056a0a740ff95ff2f6200440fe429d8e8a0a741bf8cfd19f2192c37e85f53036226440b85b903da025a14ec24303aa1a743c0827f17b60a742ca8bf8856b1a74159c7250f010abe0ea919d06fe336a154cdad014a1a746958781055209fa155c63b0ee24b32154c24307262e1c2ca859316e2186c5bf42a187262d5214ec4c9270a63d214dc69d050e19b43af878129ee0a32147ca4706fa2a4a146c28f05361c5434e875f0f0219dcc8f88cd10b60a3400b8a7b1a2e17d456b870f2a090a6e14787150d3a1d7c3c0824304ce1944169803d0c1e0acc9b692d103c2130c4e5835705350a3e34e875f0f0219b4a7b828e8537005c53d42978616019a147c01715b90a3600b8a46850f0a2c34e828d051e2fc4168828705c60a563c0803c850f0a2466789cf1aba095c337828d1abe0a3c5f883a705160a1c6aa928d1ab50a1e1448ccf0e6a0a1a147c28924f6333a146c59304860a2c6a785951a8e163413f897915510a2e6ac801515510a261bf8aa8850f005c554428588b2132c23c4283829261fa13fc27f15a5035e06b81f3185109fe13f839317010a0610b80b884ff0dfc9908cf484e71bacae697c70af2562c35e878084cb1794ab18072846b1a146f54231a4ce4c72115c3a1293508860ff8150843f015c07342158df612ca109c2d1007904cea06944524d9006e00d81328423) (q (ReplayFast.packedGroup 6 0x9b400e821115ae39cc58a4211b1d2617c570865b112907860058a46835f164c06c40c38b262bb200ecacb035e2b3c06181af003a2b3456787150d3a02bc05b88cd14f2216c1ab8973157906be5618593157e06bc2c68ac08307230c09ac867026900763a6815f08ea1a7400e81830a360b9c2738ac30b0233b455e41838b0e2afa00ec15f1582007456781830b262afa0c1d40d282e218c3838703105229e4562977f07ce52ac1ca8a4482bf11d44d740c380922912060c8bb24ce02be05783010cee28d46e6876100e60e8450f80c0815f19dc06180af074a4d1a09ac6a331ba0992057c00b1482057c1d083a700e6094c05780c98d2a087492e8283058a106c064813482bf593455040c38cee4c2c06c40af9b9a01369b887d680170e540c1821102be002c1be88ef03061d3c32882d30e3a07842659059119601bc264822308c213e4468878d264a233442784d3015e10ec2618267051e4a3c93988870ac6009c202810508be27640be80730f9201343b4406f86fa2a3a005c15f03061d3c82c88d10f1a232c99288cd109e233c3f987ed0ca20b4c38e81e1015e099c33b869d0ebe090c03980c3074e1da448b82a30efe08a42af806f251e221c01385cd08ba002a121cc0d02bf060c3a7865105a61c740f084cb0992057c03982430762093c2c58189056e26bc6b78acc849f2bf455686a71581090e111858b04630df454b422386fa2a420afc2670d3a1d7c148815e8423012457641f185f6084205dc37d154102be32882d3061a225493380bb015e060e1be8049024b0de455040afa81202ba05dc1250ca20b4c186889524ce0df40c180bb20b22afa05dc677128602ea0c1c59103e1049632882d3061a22549338a3500e5012609282670bca01240c192971b22030a0c1c69d0ebe1e02024c04904ce2d8a0b0d56316350526ab187d68093099c0b0814900910586133869d0ebe1dec1d580c28293099c34e875f0ef65f7406141258ca20b4c1868231112904764f6956324ba0a0c4a183e12f75036606c8aed00e22bc408e8ae515d6165455f858d15c6237c568411d80e25844578407180e229241be8a9480e302bc5758a9501b201c4251818280e32afc341880905f20e94576809325f623341be8a4902c201c40b78ae500c60524575407195ca04740318aeb152a090c571873f08b2049455f822300e22924039865d049e250c57485a90cfa49bc9b8411d95c604740b78ae50e2a2b4408a8a1712760f1c100411d84862b943368125157e1b4c039807100c62baa038c071023a2922092cae30e2a0492126c94300e5090e38a8ae315de52145684223957e060e6f4811d00e5052623a8ae30e2a2b9434e890112062b4408a8148823b1a74049875f15da2404481811d14fa0be45728875119a05845718ad1022a09cc0cc8ae682c3216c375857515a205bc4b98355128250cc573411d95ca1c0434283a71426060a038c16115ca01c41118ae280e32bb40498875119a216c42280a50cc201c4573893715a101c6342809315da1d8446781610fe60e9c58382c905f2093446688450fda169c32b822315c624ac8d3827503da0cc436f811d0b6a2b4408a80708447162c55f4161871a29f2092c57715a10406695816e813b2bac572809d00c62bc204ecaeb15ca0274148875f15da088c1218a7d014a04940b78d2b15a22b8c46f8100824b01cc1218a7d2c522a541d182510e860b4433d864f30a2058444a8ae90b5232bc0928abf0b122b8a121c37b310a2a52111caef04462bc2119c783270d088e1c88a7d070258a454a409d94920df404e8a9482c31a44390807305a20dec1288a7d1c86218c07284f10b1a165457193f3157d02760b0927b0139058634e826705220b8c12682e705a619445728161022a3db20b0c5950b1a2afc571817f005e2252080c595157d03665778381152902be57280638202232c3c588cf00c601cc06c8aef0c9a02ba031c75f0d3a0a440318a95075a5f04524815f8f02030a031c06307022bba031c101119e219c33b875f05a20df4c288a4900c605ba080c09326a903660808ae910ce19dc3af82230bca179c573944f266603640b780631492057c0b093748447219c44186770ebe57a444d816f080a018c524865102be1a8c0b0cabf098611844ec410190ce0404ab189bd02dd057e33b84c926e904064338101149219440af858b157e6334ab1415f906219dc571894324ba2afc202961a82031d7c03140d990ce19dc32784cb26ea292412998ad149219bc43384cb0c9e20c441482910cee2ba46d78ae70e1e0a14571858b157e115c080842f08f502beae38ad0811f22b404788aa81570dec5524089802e022415740a98b222b3a044c017151a4c84c0a402f8e82116c11940298592295a008c011015200a4017982d170a0e4c56d402f802200a401780a9303230241d3827f02ee0de43cd8dd6805300bc0549819014a09fc330875d005205dc0c0857901120e84a45963b06f21a7c0c28605074e300c9c58c06811302a405286610eba00a42bc802f04fe0eb405280af119e220c0bb894509e226040c0981905f61d14a45963b01561a7c0c28af30bca18142028091113602246ea4029805202a2017c0a9014a057c017824301b24d244348ae12c7e0de4340415f81b24d2443480111c0e090c56d85932a3258fa06cc27f0022) (ReplayFast.packedGroup 6 0x68c0468039079e418a0a7c0cf00da058c08180df03120612046c3cf224100e60a78365020a023401c41a3a2ce0f041d6917e830b15e40c080cf00da058c08180df0d761d2c0c281e682c70bec07b81b32b4222f2067c7250e96029417d80cf0d16014c22383b529164b34a67963b0eea058c32986330d76535a081c103075a4b32081c0a50205060e17d80f9030631aa0c2c26104ae0612036c3ad299e5c841d6844d05f6029445e81730ab614ac0364183848a20020bec35f06c20152025c3a5148100ee025803b1c650326064828324ba096c12f83051189052e49d80c4826313cc45884070a7e20ba090c8c1119a51ca08fcdbb03461a82086c73b2d4a1aa2073d2ad026204341ba40e3802e00ba061d33102a903060d684a080ef2be40058a4a808b1c542e188530f1a13e44c0945d0a86117c29080450b3900e60be90390f9100be0fe8a7f005e29e40c18a8d01b62e3c53d402f83fa29fc0c18a8d007209b42c88a7d0e3a13e42bf8869005e29d453d857b0af214fc336859d0da601cc34283a724fe51742e1845f10a649cc022c10500ee05f2017c04514ee11840c18a8d03fa29fc136859114fa13e438e857f10d2128c4738a7b0a7e166c2ce84c301c6021c202842d13b201cc342802f075208d42e188cf10a61fcc939814f01860b0c04ac2cd2af5021e29f871d251e08dc4268621318d01160fe8a7f03062a342c88a7d08b25174342867d012900e60c18a8d00722a1c0228a75010e2a2c0058a3f0cde593c12b8a291506036c372822b2519021e0438039150e060c54680c128bd011601c8183151a0e0454583a52c9e060c54680db150e17dc541403980721d1402240398d1a00e41148a8b024213742309843023e052c07381b907ce088c039412183fa29fc53b8183151a00e4090893b14f504860c18a8d0742048403983a92f8229d2114c183151a07f453f8039045229dc69992ff1a6a0e843b0868500e6048609084bb272908a60fe8a7f03062a3401c868d08c2052c0738a7500e61a141d4992914f5011654580db03fa29fc0c18a8d1762164453e403984da060c546803926e22a1406d991f0d0a093201cc8cb264a23340fe8a7f04522a2c01c8a77262229ea01cc183151a036c38a866110b6211434e81fd14fe011426e84613086047c33480391172105c209843f14f655a449b4229919607f453f925b14f507f62c5819981b6029e0538a7714f2060c546826d1ce629ea053c26d01b6060c546858714fa150c53c8b7b119a213c38a80a7151629ec173836d24e60664868878121b5029e53c826d03062a3406d8b7b014e29ea0ccc84f011633ac542418394f6164c53e818304da036c0cc8a870eee2a2c0e6858d14fd06662c981830ebe036c37f8a7d0e3209b4114932b115a22ac421884b0705060ea0f826d30822a1c2c98a7d09920eec2c6938714fe2a14254853f14f505ae2a18400814f1c14468878d0e2a38240fe4095849a2a12022ca8709ba1184349818301b629ec04a80450b2a2a32022c26d0e8a039c0398e090dfe1c54022887503722334c4b9790812b2a1c06d869314f6382437f81830e8a13740cc8777151a1c5402296fb012a029c0df816b083a5cdcac3971914fa479411d4045808a00fc1f38a7f09ea25ec2874199950e036c53d8e0904da1d1426e84a311ce23ac01c95fd007e2a0c53f81990b2a0222114c5e5151a036c2f68a8531aa17d4541869d14f61bfc3c1944f1c120f9c2ca8a7928ca39642c28a7e844719c43ae964f0eb61bac53d80db02362a0c1d18223150e1ddc044979104da1c54a9f92670bca22ac9ec422385a230b2102cab9003a2c8207ac683080e08da03dc07d00f603dc07a848883d353cc0aac2e3027200f2024cab7156a290c0248aba827301cc09c815482a72cc40a941e3840a2d8a0dfc6b9037d03261db80c8823b0be408e418d8dfa2e22050d8d9002d01d6050807483071d142e3416b8c8a0f7a0b0c6e90a2d057e0b58950829b1d0430f4135ac7649ec28540a7a912078a00dc0a7003606ec035407980f203f2048c1e9012103764dc857a81970c2406580a5002d032eba1856d137102d605a8afe8187041402580e32b7d015e02b98a480b7016c0a6892f024e594204dc1d5074a557a017c2350caa32ca00ec02f0186007433c815f0c9e026c5948b25015e233c43386a31a6e01cc2f285ed02c1026e00e815f0136037409a80af119e232c433878b054a032ca2d85e515ae57341c88a7a826b02bc465878b28b6012452340dd8136037456e409b81862b84061869d003a19e40af864f28b6026c461813518390376060945a818700bc23a85810185026e327809b28b5030e061802f164a030c00e818315aa163413f818d01b9060ea2d88bb26924f9c11140c3805e00740af84750d3a030c2738e09248e164c17340c395be1bec33c864f0cb250740c18ad8805f007422b864f0422030c13682290b4e0b2cc74985f112e22549928ad10b0a09fc008802f15260dac2b242298b1a11d411485792c9e2b5a114c26d11be15e4b278af48187084400e84570cf2057c1368229162211e44378add17ca030a114c26d15ba0e64111c58d15f5084600e86790c9e0844593826d15ba088c58898d7104a20a4415926710de227c9a39265079205fa111c26d15ba385c5768475113a593a108c69d197a)))) (q (q (ReplayFast.packedGroup 6 0x1accb7b401b8e561bac00e802b0e8a006c03581a68057119c2bc401b806600ac00d403185fa06ea00ec063002e056c0318017014a0124018826d0b16028c00e818905f634acc82804309ce3594486401d8146018c04c804904da00742c581d50136338c07d8b56813719dc1be8b730992026a051c063002e0074018875f016d018e04c804904da00742c380628133026400b815b003a028c1d28099002e029413681d5009200c43af858b1b4e231c468878d24ca28ac0b740a38132005c02480310146342c0c4982d07262e42051c1f701330124018858715d501c604c80728093029c0558071006200743af87810092005cc0080430ada028c1844049815601c4018801d0ebe162c0818048815700c400e875f0f02162cbe38017033200dc56540a7806200743af87810b1602acbe38017033237841bd80a681570074018826d281223443c680ab0f6201c42c5926503aa08ea055c03100e200743af826d0a360124646963e80e300c400e875f0f0219b42ba846531a614040c48046806300c400e83a504da0d942c380ab061604040988715029a01c4a8f88cd108a213c93990d128d105361bf80308263040400e80ab0b0e00c41d2826d06ca162c09886eb0aea09ec0a681d5293e36a434184c5013504c6080801d0b0e00c41d2826d06ca162c098857504f605340ea949f06fa2e4a0a6c26b00e104c600e875f12fa02aa080c01d0156029401883a504da04c446388d10f1a040456e81d524ca34ac1444101806200741d2826d0262231c468878d015602942c3814d022a150c0ea926502010536055814d03221bac0c78a46832304c434e826d003a15d42b3828a831f0df4018414d803a09b409881d51c5904c600e858700620e94136858b157a36746ca81d52a3e23443c69476815700c411a803701c500c62db8030814f162c0538aa0807f314401b8d0c8063161c018826d003a162c5488071154250242a18a93119a213c045828c8063005c0528d2b04da075400b858b006202ac468878d026200fc2ce853f19c104c601880ab11a21e3400b826d03aa1a74932815b02de167429f828a81571d1400e801726e228d40a6403f82b6338a018c017031260b4018401d84da08742c6858b007e2aec00e8b2315c22b3c055815b15e21fec58a8203163a307c09840ab843a16342c580ab0331029e01b80a6807f163401f866d031d04ce3c09800807f08742c68ae10b0e2bc429f84650aea19b42c5874505ce2c9c01b80a730021bac52b8243007e0b240398195076e07042b781ab0576069c1a084cc807f15d410e858d164e00dc2c580a730021bac12185870cda2b3c3a2803f2df6064424d9063240212948fe403f8aea08742c68b27006e162c05398010dd6090c2c384650cda128401f94650d7647f463d813284871d140df86c1007d07b60f686a8843b16341c98017014a34ac00b821d04862dba10ec01702b6162c00b821d04862df210ec0170d02075405284c50b4621bc4368829043a38d46ee8b9731ae19bc71181ff27460d54007421d8d02075426285a310de20a44368017043a090e00a80b6843b2e2c5e084f3186e1c64c46420b8bce12e2099cacf163a101c57840a380021e0405b80a2815700dc593409d91a22ea201bc0ab026616541858017006e62141c68a44806f04cc1bc830101561c94136858d076a0d5c121830b002e1c04126834d006e04dc04e926d1156212ca698010813b082c575809d2fea01cc10e8ae8849b04cc1bc80ab310a128c136858d04860c2c00b96cf2b0e33ec9b684ed049a2bac57188df00210936055826d026616341da82430616005c9368543115a22d4992878d049a132457c93e7002109362d0922b07924802099c24306f60c2c00b826d153e093406c926d116a1e340998e2915210936121837b0616005c54f826d0156336400b8587152e237c5494243ac2202aa099c59501570c2c00b82430e2a02ac02688cd10b60d5c4b98379052d01361bc871510ea01cc064804d2a3d02ae18580ab002e090c1ab813300e22b8c50b801082670c2c00b826d04861c54055926d06f622ac933884b10ea2deca8f937100e60e840998ac115222b1c27c8b6c82670c2c00b826d04861c5493688ab24ce21d403980ab12862bdc3eb81330d4e2aca121c30b011105ee0088d00815716dc13680ab0b0e0dec2c5817a81570c2c00b80aa82f71c5440f926b1156499c425887516f603b46708ce3251e4dc40bd423b95b60074143423586f6036a115c3a5074e019a0f0c1e115b508a633081e284470dec071421385c6084a108cabb0016290a104c379149107f61bc8aec83db007455b41e7871a038a0e5c017037363ec4be41a5ac5202da0d1c153007906161aa83cd1cf1060e73c83c322d905ce60482c91709058e0b98b4880af1a7c2bc83f700ad053e704814a829b03b408e8a9c82971bfc38a814d09ea285c176857f06aa22f4420987a8207084456440df84124fe436240cf9c3221b2036d6931c322182032c5f50dfa4f640328b83115a0bb40f6884330f60cc201cc71509ea15dc7048a170dfe15fc10081df078e052a006d819001a033c081806d25ce0eb436b82610306062401c80df01ae02360d281168073003405280dc801b058c081800105f604540a7800d02c60004360806d029e00e487c83cf21dd00e617d83750396) (q (ReplayFast.packedGroup 6 0x2c642b0886511a2249cbd18b268027000ca14825d0cc200743a280df2f46553c0f58597030204fa005c26d003a002c009853f04fd004e001800b003a00e457f80770a36006400985970d1a198491a80270d9200f4362978502c604ea013c013003248d428d8049003a00e428d800b15fe00640098597000601dc33080cd20d2016415640138a360b9c00e800b00062bec13685431496006400991ef059201cc93d82308027007401c801904da002c0018aff00ee2bec2a18037005e1c743b288d10f1a233c3f98a4b0e8a0b1c0df86bd0d824064919922b08760df454b927b259a01cc12580270b3a1a140a38013279d00e600e800b0006292c00c826d0a3600e457c82e705a62bec01b8543005e01148f7403980325f32005c51b05ce002c01c851b003201943548037005e000c528807500d60b8a03ac00b0072146c00c80650d5200dc017826d0a86000c52891ef027201aec6c837d153d019617381150006019452982d323de01140f3406584da000c01b802f008a47bc1698a4711be42f2022c26d00060b8cc6c8595187248ac2648a9106fa2912005c00b00721e02005c03904da000c022800b0a7e0784570400b803200e4022800302aa146c00e826d0b2e0334834806b0016295c169803d00b208449bd84cb245d016634d84a300061d1423a866d234e01d4401400b80d6006401c80450006055428d801d0b2e0334834869b09461d142e186770016219411b8059281a101480e8065042101ae00c8039008a000c0aa851b003a165c06690690d36128c27c874516461c742e1886510a6503428f91a7156a101480e8065835a3792022c039000607a201cc26d0032146c03285431cf6019413680450d3a000c3bb837d31e6236c46b8039148d0196022800306fa294a022c26d00ca2a842a180190a36011455287771cf501162e1804510ca1884443406580ca00bc01b800303ce294a032c66100320be4a14943906ea1ddcb1d807302ee49fc593803b82ee0294001801d02f601b434f40198076019427c85c310a6219403f80190ac263fc22a808b04da13e438e800302aa01ac29f928f06fa077c202822f1489022e001807f00320d94114401980fe0194136803b0b86219427c856108be1174312862113021c743b288cd10a6212400c8045154100660bb84f904da0074a9e8011005e14fc939870d0f3a148c082829f05e2006203fc06504da00ec2e1886509f263fc4c0871d281a214c04589c126b6077c28f842d04da07643af807f0f01023e13681d900d601fe34e84d700fe20e2045c26d003a150c29f80112d9901ae00181e080cb000c00e8a4b06fa0eb454b4031800600c2024c00302b100ee00183ad077600c65d98a56803706140c140038062006c337801d000600ecb1482ad005e1ddc01b859503d900ee0358064800700c400e804902ee006c01d8031000600745768afb164e26041d083a52f822a82024c0310dae0124035c01b003a24f2032c031009300bc01b82b8807700dc49e802e8063006c00e829c803700c400d8017009202dca1096551562000c01d801d0e8a165c0da81b1036e019423084dd0d1a046426086130122175468d4065800600742cb81570a050126018801b0076005cbe38777014a2ac43a2872501d616546c28e3d05f20394ad08dc902a2254c0598c610ede076a00dc26d0062000c00e801b0092150c704801106fe33ca031cbab01c9006e00d804980060b9c018866f003a1d1400b8001014a1bacbe380b7034a1dac3b78167069e122c0c98096803700c4136801d071e0dfc06d801b0a7e004467e401b800600747088d0d2c520bec00d8e34807700c400b86eb2f8e5734ac586bd00d500c60188037005e1bacbe38049018e00c401b802f0092508403980032f8e1ddc116801d04da018c57f8ae304fe2bd443a83a7293e233409781d703b2211442785fb0bf251a401d94d280c7000c0188037005e5f1c0248777045a007434e811504da11d40318597006200dc01797c700921ddc1368003022a052c57886ff045a1d1408c808f0a4a25cc2f283550a0609dc007406395a223e447e8ae115ae13e4baf81df13821bf42bf80c48093000c0188037005e04541368745016e069406c87190092018c0358065157a2b6c56b812703de121c5c180731166219c15f40658006036427c87410e3200dc017826d1a960194c81406b816e1bac052866f0e8a52acae681ff2f62562c1fb824724ee094c12c952b0e4203f40c540638006036438c8037005e09b400e8745152e09fc57c874309e6019417c872504422bd2024c037005e029413680030cde0074024827f15f20b2c71480cf15e9012638c861b29724fcc1128adb10c22c5c34881708063007457d8049159600c4593800315da09b456e811527ce2184427808b16321c84b0281230d5101260188595164d00c60018aed04da007457d891f123611d43a2875f012600c4565812708c201cc51a83a70d0a233c46887f30f1a012455082bd016e1a7426e802715ba04540fa808703920764202842d30c24e7405f809480931d7c3a28257023204a4372801a8063000c00e8afb2ebe2bb200dc01d293600440e8801a8007000c00b80e3006e0dec092402ba7ce2b7200dc25706ed000e33787450036000c068825904aa087a001d7c70dd61d14001820d0e5600c403580b1179e) (ReplayFast.packedGroup 6 0x2f43fb866d02210036b08800d001600040148027001606ac00b81b7299e000c00e802b07262d62015c00b0356005c0db94cf0006053c1504029801600040d58017036e533c001802707262d92013c37f0015008e0d581b7299d003600583930019004e00b800a801b002c00b800d2c22002c001801d0046146c0098011178209b4acc871d03aa0802011c00d2c22000c5c98bc1170e004c39581f08027002c001837f16c10036001801d1741002e0098593001a002c0018a488027008c009800d0006294c01b802f029e291a011c00d000600745254013801a000c52b400d801a000c00e8011051d00360058023004e00dc017800d00262afc0a7859515e1004e2c88593004e00dc01782f9001a004c567400d804e008c006800b27ce21944688b7b00522bc41bc8bb2805309b446f8037005e002c2c98aeb00a60362013c02300162bb4013859327ce2194468800b15da2c9c34187670249009e0058dca8047002c00e8ae30b26007457d8aff006e00bc17c800b15c6004e38a8037005e0134466885b12e60d5402780713181003600e800d15f600dc009823080331e040b6400d801a002c009803703f9003600684f50046006449d940b10ca2344005801d074a08ac9b8803f01922a7200cc02300320222011c019001a002c0118af1001a09b40118019164e3824c7180a8804713d400e87451276502c1d2822b10ca047404e401f85c6068a00cc00b035d0036037800d0027007401785790371003601b8ab68017002c28d8003003a004c0068027003e055401e801925ea165a00cc01905a6008a00fc661004e0034009800b0742146c001801d007a0f2401480730d1e1b24362802b089e376c0b182490b2e4fa4258801e805700f41e283a10a360074558965511525e140f9956112ae43f2014c3a70051009e0068003308207a200fc01f2321008e59183a5153d0066001804b14ad0036011800d0026002c00e8b270f020e9c1d2866100e62a8400c82f325ea17940564023801a09b4001801d0eee1aa457d8a530ca20b4c2ca8acb02fe225c992802a801b00dc017826d0a86004c005851b001a19843338023021a183417383c1240d008e33087810cce18ac17c80030e8a1c841498150801b146c173800d001600dc01782f9014a008c95084f10e421a4413680130a861c6401381cf28ee21b4427885b0a3e10142ee85e5077e1b3a011c51b05ce146c136800b0026150c00687770046009c0e794770b2a21b41e080271562109401b802f014a481c8fe810d077e4e8c397402787825fda011c5e5004656948f283550d9e22d43c683c30b390036006800b0e8a0e8401b802f004e393c039811d0f021ab413685430e32004c28d801d005a191416080cd044e0e943eb8a9701ea2a42016c00b0e8a00dc01780271c9e01cc08e87810d7609b42a1801d00620e943eb8a970cfa03d411b8d311521009e0058037007200ba006c781006e00bc009800b0742009c966800d1925009e005878104da150c009801d1c9e01cc34795630d8e130c0138aff163a12a4567850317362aea013c5430e32052433e81c88027002c00e8013004e00b433086bd003200dc01d802e80332c9c00c831a807709b42a1800b004e004c016851b045a1af400e803b1c9e01ccab18031074a1f5c54b93710cfa03d427c81df029623348c0945d046e27044278459085a023c290403b804e00b4005866100730e8400e836524f658eca678073074e00ec57f402d804e1e0400940278026002c1d080030eee0b8c392802731b20c046b840278006009c05d8a52804f000c00987770c1e4b4428d80490ab61c942ca8c3905c61a6400583a104da00743a28037005e029408e938f005a009c0b386670ea604342ef402d806e00bc07284f100261ddc024874500160e8400182e3023a4e3c13685430e32146c307855b25a204dc0e381450a42212c4558c1901ca029434c8355067e1b3c162810d0c66097cb0b80d328fd009e3bb80030eaa341c5b5401380160e8400980272f46004c01380030a361d1401697fb00b603e49538239047e4bdc2f095a7021a045492a402d8006004c171851b0072002c02480270c1e4b44136802d0742033426086452f6a146c001801d0e8a08640ee8145038a27440238069034e156c1a08051139500b601c83a100b21064016804480b3012400182e31286108a024c0033009011699980030c1e4b441368411271e156c50c810d13960f1c8d2402d803a000c30792d105c60914175807d08460f8402289d1005a50a49b6404580061d140de8337068654a40d38046807300742cb402780060b8c28d801d0d321a6c2cb40138a360074009868d0d16165a009c00b07425e8c33080130006078c00e866100160e84a14802f006e006657d8b2709f20e9c03995630286553c58c845502ee217c9b8401380160e840098073074e5e8c7278b27285200dc01740138e8a016c123800b0742146c0018013008e0064bd19801003a1d1408e8613088a165c0668de50af10066001874500b6004c023800b05f20c2c16d8661074209b428d801d0386182400c822d02fa05041a4834d054e086437480d108aa165c09f812b23ee06ac0ba853d016a221c4309349109e21a49ad859d21a20f1c8624019af4a002a009c66100160e8428d801d285200bc0a1803708aa2bec27c80132bfa))) (q (ReplayFast.packedGroup 6 0x41cc2cc906e800f020400381af001201340378047000e018c00e85e50046163402b402384da150c044804931aa101438c89f4803b0134031826d0096007437e85a700de011c38c854300461d0c39988ad264a021c02b845b09f2238c1b488a28097001c026806300de011c00485430112012439086910a36029433595cd29561814032804300fe0b9c26481652496012c24684811b7a017402b40898e3213dc00e95cd0bca22fc33f88830da2639a043c58d000d01be2ca800784da013403180390e2a008c1d28067001202040438875119e23343f9885b000e022c39580390d0a0a44ae6806f003a19940968049031a38240254007809a018c01c8715010e21d4466885b119e1fcc342806701020be40048023074a03642a180070086199404485e52b9a00742f480490e5204b2044c5430a4a1b3c37e835528660072003c06300721c5443a88cf0fe60a44185826700ce1a74168800700de00f4ae681ff2a565e749c78b490b9616ec8e1408781020024026806300721c540398087008602bc466885b011203640f7801d2b9a022e2f293d900950226026803900e6021c02180af11a21e3403180890992011c9a28092811350440254087809a019c0118039074a018c04585e5025e012a026c381004709b402680230b2a2a92026caa11522022454b8023154a013404380d90046164c5524089804616345524023809a008c549808901b20254026870528ea521454b8be50b162a42044caa1009a025c548858f0047008c04483951481025e549804d012a52142c18a96812b1c5455040899542013404a8089153d025638a804d1526521454b813d00e6025454d9927177d025638a804d1526521454b86fb0ce2046c04a8a91024238642c180d8812b382438a86fb030e5fe2044c71501122a4a040c081005d024e01c80490bda02bc466885b0e2e308c0254091841e05ca047c7231491007e032801e81175964004402380460e5c54740898e0a17ba043c4f927e62184427821520960c9c6f7406b80d602e2040c2230722013202cc39706fe0162001c003046501fe001820480fb000c13840798006074a03bc00302b901d60018b0880e3000c3ff406f80060e6a036c003020d01ae0018b3880cf000c3be406580061e0a031c0031649016e0018e6680b3000c687405780062bf2028c00314a9013e0018aee809b000c551404b80062b7a024c0031635011e0018acc808b000c55c404380062c8201fc0030af500ee0018cc48073000c5944037800638ba018c0031b8d00b60018c408057000c7484029800634f2013c0031ca100960018e828047000c66e402180062eea00ec0031625006e0018e048027000c2c0401180065d0a006c0030d3a1e0a005c303106d00260018b62800b043c001c003000a002c00e85790395000e0098005014a0074336941300420aac0118003259a1db40ce40038046000c00680050026002c01080a105c619b42498009003a0984131869f0022006c5ae810b23b200d42ca8cdf00ad006e00282610026002c00180230d3e0044010826d0036165401281d500590096001800d000a002c01080a105c6008cc0697692f6e006c173826d00120b548b34011804605dc00980a5000a008400580a1003619b400e8011001a000c0a9821700da262a011c0052a6600860068a0f0025006e0098b79000900260098023000b00140048593001a009a004c00b000a1d3c00d8ab1039e004c0528003003a1d149d0802b0356165c010876b0ede03ac014802d001200c42648024806344dc8678197204100b600680032a32566407d8546805303bc014402b800a00342ca80278f0200860058013014a504c021401b801a00145588013014a258c71e85950f02504a002c01b0b26006c0028013003a018a00dc01d00260294006878101ba3282002c0050042009c00d800d0006183c00980a50e8a1dac07e40218016009c001800d05c61a64009874500426002013c013014a003400587810eae504c04084968037004c006800b000627fc5d79912800b00340028295000a00f40058d2713ce004c05287450ed61dbc03c8028800b0014004c00b00060034a964005800a0024005837f00160b4c13681d5222a0b44001801d005a019c88883c104de1d4c885802b077a2d92004c2d105a600140058003003a1d1413681d5003606b4004802d00ce1a6c34c8b53190e2d92004c0130006002c137980101e616fc3a281ad09860b4c052800d003a05e410b869b0d321a54ad4800917462e741fc83a51c3a082c4bf401b8016000c00e826d000a5bec00980a5001a006c0138179042e00c41de964b0eb900c600681330025009e0099801001607541698003001a465426496ed16a5006e00582d30006007413681d505a25bec00d8753004e00b4033802b16ca16542c98b5312f22d5a015c0032df61d146438b530d3606846f28b550b2210140438b568037006c1e7919880370b4c001801d05a2004c185801b005a019c5ad84c909962d4c5a885951bca2d942c8840516aa021c103401b85a6002c001801d02f200ac2648b750b2a2e8c2c8827f04f22e32002c005092e002a002c00b13fe006c00687450566001200dc0270062000c0068b5f05a2007403383b7003500c61c9800a805b0034001801d16b20b4c68c402b801a000c00e8b9905a638ea014c0030e8a) (q (ReplayFast.packedGroup 5 0xd41bc804f00ce39d42cb802b008900be0118005007200bc17d874b2a5205dc1bc811d009e4e2c024402f8046014c0f38050800b008c2c6826d00ae00cc002802f0b2616540278063008e49b422d88ad264a29aca994033806a16342c980070066008c022804f00ae09b42ca806301c2011a029d321000d00d600383ad006a0c040034035800e0034a4d9439006901362c68066809701dc006805903aa05aa012c04b076e0eb4006802501d9012e1b2800880371c9403340118022006a001c69d0005010e025801a803f1a7400f40258d3a009201ec69d050100ee06b801a806f01ec00d40358d3a055200cc69d003100ce029801a802b005400d40018002006a018c88f003500b634e865e8057144400d40298d3a5f2a013c69d0da90086331801a803b1a7430b40138d92006a008c01700a60052001c3b50026004493d800300c10046b1d87250e96029408992cd299e522c07f80690c6618ec04f803507ba00440608a3680270074a67948b2fba004c001801b0b2a06ac27389b700e6365c6c5401daa660074001927b310a01cc00981ab2c3a039c624401d800649ec2ab9885187e01cc00981ab2c3a4a4c624400380ca009c12b93430e4a0ed42c982912a16000c136802105ce06f40e081ab0052007406a8299007a54ac9b58c3e80530a4466f959506c60c8a013c02105220e2403540218b260a44b14950b0036007c010806b007a339c59683b901210096148821280431c94038401b8046006c1bc802906fe010a00dc01b004216540154021808600840148037009a1d3a010c021004a06240134025806e13e400d85950056010c38e823d03aa01e44e0401b804205dc01b8031003600ac012887d004d009601281890041006e00d858d004d006e018803700b6010c0ea98ff269221a400d4025806200840bb8037005200b4013845b11c62184432885b11a22cd4015805b004a00ec93686a8804b0eec01b80e502c2000c012402d805200dc021874f0b1a01340154021804200ac3928037077616540188065114e01b4016807905ce101c0199242803754c400d4021804200a401b805b0086013613c801a80430eb4aa79343005a095c03e802080674e1cb6a8427084a00cc041979d137e042200ec01d20ad012e06b86968047008c0268391072e00bc0259833072a290c5258a53297a22ec9a4940d04110136011804d306601340258023072a0e5c11e8a471496294c0a781cd14ae023c0298065018501361c88397005d012e0118391072e00bcc578395072e291c1ca83970096161c524404b80ea0e541cb8023072200bc0258a570436294a025c0a501e1008e1cb8006803b) (ReplayFast.packedGroup 4 0x280030002000c00b82f9000e22f4558805f00124b9c00880670075002600b82f9000e22f4ad080f706c20cc41208ab1010a017c001800b009a00540048c61007e127a005c0430011000e005801705f2001c19888bd04820d84001800d04da00240ff800f1562017cad08085005203dc08f400f8082032c608400b802e0be40038331117a642c0058003001a0024020833303fe09f40138da3033e36ea005d90b0001001e0058003000e09b4025800b001a001c00b815b001e00fc68a400f8016000c0068007175a00fc3e54003802e1b5c990981903120de4001817700ce00f400f85fd0031002e00080078016001c0108014800f002c31992e7156205a4b2a805501d24b4448981b3001e00349688ab12caa021400b82f900122e9ca19801d000e06a4046400b82d206cc00782d70015003e0b48ab12caa0214968815f001214e436b400b802e002c00786d907761d52007c017001e002c00992d115625954042805505f2006c01281a92866008a00dc135022e53bc004401383f2079401283488017005c0078ab12caa015407492d1010a004c00581fb003600da009c01700560eec1d6806700262f3c004402ba596045c00d8030804700b4003c9a703361a82002c007004600142db8056800b008c0028039005e01cc1d3855f007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39961 : (runProg 6 (evenMask 217) (s39961,get4 s39961 0) p39961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39961 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z6795,(R u1 Z4 1)⟩,⟨Z911,Z4644,Z7673,Z911⟩,⟨(R Z1763 u106 106),Z5266,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2691,(R Z5782 u106 106),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z172 68),Z3787,Z7056,(R u68 Z172 68)⟩,⟨Z1118,(R (R Z4792 u78 78) u112 112),Z1118,Z1118⟩,⟨Z1951,Z5371,Z1951,Z1951⟩,⟨(R u53 Z2819 53),(R Z5863 u124 124),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4013 u78 78),Z7272,(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4883 u78 78) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2125 121),(R Z5550 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),Z6214,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4298,(R Z7457 u46 46),(R u79 Z637 79)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5149 u106 106),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z5697,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z6514,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3649,Z6869,(R u65 Z23 65)⟩,⟨Z970,(R Z4698 u124 124),Z7725,Z970⟩,⟨Z1814,Z5286,Z1814,Z1814⟩,⟨(R u53 Z2728 53),Z5805,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,Z7080,(R u65 Z219 65)⟩,⟨Z1153,(R (R Z4823 u78 78) u124 124),Z1153,Z1153⟩,⟨Z1975,(R Z5390 u112 112),Z1975,Z1975⟩,⟨Z2878,Z5978,Z2878,Z2878⟩⟩,⟨⟨Z450,(R (R Z4040 u78 78) u124 124),Z7338,Z450⟩,⟨Z1328,(R Z4899 u78 78),Z1328,Z1328⟩,⟨(R Z2212 u47 47),(R Z5566 u112 112),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3036 121),(R Z6292 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4398,(R Z7484 u46 46),(R u30 Z666 30)⟩,⟨Z1553,(R Z5169 u124 124),Z1553,Z1553⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5716 u106 106),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3373,Z6634,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3707,Z6911,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4754 u78 78),(R (R Z7814 u46 46) u64 64),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z5308,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R Z5822 u112 112),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3876,Z7122,(R Z302 u15 15)⟩,⟨Z1179,(R Z4851 u78 78),Z1179,Z1179⟩,⟨Z2026,Z5411,Z2026,Z2026⟩,⟨Z2905,Z6050,Z2905,Z2905⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4164 u112 112),(R (R Z7394 u46 46) u64 64),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1376 91),Z5077,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2245,(R Z5584 u124 124),Z2245,Z2245⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6358,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4514 u106 106),Z7559,(R u111 (R u79 Z746 79) 111)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5191 u124 124),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2607,Z5745,Z2607,Z2607⟩,⟨Z3428,Z6713,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3737,Z6976,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R Z4774 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z5352,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2781 117),(R (R Z5844 u112 112) u124 124),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3982 u78 78),(R Z7172 u64 64),(R u4 Z351 4)⟩,⟨(R Z1229 u96 96),(R (R Z4867 u78 78) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2066,(R Z5532 u106 106),Z2066,Z2066⟩,⟨(R u121 Z2932 121),Z6126,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4240,Z7423,(R u68 Z574 68)⟩,⟨(R u91 Z1423 91),(R Z5112 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5672,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6442,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4571 u106 106),Z7634,(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5228 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,(R (R Z5765 u106 106) u124 124),Z2662,Z2662⟩,⟨Z3496,Z6764,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,Z6820,(R u1 Z9 1)⟩,⟨Z916,(R Z4660 u112 112),(R Z7681 u64 64),Z916⟩,⟨Z1787,(R Z5273 u106 106),Z1787,Z1787⟩,⟨Z2704,(R (R Z5786 u106 106) u124 124),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z176 1),Z3800,Z7063,(R u1 Z176 1)⟩,⟨Z1125,(R (R Z4796 u78 78) u124 124),Z1125,Z1125⟩,⟨Z1957,(R (R Z5375 u106 106) u112 112),Z1957,Z1957⟩,⟨(R u117 Z2833 117),(R Z5867 u124 124),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4022 u78 78) u112 112),Z7296,(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z4887 u78 78) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,Z5554,Z2138,Z2138⟩,⟨(R u57 Z2954 57),Z6238,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4308,Z7463,(R u79 Z641 79)⟩,⟨(R u30 Z1509 30),(R Z5155 u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u111 Z2441 111),(R Z5702 u124 124),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3325,Z6570,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,Z6876,(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z4705,Z7777,(R u4 Z980 4)⟩,⟨Z1818,Z5290,Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z5809,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z3854,Z7087,Z249⟩,⟨Z1157,(R (R Z4839 u78 78) u106 106),Z1157,Z1157⟩,⟨(R Z1998 u47 47),(R Z5394 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2884 u64 64),Z5998,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z466,(R Z4048 u78 78),Z7347,Z466⟩,⟨(R Z1335 u94 94),(R Z4903 u78 78),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u111 Z2220 111),(R Z5570 u112 112),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6306,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4412 u124 124),Z7501,(R u79 Z734 79)⟩,⟨Z1568,(R (R Z5175 u112 112) u124 124),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5722 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,(R Z6658 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3713,Z6933,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4759 u78 78),Z7835,(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),Z5312,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z5829 u124 124),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z321 79),Z3881,Z7140,(R u79 Z321 79)⟩,⟨(R u32 Z1184 32),(R Z4855 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2038,(R Z5416 u124 124),Z2038,Z2038⟩,⟨Z2909,Z6074,Z2909,Z2909⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4178 u124 124),Z7400,(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1388 91),Z5082,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2259,Z5654,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6378,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4538,Z7567,(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1614 32),(R Z5198 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2611,Z5749,Z2611,Z2611⟩,⟨Z3445,(R Z6727 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,(R Z7008 u64 64),(R u68 Z160 68)⟩,⟨Z1077,(R Z4778 u78 78),Z1077,Z1077⟩,⟨(R u117 Z1909 117),(R Z5356 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),(R Z5849 u112 112),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3986 u78 78),Z7191,(R u68 Z365 68)⟩,⟨(R Z1233 u96 96),(R Z4871 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2078 u112 112),Z5537,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2937 121),Z6150,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4258,(R Z7430 u46 46),(R u68 Z583 68)⟩,⟨(R u30 Z1453 30),Z5129,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u111 Z2322 111),Z5678,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R Z3237 u47 47),Z6462,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4584 u106 106),Z7641,(R u65 Z849 65)⟩,⟨Z1720,(R Z5232 u124 124),Z1720,Z1720⟩,⟨Z2668,(R (R Z5769 u106 106) u112 112),Z2668,Z2668⟩,⟨Z3503,Z6774,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R Z6828 u64 64),(R u1 Z14 1)⟩,⟨Z940,Z4674,Z7700,Z940⟩,⟨Z1792,Z5277,Z1792,Z1792⟩,⟨Z2715,(R Z5793 u124 124),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z202 65),Z3808,Z7069,(R u65 Z202 65)⟩,⟨Z1129,(R Z4815 u78 78),Z1129,Z1129⟩,⟨Z1965,(R (R Z5379 u106 106) u124 124),Z1965,Z1965⟩,⟨(R u117 Z2843 117),Z5871,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4028 u78 78),(R Z7303 u46 46),(R u65 Z424 65)⟩,⟨(R u30 Z1294 30),(R (R Z4891 u78 78) u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2158 u46 46),Z5558,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2979 121),Z6258,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z653,Z4380,(R Z7473 u64 64),Z653⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5161,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z5706 u124 124),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3341,(R Z6597 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z6886,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R Z4721 u124 124),(R Z7787 u46 46),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5298,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z5813,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,Z3861,Z7098,Z264⟩,⟨Z1163,(R Z4843 u78 78),Z1163,Z1163⟩,⟨(R u111 Z2008 111),(R Z5398 u112 112),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2893,(R Z6014 u46 46),Z2893,Z2893⟩⟩,⟨⟨(R Z490 u106 106),Z4134,(R Z7366 u46 46),(R Z490 u106 106)⟩,⟨(R Z1339 u94 94),Z5064,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u111 Z2226 111),Z5576,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3072,Z6326,Z3072,Z3072⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4420,Z7510,(R u111 (R u79 Z738 79) 111)⟩,⟨(R u79 Z1593 79),(R Z5180 u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5730,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,Z6682,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3721,Z6940,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4764 u78 78),(R Z7844 u46 46),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z5331,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),Z5833,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,Z3885,(R Z7159 u46 46),Z334⟩,⟨(R u32 Z1191 32),(R (R Z4859 u78 78) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2047,Z5523,Z2047,Z2047⟩,⟨(R u57 Z2917 57),Z6094,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4198,(R Z7407 u46 46),(R u4 Z554 4)⟩,⟨(R u91 Z1392 91),Z5103,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2267,(R Z5664 u106 106),Z2267,Z2267⟩,⟨Z3196,(R Z6398 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z771,(R Z4554 u106 106),Z7576,Z771⟩,⟨(R u32 Z1623 32),Z5203,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2635,(R (R Z5754 u106 106) u112 112),Z2635,Z2635⟩,⟨Z3471,Z6736,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3762,(R Z7027 u46 46),(R u68 Z164 68)⟩,⟨(R u30 Z1090 30),(R Z4782 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u117 Z1917 117),Z5361,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),(R Z5854 u124 124),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3994 u78 78),(R Z7198 u46 46),(R u68 Z372 68)⟩,⟨(R u57 Z1244 57),(R Z4875 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,Z5541,Z2083,Z2083⟩,⟨(R u121 Z2942 121),Z6170,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4270,Z7438,(R u68 Z590 68)⟩,⟨Z1490,(R Z5138 u106 106),Z1490,Z1490⟩,⟨(R u111 Z2336 111),Z5683,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3246,(R Z6478 u46 46),Z3246,Z3246⟩⟩,⟨⟨Z885,Z4604,(R Z7656 u46 46),Z885⟩,⟨Z1735,(R Z5248 u106 106),Z1735,Z1735⟩,⟨Z2674,(R Z5774 u106 106),Z2674,Z2674⟩,⟨Z3538,Z6781,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z6851,(R u1 Z18 1)⟩,⟨(R u91 Z954 91),Z4686,(R Z7717 u64 64),(R u91 Z954 91)⟩,⟨Z1803,(R Z5282 u124 124),Z1803,Z1803⟩,⟨(R u53 Z2721 53),(R Z5800 u112 112),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,Z7074,(R u65 Z212 65)⟩,⟨Z1137,(R (R Z4819 u78 78) u112 112),Z1137,Z1137⟩,⟨Z1970,(R Z5383 u112 112),Z1970,Z1970⟩,⟨(R u117 Z2847 117),Z5962,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4036 u78 78),Z7327,(R u65 Z431 65)⟩,⟨Z1302,(R (R Z4895 u78 78) u124 124),Z1302,Z1302⟩,⟨(R Z2162 u46 46),Z5562,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3002 57),Z6274,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u30 Z658 30),Z4388,(R Z7478 u64 64),(R u30 Z658 30)⟩,⟨(R u30 Z1517 30),(R Z5165 u112 112),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2472,(R Z5711 u106 106),Z2472,Z2472⟩,⟨Z3355,(R Z6614 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3691,Z6893,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z4730,Z7803,(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R Z5304 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z5817 u112 112),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z277,Z3868,Z7112,Z277⟩,⟨Z1174,(R Z4847 u78 78),Z1174,Z1174⟩,⟨(R u111 Z2014 111),(R Z5405 u124 124),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2900,Z6034,Z2900,Z2900⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4151 u106 106),(R Z7387 u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1372 91),Z5071,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2235,Z5580,Z2235,Z2235⟩,⟨(R Z3077 u64 64),(R Z6346 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4498,(R Z7521 u64 64),(R u79 Z742 79)⟩,⟨(R u91 Z1597 91),(R Z5187 u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2582,Z5741,Z2582,Z2582⟩,⟨Z3422,(R (R Z6697 u46 46) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3729,Z6946,(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R Z4768 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),Z5336,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R Z5838 u112 112),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3978 u78 78),Z7165,(R u4 Z341 4)⟩,⟨Z1212,(R (R Z4863 u78 78) u106 106),Z1212,Z1212⟩,⟨Z2055,Z5528,Z2055,Z2055⟩,⟨(R u57 Z2928 57),Z6110,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4220,Z7414,(R u4 Z561 4)⟩,⟨(R u32 Z1412 32),Z5107,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5668 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3207 u94 94),Z6422,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4562 u106 106) u112 112),Z7606,(R u32 Z778 32)⟩,⟨(R u65 Z1689 65),Z5224,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R (R Z5758 u106 106) u124 124),Z2658,Z2658⟩,⟨Z3489,(R Z6744 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,Z7041,(R u68 Z168 68)⟩,⟨Z1105,(R Z4788 u78 78),Z1105,Z1105⟩,⟨(R Z1945 u46 46),Z5365,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),Z5859,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4009 u78 78) u106 106),Z7233,(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4879 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2095 57),(R Z5545 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,Z6186,Z2946,Z2946⟩⟩,⟨⟨Z609,Z4282,(R Z7443 u64 64),Z609⟩,⟨Z1499,Z5144,Z1499,Z1499⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z5691 u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z6492 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z895,Z4616,(R Z7663 u46 46),Z895⟩,⟨Z1750,(R Z5258 u106 106),Z1750,Z1750⟩,⟨Z2680,(R Z5778 u106 106),Z2680,Z2680⟩,⟨Z3550,Z6788,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z6801,(R u1 Z5 1)⟩,⟨Z913,(R Z4652 u112 112),(R Z7677 u64 64),Z913⟩,⟨(R Z1764 u106 106),(R Z5268 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2692,(R (R Z5783 u106 106) u124 124),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z173 68),Z3789,Z7057,(R u68 Z173 68)⟩,⟨Z1121,(R Z4793 u78 78),Z1121,Z1121⟩,⟨Z1952,Z5372,Z1952,Z1952⟩,⟨(R u53 Z2820 53),Z5864,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4015 u78 78),Z7273,(R u1 Z395 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4884 u78 78) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2126 121),Z5551,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2951 57),(R Z6218 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4300,Z7459,(R u79 Z638 79)⟩,⟨(R u30 Z1505 30),(R (R Z5150 u106 106) u112 112),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u111 Z2438 111),(R Z5699 u124 124),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z6518 u46 46),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3651,(R Z6870 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4701,(R Z7726 u64 64),(R u4 Z973 4)⟩,⟨Z1815,Z5287,Z1815,Z1815⟩,⟨(R u53 Z2729 53),Z5806,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3835,(R Z7081 u64 64),Z225⟩,⟨Z1154,(R Z4824 u78 78),Z1154,Z1154⟩,⟨Z1977,Z5391,Z1977,Z1977⟩,⟨(R Z2880 u64 64),Z5982,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z459,(R Z4042 u78 78),(R Z7339 u46 46),Z459⟩,⟨Z1329,(R Z4900 u78 78),Z1329,Z1329⟩,⟨Z2213,(R Z5567 u112 112),Z2213,Z2213⟩,⟨(R u121 Z3037 121),Z6294,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u30 Z669 30),Z4406,(R (R Z7485 u46 46) u64 64),(R u30 Z669 30)⟩,⟨(R u32 Z1555 32),Z5171,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5719,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3375,(R Z6638 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3708,Z6926,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4756 u78 78),(R Z7826 u64 64),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5309,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),Z5823,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3877,Z7123,(R Z303 u15 15)⟩,⟨Z1180,(R (R Z4852 u78 78) u112 112),Z1180,Z1180⟩,⟨Z2030,(R Z5412 u124 124),Z2030,Z2030⟩,⟨Z2906,Z6054,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z526 79),Z4166,(R Z7397 u64 64),(R u79 Z526 79)⟩,⟨(R u91 Z1377 91),Z5079,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2248,(R Z5585 u124 124),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6366,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4515 u106 106),(R Z7560 u64 64),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5192,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2608,Z5746,Z2608,Z2608⟩,⟨Z3430,Z6716,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3738,Z6977,(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z4775 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R Z5353 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2782 117),(R Z5845 u112 112),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3983 u78 78),Z7179,(R u4 Z352 4)⟩,⟨(R Z1230 u96 96),(R Z4868 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2068,Z5533,Z2068,Z2068⟩,⟨(R u121 Z2933 121),Z6138,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4242 u124 124),Z7425,(R u68 Z577 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5113,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5673 u112 112),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3233 u64 64),(R Z6446 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4574 u106 106),Z7637,(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5229,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,(R Z5766 u106 106),Z2665,Z2665⟩,⟨Z3498,Z6767,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z6824,(R u1 Z11 1)⟩,⟨Z917,(R (R Z4662 u112 112) u124 124),(R (R Z7684 u46 46) u64 64),Z917⟩,⟨Z1788,(R (R Z5274 u106 106) u124 124),Z1788,Z1788⟩,⟨Z2705,(R (R Z5787 u106 106) u124 124),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z180 1),Z3801,(R Z7064 u46 46),(R u1 Z180 1)⟩,⟨(R Z1126 u94 94),(R Z4797 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1959,(R Z5376 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2834 117),Z5868,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4024 u78 78) u112 112),Z7298,(R u65 Z418 65)⟩,⟨Z1288,(R (R Z4888 u78 78) u112 112),Z1288,Z1288⟩,⟨Z2145,Z5555,Z2145,Z2145⟩,⟨(R u57 Z2955 57),Z6242,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z644,Z4310,(R Z7464 u46 46),Z644⟩,⟨(R u30 Z1510 30),(R Z5156 u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z5703,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3331,Z6578,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R Z6877 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z4707,Z7782,(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5294 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z5810,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,Z3858,(R Z7091 u46 46),Z250⟩,⟨Z1158,(R Z4840 u78 78),Z1158,Z1158⟩,⟨(R Z2001 u47 47),Z5395,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2885 u64 64),Z6002,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z469,Z4122,Z7348,Z469⟩,⟨(R Z1336 u94 94),Z5059,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u111 Z2221 111),(R Z5571 u112 112),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6314,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4414,Z7506,(R u111 (R u79 Z735 79) 111)⟩,⟨(R u91 Z1590 91),(R Z5176 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5723,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,Z6666,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3716,Z6934,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R Z4760 u78 78),(R Z7836 u64 64),Z1023⟩,⟨(R u68 Z1860 68),Z5328,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z5830,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z323,Z3882,(R Z7141 u46 46),Z323⟩,⟨Z1186,(R (R Z4856 u78 78) u124 124),Z1186,Z1186⟩,⟨Z2044,Z5417,Z2044,Z2044⟩,⟨Z2910,Z6078,Z2910,Z2910⟩⟩,⟨⟨Z546,Z4182,Z7402,Z546⟩,⟨(R u91 Z1389 91),Z5084,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2261,Z5655,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6382,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4540,Z7570,(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5199,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2613,(R Z5750 u124 124),Z2613,Z2613⟩,⟨Z3446,Z6732,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,Z7011,(R u68 Z161 68)⟩,⟨Z1082,(R Z4779 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1911 117),Z5357,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2786 117),(R (R Z5850 u112 112) u124 124),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3987 u78 78),Z7193,(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),(R Z4872 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2080 u112 112),Z5538,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2938 121),(R Z6154 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4265,(R Z7433 u64 64),(R u68 Z586 68)⟩,⟨(R u30 Z1455 30),Z5130,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u111 Z2323 111),Z5679,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u111 Z3243 111),Z6470,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z859,(R Z4596 u112 112),(R Z7642 u64 64),Z859⟩,⟨Z1726,Z5233,Z1726,Z1726⟩,⟨Z2670,(R (R (R Z5771 u106 106) u112 112) u124 124),Z2670,Z2670⟩,⟨Z3505,(R Z6775 u46 46),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,Z6830,(R u1 Z15 1)⟩,⟨(R Z941 u27 27),Z4676,(R Z7701 u46 46),(R Z941 u27 27)⟩,⟨Z1796,(R Z5278 u112 112),Z1796,Z1796⟩,⟨(R Z2716 u124 124),Z5794,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3823,Z7070,(R u65 Z206 65)⟩,⟨Z1132,(R (R Z4816 u78 78) u106 106),Z1132,Z1132⟩,⟨Z1966,(R Z5380 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2844 117),(R Z5872 u124 124),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4031 u78 78),Z7305,(R u65 Z427 65)⟩,⟨Z1296,(R Z4892 u78 78),Z1296,Z1296⟩,⟨(R Z2159 u46 46),(R Z5559 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2981 121),Z6262,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z654,(R Z4382 u106 106),Z7474,Z654⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5162 u124 124),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z5707,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3351,Z6602,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,Z6888,(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R Z4722 u124 124),Z7789,(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z5301,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z5814 u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z270,Z3862,Z7101,Z270⟩,⟨Z1164,(R Z4844 u78 78),Z1164,Z1164⟩,⟨Z2010,(R Z5399 u112 112),Z2010,Z2010⟩,⟨Z2894,Z6022,Z2894,Z2894⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4142,Z7372,(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1340 u94 94),Z5065,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2230,Z5577,Z2230,Z2230⟩,⟨(R Z3073 u64 64),Z6330,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z739 79),Z4478,(R Z7511 u64 64),(R u79 Z739 79)⟩,⟨Z1594,Z5182,Z1594,Z1594⟩,⟨Z2560,(R (R Z5735 u112 112) u124 124),Z2560,Z2560⟩,⟨Z3413,(R Z6685 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3722,Z6941,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4765 u78 78) u124 124),(R (R Z7845 u46 46) u64 64),(R u117 Z1053 117)⟩,⟨Z1865,Z5332,Z1865,Z1865⟩,⟨(R u53 Z2758 53),Z5834,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,Z7161,(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),(R (R Z4860 u78 78) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2050,Z5524,Z2050,Z2050⟩,⟨(R u57 Z2921 57),(R Z6098 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4206,(R Z7410 u64 64),(R u4 Z555 4)⟩,⟨(R u91 Z1393 91),Z5104,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z5665 u106 106) u112 112),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3198,Z6402,Z3198,Z3198⟩⟩,⟨⟨Z773,(R Z4555 u106 106),(R Z7577 u64 64),Z773⟩,⟨(R (R u32 Z1631 32) u64 64),Z5204,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2639,(R Z5755 u106 106),Z2639,Z2639⟩,⟨Z3472,Z6737,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R Z7030 u64 64),(R u68 Z165 68)⟩,⟨(R u30 Z1093 30),(R Z4783 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1919,Z5362,Z1919,Z1919⟩,⟨Z2806,Z5855,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),(R Z3996 u78 78),(R Z7201 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1253 57),(R (R Z4876 u78 78) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),(R Z5542 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2943 121),Z6174,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4274 u106 106),Z7439,(R u68 Z592 68)⟩,⟨(R Z1495 u94 94),Z5139,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2346,Z5685,Z2346,Z2346⟩,⟨(R u111 Z3247 111),Z6486,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z887,(R Z4610 u124 124),(R Z7659 u64 64),Z887⟩,⟨Z1736,Z5249,Z1736,Z1736⟩,⟨Z2675,(R Z5775 u106 106),Z2675,Z2675⟩,⟨Z3540,Z6782,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z6852 u46 46),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),Z4691,(R Z7719 u46 46),(R u91 Z958 91)⟩,⟨Z1805,Z5283,Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z5802,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3829,Z7076,(R u65 Z213 65)⟩,⟨Z1146,(R Z4820 u78 78),Z1146,Z1146⟩,⟨Z1971,(R Z5387 u124 124),Z1971,Z1971⟩,⟨(R u117 Z2848 117),Z5966,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z436,(R (R Z4037 u78 78) u124 124),Z7332,Z436⟩,⟨(R u30 Z1305 30),(R Z4896 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2189,(R Z5563 u124 124),Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R Z6278 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u30 Z660 30),Z4392,(R Z7479 u46 46),(R u30 Z660 30)⟩,⟨(R u30 Z1518 30),Z5166,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5713 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3357,Z6622,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3692,(R Z6897 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z4732,Z7806,(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z5305,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z5819 u112 112),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3873,Z7113,(R Z279 u78 78)⟩,⟨Z1176,(R Z4848 u78 78),Z1176,Z1176⟩,⟨(R u111 Z2018 111),Z5406,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2902,Z6038,Z2902,Z2902⟩⟩,⟨⟨(R Z515 u15 15),Z4158,(R Z7388 u46 46),(R Z515 u15 15)⟩,⟨(R u91 Z1373 91),Z5072,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2239,(R Z5581 u124 124),Z2239,Z2239⟩,⟨(R Z3078 u64 64),(R Z6348 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4502 u124 124),Z7540,(R u79 Z743 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5188,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2585,Z5742,Z2585,Z2585⟩,⟨Z3424,(R (R Z6698 u46 46) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3732,Z6947,(R u4 Z148 4)⟩,⟨(R u117 Z1062 117),(R Z4770 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R Z5337 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),(R Z5839 u112 112),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3979 u78 78),(R Z7166 u64 64),(R u4 Z345 4)⟩,⟨Z1218,(R (R Z4864 u78 78) u106 106),Z1218,Z1218⟩,⟨Z2056,(R Z5529 u124 124),Z2056,Z2056⟩,⟨(R u57 Z2929 57),Z6114,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4226 u112 112),Z7417,(R u4 Z563 4)⟩,⟨(R u32 Z1413 32),(R Z5108 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5669 u106 106) u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3208 u94 94),Z6426,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4563 u106 106) u112 112),Z7607,(R Z780 u15 15)⟩,⟨(R u65 Z1692 65),(R Z5225 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R Z5759 u106 106),Z2659,Z2659⟩,⟨Z3491,Z6746,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,Z7042,(R u68 Z169 68)⟩,⟨Z1108,(R (R Z4789 u78 78) u106 106),Z1108,Z1108⟩,⟨Z1947,(R Z5366 u112 112),Z1947,Z1947⟩,⟨(R u53 Z2810 53),(R Z5860 u124 124),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z384,(R (R Z4010 u78 78) u106 106),(R Z7237 u64 64),Z384⟩,⟨(R u121 Z1268 121),(R (R Z4880 u78 78) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),(R Z5546 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2947 57),Z6202,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z619,(R Z4286 u112 112),Z7454,Z619⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5145 u124 124),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z5692 u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R (R Z3312 u96 96) u124 124),Z6502,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z899,(R Z4622 u112 112),(R Z7666 u64 64),Z899⟩,⟨(R Z1760 u106 106),Z5260,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2681,(R Z5779 u106 106),Z2681,Z2681⟩,⟨Z3559,(R Z6789 u46 46),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z6809,(R u1 Z7 1)⟩,⟨Z914,(R Z4656 u112 112),(R Z7678 u46 46),Z914⟩,⟨Z1765,(R (R Z5270 u106 106) u112 112),Z1765,Z1765⟩,⟨Z2693,(R Z5784 u106 106),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z174 68),Z3795,Z7060,(R u68 Z174 68)⟩,⟨(R Z1123 u94 94),(R Z4794 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1954,(R Z5373 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2821 53),Z5865,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4016 u78 78),(R (R Z7289 u46 46) u64 64),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4885 u78 78) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2128 121),(R Z5552 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2952 57),Z6226,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4302 u124 124),(R Z7460 u64 64),(R u79 Z639 79)⟩,⟨(R u30 Z1506 30),(R Z5153 u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u111 Z2439 111),Z5700,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3319,Z6526,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3671,(R Z6873 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4702,(R Z7728 u46 46),(R u4 Z976 4)⟩,⟨Z1816,Z5288,Z1816,Z1816⟩,⟨(R u53 Z2731 53),Z5807,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,Z3837,Z7083,Z228⟩,⟨Z1155,(R Z4825 u78 78),Z1155,Z1155⟩,⟨Z1984,Z5392,Z1984,Z1984⟩,⟨(R Z2881 u64 64),Z5986,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z461,(R Z4044 u78 78),(R Z7342 u64 64),Z461⟩,⟨Z1330,(R (R Z4901 u78 78) u124 124),Z1330,Z1330⟩,⟨(R Z2215 u47 47),(R Z5568 u112 112),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6298,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4408,(R Z7488 u64 64),(R u79 Z732 79)⟩,⟨(R u32 Z1557 32),(R Z5172 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2507,Z5720,Z2507,Z2507⟩,⟨Z3376,Z6646,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3710,Z6927,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4757 u78 78),(R (R Z7829 u46 46) u64 64),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),(R Z5310 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z5826,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3878,(R Z7127 u64 64),(R Z306 u15 15)⟩,⟨Z1181,(R Z4853 u78 78),Z1181,Z1181⟩,⟨Z2032,Z5413,Z2032,Z2032⟩,⟨Z2907,Z6058,Z2907,Z2907⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4174,Z7398,(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1384 91),Z5080,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2249,Z5586,Z2249,Z2249⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6370,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4520,(R Z7562 u46 46),(R u79 Z748 79)⟩,⟨(R u32 Z1611 32),Z5194,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2609,(R Z5747 u124 124),Z2609,Z2609⟩,⟨Z3441,Z6718,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3739,(R Z6978 u46 46),(R u4 Z157 4)⟩,⟨Z1070,(R Z4776 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1905 117),Z5354,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2783 117),(R Z5846 u112 112),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3984 u78 78),Z7182,(R u4 Z353 4)⟩,⟨Z1231,(R (R Z4869 u78 78) u112 112),Z1231,Z1231⟩,⟨Z2072,(R Z5535 u112 112),Z2072,Z2072⟩,⟨(R u121 Z2934 121),Z6142,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4246,Z7428,(R u68 Z580 68)⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u47 47),Z5676,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6450,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4578 u106 106) u124 124),Z7638,(R u65 Z840 65)⟩,⟨Z1706,Z5230,Z1706,Z1706⟩,⟨Z2666,(R Z5767 u106 106),Z2666,Z2666⟩,⟨Z3500,Z6768,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R Z6825 u46 46),(R u1 Z12 1)⟩,⟨Z924,(R Z4666 u112 112),(R Z7687 u64 64),Z924⟩,⟨Z1789,(R Z5275 u106 106),Z1789,Z1789⟩,⟨(R Z2713 u124 124),(R Z5788 u106 106),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3803,Z7066,(R u1 Z186 1)⟩,⟨(R Z1127 u94 94),(R Z4798 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1961,(R Z5377 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2835 117),(R Z5869 u124 124),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4026 u78 78),Z7301,(R u65 Z421 65)⟩,⟨Z1290,(R Z4889 u78 78),Z1290,Z1290⟩,⟨Z2151,(R Z5556 u124 124),Z2151,Z2151⟩,⟨(R u57 Z2956 57),Z6246,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z645,Z4374,(R Z7467 u64 64),Z645⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5157,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z5704,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3337,Z6582,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R (R Z6880 u46 46) u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),Z4714,(R Z7783 u46 46),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R Z5296 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R Z5811 u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,Z3859,(R Z7094 u64 64),Z251⟩,⟨Z1160,(R Z4841 u78 78),Z1160,Z1160⟩,⟨(R Z2003 u47 47),Z5396,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2890,Z6006,Z2890,Z2890⟩⟩,⟨⟨(R Z487 u78 78),Z4124,(R Z7349 u46 46),(R Z487 u78 78)⟩,⟨(R Z1337 u94 94),Z5062,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u111 Z2222 111),(R Z5574 u124 124),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3060,Z6318,Z3060,Z3060⟩⟩,⟨⟨(R u79 Z736 79),Z4416,Z7507,(R u79 Z736 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5177 u112 112),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5728,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,(R Z6670 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3718,Z6935,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4761 u78 78) u112 112),(R Z7838 u46 46),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z5329,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),Z5831,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3883,Z7147,(R u79 Z327 79)⟩,⟨(R u32 Z1187 32),(R Z4857 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2045,Z5521,Z2045,Z2045⟩,⟨Z2911,Z6082,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z548 4),Z4184,Z7403,(R u4 Z548 4)⟩,⟨(R u91 Z1390 91),Z5086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2264,Z5661,Z2264,Z2264⟩,⟨Z3158,(R Z6386 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z752 79),(R Z4542 u124 124),Z7572,(R u79 Z752 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5200,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2623,(R Z5751 u124 124),Z2623,Z2623⟩,⟨Z3469,Z6733,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3760,(R Z7023 u46 46),(R u68 Z162 68)⟩,⟨(R u30 Z1087 30),(R Z4780 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u117 Z1913 117),Z5359,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R (R Z5851 u112 112) u124 124),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3988 u78 78),Z7195,(R u68 Z367 68)⟩,⟨Z1235,(R (R Z4873 u78 78) u124 124),Z1235,Z1235⟩,⟨(R Z2081 u112 112),(R Z5539 u124 124),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2939 121),Z6162,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4266,Z7435,(R u68 Z587 68)⟩,⟨Z1459,(R Z5131 u112 112),Z1459,Z1459⟩,⟨(R u111 Z2325 111),(R Z5680 u112 112),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3244,Z6473,Z3244,Z3244⟩⟩,⟨⟨Z864,Z4600,Z7654,Z864⟩,⟨Z1729,Z5234,Z1729,Z1729⟩,⟨Z2671,(R (R Z5772 u106 106) u112 112),Z2671,Z2671⟩,⟨Z3531,(R Z6778 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R Z6835 u46 46),(R u1 Z16 1)⟩,⟨(R Z942 u27 27),Z4678,(R Z7704 u64 64),(R Z942 u27 27)⟩,⟨Z1799,Z5279,Z1799,Z1799⟩,⟨(R Z2717 u124 124),(R Z5796 u112 112),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3826,Z7071,(R u65 Z207 65)⟩,⟨Z1134,(R Z4817 u78 78),Z1134,Z1134⟩,⟨Z1968,(R Z5381 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2845 117),Z5954,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4032 u78 78),(R Z7306 u64 64),(R u65 Z428 65)⟩,⟨(R u30 Z1299 30),(R Z4893 u78 78),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2160,Z5560,Z2160,Z2160⟩,⟨(R u57 Z3000 57),Z6266,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4384 u106 106),(R Z7475 u46 46),(R u30 Z655 30)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5163,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z5708 u106 106),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3352,Z6606,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z6889,(R u65 Z34 65)⟩,⟨(R u4 Z990 4),(R Z4723 u124 124),(R Z7790 u64 64),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z5302,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z5815 u124 124),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3863,Z7107,(R Z275 u78 78)⟩,⟨Z1167,(R Z4845 u78 78),Z1167,Z1167⟩,⟨(R u111 Z2011 111),(R Z5401 u112 112),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2895,(R Z6026 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4146,Z7378,(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1368 91),(R Z5066 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2232 111),(R Z5578 u124 124),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3074 u64 64),(R Z6334 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4480,(R Z7518 u46 46),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u79 Z1595 79),Z5183,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2576,(R Z5736 u112 112),Z2576,Z2576⟩,⟨Z3415,(R Z6686 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3725,(R Z6942 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4766 u78 78),(R Z7848 u64 64),(R u117 Z1056 117)⟩,⟨Z1871,(R Z5333 u112 112),Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z5835 u124 124),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3911,(R Z7162 u64 64),(R u4 Z339 4)⟩,⟨Z1205,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1205,Z1205⟩,⟨Z2052,(R Z5525 u112 112),Z2052,Z2052⟩,⟨(R u57 Z2922 57),Z6102,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4214 u106 106),Z7411,(R u4 Z557 4)⟩,⟨Z1394,(R Z5105 u106 106),Z1394,Z1394⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5666 u106 106),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3205,Z6406,Z3205,Z3205⟩⟩,⟨⟨(R u32 Z774 32),(R Z4558 u106 106),Z7586,(R u32 Z774 32)⟩,⟨Z1659,(R Z5205 u124 124),Z1659,Z1659⟩,⟨Z2647,(R Z5756 u106 106),Z2647,Z2647⟩,⟨Z3475,Z6739,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R (R Z7033 u46 46) u64 64),(R u68 Z166 68)⟩,⟨Z1099,(R Z4785 u78 78),Z1099,Z1099⟩,⟨Z1924,(R Z5363 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z5856,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4004 u78 78),Z7202,(R u68 Z377 68)⟩,⟨(R u57 Z1254 57),(R Z4877 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),(R Z5543 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2944 121),Z6178,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z595,Z4278,(R Z7440 u46 46),Z595⟩,⟨(R Z1496 u94 94),Z5140,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2382,(R Z5687 u112 112),Z2382,Z2382⟩,⟨Z3259,(R Z6489 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z888,Z4614,Z7661,Z888⟩,⟨Z1738,(R Z5251 u112 112),Z1738,Z1738⟩,⟨Z2677,(R (R Z5776 u106 106) u124 124),Z2677,Z2677⟩,⟨Z3545,Z6784,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z6855 u64 64),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),Z4694,(R Z7722 u64 64),(R u91 Z961 91)⟩,⟨Z1808,Z5284,Z1808,Z1808⟩,⟨(R u53 Z2725 53),Z5803,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3830,Z7077,(R u65 Z214 65)⟩,⟨Z1151,(R Z4821 u78 78),Z1151,Z1151⟩,⟨Z1973,Z5388,Z1973,Z1973⟩,⟨Z2859,Z5970,Z2859,Z2859⟩⟩,⟨⟨Z440,(R (R Z4038 u78 78) u124 124),Z7334,Z440⟩,⟨Z1316,(R Z4897 u78 78),Z1316,Z1316⟩,⟨Z2198,Z5564,Z2198,Z2198⟩,⟨(R u57 Z3011 57),Z6286,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z663,(R Z4394 u112 112),Z7481,Z663⟩,⟨(R u30 Z1519 30),Z5167,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5714 u106 106) u124 124),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3359,(R Z6626 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3694,Z6904,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4751 u78 78),Z7810,(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5306,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R (R Z5820 u112 112) u124 124),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3874,(R Z7114 u46 46),(R Z280 u78 78)⟩,⟨Z1177,(R (R Z4849 u78 78) u106 106),Z1177,Z1177⟩,⟨(R u111 Z2021 111),Z5407,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2903,Z6042,Z2903,Z2903⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4160,Z7390,(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1374 91),Z5074,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2242,Z5582,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6350,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4506,Z7541,(R u111 (R u79 Z744 79) 111)⟩,⟨(R u79 Z1599 79),Z5189,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2601,Z5743,Z2601,Z2601⟩,⟨Z3425,(R (R Z6700 u46 46) u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3733,Z6966,(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z4772 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),Z5338,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),(R Z5842 u112 112),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3980 u78 78),(R Z7168 u46 46),(R u4 Z346 4)⟩,⟨Z1221,(R (R (R Z4865 u78 78) u106 106) u124 124),Z1221,Z1221⟩,⟨Z2059,Z5530,Z2059,Z2059⟩,⟨(R u121 Z2930 121),Z6118,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4228 u112 112),Z7418,(R u4 Z564 4)⟩,⟨(R Z1418 u27 27),Z5109,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z5670 u106 106),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R Z3209 u94 94),Z6430,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4566 u106 106),Z7618,(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1694 65),Z5226,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,(R Z5760 u106 106),Z2660,Z2660⟩,⟨Z3493,(R Z6747 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3782,Z7044,(R u68 Z170 68)⟩,⟨Z1114,(R Z4790 u78 78),Z1114,Z1114⟩,⟨(R Z1948 u46 46),Z5369,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),(R Z5861 u124 124),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,(R (R Z4011 u78 78) u106 106),(R Z7247 u64 64),Z387⟩,⟨(R u121 Z1270 121),(R Z4881 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R (R Z5548 u106 106) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),Z6206,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4290,Z7455,(R Z620 u15 15)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5147,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R (R Z2398 u78 78) u112 112),Z5693,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z6506,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z901,Z4634,Z7668,Z901⟩,⟨Z1761,(R Z5261 u112 112),Z1761,Z1761⟩,⟨Z2683,(R (R Z5780 u106 106) u124 124),Z2683,Z2683⟩,⟨Z3585,Z6791,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,Z6818,(R u1 Z8 1)⟩,⟨Z915,(R Z4658 u112 112),Z7680,Z915⟩,⟨Z1782,(R Z5272 u106 106),Z1782,Z1782⟩,⟨Z2698,(R Z5785 u106 106),Z2698,Z2698⟩⟩,⟨⟨Z175,Z3799,Z7062,Z175⟩,⟨(R Z1124 u94 94),(R Z4795 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1955,(R Z5374 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2822 53),(R Z5866 u124 124),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4020 u78 78),Z7295,(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),Z5553,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2953 57),Z6234,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4306,Z7462,(R u79 Z640 79)⟩,⟨(R u30 Z1507 30),(R (R Z5154 u106 106) u124 124),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z5701,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3323,(R Z6530 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,(R Z6874 u46 46),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4703,(R (R Z7729 u46 46) u64 64),(R u4 Z978 4)⟩,⟨Z1817,(R Z5289 u124 124),Z1817,Z1817⟩,⟨(R u53 Z2735 53),(R Z5808 u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z3839,Z7084,Z248⟩,⟨Z1156,(R Z4838 u78 78),Z1156,Z1156⟩,⟨Z1990,Z5393,Z1990,Z1990⟩,⟨(R Z2883 u64 64),Z5994,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z462,(R Z4046 u78 78),Z7344,Z462⟩,⟨Z1334,(R (R Z4902 u78 78) u124 124),Z1334,Z1334⟩,⟨(R u111 Z2216 111),(R (R Z5569 u112 112) u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3039 121),Z6302,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4410 u124 124),Z7489,(R u79 Z733 79)⟩,⟨(R u32 Z1562 32),(R Z5174 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5721,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,Z6654,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3712,(R Z6928 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4758 u78 78) u106 106),(R Z7833 u46 46),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R Z5311 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),Z5828,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z310,Z3880,Z7139,Z310⟩,⟨Z1182,(R Z4854 u78 78),Z1182,Z1182⟩,⟨Z2033,Z5414,Z2033,Z2033⟩,⟨Z2908,Z6070,Z2908,Z2908⟩⟩,⟨⟨(R u91 Z535 91),Z4176,Z7399,(R u91 Z535 91)⟩,⟨(R u91 Z1385 91),(R Z5081 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2254,(R Z5653 u106 106),Z2254,Z2254⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6374,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4534,(R (R Z7563 u46 46) u64 64),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 Z1612 32),Z5197,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2610,Z5748,Z2610,Z2610⟩,⟨Z3443,Z6722,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R Z6981 u64 64),(R u4 Z158 4)⟩,⟨Z1076,(R (R Z4777 u78 78) u112 112),Z1076,Z1076⟩,⟨(R u117 Z1907 117),Z5355,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),(R Z5848 u112 112),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3985 u78 78),Z7183,(R u68 Z361 68)⟩,⟨(R Z1232 u96 96),(R Z4870 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2077 u112 112),Z5536,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2936 121),Z6146,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4247,Z7429,(R u68 Z581 68)⟩,⟨(R u30 Z1450 30),(R Z5128 u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2320 u46 46),(R Z5677 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6458,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4582 u106 106),(R Z7639 u46 46),(R u65 Z843 65)⟩,⟨Z1712,Z5231,Z1712,Z1712⟩,⟨Z2667,(R (R Z5768 u106 106) u112 112),Z2667,Z2667⟩,⟨Z3501,Z6773,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,Z6827,(R u1 Z13 1)⟩,⟨(R Z938 u27 27),(R Z4670 u112 112),Z7699,(R Z938 u27 27)⟩,⟨Z1790,(R Z5276 u106 106),Z1790,Z1790⟩,⟨(R Z2714 u124 124),(R Z5789 u112 112),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z193 1),Z3806,(R Z7067 u64 64),(R u1 Z193 1)⟩,⟨(R Z1128 u94 94),(R Z4814 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1963,(R Z5378 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2836 117),(R Z5870 u124 124),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4027 u78 78),Z7302,(R u65 Z422 65)⟩,⟨Z1291,(R Z4890 u78 78),Z1291,Z1291⟩,⟨(R Z2157 u46 46),Z5557,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2977 121),Z6250,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4378,Z7469,(R Z650 u78 78)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5158 u112 112),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u111 Z2444 111),(R Z5705 u124 124),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3339,Z6594,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R Z6883 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),Z4716,(R Z7786 u64 64),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R Z5297 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z5812,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z254,Z3860,Z7095,Z254⟩,⟨Z1161,(R (R Z4842 u78 78) u112 112),Z1161,Z1161⟩,⟨(R u111 Z2005 111),(R Z5397 u112 112),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2892,Z6010,Z2892,Z2892⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4126,Z7364,(R (R Z488 u78 78) u106 106)⟩,⟨Z1338,(R Z5063 u106 106),Z1338,Z1338⟩,⟨Z2224,Z5575,Z2224,Z2224⟩,⟨Z3061,Z6322,Z3061,Z3061⟩⟩,⟨⟨(R u79 Z737 79),Z4418,(R Z7508 u46 46),(R u79 Z737 79)⟩,⟨(R u91 Z1592 91),Z5179,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5729 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,(R Z6674 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,Z6937,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4762 u78 78),(R (R Z7839 u46 46) u64 64),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R Z5330 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),(R Z5832 u124 124),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z330,Z3884,Z7158,Z330⟩,⟨(R u32 Z1190 32),(R Z4858 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2046,(R Z5522 u106 106),Z2046,Z2046⟩,⟨(R u57 Z2914 57),(R Z6086 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4190,Z7406,(R u4 Z551 4)⟩,⟨(R u91 Z1391 91),Z5087,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2266,(R Z5663 u106 106),Z2266,Z2266⟩,⟨(R (R Z3179 u46 46) u64 64),Z6394,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z758,Z4547,Z7573,Z758⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5201 u112 112),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2634,Z5752,Z2634,Z2634⟩,⟨Z3470,Z6735,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3761,(R Z7026 u64 64),(R u68 Z163 68)⟩,⟨Z1088,(R (R Z4781 u78 78) u124 124),Z1088,Z1088⟩,⟨(R u117 Z1914 117),(R Z5360 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),(R Z5852 u112 112),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3993 u78 78),Z7197,(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R Z4874 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u112 112),Z5540,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2941 121),(R Z6166 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4267,Z7436,(R u68 Z589 68)⟩,⟨Z1473,Z5137,Z1473,Z1473⟩,⟨(R u111 Z2334 111),Z5682,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u111 Z3245 111),Z6474,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z882,Z4602,Z7655,Z882⟩,⟨Z1734,Z5247,Z1734,Z1734⟩,⟨Z2672,(R (R Z5773 u106 106) u112 112),Z2672,Z2672⟩,⟨Z3536,Z6780,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,Z6850,(R u1 Z17 1)⟩,⟨(R Z943 u27 27),(R Z4682 u124 124),(R Z7711 u64 64),(R Z943 u27 27)⟩,⟨Z1802,Z5281,Z1802,Z1802⟩,⟨(R Z2718 u124 124),(R Z5798 u112 112),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3827,Z7073,(R u65 Z208 65)⟩,⟨Z1135,(R Z4818 u78 78),Z1135,Z1135⟩,⟨Z1969,Z5382,Z1969,Z1969⟩,⟨(R u117 Z2846 117),Z5958,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4034 u78 78),Z7326,(R u65 Z430 65)⟩,⟨(R u30 Z1300 30),(R Z4894 u78 78),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2161 u46 46),Z5561,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3001 57),Z6270,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z657,Z4386,Z7477,Z657⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5164,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R (R u111 Z2448 111) u112 112),(R (R Z5710 u106 106) u112 112),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨Z3353,Z6610,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z6892,Z35⟩,⟨(R u68 Z999 68),(R Z4724 u124 124),(R (R Z7793 u46 46) u64 64),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z5303,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),Z5816,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3866,Z7110,(R Z276 u78 78)⟩,⟨Z1172,(R (R Z4846 u78 78) u124 124),Z1172,Z1172⟩,⟨(R u111 Z2012 111),(R Z5402 u112 112),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2899,Z6030,Z2899,Z2899⟩⟩,⟨⟨Z493,(R Z4150 u106 106),Z7383,Z493⟩,⟨(R u91 Z1370 91),(R Z5070 u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2233 111),Z5579,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3075 u64 64),Z6342,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4494,Z7520,(R u111 (R u79 Z741 79) 111)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5186,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2581,(R Z5740 u124 124),Z2581,Z2581⟩,⟨Z3417,(R Z6694 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3727,(R Z6945 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4767 u78 78),(R (R Z7851 u46 46) u64 64),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),Z5334,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z5837,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3977 u78 78),(R Z7163 u46 46),(R u4 Z340 4)⟩,⟨Z1209,(R (R Z4862 u78 78) u106 106),Z1209,Z1209⟩,⟨Z2053,Z5527,Z2053,Z2053⟩,⟨(R u57 Z2926 57),Z6106,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4218,Z7412,(R u4 Z560 4)⟩,⟨(R u32 Z1407 32),Z5106,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z5667 u106 106),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R Z3206 u94 94),Z6418,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4561 u106 106) u112 112),(R Z7604 u64 64),(R u32 Z777 32)⟩,⟨(R u1 Z1663 1),Z5207,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R Z5757 u106 106),Z2649,Z2649⟩,⟨Z3488,Z6743,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,Z7038,(R u68 Z167 68)⟩,⟨Z1103,(R Z4787 u78 78),Z1103,Z1103⟩,⟨Z1937,Z5364,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z5858,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4008 u78 78),(R Z7211 u46 46),(R u68 Z378 68)⟩,⟨(R Z1256 u27 27),(R Z4878 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 Z2093 57),(R (R Z5544 u106 106) u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2945 121),Z6182,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z599,Z4280,Z7442,Z599⟩,⟨(R Z1498 u94 94),(R Z5141 u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5689 u112 112),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3292,(R Z6490 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z890,Z4615,Z7662,Z890⟩,⟨Z1744,Z5256,Z1744,Z1744⟩,⟨Z2678,(R Z5777 u106 106),Z2678,Z2678⟩,⟨Z3546,Z6787,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z6858,(R u65 Z22 65)⟩,⟨Z966,Z4696,(R Z7723 u46 46),Z966⟩,⟨Z1813,(R Z5285 u112 112),Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R Z5804 u124 124),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3831,(R Z7078 u46 46),(R u65 Z218 65)⟩,⟨Z1152,(R Z4822 u78 78),Z1152,Z1152⟩,⟨Z1974,Z5389,Z1974,Z1974⟩,⟨Z2865,Z5974,Z2865,Z2865⟩⟩,⟨⟨Z447,(R (R Z4039 u78 78) u124 124),Z7337,Z447⟩,⟨Z1322,(R (R Z4898 u78 78) u124 124),Z1322,Z1322⟩,⟨(R Z2210 u47 47),Z5565,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3013 57),(R Z6290 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4396 u112 112),(R Z7482 u64 64),(R u30 Z664 30)⟩,⟨(R u30 Z1520 30),Z5168,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5715 u106 106),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3372,Z6630,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,Z6905,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4752 u78 78),(R Z7811 u64 64),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z5307 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R Z5821 u112 112),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z3875,(R Z7117 u64 64),Z281⟩,⟨Z1178,(R Z4850 u78 78),Z1178,Z1178⟩,⟨(R u111 Z2023 111),(R Z5409 u124 124),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2904,Z6046,Z2904,Z2904⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4162 u112 112),(R Z7391 u64 64),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1375 91),Z5076,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2243,Z5583,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6354,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4508,(R Z7542 u46 46),(R u79 Z745 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5190 u124 124),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2602,(R Z5744 u124 124),Z2602,Z2602⟩,⟨Z3427,(R Z6710 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3735,(R Z6970 u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z4773 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),Z5339,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2780 117),(R Z5843 u112 112),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3981 u78 78),(R (R Z7169 u46 46) u64 64),(R u4 Z347 4)⟩,⟨Z1224,(R (R Z4866 u78 78) u106 106),Z1224,Z1224⟩,⟨Z2062,Z5531,Z2062,Z2062⟩,⟨(R u121 Z2931 121),Z6122,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4238,(R Z7422 u64 64),(R u4 Z566 4)⟩,⟨(R u91 Z1422 91),Z5111,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2295,(R Z5671 u106 106),Z2295,Z2295⟩,⟨Z3211,(R Z6434 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z811,(R Z4570 u106 106),(R (R Z7629 u46 46) u64 64),Z811⟩,⟨(R u65 Z1698 65),Z5227,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R (R Z5761 u106 106) u112 112),Z2661,Z2661⟩,⟨Z3495,Z6755,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3784,Z7053,(R u68 Z171 68)⟩,⟨Z1115,(R Z4791 u78 78),Z1115,Z1115⟩,⟨(R Z1949 u46 46),(R Z5370 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2818 53),Z5862,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4012 u78 78) u106 106),(R Z7268 u46 46),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z4882 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z5549 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2949 57),Z6210,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4291,Z7456,(R Z621 u15 15)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z5148 u106 106),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5695 u124 124),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R (R Z3314 u96 96) u112 112),Z6510,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z908,Z4642,(R Z7672 u64 64),Z908⟩,⟨(R Z1762 u106 106),(R Z5265 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2690,(R Z5781 u106 106),Z2690,Z2690⟩,⟨Z3594,(R Z6792 u64 64),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39961 ok39961)
