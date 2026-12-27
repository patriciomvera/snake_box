import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s27548 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 10847144907794660253702) (lf 117659421818926) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 11812167728) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 104464745218086) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1646725) (lf 3375485) (lf 1646725) (lf 1646725)) (node (lf 1062946280693907596) (lf 1135009369000886330) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728707) (lf 96766418878476) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 114362497499206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 1135006071070359604) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1135039055815114830) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 82473304375316) (lf 16711885001) (lf 16711885001)) (lf 17114783959)) (node (node (lf 10403094669) (lf 1135032459483644004) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998078634) (lf 1022413882503069718) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 827491) (lf 96767358402586) (lf 827491) (lf 827491)) (lf 3211529))) (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 8855473078959908634670) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1007676) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 118759067680816) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 783720902222528556) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 16643981390) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443449493) (lf 5682272792713718054926) (lf 16443449493) (lf 16443449493)) (lf 974931)) (node (node (lf 10182836929063844724740) (lf 1089614) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296204436) (lf 1022401787203895308) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029609626) (lf 7674674278363839266836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 136905641238713)) (node (node (lf 2214780943) (lf 6862999537914772619308) (lf 2214780943) (lf 2214780943)) (node (lf 12819325103) (lf 1022431474957811738) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 792721499374354464) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293461))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 123157382692916) (lf 3959791659) (lf 3959791659)) (node (lf 44535523139655) (lf 1022438075651555408) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389501029) (lf 122058541875260) (lf 8389501029) (lf 8389501029))) (node (node (lf 774698310208405636) (lf 11678031918) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688721) (lf 138553095848026) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748119) (lf 738668408241160206) (lf 119311441748119) (lf 119311441748119)) (lf 2056403)) (node (node (lf 3825410071) (lf 15436144742) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270054) (lf 1022399588314824718) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 140202833862875) (lf 5903651740395191353366) (lf 140202833862875) (lf 140202833862875)) (lf 2056379)) (node (node (lf 1843361) (lf 9371783753541599313964) (lf 1843361) (lf 1843361)) (node (lf 12752126112) (lf 138003608764448) (lf 12752126112) (lf 12752126112)) (node (lf 8781695141208057757862) (lf 999920074293477408) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457325))) (node (node (node (lf 335877) (lf 3408241) (lf 335877) (lf 335877)) (node (lf 33538124898341) (lf 9150620987438333214772) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716473473078722576) (lf 5903597691702104670220) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7449927727) (lf 7969930293024530235454) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 1144009971924451374) (lf 5435957261) (lf 5435957261)) (node (lf 16174686377) (lf 139653412798566) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769431) (lf 7969849201842958352398) (lf 66526963769431) (lf 66526963769431)) (lf 16980549861)) (node (node (lf 14563942553) (lf 136348502523982) (lf 14563942553) (lf 14563942553)) (node (lf 16711622837) (lf 1022405086275698708) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401323032608) (lf 999903580947726358) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 1720444884832075838)) (node (node (lf 99517413499043) (lf 9298185928430976794668) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369576645) (lf 1022418281623388198) (lf 15369576645) (lf 15369576645)) (node (lf 136904835916005) (lf 990882084149493796) (lf 136904835916005) (lf 136904835916005)) (lf 3440955)))) (node (node (node (node (lf 286727) (lf 3490127) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 136351119769646) (lf 11745419427) (lf 11745419427)) (node (lf 7047028807) (lf 1022425979412856888) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 14899527718) (lf 893027) (lf 893027))) (node (node (lf 1384601) (lf 3473789) (lf 1384601) (lf 1384601)) (node (lf 26941189349391) (lf 9371954898024021098554) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134419) (lf 999903580276637708) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 127556637229126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812127763) (lf 12482723847) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 9298167939321234718810) (lf 33538661720085) (lf 33538661720085)) (node (lf 9150593986187843141784) (lf 720657308266528788) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2023639)) (node (node (lf 14832378005) (lf 1135033558861054054) (lf 14832378005) (lf 14832378005)) (node (lf 9224227823600260169882) (lf 1022431474689376278) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 7969849208440028119066) (lf 1859779) (lf 1859779)) (lf 3326217))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 9298276001523035996206) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 16845881406) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 127555160834096) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 963864887183458348) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 123159664394326) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443285653) (lf 82472901722126) (lf 16443285653) (lf 16443285653)) (lf 679987)) (node (node (lf 12147957909) (lf 14362386518) (lf 12147957909) (lf 12147957909)) (node (lf 12819308695) (lf 1022413881831981068) (lf 12819308695) (lf 12819308695)) (node (lf 68725987057755) (lf 936830091722719252) (lf 68725987057755) (lf 68725987057755)) (lf 1121531563521802424)) (node (node (lf 4228079639) (lf 8264952087519248678956) (lf 4228079639) (lf 4228079639)) (node (lf 17114325167) (lf 15234973722) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 96767761055776) (lf 1892455) (lf 1892455)) (lf 3227927))) (node (node (node (lf 122887) (lf 3408231) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 136351522422836) (lf 11745468587) (lf 11745468587)) (node (lf 61028197523471) (lf 16846028880) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980517101) (lf 13288128572) (lf 16980517101) (lf 16980517101))) (node (node (lf 81605370723237347941498886) (lf 1008901983103090734) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 131956428636256) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976631447) (lf 747675607495917582) (lf 122609976631447) (lf 122609976631447)) (lf 1728691)) (node (node (lf 5972893717) (lf 16644104312) (lf 5972893717) (lf 5972893717)) (node (lf 1107989973884518550) (lf 1022413881966198798) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123160269373654) (lf 84672461881366) (lf 123160269373654) (lf 123160269373654)) (lf 14020088513050675216444)) (node (node (lf 11208532131) (lf 123156845821996) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 1022408385884373028) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 747687702123823140) (lf 62129454243941) (lf 62129454243941)) (lf 3260721))) (node (node (node (lf 335897) (lf 3539313) (lf 335897) (lf 335897)) (node (lf 59926672416781) (lf 12482887738) (lf 59926672416781) (lf 59926672416781)) (node (lf 123159329702032) (lf 6493920523659648335884) (lf 123159329702032) (lf 123159329702032)) (node (lf 16175194343) (lf 118760007204926) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 12080021511) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495359512) (lf 107761669537806) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2007221)) (node (node (lf 6107389979) (lf 1035945571099918422) (lf 6107389979) (lf 6107389979)) (node (lf 16711622837) (lf 124804502355988) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212065) (lf 114359276273686) (lf 123710025212065) (lf 123710025212065)) (lf 1148555360443678942)) (node (node (lf 125906229502117) (lf 6862999539014284247086) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151012419) (lf 1022435873809694758) (lf 56630151012419) (lf 56630151012419)) (node (lf 132506789404873) (lf 107763145932836) (lf 132506789404873) (lf 132506789404873)) (lf 3309885)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 1116988373153202222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 15235219512) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 11811651632) (lf 909355) (lf 909355))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 9298276008120105762874) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564352197) (lf 999920072951300108) (lf 14564352197) (lf 14564352197)) (node (lf 1085498367919390896) (lf 120960238452816) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403111059) (lf 1026922978548154426) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 8855473106447699329120) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388745191374874) (lf 8117306064141126238228) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 13872496543863466164280)) (node (node (lf 990879889287708812) (lf 1144052852743716988) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 68723570810925) (lf 15234940950) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280644) (lf 118757591285786) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260685))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 837768491972378676) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1022431477910601798) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 1044936275599523896) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 1035922481355735084) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 136353804124246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098997070428668052) (lf 84671925010446) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2007267)) (node (node (lf 1237015) (lf 14630838362) (lf 1237015) (lf 1237015)) (node (lf 12819259559) (lf 1022425976460066828) (lf 12819259559) (lf 12819259559)) (node (lf 15101305051) (lf 999903580813508628) (lf 15101305051) (lf 15101305051)) (lf 2056315)) (node (node (lf 1288063580436119566) (lf 9371756731943835041836) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 17114325167) (lf 1022413883174158368) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 10737909792) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277089))) (node (node (node (lf 1171591) (lf 3211625) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 1135006070466002996) (lf 11745452195) (lf 11745452195)) (node (lf 12322920480632667160590) (lf 15235481688) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484269) (lf 14496235580) (lf 16980484269) (lf 16980484269))) (node (node (lf 95667109314694) (lf 1080959575597105157) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702697) (lf 126459138850916) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068439) (lf 7674638246268285353998) (lf 135804653068439) (lf 135804653068439)) (lf 8121131061)) (node (node (lf 10268893333) (lf 16912539772) (lf 10268893333) (lf 10268893333)) (node (lf 1405154423310975000) (lf 1022438071222370318) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 139652943790294) (lf 87970996813846) (lf 139652943790294) (lf 139652943790294)) (lf 139105000128748)) (node (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 1022421580024102948) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 7010555471708161441828) (lf 66528037642343) (lf 66528037642343)) (lf 3178809))) (node (node (node (lf 1106053) (lf 3506547) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 125356808634426) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898621072) (lf 7674566187574735667212) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16040911023) (lf 127556100358206) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 981883683739484212) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 1035945568885194830) (lf 12550840499) (lf 12550840499)) (node (lf 16711885015) (lf 999913476015652878) (lf 16711885015) (lf 16711885015)) (lf 8523800679)) (node (node (lf 14698111115) (lf 1035951066443415557) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 1022435872601735188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890961569) (lf 14899396630) (lf 123709890961569) (lf 123709890961569)) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 8486313017503677579310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1022418282294476848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 120957285662756) (lf 132506789388489) (lf 132506789388489)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 9150566940944269787182) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 15235530812) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 104465416306736) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 15033172046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832836805) (lf 6493920524759159963662) (lf 14832836805) (lf 14832836805)) (node (lf 958563) (lf 120960775323736) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 1116994971229945914) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319140) (lf 124805308178464) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066907) (lf 91269397528596) (lf 122610245066907) (lf 122610245066907)) (lf 13872496542763149099064)) (node (node (lf 120957017686156) (lf 8264925065921484406828) (lf 120957017686156) (lf 120957017686156)) (node (lf 69823216705583) (lf 1022408385213284378) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644005) (lf 6789140497428692369440) (lf 134705812644005) (lf 134705812644005)) (lf 3178773))) (node (node (node (lf 172037) (lf 3375457) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 9371783757939645825076) (lf 15637815465) (lf 15637815465)) (node (lf 12175256455500754599946) (lf 1044959921408114758) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 114361557975096) (lf 1941613) (lf 1941613))) (node (node (lf 1206988890263601156) (lf 1135001673023848492) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8781505959783715618958) (lf 125358956118106) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 7969714093854136991758) (lf 48934106488855) (lf 48934106488855)) (lf 2023651)) (node (node (lf 14429642899) (lf 15301910628) (lf 14429642899) (lf 14429642899)) (node (lf 16577454247) (lf 124809469067276) (lf 16577454247) (lf 16577454247)) (node (lf 16980386013) (lf 118757188632596) (lf 16980386013) (lf 16980386013)) (lf 1007675)) (node (node (lf 1297089471455625232) (lf 8412553061706957799468) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12416589985) (lf 1022425977802244128) (lf 12416589985) (lf 12416589985)) (node (lf 131407143297191) (lf 107762877497376) (lf 131407143297191) (lf 131407143297191)) (lf 3309861))) (node (node (node (lf 139271) (lf 3391851) (lf 139271) (lf 139271)) (node (lf 12550758539) (lf 8855464075059188760628) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192777) (lf 127558584352872) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 15570108476) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 1116988374160179246) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833321) (lf 139653278580836) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571222) (lf 855761998687207438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980582645)) (node (node (lf 10805780629) (lf 123154362794062) (lf 10805780629) (lf 10805780629)) (node (lf 1405189058262794264) (lf 15234875406) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332555735073) (lf 101165136543766) (lf 53332555735073) (lf 53332555735073)) (lf 2089087)) (node (node (lf 55528894341157) (lf 1135001672419491884) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459205866317692932) (lf 1044959919126413348) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66528037642281) (lf 8117396144929766834212) (lf 66528037642281) (lf 66528037642281)) (lf 3309881))) (node (node (node (lf 1646727) (lf 3449251) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 138550948364346) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 90169349013516) (lf 6107586579) (lf 6107586579)) (node (lf 62129454063665) (lf 14899773508) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071633) (lf 1026919680147488820) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 1135030259721961550) (lf 1466531) (lf 1466531)) (node (lf 136903762043033) (lf 999920073085517838) (lf 136903762043033) (lf 136903762043033)) (lf 16712130791)) (node (node (lf 981886983751221386) (lf 1080989263820882020) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124557991190806554) (lf 1022401787874983958) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8302034753247350751392) (lf 999887088541499418) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3416479)) (node (node (lf 56628003266595) (lf 102266258800686) (lf 56628003266595) (lf 56628003266595)) (node (lf 963880284776317062) (lf 1022435874480783408) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803241) (lf 96768163708966) (lf 136905372803241) (lf 136905372803241)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 119858445107246) (lf 11342766243) (lf 11342766243)) (node (lf 4899528773) (lf 16845766704) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579047833768) (lf 108862791794726) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1253521) (lf 3391869) (lf 1253521) (lf 1253521)) (node (lf 1062944631225090188) (lf 1144016568389845050) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 101164465455116) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 8560262136579375169606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 1144013270325116980) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 1135043453861691470) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711884953) (lf 84672327663636) (lf 16711884953) (lf 16711884953)) (lf 2089207)) (node (node (lf 14832328853) (lf 1144039658604183652) (lf 14832328853) (lf 14832328853)) (node (lf 1126004372998078618) (lf 1022418280549646358) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843875) (lf 101165404979226) (lf 843875) (lf 843875)) (lf 3227913))) (node (node (node (lf 1204359) (lf 3293529) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 9298194936729743179822) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 2056252) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 999920075367219248) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 810742499852582956) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 16912449614) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443482309) (lf 5903633721598635327502) (lf 16443482309) (lf 16443482309)) (lf 974899)) (node (node (lf 1243022086067363844) (lf 638983) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12819308723) (lf 1022405085738827788) (lf 12819308723) (lf 12819308723)) (node (lf 9224362949183415074970) (lf 8117396136133673811988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 136904835801273)) (node (node (lf 4228128791) (lf 98967589650476) (lf 4228128791) (lf 4228128791)) (node (lf 17114325179) (lf 1022435873004388378) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 7010555469509138186272) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326229))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 125356405981236) (lf 3959808043) (lf 3959808043)) (node (lf 44535523139599) (lf 124809469624400) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693613) (lf 12751192124) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 11678048302) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 139652607492186) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 7010501416418004992014) (lf 122610110881991) (lf 122610110881991)) (lf 2056371)) (node (node (lf 5972893719) (lf 16107217008) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287270038) (lf 1022401787338113038) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 140202833862871) (lf 7010456384819777716246) (lf 140202833862871) (lf 140202833862871)) (lf 2072701)) (node (node (lf 15100813465) (lf 11543363628) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 1044959918857977888) (lf 104465954111648) (lf 104465954111648)) (node (lf 9076843046387410583718) (lf 120957017227296) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522861))) (node (node (node (lf 204817) (lf 3441009) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 9150666023434607001652) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353737) (lf 7674485122781442850828) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735119) (lf 999913479236878398) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 837768495663366196) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 136355548954736) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 999903580410855438) (lf 66526963769417) (lf 66526963769417)) (lf 2072821)) (node (node (lf 14564139161) (lf 139647037456462) (lf 14564139161) (lf 14564139161)) (node (lf 1515689) (lf 1022407285298987028) (lf 1515689) (lf 1515689)) (node (lf 1585320401054597152) (lf 104463671476246) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 14093884496544902529086)) (node (node (lf 125905692565667) (lf 9298239971626505338924) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 1022421580158320678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659657) (lf 11006345252) (lf 128108608659657) (lf 128108608659657)) (lf 3473723)))) (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 138550143057966) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 1022431476971077688) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 127554489745446) (lf 893003) (lf 893003))) (node (node (lf 1646745) (lf 3506557) (lf 1646745) (lf 1646745)) (node (lf 34637904994343) (lf 8855464078357723643962) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 104463000387596) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587536) (lf 8560262142076933308496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570256915) (lf 12483354682) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 9372081016405773746266) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 87970862596116) (lf 1794139) (lf 1794139)) (lf 2039929)) (node (node (lf 14832377997) (lf 1135033558995271782) (lf 14832377997) (lf 14832377997)) (node (lf 33539064504365) (lf 1022435872735952918) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859747) (lf 999903581216161818) (lf 1859747) (lf 1859747)) (lf 3178765))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 9372062977818008420398) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 1022431477776384068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958059) (lf 855785088431390776) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 1026915281966759980) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 125358687682646) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269854691524) (lf 5903651735997144842254) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 111830139851395718072385586)) (node (node (lf 1253525) (lf 14362001415) (lf 1253525) (lf 1253525)) (node (lf 16577454265) (lf 1022418279878557708) (lf 16577454265) (lf 16577454265)) (node (lf 191321466445914) (lf 972858889278554132) (lf 191321466445914) (lf 191321466445914)) (lf 9187586568371679461560)) (node (node (lf 4228079631) (lf 8412526040109193527340) (lf 4228079631) (lf 4228079631)) (node (lf 12819325103) (lf 16845586458) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 828750296393383968) (lf 57731273252903) (lf 57731273252903)) (lf 3490079))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 138550545711156) (lf 11611234467) (lf 11611234467)) (node (lf 12322920481182758551622) (lf 1022438076188426328) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177901) (lf 972891874627551292) (lf 16175177901) (lf 16175177901))) (node (node (lf 783705509597364358) (lf 1026916381478387758) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914660876304) (lf 136354475212896) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118211661586583) (lf 7305658328797149446158) (lf 118211661586583) (lf 118211661586583)) (lf 9224480056518695862450)) (node (node (lf 3825475609) (lf 16912449541) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 124804099702798) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 7010483406417541988374) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 14020088513050138345532)) (node (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 1022413883442593828) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 7010510435711887654948) (lf 66527500755045) (lf 66527500755045)) (lf 3309873))) (node (node (node (lf 598041) (lf 3359091) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 117660227125306) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955422724240) (lf 666609714691473420) (lf 131955422724240) (lf 131955422724240)) (node (lf 17114734831) (lf 999920076306743358) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715087) (lf 12080701492) (lf 10805715087) (lf 10805715087)) (node (lf 3959840803) (lf 139654620758136) (lf 3959840803) (lf 3959840803)) (node (lf 12691900407449987383320) (lf 108861181181966) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 8523817079)) (node (node (lf 12550627475) (lf 1080981567239487574) (lf 12550627475) (lf 12550627475)) (node (lf 16711622825) (lf 1022421578950361108) (lf 16711622825) (lf 16711622825)) (node (lf 123710025179345) (lf 118757322850326) (lf 123710025179345) (lf 123710025179345)) (lf 1148555360443678910)) (node (node (lf 6641602578041397330052) (lf 98967723868206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 1044959919260631078) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404841) (lf 108862657576996) (lf 132506789404841) (lf 132506789404841)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3342675) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 1135002771931119662) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 16845832248) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 7674701315354766327856) (lf 811083) (lf 811083))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 9372080998813587701818) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564352149) (lf 14899314700) (lf 14564352149) (lf 14564352149)) (node (lf 1085498367650955440) (lf 14899871824) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013723795) (lf 1026922978682372154) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 9372026976508780085344) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388745191309338) (lf 90169885884436) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 13872496543863466033208)) (node (node (lf 120957017735316) (lf 6641611587432091074604) (lf 120957017735316) (lf 120957017735316)) (node (lf 1423171021246464044) (lf 16845553686) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 107598678076773038304280612) (lf 999920073890824218) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293453))) (node (node (node (lf 1597603) (lf 3244381) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 8264979113515059462196) (lf 12416524453) (lf 12416524453)) (node (lf 5302214667) (lf 1022435875957178438) (lf 5302214667) (lf 5302214667)) (node (lf 2056363) (lf 12348522552) (lf 2056363) (lf 2056363))) (node (node (lf 1155085) (lf 1080958477495304236) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269451923604) (lf 6493974567954688507918) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2007251)) (node (node (lf 5838675991) (lf 15033171973) (lf 5838675991) (lf 5838675991)) (node (lf 12819259543) (lf 1022431474018287628) (lf 12819259543) (lf 12819259543)) (node (lf 16980353243) (lf 104463537258516) (lf 16980353243) (lf 16980353243)) (lf 1024123)) (node (node (lf 1288063580436086798) (lf 102266124582956) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 12819308721) (lf 1022418281220735008) (lf 12819308721) (lf 12819308721)) (node (lf 131407277777095) (lf 7969849211738563002400) (lf 131407277777095) (lf 131407277777095)) (lf 3178789))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 9298167918430513791028) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 16846094424) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366828) (lf 122060555386940) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1187857) (lf 1080959577006932014) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 131956697071716) (lf 11879702673) (lf 11879702673)) (node (lf 135804116066455) (lf 999895883829346318) (lf 135804116066455) (lf 135804116066455)) (lf 8389566565)) (node (node (lf 10805780631) (lf 17046741118) (lf 10805780631) (lf 10805780631)) (node (lf 1405189058262892584) (lf 124809469083662) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1843297) (lf 90170020102166) (lf 1843297) (lf 1843297)) (lf 139105000128732)) (node (node (lf 8338730055520019054755) (lf 138550008840236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1022431475628900388) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 96768029491236) (lf 66527500754985) (lf 66527500754985)) (lf 3211577))) (node (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 126456320278586) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 87970325725196) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 108864805060676) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 1008905281503756340) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1008926169741606990) (lf 12148170915) (lf 12148170915)) (node (lf 14564384921) (lf 114358739402766) (lf 14564384921) (lf 14564384921)) (lf 8523800663)) (node (node (lf 14698373275) (lf 1135030259721961477) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 1044959918052671508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890896033) (lf 127553416003606) (lf 123709890896033) (lf 123709890896033)) (lf 3227907)) (node (node (lf 8412526040113757855876) (lf 8855247898978539700270) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118210990497987) (lf 124806381404208) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789388457) (lf 14899511332) (lf 132506789388457) (lf 132506789388457)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 9298140893534214635566) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 127558583386172) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 107763951239216) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 15301640270) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832836757) (lf 7010429358823966933006) (lf 14832836757) (lf 14832836757)) (node (lf 958547) (lf 14899937368) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 1135009369605242938) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 1022395190134030348) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245001371) (lf 7010555462912068419604) (lf 122610245001371) (lf 122610245001371)) (lf 136905775456473)) (node (node (lf 2214813719) (lf 8855220876281263800364) (lf 2214813719) (lf 2214813719)) (node (lf 8523341883) (lf 1022418280818081818) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 738678303845810208) (lf 128108474179749) (lf 128108474179749)) (lf 3195157))) (node (node (node (lf 303109) (lf 3408225) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 12080234548) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 15235334214) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 118759604551736) (lf 7584194661) (lf 7584194661))) (node (node (lf 1206988890464952324) (lf 810743599364210734) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8781505959233624260750) (lf 126458467762266) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713788998) (lf 8117288046444081840142) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2023635)) (node (node (lf 963853893275631750) (lf 15301927012) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577454231) (lf 1044959917515800588) (lf 16577454231) (lf 16577454231)) (node (lf 1843421) (lf 120956211920916) (lf 1843421) (lf 1843421)) (lf 2072827)) (node (node (lf 1319065) (lf 8855274919476792344620) (lf 1319065) (lf 1319065)) (node (lf 104465954111648) (lf 1022431475360464928) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805189808295) (lf 108862389141536) (lf 135805189808295) (lf 135805189808295)) (lf 3162407))) (node (node (node (lf 204807) (lf 3457387) (lf 204807) (lf 204807)) (node (lf 6862972516324592599178) (lf 9150611980239078457396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632502259728) (lf 1859806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584210991) (lf 999906882167013438) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 1135002772535476270) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 131956831289446) (lf 11879686289) (lf 11879686289)) (node (lf 9076770979996205891734) (lf 122055320633358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712114405)) (node (node (lf 12416393365) (lf 126452763508814) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 16845488142) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287299617) (lf 122055857504278) (lf 53332287299617) (lf 53332287299617)) (lf 1720444884832141422)) (node (node (lf 88253503491431971867082756) (lf 8855446056262632734764) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940559313576148996) (lf 15235055652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 101166076067876) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326265))) (node (node (node (lf 1187973) (lf 3473785) (lf 1187973) (lf 1187973)) (node (lf 792728653582860428) (lf 139650460008506) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12470404365078690807826) (lf 91268860657676) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13577312605488510992464) (lf 7969930297422576746566) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202705) (lf 1035926879268028468) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 1035953265466703950) (lf 1466515) (lf 1466515)) (node (lf 15101272265) (lf 120955809267726) (lf 15101272265) (lf 15101272265)) (lf 16712130775)) (node (node (lf 10805797013) (lf 1117018059967332359) (lf 10805797013) (lf 10805797013)) (node (lf 105015911276699) (lf 1022405086409916438) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976714764448) (lf 87971265249306) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3514795)) (node (node (lf 10846892702916925472774) (lf 8855274920576303972398) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035937878814244998) (lf 1044959919931719728) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063176) (lf 101166210285606) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211591))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 123156980039726) (lf 11745435815) (lf 11745435815)) (node (lf 5436416071) (lf 124806918275128) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052578913616040) (lf 114360350015526) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1384593) (lf 3416479) (lf 1384593) (lf 1384593)) (node (lf 1062946280693858444) (lf 9150566947541339553850) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698602707) (lf 855760899175579660) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 118760544075846) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422724115) (lf 12482723845) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 9298167937122211463254) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930377) (lf 6051252713483388846100) (lf 136904298930377) (lf 136904298930377)) (lf 16577781975)) (node (node (lf 14832328845) (lf 1080990363332509798) (lf 14832328845) (lf 14832328845)) (node (lf 1126004372998013082) (lf 124804636573718) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876195) (lf 122056125939738) (lf 1876195) (lf 1876195)) (lf 3260681))) (node (node (node (lf 1335431) (lf 3342681) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 9298239972726016966702) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 138003609010238) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 120958090969136) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 837764097616855084) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 17046683726) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832672917) (lf 7010438366023221690382) (lf 14832672917) (lf 14832672917)) (lf 811091)) (node (node (lf 12147925139) (lf 1105998) (lf 12147925139) (lf 12147925139)) (node (lf 12416606359) (lf 1022407284762116108) (lf 12416606359) (lf 12416606359)) (node (lf 9224371956382669815962) (lf 101165002326036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1121531563521933528)) (node (node (lf 4228128783) (lf 810742496161595436) (lf 4228128783) (lf 4228128783)) (node (lf 1564847) (lf 138003608715290) (lf 1564847) (lf 1564847)) (node (lf 9003056068993060733092) (lf 7674638256163890004000) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162391))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 126455917625396) (lf 3959775267) (lf 3959775267)) (node (lf 44535523106831) (lf 1044959922079203408) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 13153894460) (lf 8389500973) (lf 8389500973))) (node (node (lf 3154255887) (lf 95666571952174) (lf 3154255887) (lf 3154255887)) (node (lf 62125695672337) (lf 125359358771296) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 8560027918612425900046) (lf 122610110881943) (lf 122610110881943)) (lf 1859795)) (node (node (lf 2214797333) (lf 16107233392) (lf 2214797333) (lf 2214797333)) (node (lf 1107986675349635222) (lf 1022405085873045518) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 140202699612375) (lf 7969687076654419230742) (lf 140202699612375) (lf 140202699612375)) (lf 14020088513050675347548)) (node (node (lf 15100813457) (lf 117659287601196) (lf 15100813457) (lf 15100813457)) (node (lf 12349472928) (lf 15235022880) (lf 12349472928) (lf 12349472928)) (node (lf 9076870067985174806694) (lf 14899478560) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457327))) (node (node (node (lf 335889) (lf 3457393) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 9298239976024551850036) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 78074720927756) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523735087) (lf 114361960628286) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436088337) (lf 12080021509) (lf 5436088337) (lf 5436088337)) (node (lf 8855234388183685070992) (lf 138554572243056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769369) (lf 8560145012202737745934) (lf 66526963769369) (lf 66526963769369)) (lf 2007269)) (node (node (lf 1269787) (lf 1026938371710943318) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 1022408384810631188) (lf 1515673) (lf 1515673)) (node (lf 123710025212121) (lf 107762206408726) (lf 123710025212121) (lf 123710025212121)) (lf 140204310257855)) (node (node (lf 99517413531813) (lf 9298276000423524368428) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1022425978204897318) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 999903581887250468) (lf 128108608659625) (lf 128108608659625)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 139649654702126) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 1022435875017654328) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 101166881374256) (lf 892971) (lf 892971))) (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 9298239979323086733370) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 114358605185036) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 118761215164496) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 963872583899070522) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 8486529217773582450784) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 50033349713947) (lf 7010501419716539875348) (lf 50033349713947) (lf 50033349713947)) (lf 66527500640313)) (node (node (lf 14832279693) (lf 1135039056553410672) (lf 14832279693) (lf 14832279693)) (node (lf 68723570860085) (lf 138003608682518) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 104463939911706) (lf 1876069) (lf 1876069)) (lf 3195149))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 9372080992216517935150) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1044959921273897028) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 936849882932019256) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 1026915282100977708) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904807) (lf 126458199326806) (lf 105015105904807) (lf 105015105904807)) (node (lf 990910679371776148) (lf 7010456380421731205134) (lf 990910679371776148) (lf 990910679371776148)) (lf 2023669)) (node (node (lf 12147957909) (lf 14362402902) (lf 12147957909) (lf 12147957909)) (node (lf 12416508055) (lf 124803965485068) (lf 12416508055) (lf 12416508055)) (node (lf 191323345518685) (lf 990873288056471572) (lf 191323345518685) (lf 191323345518685)) (lf 1121531562716496056)) (node (node (lf 4228046863) (lf 8486313016404165951532) (lf 4228046863) (lf 4228046863)) (node (lf 17114325179) (lf 1022407286104293408) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 101165807632416) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211553))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 139650057355316) (lf 12550774955) (lf 12550774955)) (node (lf 12322920481182758551566) (lf 124809469689944) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484325) (lf 13959299132) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174434898054) (lf 1026916381612605486) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879702701) (lf 138553498501216) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068487) (lf 91268994875406) (lf 135804653068487) (lf 135804653068487)) (lf 8389599349)) (node (node (lf 5972959257) (lf 16912523388) (lf 5972959257) (lf 5972959257)) (node (lf 66524279119913) (lf 1022425976594284558) (lf 66524279119913) (lf 66524279119913)) (node (lf 139653010940122) (lf 7969714098252183502870) (lf 139653010940122) (lf 139653010940122)) (lf 114852565098911132447113276)) (node (node (lf 12013838499) (lf 126455380754476) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1022418281489170468) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 91270471270436) (lf 57731273498697) (lf 57731273498697)) (lf 3424565))) (node (node (node (lf 598057) (lf 3391859) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 119859250413626) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131956429430928) (lf 82472767504396) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175194287) (lf 120959030493246) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456911) (lf 963869285229969460) (lf 11879456911) (lf 11879456911)) (node (lf 3959840787) (lf 139654889193596) (lf 3959840787) (lf 3959840787)) (node (lf 15101272279) (lf 7969930266636251168782) (lf 15101272279) (lf 15101272279)) (lf 8121147495)) (node (node (lf 14698111123) (lf 1135024762902249558) (lf 14698111123) (lf 14698111123)) (node (lf 16711622809) (lf 1022425976996937748) (lf 16711622809) (lf 16711622809)) (node (lf 123710025179297) (lf 999920073622388758) (lf 123710025179297) (lf 123710025179297)) (lf 1148555360443547838)) (node (node (lf 8412490009117514285188) (lf 8043591159733843034158) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 15235072038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 114360215797796) (lf 136904835915945) (lf 136904835915945)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 8855401021365870575662) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 124808529051708) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 7969849220534656024624) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 14362001486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832787653) (lf 127552744914956) (lf 14832787653) (lf 14832787653)) (node (lf 1085497268139327664) (lf 127557308317776) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161207443) (lf 1080966174076698682) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 9372081019704308629600) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388194831515674) (lf 6494001592850987663380) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 113643491687329514818043960)) (node (node (lf 120957017735308) (lf 6862972516317008347180) (lf 120957017735308) (lf 120957017735308)) (node (lf 1564735) (lf 1022405086678351898) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 14899429402) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326221))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 8412553066105004310580) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 1022438074980466758) (lf 6107521091) (lf 6107521091)) (node (lf 1663147) (lf 104465953177656) (lf 1663147) (lf 1663147))) (node (node (lf 9887652990688889487364) (lf 1080958477629521964) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 139652339056726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854576788) (lf 7010483402019495477262) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2007219)) (node (node (lf 10256777027746147745798) (lf 15033475168) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 1022435872064864268) (lf 12013854871) (lf 12013854871)) (node (lf 1810651) (lf 107762072190996) (lf 1810651) (lf 1810651)) (lf 1040507)) (node (node (lf 1318945) (lf 837764093925867564) (lf 1318945) (lf 1318945)) (node (lf 12819308705) (lf 124805307662368) (lf 12819308705) (lf 12819308705)) (node (lf 131407277777063) (lf 999903581618815008) (lf 131407277777063) (lf 131407277777063)) (lf 3195173))) (node (node (node (lf 1368199) (lf 3342697) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 9371954894725486215220) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192783) (lf 15235514460) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 14764703804) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 1080959575597105159) (lf 1140973581) (lf 1140973581)) (node (lf 16174686383) (lf 136354743648356) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571270) (lf 96766553096206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389566517)) (node (node (lf 12416393367) (lf 17046757502) (lf 12416393367) (lf 12416393367)) (node (lf 1405189058262892568) (lf 138003608616974) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 53332555800657) (lf 91269531746326) (lf 53332555800657) (lf 53332555800657)) (lf 139105000063196)) (node (node (lf 1351717) (lf 139649520484396) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 1022435873675477028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 7010591500505180471332) (lf 66528037642341) (lf 66528037642341)) (lf 3227961))) (node (node (node (lf 1253511) (lf 3375481) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 131953878499386) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 7010501415318493364236) (lf 6107619411) (lf 6107619411)) (node (lf 1144046262788341934) (lf 114362363281476) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14026940557) (lf 1026919680013271092) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1135026961187029070) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 8117540248023215046670) (lf 136904298930391) (lf 136904298930391)) (lf 7986798679)) (node (node (lf 120409073868947) (lf 1035953267547095140) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 15234924564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622460577) (lf 7010483408616565243930) (lf 123709622460577) (lf 123709622460577)) (lf 3293443)) (node (node (lf 1368103) (lf 9297969756748374245422) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1022425978875985968) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 127554355527716) (lf 136904835899561) (lf 136904835899561)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 9298167915131978907694) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 811068) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 108863462883376) (lf 1941731) (lf 1941731))) (node (node (lf 5033385995) (lf 98965106622469) (lf 5033385995) (lf 5033385995)) (node (lf 97318524510375) (lf 15435874382) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443449541) (lf 8559955861018387841038) (lf 16443449541) (lf 16443449541)) (node (lf 958515) (lf 14899970140) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 1144016568860000314) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1022398488668962828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675210) (lf 96766955749396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 136905775456441)) (node (node (lf 2214813711) (lf 9150368781461153497132) (lf 2214813711) (lf 2214813711)) (node (lf 8523341871) (lf 1022421579353014298) (lf 8523341871) (lf 8523341871)) (node (lf 134705543946405) (lf 90170691190816) (lf 134705543946405) (lf 134705543946405)) (lf 3227925))) (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 16845946950) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 120958627840056) (lf 8389533805) (lf 8389533805))) (node (node (lf 11610988683) (lf 837765197128482862) (lf 11610988683) (lf 11610988683)) (node (lf 1450033) (lf 131956025983066) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788950) (lf 999887087736193038) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2023603)) (node (node (lf 1677910037) (lf 15435874309) (lf 1677910037) (lf 1677910037)) (node (lf 16577257623) (lf 15234859020) (lf 16577257623) (lf 16577257623)) (node (lf 2072797) (lf 14899380244) (lf 2072797) (lf 2072797)) (lf 2089211)) (node (node (lf 1319057) (lf 9150422824656682041388) (lf 1319057) (lf 1319057)) (node (lf 12752191664) (lf 1022435873407041568) (lf 12752191664) (lf 12752191664)) (node (lf 9076870068535266394310) (lf 114359947362336) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309863))) (node (node (node (lf 335879) (lf 3285391) (lf 335879) (lf 335879)) (node (lf 1417261) (lf 9298185932829023305780) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 2056414) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523735143) (lf 8560181067388035842110) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 1135002772669693998) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 136354877866086) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061472918) (lf 1044913185855340558) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2040053)) (node (node (lf 14563877013) (lf 126452897726542) (lf 14563877013) (lf 14563877013)) (node (lf 1515701) (lf 1022399588717477908) (lf 1515701) (lf 1515701)) (node (lf 1585320401323098192) (lf 10066821142) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 14093884496544902529086)) (node (node (lf 88255274414891845003001860) (lf 9298167914032467279916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495683) (lf 16845668388) (lf 13490495683) (lf 13490495683)) (node (lf 108807751488355205487591464) (lf 855774093315112996) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359035))) (node (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 1062946280693907620) (lf 1008908577555464250) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761491) (lf 7010555458514021908492) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510992432) (lf 999913479773749318) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7674638256168252850316) (lf 1080962875541815348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 1117018059967332430) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 14899331086) (lf 16711950553) (lf 16711950553)) (lf 2040055)) (node (node (lf 10805797005) (lf 1117018060974129252) (lf 10805797005) (lf 10805797005)) (node (lf 105015911211163) (lf 1022407285433204758) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976714698912) (lf 90170288537626) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 9297996778346138517550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 11811971120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 855775192826740774) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 125356003328046) (lf 15503532199) (lf 15503532199)) (node (lf 5973286983) (lf 1022424879901212728) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 118758396592166) (lf 909421) (lf 909421))) (node (node (lf 1646737) (lf 3441021) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 9298167921729048674362) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 9395732492) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 14899789894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570207763) (lf 12483338298) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 9298239994716249522262) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930329) (lf 6789122476433113088020) (lf 136904298930329) (lf 136904298930329)) (lf 2023655)) (node (node (lf 10805747853) (lf 1117019160485757030) (lf 10805747853) (lf 10805747853)) (node (lf 1126002723126591642) (lf 1022425977131155478) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892579) (lf 10335256602) (lf 1892579) (lf 1892579)) (lf 3293449))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 9372026949020989390894) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1044959920871243838) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 14899609648) (lf 2056431) (lf 2056431))) (node (node (lf 10403045515) (lf 11543814188) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221927) (lf 119861129461846) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482261) (lf 999881590177972238) (lf 16443482261) (lf 16443482261)) (lf 811059)) (node (node (lf 1220755) (lf 14362001413) (lf 1220755) (lf 1220755)) (node (lf 12819308711) (lf 1022408384273760268) (lf 12819308711) (lf 12819308711)) (node (lf 1810525) (lf 855765297222090772) (lf 1810525) (lf 1810525)) (lf 1121531563521933496)) (node (node (lf 1812127759) (lf 8043591158634331406380) (lf 1812127759) (lf 1812127759)) (node (lf 2089151) (lf 1044959918455324698) (lf 2089151) (lf 2089151)) (node (lf 9003074083391570215076) (lf 999895885037305888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211543))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 3959775243) (lf 131953475846196) (lf 3959775243) (lf 3959775243)) (node (lf 43435743043599) (lf 15235416144) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 122059078811708) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301985295) (lf 963865986829303854) (lf 5301985295) (lf 5301985295)) (node (lf 11215841098488869093392) (lf 126458870415456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 90169483231246) (lf 119311441649815) (lf 119311441649815)) (lf 1859763)) (node (node (lf 3825410069) (lf 16644087928) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287171734) (lf 1022408384407977998) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1144037465621479638) (lf 999883789738131478) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 14020088513050675347516)) (node (node (lf 2617548835) (lf 119858310889516) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 16845635616) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 127554087092256) (lf 1908841) (lf 1908841)) (lf 3211569))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 9372080995515052818484) (lf 33538393350157) (lf 33538393350157)) (node (lf 131956429430984) (lf 6051198665889813790732) (lf 131956429430984) (lf 131956429430984)) (node (lf 7449731119) (lf 999917877283455038) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219409) (lf 12080685108) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 139654083887216) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438467608) (lf 104463134605326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 16443547829)) (node (node (lf 3959644171) (lf 1035945570965700694) (lf 3959644171) (lf 3959644171)) (node (lf 2039993) (lf 1022418280415428628) (lf 2039993) (lf 2039993)) (node (lf 123710025212113) (lf 108861718052886) (lf 123710025212113) (lf 123710025212113)) (lf 140203773386943)) (node (node (lf 125905692598437) (lf 9372080991117006307372) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630151028807) (lf 1022431475763118118) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803303) (lf 104464611000356) (lf 136905372803303) (lf 136905372803303)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3260753) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 1080959575597367342) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 1044959920468590648) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 855780690384879664) (lf 909387) (lf 909387))) (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 9372026955618059157562) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832836819) (lf 118756651761676) (lf 14832836819) (lf 14832836819)) (node (lf 8892402629997261095088) (lf 999920077514702928) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094675) (lf 1008908577555300357) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 8855464099248444571744) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696388745191374922) (lf 7674584206371291693076) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 13872496543863466164312)) (node (node (lf 87971266199692) (lf 1135043454599921784) (lf 87971266199692) (lf 87971266199692)) (node (lf 68723570860077) (lf 1044959918186889238) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 114359544709146) (lf 57731139018789) (lf 57731139018789)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 102266661453876) (lf 15637749927) (lf 15637749927)) (node (lf 5302214723) (lf 15235317828) (lf 5302214723) (lf 5302214723)) (node (lf 1859755) (lf 990893079265771576) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 1035922481221517356) (lf 13624369291) (lf 13624369291)) (node (lf 105015105872015) (lf 131955757547606) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269854691476) (lf 999883789201260558) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2056437)) (node (node (lf 1482901) (lf 14630821978) (lf 1482901) (lf 1482901)) (node (lf 16577405079) (lf 1022421578413490188) (lf 16577405079) (lf 16577405079)) (node (lf 15101305051) (lf 9932603412) (lf 15101305051) (lf 15101305051)) (lf 1121530463204868280)) (node (node (lf 1288063580436119574) (lf 9297969755648862617644) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 140200551866543) (lf 1022408385615937568) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 122056528592928) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244321))) (node (node (node (lf 581639) (lf 3506535) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 1008905279020580916) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758518798) (lf 1044959922616074328) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 15906676909) (lf 122060286918716) (lf 15906676909) (lf 15906676909))) (node (node (lf 95667176464518) (lf 1035923580867362862) (lf 95667176464518) (lf 95667176464518)) (node (lf 132503030849709) (lf 139653010145376) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 792711603769704462) (lf 122609976533143) (lf 122609976533143)) (lf 8121131109)) (node (node (lf 5973155865) (lf 16912449543) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119897) (lf 1022431474152505358) (lf 66524279119897) (lf 66524279119897)) (node (lf 139653010940118) (lf 999887088273063958) (lf 139653010940118) (lf 139653010940118)) (lf 1139548161054703836)) (node (node (lf 11476983971) (lf 131952938975276) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 124805576097828) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 792723698397610020) (lf 57731273498665) (lf 57731273498665)) (lf 3473717))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 123157785346106) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080987069898621072) (lf 84671790792716) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17114718439) (lf 14899724350) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 963869285364187188) (lf 14026940559) (lf 14026940559)) (node (lf 1482931) (lf 1026938369496236110) (lf 1482931) (lf 1482931)) (node (lf 14564384969) (lf 8117504219226196017166) (lf 14564384969) (lf 14564384969)) (lf 8121147479)) (node (node (lf 12550627467) (lf 1026943867054456837) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399003) (lf 1022431474555158548) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025113761) (lf 120956346138646) (lf 123710025113761) (lf 123710025113761)) (lf 9408965512754617893054)) (node (node (lf 8412526037914533249156) (lf 8264952088618760306734) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 16845684774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 118758262374436) (lf 136905372803301) (lf 136905372803301)) (lf 3178821)))) (node (node (node (node (lf 548899) (lf 3424599) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 9298122879135705120814) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 124809065988156) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 999903582692556848) (lf 614443) (lf 614443))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 91277957880799342247591950) (lf 14630469710) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14161584277) (lf 6124985643284297842702) (lf 14161584277) (lf 14161584277)) (node (lf 974965) (lf 999920078051573848) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 1080966174210916410) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 9298240003512342544486) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610379350171) (lf 7010510426915794632724) (lf 122610379350171) (lf 122610379350171)) (lf 13872496543862660726840)) (node (node (lf 120956615032972) (lf 8043564137036567134252) (lf 120956615032972) (lf 120956615032972)) (node (lf 4228341807) (lf 1022407285701640218) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132901) (lf 127553684439066) (lf 130307766132901) (lf 130307766132901)) (lf 3162383))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 8855274923874838855732) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 124809469542470) (lf 6107521035) (lf 6107521035)) (node (lf 9224444023323630321834) (lf 108863999754296) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1206973497100812292) (lf 1116987274648551468) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8781505959783715651726) (lf 123159932829786) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 7674566188674247294990) (lf 1761367) (lf 1761367)) (lf 2056439)) (node (node (lf 14429659287) (lf 15033491552) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 1022438071088152588) (lf 12819161239) (lf 12819161239)) (node (lf 16980353243) (lf 114359142055956) (lf 16980353243) (lf 16980353243)) (lf 1007707)) (node (node (lf 6509830161) (lf 8264979109117012951084) (lf 6509830161) (lf 6509830161)) (node (lf 12819243169) (lf 1022424878290599968) (lf 12819243169) (lf 12819243169)) (node (lf 128108608413863) (lf 104464342564896) (lf 128108608413863) (lf 128108608413863)) (lf 3260709))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 8486529193584326639668) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434513) (lf 16846127196) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523751535) (lf 1818684) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731791) (lf 1080959577141149742) (lf 2214731791) (lf 2214731791)) (node (lf 11879686313) (lf 138553766936676) (lf 11879686313) (lf 11879686313)) (node (lf 8191327264458147414166) (lf 101164599672846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7852564533)) (node (node (lf 14563877015) (lf 117656804573262) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 1044959917650018318) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555800609) (lf 96767089967126) (lf 53332555800609) (lf 53332555800609)) (lf 1139548161054703836)) (node (node (lf 29140078370853) (lf 1008900880974069804) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 124809469263908) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 7674674287159932289060) (lf 66527500738601) (lf 66527500738601)) (lf 3277113))) (node (node (node (lf 1384583) (lf 3424633) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 136351925076026) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586627) (lf 7231862344203410636812) (lf 6107586627) (lf 6107586627)) (node (lf 1974385) (lf 118760409858116) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 1026919677798285319) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 1026943867054456910) (lf 1532083) (lf 1532083)) (node (lf 136903762043081) (lf 118756785979406) (lf 136903762043081) (lf 136903762043081)) (lf 17114800375)) (node (node (lf 120409073868939) (lf 1035953267681312868) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 16845537300) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1013431976714764496) (lf 7969714100451206758426) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326211)) (node (node (lf 56628003282983) (lf 9371756733043346669614) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 1022431476434206768) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803273) (lf 792724797909237798) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 9371954891426951331886) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1859644) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 114361021104176) (lf 2056429) (lf 2056429))) (node (node (lf 9597722763) (lf 783720902088310828) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155307) (lf 16107044942) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564237461) (lf 81373390077966) (lf 14564237461) (lf 14564237461)) (node (lf 974947) (lf 15571075176) (lf 974947) (lf 974947))) (node (node (lf 1243006692703223812) (lf 638981) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1098977826827436180) (lf 1022399588180606988) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675162) (lf 7010591491709087449108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 136905775325369)) (node (node (lf 4228128795) (lf 9371729710346070769708) (lf 4228128795) (lf 4228128795)) (node (lf 1564859) (lf 1022425977399590938) (lf 1564859) (lf 1564859)) (node (lf 9003074085041039229124) (lf 91270202834976) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277077))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 119858847760436) (lf 3154485291) (lf 3154485291)) (node (lf 119860392116362) (lf 1022435876628267088) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584194605) (lf 14899675192) (lf 7584194605) (lf 7584194605))) (node (node (lf 11611021453) (lf 837765197262700590) (lf 11611021453) (lf 11611021453)) (node (lf 62125695688749) (lf 136354072559706) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419007622332438) (lf 87970459942926) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2056419)) (node (node (lf 2214797335) (lf 15436128358) (lf 2214797335) (lf 2214797335)) (node (lf 855785096216887446) (lf 16845471756) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123710025195735) (lf 127553281785876) (lf 123710025195735) (lf 123710025195735)) (lf 2056411)) (node (node (lf 15100813457) (lf 9297996777246626889772) (lf 15100813457) (lf 15100813457)) (node (lf 12752191648) (lf 1022438072430329888) (lf 12752191648) (lf 12752191648)) (node (lf 9076870068535266394278) (lf 118757993938976) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440941))) (node (node (node (lf 598023) (lf 3375473) (lf 598023) (lf 598023)) (node (lf 26941055131661) (lf 8855473082258443518004) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 15571116136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 108864402407486) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 1144009971790233646) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 138553901154406) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 9529950222) (lf 1777753) (lf 1777753)) (lf 16712114357)) (node (node (lf 12416458905) (lf 131950455947342) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 1022401787740766228) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401323098144) (lf 7969849206241004863510) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 1720444884832141374)) (node (node (lf 88255274414894044227608580) (lf 9371954890327439704108) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369543875) (lf 1022413883576811558) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404901) (lf 936838887815741476) (lf 132506789404901) (lf 132506789404901)) (lf 3391803))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 1116994970222968890) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794259) (lf 999895883695128588) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510795824) (lf 8560226107782356140102) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 1116991671687872519) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1135033558256894030) (lf 12550824083) (lf 12550824083)) (node (lf 15101272217) (lf 127552879132686) (lf 15101272217) (lf 15101272217)) (lf 17114783975)) (node (node (lf 14832378011) (lf 1135032459349426276) (lf 14832378011) (lf 14832378011)) (node (lf 102816351084699) (lf 1022408384944848918) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013430876934635680) (lf 91269800181786) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178761)) (node (node (lf 10847144904496058220550) (lf 11677581358) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035945575462789254) (lf 15235153968) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8855486620552901755048) (lf 11140562982) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p27548 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5407c83c29f1f0e5436186b71f1b014c02a83489f171b5c437c87910de1aaa7c3c873103d1e5e43e879694bb29747c34f898de2197426d83e50ec63cc42d64f878d6e1abc7c2c3670e51297627e8a5c9f07202c7bfc87f0f19297647c86b70d861c8c4dc891318ba1cfc39e854709f23dda51ac16113c303dc04749b980a601541a249ab871e0e3445148f98d5e1adc456c3670e4d0db648986bf0d6e189c357836d115a17bc346868b0b3e1c9c2d0823701f601140478025046e0da416e81ea915b244c31388ad11f208dc2fc868c92271adc31386af0bee1a2c212872491f322b41b6891313c21d0461182e311f1244e456836d0c66189c3a0869115ae308c47c80f505020da448989b91469244e1c689aa91f30da447c836b12220e3447a48f992260e3447c48ad86da1adc35787270bf217dc45649e192fe26047bb48ad9826308c7bf88ad07160e3418289e114ba2dda7bfc6270e82244c4888f7f1f06023a456c6c30c66189c35789ab063601044568981011e3ddc7c1c69101f20f12456c38f00822974456808f1eee06f41e24a5d8c660b741e28187050126ae47c8a5d11ea0e3c0478f77135602fc140436d8d861adc3a086af1f0617bc611836d0e52304c0b0815d06362ddc1828a5d146a0f141c782dd13553e0e35b86af0e4a058c39349b9872226e27c0cbab03362e4a7bfc91312223dda3c2c785023e21743cf4f0980de3c244104f7b9ef61e0a7bec81f1ef721cc4064f7982c6023a7bbc2e305c2023a1bac241071e0dd27bac2cf0cda0ada25ac349068204440aa813a895b12b435984b49ee71cf437f866f0ed51d5e39d875687030e043b5481790f2205a7b8c83f10113dbe07d808e8fcf1fb43f3488f90ce21323aec88f0fba1cd43ae86a306e13db61cd83709ed73b4c4404f698cfa0af41594f6788ea143a7b2c73902d2144a7b1c88510753d86378865d0eb53d7e31686c50a453cd61f585ac9e5f20a47974ebd8e82094c75e4ea781da0332752c6490ea11d861ce86650e6a20a43b043878846023a17fc7411d4a0e1c75382fd05fe3cd27aecf0900dd3a963a0863504ae09647524f5b8f5e1f5643987d49047208c3ecc8370fb13d6623a84bc87031af41c04f578cae1d6a42dc66d0d21186642d86189eab1c043b44f338e821b2417e82ff1e6614923bcc77911051df63be88810e8d0e163a0825307420e12413c7371052209c7974f538d6a1b242574827904e1d6c3be869711021d127a8c891104d3cbe39b85130a22183c7974f4f8e6a1d823a9c6e30a7a1d4a7a6c6630ec13d2e1cf883d8e820bdc1c148298e66223c449877d0ef222044148f4a8ef71dec41e4f4b8a261444305869b0e893d263a083849e8f0d2c15e83ba9e8319147a0875a89bb1204241803489af137435d84d69e8b1cd43a28f251e871cd4378865d0eb916c62c185b08af313b42bc4f419e4a1d2a79fc5870b16084242bc77d10ae1862417c77b105d3cf627f808e9e771d041c34ecb8e6a3ce43a288810efa209c4478eca9e7310c433187350d2e1a6c3ad846d0a1d3cde44288289e6b10f4799c43b006911b623688289e633c8c44a4f2f8d421d6a796c5890b1600d2795c6f30eb53af61d08ebc90c3220c44288609e533aac42f4f278e6a1d72775c5850c9e3baa792cf17111d3c7617b8f1c9e4721e44254f218c56186c13e4f1f8c56189c1c0485990b2186278ec62b0c4e0e7c1c042898c1a185c33f828908991d6e39a875a8eaf14e43ab4f1b81de033a78cc8271e2f224444047c590ce1f1278ac73504860e6414d87631e271f1443388969e2303440678029010604ea787c6fd1e1b0d9c3954f0b86b201bc3eb8f0990ba1e12783c2fb0d9604541a145b5879a0fea153c0550b6a0a9c1084321808608a40e481ee862f0c5c35a83209e0b1e6c781c87f0f593c06242851e80c30194030809501693bfe17883809dfb1c2409d4efb85de0d0a750c7071d413be6020815b011d3bde2c385b90c6d3bd60e481ec855b015c1564ef3871e1f7a778c56b08d13bbe02a824904960842776ceeb0c6e1cfc0bc437d845608a413e42ad87a20fe20e7c2ad06fa073c12d4eeb8e82093431b4001801e000410f81da9dd3146c31b4ee780ae10740474ee59b8e19e46de4ee3876636a2770c5870e7a1bfc3654edf876a0ee470c47b590fe1ed276ec3b51c011fe643e87f89db71cf437b8ed69db31ccc3ee87e50efa1dec440882f0a22144c34d860b0e993b5e33983a90ed50dae1b5836d011d3b56213808e9da722443ee446d8ef2224a233c467010e11b2751cea30a493b462c2859e9d9f1c243654ecd825e064a765c7350cc610c43ad86a10a1d3b260b483789d8f1b64762c73b0ea53b0e36a864507221d1a75ec2f707013ae639a8ec28fbf1cd475e877d11023ae43ef877911263b0e3af87610d2e181c3a34eb986e61a7475c4ec191263afe44287de9d7b1cd43ee888f06e61a8c3af4ebb85d20dc275cc3750c1a1d1a75bc2f71d6b1d041c04eb38846180a758c735104e20a43be87791102224c3a286070eb53abe0b482430a221aa41bc4ead8dd61cd412082e907160e6c1b887df0ef2224c3af4859910a2162755c891111d1d5e37187569d531dec44c4ea78a461b241c34ea58a463a8e245848d00693a862c38671041e17122fec7030edd17ee2fd808d0bf9) (q (ReplayFast.packedGroup 6 0x7c21f1c04507c50e0e3a083829d871ccc76145a38b0a168a2d3c5850b4d1d5639d87548ea31cec3a8474f8e761d3a511c0511445244639989109083010c420459f8c8e167a7d4c64b1f553d7e39f8f5e9e7f015479f4fa784ce098c63c47718ee20062055c0cb015202ac31b4d7f9afe367c0ce8ccc9f4b33fc0ce8d969f3b0ff42c483d30d953db6365811b1d513d8e317825904ae1b2c243c487091200d275dcdb11c9a156c7284ea98c5e18b40588f2c998306640c980a10181202632e85ae8ec71cd4331844d0ec63aa44044a2381de260a4c8c6b10d721c924c1c0ab019922e62c3820f117125fe36d85ef0e49247632181d904d9244639b87351615240e36e85030e51237e37d86dd09e21ca2397c47d09611cb639686ad0e5d232e20d842107a922ee2828a22913f1b7423f86ca908301dc01281ee8e631ccc398401f803e08f616a8367074a0ef2038ceab1081007e02080431f4e0db411e801f008a167c660897f132201c445d88f511c6240c32086d3048622f2038c36d12fe264411e801f198201142cf86d500e2191444f88cb1222260c11f88bd87323db244fc36d047a007c660897f00e207644c8889f117a237c1cd8eba913f0db44c8889f072e0e7448e489f808607646f34071807e010c038889e91073d8c4414071803e01c41cb8f9c92ff08f400f8cc112fd227e422889e9f3b00fc02188451149330601f8043108a26ac4718391114925fe1ca801f008a167c660864512fe22ec47a88e3047e1b4c1d389031edb19943aec7330eb93c5e0a38f0a92ff0d9c4bf4cc1807e010c6608845114533061ca8071803e00fc02188450daa1ccc022859f113e229445588db0c821cc200fc07100fe0074040801f1981330e6e5828d19853aee0218de69b9f1b4c32087478e661d1a6e4c2dd049a09fa660c6fd06ce0bdc1cf8f9906863cfc10885e70cd21cb42de84c707f1264637b8f409313159c0c847c190ce1f024bfc0410086246e6f18d2f060e38ca3a4c7330e91236e1218eba9173179c37c88f8900f07d414ac2bd05291f7623a85108ebb1d1c78b875c8f7f219c403477d8a2e05e2398c77d0fb908f67ce85e71312171c022859f12fe010402187310cda3eac45c82d51db626443df8fa90cba1bc439a86430b021b5c2c9884111221f7442383a50b5e07d4159823d04a6246c174838b1ed91efe020804303b23ea2398c7bf0e621f3c480473186ce1bf446d807f00e23e742f3801d04223e942e380450b3e25fc2c086d719820d0417382f712361ce412187311172190c1c58593108222443ee839706e1330646d807b007e006c0388043076e0e7c48d8285019622e41c58dc91b9e0a34660484585ba0a123dfc7bf05aa0e941e047cf8082010c7d3430b8616211443387ce9f5700fc02182cf049209fa3dfc0410086236c7d28fa9008a167c4bf8f9d0b8e0d9c1e286d70b020af416e88b90c8608fc2c9884310f21efc136838b077e0e7c48d4fa58082010c7d28fa992023e9e1b483169f4b01142cf897f03b21cc445c4fa38c561a427d0c4111e053e7e10a8bea9e073c0c0374f9d8dba20127cdc06f1e0602ea7ccc367073e0d027a0c66b0ed523e633485be909719b416a868c8e630b74398480586ce1bf4393459f8b0a167a398c03f00860a12361c84b10f220122cfc6db0bde167a1b6c36d007e010c47c86330d861a2413f85e70e7e1cf439886c10e821abc7a04f9789e213527c8c86710893d06020804512a624fc483894d114e24bc378865d071e3d047c889349e8314a47a046c386da0104021804511f2179c39e87310d861b0431387410d5e1a444a682dd096612c42938723063a254c49f8907114e1bc432e89ab1e813e4627e84b09ef719742d6478390e61e0c0374b8d9ef601ba489c84310f2221a442c155011d0db647c836d110a189c34889130e7e1cf435b86af05c63ddc1b5872909f2141c4dc42a3854608423d2c87d0f49288e283808e93c3057c4f0488580a2015c5118723171a3e5c7c8486d910a21b43554f97989230f42228b5a9f231b0402980570d6e136c4ab8c53097230f25c6c0531725285e2948eca86db23e4489836d0d6e1abc50b87290d122e341b547858f0a01ba5c6cc5318061b0435b86330c4e014c028805500ae2e4c5ad8bef056a30f426d828d0972231a426c81d0f3721fc3cd436d92260db447c884d142e1a242f385c70e1601cc06980f501f203bc5c64f8f871a26da4e0c9b1071a27025c6c6d30c8216043988c0318a62f1c59f8b5b029a00dc0498049171a1d144448867108a164c2c8821d04ca103478dc06f016a3c0e7bf8780971b314c0a686c10d5e149c2ab84ab0b6a30f420384eb103f207c4398b558f5e06e250bca1708ca317439f873d0a99285e39185f9142e288c7ca4a5d8a5224da50bca171447015402986b70d860d1250bc73f0e7a023c27c89b98a8e3172426c8f90bce17e42e3836d1226189c52e869106ce3e441d286b70d5e1ca436187310e7a3e3c4dc884d1e362d523c6cf030f1921362c08a2d144619743788763112e219c42684f1142e3cd45094b558d6e1abc3948f910d8626e45aa8bef16b60a346014b559f2a1cfc3a08337042200ac01781790e7e1cf42a68b55171a069c5d24f958a0e3e4e232808e9f231adc357872918523e3e1ca8f8f1f22023c0b083c29f23) (ReplayFast.packedGroup 6 0x418e3798f268e931b343a450618f221e7a82fcf5d20bd0ebe375875e87030ebc1c0505f904213a282ecf631d69416e1078348a0b3044409d50578d42183c2875055847e406a829cf4f0ebe181c828c6970e8940a63759028a08b20c441787e711324112827c2f7073e3ad2826c1d90dae164a825c61706f141261cf903ea08f0e743af504587363d3c3af86110d460de2821c39d208521ae1c6886aa08719947a75041873e0d741df503f86ce0efa81ec7031dad40ee376886ea0730be4108502b86ba0bbc8155037872e090c4395035872e090c41887e710e540ce1248280a063037405d502f82d20dda78fc3ad05ee1c0c78f502d8dba3e12815c12f20211b9e218866708a107a637381e8a0531d14792875ea04f1b9c76850258c26143a811c09f00693cbe32287448dbf0b341e043698dee1b7c1b487289d633ac4797482990521d7a810c2591e91407e0b483790c2e3d9280ec2bd2037031c33382989abf066c0cf8d5ea0330f3425850178c6a0a0278fcf1f0ed50e06339825307014056374812f095d404e25784ad0dca0f8a808c6e90635403e12b8eb4a01b020c23842f185e20c6a805c79b0efd402632785a6a00f09041748376a00b093475a50038826089c5c6cb8d08b9400637586cd1ff13ffe32086d30e8902a605480d09dff093477f4ffd84ae3fee12c84dc9f8b0e847e24ff99d62143c305860f0e8a3c943ad4ff78fda203241dc83b10721de47558ff58e8a181c3ad4ff39d56143c307875a9fe311fc2554fef9e4a1d1a7f6c1cd03d50bfe0b982fe9fd70ba41c68fe49fd30f341fc4fe7833612f27f2c7471ed60dca7f1c66f0dfe106c21485bc9fc319bc37f85c50b7a08bc30241bf837e15fa7efc47d09553f760cd8d629fb736f46dd8445197d3f660888efc9faf0f643fb806e9fab1934370874e9fa71b3c2c8481590f21c3c40a88749fa336fc6dd84b91aa121b643688928d5720bc3554fcf814e032a7e6c6dd0a021ca27b8c4530895213e36785cb0e21212621884751092213c79b8f711032145422881a7097d1f2e3e587809f97029c0684fc99b8e36fc3868dac9f8f1e043e582c883d307a418c4ea39d463a7a7e2c2531d693f0e113821910113f060d1855e9f7f04d47dec7a50eed3eee3728ed09f73029c47c4fb7814e0332169c2d305a2023a7dac47f0a393ece1d486730bf93ec617483789f5f1c0476b4fad81de033a7cdc7bf10593e660ce85609f2b130c2844f89997e068c6544f7b846207ca7b3c2390bfd3d36218850e9e6b0b6c16b808e9e2b1e043e582ca9e2314fc242851c9de313843874ee384860de2764c2390c053abe07680ce9d4738fc3868e9a9b930f341fe49e18b961c3a46dc7351f11227e01b8f9a8513199c1444891872e3aba055c051015521fe2318f94896b3e3425a487d8e7e3a8a43cc6f51e690e0639e838090ef199478a48738e723b22404c583101121c639f889e90d71ce446d48678b063dea422c64b108921963258dc885470154151485d846e278242ac2f71f311f7639a87dc86eb1ce41ba48538e6e3d9a423c0531e21210e2128ef0907f0ed477145918b0216422d6c5830b59077601d81dc83b700ec0ed43d9807a0f621edc03d07b502e601b80b8816b00dc05a40b7806e02da05dc037017504d60258134824300e409040c9809203220fec04d03f907fe02681fe83f701340fd41238072048a0efc03b03bd08060268200823f00e408f43ef809e0fba1f8c04f07e10fb602783ec8ebf1cd43af45af8b0616ba3c3c8910f0d20564488846901f224440a47f590ba1fd23dbc85d0f6d1e4642e87908f9321743e447fd90ba203a3b9c8730ee51fce43987f28f5321cc3d4479d90e61e723f6c8730ff91f0e3f687c2903320fc40c47ab907e1eaa30cc8670c3120de4338864904b21e443b47cd90f21f323f5c879108511ee3f5847a88731fac21c47f78fd61fda409c7eb10a920463f5882490031fac40847ff8fd61ffa3f8c83710a51fa641b87e88f9720dc3e547bd906e1ef23dcc8370f711eee43f87f08ee321f43b8478990fa1eea355c8710d551e1e43586aa88f7204c23d4439900210e2037c78900dd1e063c3806e8eff1e0403747778efe01ba00cc77700311dd63ba80188ee71dcc00c4f418e6a3d321b8c73906e10de639c837886e71ce41b943778e720dda3a2c7330e891d36399874c8e971ccc3a545138e6e144a28ac7370a29143e39b850e8a231cdc28845938b02164a2cac5810b29260e0288982919716244654ea78e7a3d0247cc0511d4d1cee2c388f886db1cec1b64f7584923dd2752c73b1d493d5639e8f549dfb014c77e42a784560a9a3a9c73b0ea516d602b85b49f57198c7954f018e7e3c0277fc7411dfd3bd61148ef4839f02b40e74ed78e7a3b5a108c05504210ff602b83fc87f7015c1fd43f980ae0fe21ffc05707fd1db639e876c8ed71cf43b547698e7a1da23b7c73d0edd17f639e85fc83db010c0f645218e7e148228fc73f0a3d0e263a083888a4b1cfc292451d8e7e1472291c73f0a45074e2c581d287ab16241ea40d180a203422e2c5870b8904ee029813a819f014406740cb80a2032a066c0510199030601f80c08b4316142d045a58b0a16922e1c5870b8517062c385c08b7f161c2df45bd8b0e16f20f5c04303d507ce02181f283df010c0f741f18086))) (q (q (ReplayFast.packedGroup 6 0x44f2626cc430ab631325b7cb710ab62dba5aecb6d09722d72874c63b21d1298e2e48a62962316142c585ba961f2c3c58685d516212c3e2e585d1161d2ede2c78bb6970f013c0258b86a28f038c78a4c1198be31443868c109897451c2ad85591895451e6208557187d451611a827ea28711d428847f18fe21e0289ec5870b12130c1fe513b98a2311c2ad8bc49f3b107c1f14f0985b208ec3464c07979a163c603497b8f960b1a47fc3210565208e07a8468902717dc345471f8f121dda2ddc23303dd16e6115821089a7109c34490c2899705c40b68034867b195c3758f2680b7012c02d8ca8866b3c24273412d86b2208c274405f8c36188c15b405b809e01346758ccd067a16dc2dc85bb09a6016c392871f0e4d016e5ac8b5b009a33340278ceb067a16ec26985b7025a132c02d8cf7066a081c2488ed10b4a193c89b405b899616340268ccd065a335c0278ceb067a16dc67f85a900b6017c02e870d0bb6204c3ed8358899704b40268ccd065a335c0278ceb067a16dc67f8321198e132c67b870d11fe23de1818cde89970134666812d0642331c5ac8b5b009e33ac19e85bb09a616dc67f83350d96124424984ca89a7013c675804d199a0cf42db8cff0b7604b45ad8b590d6a1b94196832119ae331c89d8cf709221284265cce909a6327a19ec12d009a33340278ceb00a62d6c5ac833d066a0cb466b88f7098e132c46f8cf70dca0c847ce8cc7227633fa47bccd7009a33340278ceb1b9233a44bd86dd0dca0c846638f9d19fe44ec2c78cf711ee128484e4f9d845e44f24bdc04f19d6372466b804d199a2d6c7ce808d083610747e68cf712f60c8489b91418c9e3b424bdccff19d2331c2d2897aa27b1074300513b8dca1b744bd870d19d223fc254909d860e327a096c04d199a2d645ad804f19d61ba484e86e9009a33340278ceb16b62d64096914102aa055c89e8cd719ee16dc3868cfe825b1ba4180800700b64504096913b193e20743cd8120a2831ba40268ccd16b62d6419b833d065a3c1c09d513b80b6017c0a98157197e33dc89d84eaa27f03e4234497b8e1a163c4bd48218fea2082269c3070b1e23da265c4cb09a61b2a84ec4cb09a6427289ec08b07fa0f4c19e909ca2770134666804f19d62d6c5ac855b19e633f420c9093099e0ffc1e985bb213944e677e909ca26f07240f54df7852637da807c2f70e0e0d0a17ec2fd201d44d62d382351da127fe22a89fe8b231b3c2c8513381d63f3a799c6c91e6521f631a825704b221f2898c4750a2944be34983b90e5944b61b5808f0bf21cb2895c2dd0d1943d687a8874a24f1bcc23a9126a2533fbc3ad51278a523fe2283d1270e5a141428386959eee1a4e34a861b0d25449e232856b08c60dac39648798b0621e2892c15302753c663a28f191e993e6622a84310cb218f429487451112220444587bf1ea21dec2268f990a25448e2d6870f07ca137c26a51218a8a1dba40ac6590b06174440a511f911220dc33d4f338a4a10f47994b558f062d5288ec5d50e1d446e1818592a23310c422551178bce201288ac895104a1c3a780c53f1e01444e1088340a223037c16380b51efe1f1a887c82510c544362ef86690d1519ae3358f548ed315043b4510b846a07ca884c42307c5441e1f58fab112e44163df844aa2071cf4381910185de1b2a87fc24106e143f62e390f1857a19f2874c6570dd617548788f269ff71b248748ffb1e7543de87b8896a0f741ec44a50fb88fa14222c8c5d50b21049617a8125063543e623f8535202943de41b867ca1eb3aac3ad50f38daa0e343a34f299e521d6a878cf290cf5007e2fc801f011d1c7e391871f065a16fa877c11502261b2a876c671056542860ab90a0a1d7040409050e985fa095c79d50e7824243961a890e38fb21e82870c4030792047c85c83d883fb16ac0fe50df83c6437632785a0a1b7001405b50d981ba00dc02581010f09435e036806900ca435640f84e6a16b1c8c21486010b4e1c8c85a90d38c8e1802868c3c907b1433e337876ea19b156c74d50cb87b243263fb8794a18f180c862c0890a11430e07d8470a183020c28450bf81ea11ba85ec41d07fd42ee35686bb095d42e63fb87a2a16f05842844e9f8cf23a7a85ac7230c0542ce2048782a1631c1c338820f0b7d1af6310863504f90d1e10f803b009605047ae433f868e1af419f449189221274365507f81d241fa857c25d03d542b62cd83e2a157045c36550a98202047a38dc71b0c0a1804382850908ca0f8c0138386a14f07340f750a58b3207ba3dcc59b0c091e4e035806700da076c3dc87a10f26428e090800d01694286263813aa13f0cbc19286caa13b0cd4365509b8f721e4a84cc78f0169425e830811ea12b040c08f5093899e0fe2848c79b023d1ece0ff87890f65423e04980c8a11b027c07480cca1171b1c35c8344a1133c9c843cec106e1421611881eea1071ba4097831b063e08cc0f65081838e07740ff858d0b5218021c3c045070d41fe04f80c0a0fb085c0ff507b904a1c42351c6a306e1369606c80d71b4932ce07280db196541e62088c44a0ef30cc5f485ab189d41d63038744a0e71bc47a18f3110cd372620b8dc8a0e3209444a506f838e076a836c27503d93d163698f44a0d71d0417b8ecea0d303ac067506782421e6c3d350658cca3c9a65ac1a71969) (ReplayFast.packedGroup 6 0x49861268eb6a4bf09243258636a4bb3a848e390b0a4b714c417f52599d863c9482152178c361ab43b5491d872208fc15f8ec3123a22363e1888c9fdf3fbc7934f9388c63e4a7b5d0f31ed621aa87fc2e9071643fa840c2152101001e0a28006825b053c096401f8bee007a82ec74120b9236e2c188da8c6318c490b51cd881a4732848c1492121466e201919aa137085484d517d843645f28a4c61d2291439e0a390e6902b1bd440a471b88421c6a7b1c7411ec5224639c88909043101c4105239829e48e28f5c6eb23d5436609f90d8a20f198c88350b5847642d2863c429218d491e3809246a477050c91d5235847248d2913c415244d488e0a39222a443107c910520b86ba482a860c2372181457610a915ca2eb03b48ba4f098c963c2292bc145023d495620390d0a4a7050c87541fd843607f2427c6ed109d40b637e902ca39f08d48e7522f846a48ba852c2352149469e0b091a6a33308cc8cc432b82a20caa3dcc2350f7149462ba919ca0df085483745918c7616428b4c61d22d121e632f8878a21b191c88650938832424a847c0d5211d41b6118906c9b4b036c6d24cb381ce32ca7e1c6f11f852026378880890cf1bc443342a384560a8a42ac6fd10a9016e024805aa19f1bfc867436d8c3e0db22dac4170b693bd60218ef4a42f0464057817885eb0bd490b524f859e40ca29bc5371fa94936303860d211107a6177835d03d1492e38385c4a493031c333839d1e4e225c3e287bf0536185c22852478cde433c26785c49ef308dc7bc5245846207aa921c4270d12490611c86049043050c1e484b907b62084274523f8dca16928e7c423239d48f624b84a90d9548ee25c8109026948e63868358a46f012c0a18782a04f07ac81381eca46b1a1413b82e4a46701b403280bb21920f6a918c0ef1f6d48be2cd81eea45b040c0a4811ea457053c3c152298c961a3a913c14f0e1a13aa005c03d0fe61e0c00583d8a44b03b47e75223860e048a41ac79110693f867f085faa443011407a808f004e0f8a90fc0ef0195487607a80c09dab08e476a40ad815e02b431b521b8dca478290cc0fb04721a24172521785e600d290ac03303d9484e0778468a39b47341ec52118e023a9a907c16f02d63cb2906c2a1015703b4055520b85de0c62904c41907f54306119827a8eaf19243ab42b9810e4302158c2b90c560ac2903c5830caa215a902c5e12161017e12482cd00be0a02901c89b1e9d48062908523090a153a8ffc2f7073e40128fec1e303a516564448f910b2947be17b839f23dd47ee0758fb6a3f3045482c8522a3ef12142a2851ca3eb1eac44c51f386ba3bea8f8c6b5068547be1b38342a3db18f487951eb8d9a44a28f4c6690b7942a609e90a8a3cf3bf408a86caa3cb133c09d51e39efe470a8f0c6470b4142ae12e81f08233046485551df8126035405b51dd838e07ea8edc03d08163d728ecc41b011d475e0278b54a3ab19dc23351d39e064712142c0ef019909ee13d8623050942b621190aca3a31c1c300509189d2424440e51cf8b3618028e6c82109cd472e20c83f8a39307ac8a081eea38f10741fc51c581c202da8e1c095016d0fb620283eca38308ec04751bf8a6a46f623f8522a377033c1d4854ea37303ac06651b7881646968d291aea36b43bc09d4823884a208a8d9c33306761b2a8d8c41b07f146be3d681b88657043409d432386560c8c36551ad84760f128d2cf7f0f7646928d5c7030ed946a623f851ea34f10942ba8508a34b0f6400880b6a167013c85951a3803600840474315862a0c3c36550a39efe428a871d0e30245468600a800d219602da8cfd0ef23014676212913e879f0f3c1f1519b809e0f247eb5199861e07ba8cbc23b0c0102960a290948147028c0528636a32b13148c64007807206e43d687af0f361e0c003811ea26f08a489b51938112023409d85090dfa43ba3c2c0390f09464601c814908221e128c7c09301693b163718ec4a31b055c82c518b807e03c404747fb87b21eec3fd51898d9a1d1a150c2a1055618da8c3c10321c1426e05c909b20dd4616044808b0b6e180a3dcc4230f71460e2cc8320a303055c262813aa2ff1e043ec8350a2fb013420485ab0f021ef40ff484d8206052408f884d09cd04562648115027545ee0e083a70a9d45e610a81c703b945de23e84f10dba12c27f4c4171fd13b5607d8ed4a2eb0a948b9c2110056032a8b8c03d081a3d728b7cb650b562db28b6c4b9171d0df61be82a3068545ae0538f2c97432e8c2ad8ba0a2d318bc8b4436186c22c428a9c05300aa422a602d153179a30141848b66969f035c5a751698506421414051678b562b6a8b2cb6102922ef28b1c0e10175458618281470241457e2e48adc9f3f16142c38a5b94ae296c2e88a58985b1f4c1a84c2b985630b42058c4497932f247cf8bd8a2bb0c24837515b829a05145b851498c5e456436286c70b0a1ac402a83211e5a0c6c196811a81d303a48a45159808600fc14151579eba1c343eb835aa2ab025405a50858b0a162c8424a6394c629828a9d15316d20c0c5b15153860a0c1c5e74bc98442086c5e44c2b8826103c615514fa29e1dfa599c0dd01ca2cca8a8c7830efe1e3c851c79b2145453e3cd8122a29b0c4c588514b988a156c6275149813e032a5efcbdf17f6085c5f54bdf844a086c5ef513d8836)) (q (ReplayFast.packedGroup 6 0x16f438fc1f50e3d3d6e0a581b91eb60d4298dc6690c964a6c98d538d85ba4e2e1ae92cea49339ac0d28cf88e3f0f9492442018e3e0802351ced31d560e6c35153878cca4e1a9c4cf251e9d4e1e1cc8f4e8d473d3c3af86110d454e1612192c28c2b185428a43a387463a9a9c1c89720854e063258f210d21419e080813d20cd4dfe3db87d6a6fb224c9bdc6571e9d212637a8848a6f303ec23553779ea23b4c44853758d6a1ab495553738d0a18da9b8c66d05aa1a3a9b7c63d0e8a22047558f56a6db03ac065507b8dd641ec982536b83820eea3f8c4fd0dba1ca22eec7f10bb94da60d28cfaa543092c95053678df61caa975c2dd25d54d960c084b2a6c712ac0c484b0a6c30e9c97d535f874e1daa949c0ad25254d760538178a6b704ac2565359888a35a29abd08d19bd4d561d391aaa383109c8e0535399fa06846b853518de63d5a9a7c4550c7a15744418744a69b13f42bf534b8dd61d6a9a4c47d09e21362838d0711e551b6636c874e9e9b11d47a65347906e1f8a9a2c1010f094c0e2c29302a473089c91c531d8de64c72876c3a521d916c637885b0a52f18f494b41d385f2074a826c643209946660e69198a6870214302430b8c8641340ec830a8ca314f43285341828a1e1299fc3c505ba330299ec6290a39214e21284688d571aac4294f0985ba3c224f3c38b13cd29662e885cb14b1193632690fca21f175488e910f26714cee0f186bca673196422a867aa66f090c1b85335882a0cd2999c2cf24514cc61e683e288f73afc79b847aa65f1b948a0532d88aa19fa995c6570cf54ca632089ca938f14a44e3504b8a6a46a279ec6e5096612bc1f08f3c88f7412c28a401988f60062993c7390cca090c30c450d8d4a143439c82410c7e186288ec6cf22392a6e22a8a9aa64b10842594ea58dc63a92991c53b08fa13b480a47e58fce226c3f2882f08ea3c9c3078514a643136438285b4a63f174443c531d8cc63c9a98dd2790d1a17ac7c94a138cca284a98cc1c107814c5e13882770c6d284e3318a12a59f07041e245c18cd217022f4c5e90e0a19a41fa85bca0ab0afc82a4f478caa3d1a373c0c70dcd3d569678f54a49b49347f752fd8cd21c142ef85bc8eab19a497e46518ca21d5298ac9b71d8628ca989d2830b894c4631e8744a61f107c237530d82e6152277cc2371df14c2e04182e49e1308cc7908f08a04b221c440886f1ea24092105c25104154bf632392fca613109c23453078ba216b2982c6eb1ead4c0e2c385fb18bd4b2638483a725914c061cd90fe90b70b5442d50898732199412190888c9319243aa52a785de0d741a047e182d21ce481b86150fc24a9c28a52ffa24218a48fb52fd8bbe1a32961c43125854bee38192f98a921db297bc2dd07814bd616a82b0a5e718ac1404ed18c8e3b42292c6c9255e10ec29252f18cc619148f55269891649a428e52ef82e210f429252ed8cc61d6a975c64b05014b4e16e864b1eea092496945b18cba16c245ec38f0482191445e52e987324192973cebd05fa0842586c1731e950ade2ea8b0c840b092433982cd056e0acc846820504120a0413d864f03dd3d1e2e88eb31e8e19f2670c397018e3382876c249059a43b2972c10321cd4b8e0c98199014205e28bac22b22e94b861cb8f6aa5bf42340c752dd81ee4b6e11582e4a5b309041cb82bf20354b5e38183a71d4d4b560e686caa55f0be4957526f849249ba969d08d05014b467288e590e1a38ca967c629259d19ae2a2866aa59f12142a28524a59b010c020831ea2431c04890525f82d24114288473b8e0e1cea796c229042105de336925e82eb05dc0ba8f2ca5971c04964c5450ed93d562a28f5486bf0bbc094835f063543f602280430b4d122609c8489023540ee2c1903a9ec71c247b1420b841643f2963c6db10bd4b162098782a587199c30c52c180aa015c2e252898caa4a227c1cf8308b54afe0e48210a57b19542e886ed0b5d4aee08181209d6717443768710875b0eb475952b98cb219f2952c58325491dd63de8774900f1c1c40352b7911e21e295ac6ed0b594ace2c1865f0c314ac624286caa55f0bec01a52ad8e0e170a955c20f068149ee858927b1d414aa604580890c094a9e309886ea54b1bd443752a38cde1bfc2df46158e7220ac418886f0fce18541bc52a183c609f2424c3eb109221e294fc0bd03294a76310863505054a6e021803f04f54a660bc810f03314a5e31d8ad6a52b00c40bc5293823205e2948c7050e754a3e07980c0a51b356c0d08cdaa51710c428a52898ba219f2943c65b0cf94a160cc80f319814a0e02b83f7006908b61168210a503055c09d50ed841e43b282dc70720b549fe15988f9057549f601680cc9e6744d43018ed09d673adc31585fc90fb197c1f588490b6116862d08eb30b4d0e2643e8f330711217e2d3913503d5215e42b885ea4f708ec20e8604a4f30b7493bc64b0d21201e334868f100e1cea93acde704d6322a939cf91106e164c131867ca4e3083c92e8349068200c40aa813aa1fb19c415990fd0b7d49be33682cf0c961a3413e85c703aa49b632086d30b2549ae298848d8916132c28f8521091a49a621e803483a708340e9448b891610ec28e5267a0f60cf2932c23b0c0943de32b863b067a175487b4f698ce242c410785c71ed1498e3368249059e192c159832104f9) (ReplayFast.packedGroup 6 0x4144ec85b51771276661785850b123e746178b6301862bbc4ec818b27bd276606193e716da2bc406d8049008a16142c48b3101260f8c9ef8079011a1084619814927da05fc7548b9f241e03fc29e909513b21e7c12e879101692bc62c38a318b6a30c2082cc2f020a28c2577c18927b928c6a118c468fff04f49a241078b0a161c0834595880e48aa1f6c5850b123e745dd41078d123d9a082c3e5009230bc35c86c50b0a161c06d840527c228c45df8499177a2d8c5e184a5020a2d845bd84db029212e49a28aef0b9e2bc2082ca31185e4f845df83e516c62f0c24c8bbd0d7216142c386b1020a2beca10832d17661cac3868afc820b30bc1f293e114622efc2528b610a7a12645b18bc3177a2c6406d80490d72161c358810515fe50842e58b03065a1caa082c149007210143698fff0b2a221c110919100de005408381050ffe0fbc95283ec96c716142c49108946328c46174a51871e1d32518c62d0186036c02480450c5e1b1c2c2861d0b1616243588a5127ba12640bf818901623cec1f1853d00f2023421193ed006a03fc4ec916928760a024ecc6c70b0a162c0f6908313b228c45e78bd5134a4644602832d179128c65188c17183608848c849d9963a2da45b1826b134a27641c689b4a8770ee418d4a51831629429f0c0c3185e149c9ee8bc494a3061c9ef4a31861226965188a51071e26929efc6c50b0a162435893df07c54f762c2858907c601e49f0812727b94f9e2c385b49887317c9f38c46986f310c2228c36a873054c82c53ad80a604449d65437958205a453c54358d721b14a19c05300ae136a4e3c9d3138e2722a18c61d0d621d3aa17cb0f1595408e0289022a85b10942844b0f8b0a161c587542b821a4602533c05114cd50a67bf9154a75b162c2c4803f27593cfe11582a51e7d509e04a80df016950960a3821f060e0d420fec2a91f9d005e0fe85ab002e0fc2a03c101027a04d29eac23b0e464f529fdc12f2109003e00780b4a7d71b1c358831b21094f96135906e9693035c0718b48a7bb01049fd423d8c4a1874a03823d27d61a3211ec23d0c3a212c42d822f27a941de2e585c915c52d0683b819b033a2d02430c67d10c2471a00fc6250c3a1a4407c801ea2df1ae42c285870d624f74393507796f6069c5a24a678082162c2c480a7021e00d24f3c6c70b0a162c35893a906320c6c83693e49383270454989e714cd048683b84eb103a1e6c090916f16e55086a108bb8a0f341e420a8413187d41e683c8c4ea84716142c48f9ca8432ebc2d58bc297db2fb462f45958c821b4c2ca8ffe97db2fb42d58c3aa83f317c617858f17b52ede5db8bc2a41f18bc363920ea83b10a4a0c541b84764f52a0cc239210d505e2c2858b27c550565d88263176927064e08391071e28e29fad3f51629504e5c7819b174d50465918bb104ca2eb25bccb79168606845ca540f845e08423f5d04d0fd6221c761540d8852421aa05c087010a421aa04cbcf17e6099459654078b0e162c17082d50421501635c86b10e51500e34483c4a8032f842d58c08a7ff145c2a653fd8e1a3c2a907d20f1e75422e35c86c70b0e162c1a182a321152ede5db8baca7f7061c0bd8ea8a7f30c1c87353f78d8e1ac418d53f5958614a456753e98b1616249f453f381c63d6a9f8c6b90d8e0d0c84583a527d54fbe0a68b54a7db020403c86b90d8a1b1c35f86b1031205fc7b64bff97b62ffc1328b3ca7d708bc79f53e989963d7a9f3c67917fd4f960868ea8a7c708c40f653e18d8a1ac49efc421095d16e62dc8340a7bb1ca42148f66a2d704448b553db885217fa6f0c305060e37829ecc3a507854f5e212846ea79f16149e753d5884e421a9e9c6230c561a329e8c5430ed94f3e23e86e520d516c626d83e51ec23cc42d84e999b863a642ad8e90a79311f49e44e8d8ab2155c746472589e21c92767d2af1d9d17de2fb85f9011d4f362e38ed0a6973a4c743844519f9278637689e0a583198c9a54fa58cde1bfc96048359f4a371a295c8350a554f2e38482f90d954f2636e906a886b10d428a53c78dfa21c28ecc05723b14f160aa9058a7873e1c27550218cca1d7211bc23705c93c9e1c891288fcb032c7e7902088f70674671437988ea1f9423d83791126184479353c19e863cc440453bf8d3a1d1a0d9c13103654ef67af873f0a3e148c21d843d0a9e4abc38186ca841b083492547318e620dda843c5870b0a18023aec75d277a1a7484353bd9e4e1a5c3ae53bb9ee608428e3c63d0e8d171634e83768b7f17142df83d1238d440e37285850e061cf4311824904aa137488186cb10be0f7c95753b9846a07b29dbc2f70dd20d7418c53b59aba068466f53b38dd2440a9d8c3df0965209e32e88269ff31bcc7fc45138862144a9d7c22f067d4eb605080349e8b19047a252b18e7e4ac29d5c3a505660b4c09b8365067d4ea6374804300820c729d3c3a723e54e9666b8d59034236b23d9c1c70f6641ba9c2c739270944861d49120a05f05a481786a90a214e8e7c8926ca74311d40b48514a70b05a421893850fc620b49cfd0370d521452778c6ef1de14e7616e8692a49f192c92751238dda448a895c64b22554e6634593990d194e6e70d858f1ba54e6607d8468a72f0e9c7b953958b96219a9c9c3510bae4e4610f926c9fe73d447f9538f87661a4a948c6692522)))) (q (q (q (ReplayFast.packedGroup 6 0x4f42096c70d025925d600183d70d621b14259497380060f5c36286b1096125c601f858b0b12408a4b7c41b07f50d8606e80d712de2ccc58d8361163e48c45b6436181ba25bc1b08b33020e2cec06b8b1b1e7e2c9c4878b310b5625cc028916b12e125ce00185850b0e010c4ba858f164925c606e896f164225bc06e836101ae2c6c5998971033e2cba4b8c2a91f5925be06b908d16b1243e2c3858924110df615480ca820f109c083436196f642345a4431b81c606e2001cc2f15e2000a110d0612385048602f90a8820b10147ae40ff88123d72034c2a901d10196091805f8f3646ba001cc2f16c616142c3858b0636000c1098065189e03fc112821b03da2fe45f4906d1e7e0c9c02f821080cb000c18d8c2f284604142c2858b0b120df4112822100ca0f8c20b8069064e0cb41b0906d17ee2e045fa855b0972435a034c5850b162f7c8368bc880cb000c1be821b02420c6c6179423020a01a45f3855b00c901a6082800306fa088418d8213185e2c3ca1181b5065a44ec2c3858b04220c9c082806906c32f440d18b7c80d316142c581ed06c2493c29d942e80cb01945ef8b7f03362e640d081a3168e07f45f1406580d2019410985850b160cb45b28b2717922c440f6830104ba25ba1bec121000601a40328213063630bca1181050b0a162c8a58b7306fa2c440f6830104ba243c59d896fa14646ba0fec0ed03f9243e082831b000630bca11914b06fa16142c5858920da0f8c5ef841721ae0cb4531437d820a2f24193832d184e068c5c7412180060c6c5878105229a2f240c1832d282645345e4832d04422df40cd8b9681ff313c1108bd4800730bc58784a500060df461980ff020a30bca118c3f01ca313c8ad8b71007242cc57e40ff800630bc587942320f204142c38c4d01fe2cd40908dc9099e12945c590d916dd048618d834b01fe28c40018b35185e508c83c85b5020a30bc5879423187e0394252915b16de1dfc7bf8785001a02da07fc105185e2c3ca118003187e039418d90790b0a1624252915b16de0f8c20b85b513ce06145d04003985e508c08281b52276000a003d1e30efd000e18d8c2f161e508c83c837d0b6a04140a6834b0b0a16241f184a501162bbc0018a31066a12dc0038b5d20b22d7c0cf832916d5000e5878c2f284641e41be8aef0b0a16241f18079094a0c6c07f8105029a01142c381850a7614f4907800716be2da458e800312e6243c4b78971071a0dbc2e58121064e2daa58ec5b527dd2bbe6179423020a03940718aef16662fdc07482cd20fd2bf63d781b9020928c601c803b006e2f9458e45b5969e0cb45c3437da7ce30ba07fcc2f0b0e16d4082814d185e2c3ca11914b06fa2cec62280e520f230e402780370efe1e6c18d84a5066a2dcc25b8a6324ae055407f813a86fb30e40278105185e2c3ca118c4501ca452c0a69079094a2dcc01c8b2a863730bc587942320f204142c2858915fa0df4518831b189e311459d914b01ca12945b983e30072105c61c804f16570cd43bf8a630f364eb40528ba6863730bc587837d1462041457e942320f216142c484a5063630346058b2b16ce156c072803907c6105c604804f066a1dfc25c879b170602949d68b9a86372c3c61784a506fa28c435c86b10e56041457e942320f214ec5c4831b187e2dc459a80e5030a1e140818ba286371b1c358870d1596156c5b78c1506360c145244b89985e16142c486b1161e0f8c20b94230d721cac082804f186630c42ad8f7c93cf040c3c2437d8d7218bc36385850c3a161c2c5821317120894113822104362fc45e68be103de07b49f580551e7e279c1be4b89842616142c58c0f0446086410f8bfb17d62f6402a8f3f03de4fac84589e78306279a518ca31020a03746178b0f284641e45c484a5000e2dca5c4cc2f28462e24518810501ba00dc57e907927ce475c6044b8994621ae4358872b185e2c3c5c48f7d094a2dc25c4ca31020a1ae4358872b15fa30bc587942320f24f9c5c48f7d8e1a14ec5654b89971230ca518c10515fa30bca1190790b0e31348a58f7d16de28c46068227171230cc6e484cf21b22e2a5c4c227020a037401b85850b16013c859877f0f1e1e6c92b8123244600341808bd5215602d2518c105185e2c3ca11914b1efa2dbc626855301ba00dc57e90790ab6302c38682271462145c5c48c31009e01bc40884e9096e15225c4c105185e161c6e484cf21b22e22518c105185e508c06e8587174228c4081804f0f093df661784a5161d3cee112821d04462f648a68c0e989708ec1c34be5964a45345954bbf8822116c7be84e6961f30bc2c2858922122c3a5dcc40716a92c3e6179423161d2e7e8b481f096f7038c06e8b2896db066c5904b6189720cd2587c105036a15fc0828c4b0c4a18745874b4f809e01345f24b0f93222b2c3458b0f18bd2c667bf91de95fb053457dc14b18192bbe0728b4e94c7313c8b68c3894bf027c053819687db161c7cf8a6320ee175452f4105820a2f145ac8c5b03820fb2531c58714c63e7a1f6c0eb019e3edc35c83ed13b33b5c2a643ed8a6a3d7a082cc2f020a0fb461780c313b22bbc2c385b5186e1b143588af1095e15a40bf8535031615242c385b50d8a1ae426d94350186011409c8ea895e316142c4842107c52766a118c2e87db161c2da8bb9088a0fb2082cc2f0b0e) (ReplayFast.packedGroup 6 0x166430291970cd20832459c40b007a03940a5877e915f00dc06a8776915703740728c8c91534bec2a548a78dfa1caa452c47d0df63e5a442c7090a9a135243ac087010a180a361c6ef0cb20fac2e8844b8b5a1b0c225486f867e40e41a147cf8dba12ba392c26b21351b4e31d86ef09c2443a2e4c6fb0dba1c922d1c63f047e0afc13643198dd20c622cfc40d07b1020600d80fb1daa3de4393407f86860a8c1a2407d8036014c442404580364a141e04043807a102c7eb401b965e006a020c61b0c560a0a01fcc991a2a0a4c68d401d80f633fa00dc03f00fa21d4040801d0082006c460401d808601142d292170b45006e040801d00fe01f401f88751ee6084403d801a810300fc43a8f730da60074022807f010217fc301859f0f9e186c963407b9ce20a4c7054041807e21d47b9886f127e172449c401b80fa006c03d80cb11ce01040218cc5193a0c2466e48a3818e0e5c6724875874e00fa437c6d31285167e021804500fe02042cf864f0c06168a3ffc6d526211fae31e92e08f9f1bdc3b546d3a5ae00fa326c70326bd00fe4a986d30ca2229c3e787eb165e00fc43786d30c9a07643ff486f91fa0afc451403f8fd62cbc03d807d00fe0b9401f804310de228c432cdd310ca3202437c07b0fd601f403f82e50082010c6e98d1d06123842326c07b00fa01fc172864d008625e445588f5057e374c7088041007e09ac1848c6890d71f9c44d937a90cb09ac70846d38da625323ffc7ff0086378a3ffc03f00863e9a3f8c2e921111fae3698ea512991b8e1c687568da71f3c1ce86d30dc64df23e7c07d11811d5e1cc87568ebb1bcc89446d380fa00fc02186d3165e250c46088e7114e1f3c1cc875c8f9f2e0449c864100fa230401f80431ed61d7643289068eaf090c81046d3965e1b4a370c38f0eb91b4e36988e71d862204755807d128e1d5c46046d38dc21b4c36a8943170223d2370c07d008201143e788d30dc245dc332888112d63aac79547cf80fa007403f88c10dba22f488b890704222152371cebf0ef22cbc03e88c111ce1b8c761890723fe229a3abc6eb208d1b8e1cc886a8dc301f44698043117a3b0c48a93b711f9190e1cd937a8b5f195c33e459f808601145ac453387420f0203ec533129a01f436e8045008245dc3e7859f0dc21b8c31e85af0c8611fc25985270e8a1b5445188f50492193c8ac464380fa167c36e86e30c7a011403e804122ee167c2d787cf0dfa0d9c3f886430e8e1d2c36a88f30a5223c2370c59f00fa011402091770f9e19042d78dcf0c873af459989ab114916be5a48889110220dc7558f610b5e190c32b935126f622a41ca82491ed1190e03e88b921da22ca2d7cb49115e259c7d493511309167e03e8045008245dc5a486e10b3e3d844b38fab12b5167e022807d008245dc37086450dba1f3c5a48043112e224c44788370ef23b0c47688fb0de6197432188f5247e167c2d385c711fa186c31185af0cfa07d415e83a50565190e322807d0f9e1b4c75e86428dc3191403e87cf169222e490290b10b8e1b8444b88930ef23b0c47e88f50cae1b4c9398dce8dc31b843f588fd26a223b2370c97926a22592299c6e10b0201f43e78b49008201148bb85331252239c49786d70eae3d849a8893f1172250a3abc47516921bcc03e87cf11ce1cd444a886f05d23af448346e380fa010c02286e30b3e169c32788b28e87012c3ff46e396fa22aa370c64d1271190e7618747071e238a29cc47f0a5e148a03ec94700fa2d2402180450a7224e4326923f0dca2e044a685c716f6250c36686570c86149c29786e3125d190e3758041008a12b437084df125241c4387453980fa1b3c5a486eb0a72137c276874310ea220488e871312860d2c7d48757114e253432187451d86149c5b488e68e8724a45a48eab1f56248229cc041008a12b4293852f0a7224bc4a686410dc73b2c490407d96922e0c4a386eb1716171c03e894d170e2e6203ec07f01022e0c2c68b8b0c0a3ea445385c7126a251c3678b490dd61d0c371853300fa24bc2938b9712022e669608920972f1bac239847d1fe624a443a8ef0971724d45c189470d9e2d243758041008a42c449f85cb1ec222545c38825129a1c3c77886e309be1cbc4944b8980963efa5c3c6cf0082011444a8893104a1de43878fff09be149c2564901912e22547c888250d9e0104022904d0e1e137c25886e90dc624025c1c9471692010c02289390c9a1b942d38b8100fa193c293894d114e250c3668f2f11023aac982407d80fa01040228081095a43ec2594b818086011437286470b4d14ce23f8041008a1b8c2994b7f8b023e2a5becfa912f114ce29984b296f718e4320863d21fa25e25b8c63d0e952dbe7b28617205d2db66cc83091b552da602080450dd24ea45b2c6c909652d8e35686bb09652d7e36484b096bb35d465a8d4a96b31b6c8044b49a07a254a5a3c7090dd20bbc9584b33859a4a6a370c041008a13b4256464d8dc21932598c39b05d20e349264b2f8dd20bbc9664b2ba3be11147c14b2781da4b6a590c22f083a16dc2ff4b1f882e4cc2163c28d058d2c7633c84131f8d2c6e11583b7067d2c4624984a10d952c3e17d811a95fb088c9f94af18d661ab42978541267a1da2531c5d50cae19043758a631ead2bbe44b83032745298e44b91eb20f63e4488d4a31874e)) (q (ReplayFast.packedGroup 6 0x15d434a46ab8a7615fa308c1c503862e5c2fb8463225d183e232846306d61cb434483c28c13074431b4561a13a331a29ec22316a9143e37f8ed6892b1584441874a870b1b2c25583d700050aee882882c84a719c412983ab041e0e1493f80a70575123e045900c88e7125429a8ac30e6e1844307848f092a14d429e891108e6149c287902b1499143e36a8a7b0a1e0ba4304860b0d551cde24a853d15d9184635d86c917160e7c7c6460f892a11f455a450f8daa0ba41c687370e99123e24a847d156a1254377848f15d5125623e902b092a143c3798a3c8a1f12548158535147e143c815849508e6149c475861124be28ba24ac50f0eb6125429a847d0daa123c3078abe891f123c816475ba056143c29a847d08e614ec2938aa914821b547fc8ab68c1f449c558450f8a7a123c24a902d15d112f61748b7e892b14d429e853b092a11cc23e8ab30a4e12f444a88931132205c79b877b0a1e3d34560450f959a13842af8af5127e1f7225ecfab15f23eac2938af50dd61d6c307875f09c23fcc28788391056157c40b81a30979125629a847d1e062a9c24a86b30a7614d4293880f0d9a225444988250ef23ffc9888ab715722af49e68ef0901f1b3437584730a4e2bcc407875b110241d2579cfab0a7614d4579480f901e1b3437584e1097a20ec7e0875e9e07149c23990009dcf02f40cb4ed5a64a12ba767c24b23f93b2e08193f89d5304048b04e7d806e037c7ae4deb809648ec2038fbc9b93050c20384b909cd36ae2ab814d239923ce1c688f292030394389870f1202400a6ccd0cb23890e260b983888db7161436d86ca963b181c3af8f4f105e415a57fc2272721284e17783189173089458e46079132181c7a746f98df2178436d87268c0f22649bd88b90c0e198c54f48b99132222c29490528c931064909460791323d04303864911323d0c57f88b91b31181e3248899075e181c7a786631605181e44c83af111614a430346498c9214f444c83af1426149c44586079e821d7c7a786970c0e1d145814a138a4e22649bd888b1b563d043af8f4f0d2e181c3a28a13160136ae44c8f4f0a4e226444586071b5641443af4dab91323d0c3318afe942722e45094d9994263d3a6a5c14f22fd346e11492be8147028c0604d15840e17ac39d4ce5857e4a1a5c5cb8b209d33760de81bb0bed17be2f7868a92ff1bec27a897e998b37d46f585ab1b99330637b8728837f11940df4cb590f23cc47d54ca781e60b9264ec3670e59326639183c498d313f48164c4f81be085c7819426989b457418487b70f3e25aa617c30521cd006e00d920e984f006c9f44c158036440a2fbc01b0bed303600d91d89817006c767438980360e22604c01b27792fe600d93aa8d2b006c34a4bf780364cfa5fac01b1e792fc600d931297d3006c9574be5803649a2292c01b0a492f8e00d8f6297ab006c9354bd180364a0a246c01b09192f3600d925a9743006c7c942f580360bd25cdc01b1ef10bfe00d82fe8997006c2654b9980363b525cbc01b2259141e00d85069717006c7fe4b8780364172243c01b090d0b4e00d82d29707006c6604b8180363db25bec01b1d512dee00d8f349177006c45d4a35803628d242ec01b10b921fe00d887e96d3006c7bb44dd803613725b0c01b1dcd00d600d8034811f006c0474b5982862d82414cc8704ca378a21fc0af087d184600d8ffd0d923fec75a8165072a20a2306c60d0c224e243a24b49a712471a599c6730cde0842597d03d27752c9e00d84251edd29467c481ad034a3542518c2dd2635041602781048b8b19142e24595809e16521bcc6f306f126ae3808a30930b191452845bf8c5216fa4bcc58b27951ece10a87b29093197c424496b827a43aa4b3c10322c10df6076837c92cb0a94593495b842a477223bc70127a110d623b843492a71c0c9d3448985f612221afc6e906bd0bc637482f0929b1ba490541258dd2049218fc6e9063d241e23e8906928f012c6b849438dd242923f0c3970fc108161d482048e6f1cdc812493f8de63f9a36bc70724e10c2e36b830a92731cdc96146318dd6499a316c62d0c6124d601e919a8087006c214823914690016005878f016e00140088042925f045489c49298dd2460a48ac0a1251d0416072810491f7371473781a519f923ce3bc8ebf05d243cc306837082eb006c0ba8f5e8b2335bc67d81a11b8501c698280710b211f2e23e84f10f9d14de4aa8937124a1f2c22a894500f214dc01383e3127623cc02b80511252121402b8055120e23ec4a484df0d9e23f42e385cb0b8225023e5c92f00f214dc01383e30f9624dc49288f300ae06840d68f4111321dec2b184df11f6153c48a892c925f014c6b44921820204f487047cb80a233ca163c2170f960b1a485c6ad0d66136a29bc92500ae0144494853711e6248447586d50cc6121448389490dd62cc49e7890a92432494479805700a22484494c54f269524862c28b46922b12e473e453792a214dc479490780ae014c27886fb09b524060a6814b0e2523f6375911525d923ee242805700a63fc435684da91eb06940d18ca691e7153402b805111e34d2c49245c584820e3c2e28746863b1ba418e48ed82aa045484f48e784ce509a1b5c01b06d5238e00d91c0800f00dc00348d3990632543868c8e91830f2420183da917b08cc3658315214a) (ReplayFast.packedGroup 6 0x186c8998fbb11463a0469b8d69124239d2897cdc7056e36f288ec565223944b66ab81a31c31447698690caa2373b947cb8ff30cf23e4a2b2c5650ada066288cc2af1f95445e06b80dd18c9442e1d3910b0e46432c887d1951ee64ebc4374eeda32a294213cc2791dd93e4e7c98dbca2171bdc36e88aca1fb04f40a38d5896f343f47144b4196822de2882c13f02963562881cd731aae19e46b450fd9bf216ac70e4fbd8cf239c2651cca31f7943ee1b383a710dd43ce1c78a72a197432c29a85650a91432e86590db83260cac86d50cb8ada0e9c38190caa1b7436c0ca50ef99e6363c0d38d688fc311d43f050eb85523aba872cee50eb6066c7d3902f0cf235ca7eecfdd1af635440d48db6992b320464a8679191921be81e886e9fbb3f746c681a31a913f760cf8fdca1c701e403a8508a1b3436468e50dd8ada42da247c4250ad6123c28450dba11a400a86ccd3f0cf234da866c19d19cd432e3b592f90c5246f2801d003219632c40d08d48a19706740cd8ca89dcb3b946d44d939b26066c6b650c580722d5285fc0a101810c5e073814712690bce80882f3062d42ae17a901083c3078401a4b3383922cca852c08d2189427611c8af2958b1874317828295372a6c562508f8c3a18bc140508ba342438280bc621202d422630d92f29a53137469447198baa174456843ff88360ffa38bc24901511a5e38b86970e31072e0e581f09bbf1b949d84d298dca4ec401a4d218dca43724f2ca4b147e14a452048a3a52e19dc15b8c67101e27fc45192e1154526f64f2838d1379343e1828f8a9a1300d426e83d49a0f2f645b98ba71d96303a682d1c90dca07ba5b6cb6d1a0a341c1818d08860f343c6908d29060e377a804cb7b0775343e69083050606343a716c63d0c7e274a02fc05f0149279e0a289e69baf1b548e34d219bae34841848e2c9997013c026804919953e561cb89fe8cfb319c3ee867d07160e344e9467d98ce1f744ff82e90cb6090c33e934706ed319e52084551475181621486051fc202246504bfb807200ec01b8c6697e700b494a4bcb86f61b2a594c00304f62ca45f98bfb127e2f2a650c41b1f292d766508b5c9a834a3c7b7900896cb1ad45b24cb3890611fc971486f8e0621ba655c425217d328e0718cb296bb2d746518cab035a350283cc07717d13ef67de8cb2a0eb066c0d18d8a9f7b039c7de400b801641d40084fd7809241e2008c03d0f061e3c05b80111fad41e604980370f06415c3c782bf016941d63c790daa0e3088c7dfc3051f7d41761d8833ea0af22bc3cb908e853f1cf431b829f067d414e842823125aa47226cdc0550456023a5b6cb6d060a0c1c6cd502fa05e3602828c6771a87350c565503999aa36040d38d56a05f36a40cd8d5694a329446738db70342358a812c147029238ea7fec0e101aa33ca7c6c039229d36261138f8c9a8b35140d18d88856f19dc7fe82b71595408e015802f02f140861cb880e9b4b03946d2500d88163662652cc8d231e33ca579c05115e532866518ca5034a068c6504c7198e23a542048e8098e3104c2028e8898c7468c0604c6198c631c407080db18c131c663880d5196d318e06e80e501ae318a00bc409002d400e6bd8cbf034e35427c9ccf3034235a26d2c0d719e533467c98d0a996736946598cd0856f174415b4ffd9a86175454d4f05883e3c127fdc4290a113fe62ac8e1e90c318f436688609fe733546d481a11aad3c1607a8f0487f7108c1e68b1f0bc20fea5e8cbd107a93f9e2948e9c9e673dcc3b585fb0c363cca7e0c9c908aa270a7d3cd8f1f4e36f27dfc14721c60d6a4ffc9ff14093ef606c8cb69f53180c7d2808e9d0710147414fa7833635a205dc2670175244613289109f3f10243a144b39fd20fe41e984b296b3012c5ac4f979ae6068467f4f939a02068464f4f05a346487207fc04f01fd048e0a281231e0a0c6a032c14500c93e3620a9156992f0a2c1478c969f17051c87281229f13106c2638f8382ae14224b4c4b912d13df61b1808e9ef3102c1e48d989eef04340a884b702753dbe13a928e9bf737ec10b8e0c9edb024c6cc4dd5860a0c246ea4f658c6e146c9494f63a17223026bac15718191fa611392c487274aec1b787a10fd20e4a5f1c2f717c5350e5718455154132b61f29118994b350c6ba81a11959328e65281ab033e06a46514ca596ba06740cd8ca49e9f051c3c24f4d99aa111470e4865843e088c6e9400588160012414c8651f4e20a243fcc9f1a06069c680486390c64ce2307c3df0b490dc61c782410c8a4efc1b843c38c1e118c232887f06d60b841e14f3d8dd2161c38391009e6b057c07c88e29e630924797c5850c9e18da370c2410dc13cae379875e9e07072c0f54e2b8052032a693c03922a131de2cd921521592e5e075927d07f1005e3c487f9002d2e2e0e482a70846166c77a83cf262d2dfe877912495f302249854af58ab6363a579c0ed011d2afe6d68e3b0ab638e255cc59b22152a9e0298055067d08be02a822f011d27a607683c08ec7031c3b14995a19a3a4a49fc26b1223163c4e54883810e023417248398df64d22407ca750fbb29bc22a8a688eb736046c786791b2d1d3601e803b006e31da3a5c39d13291cde1ce89e88d2b0e5c4fb46119bba38ac1838d268a0b10ec21e803485e70bcc0f641c3838a070c30885f70a0a))) (q (q (ReplayFast.packedGroup 6 0x93c0bc41b18ab206c2567c47f0f9d2a3e0439342946f2b3c57349bf873626fa4ddca8f073626ec1c88a36944f083c19f49fb93f6289a73dc4091cf53ca637491009b13053c6c440f581ea42fa78bc18109593bb620f841907a93b8632293289d9302fc07e49fd86ca3df23a5c54f09011cde4fe839b0e6e0e443a549fd873627f2763c40522fd3b16366902893fb0e744fe4e9f871a0e3c4d14e998dd643d43884e8d8d9e1c4273ad1091f3a1a3a39cca490b96291225ec73909790dce17483729a83350474c448189023a72716c6dd1fe10dc675f877906e1377e12580349b9b11fc6c9c54f0a3d352673485571b6d229e84f88a69a833a346df85551b7934b607a80a289073ce489344819b8a155c74d41e1a02a04bc76686c9090612040cc831f01420782691ccbd035a353a68bc5591cd5326e31086290d2127ee1cd89fa992f325c68b828d193533e65018529141533960b48b0893bf2c5452a8cf913bd29f63228ce4936f2a1c4db92f114f934863af88931d7e1de46908d2311e60dc44d44d2394a643fc4ee4d21a62a2a1a688c429084a1a3a2f5c6690bd616f267cc6cd0c8a0ba4672c2410e6131fe07180dd18fd31de2129212984b10a42128692881f000c207840318710b7e3f3920285b30b6416f808e90db1cd4378886d1ec127ee1ce89fa982b14a42ae4a8f87362a32513ca8f072e289a5f8cbed12ed0a864c182a085570aac7574acf959e11545524bcb97962fc40d481ab19512fc665881ad1a912f2e6738d63034e36325e0c3c908060fc2292d2ef0a491c6638c8bc0974b4d4c6e24b498d9a3fba002c0e100092cce32b8b48915b1014456425184a23052598d28d1b5d17b617785ec965718fc6724b1b8c7a4ce2457c049115d2b561b18b1a90fb1bd443e4ad18902377a307c6e50c1d298e11a8c76919708a459942c7809a0b1a040c42501010d569c9835491731c14948444b8cbe112a003c0dd000d22b60708b2a9147039c45c486b8daa2cc23b3c6d114c51d963828bf08e3330940cf8ba48db7367c6aa81a119990dce1cd83728cfb49246e046379f7a39921b9c86b06e518b636691c68c132f1c5c981a116b517fe36e87268443038411045f59d263a7c71345db8826176a2f6d0791fd909ce38c82728567186c31182b283cf079c690411981fa04622d3ccf91b8206846b645a587220e2c53c456584620bca282cd2d1a460c0c688448f8a0a46f21ffc0391e2d0e06794867e85e70bcc0f9437b9b26370214fc29f1b890ade0778fce853f36540cd8d7084e7457c56a425b8302400a0e8c0db01ce3352060c0c126a9073606f80e11c3d05d610f82191b9905b60a2814b1a4904668a2808e8183432c06081810232432c060810f02da3edc7e582b90a820e049ae416d818219dc08c848f219605748ca816d0a8214247fd8fe302f605d42c282b682eb432c060811902da15040bd815d0a123f8c7fd84a1093e19dc247919502ea169415b41758182057408c816d0a82142424990cb0a36232c871873d0e06124c25086cb039a132a0b6c0c1093e19dc08c848f02da162c2c385850c4a1ae489e88a30ed6310c151856527f6310a0b6c16d0eca07420b6c0c10942127c33b81190a9213ec0b683a71e6505b686580c109261cf425081831d8a127c33b816d0b4a05d40e886530ece09ca0e8d0cb232a15242b68a5082eb01049af416da19603042508493093e19dc08c848f232a1cf436585490ada0c44829911a8233432c06081812196046476d8fca823319dc08c873d2196030437b85f506f6194c2d3876702da1c8c2808493094213f40c1815d232a119c2a483ff0a36161c7d285ed1dc202b431b808f02ea05ec0e781d101fa0a7c12d45f583063b1a1ffc0c1093e432c27e85a70a92146c24983ff07aa05b41bd85010cee17fc03b87670232128437b81830e7a194c61384cb0c121b2a0bac17517950dee060812f02da030408c873d0dee124c36d90cb0b4e0dec0c18fd50b8e140427e919502ca19dc0bd85f5057a430c76d8e2d0cfa3e4a302d3b51b6117d606090cb02f632640b645a782da1c8c08c85010182124c250849f0dee1cf433b8f730ed6186c31286cb0b4e3d9c1de45a78bea169c1888fec8acb507c5f68ad084e71b2c1bd929282db030437b84a11159046686580c1074e0464391910e8233124c250849f0dee1cf4997872702321dac0b6914d158905b624984a10d9646641d9827a8233430431280410d960c4c85340c18aca42348658565030a25d433b90cb221605b4214856501421cf4060928f1d9209cc9208f730cde1bfc79786e50a3618b46a0837b0921030633b910b219605b42b280a1023203049cb88748233442c0b6842921ba432c2b28677017e028408c84ff235a3ea208cc9750e7a438c30290c70dca193c37f8119254234a20b6d0cb0aca06140b6427985ea0c7a0b6c3a702da15b477690ca82db442c4ba90e30572432c2b280a1232a1cf433b848f217e05f47f087650ece39d42a4851b02da09e415b8fe30a12058c1e24279814209cc13c42b7a25e3e5c15b8f929ceb25d437281191ce93f862b290cb02fa3bb273acd2103c634a2490cf971b8d228e2148fe08acb15943a983a71146442c15c90cb232a3edc52848a38cee442c7b990c72056447424790cb232a058486e817f194210845b1876b1dae) (ReplayFast.packedGroup 6 0xc1eb858517fd2d3e5e28b7513ce2ea25a6cb4d1e7e2d3a5dbcbad176e50544e54b2d958a000c2c28c369223000c2c28b2d179e244460d446980f201cc2344bb186c22ec406f8b228467000c1eb861d0b1608cc813497186c22eec0738bb08237046c4b88b40986730cc0014c178d721ac47c24be7975a08545d74bbd976a053460b4afb97ce2bec5de4b4d809e01245a64c3f8006102c2068c3e9e4b456c8b24f23846a4f6a61bcbad176a2c8c49f8bc297cf053c0a68bb296a730dc5a94bd397ce08545e94f2181b61ef277dcc250a113bae77d8a13067e1c1c7964ee9882a48da5ffd41f17fe272a688c6250c3a3442760c6250c3a3b043464ee380f201dc8434ecd8852136a760d41b0d213a5e92990b924a91ef622287bc9d1f39942ad8e689d071a049b94e738282052c6a84d11898a34426fdc73f1dd133966728dfa8b4f169c0d2819f196139ae844827b202e3bac0f74d119a223e0a116c22d0685117e19f900f04210fbe20283ef1fee117a57acaf51b21397672a8e510aaa3932597c3630e062cba729c69321a61a42619c403081a30ca40fc81f1cd1393e80984230959391e20984111d0538c62a492110a992cbe59783489c471c241a245ad8d5a16b2667c13b005e044c889428b8516333a6fec21b01fd37de10f82271be937569818c0507d9372688b8cb318e5370623e8d0d2032135a14cc665053132366468c8e9b17188c7d14d85880e10347394d778b6e503a3fdc3c908061fec1f84d2b8aae4cd2147c47d09b50a2e145828e99b337f4707828d19b1347e0a781471a55343635686b309b1324664885b710e933266ea8d0d0606347a147c28f199119d62d98674858f104419a40d981b20b1a6b6c47f095d333e6fb8cce971b154c480cc67148d218e791860b10c521b61cc82df266d218637586cd26dd1ef62028b8c8e93209448045ef8c8e17ba33dcb6907790ff601983fc8c331b34988426f8c7e0afc11f826e8b07160c43645ad8d7612c222bc6cd0e1d11060f191e087cf4b04792874883f7160c399863d0d9a174437691c710c22224443888f106e209495e85ad0cf63acc387821707ce115c220814f0f0218643de8243048a07ea21fc3d1087d35863728ed0863b232c18e422d845a0d222eac5d52099112e1f5844a86f30ba41bc43858d720e126afc5c703aa47826adcdcf0e8e19144e54d4d8ba221826a3c73f08fe3cf26a2c15d19410b3e33682cf24ed34b67608ee29393012482b46378c6e38621e7c9c9079e36d263fc093051a31fa690c703074e0ef41a0822b165d33be01c900b12cd339610c82231bf1277e4ef8e389967445c06a8cbe995f088c06c8f4e992310748c2822e85e70bcc18a81f298d700e401b8c6a870b1ac436386c507092fce11182251c612e5611981ea968b2e540d58b4483c307846bb8db303523532178c2f117e642aa57acaf51af53236639855b191923fe798824911fd277e6468e1f1a6e39344ef8d8e98ff088c8884995932a3712584c23505e52c162f985f1011d026e04a809b18c928ce51186870d0648324efc96720c2239a4eec6210c521a3a4e4c3cf1a5926de256841f2025207e73285551cd91f7e17790108e97101c20a8e5c850b0a1401691ca8e430a2c10b897a88f71c840cf847a8e43362c0d28cae879f0f3c83a8d468e3b1c8438e86ca8e574224914467d9ede09d401592448b4f35ec65f81ab1b6d14ce3418cee879f067c0cd8d6083c3357c6a241938ea6064c7a5819305fe153c3a581e11d2e37040a6816f079e060464880dd03721eb47bf832b1ada32446e08e530e56068c73583a1244a487c7118e8f04ce458a126c24d25d50f3e75e819901d2169c7cb867c86e70b5429941e186e604bc0c9837306560bfc2a7874b03c24fd44f289c9159a0e446d78d5b034639041d0925914090dee6718d61034236d21b9c19303c206642a78f531f8a03a40b590bf010604ec5d241e1a3fe064e0f081930a9e0dec1b98d851b5e0cac0cd8d5a86f70784766437383c2064c2a7837306560dea1b9c74b0a9e07848d48a6f13ca0e3467289b683c30784374812f196507863a581e1079e153c4d48e5327ea29bc4f282e914de05941cd87df13b907860f083cf02ca153c3a5881f13be394c56493f514de0dcc4f249df82ca3a744dbd3f514de2794174839b071a277240fd02317e60b743258f330d661b9479c8f21211207bc0c0808d20250f3e1e7854f0e9643e42338e571d26204e4078a41071a2b321e7c1650a9e1d2c23f8b0521f226a47278daf029a0f3c3728ff1095e3fa41f08181065604ac7238b6918fe356c40f8dc8879f3ed424583cf136e2b2a1e7c6290c4238b41e78f9d102526de4d489df135228cc4db4b059f6a18a4310848b05ba405c2468181267639d42564a878d9e175432b930520f6225c1a5883721e20eea529c6fd23dd277e4ef8a8894670e6c69049dd96120de458249a9935227741c88f8e9353294c519838f135127764ee838b150d34863758d209fab1b541748730835f47d40d74fbd84ea15927d4c26b0725353e11390b299eb0cac0c94cbb997633d2696cd790352353a677c68705ba34b265dccef0ab632ea7cbc111073e4b8a395c32b0b4d1ade35786b70e553df608093409dc70e647714f339e6632ce65984ae9e73192c5f98e75095a3cce0c0810f0502)) (q (ReplayFast.packedGroup 6 0xf244b78c3884e7020430e86b1017a1d3c60d801b1351046e00f940c80ff01fc165811b0ad6029400f8ee318b1029600f85850b0e25244a085cb127501fe05282cb047a09cc30e86250d1a08cc2128b690d721b1c2c3858b02ae01fa139c01f04e64c0a052c0a5059708f42c3858912de0b2c312861d06322f0c18fc68b04e7007c2c3858504e62b4c83b8ada86330d8416585530c4a1874345800307ae30ac00f85850b0e317c6238273003e000c2c2858708c22b4c56d880d20ee1fcc8688c38859708f4151c01f283a15d211ec6bf01020e12092cc550103020400f8ee300ae01542c2902b10822fc208dd435003e3b8c02b805500a6161c6288b9117da25a461d4107803e502a040c08118b5029600f85850b0e1b642fd408181020c64052818903160ee49f58ac5020e2cf2052c0810632029408d818d0306041c60f9085282e04941668fad16f9046e052808127d64fdc18c81070596041c2c58587077e0a8c40293eb180a4fdc487840f169a007c3128185023611bc84683ed22564a3c014918115f63044530858f284102960408319020e326435c80810c4a0ecc3b583190466041c487840f169a14ec05293ff031d029631281070b0a162c8368185063e44ac11e907f179202945e243198102007c31286c70c3a0c640c483b927d6404460283b70ae21a2c1f68c5e8ae31b1c00f86b90b0a161c2fd823d06810c6630e86b10ea2006c040853b0ae615c40c6818306324214a0b812505b60b340678b7c863314ec040801b0ae615c40c68319183d15c618c93eb27ee15c22dac029251d046e36286c7023511be60d8bc3181e2f645b98ba706c22d9c10f8cee8633007c31286c70b0a161ca0e85fb283244ec33b9279047a1074a0b8b4d063226a423745738036020429d85731932189430e868b063e0d74842431f98be007c00183d70d8e16142c3941f063e2dd452d4573803e1ae431285850b0e50742fd9419227619dc20e8b4d24f20ecc11e941708de4a9c4d4446f976a0d842374571803e189430e8572859745a459e423381f610945cd408184660624119849b078a14ec119818d03061a44040890f18662ec4317861d0502000c01e8585229a16d42b88b291e762444592868f0cee0b2c78a87c7029a3dfc5d188e716691a3e29d84668103020430e86250d1e18bc1408585229a2ca42818b250c3a1894347913b1886276a36cd41b280515c6317861d04fa000c1eb8585176d08ce4b9853b003e000c1eb86b90c4a1b1431786c70d7e161430e85870b161ac4119817f03160a042b88d111702420c63b81f10d1e42d49f845718c5e18740c58281003e16142c385fb17521b1c2c2858b0ae207c2119c3c50db21874312868d12e644f4207853b0b6a2174119908f017e02f40c293d7229225c45ef8b4e90bb1874317827d167a1874312868d10ba32ac621485d803e2b8c363831f0b0a161c56d8b7514b2317a36cc973003e16142c38429232e0f122c7c3611682000c01e83d70b0a161c19b8d0722fe301ca008a56814b3c94001803d06c21dfc2c7879b16d602945ce4691803e161c2c285fb1d82189430e94030d21163e5a2819f034a2d0a237cc3f177a11ba2bac01f0c4a161430e85870d2217ea2b9c68b1ba915c611990108a07007c2c285870b1e306c1398ad288df11bc5f381b90f621ff42308bd288df000c01e806f16aa20042308bba8103007c31285850c3a161c34885fb18863044571401f803e02040398c170a0615d442940818102187436c801f0a0611bc2b8857302f63d7c42e88eb92a22974498485d803e015c618808100a2000c61a8b5118822cdc1e48f6c8ae702044ba45718102140c0c3897488df007c0288c1700ae140c2b68b531249020600f91530a06062c0408c1727aa0ee430e801f00ee18bc2c2858b050207b459e4081982e1b1c2818571003e06244ef901127d623aa00fc573126e140c60b816110ba03e421285750c3a1b6435c86b101021c9c00f846e8ae7140c42e86b90d6226440b08081126e140c4c8816110ba15cc07c86b90c3a1ac43a88727003e4f5a4c8d405126f140c42e80f9126e10941b549378a06057c42e80f911c6264242ec5030d721ac460b893700861c9c60b8503126e140442e4937926e2ce46138c17179e2f5a49fc93f18312f5e30e86d90a0618bc61b827d12ea061c62a8829138d2f3e59c8c170e46140c4ba914d030e2ea259cc503182e1ae4358857100861c9c4efc3b90a0515c6281818b1672189430e86910312162c0c5862f05021614363901103e230140bf85711202277a59cc62f0c3a0a043918233167924fe001858518b22ce449f8bd6926f0704281458f80062f3c2c78c1a900b2014113821b17c12016607821917d5140e40285850b160d9c3638503063241b4317916f25d6505a281c8050d721ac41b38727020e140c60b8f23093613f462a8bff126d3c8e402908506ce140c475cc0511d5140e60b8503100a1ae435883670e4e305c2148b6922dd2fc600183d70b0a161ca0f8bf0993345340c68c1f958a2cf25edc07d0766294259ec0030b0a307c62f8b3d127e2f6a5bacc1f16ea0c245ed4c378d7218942c2861d0b0e1ac43488f230e4d201661b86b110092c961318267164930de64c8c169863000c201840b18612ffe5e28559188d2d9e0a2814b16cd2ea6317861d04fe) (ReplayFast.packedGroup 6 0x5547068d1d0072130402d8cd501ae069470c833719ca45fc1828e1092a310342038e1b1c3a0f34849492b924e04ec041892b1c32067c0d28d811f6e3352495c0071c4210442ad89270276055419584c1066e37e4672804d01ca431468e4927822236040ce8cd5036a04340148007019a03440778489207a153c2a885310afd001e26089271256389c70c9195230213146c0803100520cdc0ce8df919ca3354026908d019a46c464080ef1c3a387c2028006925b034c066492b924e0ca470c4927833e36048ca8e268983300c0a6814b027e05147108e0d1aae3474195832f064a12842608624820f101c08383351eee355a489cce919e6102c86849039ffa458c65245258e5a3a8c56544f58936065226cc32509b10db64bf84f506da1b7423e8903163e149445249038dba13d429d8fde8ed7014c80146738ce61daa45dc88326f1223627f84fb16d121ae1c6838f13251d5e66f8db10e5306746c345e782d210c49cf450f89ea0302283c9031f9a2da2136c6451226223413643ad8dd22f8c8274295877e0f141ca829486e711343df9382863b03041b442a386560c7a11ec38b0fe107a632a8d4c83cb25440f28ab503d207ee4a98703074e193495382ef06ba0cac18e41e983d229ac0f28ab5147a08f455781fb15623b6c3f58a0083f708f45578a950cb218f40f48a6b147a0e340f28ab51256249c0fd92e1155a143c500423d83ca4b5c55a41e983ca3c7c55a41e5847a2abc32b863d075a07040f281e914d60e6c03f8757138a28041d290ed207e2ab455886f1169107a60f283ad038208f455786570c7a41248f58ab083cb07942838a6a83cb08f45578657073601fc1c689c5147a25340f281e915560d7437483ad125a4e2c15e82db21ee2ac437e88bb0e5108f61d6837314d608f41c6838f147a4e344e2423d952a198c11e8a01075a0dcc535839b00fe0a8c4e282e905ba4e2c51e423d875a0dcc53582d5074a4e2c11e886b14790dce1b98507875a07048ff9041138a0e4451e4373875a07041cf83731c860e74500423d875a24b437886eb155a2ac42f38367038608f4283896f8a7615f21d6c753205628f455983ad156a23cc53591ff138a3af492c8a0091e70e6c351c38d0d4623cc44088931d710eb68158a3d15662aa496b8aaf075a29ac3f591ed1402222476d883715622a5458d85c70ba242c455649698a522dba1d6cb0d0a920eb24a8c7531565206623e86248cf7174442444f9905e1dec40c91430abe066c7ac44f789ee13e433d494188aa2a5a49fc35d1dd524ee1dc8a50922719143a345d59d86244c2ea4937849e377a15acd8b056924c619483c4921f0b5442d83a5041e0aca14fc90f053d24be35a8340922305dc5118f74921f3f3c5d2444b8dea112a3b1c39d0ec5000e0018dfa91db000c74142f380060bca38ec0030e3923ae00191b2917b000c5194533800614ca453c0031e5121c600191b490df000c7b2486d80062dfa42ec0031715028e00180a29047000c497480d800623b2402c003262d1f1e00188bc8e9f000c84f46fb80062c42373c003168d1b8600193c68db3000c90646cb8006302a363c003256102b600180ac82ef000c0bb46c5800648f2055c00301551afe001919e8d73000c8c9431580060c52191c00306451ac600191e68d23000c89c468f80064eca248c00309211a36001906a8d17000c438462f80063c1a312c0030d9518762e8932a8bf718f499545c980064f222d3c64513a9163e1218fb08b170fac3734589842e451a2c3c3c907e1161607282c68aeb188c315868a8ae719b4999457180060f0419183c48a4b000c37d88df0b9223b41fd84da8a07000c7ec91b489074dfca12447b842e08746e5446f85aa4f62207c6ed081d0a86757800301da0a82207c655260d0fb68588a728787000c4534385a00643ac7ee43618ce23cba1abc35708f635e40d58cbc86af11ec6da431f86ba1f7a18cc3950b4d0b2e1c68fd485471994436427f8a52120a139c6c90a4908f60e183c2845f02cc659401f8282007a092c037189d046e0a18dea820f101c5ac40a599f22812040cf7310dd01fe32286e0803f08641ab401b843e3b2a001c6b10c3a0204001801b00fe25d4092817b0e9e041a00dc003047a01fc8ce801b003e189430e868a80370204a188081184e007c092807f000616142c58975025e061c8b4801b138e07c44f285a50a05007e040861d00fe007c11e800312ea061c00d86b10e9e04bc8b48c27023608d4a0e812513ca271c2d2940880ff0704001c01f0b0e000c02a80571dc601fca10894080ff000c052807e820f3d7c475407f803e000c771805300a22e3c0d08b56800702042c2858b0006171c4ba812f020e01fc5cf8b2c80ff0494083807f000602044ba812f024e309c2e3823d0b0a18742c586b10e9e006c0ca9169138e279453381f1127e16948c08b4b03422e12083c23d00fe208c00185c70c4a187418f400398be01fc00181072611000e11e808112ea0574092807f003e000c31785850c3a161c2c5858904e62f0c5dd941d020e10a408d822f081625c48cb8213046a2ebc5d98bad009a309c093803501220a8c591941104fe004484d834f13a10a8e03f80810c3a1ac405e874f282a271a139c08112ea000c1eb85870b1616241518c2b188a1564093812f006a02441398b3b1b32))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101400f8509093e15b464f8cbf020236949a0401f80ae33ac202805300aa0d2c19f8ca9199a08640a0805b0e161bf400f83450fae0bbc44e81d11eb9161e679805300aa0d2c19f8ca900ae33ac66682190282016c01e8587003e1f5c8ed81d1820a07441db8cbe8b0f00f402b8ceb19e610140298ca9069601541a28ccd04320504010802700b6337c1818cc71e1617b47fe81d104ea3192215c0531952015c67584b919ee33f4039884283e7419ca0341b7842606dc10b8cd7000e109c07d8bda836f101c10c805b045e32fc0a280370efe1eec7bf8f5d0f3e488c3c28f8d198e00341808235016a097453181f319d2163446040c984322e2204fc30912d50266208814f0f01025e0ca84a7031d001e04c80071b52027c6ab80c91b0240e40d480eb1c32389c4c181b70312126404b878f0f5210aa24ccfad075248042a64097819236040038da9036e061c6408095012d10ae0648d810132001c6d4809f207203ac6ab81a91c320ed470681411c4e042409a84b7237506de0038da9013e032481c8d571b0206a470c83b51c1a042468e81b7190203a470882af060a339487341b79a3a001c6d4809f0192355c6c081a91c320ed470681091c220c140dd90e71a3a001c6d4809f019240e46ab8d81035238641da8e0d1c223aa43cf879101d601441098ce510ca089c030808f055e38a412e91730bc62c22064c0071b5203248fd8cd48193001c6d481b7000e36a404f8d57035a3b7c70681410192047c3cf817d0f22477c64040c9800e03246d443fd86661bea1c9c5b321790bc620e8d770b6e0ff2064c09f1aae042408081b71b01027e0648e1f01f2027c68e815305e205f48fd8c8119aa03541c98401084a107c20c8e211c3638740a4908a87273844029808f13fa084c6878e0c85e3032470f809f1a3a0bc40a481471c423834212842a85e3027c68e8d810206032470f815300a60bc47068f351c5210ac21283928857032470f80f900a627f21c9ce21082a3474046841f0832386c70e811f0f321e7c3fc87f5118216349cd8393096e42442e58586872704ec017835d03dd0bc66c080c91c3e0bc43d087d9072610942138e21247238a21c9c0c91c3e03e40a980530132300c047842b07261314713442b82a6014c0648e1f01f2023c6c082f10f421f6404f8d1d1c42006c91c8dd3046a38a21c9d0b70dba1ae2178c09f1a3a259c70840c985e2027c68e81b5107e383470880c91b02259c3d087d909310bc604f80c902a63474708831f077a0cb46c08e19037a1a44244805313fa10046fc804d08a600e46018e27035646048f2880d19aa38840a4842b1ba60c2410a92bb07261e7c41482f11eb910ae215802b019910ae4a185bb0b3a10aa348cd811c3204ec01481ab019a3352064c17d1902027c68e91fb19aa38448ef878f0faa03247068499828e1262064d1fb19aa054c0be8c8123be1e2c3cb809301c2044419680c91dbd12661a58305077a25c41a840c99bf20a4c0648e2723ca3d3222dc27b2112405c47f409f88b6027c19983bc813f116c7068c03021a054c24c8efd030e1bec19b8c811c4237e4672804d074a06f404f80cf19a9027e0a780d50982387c04f89511c4d027e0a78c030022027a260c0d5006e3e848ef4499877a116e0868153180605ec6c083251c4e479470e81871902025419584b7065a3bf402981bd0d8a386c1e487fb201a2de44718e1e869b11f44db43478f5e0d349e142f1a11a074207fc22701fd02660e08098836f05ec68e40a7a12e477a04cc0071b51025e0e680b6800f06d4003902f1fe61c746ab8e272462387c0db80a7125a012c89684c118022ff417884991c4a3fe45aa834703721a4464087ad0f623dfc3fe9031016e116c230863f0132025c95c865910ad12660038d57036a40bc7f98e2703063474080912d05e248c470f81b7014e24b402584991c521a449a04499800e06d481781831a3a0bc40da80071fe640bc6ab8e272462387c053892d09820404854879b0f5a06e42a9855b1c42058c3918ca1093238748708e1a8d23086c1938df8868f001c0da908d1fe50bc60da8007205e1c743488e0d036a001c8178ff30e3a355c71392311c3e06dc053892d00a2012c260908d1ff2320471281830a2e34741788e111d521e7c3c883471eba374c672913704ba458a38ec039006e34740c08c808d23001c6ab8e27036a3fcc81780a7125a13049188e1f036e012c8968b55223233920dbc411080a102c7108e1d1c36041e2618fe8800f001c713409f8d8a386a003c0071c4206d404f8d81020e156c70f923119aa06944988e18820f001c710892b096e133c70e809f1b02041c68e80390d22101c02784c1036e2d52348c0dd01ae32048468cd4836f24ac264809f1b02249c60181b71c1a339411388651c5224a409b8690836f24ac26884c9099e300c194832d064a38646fc81a5042a086c66a8dd31c521c743e380871f6d041e02784c10302060c6408e25006e03742ab90d7020d027e0038e211256133c70e8407009e132425b84c1180606740cf8cd51c320ca44b881b71a3a23ac25384a91c4a386c2ab803d066a0374496809f190106de7108407009e25cc0db89e692e73884203884c92e30cdc672492b924e06d4195813b011624ac70f8971246242344c4921292e3001c710892b1c3e254419589270276) (ReplayFast.packedGroup 6 0x225441288971f22198c028801f00ae01541f1842b131e25f46e7853d130e170433485c724f20ecc93688b704c6001a29ec07700f216a4300938e88571bac21586cd0a7a3a62215c05700aa2604746884f0b8e17044c5436d80a2007c323836d10b6031c46e436d8c8e4434028801f06da216c06388ce86db191c0138051003e0db442d80c711b10db61b6842b0ac30144063801e8a7b171c9c7442b872a191c331885b114201fc1cf88be86db0e547a08895104a0db42e3939c87c738e42228e3686db0b3c36686f100a2007c3888cb508ae0d2c26f80c700aa014c21588c6804f015c02888f10eb214f41b685510a62009c03c84fd159e38b42bf817b237a0f8c31485ee8a7b1d64483854e8a4343cc45844f980aa014497a4491804600843be4471888e215a215ce230e121b24a1943fd87363d021fdc63b150d0fde02b80550cd2492a1edc545090a1cfc27886dd107222941e183fb0a6a38b21b9c65926590d162bb857b02f60d3219ec6eb222a0cf2188c4f911150bd637482f50c490c3e5468a650716278a14dc5410a42147c31486bb0ed1095633180c706e508be06386672036162414d420b89fe4d6a0f9c4d71a1a11f49908fde83bb0cec1fe41b78296038c29e41398a6a46f40bd84ac824b3a3c6db41099b6e43346c6409f89e2030204dc7091ed2083c7508671041609541fb876517d204e482d407586221b1200fccdf00ea32fc04d817d003e335c02983b51795026e03a8cbf00ae33ac02a8ccd00a632a4012807700b6319401b809f02f632c404d8109024a33a420183c9036e0f643f787f30ee21e3c0e380b9215e331a0dbcc6500ea32fc04f817b1962026c00f8cd700aa333418083130e4a331a092c053195201d465f809f02f632c4632801f19ae015c6758055199a016c1a2849f19ee050c1dc800704ce049204fcc6500ea32fc00f8cd700aa33340298ca9193e077466381b703e62104117809e83e7009c03c81f307c508be06f822e83e7327c0298ca9060225ac3cf8055199a0774663801f19ae04f403a8cbf00ae33ac02d859b19fe086c2048e7d045d06de6328075197e007c66b81b7060207cc133822f8772001a0dbc0531952015466681dd198e06dc42041f380ae33ac6748053195231944b5879f0f22240c9288e9719ed07761358c4c836f33a40298ca9027a040402b8ceb025f1634082cf63023d01d602b8ceb004a01dc0978075198e07ac420825d0b1a04146329117036e327c04f8ce9079248cc02b8ceb19d2100c12e8053195204fc02d889e813f0154666859b19fe086c04f41b7806e21042c68077004a07ac12e8053195204fc02b8ceb00aa333402d81b719d2166c252849f19fe33ec67b821b097234aa0dbc05719d60d1401b805b079223043dd92330efd046e0c18cfa820b04bc03a8cc7108201dc01281eb00aa33340298ca904ea001c10b80e3020a077464f410580a632a402b8ceb013e33a42018742813f015c67580531952166c7cf8cfe80eb014c654813f00ae33ac02a8ccd00ea01dc01d8215023633a40db81f3193e313404f825d0f3e3c140828cf283e7014c65481dd830210aa0dbc11b19d2015466682150076014c654813f00ae33ac02d8c65222e09ac6268c9f094a0d1424f8cfb19ee12e42ab833482370154666821500a632a409f805719d6016c201811b18ca445c135889e823706dc08d8c9e836f01546668053195201d4039807700f207ca097c055199a014c654807500e601dc03c812f193e06dc88b80e3000e077466381f3989a097463141dd80423dba0dbc30100a632a40978c9f12d61e7c3fa87910f3600e409f81b5003e335c02b8ceb00aa3334013805b1bfa33fc0ee8cc7061e07cc3bf90ad19d20f240db858d07b506de02a8ccd042e001c00f8cd700ae33ac012807703da41b412e8c65120606dc921872319ed07ce02b8ceb00ea01dc5ad8403080a101c6748cf319ee166c38d849083bb0c040298ca9025e327c4b5879f0f6e00e409f805719d60154666807500ee016c10a81c727ca07740828f5d18ca16346798403244233a208dc053036a096a00fc0531952007c08d822f03e6327a1a2c403080e33a424f8cf6845f04bc08d801f00aa014c6668219195205041a5805719d623bc19f870908fa136c24f8ce908060d14632800b01be08bc1db8006868b014c0c3825a82370d2c0128077060223dc66381eb023609d466f8305193e061c1e2411b82360d1464f411b98ca00dc02a8053199a086402b8ceb195211c424d8189030633dc117811b196111c6632801f00a632a40a08471197e05ec66f8cb1021204d43d38f7f11ce06a400383b719cd11c603b8301004a23dc66381eb0046194400f8053069600840da8cdf032a29445d283c505ba0e9c8ff817908e214fc4b6838d121911c6039807908e214da215c19b19610d161828cde83a31c2c1ac401f80a632a402b8ceb19fa12e467b8055199a08640a0805b085633cc202801f0ada32fc6d28f7d193e127c49a8ce8803f10ac00f830100a632a402b8ceb097233dc25b834b004a438c38586fd0bfe161c674849f245e158200fc42b03a233a40298ca900ae33ac67e84b919ee12dc02a8ccd043201d403c805b19e6007c284856d122632fc3dd88b283a310ac0298ca900ae33ac67e84b919ee12dc02a8ccd043201d403c805b19e6)) (q (ReplayFast.packedGroup 6 0x4ee2371c407081a39241e68e448d9701341dc83b5000e20a43908e428443088484a43d98792100c1ec46b99efe214234fc04f080e06da34cc10d2141015e11880568d2315bc909468f8472032203ac423142601d411a859b0dfa4742346d22f006642b2333c8bd08cd198636e880d11bd18ee331844c8c631c1c17d86248c2f31b463281a118e5185611a80c88bff0e5c2188169270a1a9434c869f0d4e18521a2c52f0a7e3c0424583448047008c6768559197117de19f8fd9068117be12c816f1e910b7e980839b05bd17b62dd8f98803b1214977801c8b83172c2e88a8a8b771b5436685a1a05629222bcc4fb00a1080e29d857883a7078c76781d3040616822dbc1e3006916ce69693868b131ab48f8458784f61af40be85228b034a640ca45778d661ab41f984d48ac3398c68b8db485073bbc68d82828a7b1c24453450399e641a44238fcb1f4d0cf61ae92a7067e1c2419542c1873601fa0fbc6f10732419444b8837111e18f437186cd0ba2103c95e9289067a18c40fb82c1080e352a1d6c0c70cc20fac43c844f08a2171c2298617203a1a4a1afd25f0d520e6c80f4129863e25344a9868f0a7a04a408a88cb0edd095e75e86e90e82413c7a5839f075a0d7c12b8503127d13766c584dd27a514f638192a68a6f0b3c72944f78822105473f43838706294c824815310aa0d9c1cf91ff037a3af41de88831b350e0e8248a5306ce0e7c17b8383287213dc22e872c85eb055c221429b8a5e0a6c578857b02f635b200ec01d05e9026e00e809a8a0f00742834521803a22321d6c01d075913de00e84f689f3007449b4233803a08ca26ec01d1e69132e00e8b04892b007477c4193803a064a248c01d13f90b6600e82d884e70074139448f803a123a08cc01d023109e600e8278891b00746844487803a34a2234c01d2011070e00e81c288bb007466e4389803a0e22223c01d1895110e00e8b26808700740214251803a0942215c01d0bed0fde00e86ca87c7007460443ab803a2fe21d0c01d14610e1e00e8bf4870300745f44375803a2f921b6c01d17c50dae00e8bd485ff007424642d3803a2f32167c01d17410ad600e918a8527007417f4201803a132a0f6c01d1731032600e8386811f00745c3407b803a121a03bc01d05a501ce00e8b7a80af007451a4055803a2da2029c01d09b900d600e803480a300740474047803a0daa011c5570aaa32da010c4550929007e88f9188803b1d4c02b801d00e6007c011898c803f007402b801f038201dc02a805100a6011c27c82b116ba245c1668165073622d41ba87e711360082023c3a500ad008603b8f2b0041007600e8677008d01e632b838080e73af402bc9250ac2230a010c02100ae231c2b0895680af0074039807908d6008e1d284f88043014c0108051003e07045d240218042070400f4021803e01ec00e8023004215ac29f817900ae014c485847d0d1901ee028876a80ef255496b801d008f01cc03c846a804f0e9c90840258282032200fc469003b009c4a2801d00a2014c0128537003e2e949ff9002803f007401280470a6e014400f805500a605fc0c4818b179643bc1da83b719ca21fc00390fd00ee014400f80db00aa25644628459051a3f5c63d4077818e115446440478a6e0144029804702fe0e945e5404780a2014c5d28a5120060e842484025838207b4492401d804e00744af8051003e3e944ae805500a601dc03c903d21f60e9c462860312c2174403d401d804e007402b8051003e0e9c15a401d872a00740128053154e0bdc597401d9f4a015c028807700f240f4023870b0c06007446b88cf0ba2007c7448e95088a231200ec0771f4a01e4023870b0c060144167801d003e0a4c10042cf872e245a023d03d1f4a014c03b804721f62362023c39712323e94029807721f500767d2801d0ba2257200ec39500aa014400e4027804e0b3c023821512c60e7427c88c4842b1c0c7534047859e009c33b805700a2014c00f8d631cca397c202804706da34ca023c0470602009c73280571cbe1014028801f01b6014c6b182cf0cee25ac3cf87fd08b9011e0138e6500ae397c2028051003e036c02a8e0100a6358c1678677008e009403b83ab1a6600e409e845d0f7a202c10b82151efe001c6f391df03d609d464543ab804e399402b8e5f080a014400f80531ac60b3c33b836d81b611744058f7f034e477c6c6818119150b3e013805700a2014c00f82b5035a4d646b342b59cca111472f42918a764d32100c051003e015c02a8e03088a3812013c027074e258c028801f00aa031c0f688e1076e19b415a41ed80a2015c7ed801f00a63e4c0d084451acd009e752802700a2007c1ca807700f224947a088971126223c1b683e3085607b44c083f70c0215dc4c541ed8ef23e441ca807700f207b410083f70c0108063bc86630e6a014400f805700aa31c42e0893d12ee16046e7864115fe08047408e05088e216414888cf24de0eac290420180a2007c02b8055008e014c06d84450886359c701885902820a4410041ed8d9a223c39a8051003e015c02a807700f216a430085770a7a161c7408443059e07b46ad42cf80a2007c16780c7119907b602b8055004a01dc77081ed13964acc1308cc48b0f11142d58e048a7b14f483945778b964e5429ec4451d2910ae013894887c70e547a088930ef2) (ReplayFast.packedGroup 6 0x155c01b80051aba04fc0258c2303461814721923103fa39340038411036e38cc0f58e450952125c19141eb81ba4692097ce55025e36c400281eb0ab2393421292130c0907ae643849f1c8a124c2508195006e00146ae8db10096308c0d186051c8648c40fe8e4d000e102c0db83231c6504be72b80051aba36c409f855304d214ec0448c87025e127c2b58e45236e3932097cdb1000a35742bf80f1007b48c401e41139fd23912078c0050c0902260028d5d1b62060401e40599b6200146ae8183007b066c6c3401784d236c2002c0051cad004610b8dfe800b001400b80110ada13148c0802f022634842a74011800a308c008803d190e035407080df19be3934708856f0ccd00f60088059007a392202cc00502a642348f28cdf0062036c044403d80b2391400280171c6600f40c38d871a5e39440a7918680b3001400b8e33007a00440c581871b0e34bc0818e5100b2384491687a31022034c0a98c2301e2393472e80db244e337c72c8423213903c62b78533261d0166697805900ce32bc66f8a5f2371004672880050022321c0c3803d1b0e34bc08180171c66053c0788e49009e101c3c28223043e0a347088de31c8a04bc7de40f1807a361c081800501e2005c719814f02a642340f5805b0f0a084c1138b611cb1004600b8e331ca2053c01e8d87000a054c0088e49099e479419580311a5e424c1108e4c8023005c7198e51029e101c01b804f05e63d743cf803d1b0e00140a990951a5e0cac0c484b700210bce01e8d87012a005c719800502a6088c113828d1c22396414281ed1c9900467288407009e02cc01b8e33029e165419a801120be1e3c72e8e4525a2455407c8735019208d4414403d802e38cc0028153287246540bd84b7099e394468f8d2f1c9200e4027840702fa321c8fd817f19be035401e80f905e60ffc6a5801125a2246c30a8e4485e7084c1138051084e396201ece511c9a39742228bbe802f00141da8e43002e337c01e81ab1b0d01761dc8e10807b005c66f8005184620340a98115287246540bd817d099e0cb47288d2f1c9237fc0a48407190e035463586ad18460ee41b186cb000e036410b825d00160bcc2ce8e44802f001400b9125005246e200bc005098a133c7288e4907720ed420380170312062c6978c6b0292017200bc005002e0ee400384c51ca2133c7248407076a12dc8fd8d8701d6260c611880d0d5a054c08a803d109a34bc0c384a9190e391406f8095079202dc864859e850b3de4722405d800e321c06f800501d6308c40686e9019e46e422d802b172a0cb43658dfe807b148c72e8fad0ce6153200bc1c1000b36c4002803d1ca2155c72a8553002e017428b88a9074e152a02ec017065636c46c3819d25be337a01ed195007a50ac96f403da32a1d5a002cdb1002e0f4c1a38e49002e36c41348e3302960df472881eb07f23fa4142908d065639147268c87007a017400243f9868e39241be8e5103d636c400b826900b60cac01e437d868e392400b8157236200c409d43479b62308c02783f902ae46546c384711a5e00e41a38e33033a067c8c0811519be390c017802902260cec312837d000e06dc57e84091236250c72c434787f246546c383471b6111c600b832a87f3005c1958e51080e36c4027801704d200f41e9d3c51b0e0d1e0cf83291c8500f6697803d1ca10a36719821f07f100f66d88039029a2d547198db1029a06e41a38064802f36c413484b7098a133c7288e49029a013c203803d1a5e00e414683d3190e005c86b833487f31c946f140179ca2101c0278db1029a154c75d83f9002d11263c787f307b1005e6d88e511d7638cc697814d000e005c1118e7d24621e7c84a8d8687f338cc69780391ca2134c72c92d1044e417a1e9c4c51ca2133c7248db104d20f4c2ab908d1caa337c0c2872887a739442038db1029a12dc86a428d9b620a341948e43034a4d5a146cdb1007a06640c7832902220a3472181a519bd0a3628b935d1d7a097e75783c0807b131472884cf1c92134425b8db104d2308c01e825f101a12a42538e451caa0f246d5403d984600f401b8e45190e1b140c08d87033e0ccc721426981ba035c9ab8c8684bf38cc2628e51099e3924203804f1b62053426484b71846097c19a8ebb0aae395413484a711d6390a134cdb1029a0cd42a98e33025a39640d284270e41097e0a8810d18460864113821f1bfe39646f18929104507ae20886e30113424c726401799be016c6d88e33000e30846118c1d01660694721819d0c0a395c6c38111230239442e78dff18fe0974414833b002e39248f284cf011207ac04583f883d700cc1e988a703d5005e63f826904be0a3401b82230296038c203869f115e3f1c4e48f0b09c2005c99c844908e1173e6d881a5066e390a274c1430972391472c8409006e012c3b48e1109d2230441087ef0fee1fe45e085a90b56174c6ff876b00dd13a60258e591c8a12e40a187691c22137c20480370b9e1fe440d84e925a2175c3bb80dd077236c22e7c7691c22102401b8bc10b5216ac2e585cf1bfe417c3b5d17501aa337a3b4c409006e037c112877f0eee417c3dd87f91182172c5e04735837607b2396c53b0af51c967198c230432088c1138dff1c22217472c472381c203547268721a426337a38ec17f1b0d1116222871ba3f6337a2cbc2770b2e))) (q (q (ReplayFast.packedGroup 6 0x6bc020817f02f600cc0e49023090a119c51b84ef1c9e34dc1838e391bee3e2a0d7c15302fe05f47ec9439035e0724811929d090a119c28e91950266207a0d7c0f702fe05f40bd804184220fd42778091095a010434785bc834f05fc0bd805d06821b2476a415f9a760c1471e413d872e0e3451640798d2a28e203bc15302f60c7c0bf817d23f63f64002875302720ee41db89c100f201741a086c905f2491403b8737027a34cc0448e011bce322c93a81c70f2501de76a807680f300143a9813901ee07040a9817b063e26a44e0817d23f6059409883b9076e06d415e8d9b226e100409e82d5041e057c93a89bb073618fc53986f100f211544d283911501057e4d489c102be02244dd89bf073618f453986f100f211544da415f935a26847b0839b035d04f65fd805b0e6e34cc71a80891bce49d46738147043e264c062917e8273054c07b83b9076e0bf47a58ebd24c20bdca1c8fd9068208ac6cd92dd0bd20842099c39b073a27e2097c36f14e6170469f801b1be9047e6998e351bce006c6c6411391a6044c6928ddb1b0640941848fa88227044c6cb870d1b21044e1b78a730b82331400d8d3e820f2754526838b14f504161528bca81f327dc5168391133d010e37b8cc100861c9a078ce351cd21c3473840eb8dca0f848e4923e81c31ad45af40a78d661b0436486bb08fa21b41a140919a360c840e483e10bc63412044ccc90c210176356892e80b31ab435a92dd068100f61528eae802f00f400b8005807a00146ae805919be03540d3812f190d01668fd8e57211a00f402c8c23190e065c07080df0ad239343338e10807b0224008805d1cba3aec01e8cdf000a35740d3871c80bb00f4002860500ba392420c80110aa644fa02ec03d0022154c0448e51000a357402c8d2f020204f402584070f0a03c407c805d1c8a022472880051aba12e420380591a5e040409e9091020a175c9848e5880bb107c083403d8022154c0448e51007a100420892131c9900f60088089007a392402e8e4d1d7603ac0448e51000a357425c80591a5e46e4834908d0122321c14280a70e86041e109828d02be0142053c287000a357402c8d2f020204f401c804b084639644518e1107720a345c4405d811239440028d5d0aa642349098c87083e109c274403d802202240028d5d00ba36c401e8eba80bb00442a9908d23f6321c6c386491c9a00146ae80591a5e04f41104011802200146ae80591a5e040409e811f0f321e94a034011811239440028d5d00b234bc080813d009612dc25c8e49023e1e7c0089171022500460028d5d00b234bc080813d023e1e8c40880891ca212e472484b7184601b4275870b002236c402e8e3325a2088c10c841d1c2237fc15682f119220a74476405d8426029c72c822500b9029e0af80051aba01646978101027a10745cb82b5014d00460da80051aba18140cd81a31b0e390c0088fca8113015c0998db104d2154c0028d5d00b234bc09e8039009618140cd81a31b0e390c0fe800702722d540998db1000a35740cd8d870112393472b8405081639240838e448273085c1118dff064e38ca099c1c100af00146ae80591a5e040409e8057026604e4899817d014f337c0538c86827304cc02b8005027104ce0028d5d1b0e04cc0cd8db0835303a40c741339b0e015c0028d5d034e41a466f4057826639340028d5d00b234bc080813d009606dc0e68d87034e06a466f8e43076e0ed415780071c6633940738785023e3e2c20080570f3d07360db817d190e00146ae80591a5e040409e80a70e3506de0998e4d000a18140028d5d00b234bc6d880e5050e040409e804b023e1e7c3cd81a30f921eb472181b905520abc0038dff042e4d0422c82c882733f2c3024057860200146ae80591a5e04f401c804b1c66246c02b800701ce088c7ae91db082639143468e58826710940998d87000a0bcc6ae4133a4a2022691880f080b301640f580590112393407c80051aba05940d381a91cae337c721856f0312260c24c408980b200146ae83351b0e022407581a719bd022604483351b0e02dc02c8187093e321c722809501c2102c8e281e51efe01640c38c87006e05640028d5d009604cc0d4877f1c86084c1db83b500a2001c2148bf2811301640c48e51082200146ae8143066a361c229805902b2012c72e8089190e00dc07091c30f1e1e547c387831002084c230805109ce13ac25c85d91c92107472c4011a1d60abc0088006816f01640bd8e571b0e073472280b71ca210340028d5d028612dc02c81390aa6139c044881d190e3dfc0db4139800a35746c380b7039a01641be8e49099a069c66f80eb130641a409c89d886fb001405b83e51216073402c81891fbd02de0e68e4500b213b42778e57098639240bd81871b0e321c04a8723089202da1a3c7bb07b1073624f81cd1cad0cd60bd805883d705ec6c341cd800a357402c817b1b0e07342a981eb083e0bce0d3872083d701640c48e5c839b01640bd8d870112321c01b80051aba39440a184b70096069c0d48cdf1c8607ac0e6856f036e393483490eb0f1e0384157800700221e0a0e6c05903d603ac0c48983006e00146ae81430096139c1db83b5102212640e6828d00dd07ae20084110d2239320dbc0950ade4714726412f82fa361a044c18700b3022402c8c871caa04bc72881951b62) (ReplayFast.packedGroup 6 0x282a1dec75315810ee63a98a4a876f1d4c53c43b18ea62b7a1bec75312950d5e3a989d2867b1d4c56b42d181be3c6a12fc7531025065620984151cf505561ab908d0e320f3c0ca825f0776055419282a5812e0d0c089425f85aa3aba0cac3c10ea6097c1ab908d0e320f3c07688f9059a0a8416882a5005600a40ca818f02a20cac19e8efd248a126c23e84a50ca613545b0923e84bf097c1ab42aba11a0aac844437980a611cc77341a383461412162c4ff05890c46002819902ba0b1627d8072858715ec221857c85133eb4834857e83d314a436686ef09c20c44988409d8a524c4444488370f7e18f422a8f1905121a9449c406f904a223c32282410e621ccc32a86ed0ba207a4903903b081e3acc38782c3058a0f2c04e850d080e053c21c806e84c70de41be8c7d04c631d21bec26b04ce37421bccddd1c1e0994642437787a200d20a4c145029236ca00ec54500390dd629a86e105f60be4247436f8a5205a49bb888126221a6c34e90350a210d7e2e385cb07d90d0e384881880bb01747d9434182ae13140c8408d811a021423543359e0214fc08b82b4832341641958190864f0e6c0b4837886471b94191424986ba0922183c6ef060d0bbe1ae82ef0e0e0e94955431984ea329a187c1c10e590c1e36882e90fc1045e36482f9022e0dd2179d3a108da418a053c5c7014d0bc602983870256049c17841d38496074a178c6e5006a014c1ef84ab226a15e20e9c2f903a50b2601a807b17a10aee039928e856b1c24363401d8e02122c00e42af89da030214ecf5108ea4e84309878685170a2c66c428d941e288421883eb057644c200fc63d003d0a1670b8cd3034a369a141c15d00e509a613a82310a66329a006c00d213109261d28042845b1c141fa8ecd0b8508a66ed8def0e1a37d202ec6ff0e7a0ec4750820f216249ec82e805d255218bc8f2422188561a4a084c319021108460d08cc68017103400541eb85b249da0e6c887112a3fd20e1c6c909b106de17e8e6a835f423415841a784920a0430f845a834737846ec83091c5d065e6b78dc30b22068c0fe8e6c831714840af818b25ae153a0c5c2e302be0cac16a8005053d057e27984ef00a9008e0118cba827b09041c781691db225a41bb882f0d3a222c4c241399db222047a88968825f2c744498ebf0c0e20bc1af412d8d9a1d2444a411f8a960f3a089c32b20b2063a082c38d002d040e1b3804281ef0d9c02c83c50386117464e8c25078a44fc34940f1820230ba075c395008501d603a87de8173159c333401d8e7e0072058c3b3127501863728060814f023407540918452024204ac6cf13c1020620384f680ef0bec01781110459010e02183bc80b31bf41b38506808700141df4041949629e43f88a0a800b010439e81bb0e064d5404a808110e2045429e804126aa025439e870301021afc0dd83b9076e18bc3588871207a4b5c326861b00b20aac314862b1e3e00140e08043030e06240bd80b11fbe119c1c083dd00e626a403b80a71b1e06ac67940a79352203c5c68f95071a0c3a021c3b900821cf41db8703012a18bc0dd93550102479435f811510461ac4021903d25ae193430d8059055618a43158f1f1ee600140e080f7014e05fc0c580b107020f5434783dd07be119c0398f7b135201dc05c81131a85020602083b9076e2b5404040a7812a01049aa870303761cf407b83b9076e029c2578ed50d7e2b540284095876e0ee4020903d25ae193430d80591e3e4d5438181bb1ee61cf400281c10d661ad4374858900ba34841158d1b25ba0a0c019802f199e061c0be818b23024b2c233811f012a029433086e51c9e408405cc3071b1e38e40978a48812b119c0af89011d21016632880590ea101061dc8041076e162456a80f703760144053809502f605fc76a4095876e010405c80f7012902e61db83b90082041419f4095819e2f2a03cc2fd1d7a117a030c3e109963b42020d02b00c2025402080050ea604e41dc83b7138201dc1cd8a2f0b4a26ca03bc1531c6a39bc03b810d065650ac8f284b71cd201e40c481ed103d01e6738874b044e04b203bcd8d1c6a34cc08f8103060a439c89b82191c010186815815300e60b7416b82cd012a0104002875302720ee41db82bd00c201e4099852702a601cc16b82cd000a0ee41db8e3500ee0c141818d331bce0cac04884ef014e017440f841f26c501de2938139076e30a40a983b900ee39bc19584c50cc2207c52481ed01e101e62938a7b149a01e46c68e35071a0c1418181691a66379c585810d0122123c77e82f9068101e609e807880c3097403080b900f227ec09e8a930c7a1ffc444883706e62a0a04ac041038200143a9813907720edc81589a904ba0b3416e8095035e02e609980619c6a39b46c68189031634cc6458967060a4b943cf879100c102560e087530272010416682dd012a40ac0d7409582a601cc166825d0a4e04e41dc83b700ee061c19584b7080204cc2778e351b1a322c7348095029e139c40e8f7f017101de16683b9076e065c13a8133023d01060e08153000a1d4c09c83b9076e05ec7ec91fb02fa0c7c02d8077059a0b5c16e80730802069c02081af026634cc71a8c8b19ce00e40a3830501aa45fc10f82271bce39c419085e31a3506be50f8b1514aa2c4c3f58a88808303dc0a994391fb205f40d3817f02f6)) (q (ReplayFast.packedGroup 6 0x177c5388d47145e0e444d990ed13f219948238aef1d31078e0138a7b196a29a20eac02714f61bac0148a7503a3062453441cd94d2171c0138a7b013a07940148a7501ee29dc375818914e6172c5388647039a212c4fc41cd9f56225c44787bf0f8a0e741d641898e0e42c439d91e90e3e27e204ec02914ea03dc53b8a69004e29ec1db86eb25da225441288971f22198c04686e7145e0e444d984850d9a1cfc29a809d1d32115c18184df24da29c437282b512f212ac17d83df025b0804247409d811a14d40148a75004e29ec2e3809d14e2486c6b086e503c60f7c15a812784020bec247409d8b8e1bac1af85cb13f222e4539409ba252198c534408d802e009c53d83b714da023453b86cd005229d404d81e5224e29bc81581c1145e0e444d982dd078a0d8c1b28551059e25ba04dc09b14da02340148a75004e0edc2948a6f09da4c8c5178391038201144d986ab02560b74231818681370edc0138a7b14da023453b86eb0d9a073441287cd1d624004354847d005229d48158a2f072226cc16e809d1d8a026c320853b038229c462b809f8dca15c204ed02b145e05940138a7b076e1b34375802914ea0e5404e92630265027616e86e500c20eec1a587111abe027a04dc02914ea26cc1db8a6d011a29dc0138a7b1d8a1904538806114de40ac51786eb0d9a3ac40b289051212026c04e83a513f101860dd81bd00c2132c0f3805081371b9437586cd039a2094758816508fa1c2404e809b0b8e177c2f885f308ae29cc26f88db026e23ac0288633014f02fc975409b8dca1bac36681cd104a1f34758816520021aa48f08ed1088207541ef809f069e029c22b84df0136049c252929f0069029e1d788970f8a1b3430686eb10761c3460a855f082608bc096409f8e260c3426f811d013502762a6815481371b9416e864b09121cbc1ef84f925d609f405e85b6811b00a407b8a748053009c53d8a6900521bf436e83b70c7a40ac51786d50442149c6348a6f142e023453683910dc20dd44d982f9022e153c27887cb1c5a3c340c0812b084648bc039827a811b009c53d83b7145e1b5432b863d0e8e1d748948b33111207943788395026620dc04d4029804e29ec1db86570c7a19dc53b86eb0d9a027c536809d14de4c148948897205614ec41b8a2f07221d9c0e089b314e2193c37281d3011a193c8158029017a093c971828102560af403980a70b5d02365348677076e009c53d8a770dd61b3432b863d013e29b4894902b145e0e444d9876714e21b9432781d3013a29bc0e09305112a209444b88370a762414484858100a6423405f818905e2171c109808d0bca0b5c74c85fb08ae328c539834f196a0b1a04fc73f076e29dc366802714f61bac32b863d0cee29a411092ed2252149c44b8837013e07943738a2f07221d9c4d98a710c9e1b940e98335068629bc17d8b1b091e171c10083df2281027e0138a7b076e29dc3758a6925da225c44786cd0cae18f489482210a4e11fc39f8677096e4c7c5398d47145e0e443b389b314e2193c37281d30c620bfc247854f02e208040e0848707be06047f883110ae10276294936e804f4b5c04f8a6f013a29dc01381e514ea4e5c9aa8a6914e6150433d8a6c813f0edc04e8a77004e079404f8a6d25ae07a453a409f94d2027453b802703ca13841db86cd0e7a11fc38192d714ea0304369934f03a229c429391bf0dca05c47f8862507be0e02013c02714ee027604e92d714e9009e04f802714e9027e04f854303820abc396409f876e1b3404f8a6d14de3e64534409f8cd629d40e8853523ed02766348a6f04ce29b476d89f9013a027c1b4409d876e28bc36a809d14d1099e1338a6f0a1e1504187426794d219dc2a9845508ce3b6c4fc80c719e6140c7e58f548443196431e93111112220441b8eab20864dec7d58f6113f20e540f2809b813629ca0e8c1d10a820abc14d41d18cee18a411089f914d244840e8422194d210f414380d10cee119c40781d1018e151467841d183ca203c21d842d03a227e476d8a770d86497453941d188ce203c21e828701a2031c6794189a65e079c1c383e102560142022c045038214ec2bf857b037e15441948bf6830f07041e283a11e1214dc167805105563b22022c53b03824bdc02241599d3a324c1338470808f06f40e08159030e010c280804682b305ec0c4800502b2469c250849303a2153c8d48ffb044217d45648abd1fce0f2a0e8c3e326c1061e1d38186827b14a409e418782f6061c19583b5000a05648bd904b002e001c2a589471c7e36546b88c930446050406f826711ce227c3c784010faa0744284422184423bea268c27b1052273a266c53b033101b603683051f7e138c03244c5828a00e42c2449593063edc29c434d892a0b745c1432988fa42ec256834d079a0ca426d444382ba110a0b1c42902c60142261c0050b0d03e63a980f880831d4c02044af8ea626ea24dc7530e6d12663a989a8892f1d4c2d244718ea6271a052c753014911b63a989bc88d71d4c4f244618ea6269222fc753286d11763a9894e88b71d4c50d44598ea627d2224c75315d111163a98b0288731d4c548442b8ea628a2213c753159910963a98a1c881f1d4c58344058ea62c021fcc75314490fd63a98aec87db1d4c54643d98ea62c5a1e9c753135d0f463a98aa287971d4c57243c98ea6) (ReplayFast.packedGroup 6 0x4e00b800502960844181821f06a21f4c3da81db0026439c66842118422354a05cc30306a21f4c3cd87b5017105b66ce8d9f1a162db4241906e816722ac0598303043e0d447ad87d3191a50a457a40b983b641bc00991611a31006e6858d7b00363672059cd53033635f2032c3b30166320c0028dad042638fc0348cd7033a360c8ca83b31c7600146d680b31906005c0fe80a119ae061406b8e3d0aae0604692806506123dbc6ed40b38766304c0028dad074e02cc0b68553042638fc10a8abf1c76155c71e80b919ae06749ff8d82842b36b48ca818f0666304c0a8810d03ba38ec2ab8e3d1c7e129c358416d876600140b682139ab236b49d2819b03fa360a0b6c3b3002e00146d680dd02da06e43d68f7f042609ac6ed825d01660e7c10a83b318260544199800501660a940fe91df19ad08563ef8499248a063c0cc8531204505b6609814d02da44140ee8e3a8427455405a8d83012607f466b420984620c620e6c21d039906de0db8cbe83cf1154225886310f1075e7e58154835b11541e8416194a2465408440df9b5a36fc6c48dc68177037c05d40578b660f22023c0470122010a023c3a702c21c2c0e08005000e015c0d680470a9e41c469e41ad838202440d64161874e075c0e090b7083610840b0942d008e00142a78007044634f47498e79062e3a1a0ebc1c101220e9c0d6c54f1c7d05667378cfd035a35c2048c1c1233a0ed40b081e7000a1a4c1098047000e075c1048367057242dc8528c0d08020d740488e651ce218dc6998e5f01ce08943a18d63065a4ab48b38edc8123015c0ac90b70842011c002869304360854110847f0a6a130c5b18b651b26024425a42218a9617d20acc00502b2001a10dc005000e27ec0acc83d24c22c340be817f0a960562104c367042603041da804703ce05840028693216e108497d870306ba19348d585350c3618a48fc8b651f7646fc1a4832102fa13420ebd03d02c20014109804703ce0ed402b8367057242dc8528c0d0842092475e820903ae085634982150a9e17d2104c005034e4cbc0be80bd035e0c8419682090d7a0de4587848c842b12bc083421389de06f424841338266041a0f4c36d1d6d079e11d81bd02c5078e167857e83c30e3c53e41d78a9e39ba0ead327112e4ba20c3c055030d074629a8dcc839b099416841b799ee156c67941b184323d6a0cfc499002d06561438ce1108e3f2c83481e08313171c2fd4143a3fe00844e84129a1ae131204ec391071610e2010c021013a2bac094839d2086225c3e29055088904a61ce902b14920e4411f865b057e18fc76186d5123a22247f7826d0f821f1441b86f103ae09bc14c8b2b03a219fa04ec021145602744408189004228ac0a1842a813b10ac76185a0804318fc33b83a7013a2b2c0ca842b025229241c88dd7111222043df8f511da63c7c4fc824121fe0b2c0b289690356067c50c8a110cb21154010844d0a4e10b48de41298e0604a20cac703074e1cf40ca81b106ba47cc45392a714260c7c68d8151022a433a0d8ca4907160e440e64195847e196c15f863f036216a48158a49036e07640eb81951bae22243e087c5106e09bc595867f0b8e176c951885103ea3dfc8ef8296832b40ac5248195039907468ef86b90bb506de1d3809d2056292415f8acb0c7e168c3e087c3111221a47618373088906c60d881b7057e0e9c04e8acb0c7e29240e68dd7111220dc1b98f1f14fd073678f8438836f0e9c04e8acb0362292422482bf0c7e47b4444883706e62a820d8c703074e4a9c68d894c832b0e5c87f87e30f8a4b6422241899d563d4450889f925da1a847a58b0d02ca4a2c50c41438cae0b0206dc70307450086571863d004103661d380c3a07a027610a80c3013a14ec06c8abc81873c7c04e8a9f08ee3dcc04e8189086206544fc8a2111a2285446a81690cbe212437a8475051a0fac43e93a10826086c416882b106220bc3df88170fce222c22884bb097e171406180db028604c44bd8a51000a001a0cac0c7004e0e5c0b48ce71f9636320c4c405081e0fe41ec83ed0862162c7cd93a0813b11dc0608f73013a14ec06c870303820424528807706563c7c97140d98a821db42fe86bb2679027629d828881373bfc86081b68103391c0ca80811d1502361848f8c8053370c9b48e6c804f02740138a7b076e00a453a80f714ee1b34375808d14e629a433181892252177c3208a70811b023404d81e50dce28bc2428709013a009c53d83b7005229d407b8a770d9a1bac482865d14d24bb41f381b12252225c44a85c70c16190432287bf111e209474c88fd10ce202453889b322460d3c20382dd0a7e29bc2aa863b0aae018406c8da08363026c0f2809d004e29ec1db802914ea03dc53b86cd0dd6023439f92ed07ce44a444c860b0c8a1eac4d982dd0362114c3b189f9074a24420d8c527004e29ec0468485005229d42b989dd13f204cc2918f11018e09540b281b114dd026e04e802714f60edc0148a7501ee29dc36686eb0136171c0e68a730cba3d8489488970c72182c3df8a6907d6441c228845326e2031c4fc41cd8136171c0138a7b005229d407b8a770dd6074204dc02714f602741db802914ea03dc53b86cd0dd6078c53981d50bbe29c4320809a813b009c53d83b7005229d407b8a770d9a1bac046809d03ca07340f18a7303aa)))) (q (q (q (ReplayFast.packedGroup 6 0x400c13a8c6d04ba354406e8ca9012602d47398f7f0f5a06e42a98271074e004c001854c802700140328e731aa20004004827518da037412e827717260a846548093016a3dfc3d681b90f1e1f5402d8037002e004c00dc783080201cc1a88359060a138c680815d1ad5004e11382191ae60a9c6aa4009874a3abc032801b0076355410c804d000a35440048c6d01ba00dc7398ca900262c643bf403d8e1a1772009c01b074a00041d98005007a35a490c8d73002610546b54013807a004c6b4403d9726104c2058d731aca01d455c401381f62e941188013108635a201dc0011dea0ecc1d28d1b0df244dc180839f000a0c7c19c801b1aa2002463680dd006e0194739803b044e0d447ad87d70aa603fc6b3803d00b62e946c48d451ad500ee77a8d7300c6177c4b2401b874a00040328005003600ec11380591a363bd419c839f0336018c0fe89650bbe365a031d1370dd207244908ba5200618242cb82a7039e21ba02cc0650076086400286db00ca00ec10c83a5044e382c5f78001046203b417292350d0202aa01dc00500ca39cc00080591ef60c041a887d927c600ac1d985650036012c1d280090462068403182e50196062c01d8dc90c2e33dc343803701323e4a031c00501a603b407d8f5b2006019c7c940598036012c1d28009000a019473980010462005c02c8af911060b9457980d301f603c40d0861720063e4c668803700c606e4033c5590235018e73987af0f621fa48ed89210b3633a202cc6470077006c02583a5001200140328e73002e03c401d8dc900b23d6c0d0861719a200dc0c5917f19ee06dc20a92191241016617183a5000208c41d383b3000a0c049228f03226e3fb41cf8e23053e400c668854f2046062c0c1857f0d06000a01dc2e3019d006e1d28009000a01947398eaf000a31cc01b8bc7000201941d98dc9197e024c00d8dbd0076089c10c8dc71b3e072489b8d7700ea36ec7bc8db88077001463980371b92006c6de8cbf0126012c032801701e2342c01d8411081636fc24f8db8807700dc8e9401b809600041188065002e0ecc00280fb24320b946e3822701e2342c0c58dbf1f921054785401388021044209840b00a235ac4908d6502ba166c5844009802603a400082090012019400b801b007606140508181243a00146d2910d1a36065c6688f930db6156418281b080770014801401ba7c600ac7b74009800a354400980e904b600041048065002e0ecc0028008802703cc00282a9217e400a004cd0b1f7a040461782270432371c6cf85df1a350006032800500120164009803b00ce01ac0008c7301e642fc00d4059800a0024032803b00ce01ac0008c73178e0604034900306660cec19586fb1b8a36fc36284cf1b0900066ce821f002e0c0c0008c2c80770ecc5098065000a00246ce821f002e0c0c01d8013074e0ecc1d2839f020e01641358c7300d2016c65f80b300c645fc062845910d627e2031cbc700c6051c73980df03ba342a059c0f3000a2f1c11c8ca70d0a1a040514059873e005c1d28d9d043e0c0c1ca83d31326268412180b31b3e016483787b30b8e1ed43788f430fa622541a88353104a053c22b40b38cca07d414a87c5270501666e38d9d043e005c1818d9f02da41bc3d987b50b561f4c6dd835106a639cc34c8fc880130194059821f002e0c0c0a58013074e00141d2839f129a0d4408387d30f36016403380e501ba035c00480b92006185c654818112d6334205cc1fd1f5a3e9a004c14b043e0c0c1a887d10f120e5415e8337001209840a081c712b607fc14c8f131ec10166032814b043e005c18183510fa61ed43e887890fae0e9401d8395000a3d6c00080b9066e035402d8f5d080205d448a8d7f038e45e40ff858d0b52173441a82391ece0164840417598ca324c63d819d038e45e463781ff232a17348398407191d035619980ed03fa01a47158097031e324c59f81510d6102e605c81fd00d2076a05cc0052006185c0508185032e156490e8f9280031ed47bf830304d6000405a40b38172005c00280b317ba019419b8333067605d40ef8cc703fa01a406a818e83bf2f740a5819d1be635f48ca8def1a1e344c0c08c790d8a002c6f4409d813a29220d4c46d149103560a882a48167035c0598069198d02e66a981a10336331c0fe8d7c80270e7c00940b39b3a037463c4013802601a40328017059a035405c801303fa052c12e80051f5a02cc27a81a883b731b40cd8c6e802702e403280d505b60b5c00b80050026084402d814b00760c0c10f83510fb204ac02884010f02096c88b40138172019406a825d002502e619b806501aa052c12e801702ea076c05c8d0f1a25076e032817501aa052c16e82db05ae097400b83b3000a0544028840100122f740ed835106b20c04195833303ba0d0c11484a703da1aac6f68d4104bd076e3ed881117ba0cac19981dd096e0d0c6f784a709ce155c6f84009829600ec18183510fa61ed40ed906f001245fc06b80dd028333340348c7a81ab09740328017076600145e38d9d0606087c06a8333066e0cec6cf816d0df641bc6df87b5029e30b206ac065000a35440a08d9d043e005c181803b04ba0d447c587d31a161ed40ef906f0b1a367c1c281fd000a32fc02d821301aa0604639421385ba01941d9800522fe1004039815d1b7e037c2038b211b75) (ReplayFast.packedGroup 6 0x9626b832f09a9003e000800500164844006815f00120b7416a854d0a2e05c490e8199001e004e00b810709363524014400d800a002c0af86ab00260032011cb0d0a99004e00282dd0012002c0af86ab08fa060c6a08885161a003e24c80b6801b00342a6851705ba0b8c0028b82801b002c0af847d0e121352005c0010012003496b852105ba0b54002800b001e004c912854f166204cc1bd4013800a003400092d70a420744009400f82ae003a005c2e10002002c03c918d1e95003696b800c80370b54000800503ae0b84171804300fa02c2006c00d002b015400083650085003e09d85b50225003600685350a76003c2a382d50002001408f92251749003e00a800f00120004021808b05c6003423985350a760b74002801b088e1a0434284b10d5e028c089401b8002010c19285751d6a151c16e8005132a067a00ac00f0002022c00684730a6a0b5417080050d121a1c3418419083e12c407085ad0d5e16f4299818f015a01dc09d807706924b9c0bc40138a8e0552007c00d0306129c000804308e614d429d800f13721d3a007c001000a0f3c00685350a76151a006c2dd05c20b8c0028b8302564b5c0f1819280170b841718163046615d4827400980020d740214003813a06a2000d0eb0002000c19b823100ca005c1d9800500b60024006800b05ea055c1cf833303ba40440078111232a4634850934b002613bc039401380ca005c23083051a79003e00080050cfa063a005c065000a003c0018337002e016c004800d1b8a000c19d833300ca001400083371b3e086400b800b1af6004c685832b02a2043426486b1012e229c13a86e51ef5004e18292e48017000c19d8333073e01940028001066e367c10c8dbf00b60e9c1d980130016145c0c280151b92060c6e38fc91a1610541ff400b822236fc0a780170326343c09b8d0b0d6206042548dc918e6002c6dc401380060cec1cf8065000a000419b8d9f043208c400b853b0afe03ec6878d0b06560544264853f00a207b44539023083e3412007c005002e01940018001066e016c004800d074e0ecc06b800f0072047418280131a1e362410c8d7f1c12382c088839f06660cec00d92e30a76005200dc5170a32066447585991f790056811854b12861324312401380ca000c19b8e070432343c00b400f8012035c032814b000a005c001833700b60034009800f1a723a6c1958151021a0ccc26786b11d0a12a449a8e76802700140328003066e002411382191afe34647048e0b0656054426781ed0302060c7018e0518f63504456400f8012067406b805b001e340c69e8065029600041d383b30fbe004c0dc85530aae4ffc69d40138f5e1ec43ea917106b248e469a870b1a7e2ae416e87b8801f00240ce80d700ca052c00280170006000419b805b001a08c41d98151001e36540c081831926120416184c10a4a07b4749400f80060cec199839f021a05441958065029600041188005022a1ac426788a7094e1b942548f7b03de361416e8275005616041a284671a820052006c7410e7e2f1c5f7814b01ae067410c8bab18ba04440bc91950142314c59f8d0f006e2ddc1958183099e315c61e8557177100261d28005000232fc5ad8009002601940018337199a08640a5805b0462005c00681dd05ea003c64f8cf319d600e41828ec6801b001465f8b5b002608640a5805b046233dc6878c9f02a2006c6328037004603ec90c82e500a2003467f8677080233ac2d5803c804733dc65f805b19e606dc2088b548037001465f8b5b0026016c11880f304d2063402880230afe100400ac93316a9004e6e482691b49003e26390a1054600bc922400980ca001465f814b00b6000c0008231002e097416d82751b92319419b8ccd043200246758d7519ee003464f830500da349a006c32b099e33f2004c0650002000c19b8ccd043209d463280051b920b7412e8cbf0296005c0048c9f060a428c3e9805b1a4e0d6c20484030e1633fc3dc8ce88013000413a8c65006e00146e4825d00ca32fc0a58b5b00b6000c0ee8151066e33dc66684070432003c5aa8cff03da06da001c0010462019400b80051ce6002412e82cd05b609d413b82710026012c00a81a1001a0a840018dc92006185c4908037044e006c0e48d1b06620ce40788cd1021e009467584091e161c3437d8cf6804b3bdc05783768037089c01b804b1ce61b6c0788cd1001e33ac00d8cf7082a4ff200dc15d1819003e01b8d4f22fa1e3c007400d96b607f47c04003802600540d0800500120b6c166829f000209c413b827505ba09740328e73002e0e9c1508dc92006185c00d86db043203c4668803b000633dc6758219006e012c20384b9004a1e0c006401b83920ce449482a7073e21ba00ac00500120b6c166829f0026000413b827505ba09740328e730462005c1d38bc718e60a8401b8dc9200632fc04980b50f1e1fb43ce87a91d52342c00d8dc7007636fc0268135002a000c6dd84070b2a0fc410c85a91a36367a001c67504e209dc4028003087d01365e384b71fa210741c982ad100900ee21482828037012c11387e91dd236f42218dbe802700146a88001001209d463680dd006e2e4c13b825d00ca39cc00b82a100b632a404980b50f1e3dfc3ea87ad0372004c0e48d550432006a009c065000a0004004827717260b6c166829f0542)) (q (ReplayFast.packedGroup 6 0x38429c803d013e16a406981710a7e13fc8fc804b000e154c07e8f930302005c0128cd1020e04bc18086e904f2048c25983c71fb60fbc6dd409f810a002404f8600807b0024050803d259d02860e0800f0a62032c355849101b901ae298806b09fa2b3c71680cb02560322015c1c1009e00aa031c069005f019424880248057018c1b5802b0142487c0178ba4814314c42be40638a62018c1b5802b019a03bc2be4063805e0e94050402f86d600bc94085310af501761d4866f08fa083c02e9247045a09441d5404d809a1c0476b804d13560f4406f8659086202944018063084d02960b48f371d7e144c2f380a481bf031c1e440d5809a03544d58aca81ab112478f80d5150a17b453f40d5802e11241c685a08157188415080aa816f014c3a240ab94460382050c12506f5022e384847d011613cc0958137095a047c8094099809614bc0be857e809714bc23f84fb09fa13fc02581350132042406a805f016e01cc11a8601239e1b949b240998142012e2b684ff09fa13ec29785530e7e142c12e80990a364654055804b015b3e4c30b85910a56458a04cc56d09fe14fc29780990322400a04cc539087a23e480b404b892a3f2c7dc87170096021404c836101bd02ae08480710156035402f862b1f960462050d08d0ada058409a80a109fe13f427d847f0e7e009415d804b064602b209ad08d0ada14fc297813399ea400a097c47f0e7e0c541898a6316c5049647a8d22803f19542e8801e824304e45b84061801201841dd4117817a0fda05ac7bf0f8a02d404b83e51ee2045a08fc3cd051d047637e81f5101216c42e3832d0d6e0f0a023c2b3035e40ca014c047005100ee33b803a801f003c0144009801200a208dc1870051045e4038028822b19dc11b41138cee22ea087d21b00510436969802880c3018401440a7814e00a202ec67700b904260f5802881ef03dc01440558cee0152080c537005103fe237802881f3243c01440f19ac200a2074d37100510396395802881c7277401440e1993600a206fc677151d0376a01802881b74bac01440d79cea00a206ac2d90051033e33b8af8819706fc01440c59a2a00a2061c67710e902ee2f48028817322e401440b7a70200a205ad2fd005102ce96b8028815f1d5401440ad8cee4992055c1770051028e1678028813b48a4014409b908a00a204cc6770c05025e2ef802880fb17cc01440778be200a203ac66d005101ce334802880e3192c014406d8c8e00a2035c5f9005101a6232802880cb118c014405f8d2600a2029c6cd0daa2922025c53b0aa615fc77284ff09da001c071805f21b2051402981450095017e0038ee50656440c09f90e50302005c64a80bb0f1a0c6a029d10320b2017c3ad404b81c60482023c009263100867a5804705fa17bc029838302d600d403480291e3e019429d806b009601b43728ad10956060427d8a0d00e20084162809b08d101c626f86eb260a225441280730e2601c41a582c5077501ce36886cd08b101c6389870f0696171c1dd92450c1d01b61c180691e3e00a40238a0d14120fec503406b87ae0f7c5068a0900e2281a034c04700120f02023cb0d070617bc17e81c1037a06ec03280db1e9605940b5817f02f605f401a8ad1049a07c4034904f06fe011c85d84ad079a0f740528051034617ac22c89f713da27c47708826808f18d403482fd0e82011c1a1849d0b12131c2464069800a024426e8f531d69019603280679e3e008a032cf1f05ee4014032825701f2005a032c02907120bdc8028021260a224c3bc902b00ca265c22d8ec313d9019678f802905ee401403283c90a5221845044065805210945658a1f133218f42dd902b0dd6195c79389ee804300844ce406388aa1132026c3a70099016e1cd82f280b30e6c097403f992e00fa02ac64f03a5013e2768344809b030c97d400f89f6003a025c53b0415011608b8272807b08ec0b14037809e3c82014c017079600a41c6902b148d00a601b8ae7079640ac01e91ff1d7a0e0c57186eb009627cc4cd839100520112025c3cb007a47fc8158a4724b2273a01ec027205600f2022c3cb0c8a44a436a8a46807b0f2c4798a4680770e9475090b1002649ec9ba8a27083a0cac25940298cc6197401440398dca0f8a014c02915b500de78f8026802743b492e8ea1041e1b5c33880128053094c5074025804a0f1200dc3a7020500561d282cd034e05f41e040139fd200b401986b510be188c93f40119b5e336c0d28e40801b061478b400b8de60792004c0050016057c00a800f001a0004908800905ba0b547a58017093204240998fad0249003e23186aa801b0b541718fcf0002002c908800905ba003400780130022008c0cf4011800a000417182e105ba0024005815f2422003400780250036004c01481f3065e01f420b841d038612b42ba81811d6a318400840298306061429a8c610a9a004417e816b02de00d41f9807d1b81004624c801080270014005815f001a003c00092110052008c0094029932a006e34486870d0610649cc4013801a003c000800b2422057c00482dd05aa001400985351c62265420c801a804b0004021400f8016057c1718001000a1aac29d804308320d32006c001001648440af847d05c2001400683bf004a003c167853f02b60112007c00b08fa057c000800524220efc0128023001d) (ReplayFast.packedGroup 6 0xfa400c4011800e224c75f902b077200a400280270eb2079400883c90732163c0b281d108bd004600080f708921bac81583b90da200a421384e1000e2254412871306961c3c2e38009074a42c41d88095067a01b403080f1021e03a41f0913724260ac2003c00101ee112496083d0800340ac1dc80290042112436886eb0eb2109c32b800103ca3d5c003889709be1efc23e8015077a0f440088cad11090056014842720560ee400384df000a009c00b849706ae005429a91bf07a24754008842d0736207c12a8022800f00a42138021089240ac1dc86d10dd63d5c44a8899104a1dec389834b0039000637584e126a2225444c88250ef61c3c389834b0086009400081b5000e19e42b1402998d200b41e4802904920ee2014c02b000a009c01481e5064e000c1de402d805207943798005004e4ba44498ebf1e6e1994015855308ba0df400183bd08be016c4489037086a10dc17582ed0ee620cc296402b889200ac1e4802d0052079498288931d7e0014013839b060e163c1de81650a62070486d402b889200a40f29305112e223c32b8005004e40ac1dc82df06ae0f4498f90ed076100a602783d120560ee42a98005077a10c422e837d004e117c174839b07fa411444984350a2a144c75f84790a5a21cc4198245048e1dca011c3a507910086815802300420ef200ac3b905d2059400a8056804740ac1dc86dd00463c3c015802903c900ae28585c9004e0ba4015847d0cae117c32182df0b66225c1ab83c9111e0b348768047023a0ec2015c027074a117c02b4029a0560e0c2139351112a11d437985c70772009c25e833d0bc20ec40f383d0804740ac1dc84df09e207943799351112a205c01083bd1eb204c45298327004d00861dc86570dc22c341ba82e7004e05942d982df079200541ab401d804a06d42b18011835a109a005c0110a6a002a008c0b3002240ac633401181663c7c3ee8427071a18f400d83010096220476992e113fe2b2c29a847f07524bfc1028fc1200e17540b280391535002e059845507a240ac63386d5001602cc22a83d10c7a248c48f8f1f0fba0c0417491ed071a4b844448887110227fc00883950206081401d9051138601bc54e4011816611541e88f1f0fba47b44408ed321fe3f0422a83d11e3e1f7431e92e113fe0c04102400b816611541e8863d08fe3c7c3ee92ff003a15141ed839518ce147c02981651fd500167a587410016413c78e86230c6a001436c80b1002100161cf9319209e188c005839f0e8200141e082a114a100160058a53073e010c1b282f71f8a05ac2f78b0d1e3e4db4002854b02b100461cf833f045601e2005c111070600440a99439000b095c0bd91ff02fa00141cf800b0bde06f4827817f05fa00d49e781cb04c6272c01084ef07ba12b2010c257073e0bdc8ff800b1e3e124402885f70112081c0fa8a49136226b42e593c0802304441cf82f723fe1d0400880231f8a0bf4827802f0c6a0964384807b006a008410184cd099e1b141ea4021a3fe06040c28b8307060044827825902220e7c8ff82f71f8a00bc0c080a905fa12dc12b802b1e3a00a401185530016034c07983bb065a1d940618203004213b4267828b007e332c0408149006211ec0468cc28063368c70981291c29008e22980110706095c1cf82f723fe002c78f8fc505fa00a4017802b00464f3c08982631396050c87489d4804747fc07a4011a3fe004407a839f05fa04448278259006a002c8ff801102e618d475e802f00f63bb438481e904ae00ac15b838305ee3c7c01e874d05920f542a680311f12396c6da8de519c6322473384910092024c0a6840d01f6073414240118046149c75e816504ae0e7c8ff800b1e3e2c34827818503060bf40158067015200446f28c891a6209ac18489a707a626c43b0899280473af41cf91ff1e3e2c34017854d073e095c8ff82fd0056413c0058561015200849e78de519c6031c57b8a4f03b2275a005c033072a008c00588fa805f00bc9e2806380120eea01ec7410d5a1b14251819880673d2c75e8fca80572e5492283ba80172c34005802a8047002c78f80231d7a0e54075809105fa17bc0de936d02b20bdc7a5832f092205aca1c808f0aee00d2005c00b1d7a0e5401987e5038a27a2019c1c111f500c62dc83ba805f4f1482c80cf0775002e1ca802923fe070475e83951e964c649128025001603ec08a402b9e3e1532005c1610d55000e0e0853100c600ac001802f0ad60d040059002805f14c435580cb005d002e0b280030a62018c169803d005614fc28585530afe05848c6800b072a02b43af8893004e3afc7799301005b40ac1dc40038a62018c169803d005614fc034802d006200cc2478181002e01942bf82910132137c0b0800b251e0e543af805f112a171c412802506961a5c9c5800280cb11fc298802b00ca15ac90e87cf00d7046c1b2802480d314c4031802b0a7e04cc23f85310056060403480990ad626da034c20102e200ac23f85310a7e1cfc07a90bf251e15fc148805f010e46c404f80730419018e39f80ab0a723f2c03a8495010e020c04280ed038201a414880f90201012e0298746807b00f40e0800900c6017a01ec02b0e7e11fc0e08009001e01ac050856b01c214e40b8803d013e012c07c80d0809702cc39f802b08fe07042988293001e01ac050856b0012))) (q (q (ReplayFast.packedGroup 5 0x1c0e0801505de0d749b582bd059a16bc4e885d11399005631e83a500a6268c52490ed1e8e2912006c003049228fa003c0270736003400080270d46001c0f2836701ee4dec44b8837205613c436e8c6703124d9a006c001004e1a8c006902b1482292452283af112e22547c8888f106e209400b84e5002a007400c8a430c821ce49ca884f06aa3f4c1a387d2803b18f430e4019a056009c00381e500021a8c52483af001a291432e807f134629040298897111e20dc44a882508fa005c00a801d265e0f7c01082fb070213e400c4021a056000401386a3000e07943728a41056a28fc2358058803b138c26f86eb11ca23a438480010b8e1c442fd88db1f8601f403b813700a2034c6a540158002009c351902b1492290400b84e509be001c0f2847d001a291432e807f13460ebc44c87ab11261de444a8825112e223c375805311ca1c24229855b0aaa18647a28a43001200542e38711256a236c7e1803703650056372847d265e005407283df0c4e045a00bc00703ca11f48158001004e1a8c0068a450cba01fc4d18a49075e22643bd8895104a1bac0298a41012a1c3c52185c70ba21b9486f932f07be005c22980150c4e18ac1fb8019817a036a00bc709000230542ae8a3f0a4e049c363401580120272006d02b000e079423e8001004e1a8c5208a49075e225c449883706e2268c51d800d16361154874886123aa171c6248a430a4e11ac99786e500aa0f7c318812c801b000401386a3000e079451d8a49075e224c1b889a30dd6014c06280bb001a149c0458051017e031487680db013627ac12580b9012e07ba006c001004e1a8c1d7889306e2268c03886630ef2225c3068ec51ffe182c52190ed016a27aa003c001004e1a8c003902b1475001e01380010d460044815800104fe005400380270cc601fc351931d112a209425b8759134628fc524805300e214d423f8ef10b8e00246c9854f1f6a0bfc24586350c52038c80b933b01ae029c429800c802b000401386a3096e1d648ea801108aa153c74940078002009c3518007002340ac52040078dfa12dc000875904fe40ac51f85350d16153c0224001a0560ee40028027000203dc2248007074a3ab40868356800f00440038895104a225c3e28f9120560ee400080f708921b443758029084e0014013845d06fa0f240208399048608f400a83d1203602e406385c7012e21dc388870f067a085c1a7830309c6164c78a860b01ce095200ac00711263afc002802707920e6481583b90b1e000407b84490022225c3df83b1004e0ba43688583021605943758665096e11741be845f02d2059c1e880c710ee07e48df842d08a2) (ReplayFast.packedGroup 4 0x4639980d5002216ec37782e923da0a7444040158c7a05a4294836f0242450c1c6882f2056222c4f58edb016d0036013800b02d202cc006813d0a520dbc090838d2056268c10289ea801b18f47d78a050bfe2a62005c007004e002c0598ab7074e040c4a080d5205628fc1c687eb003e280c02e8aba8017001c55b8549016647544a08e92800f009c059800b205614d48ea92c903ca030400383a7002a13847308397002e00344f54017a592079427080b301824754815800b040a3a7c7254015a0560304816805303ca2a84524865905d247b43f58889110228243df8ed3040a00ec4e88add03c243fc1f581ab089d00361c68e4a800f009c059902b14820e3429a800b00362b2c00f87eb158e00ec5024001800a001c0e0800100070d740124001800e31a4013800111e6001c0068027000229244f588e911ca1bac1218399270e225c3e28017002a28fc001863d03ee28ec52280c720361c1c43b81f50b7e00642d981650a71006635382eb05da075483e842f08661dd200ac027001a27ac9c388931d7e3cdc00a4017804e00344f5938711263afc79b8007009e28fc00ac5e714750036013800d02d200041cd8ef311e6001c0e083a520561b7c4d1400d804e0e6c003800111e6003432b937b0582225c44a8837104a31a4000863d074a)) (q (ReplayFast.packedGroup 3 0x3640048001149a07040014009804e002c29d800105d21b541c681c1001e00442d3800900c603fc1ca8f6b1419002600081c1001e00444ea80f715d600241a5836506c6124405180cb00be137c27685c703ca0c2c3778ad90e2a02bc43d8ae1256e2a92008c0f7038201aa005c0270c7a0ba436a838d038200040058ac302d231a4575862d0fd607847f28889110e28344ea8395106e20948768f4715c100361d2801280170004552804f03ca14c41c6830118d22bac31687eb11122834447803b263e2b82003c005000e0004013902b020a2932003c005004e001c005800d0166079400a80111db60c7450287eb1481) (ReplayFast.packedGroup 2 0x300020fd4059800300020fd41d38007077a001496581e4800b0014000800307ea0e9c1e8810308923c7c0138427096e138436980c1067a07ec0ca83b907921b4400688150761001e285800300020fd478f804d004d0016000800301b20fd2001c005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27548 : (runProg 6 (evenMask 217) (s27548,get4 s27548 0) p27548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h47 h64 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27548 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u27 27),(R (R Z5249 u38 38) u102 102),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,(R (R Z6491 u64 64) u128 128),Z1818,Z1818⟩,⟨Z2716,(R (R Z7604 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z167 68),Z3873,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1126 u94 94),(R Z5540 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6828 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2892,(R (R Z7822 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z389 1),Z4306,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R Z5748 u103 103),Z1288,Z1288⟩,⟨(R u106 Z2282 106),(R (R Z7052 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z683 78),Z4688,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1495 u94 94),Z6186,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7342 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5303,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z6567 u64 64) u94 94) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4124,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,(R (R (R Z5660 u38 38) u102 102) u103 103),Z1158,Z1158⟩,⟨(R u106 Z2178 106),Z6901,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4470 u38 38) u102 102) u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1340 u94 94),Z5966,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2345,Z7122,Z2345,Z2345⟩,Z3093⟩,⟨⟨(R u15 Z710 15),Z5074,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1581 96),Z6270,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2608,(R Z7424 u94 94),Z2608,Z2608⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5356 u38 38) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1978,Z6658,Z1978,Z1978⟩,⟨(R u53 Z2758 53),(R (R Z7738 u47 47) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4206 u38 38) u102 102),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1192,(R (R Z5685 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2219,(R Z6949 u94 94),Z2219,Z2219⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z4496 u38 38) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1389 91),Z6034,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2430,Z7173,Z2430,Z2430⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5114,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z6340 u47 47),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2662,(R Z7483 u47 47),Z2662,Z2662⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3827,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1081,Z5409,Z1081,Z1081⟩,⟨(R Z2056 u38 38),Z6716,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2819 53),Z7782,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4252,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1226 96),(R (R Z5701 u38 38) u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2248,Z7004,Z2248,Z2248⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z590 68),(R Z4544 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1424 91),Z6110,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7262 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z895,Z5181,Z895,Z895⟩,⟨(R u106 Z1752 106),Z6406,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2694,(R Z7527 u94 94),Z2694,Z2694⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3686,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z954 91),(R (R Z5255 u38 38) u102 102),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),Z6506,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3877,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1132,Z5571,Z1132,Z1132⟩,⟨(R u121 Z2125 121),(R Z6853 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2904,(R (R Z7832 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4375 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,Z5821,Z1305,Z1305⟩,⟨Z2293,(R Z7072 u94 94),Z2293,Z2293⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z691 78),Z4702,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1499,Z6210,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7365,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5310,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R (R Z6600 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4154,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,(R (R Z5673 u38 38) u102 102),Z1163,Z1163⟩,⟨(R u106 Z2182 106),(R (R Z6916 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z478 78),(R (R Z4478 u38 38) u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1373 91),Z5982,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2351,(R Z7131 u94 94),Z2351,Z2351⟩,(R Z3101 u128 128)⟩,⟨⟨(R u15 Z717 15),Z5081,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1588 96),(R (R Z6290 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2613,(R (R Z7433 u64 64) u128 128),Z2613,Z2613⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3786,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5360 u38 38) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1996,(R (R Z6672 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u117 Z2781 117),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z304,Z4228,Z304,Z304⟩,⟨(R Z1207 u32 32),(R (R Z5689 u38 38) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2228,(R Z6961 u94 94),Z2228,Z2228⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z4504 u38 38) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1393 91),Z6054,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z7187 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z5131 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z6350,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z7491 u94 94),Z2667,Z2667⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3832,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1092,(R (R (R Z5521 u38 38) u102 102) u103 103),Z1092,Z1092⟩,⟨(R (R Z2078 u102 102) u103 103),Z6736,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u117 Z2833 117),(R (R Z7790 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4267 u38 38) u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R (R Z5705 u38 38) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u42 42),(R (R Z7015 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u15 Z615 15),Z4604,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1433 96),(R Z6130 u94 94),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2484,(R (R Z7282 u64 64) u128 128),Z2484,Z2484⟩,(R Z3258 u128 128)⟩,⟨⟨Z908,Z5194,Z908,Z908⟩,⟨Z1777,Z6430,Z1777,Z1777⟩,⟨Z2698,(R (R Z7545 u64 64) u128 128),Z2698,Z2698⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R Z5265 u103 103),Z966,Z966⟩,⟨(R u4 Z1836 4),(R (R Z6530 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1141,Z5584,Z1141,Z1141⟩,⟨(R u106 Z2164 106),(R Z6878 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2909 u128 128),(R (R Z7839 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4398,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z5843,Z1322,Z1322⟩,⟨(R Z2318 u47 47),Z7091,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z700 78),Z4730,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1518,(R (R Z6230 u64 64) u128 128),Z1518,Z1518⟩,⟨Z2581,(R (R Z7391 u64 64) u128 128),Z2581,Z2581⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z5329 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),Z6630,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),(R Z7695 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,Z4172,Z225,Z225⟩,⟨Z1176,(R (R Z5677 u38 38) u102 102),Z1176,Z1176⟩,⟨(R u106 Z2186 106),(R (R Z6931 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 Z2932 121)⟩,⟨⟨Z493,(R (R Z4484 u38 38) u102 102),Z493,Z493⟩,⟨(R u91 Z1378 91),Z6002,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u78 Z2378 78),(R Z7142 u47 47),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3105⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5087,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u91 Z1597 91),Z6302,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2639,Z2639⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3794,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5371 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2003 u47 47),(R (R Z6686 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2788 117),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4237,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1213 96),(R (R Z5693 u38 38) u102 102),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2234,Z6976,Z2234,Z2234⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4508 u38 38) u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6086,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z7201 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u65 Z854 65),(R (R Z5135 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z6366,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z7503,Z2671,Z2671⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3840,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1103,(R (R Z5526 u38 38) u102 102),Z1103,Z1103⟩,⟨(R Z2082 u102 102),Z6787,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2845 117),(R (R Z7796 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4282,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R Z5720 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2271 106),(R Z7024 u47 47),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z634 78),Z4653,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1469,Z6150,Z1469,Z1469⟩,⟨Z2493,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2493,Z2493⟩,Z3317⟩,⟨⟨Z915,Z5203,Z915,Z915⟩,⟨Z1789,Z6450,Z1789,Z1789⟩,⟨Z2704,(R (R Z7563 u64 64) u128 128),Z2704,Z2704⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z5289,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R (R Z6558 u47 47) u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3885,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1153,(R (R (R Z5656 u38 38) u102 102) u103 103),Z1153,Z1153⟩,⟨(R u106 Z2173 106),Z6889,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2916 57),(R (R Z7845 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4412,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1336 u94 94),Z5895,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2334,(R (R Z7106 u64 64) u128 128),Z2334,Z2334⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5066,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1568,Z6242,Z1568,Z1568⟩,⟨Z2601,Z7400,Z2601,Z2601⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3758,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z5339,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1893 u38 38),Z6646,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,(R (R Z7722 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z4182,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1180,(R (R Z5681 u38 38) u102 102),Z1180,Z1180⟩,⟨Z2198,Z6941,Z2198,Z2198⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z535 91),(R (R Z4490 u38 38) u102 102),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1385 91),(R Z6018 u47 47),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2386 106),(R (R Z7166 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5109,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1649 96),Z6322,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2658,(R (R Z7467 u64 64) u128 128),Z2658,Z2658⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3803,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),Z5404,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2047,(R Z6702 u47 47),Z2047,Z2047⟩,⟨(R u53 Z2809 53),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4244,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1221,(R (R Z5697 u38 38) u102 102),Z1221,Z1221⟩,⟨Z2238,(R Z6992 u94 94),Z2238,Z2238⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z583 68),(R Z4528 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z6098 u64 64) u128 128),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2469,(R (R Z7247 u64 64) u128 128),Z2469,Z2469⟩,Z3211⟩,⟨⟨Z882,(R Z5146 u103 103),Z882,Z882⟩,⟨(R (R Z1734 u38 38) u42 42),Z6394,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2684,Z7518,Z2684,Z2684⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,(R (R Z5530 u38 38) u102 102),Z1118,Z1118⟩,⟨(R u57 Z2102 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,(R (R (R Z7816 u47 47) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z378 68),Z4292,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5736 u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2278,(R Z7031 u47 47),Z2278,Z2278⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z651 u79 79),Z4678,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1473,Z6170,Z1473,Z1473⟩,⟨Z2502,(R Z7304 u47 47),Z2502,Z2502⟩,Z3331⟩,⟨⟨Z930,(R (R Z5223 u38 38) u102 102),Z930,Z930⟩,⟨(R Z1813 u103 103),Z6474,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2710,(R (R Z7577 u64 64) u128 128),Z2710,Z2710⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z945 91),(R (R Z5250 u38 38) u102 102),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1822 4),(R (R Z6492 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2717,(R (R Z7617 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z168 68),Z3874,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1127 u94 94),(R Z5541 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6838 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2895,Z7825,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z392 1),Z4310,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1299,(R Z5750 u103 103),Z1299,Z1299⟩,⟨(R u106 Z2284 106),(R (R Z7067 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 Z685 78),Z4690,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1496 u94 94),Z6190,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7352 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3730,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5305,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),(R Z7682 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4126,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1160,(R (R (R Z5661 u38 38) u102 102) u103 103),Z1160,Z1160⟩,⟨(R u106 Z2179 106),Z6902,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z4471 u38 38) u102 102) u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1368 91),Z5970,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2346,Z7124,Z2346,Z2346⟩,Z3098⟩,⟨⟨(R u15 Z711 15),(R (R Z5076 u38 38) u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1583 96),Z6274,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2609,Z7425,Z2609,Z2609⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3778,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5357 u38 38) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1981,(R Z6662 u47 47),Z1981,Z1981⟩,⟨(R u53 Z2760 53),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,(R (R Z4208 u38 38) u102 102),Z281,Z281⟩,⟨Z1195,(R (R Z5686 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2220,Z6950,Z2220,Z2220⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z4498 u38 38) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1390 91),Z6038,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2433,Z7179,Z2433,Z2433⟩,Z3158⟩,⟨⟨(R u96 Z803 96),(R (R (R Z5127 u38 38) u102 102) u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6342,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2663,(R (R Z7485 u64 64) u128 128),Z2663,Z2663⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,Z5412,Z1087,Z1087⟩,⟨Z2073,Z6725,Z2073,Z2073⟩,⟨(R u53 Z2820 53),(R Z7784 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4258,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1228 96),(R (R Z5702 u38 38) u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2259,(R Z7006 u47 47),Z2259,Z2259⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u68 Z592 68),(R Z4552 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6114,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7264 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,(R Z3237 u47 47)⟩,⟨⟨Z897,Z5188,Z897,Z897⟩,⟨(R Z1761 u102 102),Z6414,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2695,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2695,Z2695⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z956,(R (R Z5256 u38 38) u102 102),Z956,Z956⟩,⟨(R u4 Z1831 4),Z6510,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R (R Z7632 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3878,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1134,Z5573,Z1134,Z1134⟩,⟨(R u121 Z2126 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2906 u128 128),Z7835,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4376 u38 38) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1310,Z5837,Z1310,Z1310⟩,⟨Z2295,(R (R Z7081 u64 64) u128 128),Z2295,Z2295⟩,Z3052⟩,⟨⟨(R u78 Z693 78),Z4704,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1505,Z6214,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7367 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z5311,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,Z6606,Z1865,Z1865⟩,⟨(R u117 Z2745 117),(R Z7688 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4166,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,(R (R Z5674 u38 38) u102 102),Z1165,Z1165⟩,⟨(R u106 Z2183 106),Z6917,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4479 u38 38) u102 102),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1374 91),Z5986,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),(R Z7132 u94 94),(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,Z3102⟩,⟨⟨(R u15 Z719 15),Z5082,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u91 Z1590 91),(R (R Z6292 u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,(R Z7434 u94 94),Z2623,Z2623⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5361 u38 38) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1998 u47 47),Z6674,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2783 117),(R Z7754 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4230,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1208 u32 32),(R (R Z5690 u38 38) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2230,Z6964,Z2230,Z2230⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z4505 u38 38) u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R Z6062 u94 94),Z1394,Z1394⟩,⟨(R Z2450 u79 79),Z7193,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z843 65),(R (R Z5132 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z6354,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z7492,Z2668,Z2668⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3833,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1093,(R (R Z5523 u38 38) u102 102),Z1093,Z1093⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6738 u94 94),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 Z2834 117),(R Z7791 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4268 u38 38) u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1253 57),(R (R Z5706 u38 38) u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2268 u42 42),(R (R Z7021 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z631 78),Z4606,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1438 96),Z6134,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2485,(R (R Z7286 u64 64) u128 128),Z2485,Z2485⟩,(R Z3259 u128 128)⟩,⟨⟨Z911,(R (R Z5196 u38 38) u102 102),Z911,Z911⟩,⟨Z1782,Z6442,Z1782,Z1782⟩,⟨Z2699,(R (R Z7551 u64 64) u128 128),Z2699,Z2699⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3706,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z5266 u103 103),Z970,Z970⟩,⟨(R u4 Z1837 4),(R (R Z6532 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),Z7654,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,Z5586,Z1146,Z1146⟩,⟨(R u106 Z2166 106),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2910 u128 128),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4400,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,Z5849,Z1328,Z1328⟩,⟨(R Z2319 u47 47),(R (R Z7094 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5057,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z6232 u64 64) u128 128),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2582,(R Z7392 u47 47),Z2582,Z2582⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3745,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z5333,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1887 53),Z6634,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2750 117),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z228,Z4174,Z228,Z228⟩,⟨Z1177,(R (R Z5678 u38 38) u102 102),Z1177,Z1177⟩,⟨(R u106 Z2187 106),Z6934,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z500 15),(R (R Z4485 u38 38) u102 102),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1379 91),Z6006,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2380 106),(R (R Z7144 u64 64) u128 128),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z5103 u38 38) u102 102),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 Z1637 96),Z6306,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2645,Z7456,Z2645,Z2645⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z5401,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,(R (R Z6688 u64 64) u128 128),Z2030,Z2030⟩,⟨(R Z2805 u102 102),(R (R Z7763 u47 47) u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z334,Z4238,Z334,Z334⟩,⟨(R u96 Z1216 96),(R (R Z5694 u38 38) u102 102),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2235,(R Z6979 u47 47),Z2235,Z2235⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z4510 u38 38) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z6090 u47 47),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2454,(R (R Z7214 u64 64) u128 128),Z2454,Z2454⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z859,(R (R Z5136 u38 38) u102 102),Z859,Z859⟩,⟨(R u65 Z1700 65),Z6378,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,(R (R Z7511 u64 64) u128 128),Z2675,Z2675⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3854,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,(R (R Z5527 u38 38) u102 102),Z1105,Z1105⟩,⟨Z2083,(R (R Z6792 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u117 Z2847 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4286,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R Z5725 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2272 106),(R (R Z7026 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z635 78),Z4665,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1470,Z6162,Z1470,Z1470⟩,⟨Z2495,(R (R Z7292 u64 64) u128 128),Z2495,Z2495⟩,Z3321⟩,⟨⟨Z916,Z5204,Z916,Z916⟩,⟨Z1793,(R Z6454 u94 94),Z1793,Z1793⟩,⟨Z2705,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2705,Z2705⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),Z5290,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z6562 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3886,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1155,(R (R (R Z5657 u38 38) u102 102) u103 103),Z1155,Z1155⟩,⟨(R u106 Z2175 106),Z6892,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2917 57),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,Z4414,Z436,Z436⟩,⟨(R Z1337 u94 94),Z5954,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2336,Z7109,Z2336,Z2336⟩,Z3086⟩,⟨⟨(R u15 Z706 15),Z5069,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1569 15),Z6250,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2602,(R Z7401 u94 94),Z2602,Z2602⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3759,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5352 u38 38) u102 102) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R (R Z6650 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),(R (R Z7726 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4190,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1181,(R (R Z5682 u38 38) u102 102),Z1181,Z1181⟩,⟨(R Z2210 u47 47),Z6942,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z541 u79 79),(R (R Z4492 u38 38) u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1386 91),Z6022,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R (R Z7169 u64 64) u128 128),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5111,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6326,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2659,(R (R Z7473 u64 64) u128 128),Z2659,Z2659⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3806,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1070,Z5405,Z1070,Z1070⟩,⟨(R Z2052 u38 38),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2810 53),(R Z7773 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4246,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R (R Z5698 u38 38) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2239,(R (R Z6998 u47 47) u94 94),Z2239,Z2239⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z586 68),(R Z4534 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),(R (R Z6100 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2472,(R (R Z7254 u47 47) u94 94),Z2472,Z2472⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z885,Z5174,Z885,Z885⟩,⟨(R Z1736 u42 42),(R (R Z6398 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2690,(R (R Z7521 u64 64) u128 128),Z2690,Z2690⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3862,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1123 u94 94),(R (R Z5531 u38 38) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2105 u42 42),(R (R Z6817 u64 64) u128 128),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2880 u64 64),Z7818,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4294,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5738 u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2279 106),(R (R Z7033 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z679 78),Z4683,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1485,Z6174,Z1485,Z1485⟩,⟨(R Z2503 u128 128),(R (R Z7306 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3337⟩,⟨⟨(R Z938 u27 27),Z5231,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1814 u103 103),Z6486,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2713,(R (R Z7587 u64 64) u128 128),Z2713,Z2713⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z948 91),(R (R Z5251 u38 38) u102 102),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1825 4),(R Z6494 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2718,(R (R Z7622 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z169 68),Z3875,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1128 u94 94),Z5563,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2121 121),(R Z6839 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2898,(R (R Z7826 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4373 u38 38) u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1300,Z5800,Z1300,Z1300⟩,⟨Z2285,Z7068,Z2285,Z2285⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z687 78),Z4694,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1497 u94 94),(R Z6194 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7359 u47 47) u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),Z5308,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z6592 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),(R (R Z7684 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4134,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1161,(R (R (R Z5662 u38 38) u102 102) u103 103),Z1161,Z1161⟩,⟨(R u106 Z2180 106),Z6908,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4472 u38 38) u102 102) u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1370 91),Z5974,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2347,(R (R Z7127 u64 64) u128 128),Z2347,Z2347⟩,(R Z3099 u128 128)⟩,⟨⟨(R u15 Z713 15),(R Z5077 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z6284 u47 47),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2610,Z7428,Z2610,Z2610⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3780,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5358 u38 38) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1984,Z6666,Z1984,Z1984⟩,⟨(R u53 Z2762 53),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4212 u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1198,(R (R Z5687 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2222,Z6957,Z2222,Z2222⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z557 4),(R (R Z4500 u38 38) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1391 91),Z6042,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,Z7183,Z2439,Z2439⟩,(R Z3179 u64 64)⟩,⟨⟨(R u96 Z804 96),(R (R Z5129 u38 38) u102 102),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z6346 u64 64) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2665,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2665,Z2665⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,Z5413,Z1088,Z1088⟩,⟨Z2076,(R (R Z6730 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u53 Z2821 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4265 u38 38) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1231,(R (R Z5703 u38 38) u102 102),Z1231,Z1231⟩,⟨Z2261,Z7007,Z2261,Z2261⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z599,Z4598,Z599,Z599⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6118,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2481,(R (R Z7271 u64 64) u128 128),Z2481,Z2481⟩,Z3256⟩,⟨⟨Z901,Z5190,Z901,Z901⟩,⟨Z1765,Z6422,Z1765,Z1765⟩,⟨Z2696,(R Z7536 u47 47),Z2696,Z2696⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R (R Z5257 u38 38) u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),Z6514,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,Z5582,Z1135,Z1135⟩,⟨(R u121 Z2128 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2907 u128 128),(R (R Z7836 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4388,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1312,Z5838,Z1312,Z1312⟩,⟨Z2313,Z7086,Z2313,Z2313⟩,Z3072⟩,⟨⟨(R u78 Z696 78),Z4716,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1507,(R Z6224 u47 47),Z1507,Z1507⟩,⟨Z2560,(R (R Z7369 u64 64) u128 128),Z2560,Z2560⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z5312,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z6622,Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R Z7691 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4168,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1166,(R (R Z5675 u38 38) u102 102),Z1166,Z1166⟩,⟨(R u106 Z2184 106),Z6923,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u106 Z482 106),(R (R Z4480 u38 38) u102 102),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1375 91),(R Z5990 u94 94),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2374 u14 14) u38 38) u42 42),(R Z7133 u94 94),(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R (R Z2374 u14 14) u38 38) u42 42)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u15 Z722 15),Z5083,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u91 Z1592 91),Z6294,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2634,(R (R Z7443 u64 64) u128 128),Z2634,Z2634⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5362 u38 38) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2001 u47 47),(R Z6678 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2784 117),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4232,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1210 96),(R (R Z5691 u38 38) u102 102),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2232,(R (R Z6970 u64 64) u128 128),Z2232,Z2232⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z564 4),(R (R Z4506 u38 38) u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1409,Z6074,Z1409,Z1409⟩,⟨(R (R Z2451 u79 79) u103 103),Z7197,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3183⟩,⟨⟨(R u65 Z845 65),(R (R Z5133 u38 38) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z6358,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,(R (R Z7500 u64 64) u128 128),Z2669,Z2669⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3835,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,(R (R Z5524 u38 38) u102 102),Z1098,Z1098⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z6763 u64 64) u128 128),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u117 Z2836 117),(R (R Z7793 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4278,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),(R (R Z5707 u38 38) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2269 106),Z7022,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z632 78),Z4616,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1439 96),Z6142,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2487,(R Z7287 u47 47),Z2487,Z2487⟩,(R Z3260 u128 128)⟩,⟨⟨Z913,Z5200,Z913,Z913⟩,⟨Z1787,(R (R Z6446 u64 64) u128 128),Z1787,Z1787⟩,⟨Z2701,(R (R Z7556 u64 64) u128 128),Z2701,Z2701⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z5281,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z6546 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z7655,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3883,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,(R (R (R Z5654 u38 38) u102 102) u103 103),Z1151,Z1151⟩,⟨(R u106 Z2167 106),(R (R Z6883 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2911 u128 128),(R (R Z7842 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4406,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,Z5852,Z1329,Z1329⟩,⟨(R Z2321 u47 47),Z7095,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3076⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5059,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1553,Z6234,Z1553,Z1553⟩,⟨Z2585,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2585,Z2585⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z5334,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),Z6638,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2751 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4176,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1178,(R (R Z5679 u38 38) u102 102),Z1178,Z1178⟩,⟨(R u106 Z2188 106),Z6937,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z517 u27 27),(R (R Z4486 u38 38) u102 102),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1381 91),Z6010,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R (R Z7151 u64 64) u128 128),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z758,(R Z5104 u103 103),Z758,Z758⟩,⟨(R u96 Z1638 96),(R Z6310 u94 94),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2646,(R Z7458 u47 47),Z2646,Z2646⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z5402,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2038,(R (R Z6698 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u53 Z2807 53),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4239,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1217 96),(R (R Z5695 u38 38) u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2236,(R (R Z6981 u64 64) u128 128),Z2236,Z2236⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z4512 u38 38) u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z6092 u47 47),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2465,(R (R Z7226 u64 64) u128 128),Z2465,Z2465⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z864,(R (R Z5137 u38 38) u102 102),Z864,Z864⟩,⟨Z1706,Z6382,Z1706,Z1706⟩,⟨Z2677,Z7513,Z2677,Z2677⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3858,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,(R (R Z5528 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6797,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2857 u103 103),(R (R Z7807 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z373 68),Z4290,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z5730 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,Z7027,Z2274,Z2274⟩,(R u57 Z3013 57)⟩,⟨⟨Z644,Z4674,Z644,Z644⟩,⟨Z1471,(R (R Z6166 u64 64) u128 128),Z1471,Z1471⟩,⟨Z2498,Z7298,Z2498,Z2498⟩,Z3325⟩,⟨⟨Z917,Z5206,Z917,Z917⟩,⟨Z1799,Z6466,Z1799,Z1799⟩,⟨Z2707,(R (R Z7566 u64 64) u128 128),Z2707,Z2707⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5296,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3910,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1156,(R (R (R Z5658 u38 38) u102 102) u103 103),Z1156,Z1156⟩,⟨(R u106 Z2176 106),Z6899,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2918 57),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,Z4418,Z440,Z440⟩,⟨Z1338,Z5958,Z1338,Z1338⟩,⟨Z2342,(R (R Z7117 u64 64) u128 128),Z2342,Z2342⟩,Z3087⟩,⟨⟨(R u15 Z707 15),Z5070,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1573 15),Z6258,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2606,(R (R Z7410 u64 64) u128 128),Z2606,Z2606⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R (R Z5354 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u117 Z1917 117),(R (R Z6652 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),(R (R Z7729 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4198,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1182,(R (R Z5683 u38 38) u102 102),Z1182,Z1182⟩,⟨(R Z2212 u47 47),(R Z6943 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z4493 u38 38) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1387 91),(R (R Z6026 u64 64) u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5112,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6330,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2660,(R (R Z7478 u64 64) u128 128),Z2660,Z2660⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3823,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1076,Z5406,Z1076,Z1076⟩,⟨(R Z2053 u38 38),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2817 53),Z7780,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4248,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1223 96),(R (R Z5699 u38 38) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2240,(R Z6999 u94 94),Z2240,Z2240⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u68 Z587 68),(R Z4536 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6102,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R (R Z7256 u64 64) u94 94) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,(R Z3233 u64 64)⟩,⟨⟨Z888,Z5176,Z888,Z888⟩,⟨(R u106 Z1740 106),(R (R Z6400 u64 64) u128 128),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2691,(R Z7522 u94 94),Z2691,Z2691⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1124 u94 94),(R Z5535 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6820,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2881 u64 64),(R Z7820 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z384,Z4298,Z384,Z384⟩,⟨(R u121 Z1279 121),(R Z5740 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2280 106),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 Z680 78),Z4684,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1487,Z6178,Z1487,Z1487⟩,⟨(R Z2504 u128 128),(R (R Z7319 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3341⟩,⟨⟨Z940,Z5233,Z940,Z940⟩,⟨Z1815,(R (R Z6489 u64 64) u128 128),Z1815,Z1815⟩,⟨Z2714,(R Z7588 u94 94),Z2714,Z2714⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z952 91),(R (R Z5252 u38 38) u102 102),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1827 4),Z6502,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),(R (R Z7626 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3876,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,Z5570,Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2901,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4374 u38 38) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1302,Z5812,Z1302,Z1302⟩,⟨Z2287,Z7071,Z2287,Z2287⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z689 78),Z4700,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1498 u94 94),Z6206,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z5309,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z6594,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4142 u38 38) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1162,(R (R Z5672 u38 38) u102 102),Z1162,Z1162⟩,⟨(R u106 Z2181 106),(R Z6914 u47 47),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4477 u38 38) u102 102),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1372 91),Z5978,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2348,(R Z7128 u94 94),Z2348,Z2348⟩,(R Z3100 u128 128)⟩,⟨⟨(R u15 Z716 15),Z5080,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6286,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2611,(R Z7431 u47 47),Z2611,Z2611⟩,Z3424⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨(R u53 Z1043 53),(R (R Z5359 u38 38) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1990,(R (R Z6670 u64 64) u128 128),Z1990,Z1990⟩,⟨(R u117 Z2780 117),(R (R Z7751 u47 47) u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4220,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1203 u32 32),(R (R Z5688 u38 38) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,(R (R Z6958 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z560 4),(R (R Z4502 u38 38) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1392 91),Z6050,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2448 u103 103),(R Z7185 u47 47),(R Z2448 u103 103),(R Z2448 u103 103)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z5130 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z6348 u64 64) u128 128),Z1659,Z1659⟩,⟨Z2666,(R (R Z7488 u64 64) u128 128),Z2666,Z2666⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,Z5417,Z1090,Z1090⟩,⟨(R (R Z2077 u102 102) u103 103),Z6734,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u53 Z2822 53),(R Z7788 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4266 u38 38) u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,(R (R Z5704 u38 38) u102 102),Z1235,Z1235⟩,⟨(R Z2264 u42 42),(R (R Z7008 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u15 Z613 15),Z4602,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6126,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2482,(R (R Z7277 u64 64) u128 128),Z2482,Z2482⟩,Z3257⟩,⟨⟨Z903,Z5192,Z903,Z903⟩,⟨Z1771,Z6426,Z1771,Z1771⟩,⟨Z2697,(R (R Z7538 u64 64) u128 128),Z2697,Z2697⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R Z5264 u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),Z6526,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z7643 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,Z5583,Z1137,Z1137⟩,⟨(R u106 Z2163 106),(R (R Z6877 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2908,(R Z7837 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),Z4393,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,Z5839,Z1316,Z1316⟩,⟨(R Z2316 u47 47),Z7089,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4724,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1509,Z6226,Z1509,Z1509⟩,⟨Z2576,(R (R Z7387 u64 64) u128 128),Z2576,Z2576⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R (R Z5328 u38 38) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1883 53),(R (R Z6626 u64 64) u128 128),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2748 117),(R Z7693 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4170,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1172,(R (R Z5676 u38 38) u102 102),Z1172,Z1172⟩,⟨(R u106 Z2185 106),(R Z6929 u47 47),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z4482 u38 38) u102 102),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1377 91),Z5994,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2375 106),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5086,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1594,Z6298,Z1594,Z1594⟩,⟨Z2635,(R (R Z7450 u47 47) u94 94),Z2635,Z2635⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3791,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5366 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2002 u47 47),Z6682,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2786 117),(R (R Z7760 u47 47) u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4236,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1212,(R (R Z5692 u38 38) u102 102),Z1212,Z1212⟩,⟨Z2233,(R Z6972 u94 94),Z2233,Z2233⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z4507 u38 38) u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1410,Z6078,Z1410,Z1410⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7199 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z849 65),(R (R Z5134 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z6362 u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,(R Z7502 u94 94),Z2670,Z2670⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,(R (R Z5525 u38 38) u102 102),Z1100,Z1100⟩,⟨(R Z2081 u103 103),(R (R Z6778 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2843 117),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4280,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5719 u103 103),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2270 106),Z7023,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z633 78),Z4649,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1450,Z6146,Z1450,Z1450⟩,⟨Z2489,(R (R Z7289 u64 64) u128 128),Z2489,Z2489⟩,Z3263⟩,⟨⟨Z914,Z5201,Z914,Z914⟩,⟨Z1788,(R (R Z6448 u64 64) u128 128),Z1788,Z1788⟩,⟨Z2703,(R (R Z7560 u64 64) u128 128),Z2703,Z2703⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),Z5283,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z6550 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z7657 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3884,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1152,(R (R (R Z5655 u38 38) u102 102) u103 103),Z1152,Z1152⟩,⟨(R u106 Z2171 106),Z6888,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2914 57),(R Z7843 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4408,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1335 u94 94),Z5864,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2325,Z7098,Z2325,Z2325⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5065,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u15 Z1567 15),Z6238,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2599,(R (R Z7397 u64 64) u128 128),Z2599,Z2599⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3756,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z5336,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R Z6642 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2752 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4180,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1179,(R (R Z5680 u38 38) u102 102),Z1179,Z1179⟩,⟨Z2189,Z6940,Z2189,Z2189⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z529 91),(R (R Z4488 u38 38) u102 102),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),Z6014,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u78 Z2384 78),(R (R Z7162 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z767 15),Z5108,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1640 96),Z6318,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2649,(R (R Z7460 u64 64) u128 128),Z2649,Z2649⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z5403,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2040,(R (R Z6700 u64 64) u128 128),Z2040,Z2040⟩,⟨(R u53 Z2808 53),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4240,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),(R (R Z5696 u38 38) u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2237,(R (R Z6991 u64 64) u128 128),Z2237,Z2237⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z581 68),(R Z4520 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u27 27),Z6094,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2467,(R (R Z7237 u64 64) u128 128),Z2467,Z2467⟩,(R Z3209 u94 94)⟩,⟨⟨Z875,(R Z5141 u103 103),Z875,Z875⟩,⟨Z1712,(R Z6390 u47 47),Z1712,Z1712⟩,⟨Z2681,Z7516,Z2681,Z2681⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3860,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,(R (R Z5529 u38 38) u102 102),Z1115,Z1115⟩,⟨(R u57 Z2100 57),Z6798,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2859,(R (R Z7811 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z377 68),Z4291,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5732 u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2276,(R (R Z7030 u64 64) u128 128),Z2276,Z2276⟩,(R u121 Z3026 121)⟩,⟨⟨Z645,Z4676,Z645,Z645⟩,⟨Z1472,(R (R Z6168 u64 64) u128 128),Z1472,Z1472⟩,⟨(R Z2501 u128 128),Z7302,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3327⟩,⟨⟨Z924,Z5207,Z924,Z924⟩,⟨Z1805,Z6470,Z1805,Z1805⟩,⟨Z2709,(R Z7568 u94 94),Z2709,Z2709⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z5297,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4122,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1157,(R (R (R Z5659 u38 38) u102 102) u103 103),Z1157,Z1157⟩,⟨(R u106 Z2177 106),(R (R Z6900 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2920 57),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4469 u38 38) u102 102) u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1339 u94 94),Z5962,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2344,Z7119,Z2344,Z2344⟩,Z3088⟩,⟨⟨(R u15 Z708 15),Z5072,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6266,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2607,(R (R Z7422 u64 64) u128 128),Z2607,Z2607⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5355 u38 38) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6654,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2757 53),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4200,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1186,(R (R Z5684 u38 38) u102 102),Z1186,Z1186⟩,⟨(R Z2215 u47 47),(R (R Z6945 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4494 u38 38) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1388 91),(R (R Z6028 u64 64) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2428,(R (R Z7172 u64 64) u128 128),Z2428,Z2428⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z799 78),Z5113,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6334,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2661,(R (R Z7482 u64 64) u128 128),Z2661,Z2661⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3826,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1079,Z5408,Z1079,Z1079⟩,⟨Z2055,(R (R Z6710 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u53 Z2818 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4250,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1224,(R (R Z5700 u38 38) u102 102),Z1224,Z1224⟩,⟨Z2242,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2242,Z2242⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z589 68),(R Z4540 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1423 91),Z6106,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7260,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z890,Z5177,Z890,Z890⟩,⟨(R u106 Z1746 106),Z6402,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2693,(R Z7525 u94 94),Z2693,Z2693⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,(R Z5539 u103 103),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6826 u47 47),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2883 u64 64),Z7821,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,Z4303,Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5745 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2281 106),(R (R Z7036 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z682 78),Z4686,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1490,Z6182,Z1490,Z1490⟩,⟨(R Z2506 u128 128),(R (R Z7331 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3351⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5247 u38 38) u102 102) u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1816 u103 103),(R (R Z6490 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2715,(R (R (R Z7596 u64 64) u94 94) u128 128),Z2715,Z2715⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27548 ok27548)
