import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s22790 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13690830876) (lf 155659) (lf 155659)) (node (lf 1466419) (lf 1026919677798547508) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1130517868967493702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 15638143161)) (node (node (lf 1812127763) (lf 1144052852273938460) (lf 1812127763) (lf 1812127763)) (node (lf 94905178115550791936065562) (lf 9372026965513663807564) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17047404750) (lf 7969930265536739541004) (lf 17047404750) (lf 17047404750)) (lf 3326229)) (node (node (lf 51129505521677) (lf 13690945612) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228325409) (lf 1022435872064864268) (lf 4228325409) (lf 4228325409)) (node (lf 893027) (lf 8117504222524730900500) (lf 893027) (lf 893027)) (lf 3539285)) (node (node (lf 12550774955) (lf 9371783753541599313964) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1044959918857977888) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7674701306558673305632) (lf 1974385) (lf 1974385)) (lf 3277185))) (node (node (node (lf 122887) (lf 1008900880973791260) (lf 122887) (lf 122887)) (node (lf 33538930286613) (lf 9371783759039157452854) (lf 33538930286613) (lf 33538930286613)) (node (lf 972895731106496662) (lf 6493920523659648335884) (lf 972895731106496662) (lf 972895731106496662)) (lf 8389369917)) (node (node (lf 83418980732527781374738436) (lf 102266258800686) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094124061) (lf 1144037459110920276) (lf 4094124061) (lf 4094124061)) (node (lf 123709890961617) (lf 7231916388498450808846) (lf 123709890961617) (lf 123709890961617)) (lf 3162407)) (node (node (lf 87650737709102135901454371) (lf 737364) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277955) (lf 1022407285298987028) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 8117423158830949711894) (lf 1958091) (lf 1958091)) (lf 3514795)) (node (node (lf 90673421238059478307602444) (lf 9298185928430976794668) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629901) (lf 1130507971215212582) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789224625) (lf 8117414160427787976742) (lf 132506789224625) (lf 132506789224625)) (lf 15435874311))) (node (node (node (lf 1155085) (lf 1144016568389681180) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1144016568389894202) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057755) (lf 7305604284502109274124) (lf 68725987057755) (lf 68725987057755)) (lf 1040497)) (node (node (lf 3825410071) (lf 12080283700) (lf 3825410071) (lf 3825410071)) (node (lf 68723570810909) (lf 1135033558256894042) (lf 68723570810909) (lf 68723570810909)) (node (lf 64328208785445) (lf 7010456383720266088468) (lf 64328208785445) (lf 64328208785445)) (lf 3522869)) (node (node (lf 125355869642914) (lf 16107044954) (lf 125355869642914) (lf 125355869642914)) (node (lf 15302492357) (lf 1022420479572934678) (lf 15302492357) (lf 15302492357)) (node (lf 8389501005) (lf 7010555466210603302938) (lf 8389501005) (lf 8389501005)) (lf 3441003)) (node (node (lf 8707709976289488486540) (lf 918829987535618094) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1022420481854636088) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 8117414170323392626744) (lf 2056437) (lf 2056437)) (lf 100061598367749))) (node (node (node (lf 113811198697611) (lf 125351037190172) (lf 113811198697611) (lf 113811198697611)) (node (lf 101717107859607) (lf 9371873843126332932172) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 8117306059743079727116) (lf 68725718556701) (lf 68725718556701)) (lf 3211529)) (node (node (lf 102264984453258) (lf 131953610063926) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341879) (lf 9372081028500401651824) (lf 8523341879) (lf 8523341879)) (node (lf 128108608413863) (lf 8117306064141126238228) (lf 128108608413863) (lf 128108608413863)) (lf 3440973)) (node (node (lf 2751782949) (lf 139654083887216) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 1022413883174158368) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 6125057710773940551712) (lf 8523735143) (lf 8523735143)) (lf 3449251)) (node (node (lf 105015105904807) (lf 9372080992216517935150) (lf 105015105904807) (lf 105015105904807)) (node (lf 16175079633) (lf 1022435875286089788) (lf 16175079633) (lf 16175079633)) (node (lf 7852433461) (lf 8560280156475442823248) (lf 7852433461) (lf 7852433461)) (lf 125351037140997)))) (node (node (node (node (lf 77978150488493595035746308) (lf 737308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959873587) (lf 1144013269855060020) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1022438075651555408) (lf 1761367) (lf 1761367)) (lf 15571026104)) (node (node (lf 14161191059) (lf 102266124582956) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 1135020364117262414) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321697) (lf 6493920524759159963662) (lf 6510321697) (lf 6510321697)) (lf 3277079)) (node (node (lf 51131384569877) (lf 131955086458956) (lf 51131384569877) (lf 51131384569877)) (node (lf 516129) (lf 1022405085873045518) (lf 516129) (lf 516129)) (node (lf 909355) (lf 7674539171474529533974) (lf 909355) (lf 909355)) (lf 3211609)) (node (node (lf 11745452171) (lf 927836086876094508) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 1022420480512458788) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194641) (lf 7969876233336327274528) (lf 7584194641) (lf 7584194641)) (lf 5637373957))) (node (node (node (lf 9740205152083657146372) (lf 1144009971319816220) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 93091568025198314593337364) (lf 9371873831031705026614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210438467608) (lf 7674512144379207122956) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1139548161054703836)) (node (node (lf 12080816274) (lf 117659421818926) (lf 12080816274) (lf 12080816274)) (node (lf 68723570860085) (lf 1135039055815114836) (lf 68723570860085) (lf 68723570860085)) (node (lf 1013430876934635680) (lf 8117450176030667472910) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375405)) (node (node (lf 11476983971) (lf 16107044948) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1022420479438716948) (lf 14161633475) (lf 14161633475)) (node (lf 2056395) (lf 6493974574551758274586) (lf 2056395) (lf 2056395)) (lf 3457381)) (node (node (lf 103915460059301) (lf 9372026947921477763116) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 1022435873809694758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919390896) (lf 7010591507102250238000) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 94563637493765))) (node (node (node (lf 9887797121270128132100) (lf 1026932871938015260) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638441930791) (lf 1135009369000984634) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133398294557) (lf 8559982881516640485388) (lf 51133398294557) (lf 51133398294557)) (lf 1024097)) (node (node (lf 5972893717) (lf 125356405981236) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021037) (lf 1144052852273938522) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 8117261028144852451348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391803)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1022438071759241238) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517101) (lf 8117396139432208695322) (lf 16980517101) (lf 16980517101)) (lf 3285391)) (node (node (lf 34637904994343) (lf 927837186790375470) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 1022424879901212728) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 8117450201319434911804) (lf 2056419) (lf 2056419)) (lf 1026922976333217797))) (node (node (node (lf 1450127) (lf 139646433181724) (lf 1450127) (lf 1450127)) (node (lf 855785096552530070) (lf 1144026463994544204) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15034196172) (lf 7305703363693911605260) (lf 15034196172) (lf 15034196172)) (lf 3326217)) (node (node (lf 33537319477275) (lf 113262180548666) (lf 33537319477275) (lf 33537319477275)) (node (lf 69823216705583) (lf 1022405085738827788) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 8117360107336654782484) (lf 1908841) (lf 1908841)) (lf 3408207)) (node (node (lf 3825541157) (lf 8264925065921484406828) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 1130506871300915232) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 6789194540624220913696) (lf 8523735087) (lf 8523735087)) (lf 3391869)) (node (node (lf 8781505959783715618958) (lf 8412553066105004310580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 1022424880303865918) (lf 6107603027) (lf 6107603027)) (lf 16980549861) (lf 117653784674309)))) (node (node (node (node (lf 1335443) (lf 16107044892) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 9298194940028278063156) (lf 12148170899) (lf 12148170899)) (node (lf 14564384979) (lf 5903597691702104670220) (lf 14564384979) (lf 14564384979)) (lf 1007707)) (node (node (lf 12013756563) (lf 11543461932) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 9298239990318203011150) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510223393) (lf 6125012664882062114830) (lf 6510223393) (lf 6510223393)) (lf 3490077)) (node (node (lf 85837127663780156267462668) (lf 117661569302606) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094042145) (lf 1130506870092955662) (lf 4094042145) (lf 4094042145)) (node (lf 109412288176133264657432618) (lf 7969714098252183502870) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067)) (node (node (lf 1417261) (lf 1080958476085788716) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1022435873675477028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7583965233) (lf 8560226086891635212320) (lf 7583965233) (lf 7583965233)) (lf 139646432673797))) (node (node (node (lf 1812062219) (lf 98962086723612) (lf 1812062219) (lf 1812062219)) (node (lf 101716973740197) (lf 1035927976699183158) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696388745191374922) (lf 5903633720499123699724) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 9335178535360133824700)) (node (node (lf 10256632912558071889926) (lf 126455514972206) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094074925) (lf 1035945568885227606) (lf 4094074925) (lf 4094074925)) (node (lf 811043) (lf 6493929535256949604372) (lf 811043) (lf 811043)) (lf 3506477)) (node (node (lf 29140078338083) (lf 123159664394326) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021443) (lf 1022435872601735188) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941613) (lf 7305631313796454940698) (lf 1941613) (lf 1941613)) (lf 3408231)) (node (node (lf 103915728511117) (lf 9371756733043346669614) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 1022421580829409328) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 7305793455477668479024) (lf 958547) (lf 958547)) (lf 1144008871808172037))) (node (node (node (lf 13758734477) (lf 1035941170838618140) (lf 13758734477) (lf 13758734477)) (node (lf 34638307581975) (lf 9371954898024021098554) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555767885) (lf 6936696424625011425292) (lf 53332555767885) (lf 53332555767885)) (lf 3227907)) (node (node (lf 50029725442067) (lf 139650057355316) (lf 50029725442067) (lf 50029725442067)) (node (lf 138551150198964) (lf 9372026976508780085344) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074085041039229092) (lf 6936696429023057936404) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522875)) (node (node (lf 127005338427555) (lf 126459138850916) (lf 127005338427555) (lf 127005338427555)) (node (lf 126458200178887) (lf 1022420479841370138) (lf 126458200178887) (lf 126458200178887)) (node (lf 15906676941) (lf 8117423161029972967450) (lf 15906676941) (lf 15906676941)) (lf 3482023)) (node (node (lf 91277957943850287122169894) (lf 1144009971320127534) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078771784) (lf 1130524465097834552) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1728691) (lf 7969930293024530235454) (lf 1728691) (lf 1728691)) (lf 1026932871938015237))) (node (node (node (lf 1712269) (lf 1144037459110920220) (lf 1712269) (lf 1712269)) (node (lf 1515577) (lf 1080976068271882316) (lf 1515577) (lf 1515577)) (node (lf 15101255887) (lf 8117414146134136815628) (lf 15101255887) (lf 15101255887)) (lf 3162383)) (node (node (lf 51129237069845) (lf 123157785346106) (lf 51129237069845) (lf 51129237069845)) (node (lf 140200551866543) (lf 1022418279878557708) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454227529) (lf 7969840197942238478356) (lf 62129454227529) (lf 62129454227529)) (lf 3211601)) (node (node (lf 7046897705) (lf 7527082324569524437036) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 1022425977802244128) (lf 13893214411) (lf 13893214411)) (node (lf 16175194319) (lf 7969786161343779700768) (lf 16175194319) (lf 16175194319)) (lf 3506557)) (node (node (lf 62125695688749) (lf 918833286070501428) (lf 62125695688749) (lf 62125695688749)) (node (lf 117661905731730) (lf 1130522266477199422) (lf 117661905731730) (lf 117661905731730)) (lf 8523800663) (lf 1080989262411497477)))) (node (node (node (node (lf 106501) (lf 837764092583575580) (lf 106501) (lf 106501)) (node (lf 12550824099) (lf 9372080995515052818484) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 8117206980551277395980) (lf 119311441649815) (lf 119311441649815)) (lf 2056379)) (node (node (lf 46732801122323) (lf 138550008840236) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227823600260169882) (lf 138546787336276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 6493974567954688507918) (lf 15101304993) (lf 15101304993)) (lf 3244321)) (node (node (lf 1297089471455658008) (lf 131955220676686) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 466993) (lf 1130522263255973902) (lf 466993) (lf 466993)) (node (lf 1941707) (lf 7674638250666331865110) (lf 1941707) (lf 1941707)) (lf 3490139)) (node (node (lf 90671650296583557193433100) (lf 1008900880974168108) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 1022418281623388198) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507191877809) (lf 8117414159328276348964) (lf 132507191877809) (lf 132507191877809)) (lf 13825064965))) (node (node (node (lf 10403045515) (lf 1144013269854748700) (lf 10403045515) (lf 10403045515)) (node (lf 101716973625493) (lf 9372026953419035902006) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 6493947545257412608012) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17114718399)) (node (node (lf 14362534034) (lf 100067638165556) (lf 14362534034) (lf 14362534034)) (node (lf 8389107757) (lf 1135030259721961562) (lf 8389107757) (lf 8389107757)) (node (lf 1859747) (lf 5903651739295679725588) (lf 1859747) (lf 1859747)) (lf 3375413)) (node (node (lf 88253503491431971867082756) (lf 139652339056726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13691822274) (lf 1130491477466808342) (lf 13691822274) (lf 13691822274)) (node (lf 7584194605) (lf 8560009910810986151962) (lf 7584194605) (lf 7584194605)) (lf 3309929)) (node (node (lf 130304812884109) (lf 8264979110216524578862) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040730831) (lf 1022435874480783408) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 8117459201921619902512) (lf 811091) (lf 811091)) (lf 98962086723589))) (node (node (node (lf 1216014781350232070) (lf 131948912214044) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 101717107957927) (lf 9372026955618059157562) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555702301) (lf 7969714092754625363980) (lf 53332555702301) (lf 53332555702301)) (lf 3514795)) (node (node (lf 50031738707979) (lf 12214501430) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 9372026978707803340900) (lf 4228341815) (lf 4228341815)) (node (lf 57731273252903) (lf 7969714097152671875092) (lf 57731273252903) (lf 57731273252903)) (lf 3522881)) (node (node (lf 126455515504802) (lf 131956831289446) (lf 126455515504802) (lf 126455515504802)) (node (lf 7047028807) (lf 1022438072027676698) (lf 7047028807) (lf 7047028807)) (node (lf 15906480301) (lf 7969930273233320935450) (lf 15906480301) (lf 15906480301)) (lf 3424627)) (node (node (lf 105015240155303) (lf 9371954891426951331886) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353743) (lf 1022424880169648188) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389566549) (lf 7969930296323065118788) (lf 8389566549) (lf 8389566549)) (lf 113255335444485))) (node (node (node (lf 936845490254889100) (lf 1135033558256893980) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 1531963) (lf 9298167931624653324364) (lf 1531963) (lf 1531963)) (node (lf 139653010866382) (lf 8117450174931155845132) (lf 139653010866382) (lf 139653010866382)) (lf 3326223)) (node (node (lf 18143888187405) (lf 139650460008506) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044470) (lf 1022424876948422668) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638257893) (lf 7674728321559367811092) (lf 15638257893) (lf 15638257893)) (lf 3375445)) (node (node (lf 3959808043) (lf 9371765739143089799212) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 1022435873407041568) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 7010591498306157215776) (lf 16040911023) (lf 16040911023)) (lf 3441023)) (node (node (lf 132503030849709) (lf 9371864822732938641460) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 1022435875822960708) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575) (lf 11677319196))))) (node (node (node (node (node (lf 286731) (lf 13825064988) (lf 286731) (lf 286731)) (node (lf 3691421747) (lf 1144013269855010868) (lf 3691421747) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 1130522267014070342) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16376463576)) (node (node (lf 10134659219) (lf 95669054717996) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559987) (lf 9372081008709192351820) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843297) (lf 8117504218126684389388) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 51131384602653) (lf 123158993305676) (lf 51131384602653) (lf 51131384602653)) (node (lf 516153) (lf 1022438071088152588) (lf 516153) (lf 516153)) (node (lf 1007725) (lf 8560226080294565445652) (lf 1007725) (lf 1007725)) (lf 3424599)) (node (node (lf 11611234443) (lf 918828887621337132) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 1022408385884373028) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129856913489) (lf 7969849211738563002400) (lf 62129856913489) (lf 62129856913489)) (lf 98959536390149))) (node (node (node (lf 188423) (lf 1035922479140667420) (lf 188423) (lf 188423)) (node (lf 31339638464533) (lf 918834385582129206) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 6789068428839538032652) (lf 1777753) (lf 1777753)) (lf 114852565098911132447113276)) (node (node (lf 83418980840614172431630340) (lf 112161863598126) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107771) (lf 1144039658134208596) (lf 8389107771) (lf 8389107771)) (node (lf 123709890961569) (lf 8117360104038119899150) (lf 123709890961569) (lf 123709890961569)) (lf 3211559)) (node (node (lf 11208532131) (lf 15033172052) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1022408384810631188) (lf 14161584323) (lf 14161584323)) (node (lf 1958059) (lf 7674728322658879438870) (lf 1958059) (lf 1958059)) (lf 3375461)) (node (node (lf 97318390292645) (lf 9371972904725949218860) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1022424878693253158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587536) (lf 7305766428382346068006) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 16912449541))) (node (node (node (lf 42334217805837) (lf 112155823800348) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 963872580879171642) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555816989) (lf 7674539165976971395084) (lf 53332555816989) (lf 53332555816989)) (lf 1040481)) (node (node (lf 5972893719) (lf 117659824472116) (lf 5972893719) (lf 5972893719)) (node (lf 68723570745373) (lf 1144040757645852762) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280644) (lf 7305604288900155785236) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424567)) (node (node (lf 125356406513826) (lf 16912449626) (lf 125356406513826) (lf 125356406513826)) (node (lf 1630279) (lf 1022424877619511318) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 7674638252865355120666) (lf 8389500973) (lf 8389500973)) (lf 3457387)) (node (node (lf 8707709974640019669132) (lf 8855355985369596788782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 1130506872911527992) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007267) (lf 8117423177522647384120) (lf 2007267) (lf 2007267)) (lf 918836583665713157))) (node (node (node (lf 113261375774858) (lf 126450683035676) (lf 113261375774858) (lf 113261375774858)) (node (lf 105015642841255) (lf 112156226519116) (lf 105015642841255) (lf 105015642841255)) (node (lf 68725718491165) (lf 8117315066942334484492) (lf 68725718491165) (lf 68725718491165)) (lf 3227913)) (node (node (lf 102264984453258) (lf 138550679928886) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341871) (lf 1130481581190922252) (lf 8523341871) (lf 8523341871)) (node (lf 1071984270166999238) (lf 8117315071340380995604) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3457357)) (node (node (lf 3288670247) (lf 139654889193596) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1022418281220735008) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 6493992592248802672672) (lf 7449927759) (lf 7449927759)) (lf 3187075)) (node (node (lf 8781505959783715651750) (lf 819754094268170292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670284) (lf 1130522266342981692) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2072821) (lf 131948912214021)))) (node (node (node (node (lf 1204363) (lf 15033171996) (lf 1204363) (lf 1204363)) (node (lf 12282405043) (lf 8412724202890844700724) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1044959922079203408) (lf 48934106488855) (lf 48934106488855)) (lf 2056315)) (node (node (lf 10403111059) (lf 112161729380396) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648923) (lf 9371954909019137376334) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288977) (lf 8117234003248553295886) (lf 6510288977) (lf 6510288977)) (lf 3326231)) (node (node (lf 51131384569869) (lf 138552156323916) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094107697) (lf 1130491476929937422) (lf 4094107697) (lf 4094107697)) (node (lf 811083) (lf 6493974572352735019030) (lf 811083) (lf 811083)) (lf 3227993)) (node (node (lf 12550758563) (lf 9371873825534146887724) (lf 12550758563) (lf 12550758563)) (node (lf 100344827885064449117683724) (lf 1130506871569350692) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584161873) (lf 8117450185926272122912) (lf 7584161873) (lf 7584161873)) (lf 6040027141))) (node (node (node (lf 1006739467) (lf 837768490630152220) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025196665124454420) (lf 1144014369366638646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691792317210304249880) (lf 7969660049559096819724) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1139548161054703804)) (node (node (lf 12080816274) (lf 11677679662) (lf 12080816274) (lf 12080816274)) (node (lf 33539064438813) (lf 1144046255204073556) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859683) (lf 8117459183229922230286) (lf 1859683) (lf 1859683)) (lf 3391789)) (node (node (lf 12013854883) (lf 16912449620) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1022421578950361108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056363) (lf 6789122479731647971354) (lf 2056363) (lf 2056363)) (lf 3506533)) (node (node (lf 103915460059277) (lf 9372080991117006307372) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 1022418282294476848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367650955440) (lf 8117396151526836600880) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 94564040146949))) (node (node (node (lf 11610988683) (lf 1080976068271767580) (lf 11610988683) (lf 11610988683)) (node (lf 34638441930775) (lf 1144016568389943354) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725718605901) (lf 6125039685380314759180) (lf 68725718605901) (lf 68725718605901)) (lf 925793)) (node (node (lf 3825475609) (lf 126455917625396) (lf 3825475609) (lf 3825475609)) (node (lf 139100905971885) (lf 9298185957018279116896) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644005) (lf 8559982885914686996500) (lf 134705812644005) (lf 134705812644005)) (lf 3440955)) (node (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (node (lf 117661570228418) (lf 1022405086678351898) (lf 117661570228418) (lf 117661570228418)) (node (lf 16175177933) (lf 7674692296060883664922) (lf 16175177933) (lf 16175177933)) (lf 3375473)) (node (node (lf 26941189316623) (lf 8412643134799017001006) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 1130512370469748792) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 8117504244514963456060) (lf 2056403) (lf 2056403)) (lf 1080966172666970117))) (node (node (node (lf 1712271) (lf 1026943867054456860) (lf 1712271) (lf 1712271)) (node (lf 828762948696850582) (lf 9371909871923351961676) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16913268957) (lf 7674638245168773726220) (lf 16913268957) (lf 16913268957)) (lf 3195149)) (node (node (lf 51129505521691) (lf 12482936890) (lf 51129505521691) (lf 51129505521691)) (node (lf 69823216672815) (lf 1022407284762116108) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243941) (lf 8560081965106489327636) (lf 62129454243941) (lf 62129454243941)) (lf 3440975)) (node (node (lf 7046766629) (lf 9297942734051098345516) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1022421579755667488) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 6936768493214165762080) (lf 7449731119) (lf 7449731119)) (lf 3416479)) (node (node (lf 8781505959233624260750) (lf 9297996781644673400884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 1022431477373730878) (lf 6107619411) (lf 6107619411)) (lf 16980549813) (lf 1026938369496236037)))) (node (node (node (node (lf 1597587) (lf 16912449564) (lf 1597587) (lf 1597587)) (node (lf 12550856883) (lf 9371981916323250487348) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 6493893502061884063756) (lf 119311441748119) (lf 119311441748119)) (lf 1007675)) (node (node (lf 14161240211) (lf 123156845821996) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 1080981565829988436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944727638820388896) (lf 6493947546356924235790) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522845)) (node (node (lf 85837127663781805736230924) (lf 13825163342) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499761) (lf 1130507969604599822) (lf 499761) (lf 499761)) (node (lf 1958125) (lf 8560009908611962896406) (lf 1958125) (lf 1958125)) (lf 3391835)) (node (node (lf 24741897609229) (lf 1144008871808499756) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 1022438072698765348) (lf 121510062301387) (lf 121510062301387)) (node (lf 111225344864161882050265136) (lf 8117540257918819696672) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 139646432673799))) (node (node (node (lf 10403029131) (lf 1008905279020367900) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995749) (lf 1144014369366687798) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696388745191374874) (lf 6493929530858903093260) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2089087)) (node (node (lf 10256777027746147745798) (lf 131953073193006) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094074909) (lf 1144031961552732246) (lf 4094074909) (lf 4094074909)) (node (lf 1876195) (lf 6789077440436839301140) (lf 1876195) (lf 1876195)) (lf 3522861)) (node (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 1022438071625023508) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584194661) (lf 7674566195271317061658) (lf 7584194661) (lf 7584194661)) (lf 3424615)) (node (node (lf 130304812916909) (lf 819750795330633774) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920481182758551622) (lf 1130507971886301232) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958515) (lf 7674728336952530599984) (lf 958515) (lf 958515)) (lf 837768490630152197))) (node (node (node (lf 112161729912970) (lf 6040485916) (lf 112161729912970) (lf 112161729912970)) (node (lf 65425170161703) (lf 9298185936127558189114) (lf 65425170161703) (lf 65425170161703)) (node (lf 68725987057749) (lf 7010483400919983849484) (lf 68725987057749) (lf 68725987057749)) (lf 3326211)) (node (node (lf 50029725442059) (lf 102266795671606) (lf 50029725442059) (lf 50029725442059)) (node (lf 138551150198956) (lf 9372081019704308629600) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003056068993060733092) (lf 7010483405318030360596) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3350935)) (node (node (lf 127005875298467) (lf 131956697071716) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 1022421579353014298) (lf 4899528773) (lf 4899528773)) (node (lf 15906676909) (lf 7674728324857902694426) (lf 15906676909) (lf 15906676909)) (lf 3539313)) (node (node (lf 97318524510375) (lf 963865983809404974) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716473473078755400) (lf 1044959920468590648) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1126034062429536434) (lf 8117504245614475083838) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 1080976068271767557))) (node (node (node (lf 1450145) (lf 1080989262411497500) (lf 1450145) (lf 1450145)) (node (lf 3825655861) (lf 1135019264605634636) (lf 3825655861) (lf 3825655861)) (node (lf 17114603735) (lf 8117423153333391573004) (lf 17114603735) (lf 17114603735)) (lf 3211535)) (node (node (lf 33537051025421) (lf 125356808634426) (lf 33537051025421) (lf 33537051025421)) (node (lf 140200551833775) (lf 1022420478901846028) (lf 140200551833775) (lf 140200551833775)) (node (lf 13282160193960348811304) (lf 8117414150532183326740) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3244369)) (node (node (lf 1400875) (lf 9297969755648862617644) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 1130512368859136032) (lf 13758980291) (lf 13758980291)) (node (lf 16175194287) (lf 8117360113933724549152) (lf 16175194287) (lf 16175194287)) (lf 3539325)) (node (node (lf 7583703087) (lf 8265060178308352278580) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 1022425980218163268) (lf 46734814781461) (lf 46734814781461)) (lf 8523800631) (lf 1144039658134208517)))) (node (node (node (node (lf 172037) (lf 918828887084204060) (lf 172037) (lf 172037)) (node (lf 1482805) (lf 837769592289312822) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 5682263784414951669772) (lf 14430134471) (lf 14430134471)) (lf 2072701)) (node (node (lf 46732801155093) (lf 139649520484396) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 139646433181780) (lf 1548349) (lf 1548349)) (node (lf 15101272273) (lf 8560009904213916385294) (lf 15101272273) (lf 15101272273)) (lf 3359011)) (node (node (lf 1835169) (lf 138552290541646) (lf 1835169) (lf 1835169)) (node (lf 466977) (lf 1022438071222370318) (lf 466977) (lf 466977)) (node (lf 1941675) (lf 8117360108436166410262) (lf 1941675) (lf 1941675)) (lf 3539291)) (node (node (lf 90673421238059478307651620) (lf 8855446056262632734764) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960662733) (lf 1022420480646676518) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057856721) (lf 8117450188125295378468) (lf 132507057856721) (lf 132507057856721)) (lf 737285))) (node (node (node (lf 11476885643) (lf 100061598367772) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025301) (lf 9372080996614564446262) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 6789095450437302304780) (lf 1810525) (lf 1810525)) (lf 140204511707326)) (node (node (lf 14362787991) (lf 102266661453876) (lf 14362787991) (lf 14362787991)) (node (lf 8389107741) (lf 1144037459110920282) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 6493947549655459119124) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 125905692565667) (lf 15033172058) (lf 125905692565667) (lf 125905692565667)) (node (lf 125358017388738) (lf 1022408384944848918) (lf 125358017388738) (lf 125358017388738)) (node (lf 8389501029) (lf 6494001596149522546714) (lf 8389501029) (lf 8389501029)) (lf 3342697)) (node (node (lf 6936768500368374268044) (lf 9297996778346138517550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448463) (lf 1022438073504071728) (lf 14027448463) (lf 14027448463)) (node (lf 811059) (lf 8117504237917893689392) (lf 811059) (lf 811059)) (lf 1080962874132037637))) (node (node (node (lf 9961593105863866925062) (lf 138546787287068) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101717107957911) (lf 9372080998813587701818) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 8117288045344570212364) (lf 68725987057693) (lf 68725987057693)) (lf 3547567)) (node (node (lf 10403070090) (lf 117659958689846) (lf 10403070090) (lf 10403070090)) (node (lf 4228341807) (lf 9372081021903331885156) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 8117288049742616723476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567)) (node (node (lf 126456052375714) (lf 138553901154406) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436416069) (lf 1130524463084568602) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 8117504225823265783834) (lf 1957999) (lf 1957999)) (lf 3473779)) (node (node (lf 97318524477583) (lf 9298185929530488422446) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948559) (lf 1022425979681292348) (lf 16174948559) (lf 16174948559)) (node (lf 8389566517) (lf 8117504248913009967172) (lf 8389566517) (lf 8389566517)) (lf 1026933971449659397))) (node (node (node (lf 1204243) (lf 1144040757645852700) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 9371954907919625748556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15034138830) (lf 7674737324360576057356) (lf 15034138830) (lf 15034138830)) (lf 3178773)) (node (node (lf 33537319477269) (lf 113263388508236) (lf 33537319477269) (lf 33537319477269)) (node (lf 139650796044462) (lf 1022425976460066828) (lf 139650796044462) (lf 139650796044462)) (node (lf 16175145191) (lf 8117450179329202356244) (lf 16175145191) (lf 16175145191)) (lf 3424597)) (node (node (lf 3959775243) (lf 8264979109117012951084) (lf 3959775243) (lf 3959775243)) (node (lf 927853687049044106) (lf 1130522264463933472) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718415) (lf 8117396142730743578656) (lf 17114718415) (lf 17114718415)) (lf 3473791)) (node (node (lf 16174686383) (lf 927840485325258804) (lf 16174686383) (lf 16174686383)) (node (lf 51132995510293) (lf 1022438074846249028) (lf 51132995510293) (lf 51132995510293)) (lf 16443580633) (lf 12080021532))))) (node (node (node (node (node (lf 286739) (lf 688156) (lf 286739) (lf 286739)) (node (lf 3959857203) (lf 963869282344288308) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 1022438074980466758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16376463544)) (node (node (lf 10403094675) (lf 98967589650476) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 1080977167783460942) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321753) (lf 8117540246923703418892) (lf 6510321753) (lf 6510321753)) (lf 3211543)) (node (node (lf 33537050976269) (lf 125358016593996) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228259873) (lf 1130524462145044492) (lf 4228259873) (lf 4228259873)) (node (lf 893003) (lf 8117540251321749930004) (lf 893003) (lf 893003)) (lf 3473751)) (node (node (lf 11745452195) (lf 8855355984270085161004) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 1022413883442593828) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856716849) (lf 8117423164328507850784) (lf 62129856716849) (lf 62129856716849)) (lf 102258473926661))) (node (node (node (lf 319495) (lf 1080958476085461020) (lf 319495) (lf 319495)) (node (lf 33538661720085) (lf 9371864823832450269238) (lf 33538661720085) (lf 33538661720085)) (node (lf 103971162662587912732344344) (lf 6936642381429482881036) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 139104664395965)) (node (node (lf 12080816274) (lf 113261375242286) (lf 12080816274) (lf 12080816274)) (node (lf 33539064504365) (lf 1135033558256894036) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890896033) (lf 8117414147233648443406) (lf 123709890896033) (lf 123709890896033)) (lf 3227943)) (node (node (lf 11476967587) (lf 15301640276) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1022413882368851988) (lf 13624729795) (lf 13624729795)) (node (lf 1859787) (lf 8560226081394077073430) (lf 1859787) (lf 1859787)) (lf 3391845)) (node (node (lf 103915728511147) (lf 9298194935630231552044) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 1022425978204897318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919587504) (lf 8117423167627042734118) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 17046683655))) (node (node (node (lf 9887652997285959254020) (lf 112156226453532) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857884217955877012) (lf 8855401027962940342330) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133398294605) (lf 7969687071156861091852) (lf 51133398294605) (lf 51133398294605)) (lf 8389533793)) (node (node (lf 2214797333) (lf 12080332852) (lf 2214797333) (lf 2214797333)) (node (lf 103916399665325) (lf 1135039055815114842) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280612) (lf 7674539170375017906196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473719)) (node (node (lf 1026919682631049378) (lf 17046683738) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687948871) (lf 1022425977131155478) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315497005) (lf 8117360110635189665818) (lf 7315497005) (lf 7315497005)) (lf 3506539)) (node (node (lf 8707709976289488437388) (lf 9371864819434403758126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 1022421581366280248) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 8117423179721670639676) (lf 2007251) (lf 2007251)) (lf 102260219002885))) (node (node (node (lf 1171597) (lf 131948912263196) (lf 1171597) (lf 1171597)) (node (lf 105015642841239) (lf 1008918473160163404) (lf 105015642841239) (lf 105015642841239)) (node (lf 139103322218701) (lf 6789194529629104635916) (lf 139103322218701) (lf 139103322218701)) (lf 3260681)) (node (node (lf 18143888236565) (lf 139650191573046) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 1022398488668962828) (lf 34638576148527) (lf 34638576148527)) (node (lf 1071984270166999206) (lf 7674638249566820237332) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490125)) (node (node (lf 7046766631) (lf 7527055302971760164908) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1130504672277626912) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 8117306070738196004896) (lf 7449927727) (lf 7449927727)) (lf 3219847)) (node (node (lf 8781442908838841073806) (lf 7527109350565335220276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1022438074309378108) (lf 1728595) (lf 1728595)) (lf 2007269) (lf 139646433132549)))) (node (node (node (node (lf 1335435) (lf 15301640220) (lf 1335435) (lf 1335435)) (node (lf 12550840499) (lf 9371954894725486215220) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788998) (lf 1022438076188426328) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1024123)) (node (node (lf 12013723795) (lf 113261241024556) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 8855464089352839921742) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 8117243010447808053262) (lf 53332287299617) (lf 53332287299617)) (lf 3375389)) (node (node (lf 85837127663781805736280084) (lf 139651667968076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094107681) (lf 1130504671069667342) (lf 4094107681) (lf 4094107681)) (node (lf 811051) (lf 6789122477532624715798) (lf 811051) (lf 811051)) (lf 3277145)) (node (node (lf 12550758539) (lf 94564040474668) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 1022424878559035428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161841) (lf 7969930276531855818784) (lf 7584161841) (lf 7584161841)) (lf 125351036682245))) (node (node (node (lf 1812045835) (lf 918833285130780700) (lf 1812045835) (lf 1812045835)) (node (lf 93091568025198314593222676) (lf 963870381855916086) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272279) (lf 8117234002149041668108) (lf 15101272279) (lf 15101272279)) (lf 1139548161054572732)) (node (node (lf 1474709) (lf 123156980039726) (lf 1474709) (lf 1474709)) (node (lf 68723570860077) (lf 1144052852273938516) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 8117540248023215046670) (lf 827491) (lf 827491)) (lf 3440941)) (node (node (lf 8338730055520019054755) (lf 17046683732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1022424877485293588) (lf 1613893) (lf 1613893)) (node (lf 1663147) (lf 6936696432321592819738) (lf 1663147) (lf 1663147)) (lf 3539301)) (node (node (lf 103915728511141) (lf 810743596075876398) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 1022420481317765168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085497268139327664) (lf 8117414165925346115632) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1026915279751708677))) (node (node (node (lf 13758472331) (lf 1135019264605519900) (lf 13758472331) (lf 13758472331)) (node (lf 65425170178103) (lf 8855446063959214129210) (lf 65425170178103) (lf 65425170178103)) (node (lf 51133398229021) (lf 6493974566855176880140) (lf 51133398229021) (lf 51133398229021)) (lf 1729451534465237088)) (node (node (lf 5972959257) (lf 131953475846196) (lf 5972959257) (lf 5972959257)) (node (lf 103916332548268) (lf 9371972933313251541088) (lf 103916332548268) (lf 103916332548268)) (node (lf 128108474179749) (lf 6493974571253223391252) (lf 128108474179749) (lf 128108474179749)) (lf 3473723)) (node (node (lf 88858040197222780681601030) (lf 138553498501216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 126457663250626) (lf 1130491477735243802) (lf 126457663250626) (lf 126457663250626)) (node (lf 16175177901) (lf 8117414153830718210074) (lf 16175177901) (lf 16175177901)) (lf 3408241)) (node (node (lf 34637904994319) (lf 9371873826633658515502) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632502292552) (lf 1130517868027969592) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1859795) (lf 8117540273311982485564) (lf 1859795) (lf 1859795)) (lf 112155823800325))) (node (node (node (lf 1319053) (lf 1080987063388209180) (lf 1319053) (lf 1319053)) (node (lf 855785096552431766) (lf 1008918473160212556) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16913244364) (lf 7969786150348663422988) (lf 16913244364) (lf 16913244364)) (lf 3244301)) (node (node (lf 15944730714125) (lf 117660227125306) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 1022408384273760268) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273498697) (lf 7231970434992514236436) (lf 57731273498697) (lf 57731273498697)) (lf 3457359)) (node (node (lf 3825606697) (lf 9371729710346070769708) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 1130507970812559392) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 7010555469509138186272) (lf 16175194343) (lf 16175194343)) (lf 3441021)) (node (node (lf 1450033) (lf 9371783757939645825076) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1130517868430622782) (lf 14430134467) (lf 14430134467)) (lf 16443547829) (lf 125351037190149)))) (node (node (node (node (lf 1597603) (lf 17046683676) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 9298239976024551850036) (lf 12282388643) (lf 12282388643)) (node (lf 14564384967) (lf 7231763265011608305676) (lf 14564384967) (lf 14564384967)) (lf 2072827)) (node (node (lf 7748434236364146507923) (lf 125355869110316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 123151745499220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305049) (lf 7010456380421731205134) (lf 15101305049) (lf 15101305049)) (lf 3178785)) (node (node (lf 1318945) (lf 123159127523406) (lf 1318945) (lf 1318945)) (node (lf 499745) (lf 1022424877082640398) (lf 499745) (lf 499745)) (node (lf 1941731) (lf 8117315072439892623382) (lf 1941731) (lf 1941731)) (lf 3440987)) (node (node (lf 26941055082509) (lf 963864884297777196) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 1044959919126413348) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192074449) (lf 6789149506826970382372) (lf 132507192074449) (lf 132507192074449)) (lf 11543085061))) (node (node (node (lf 11476770955) (lf 1035926877187244060) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 9371954895824997842998) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388745191309338) (lf 7674521151578461880332) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 8523735103)) (node (node (lf 84023517546404981246148614) (lf 138550143057966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107765) (lf 1026943867054456922) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 7969669061156398088212) (lf 1892579) (lf 1892579)) (lf 3408175)) (node (node (lf 55528894308389) (lf 131955757547606) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 1044959918052671508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389533805) (lf 7969714100451206758426) (lf 8389533805) (lf 8389533805)) (lf 3457383)) (node (node (lf 103915460010125) (lf 8264961095818015064110) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920480632667160590) (lf 1022424879364341808) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974947) (lf 7969876242132420296752) (lf 974947) (lf 974947)) (lf 918833285130780677))) (node (node (node (lf 1171471) (lf 123151745450012) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 9371972912422530613306) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555767837) (lf 7231844329804901122060) (lf 53332555767837) (lf 53332555767837)) (lf 3416479)) (node (node (lf 50031738724379) (lf 112162400469046) (lf 50031738724379) (lf 50031738724379)) (node (lf 138551150149804) (lf 9298194966416557129828) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074083391570215076) (lf 7231844334202947633172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440961)) (node (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 1022424877887946778) (lf 5436416071) (lf 5436416071)) (node (lf 16980484301) (lf 8117450182627737239578) (lf 16980484301) (lf 16980484301)) (lf 3359091)) (node (node (lf 105015240155307) (lf 1035923578652672046) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178595533) (lf 1022421581634715708) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007157) (lf 7674737355146901635140) (lf 2007157) (lf 2007157)) (lf 1144026463994478597))) (node (node (node (lf 1712289) (lf 1135032458745249820) (lf 1712289) (lf 1712289)) (node (lf 12416639157) (lf 1144026463994593356) (lf 12416639157) (lf 12416639157)) (node (lf 17114603727) (lf 7305793435686459179020) (lf 17114603727) (lf 17114603727)) (lf 3244303)) (node (node (lf 51129237069837) (lf 131953878499386) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015844192430) (lf 1022421578413490188) (lf 105015844192430) (lf 105015844192430)) (node (lf 13282160193960214593576) (lf 7674701299961603538964) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3260753)) (node (node (lf 3154485291) (lf 9371756731943835041836) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1022431475360464928) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 8560081971703559094304) (lf 17114718439) (lf 17114718439)) (lf 3383707)) (node (node (lf 7583703085) (lf 8412634130898297126964) (lf 7583703085) (lf 7583703085)) (node (lf 51133264076869) (lf 1130512371275055172) (lf 51133264076869) (lf 51133264076869)) (lf 7986798679) (lf 1135033558256893959)))) (node (node (node (node (lf 303109) (lf 94563637493788) (lf 303109) (lf 303109)) (node (lf 29140480991253) (lf 8264979114614571089974) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 5903624713299868942348) (lf 14430134423) (lf 14430134423)) (lf 8389501021)) (node (node (lf 46732801187861) (lf 98967723868206) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 1080987063388209236) (lf 4094124085) (lf 4094124085)) (node (lf 15101272225) (lf 8117315068041846112270) (lf 15101272225) (lf 15101272225)) (lf 3424547)) (node (node (lf 2617548835) (lf 139651802185806) (lf 2617548835) (lf 2617548835)) (node (lf 401441) (lf 1022401787740766228) (lf 401441) (lf 401441)) (node (lf 1958115) (lf 8560081966206000955414) (lf 1958115) (lf 1958115)) (lf 3318163)) (node (node (lf 90673421238059478307651596) (lf 9298167914032467279916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 1130506871703568422) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057856689) (lf 8117360117232259432486) (lf 132507057856689) (lf 132507057856689)) (lf 15033171975))) (node (node (node (lf 13624369291) (lf 1144014369366392860) (lf 13624369291) (lf 13624369291)) (node (lf 103915996881045) (lf 918836584605384762) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332555817045) (lf 6936669403027247153164) (lf 53332555817045) (lf 53332555817045)) (lf 8523849825)) (node (node (lf 1677910037) (lf 112162266251316) (lf 1677910037) (lf 1677910037)) (node (lf 33538661785629) (lf 1135032458745249882) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930430971941) (lf 6789095454835348815892) (lf 59930430971941) (lf 59930430971941)) (lf 3473717)) (node (node (lf 125906229502117) (lf 15301640282) (lf 125906229502117) (lf 125906229502117)) (node (lf 15302435010) (lf 1022413882503069718) (lf 15302435010) (lf 15302435010)) (node (lf 7315693645) (lf 7010510430214329516058) (lf 7315693645) (lf 7315693645)) (lf 3359083)) (node (node (lf 8707709976289488486564) (lf 9371783754641110941742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893165199) (lf 1130524464560963632) (lf 13893165199) (lf 13893165199)) (node (lf 679987) (lf 8117540266714912718896) (lf 679987) (lf 679987)) (lf 1144013269854748677))) (node (node (node (lf 1216014783430647814) (lf 139646433132572) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 105015777091751) (lf 7896134317226884448332) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725718556749) (lf 8560009903114404757516) (lf 68725718556749) (lf 68725718556749)) (lf 3383707)) (node (node (lf 12483518610) (lf 12214550582) (lf 12483518610) (lf 12483518610)) (node (lf 8523341883) (lf 9372026979807314968678) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 8560009907512451268628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661)) (node (node (lf 126456052433063) (lf 139653412798566) (lf 126456052433063) (lf 126456052433063)) (node (lf 5973286981) (lf 1022407286104293408) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 8560226083593100328986) (lf 7584211023) (lf 7584211023)) (lf 3506547)) (node (node (lf 105015240155279) (lf 9371972905825460846638) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353741) (lf 1022431477239513148) (lf 132506252353741) (lf 132506252353741)) (node (lf 7852564565) (lf 8117504250012521594950) (lf 7852564565) (lf 7852564565)) (lf 117653516222469))) (node (node (node (lf 1543675923) (lf 1135039055815114780) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 9371972922318135263308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17047486678) (lf 7969885229540465754124) (lf 17047486678) (lf 17047486678)) (lf 3195157)) (node (node (lf 51129505521685) (lf 13690896460) (lf 51129505521685) (lf 51129505521685)) (node (lf 139650796011694) (lf 1130512367516958732) (lf 139650796011694) (lf 139650796011694)) (node (lf 16175145189) (lf 8117459186528457113620) (lf 16175145189) (lf 16175145189)) (lf 3473749)) (node (node (lf 11745468587) (lf 8412553061706957799468) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1022438072430329888) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 7674692299359418548256) (lf 17114718383) (lf 17114718383)) (lf 3506559)) (node (node (lf 16174686381) (lf 9371873829932193398836) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632900) (lf 1044959921273897028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443580601) (lf 12214255644))))) (node (node (node (node (node (lf 548883) (lf 14362001436) (lf 548883) (lf 548883)) (node (lf 3557187619) (lf 9371909858729212428340) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400518164) (lf 1022435876628267088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16376332472)) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559963) (lf 963883575995449422) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321745) (lf 5903624714399380570126) (lf 6510321745) (lf 6510321745)) (lf 3227927)) (node (node (lf 51129237020685) (lf 126457528238156) (lf 51129237020685) (lf 51129237020685)) (node (lf 516145) (lf 1044959917515800588) (lf 516145) (lf 516145)) (node (lf 892971) (lf 5903651740395191353366) (lf 892971) (lf 892971)) (lf 3178841)) (node (node (lf 12550791339) (lf 9371864818334892130348) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 1022418281489170468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695761) (lf 7674728328156437577760) (lf 62129722695761) (lf 62129722695761)) (lf 112155286536197))) (node (node (node (lf 581639) (lf 1144008871808172060) (lf 581639) (lf 581639)) (node (lf 93091568025198314593337380) (lf 927841584836886582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691760790363645214744) (lf 7010429357724455305228) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 139104127525053)) (node (node (lf 1220754) (lf 11677630510) (lf 1220754) (lf 1220754)) (node (lf 33539064504349) (lf 1144040757645852756) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709622460577) (lf 8117423154432903200782) (lf 123709622460577) (lf 123709622460577)) (lf 3260711)) (node (node (lf 12013838499) (lf 15435874388) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1022418280415428628) (lf 14161600707) (lf 14161600707)) (node (lf 1859755) (lf 6051252716781923729434) (lf 1859755) (lf 1859755)) (lf 3424613)) (node (node (lf 97318390292621) (lf 9371981911925203976236) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1022431475763118118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 6936804530807277813808) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 918828887084204037))) (node (node (node (lf 9887797112474035109892) (lf 1008918473160097820) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1499191) (lf 1080966172667232314) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 8117261023746805940236) (lf 68725718605909) (lf 68725718605909)) (lf 1024113)) (node (node (lf 3825410069) (lf 123157382692916) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021045) (lf 1144046255204073562) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598382910851810972958756) (lf 7969687075554907602964) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3359035)) (node (node (lf 125356406571173) (lf 125359358771296) (lf 125356406571173) (lf 125356406571173)) (node (lf 118211393151171) (lf 1022435872735952918) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175177957) (lf 8560081968405024210970) (lf 16175177957) (lf 16175177957)) (lf 3539307)) (node (node (lf 1433647) (lf 927837186387722286) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 1130507972423172152) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007219) (lf 7969876248729490063420) (lf 2007219) (lf 2007219)) (lf 102260621656069))) (node (node (node (lf 1319055) (lf 138546787336220) (lf 1319055) (lf 1319055)) (node (lf 855785096552530086) (lf 1135019264605585484) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 138553499295948) (lf 7231916387398939181068) (lf 138553499295948) (lf 138553499295948)) (lf 3293449)) (node (node (lf 18143888236557) (lf 112162668904506) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 1022401787203895308) (lf 69823216705591) (lf 69823216705591)) (node (lf 1071983720075411622) (lf 7969786154746709934100) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539277)) (node (node (lf 3288670245) (lf 783720899202629676) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1022420480244023328) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 6494001599448057430048) (lf 8523735119) (lf 8523735119)) (lf 3375485)) (node (node (lf 8781505959783715651726) (lf 837768492777685044) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 1044959920737026108) (lf 5839167571) (lf 5839167571)) (lf 2007221) (lf 139646433132551)))) (node (node (node (node (lf 1597579) (lf 15435874332) (lf 1597579) (lf 1597579)) (node (lf 12148170915) (lf 9371972909123995729972) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 1044959922884509788) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1040507)) (node (node (lf 14161207443) (lf 11543412780) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 9298194954321929224270) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288929) (lf 5903651735997144842254) (lf 6510288929) (lf 6510288929)) (lf 3440925)) (node (node (lf 85837127663781805736280076) (lf 13825114190) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499769) (lf 1022420479036063758) (lf 499769) (lf 499769)) (node (lf 614443) (lf 7305631311597431685142) (lf 614443) (lf 614443)) (lf 3342681)) (node (node (lf 6862972516324592599178) (lf 1008900880974118956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939107644646129676) (lf 1022431475628900388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454063665) (lf 8117504229121800667168) (lf 62129454063665) (lf 62129454063665)) (lf 131948911755269))) (node (node (node (lf 2885787659) (lf 98961684070428) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447603) (lf 8486466144289054965814) (lf 103916265447603) (lf 103916265447603)) (node (lf 15034163414) (lf 8559955859918876213260) (lf 15034163414) (lf 15034163414)) (lf 1139548160517701820)) (node (node (lf 1237015) (lf 125356003328046) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 1026938369496268886) (lf 68723570860061) (lf 68723570860061)) (node (lf 843875) (lf 5903633724897170210836) (lf 843875) (lf 843875)) (lf 3457325)) (node (node (lf 1351717) (lf 14362034262) (lf 1351717) (lf 1351717)) (node (lf 46734412128323) (lf 1022431474555158548) (lf 46734412128323) (lf 46734412128323)) (node (lf 9224444023323630321834) (lf 7010483408616565243930) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359079)) (node (node (lf 97318390243469) (lf 810743596478529582) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1130506872374657072) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 8117423173124600873008) (lf 958563) (lf 958563)) (lf 1080958476085460997))) (node (node (node (lf 112711552835723) (lf 1144026463994478620) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 9298167921729048674362) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605853) (lf 6789122472035066576908) (lf 68725718605853) (lf 68725718605853)) (lf 3162371)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913260) (lf 9371981940512506298464) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229124) (lf 6789122476433113088020) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506491)) (node (node (lf 88859811120685952419553286) (lf 139653010145376) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 126458200121538) (lf 1022413882771505178) (lf 126458200121538) (lf 126458200121538)) (node (lf 16980484325) (lf 7674701303260138422298) (lf 16980484325) (lf 16980484325)) (lf 3441009)) (node (node (lf 34637770711055) (lf 1080959575597416494) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226540220488) (lf 1022438074040942648) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1859763) (lf 8117450202418946539582) (lf 1859763) (lf 1859763)) (lf 112156226453509))) (node (node (node (lf 1450125) (lf 1135030259721961500) (lf 1450125) (lf 1450125)) (node (lf 855784546461073558) (lf 1026932871938129996) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138553499295948) (lf 8117360102938608271372) (lf 138553499295948) (lf 138553499295948)) (lf 3326221)) (node (node (lf 33537051025429) (lf 12482986042) (lf 33537051025429) (lf 33537051025429)) (node (lf 140200551866551) (lf 1022413881831981068) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454243881) (lf 7674692292762348781588) (lf 62129454243881) (lf 62129454243881)) (lf 3178833)) (node (node (lf 7046832169) (lf 6862999537914772619308) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 1022424878290599968) (lf 6107521035) (lf 6107521035)) (node (lf 17114734831) (lf 7674638256163890004000) (lf 17114734831) (lf 17114734831)) (lf 3473789)) (node (node (lf 3288719405) (lf 7600977391653600460852) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 1022435875420307518) (lf 14430134419) (lf 14430134419)) (lf 8523800679) (lf 131948912263173)))) (node (node (node (node (lf 106663500726410) (lf 810742494416699420) (lf 106663500726410) (lf 106663500726410)) (node (lf 12282388627) (lf 9372026952319524274228) (lf 12282388627) (lf 12282388627)) (node (lf 14564384919) (lf 7674485122781442850828) (lf 14564384919) (lf 14564384919)) (lf 2089211)) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 131948912263252) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305041) (lf 8117261024846317568014) (lf 15101305041) (lf 15101305041)) (lf 3211553)) (node (node (lf 6509830173) (lf 126457662455886) (lf 6509830173) (lf 6509830173)) (node (lf 3825606689) (lf 1130511268139532302) (lf 3825606689) (lf 3825606689)) (node (lf 2056429) (lf 7231916392896497319958) (lf 2056429) (lf 2056429)) (lf 3473755)) (node (node (lf 33538124849165) (lf 9371909854331165917228) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 1022413883576811558) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192074417) (lf 7305739405685070168100) (lf 132507192074417) (lf 132507192074417)) (lf 11677319173))) (node (node (node (lf 13624254603) (lf 1135006070465789980) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 9371972910223507357750) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584816600607743361050) (lf 5903651734897633214476) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14093884496544902529086)) (node (node (lf 12215050386) (lf 139649654702126) (lf 12215050386) (lf 12215050386)) (node (lf 4094009373) (lf 1080987063388209242) (lf 4094009373) (lf 4094009373)) (node (lf 1859779) (lf 8117243013746342936596) (lf 1859779) (lf 1859779)) (lf 3457327)) (node (node (lf 55528894341157) (lf 138552827412566) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 1022405086409916438) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584194637) (lf 8117288053041151606810) (lf 7584194637) (lf 7584194637)) (lf 3211625)) (node (node (lf 130304812884133) (lf 9371765740242601426990) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448519) (lf 1022431476434206768) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 8117450194722365145136) (lf 974899) (lf 974899)) (lf 98961684070405))) (node (node (node (lf 1215997189164187654) (lf 125351037141020) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 105015777091763) (lf 9298194943326812946490) (lf 105015777091763) (lf 105015777091763)) (node (lf 68725987057741) (lf 7674566187574735667212) (lf 68725987057741) (lf 68725987057741)) (lf 3449251)) (node (node (lf 50031738707987) (lf 113261912113206) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 9371981942711529554020) (lf 1564735) (lf 1564735)) (node (lf 65427989127207) (lf 7674566191972782178324) (lf 65427989127207) (lf 65427989127207)) (lf 3473729)) (node (node (lf 100067236438178) (lf 139653278580836) (lf 100067236438178) (lf 100067236438178)) (node (lf 5973286983) (lf 1022431474957811738) (lf 5973286983) (lf 5973286983)) (node (lf 16980484269) (lf 8117459189826991996954) (lf 16980484269) (lf 16980484269)) (lf 3391859)) (node (node (lf 97318524510351) (lf 8855446057362144362542) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448525) (lf 1130507972691607612) (lf 14027448525) (lf 14027448525)) (node (lf 8389566565) (lf 8117459212916736180292) (lf 8389566565) (lf 8389566565)) (lf 1144026463994478599))) (node (node (node (lf 1712305) (lf 1144039658134208540) (lf 1712305) (lf 1712305)) (node (lf 12416630964) (lf 8412724216084984234060) (lf 12416630964) (lf 12416630964)) (node (lf 17114521807) (lf 7674728317161321299980) (lf 17114521807) (lf 17114521807)) (lf 3260687)) (node (node (lf 51131384569883) (lf 138550948364346) (lf 51131384569883) (lf 51131384569883)) (node (lf 1144019321196298414) (lf 1130507969470382092) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 132506789404901) (lf 8117423157731438084116) (lf 132506789404901) (lf 132506789404901)) (lf 3342673)) (node (node (lf 3959791659) (lf 819749696221659180) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 1130517866417356832) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 6936804522011184791584) (lf 16040911055) (lf 16040911055)) (lf 3408255)) (node (node (lf 11879702701) (lf 8855355988668131672116) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076821) (lf 1022431477776384068) (lf 51133264076821) (lf 51133264076821)) (lf 7986798647) (lf 11543085084)))) (node (node (node (node (lf 565253) (lf 94564040146972) (lf 565253) (lf 565253)) (node (lf 33538930286629) (lf 9297996782744185028662) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430036119) (lf 6051198665889813790732) (lf 14430036119) (lf 14430036119)) (lf 8389500989)) (node (node (lf 83417800140907063963435012) (lf 100067235512366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094124077) (lf 1135030259721961556) (lf 4094124077) (lf 4094124077)) (node (lf 15101206689) (lf 6789194530728616263694) (lf 15101206689) (lf 15101206689)) (lf 3195173)) (node (node (lf 2885984291) (lf 14362001492) (lf 2885984291) (lf 2885984291)) (node (lf 11806195463340117327904) (lf 1022405086275698708) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 2056431) (lf 8117396137233185439766) (lf 2056431) (lf 2056431)) (lf 3375457)) (node (node (lf 90673421238057828838834188) (lf 9371954890327439704108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 1022421580158320678) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057660081) (lf 8117396146029278461990) (lf 132507057660081) (lf 132507057660081)) (lf 15435874309))) (node (node (node (lf 7453250302387237781643) (lf 102260219002908) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 9371864826031473524794) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555817037) (lf 7010456379322219577356) (lf 53332555817037) (lf 53332555817037)) (lf 1040509)) (node (node (lf 2214797335) (lf 113261777895476) (lf 2214797335) (lf 2214797335)) (node (lf 68723570810925) (lf 1144039658134208602) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731139018789) (lf 6936669407425293664276) (lf 57731139018789) (lf 57731139018789)) (lf 3506485)) (node (node (lf 98967590576290) (lf 15435874394) (lf 98967590576290) (lf 98967590576290)) (node (lf 125358017388738) (lf 1022418280549646358) (lf 125358017388738) (lf 125358017388738)) (node (lf 7315693613) (lf 8117315074638915878938) (lf 7315693613) (lf 7315693613)) (lf 3391851)) (node (node (lf 8707655931444491223180) (lf 7600977388355065577518) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 1044959919931719728) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111830139851395718072385586) (lf 8560280138883256778800) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144013269854748679))) (node (node (node (lf 11745222795) (lf 123151745499164) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091735) (lf 8855365009061525962828) (lf 105015777091735) (lf 105015777091735)) (node (lf 51132995575837) (lf 7674584201973245181964) (lf 51132995575837) (lf 51132995575837)) (lf 3178761)) (node (node (lf 12483518602) (lf 123157516910646) (lf 12483518602) (lf 12483518602)) (node (lf 4228309039) (lf 9372081023002843512934) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563297027211302) (lf 7231862348601457147924) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375437)) (node (node (lf 1035927981531652258) (lf 138554572243056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028805) (lf 1022408385615937568) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 8117540254620284813338) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 131404458762415) (lf 9372026949020989390894) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174948557) (lf 1130517868296405052) (lf 16174948557) (lf 16174948557)) (node (lf 7852564533) (lf 8117540284307098763344) (lf 7852564533) (lf 7852564533)) (lf 6040485893))) (node (node (node (lf 1812111379) (lf 1144046255204073500) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 9371981929517390020684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17047486670) (lf 8117459182130410602508) (lf 17047486670) (lf 17047486670)) (lf 3277077)) (node (node (lf 33537319477261) (lf 117661435084876) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228358193) (lf 1022431474018287628) (lf 4228358193) (lf 4228358193)) (node (lf 131957033582820) (lf 7969930269934786052116) (lf 131957033582820) (lf 131957033582820)) (lf 3490133)) (node (node (lf 11611234467) (lf 9297996777246626889772) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 1130524463487221792) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040714415) (lf 8117414157129253093408) (lf 16040714415) (lf 16040714415)) (lf 3244417)) (node (node (lf 131953275027628) (lf 1008905279020630068) (lf 131953275027628) (lf 131953275027628)) (node (lf 102762089264516544363790356) (lf 1022431477910601798) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443449529) (lf 12482723868))))))
set_option maxRecDepth 524288 in
private def p22790 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2e39a871694f318f4600897d0a3e16a425d85811806122c1b0807316e6033452b840908521c2c3af806f0de62bf41e9838106fa0d045fa4a57875e185c24047578ed61d5c2df49eb979a0ec458649db823227ac343476593760284384867d8eca19f231ece7308f2168403a83e107be119c31e8bbd063a2dfa4ddc35d085526965e386608c7b18f4364c4410d9118f631e897f952a1174536463d8c2e115c31e8a748d93112c2238a648cd701f405944798a3e1b242d4847907c201d41ef8467159614ae295866b14f2111454f466b887a10fc533452b957229cc2288a988113022433544798a3e1b242d4852b08f20b5c03581e70c2e18644bf8a5b05c626ea4bfc2dd05b627824b9c5ef0bee28ea361c7610d85182e15982b712e511e628f86c90b520f6c03583e100ea2da4739860109f613a44be84bb095a185c30585cb0a5618644d28bb314ae09d412e825f028e07944bf847913b6296c50c89e113560a740f78bae97672da430c82d296d339cc300851f0d9216a427d897d097614ac03881c116d206fa5d0c5df0eb31d843ac85be96d3185c2e582350286005403a83e107b626941a68697084211e252bc6170c320be44d24a1f8ebe1c2a508c7630ce127ae3af8698934b2ecc18e8b6c8d9339cc4be8b690d9125fe30c82cf134a295c4bf8a1093b717bc2b08421068618dc3bc84da92ff0a745e846c983f613ec2e086071bee1864364827512fe295c4dd8a1f05c62e824bfc07303fa185c30c82f705ba2db418a896b85a62f5a364c4bb0c3207f416781470d9225fc4f5813705622e2a364c619059e182c16e89db134a25ac4b985610bde05e414e82050d9209ea4edc2dd0c2e186414f89da9bef12ec30b861914b607ec0fe89ab053e39a413a8df69cd3185c30c8a5b13c20b6c56f8ba1147537de167814714322f4609b8b8a96d339cc300807303f62da2378c6f1178f1d943354b698c2e18645b48b6506060bec5b64b698c2e186418d830905f62f1a565cbd106362dfa52ac1fb05ed294e0fd82fa92fb147c4be89a189fa39c24bec6170a3e25f42d48e7f15962b6a4beca550c32268452982b9054607f44be4a538c2e186403981fb16d20c244edc2fb17ad268630b851f0c322b6c55e8a5303fa07ec03b89a113b6168c14f856909f62b542f78df710e927a615a82a313d1295673e85c114aa181c73489550a3e39fc2d480730c7e185c55f8649159a2a8c223849516fd39f62e08a550c0e39a44aa863f0c2e2afc18d8649159a2a8c223849517a1295673489550c2e147c30c8e7309f6295473e85a90c7e2b5c18481fb03fa27741678275146e2e860a58ba094ab3a0c73489550c2e147c30c8e7d059e16a413a863f14aa28dc03981fb05b20bdc5b64e839cd2255428f8e7f1d0307f42d44e7f8c2e39f25d0c6170c320bdc0ae8ba09cfb18fc32483e11599199601486650e1939d673a86629cf70d84066848d085639e61e98e778e1639d63af86f29ce7147c738c5a51cdf01dc2d14e698b92147c30c85c109fa39a42d284d1035a0b3a736c6170a56147c30c82fb05f209d412e82cf03f239ae2d4806b03c92b2e1f08aca81bf186406ec0dd01bd2b2e3218aca81bb002c06e4e698b92179c27e8605046a1342733c27f0da210e2732c26f1cc7022c05c4e498c2e15f472446d18da21b6c38d4e618c2e15d431d47038ec21c0a705c61301aa11347054e5f8db61b4239ac7510e6939766fd87669c63184c16c8e309c6b12bc71a4e5b868a136a72cc5490c55395e0218333071d395627485a29ca70fac2184e518cca00a232ec65d0d51393e2a585a28ed315cc2d447438e86144232ac6550ed139360c3852e8e231dd43884e4b86f20ddc00b44df895e137a724c2f10c75391e179863a9c8b12d425c81588e7b197439e85108e7f14440e8873f0ed61ad238cc6e50e421ac232cc6590e311c4e3b587129c870dd41b980169bf337e43894e418026036a71fc03d0652024c00b47799c6e1de271ec4b70972005a371c7510dc538ee29c83c506d2010c1c64e3987d211142184e378ec21cca6f5cdeb0a2138d61a284de9c67144438b87510e8537de308817905d203546fb86369c63082413d4e2f88620e34716c7110eea1b7a715c7110eea1d9a35bc7510d6d19963a486649c53048c0a1469784be09da044c7650d2d021e04480870ba5389e10682909c4b082c1344e238bce02b2710c4110ba5387e09181409c3b179c1204325864a0dc41a54e1b8c3206042974d6182c6059c6b04e1985ea15f417c40a5810a029270bc41b0ba536462c685911b21385630b85d29c27179c122469f8eca1a7a708c12302b5383e0ec815c9c1b183436386cf0cba19643b38719086610d42d885050c45382e14085bd086d382609b82bd0cad381e30a854f0bd218aa702ce010c461d9c701c65d0d8e1d5413d850d0b7d380628085070b7e09ec6ffc7590ec21b2a6fec08301551b2636486368caf117c19985dd008612b426487270cae37ce35686e11be6143c1c74dfb8eea1b1a6fcc6550eed37ce2a28df29bef1b2413f4def895a177c29f8dee9beb083412246d98966133a32dc65b0db11b263bb876b0d9137ce021819e9be3081413d4def826e13226f6c6710ec61bba6f5c76b0e7d37a610482809bcf084c10c815a9bcb18441f484470861378e15b8043021d) (q (ReplayFast.packedGroup 6 0x11a43144e2f8dda1c5a713c5550c55382e1f5844b1c130dac2184e058bc61812700c3e91bd30db42184cf787fa2fd637d871497bf0dac21a4b4d8666130a58bc53b0c451bae375870308192c460ba872694ab0c841a7472f86d61cba3bac6131ccd1dae3088e2e8ec71834702476183ee33da3afc4b317e91d761b58e0a8a07140c700475b8bea396a32bc5450cad137625784dc8eab185c58b47518c2e391a3a4c0fd17bd075e30c81d68e8f03ec58847458c262d32335c0230cd51d0e2578a548e771844729472f8c2238e213fc61304fd130e25684c2813f006c04f44db895e136a09cc01d02710cd600f833480930064024404580320112023c019008d02d601180b48167008c05940b1804602c2051c01b0145015e010805680b7008402d40598042016202ec02100b90536012814c829f00940a740a180360282392c6131bd11aae3b586aa8e431dac392469d8eea1a72333c7750ccd1bd63ba872e8d4f1d2435346778e9219da36dc7490de919463af86508d4b1d7c35246878ebe1a1a360c6db0d811ace36d86b28d271b6c34946ff8e421bfa372c7210dc91a4639086908e4f1d443a141218ec2048235dc7610d751bee3b086fa8dbb1d8439346d38da61b7239cc6d30e751c3e369870e8def1b4c37b471d8e3a1ce2327c7630c9d1a863b186a08b7f1d742df47418eb616fa34ec7550b7d14463a385108d371d1428846698e821442090c69d0241199e34d8120805319a401446618cce00a232fc6610051194e32f80288013194c00446518ca200226ffc3330a7a17741c78041038604bc264427b8c2609ea13ec61304f90a0630982808c47183431146378c1e18da21ac611086910e630884388863184421844338c2210ca21bc611086d131625684c4898f12b426344c9895a13226fbc5451c111a0e30b8682975f152c5d744798c2a11e26f8c6151cb137b630c8e268c77185c31d42998c320a62316c6150c5904b625c812c865712dc19544e7896a139a268c4b309a1134e25984d289cb12d427244e3896a138a148c61905210a4e30c8292852b186414a42978c320a5a26ac4b309a918c630a86308c5f1854317462b8c2a18aa314c6150c5129263068a48899f151c267464f8c9e00226d3c49d085d365e1a784b7064e174a683cc31195e03b46834d778ba602546bb418d8a4e06340c585d31b2b0fb41f780169aef149c6bb47658192007c3b24d778a4a00fc71e4d559aaa35dc18c8d6a9aab0c6c18e8da68027004c005837a86530ca41bd800b07e12c361398b0d026e365c26c8d9489bb158426e4cf782fa01ac03881e51c2206fa647c5c30c05321e0c382ed03cd292630886131491300e2f284fd0c05300629f813703352fd625c852717e3050c0df4bed895a12bc56a4be3863635ca5e1cc7319ee03e46c24a6797862134533844914e52f7e07280f9188d2f5e13b860497a3314c66981071b092f366478c1101da321a5e5c45f06662ef25e1cbc308be113454c4bc390b611144334bbd99f635540768c789767253408b8812975f15c41ea85a8973b15c41ed85a88d8f12bc2b285f70296137232ec65d0d8d19c625a867097171af4357c7510d5d2dee361876c96ef0db46f24b7381da2d2a5b6c5e71be92da66948ccd01da31325b2c1791c612d360bc8df08ce313ec33841a5834a14ba59cc57107b216a258cc4fb0ada169258bc2ef0d051bb63a886ec96272c4462880ed1a592c4607280f918791d961fc8764961b04dc5864ae3826e2b8a586c53f095a177c158820304e61314585c2270e531ca43a886bc95fb05dc14f8e3095ef183c2b0863695c7177c256853f03de05d415884c50336294e39387610d592696101827304a925f629185a892d71adc36647339bfe16fa0eec9a50051075e0eb81dd05311bbe2b883d90b451a0e2b7863a8ce315b427244cf8966133a31ec7330ec21baa267c5e509fa133a28fc7510e5111e64b586831ce6147c31e85a908f201cc30b86190c7e19243388a5316d919c60398b770c2e18642c0830316ca18045bd836100d22c2c1e886ef0ec619c447c802105b601724b5ce730c7a147c2d4897d063625aa52ac56109b525f634185c10a3e18f42d4897d08f212ec3038649062a0c240348a548cc71d7c331802894ab185c30c81fd15ee2b8c5f68a5517bd2bde0fe86170c322c445898a55859e09d452a4ae380de16040108ae317e22bdc1b0802b07a237b402c4ae383fa185c30c858114aa09d412e8147059e2e745f18b8b02c20d84066801d14f30f4452bce75005125ae30c860103fa0c541698bc28e0f1c9c3b0876c8d07147c31e85a90d0601cc5bb86170c32294c383470b83b20562383c30917d91a0e739863d0a3e16a438583af09f60d441a6800f00261a0c30b861914a618640fe8315061225aa341c5c10d061054303468388121864300807316f6122c1b0841f1672008c06184290e0e1d8c34180b3010203845a6470b8e16295a4f5c7630d051c2e739851f0c7a16a44be85c114f227ac30380730b02102403780690e1618f428f85a900e62ddc18a830917be39b45f6470b89760d541d88b1916162b8c24580cd08521c2c3af86f307a60df41c08341162d27ae300807313d62f3418d8b7693d701cc1d889eb00d22c2a4f5c069063627aa53cce730c7a147c2d48a790c0201cc5e5831b16e5) (ReplayFast.packedGroup 6 0x2dba5a2c02700462d127c8c5cd096a12dc2108f8f876e0d327c0c1171021301e6038f809f1b0a0428784369f0f12cc25c81429f0b2fd42004f7b9f1a2dba7bccb6f07f22de27adcb1f091e2cc2332c3eb08650cee7bc866505920b2c25984b90b86155c7bd8f5b1e0a050c3018f7d06763e0c7c38f891f163e147c6c49117ed3e2e2488c0a9f0b12cc7c24f8989222e3a7c3c4b317022d745b78f858c9612fc4394f83896612dc19e433b9efa3d6c78281171702192c19d4f7d80e201dc3af433b815a3d6c58f84b30972050c5ae8f7f1efa2dc45ba851d0a4a12cc25b806500a22c241df833b07622dbc25f8a8c9f032dd42458b789e0b12cc25a84fe8e3b192c78246618e3a19827bfc4b5096e10541a74f7d95d203b406e8b4a980f123c2488c069ef714740fe85a90ebe0e742344f798b86155c3144f77972a2cd41118bd29eeb088c5c94f65896612d45518aab09d62a9a332cf650cc93dbe7b38b0301f22cca7b3c0fd02022b927b2c2cb0aae3d947b78f6703620b745d8831d1eb62daa7b9cc0b0b222efa7b3cf6f1eca0b2c2ab875f03fa3d9c320886c9ee3052c5cf4f6785ba3d9a7b7c2cb0a4e12cc25a84b90b86155c7b78f71028606fc0fc84ff1ee53dbe31982c905f606c42ab863305920b2c08d82f91ede3da27b9c6051ede2f5a7b8c63305920bea7b7c4b3097209740a181f70a3a149c0df8f6d80ca07927b5cb6316ba088c58f4f699ed22d8c18c8b609ed30c6c18e8baa9ecf3d6c5b5831d176206c457a80e701f22d4c0528b2a9ecb0b244784f6383f21692332c2c911e2202c3328f6181aa24ea7afc0851ebb00cc71e4f5b80e601b43af46658cca253a7acc5c30c51199608d82c90596147431d82d701ba19945a54f578e36397c13e4665853612cc18d831d128e231c5a785df040a3bd40d886cb15ce1aec07c8228882717b420944258cca10927aac5130a36079a7a9c32106793d460ab84e69e9f01bc74fc077074d167e03a8e9e8b33167c2cc852e9e9b0fac21c4f4b963201dc7a34f498bc63b827a3c56d09f6168a765c5491d530b1c76545ad9c16112c75445ab8b5a144c2d54f458a960f742d1475b895e1d6a6f8c5e31be13d0e2c583b29e831c443974f3f83ea066a79ec21305213cee1c383c10b453ce639e86a88e831c9c3a04f378a3e1c5a79ac4c3070e3cce372872a9e6309c421186069e5f185c796c20b0ba53cae0bb827a9e53048c0ab4eb5814e37d2753c4eb0985389613a8e248827154c75342658c323ad2046c08d017202dc20982651e4d0236046808f1e4f17ec2e94f25839e0532791c08f011a174a78cc3710afe3c62790c3f900fa028a78fc5130a420e9a1d6c4e709fd0e961d6851907490e861d083970a5d1b4e10c818b052d166e28d852d075116562cd85950a5d19be17182db05be288219ac3350da619ba78ec0b1000a053278dc5130a420ea278cc5591d7d3c5e105826681c3155c2f5863081230244019828b01c13c5604885d29e2717942684f11810a029a12dc25b0ba53c3e266833c9e1b00ec06d4d79978e19ca02dc02b00b535b66bc83191ad93c2e2e7826a949f080c1398226891b0d842468a7892f725ec15c8a4e9e1300c402c4cdf8036007c00e8cde89eb198438e84f48583176c16041af835e050240cc29d05620acc40c4f0785720a8c15a896e9e0b190c43f4ed58c323b52781c0870155081e02181128263081c098822a9de7084c7794f018066036a77fc5eb058e0834315851b052d3bf62f0827304063bee04e82289d47080c7514ef9842609a2563c643158d3bde2b385f10c6d3aae2ec8eaa85870b0c72dc5d91cb53b6610982ef1db23b6a75dc53d1d753bd6102829d04f93bce176818705313bc61b5838e9ddf02742024eed8e221a32775c5551dbd3ba62e98ee781260fc61f8800f01b53b962f186029dc706341484ee18aae0b243154edf8bc618aa75cc63f1d713b7606e8d2e9d9b09d47664edb85de18ea76cc52305313b5e2ab862a9dab084c2e94ed389160e1a742c4231d093b162f38ec49da304dc2ef84c49d9f0aa43a24ecd84163872765c5eb0c551d462be87509d93178c3034ec7842a0562762c2750c0d3b0e1058275047d05f60be81c09d8305f40f34ebf82fa14ba75ec3e908653aee19984c8827b04f41224eb98c922b4275bc2710c0d3ad6106818d1bd93ace1b6856b07693ac614585d29d5f063414b4ead8bda1b62285c50b08610afe2ed8543057d3aae2a086229d5315047154ea7827a1342752c14b03a10afe15f86229d4712bc2fb8758962315ac58845bf895e17dc2df4a9387d60fa45494ea1841209f274fc06d074d3a761b8847a9d37144c31d4e998afa18ea74bc20d04813a5614380dc836f06dc2974e938aa20cf2748c20505013a3e14f8e8d82ee09fa745c57f0a5d3a2610685d294af0a5c0c382fc879f295c1e74e87830237b2742c4e90c053a0e093813e8583027416084050c4639fe37f87709cfb01ac0f34e758dc61bf2739c4651ca539b62a785e90c5116fe32c85be9cb3153c72c4cf7866633da734c2c705e907a627f8602830b079c0f4818502b5399e0c3829080c700e40314b4d8a7a2d3267bc44519ee1cba3bbc7770e261cba715ce2b0c45396e2a186229cb317a436c4e538aaa18a221fc43f06d61cea723c43f1c1138e637f872a9c63))) (q (ReplayFast.packedGroup 6 0x4084140505b81aa10da82cc50d0b7609ea3b1c3e70ec502be057814904dd415e14c8295041a0b52801c447200541560768c5aa0a70ccc7ea50519f322fba827c9a309d6269a826c56b0e4d1d8e2fc87628d4f0354813414d829a1a9c344504b912e07bc459502787d2409a2f6c5ed1d1141260678ef28de31bc41e6410d819e0432044c02d01ce0222823c01b003e1012822c11104561aec347502b895e40aa180c30102191afe37f86bea08738e426447338c26082457e85f90e65160e19985dd095a0dac22285370a3e1b8c3938b4d0b060e1a761c5e71d85410606a82db02f209fa81fc3f91b250c161508177203e0a840218e8f060a043a81ecf33206d40ee15082db02f2035481890398da209fa81bc4451de140d6388900ea067085c00b503181aa403a0aac15504d53e363888dfb1f1940be8078eed02213f867f0900ea05b03544a2502b8bea1d62814c57509c9403e222900ea04f0db421b5025838a038a811c8f7053e226209ec5ed027940862dd8726a0171114805501f808615140ce501d99e631c407c8d7ea03704140838d7ea033257c0f988b4a02f0acc46750158302083416282969d0f0b14743443986da10e2809c2b7113140464ad88e3029622d26a2cce91a8a03b4637500b8bba0ccc805900f87d240326ffc51f0dc637fa806c36b086d402e79b84c8a003144c29083a29c830adc32b4bd1856e0acc4ba486fa002402c07e8bd085db0bb44374a5786723ff2269c00f1c81134652b82928643134426983210aa20ce25e8d00b01e234a25e1cbc317a203f40808c26a01732ec0758ccca00335cc67480e51a89277e4ef9001135140262758ade93bf07d40f789dea00f071406d500588be112453a500387d210da800c1f312d9086610c8feb05313ffe47182df11693ff609f84d48a230dac28887271cbe1c5c3ae4ffb9fd637d27fcc03300a537d67fc8085028237d27fcc1411d693fde2a685a88d8b09540e886b70d8902e604180b89feb07b42d544c58a76175c2624ff382a604b27f8cfeb0da53fbe15881ef02ea30027f6c2b30562207279ecedb0a463cf279fc13702ee3cfa7f5c00d0022036a7ddc1f102ea3ce40ce47738d661dca795c205054a3caa7dbc4af1f753abe30c8eae9dc7186477144278192109a246c0cd0919063630c818c8ed70dac3b549db8c323eda040c08113b53f2e0b28fca837b14540de4cf78bba33da3afc5150ebd3d461048fea9e4315d47a841a1818e06825a3c0cd168d3ae60618f208963191c75c412189620482333c4b10ccd29961ba8a649efb14547be4f1784ea3c5a3adc5630eb50b0e23082c289bb17bc26e466b817a19aa3a1c5ef0e8511e628b84789fd705dc173827a9e7b0bbc79e4fdf84223f7a0bec1f902f93fa60d68fc29fcf13f42094fc79f8e138a7f2c4fd0b453f8e32c84349fc31b44140423b815a08ec04343b7876e0d42756c0230186198a433c13f1d5a050242fc57f077d114e220885f10a6114c433403b807a00ec2974fdf841e005a7eec57106e2152c2974fdb8a820dac22583869d1318647444fd98a1e142437687350766162c26d4fd7841e08447254fd586d20e1a7e9c5e31ce53f462e286069d4f11cc23a89109d273a4c1d4486f8426399a42dc5331d4d1106437843d0886110442d4a9590be2a542308ab894cb013c0c1803e88c7118c2308a64953f1714301486f953e21bc2238854953f113c2248a9e9f9f00ac0234fcb839e3f2a740c35f1ca102260448046806300c4740470d9ca21c342144427884e02827e6c49902353f2e26c814e9e2b127408d4681882a369a0e2c0931e2906ee0dd851b0389109e340870f084d3f262fe85d29f8b03b47e24fc786420ce27e2c02d008d276e05f89db01653f0e27e85470b493f0679180b89f7f095c2e94fb78bce083471043359f6e029a043c087014d001e0038001070a0cd40234fbd84ae08bc13b4fbb8eae1cc426f4fb981523ede7118086846308c40a14037846e029201ac035006e14ba7d4c4171cc53a061d8805894c7006c7d4497f8a9a3a023a2c29d05b61d12070c2cb01c10cfe191833e88af1b2422b452b8a8e1bba22bc52b12fe114c22b8a628d931b242954a6794ce3ed67d98fb508c211744224fb59f66214c2318a629f67113c223844b1085068603f8223013d06660cc85070341023e20e808f01711d1e3a38c1b01d230927d7c5eb0bd2050a19dc5570b860cec3154fa79f4e03fc0748ae6837b149c25984b91f5e01bc0a181bc86231c84398430d861a2eb418b8bc0861b0c341888baa9f6300e471e4faf8a4e3eba593c2751f0d087e10f8b87178208945934faf9f0e070a7d6c0bd00fa02c27d1cfa317fa0d6c6054fab819a03145984fa99ca219fc0504fa796a2039c5794fa5805a0112594c083014d087e7d28b29043e2c827d2c22104462e227d1c36306be2fda7d0c4d917b53e7e7cf80fb01d22c727cfcb2901ca2d425abcb5715e603e45944b5781f62d5a7cdc2391f0d2d5e07f8ae486773e6c19d85c30aae2a3624a8628950b2dd40728b5694bf2a3452f833315093e6e16585c30aae3e6c3014f9d8b4213fa3b2c07f0ec93e6e28e84b3096a3df474084fe968f02fc0628b471bfa2cc2252c4a50c513e6659583f917d11a4613e810d0d221b3a7cbc5c30c09022604481189f2b37ec35c4f93897e) (q (ReplayFast.packedGroup 6 0x12cc25a904f159a2b3c275864720ba0cec13a8b2721aa283409b8b94a09f192c4b04b63896a12dc1a6430d896612d4827430b861a2d9c5b1830b16c1438e25984b9035a0502870c4a3023526a609b89a8a1bf12cc25a84ff1f2d43762e18606a1b72e4c25f8bfa9f63022c7d84d998c8e21fa110c2210446366286cc1171029435e25984b71702180419e8f78a1ab192c4cf4d939b2612442478dde9b27364c2458d8e9c6710b47724c878c8e2aaa132c5e704c91ad62b98c868b4f12bc2b18e3288a7169c220845308aa2a62355c6ab0d6942fe56c864b15994176569864b15c10a4e82e82929e3b115478e498d88862632842c23704ed3a3681985d29ca7178c72944e389f6138a190c5e509f20c826f2c083016d18c62ab863088a311446f24acb85563a3239dc36d0e762b2c71a4dcd9b9233cc1fc8dcca0df1d1432e8fee83a315940e84eed8bc242fa67dc09d19f538be1b6907d1c5e0ed2767c5090c6d10e61f584389d2308142ed8e5c9c6b17d471a41538aea054c27342558bee095257bc5ef15ed2d9615380d51d2114162569084872303542248ebc87130e44282838892d714f42eb844b0c4507461728b65029625ac0e84eb5840a3b3c15485db1d6910d61b5844d086a3bb46f14f43832a2ba271ac5631c69393e021813718c137ae2f0809d045504f61629015041a3c4409e4dc78ad20b8c31b4da18ac60d1425786691bd638dc3748f430eb533c685688410576296a272c1f511050c862ba906f06421392588ccf107f6371a2e0c56f1c9d169e22d84528ad712b458841a78a7a2d342288da082fb15340be418f8c2615aa094c54b0b8617041ea8fdd1fe6169c0948035034e063a719c36d1c653f5602190c09e67147c5a64b118a7e2c426d0cf331fa932966d68ca5039636820c9c50f032502be057840ea09b05e4826472796ee111c715466187d20ccc222840486c70dac22283e90a7a0ccc30784ad21921cbc67b87170e2a147c37187270df62d341c38561080a05ac1b180c90cc140f6199903d1d75434e275875aa1a311745a687070c4516762ce852e89bf009c01284dea19f13f42d550cd826e43220c9c193071d432e2b789a09da71cbc38b86e306d60ccc29e8ed319ed198633084f2a1931cbc79b8eba9343151c4d040e38072038a3b5c44d0a8a010c3b54f859e821b7a78ed071013a0fa47c241d38252074c0ab46878d0e1a9478e50c78056015a791cf23016d43162a490c38bc618a2054c0531ff201bc036800b015221ba860cb4d066640f26f9c0430a8a37ca85fc2b31df53a2e1b883d50745061e0c38e8aa0fb0fac6f44ef1889a3bc25efc44d17bd41ee150829f104d3ca62a58f28a0c70dac3934e4d8c32393280dc2b720c53a9e753907a843303e480d418b8316086283bc54720f917b625985ec9d77177475d44df8bde137a7f9c54b20ed3afe30a8ebe969b17745a64ed1842a3fca118c53f1da1049e0938230961714fc7688137161542f62a585a49bcb14f47ea450b92ae37dc4684255841209545b2450187d2111c28586230a0214143ac87151bc942ee1ee90b987520e9485bc37306793ca61ee85a88a1b1c5438d87591cbe143414045eb8bd6394a190cf29064142d62f58e72a1670fa41f38ab2a1630b944594fd586660f0c7ea4e5989d23962857c17904f542b615082a311013a861508ea0906f0a8414e88369ec715342b98f62a15715cc2d250a98ae20efa83ec56d20f93ad675a86caa13b185484e47778eee18da6fccdf9211d420e03590829d8315fc7604ea181aa3a82853c1f90a922ce2852c0d5201b113480646a788921a9a851c3dd0b550cde2a88e43002e0cdc1d150a1857a05d40f8901ea13f05e472e509d8afe3afa114c09d054e08a272ec27b1cba188a75ac6bb044d09161068245010a3ad21a3c34706551b0e06a843284ab052c36586c304a913de2a485e909ed142e3b687670eb21c4428542af88c20abc3b1456b82f215aa84dc2c71bda146c7545021855605dc29c9020a133387c1354729826e3b44394822a9f2b08140bb813705023e541154ff580860ccc29f851f0dc61abc5a68391203e13a41e08ff4a12f10045facbf5086142562f5862ca12737ec3915091878216aa847c5670c6d38ce71990268ad715ac1b4873ca09b0db4826508d8c7615ec23d508b8a460702844c54d037d421e2a681c089bf158426f50858a661c9a841ce2903c940ce10a9032a10317ac2ab82cb0c553fee038806f0b513f1e2a486289e7708cc2e94ea582ea07bc7524e318b7a1012505c7150e5d275e1638eff0bd6381c7708ffa89ef15b427b473f895e15940a5873e8db30ccc50544f789ee3f1c36c499d8bd638c24cdc53d06660dac2b785490e5e1c5c28f86e3169a13a479d496992d2266c0f789d692f726744bd4df99bf237a2726c5731c9901260158048933b0a8c14f899ca0ff15547545079a0f209fa82ed05d053141f627b85a6a0f7245423b8930a0f31b4475e507787aa0dc41d3496983ea07cc4b450258076409283ac105186d41ce359871a9ccf0bc47335071887a3802837c57509c53afe2ab833b1d7d41b62f4854f09a933de1f48cf6a0d70b6c45b5069870231c2833c4af0ac60db439350658ae60bf2831c17503de407a830c03500a5417e22e844714e91d8e10485d90ec541760c082d4a043) (ReplayFast.packedGroup 6 0x2b640368b239f262e02253c31d0c8e16442c6905d1816129c5c04aed84ce170c14d85cf04ee1454315852719e2091414b429185223c12553cad915c22a04246c5dd091928a66438aac936f439c5dc49a9874e11b21e9cad91352285a148c3d31376160430084b504ce12e40ad829117522e9c0398b5f136e421418a8b9a936f12cc25b8b23067a2e8c1fc8e7b070201bc576466f87022bb2148c4b504ce12e40ad866f139a0a441e9860109d2099c25984b700e60cf451489d085230f4c4dd82670a3a149c2e785150b8642140fd897f0c560bf44db896d13c20a4415c89bd05b22f52337c3d304ce149c2e781c700e62a9c84282fd052219bc5b5831517a92a9e1e9860100e612d413381c709d212cc25b833d154e28a65148b46954f2a9c0a58a2a968f435c58f4a29861228a417e8bee94530bf47cc43d387a6147428a83e10b5127f618e8b6e87a712d413384b902b60f4c78289cd8a3a149c28a81fb1cd526ee25984b51f39265e5b0848f17710f4e1e9826705f90f4e25a82670972056c1e98acf13b228d416f8f7087a7180425a826709d212cc28a83d3132e301c27f85a1137628dc5158b9d07be28a40d38a2493770b7c5d8831d16d5265e28e84b30a2a12d47bb84fe931712c482e43d38c0227441e98c070d6b12cc25a84ff00e643e21e9c4b313ba13a428a84b500ee13fc5ce83df139a069c4e2430d8462424c7954267897212cc133833b061a170c0a085150a3a14942e786b507a63c2c302860708323e0c2d08f4f00de01a40fd83bf21d6099c7c185c30c0e106425c84b3067605044ab85c30c0a13a430384b3096a262c4dd8a1313f227f457d8345140e10b450181a71ecd262e2e1860509d2181c4c3898b132e10b44c981a7133d26ee57181371d6a27121e9c6b5061a145428e8e6f0d6a09d4056830d1f061684037860109d201cc2928515074e0c341338c0704ea12e4259833b0282186c2c0864d0efe1e0450f86db07a626ec86b8b7515d243dc5b743d395ca2cc45968b2f07020d841e949bb968e12cc7ad8f7d01f22c041fc89ba9efb21dc42e8333109d3d6e2598af9171a03e482788388d6b0c3413385150a3a16a42e18629092e0c3413385150a3a169427485a909660cec2e1862b00e201d40358f6904ea0b3435a8f67015a3d6a7b3c99f159a283457189d89eb70c3413385150a3a16947b4860109d212e4259833b02823d6c86c90d71ed6264a5b9cb73163b03e40738b1c932f12d44d38987132e262c1a28afa9e0f12cc25c81409d6b2e3c575838117193a4657c838317ed27b615a82a313d92fc629385cf1ebe0a5c678426784ce0c3428e85151ff526ae5798bd907022f724c0c2a305722602246c53b21a1099e5f8826721de0c34593827504e214742938515091a3a440df82cf13563c1c5d685a9063a01d45b34e91896601cc0fd81fd059e25b44d189ab12ea260416d81790a763c1c7488eb515e62d9c080904e891b16042e785c9096a170c0c882cf1efa0ae45f38b8915e6180400e819517c22eb4324807300d201dc0fd8b67161e2f7472280cd00420d845cd81610e1a123420483b11b2e2f6a5f8c26721de2fc47b3827521f6099c1868b2721fa07f444d50fd8a4e14540df889aa1f7064429385cf09660b5414b80a516ae21dc3fc8ae310713d9e18685270a2a0bb47b3889b03f20b147c381be9ecf06447b382eca1ef0e0453450f580d616a25f8c267061a12cc25c8bf10322050413a82d521ea2ba45b3819716b943d628e85151eef01cc5d54f6b95d22d840ca8b5c97e33dac14d8bf09ed73dac13385270a2a209c59381c29ed7099c293851517e20a6c15d82b3135628640e181c1047201cc58f810515d12fc687d85270966145425c8b671ece0b145f881fd06193d9e133827505a9099e87d82671ed13d0e18b8f4316b9099e87d90f51e16099c2e185cf047e37f410f883914320aec87b8b6684cf3c2c87d90f521de0c3414d90fd0362099c1628dfd1ece23425b9cb73163d3d9e29284b30a2a12dc7b58f770b423d9c44090ff109e0cf41d350ff896621dc29d85db21a221727b3c525096614547b3896312ae176c29d86230ede147c261832d074e2434868892c84cf0c3487e90f504cd43f678590f50b9e170c87582d49efb12cc4d58a1914b60a7c7be8b88a1f701cc186851d0a2a2eae03a85a895e32eac5c3819515e143e628e85150b5143de18d8bc0a1eb43d4186851d096612e44bf8140a1eb01d418685c30c0a16847b450f3970a12fc5da50f1896612e40fe8140883312d425b8419069d2e0e5c184bf174543ae594824284cf173c0fc81b11c8a43ac13350ef89d20c34876c51d0a2a39c2785c5cf096a12e4134870b1e153e4e7c98b5ca1d7149c28a81bf03f20bea804d00915b5413e413813710ed3df656d813713553dd65998f75179d21ee25984b510f613ac43b430d9e0a0c3257dcbff17e60e0457d4a8d8c8e2b6a186d04f21be258425985150b8609d45938647191e0c345468ada861b3e0c2928515061a2e545fe8f7d03ea04dc5df8a031e9e0ccc4fc4f7d9f062ff429285151eca2ab44d583331efa43ac5414f6586763f4c4c98333130d0c3625a84eb1eca284c56f833b1fa60c3453f8df710f543ae7a78f72a1d308141548226a1cf2c941fc8bb4a1cb302c5db81f50619413e78290df12c2)))) (q (q (ReplayFast.packedGroup 6 0x31432f86a386c23e8c3008bf889b3147431d41659746009439b801b00ee2fdc0b28bf901920d8420c865e82cb2fdc7bf860117e62ff47d184d902ca162c279468180da2be208ecba312ba097c5f482470d46047406280c916de2fe43408bf3134e18045fe49a79f9625e60338b14823b006c08e441982c2058c5c68bb521c6106208ec4b3096a04740b0816302ca2e345da8bfd21e213fa08ec25f17d2091c01286a30cbe0bdc5fe8b270c022e345fc811d06c23c945fb806b16292576123868512b925b625a84b902b60984123895d9f5a2d0a260c02502ca197a252c02500462e8c1308b4288332f6418a83d380e62dba18bc07306362dba17bc4c106b2099e20c8bf28483173c2e190e304823e1a11cd0e31e0e2f640c880ff008907ae6cb8bf283c70c5c5b741d784ce12c417b82d70a3a149c0f188b703d6075c1e982390b9e1ccc468829904e63ec459f82511731078e1e982df05ed075e1e982f705be22dc17b82d704ce147429384b503ae38440f184a51e0d075e17b82d704ce147429381d712da12960fc89b083af099c25882390b9e170c121823f094a0bdc16b851d0a4e078c0f5808503ad12961e982f7094a1cce16c88f8894b0cec17b82d7096612e484d814511a20f4c11c8a8d12ba226a0ebc1d705a50f4e13388e485ef08e428e851505ee12947b489bd17563c1217bc26705ee14542e1829b0c560f4c51d44a585ee099c2528a3b04ce0bdc3998a35137a3c142d084b3146e3e0c0398f7b10f628941998a2a90f73e0c4c047338b8626f4274826709660bdc51b833b12f214fc7398a33144a28ac7ea883c894b08e42e1860504ce12cc17b8a370bae14ec2928515096e13a4515833d1e9e434451243d3857620f217bc3d305ee26c413384b10e660a6c43d84b3096e0cf44c084a5139a27724c0c5250a2a3d3a252c5c30472181427484a513c2271424689d0894b099c50b42f784ce0bdc4c082f90e660bdc4d388d10a4e147411c8267096612e4162889b094a12c40a08aa6894b08e413385cf096612e42e184b10282284c1218de50949284e293851d04ce12c40f28065096612e40a080671e8512962528b96937b08e47cb49a7896a099c25c85270a3a0bdc4d3821b07a61ccc16a821b0a4e14547c38065037d26c611c90de934f056c0f24085897212dc01c8085002d268e816881493031474293896d8962078a251c1771cb90bde25984b905ee050443d82f704ce128c18c82fd176112961278b3c894725b411c8af100da3da217bc2f710f6099c3998239058a26c413982fd17890bde133823905ee2f1418c8bb087a729ac251873307a60b1c13384b1139a0bdc50c44a38e660f4c11c8bc5058e26021e9c33b10f608e425984b9028a26f45c38a1314b62b3c4d183d30a3a14542e18f690b52129408d43d3867612cc11c84b9028a2e1c28a85c307a618a47b48607094643524d1c33b0966268c25a89a7047212e40a28b8703f628a41e94acf89660cec11c84b9028a284c4ae8a8c954f3db45784a8d8966255a535cf050472381252dc9dd026e25b2509c9bd10f626c41338a13142f12c44e64a13896608e450784b51426285c514c4eb1e0a2f4a50cc31906362ec40398b6a937b09cc468482981f22baa399c82904722f041398267047223442e78bc1096a170c11f82411c221cca4c0c26705f120a6414898106762f4441c82b1104d26064c08a19056622024c0c2bb056a20e2414c2390b9e170c120887b0a4e20a414b8a290c360a8c4c08bf1137a05f43238a589453173c293887b10520a5c2e18239047e29ac52d833b1e0d20a64148a2894d741ec19d90ac945308e42e785c3047e3c1c19d8962905308e42e785c304823d7c15d82b91052209c0be8d988e673794399495d84e604dc5c3487b896a12e413381c702be21ec17e8b9e90f712d40a5895c8e672d041278b9a84733e0c11c471d96e22d7c26c8b8089830d7c1b28bf8896312d425c815a87e7102c3864291869a2fca11cc29121da0a4413385cf0b9212cc25a84b90b860fcc7088f87046a08e40a0833b1316323c2168a291b2e12c45fe8b3507f6125460744b1896a13042588fa11735130656e864715bd12c626084b105762b82258c6470961130643d887e896312cc25a900889573de458f44a7846e02b21f9c2910a4a12cc28a8aed094e12ac25884c107e6186c6438f4f154d13062598ad9096a2b7413384b902b614942e785c90a2a170c5c184d9191e10b403b806f1e9e365c57d8a80896312ac56884b315b2129c14880730e3a045c59144ab894e0a4429284b30a2a12d425586470c9642fc82e8acf067613ac86a806f1e9e2c1c438804314f512ae2e785c3094e0a4464785c9096a10b46cb82670972056c259864707e6162c03b8ba7171e2ffc5fb84d9097e2b5a1f9c291191e099c2e184a717ae2bb45ca8be700de08dc59a849b160e2ff4647842d04ce149425584b30a2a0e9c6058381144a2a0c53e8a6914d63aa47b284c107e61ccc51f44a78522170c3018a8d05222d1c18e84b3094e2b645918bb915c212742584bb98a2a170c8708628894f14542e185910c96129c0fa90e50c5212844cf4b47896614542e18bbf21e62b6485f86470b16323c56d8bb7094218a2546c29109660cec6478b47177e43cc5468ad8968f0cec2938515037e0a44259831d094e) (q (ReplayFast.packedGroup 6 0x147c3578def033e0d7c0838006844714fc3f3816d057e13a41528177026e1af428f86af1bde066c0cf81ed0b1a0e145558a6907be16aa050caad0fce05b415f82a5040a04dc2ef87e521d208ac0b880c700fe03c4050867f04461b3428f8e811bdd088e1818f2a82db0a940bb8205026e177c29f876f0eda1d9c28f86af0d7637ec6f7819b033e43a4115828106be05b407680c70445062612f86970bce3c8a030c18900c200fa1ffc4070b620ffa4d8c54709fa3c4a385cea10da24032135c2690e1609aa4d3cdd318e60e046e7499b8bb2111c71590029333176c154909e930314b41d3497989d2164a4b6c67109f61a0c12e8604800f001c531495d85ea1a0a12ac2d904a920a607c80e518711cf63148557059907460bc81d088a3114471690708e6f052c71a46f1892a1cbc301871709d23cca34cc5dd0d31144630885108d4715242b785a48d3311144cd43bd8a7e0ef234ac33319f51a2e1c18db289c715b427146818406129233dc4470bb21504715872e8cf30ccc22e82bf0e0e37ba339c31b045913862a28e5686c717741b144c189f6180a10ec21d080912c619981371b3512962568ba08947336462c80ed1a69114e151883688673d5c219444199b6415469b44259b1640fc66d4419857a03547ca43d3984a33440738cbe8063150c251402b805600c486343bd895a1cf43548c0086b30ccc6f743179f9e0ec437842ff89c213fa17bc45308822a52148c6011ed105361fa88fc816305340584267966203e4580426195fe03e4597424196ae438c4148b208473039c04040b3816602145a2422380fe298a0f5c3df1e09078e28e8527096a12e40ac815b04ba01dc73e416596b203945994119981a03f459840b588161092059c027004a2e9204bc58b1ee5021613084b080f718fc544405b963e2df40838ae8800b3e0c00240598762102c52e40319af20112002c1e3000a2c5402c809717f6016c241849d09363dfc5b78bf717e603ac1aa8031076219e450886f70d2a0f4408c858b01962ff43008bc8800b016404b8bfb00b6120c0028b2d010a2d5403d80b5168612745b780bf00ca2be4748808880f7016424d805a80b32fe40028b2d16522d0c0f58059044601ec0b280b280b3102420580588167030c02d848301661a2c3878428844700140538b2c83d7025c28a852507462fec2e1862914cd025e02d809709322dba0f1cb55000a3c4459640b5800a2ca4596409780b6125404b8bc9000a2cb418a84a717b1025e2e18eb680b7025c0028b2d0a2a170c03a8b6f00b602d4315405b88d6016c2208bfa812f078c0f58005012e2cb20f5c51d0a2a170c0f18fc70b52260423441e380b6149428a846b17f60e8c3644083810638f20d0c3d508fd025e7828e0500bb14542e184a70c55016e02e8bfb08d614542e181a103c62dbc315833b012e0014596823700b5078e19d81a1103e01b457c84b3097201cc0a08bb5032a2e320d0c05d17f6078c0d08b6f03d611a20d0c11503422be40388f7a83c70cec4cc81e315f2010c53681eb16de068607f81a083d7149428a859e83c7078c0368b6e83c700145968f5f16aa03a40d0cbd9000a2cb405ac4a700b5017602e80b5152905a622c845b14e502d602e8452813f14547ac4097903e12cc43084b91062051409b8b8c80bb145421d8f5880b32fcc25a84b7069d001602c8bc9013e2ed40f18681012e0174002409f812e00140378af900bb03e4083805d16dd025e02c8bc9012e05b40b48bb504822e32002c005168601f40f580591792031c04b80b5013e088c11c8b8c816b01f40118bf700b22f24063801b096a12dc33d867f13d639441aa8bf3069e102405a8247049e12c45d1400583d62fdc02c8bc9018e006c13382910cfe0bdc58a80210cbe1a7c17f8b8d0446068404f8b5500f6001409c8f5d15f2065418b8bb485ff07ac5fb801b04ce01645e480c705ee2c54010865f178e0a4433f84b3097212dc7c3821b013e01ec000807f002e2d540198af9008a06440a042f7852219fc02c8bc9018e0bdc5c68fb116aa01fc04f821b1f0d0bde148867f00b22f240d08fb116a9076e0ed8e448523006c0f58bf704ce01645e480c71ca2008458a802717e612d425b83bd0699099e1b0835504ce2fe211cc24106322ed20f5c07516de016402dc31b1791016602d8bb500b227f208ec53d1e69016603a805880b701dc02cc059176a016c4fe405d9f9a2fea02dc05b00da2be408d810700b9016e02c8bb500b62f1c340811d008a00ac4bc411d896612e40c8819502822e3202cc05907a5017624c8bfa80b301a458a806f15f200ac02d805d1746009408e8bf7178e006c062823901f22e347e781610cc61a6433a80590786046202ec11d17ee01742588261168602f4252801b1ca21a244b6405d9c8a071c4b686890cee07ac5da81db162a01741d783b116c62fca0f5c4b104ba2fa42598167171a38a411a82ff17b1016e342896d00362e8c012805b168602f420c865f096a12dc08e81650c022ff41ac8f8f17e505962e785c9096a170c5fc83571f2207aa08ec6a317ed016e3398165023a2ed425a84b700d201dc0378b1517ee2be402d83af07620a4208ecba3023a006c39b8bfd05ee13040648bf9082e02ea39bc1ed1e0a43e403a89fc82cb2e8c012801b02ca2ed40b181cb162a019c0358b6f17ee) (ReplayFast.packedGroup 6 0x3d142b7838a871f007400f853b14d504f609e838b8c7e007400f87910fe60aec227853b0bae13241c4c707147504f623a8798822718fc1b68113027a1f9423987dc827b176422383e917ea2aaa089c01d0eb61cc4389872116ee13143f04111871e1f4429d85d7151a1cac37f86bf0f99006600c82bb07fd00661ff801909fa0e2a00cc44f0032007400d87e30bb204441c48aab0f961ebc380813d0d261b043dd867302250e2e865838b089e006400e801b0bb20e2455587010d261b04089831b0c7e08b43d884130f790ffe3c790cb07fd0e3e3238541071e1b8436e8a8d152a100c15c82b505761e3c3f087b71fce1ea2201c541071e1b8c3b786df0e220dac22586230b6210c21ffc63f0f210e2e31f87e4871317642238aab1cfe396a0d6c79f0f460e2c1ff8fd3003200740d685570a9e1e9c3d68a250f5506b63ca85e30c56430c21d8fd321023d243cd829b003a006c0d6878509d61e0a0d6c29b0032007400f81110f861ecc51285e10f922b4455585370dfa1f2c37189b109fa0e240d690908223006400d80d50b661a3c08843ff8716178c00c801d00361ea42ab90811e92430c31587b70f8a10ec14d82050f121f7c06a85b320890e2e1ff838b056e1e221c5c7d907fe195c20187e3003200740fa81990d5a1ac436e86e5098e0e2a201c3ff1fa639b421d840287170e2c3ed847515c1195e7e987cc87ff1f641ff8fd30cae1f4c0fa87870dce1f3a3c3cfd3056e1e1a373cfd30032007400f81990d5a1b7437d885b0fa2153c736843b15561e1c2f085b30f6a3aa43e146578032007400f85450cae111451290370dc21b9c37d86b3155617843c5829b0332067c0fa81770f960b1c3dd478b8032007470387f10f1a07d415b81988caf007432b8e070fda39043c546578032007414d87c10f723aec32b872d0d6606640fa878e8f731ee473687ec8f730a6c00e801f003610ec3c587c71be60b1c37d86bb0f721784718822a8f830a6c2a281910032007413c8177033e1aa46fd8afd059a3b143e047d987fe3f4c8628df108760a6c20190c508763f4c00e801f0fb21f3c1f48c030fa2177429f84c91c72411a3f4c2e11bf11f666f8829b003a1f643c5865718061fb23ecc5450032007c7c290368807006400e801f00361f343c487df0a8a3bc437386930d66044c18e819887ff10b41ff87dd08061f8c24a90c488073f4c3e685450032007400f81f508061f84703829b0f121f7c0cc87191de1100e26387230c821bd43f290d308ea1f621ffc42d0846007400f801b07fe177429f84c90e561bfc20183e707d21fa21ffcfd30fde10b4211801d003e006c3e887eb15be43146f8843b05360ffc3c686fb1be52b7e3f88adf15c319043f94adf9fa61f4423a87ed0fb60f1437547ef88463f4c00c801d003e006c7368e070876128414d83ff0dfa1b8c357819903da433c0fa8019003e1f4c3c787ef15bb15147784ad9893616aa56bc3e103fa16aa263c533098d2b4622f8019003e3bc473a8aaa90b7177442d4acf80e616aa1c5c019003e0da429b83c5071514ae27e852a8ef30bac3bc438f8032007c1b5844b071d1afe2238aaa89d7081435f44c7803a007c27584c68d7f0fa42f090470d7e08aa347c68f07d21bec82345b38b6616c400c801b01aa04447c6868c95570fa48234aa784562e2c0cf4a958bb2111c1f490470dfa1b8c00c801f0a8240da546c01d003e29ae2eb84c893cb0ad415189e483bb058c0ee8fa48dd717d41a2856306da0fac37583b28d931b240b48ab894c737741c08c7e816b030c05a417d9e2205f2345ca630d1636ec1c08db68d170e143454a6398de31ac1bf8c6682fb3a54036807300ea019c7668a5b14c60bf417c817d051e2db40f28e1f20ee3842531cecd14b601d4865897f01ba3fac0a08b6c94bb151c0a0477982961de252dc56f20c90dee01e837a9477175c58b47799c6a1de477b4a379f5e18aa280c60d0a0127862af89e08833177c20c4999840a2662283c53d20a5064e2838192946718448264a2b887a3b4a393c5d90e4d061e30c8186812f0f0404b4169888605a2399c2e10e6519862ee8660945314f48604a258a7a40f2114c5e104511f9e15287e686f314f4805406186f201821a3c3ed068d28662f38e96942f179c7444a138bce3cba11fc5e7047d28462ee8ff493fb184c81049eb8bce37d24f0c5391f75277601d80da93a3152c85d49cd889a40ba4e2c5df161509162f382448453081411449bd8bc23bea3f3c5df1f29160e308858285831184160472985b23a8233fd02305460ae4444426d857609b231ec5130a320efa2e2c5c50841166662d8d8f0702362a26dc72f1e6e2d32121c5e70485096e047825b1e45101e2038c8106ae31ea203c35506c231f2192c00515ea0e045f541d38a96138c33884b508f22c647a381d3064a1662136c2b50572205a134c4db0c7a0eca12fc26d1d8e09a2111c809124211844a141718036006460e416d839a072c6d240a1994632740e48ca6800f2a8c09b85df0a7e08140bb82a5000e08c439487230e5a37ec3598281033e03b442e4007854a05dc55181370a7e13a4003906f13a2028435e86af03363cfc0f68aab0a9242aa050c2051546177c11382711c09001e1528177040a2a8c09b85df0a7e1f9c556816d057e088c874822b014205c406382810d9a))) (q (ReplayFast.packedGroup 6 0x1e9a3eec0ef1a6d1eb60788d328c8b0f243d683c512290006127800083673fac06e82c50285009e01380231a1d069640586451025059e0d981a480ff1d2466480e7185901f60b3807d00fe41d465c47db905232ea3eccc3b01f232f23e9c2a1057623da3e8c0e501ce30ba3e7cb7315d22c7457280e515cd1f3608080eb187903fe07f8c468f97316c0798d368f93315c0838d8e8f8f191c40947c59f4e1f0e5be8b6701ee2d2a0b6c16d01411f067bf84268f7730a40808d008f730aec15a882a8f6335cc3d88ccc8f6f145429381c2843333bc0728d4a836f144c84540cb8432032c0db8c1d0216336a10cc21901fe03ec0818c2c8433407407e8101184906de084821918b5032e628821919a1030606580c0835306a40db47b581da315a3d9c55907511ec60838c4c8f5f1ccc46982dd11c91e162be81e484b30bbc77c40c784b21e12060c0c7195e030466747ad8792240a0ddc00503762bbc5d68bbf032e2e123d5c371077d1ea620a84e684a3092c1288d9e8f4f025471e47a383ea224a272c1f309c9032e06280ca818f031c06280bd1a191e7e31d847c8f37162c68e43cb9fae0efa1e4c3cb079223ea3ccc64b0c8e2532065c0cb017e32ca3cacd6f0b1635d23c8cceb0b1633923c0c5170a520ea23a3c1f312c91c261898d548db71604320898a880f0314203442b8f0a38447094407819202f468843d3817e033465a433f8b22340a17fc54b1d150a7e28a8525074d0626109818c82cf01f407f8746829b010c77840b5903220ac14f881680ff03bc0798c1c80fb2c4c1e940018396000202cc8c7022e1fea02acccf06323332010c5e3004239cc08d40218236126403385e30c52144c31d80211e2a155c28a862d1cda3f1c303806d00e6015430a8fbd0f22174c11b833f00b21644484807d182a0dfc60c407d87060e0465440599946304c644867d1941015678a85e30c2a181c7e686291cda18b428985150c76015419f8fbd0ba501562f18fcd0c52144c08d84830a3639b47e3860300da01cc01080550c66186c02c85910c9a1e0436d816703ca0bfc484807d06aa0ec41e8407d878201f45318dd680fb0e0c1bf8c7480b3178c7e686290a2618ec316860700fa064402c80b500e636d46de806d18da178c31686070ea2421433e8ce680b300841e0806d1f9a01cc34585e30c52144c08d847308ea185430385150c0618ec0c4851b0c5a39b47e3805502ce1d440f2908505fe01fc02c8db11b72053463441679f9a178c31485130c7618b4303807d032202d63c880a384ea39a203ec11b0932178c08d849d0c0e180c036807300420f0430a8fc70c5239b4316807d1e0a13fc2ab80871cc222543c88341058e0374051868b1115028e2c888251796261203fcd1b1a2e30cc33e8cb080fb00842f18fc70c52155c08d8475130626441e2898880433c542f186150c0e180c01080750d6a3f347e38e6d0c5a13fc7308fbd0ba6385c193834b08ea046a010c06d0bc6181c0108fcd0c5239b43168557046a051a010cfcd0bc6180c03980a300ea181c35a80670c2a18a4736862d0a2618ec12d8fbd04ba174c13b9085067e086c1638cdf0236120c06e842b004237646ed8dd51aa6348c63b83f706ae03d403e40218042377c1ae807e80430fec33e8c6b182e30d462f8c7b1902101c0108167016919f61fd8385020e210a215ccff1a0233e4614814d870a0532051c11b0bc6180c24c8fc70c5239b428983ac80ff03241fc842b0e1219f475c80a300fe34223c8c27705de0b323c7c5e11ddd13362f38f3a884f149428e83be824f1334093844b0ba501f6205807d084d1e3609b8c0114a63aea3c5ccc11a5e03e461f47899fb236823c3c09d026e33823c2c12b02b51e0e46388f111260c344a3472b9b0e0e1462b472581aa23d2390c9a311f11c1e6ac84911a691c0607680e719a51bfe4058f6111e115de1b88577077d1616021853902ee0dac81880d50e2e1c6c37186af1cbe0e3480f858513f91bf62248389840a0fa406a8f8d071109fe06a82a71fc609fa373c5e30c5a1b96713846883d30d240f4465d8cba1c920cbc197097e2252370c6e10b2216346ae46e19a86162c6a346b185561ac2175c3451c5d001e5018993000e2902174c13711990b961748a51146a0b944ec42e985d226e41758a1c85d30ba417389b48d7f03541f584328c6f18dc24784911ba118de6c1848b1b01159e2b386371dee2bdc2f98a2e8d6305dc2a285108d1f279c1018a1a8d0f10c41b588e68833027420c46738bc23c7232bcf171c3e13aa2d9c5e704ea18122d8c205053a09ea275c20b04ea090a263c043013a117c61644c59576192456444a5840a129209fc235027d112e191833c8827030c1ab840b0851100e0fa81ef13850c0625985e50ba502c6776809d0601000e26d8e8519ed00060b186870cea015c0008003016110061b5844d08610ffe2f2860484ff035413f438f9fe205021c5c0d5159509fe3be86cf04fa16f413f434389c613ec1a186030846103209ec6190ae20dc41ea8baf00d23d3c09e83bf1f063f741448e1684ff10cc13f85b71d9d0e2637c86b90bc202741148f31080106b681c9026827b0dc47a7806914aa0efa089c61120c500660d680190f3504462168c0280331e7c323801902221fc43c7838f0576113c1c44111803204f408984e90222) (q (ReplayFast.packedGroup 6 0xb7c16d88d2867b394c0d983a50f021f8c2cd844105aa174419e824283cf1b4474741b380e2079c1a385e705a20b540c085e500ea16043dd83e30ab206fc0d98598868f01c40f385810f760f8c03a81e70e560d1c2cc841104910d1e06e859883cf160430a8e6d013e394c8618e050bc60d0403883e30a26146428d84ff068e01ac1a484e71c421f2409582830426079c0ab47c987fe037401f8fde8f7711dc36d47498c2a0cd2395cf830d91166603f81a4866f33f46ab80ed18fd00ae632802b193d092e30a8e052186145479342498c323ac2024c66b0d0a1a245e38677009207c486341098496092468a41079cda28d41a04103836a050207dc599066e1caa074c10701f6040c66d80e91991040e08180f7197103ee083810901f61f72083c10719a2040c6794107821235fc0728d4c81e32f940748b5880ff01fc3a480f1186e041c65c40f181ea03c460e47b58f6a1f2466b47b58f7603e407e8c828e7b322c60c80ed192d1c26078896e899b0c6c6e0422384461124227892a827704ec26a430f8e120c3a1ffc73d05a10cf62668323067a3c3c1ff4001989e3044618800118950c3e1878d548dd71f6407380e5184519f62c585910fb5162e2c58cc50fca34ca2c5c58b0fca039c614458b8f6a335a1f8c4d509fd0e0e08d8a1d0349024e0498f110cf90dd672481fe866f0e0c1bf8c54851b1d4413b425982b61d440ac41bd945e3462049c67d01ba19f412c8033085e125424d8617012617fc0de87e3200d06f60498601066d024e33e842f0936125412c81bd00661f8c30b80930bf6401a049c67d085e126c24a8259037a024c21782590936127403789c30f29024e0198617050e024426980db0c76024c8008301067906f6217849b066e096433e8495051a185c50c85fb00663fe406d81bd03890cde33e842f0936125412c828d0c5a299c037858a851b00cc30b806f050e02447fc80db0c763d24049851d14ce3c9c2c542598cfa037412c85ff085e125424d867d0c2e3fac269828d074a1f8c1ba833706790a3612c86011c9210bc33e849d092a0a347f58f3d02ae40a423a80cb08461baa146c67d0bfe185c143828b0c76147477442598cfa037433e8fa904b210bc24e849b08ea0a342be84950a26430c78d86390fd6286c5e1428d885e127424a828d0bc60fc406587c6851b18ec33e86170b02181406e90df038a0a321f8ca410c750a3614683f11e4d294e7b781a494833a5433e49c3862a355233ec67d085e126c24a89c30c2e1f8c19a41098212040c0788d2c938719f4217849d093612544e18a411fa61f1a520c06f10dd118e0d88462946b0e942aa8e6d216e0ea24e1c42f0cfa12547e9849d0f4f1f1c03f864712861124495404f809e1e9c2ac81ab0a5d1f6e3ed8b688f670dc442f433f88d6270a0b6c7950dc205b4072833e8a031764280459b874a166c2ac87b3037e430c1b98f0f13870bdc2c549b98b86173c2e68d768e931d2403f80eb0202306a4b7c107021230f205ac0b508a7114c40cc819056e25ba3d6c5e31dad1e462338790861f0c541878d688cfb19f421784950c5a369c2178475093612543d687eb94ce1fac4dc83151b1d1eb621784950cfa18b433e8da7085e185c24d84950f5a11d451a47ad93861eb251aca670f96185c51a8e23010e01bc2c88bba946b299c3e5806f0fdd260631c852e8c5b178c316486f90de16443d6c7ad13011f2e07f87cb1afd1e6e2c8879a945f16346924a1d82d201fa42dc85b1b1d1bae40187eb1012201c375880e817f02fc5a44a1b8c8e3ffa33ec67d1436185c2c089fd143928963258782943b185c19a90df046e09dc76c82d09437125421749fda186145419a49d99776163460749c3866a145460490c314cd26d62f382370c091e4622b858b8b161e4242dc5911ae520965dd8591181119f6211842f08ea127424d8495104a39b41a087ef00de19f2421c3fb06fe210a33ec9b50cfa216c4048805100233dc40649b580de1fac4da807e8fdf1fbc4da87ad1012201422288008f5b216c3d68cd6936b1fac4da845f08922402412c42f092a1274412829b14ce01bc03f89b990122014400867b102526d648783c511f920962178a67092a126c24e84750fdf1fbc41287ea934711a4861458b8b22162a4c4c57d1d7d260e2e98605045e2f5a42dc85b130119f66c78cd718ae19f46c347ef9b1e0c746dd458b8b1636fa3c8cdbb0b1a37822f6cf05012d163e16380a30fdd118e0ff8e4905a511062c082d505a617b450b84b508c50cfe3c8858f067d01fe03f84409303356c68080e51b1d25965428b2e90b703f40758cc49057192c40548258b2221ba231c4ff012d05b63708795104a03942c68d02814305b405084631b5d025e7b980970b1a2eda414d05705a520966a18ce501ca35ba40bc309063636a23f9cd01190603b46ad47959b221e52081c0fd020603ac65f423384663a0a3f8c51b13011fbe17a84eb041642623f1cf830fc10dd61d2800f06ea3a4a3e6c375007d03fe07f87cd18e2039c6a6410b81ee042c61b40ff81d2040c07f47b18f621f8c08080fd18411fb606e807c8fb71f6c41480e718411fae40183c510011f9607280f918851f8e63780f919d11f8628a852507451b2628a85250755118e0e78d9c82d305a423186c88fbf185c8034337838a0cda3d3c5cf0b9a) (ReplayFast.packedGroup 6 0xa0c20889db1e4e169485e854d08ce115c1a08147041e04ac49e8891118a12c4480412b837a04ac48d405f8002110401581f70002108c23b89db00be19245488a150ce621f202fc649158900ae0fb805f005615bc862810708d100ae0158001125100ae0fb805f0bc611dc30b8423042215bc2a486a31f8638842d484e90c020804035832b00560e6c49e8107034e2402015c56f0a9216a41e090c508761a0c16b829b07d210cc06a83950e361c4472f871f215e09ec2498177063a0c6c038802a872b0fa48388e47020e23ea195c56f1f86108c083839511dd08460fb805f0c2e178c23b80011c42080447a894105360fa421e82110afa18ec16b843301aa2042108c21105b622ca108c919116641c436890ae80bf017c107c6491255017e0fb84630ade11dc00b864908a1005e20a84e3082215bc7e186830c2e146428d854b0a9a0d04167832b0bce284c71082f50422083c0ad801700be0792228cfc30b4a16a4274845115122af40d383df14e5114648d895508a20f7c4854463800219244af44418c922aa21e1c2dd05c622821c4c5190a4216a21b9c643124507de0ef837303be07dc321839283ef0e2414d8373098a108c1f483c315a6176422383f115162ebc0fb43f1888e17641f48de90e4e1c5429d86fb159a0ff419684ce878719244b143a38c7e2a621cdc549173a244a1cac8e719ee23ca1c9c63f12990e265508649155a0dce8628469175e11fa1aac5f30fd1041e2a48106851b0e4c2d4426385b642ba125cf1f0b5107de53d85410c461db437d83fd065a0ccc2678acc83c33bd434886cb0d760c6c4de41df83be0004321894a83bf00044b041d5841208144f141bd8cf623ec482816d8a761c9a095c90b08a22552091c811119a24643398940820f0f7c2d440df88c20b0c51d88948103209c41c884f0cf221da02cc53b1129015629d8956807324241e18918800300e428a80010b02015443d8059133a020202cc059007101562c080390966000425a84ff00e60154002832d21c6037c037846f08ae303c6048b0316fa436c1c08a77022e212206fc005065a149428a846b0745020619d81ff051a437a01cc0df08ee041c0008073010218542f1833500de10440d9807f0071041e04086250876000406f80550b020a6c034841508d21ecc0ff82cb059200e4325864115762a8452883891419037e000806f010211fc30a80df082a104402a85e300d2388486181070a26146428d863b06560a0c3e440df8b020004040847f08d218543128e21082206cc039843b082a01542048095059201a419a81f70362299406f8e611056162c2c4864b1d4e23c44a48923127622b437f81790495037e31c82f502ce0dcc81940958c4e189430a81ff046639242be82cd0c7608bc03c80951c0a0e541f840c182f21442040c7bb08d6000403980550b0211fc2318617066a030431d8f1b010103062358e950f4d02560ef81d909cd02062378617066a19143da81a480f307540ef852e80ab01dc000c00100aa025c03884e100ea105c03c851d00b23a5431d40798b9a173c2c080950f9e01e423b803880f3149c1aa8e3c80b319040eb405580021604782400182360002027c5170a520e9a024c31d102d00e6325864110e10006000846900b10006040803900020f5c02c83930736160427f85fb08d6185420a8e2108fe39842ba83ad0a5e04ac13181e11e4100e604085fb0072105c00080810b0213fc02c85fb009213a403c839700ca11ac30a84151c4215dc23f8e610aea0b5c141804f07420eb451281e10b1d01263a4846a8003105c02c8441037a185419a80590aa202042fd816d07321354035807109f20df4300840910561f6c18e8bcd1a0e000409183d704b211fa000c0c10002012402a403981be00cc01c41bd88d601620b6c551010217ec02c8079073e13540da846b0c2a08cc7104079810217ec02c803908d6185419a867d105500e606f803900f1037e06f90068103046c20b808108820162040c4e1081202040b685810f2a01c40de8c4d1a52333433586850d122f1c33b8fc506fa0f8c03583af1e1232620dec1bd0b1a34e20dec1bd0b1a31740768cdc837b163462e8cdd0cd61a143448bc70cee3e940f890c700d6326a0b6cd130b1a342a040c4e1010201c426f408182da06f420480810dc113864da80ac89bf20ac3ed84e109be16343e844e181f2039c2c68cca8103192c04044df8b1a31220dec79b03791106208846b0bc606ca1e9c7a509be1e821aac06b00e21f341f1431786aa0c5a1d2c45f09c10e0e308906686ef15247a5433f85663bf2062c0c507a50cf622f8a10825315c409442698ac609a2125c6110b4d06ce12480dc80b31e6402c85ff013e185430084110ba6260c1178ed507fd040e3258641129d016608d8f6900b2040c30b83348207016436d80e38c2a27f2048c0eb01ce2c0a02cc41101c601b40d9833d01223fac06f824b0602040c17b833f0486216c7938f7500b10cf60d980e3082a1e640368e532186019431e87ee81c70cf40d980e30f2217ec22b84110706046c06e885b14a60922071c3770bc6430c04f86150366104420a863d074a071412480e2874b430c1bb81b3082a18f4033886f10550dde86185130bc606cc04f8615067a11fc71080210c760a0c06e87ee8693109c17d82f900c2217c1bb8e8c868f))))) (q (q (q (ReplayFast.packedGroup 6 0xd842144587854220622c2c2ff194a26b22bec0ed19e50e5e2b7854b01d201f41cb839f00e23d3c2d4457987920c1c3ed43ad86320eb22bbc50d0e2914462fb85108ac70fac262455381da3412288c5650a2115467f489b08a73081435f439189620e42057c5d107ca0d142fa87031c6e02ba27ac53909e9116622c844314e903062af80c08a8f15c41b886151be20cec0b38bae8a87151c7f24529899e2252290c4031309146603f82871785130e2a284af02ea1594261451780860dac4f04113895e1594089451182960b7c10182730d8914362fc868089eb05d46d044ef868a1e22273c2bb1475138616f85651d49137e28383c11e8d0ea61ee854b07511316262840089ab05dc80f86a90e2237ec3ae44c5a0e6406a252c36b0d620aac20741f1889212920cec53903e205d40ce44c39e72406a258c71b1cbe1a4c38a86bb054e02c213fc2dd04fd1296155858487ff178c1ff41ad889206b2249d0a10e3238ea207c5af081d123e2f88776890f035416c870a882f0b6406a841688a305dc32e901e8873073c759440f8b7216d42dd8451086d0c4618884c2881b0ccc2b9854d03f23d8c2d484e9078204721e3c7310caa28ea1dac2a120810ece243872885b73834820417b868a158c2fa84af07d60db421c87170e2a1bb439a8703076a0ecc3ad840d081e161c1e384ef1d5a28cc1c1867502f6015a0c7cdfb05b641640c742af85b20aba0a8c57902a2139a243c6d10871118e16f8462815f02bc71a44678d5e406a21ac31d086904f62a485e31be23d2c09e426f82b209ba231d01b0d563a92134c34504d11146309850c8873035421c444187d642921ffc3ff0c5910f610485e1067e380c35c425584aa0c640e843ad8dd60eb220bc3eb0e1505960b28b7c88233e7c5b343f18ae607e47fb40b1840a02c477a43cb859218c21e4c78b0e02314c0728c26875b333c62780ed1a550e6e18c8be2869700541a543958a3214842d143859eaa1da21bac0c5080e336214fc005065a0a7a1a3c34711420b6444f423384660a8c3dc4039879200e20a0c48f06e90496092814086ff13ec0ac4375891634ca1a9c94d089e24ea17fc2ff1b9907560ea868e8693181c2f283408657314407a8d2c8277154c09d42ff96220fd41fb8cec8103020444042e792c2238417388f485cb179c79642cf8bb2175c2ed8a008103020442e40598a860162162c48f18190a267f6882e84f7178c76a425f8c261292125c20b04ea4264761423991d623cc19988e6846720dc47b41f783ee364a108c489090a360a0fbc487091212146c641df8ae20f540ef8bae809f013c78f9024839b2dfc0738b04804f01441ef8026834329ec2268aba825704ac0e481cd192104ae64a81cb1a79027e002838506fe2bfa015c56f1fed009e2a5824a802f00ac00b809f0056005c7c1851d0a4a145423480271e9e041a013c0011296005c28a85251f0600ac234859f0676001400f84b5096e00047c0864303ae11dc1a6841716e2009c59b83531e0a13847838b81163e2c8c5ae80bd02d613d2015c2f703ee04ac01580171f06147425985150812068408d8b7d176618fc0eb86831d2a105c7388b59169213a411c89231276251c514890283ef11bc00b802b1f06068629285151e9e147428a85a503d616a2095c46b002e0bdc08d81f716f9025603490f480bf30242488b7c80570004231894a802f00ac00080950c32005c2f1894b0342431200bc02b1246005c015809500be07f409586830eaa432c20a89db04ee138c0a38e0f1126252446f8947161a231a095c4230056017c095863f005625320efc069077d04ae14d8abb15a60fc44cf83e9088e17645458e5b0eda1bec1fe832d099e2b341998a7b08d60bfa04ac02b002e105c02f812b0c2a178c2a480dd012a1a0c00b8615066a07f486581fb03bd02562088415082e11fc2b8806909c607f44d0821100de01dc0fd85a3069213a4300825f012908462f3857108f201dc03483cb0ba504ae095805f8056017a04ac2e50f0500ae01582110bc602548628619034311a40d08e2105061a0c23f4211812a00ac00b89db041f07f416a41f78c922eca0d3c3e9212d068630c8fdd05120632091c63f125500ae04a802b0592005c0ff8e490002190c4b0402b812a000421181a1058a00ac23b81228343025400b83750055025600b81a1012a069c0fe86170bc6388420b81fb03ed06b606a81ac83ef08cc4d88617066a1a0c0efc58f0599069e04a801703fa068404a8683002e10441678a1303f60bd204ac1a1034e000423b8423012a0b2c09140958bc6185c00b81ff059a15f431d84151c4207641178e05075a39b404a8468834f068430b801700020cd403982d3036211ac06e807f102106860ef81a7218a005c03484690342105423f85710f55069e0ef812b802e07f4169402b8c86262a00bc29b03ee185c0158017025615bc3418fc308ee0a0c2088e211e4e178c85e894d127606f44914017805607dc0958017124624ec2b78fc3128e041c34c8902802f07dc09584770ade3f0c015829b002e16942d4892309d2069c55a8ab9091a0f7c53641a7929a0f7c0de412b8056017e000894a805707dc30b802b00be178c0d3812b0d05069e0fb802b00be0b1c23b80010846048e091892882570a0c710405f805607dc30b829b00be15bc3418fc308ee) (q (ReplayFast.packedGroup 6 0x76c315833b036a01c401c84b90b8604fc30189bb132e0c7408c8f6b1039076e02e846f036a12cc25a85c30c060f7c27f41d780ba00e442a8119036a001419685c30c0626ec18e89b6836b301c02e803910150596002832d0a2a12e4433405d80ba12cc25a85c30c060f8427f40fb800a0cb45ba8ae901f62dc418b8b0882c3001419689ab17ba2bcc587831717b504ce3db85270b9e029407a8105852e19fa07ac7b7000a0cb42928515074e12cc4d58b89109220b409b881a81e72d9c0668be0810b0014259826d051221d4199884c80bb102c28a805d1dbe12a4002832d0a4a26a202ec5c30c0e1954042805d00de02ca042c5c30c0e03d476286550c06120c28e80f3058e3c1406e81fb014618ec3d7808481eb170c30186070caa3c14037810503ae1a0c03480f48233001419684aa820b195403780390b86180c3038f050b0201a40fd80f50ff20b8c002832d17de41445f583251cf62daa07ac5c91d2a1a5c4dc40f38a2a1954002832d0952149403789a881e3075c320863f10f9021601c800517de2cac3b28b52809f190440840398072021408d40398072013c07880f281df001419684b3096a2df45b3871d1646188456a404f809e021400b8118807300e40778071020903be07887cf009e021400b851d01dd03c60388039809e0214002832d0a2a00e408c80171e2203d43f0862f01e103d6042803901ea170c302805d08d503c63e1845701e103ce78880f2807303d40278085000a0cb428e85150b4604cc00b81051dbe11ac3f080650f8200e2099c0850a3a058408280ef0f9d03d607a804f0c020214002832d0a4a145431e83a70232124400b846f1e221f1208cc04f010a10ba01cc1690072302207ac04f010a147431e81050f9e005c077ce950f3d013e02d804e81232d745b38ae9032e2e02027c04f1e22170c04886068167170c301823701ea0b544dd80b28123013c042805d0122129c17b80f10f850246027805d0231013e027805b80ea1ad4647404f8122013c038805a8123013c02d80910b7602ce28e85c30c0625fc78240918166016c042800502ca13641fa833b218a01bc1ba844303ea26344c7404f810a170c027846903d6180a027c085000a0cb428e85cd0a2a170c301809108d618ac027806f0c1502462e18607023206d43e7806501de02142e685270b9e12d425c809116c611fc210845b04b21a5c051806f0f0902462e18c070c0e04640da84090f9e0cec032800512ca0d6c25c80ef0122021400f85c909660ebc213841f03d211a4061858106fa16143ce8947112629e40998b90836b1f3c0b0c065010a12d425b834f084e11ea08cc08508d503d63af82d4816704645bc4091836a04fa042c6310b1a021424a8645012102160428f110b86181c32e80858b86180c2c680f50c62120c28e84b5096e041402d87cf050e125c31d86551e0a16040428b6308e20d3a042c7cf0b86181c00280b303b6398c042840902c22ba45ba8b1f16f20e04064858482c309847d5824104ce00141ad801f0e1a16140b0866e83b700142e680c3084212041d7842703b619ac5748b7516e22de459b8381079919ae002801f04c209041ad83d114f21bcc0b08a1f17522cec2098ba48cbb03d429385cf094e0a5a2c6c005065a147425985150b1a12547bf849b21861f84032806f0f82299c2d48c09180a2c6c41283b114bd1636318858d092e102a32ac5c30822180a205c5c30c7a180a1e6c40b079918f6037841081eb03d403785c30c7a125430184970823147428a860a81df10447cf8b4b01de2c7a31ec0f50c620014196851d0a2a12d4861858d1efe10b424d87e100ca299c03787c1104a30142d4893512320d144ac458d80e212a207ac63101ba024424a80f481e73e9c2c68ae901e62d2a07ac7cf0b86181c7cd8515094e3b7c31e858c812302445748b7d01ea2d2a322cf1100b518c624e8631191d18f63db867e8c63127c35a460b8b523c1226ac2ab09a902460488b5902022b9a0c2c573030917ee4a782dd11e117ce272904a8b3b0e2485443bb8ae20eec03485a88b37107450b40398072166a2cbc5970b39039667a8d8101ca353a146c6170ade152c146852e8be3238485888f48aa732142a98d5e8b7700141968ff900e21f82147c619051e26022dace9d08d104165ab8ae916ce041458f403d807a036a02dcf6f00b505060a087068b5f15bc038897e8b4f0e741f1459f8e12309407a8cbe8b3719144a540018002024a2cccff306e229540ef45898ade15c423f44d985ee059222dc4d91c29110e5928b6101ca2d3a20fc41f084e096a1a9c3530886116c4a1458586c239e42c4448b9ae2122c6b7404f8c4a189c0278468824f0b3403e402784a2009c09381be8afb0a1c16644a3885a3b22248c5e31dbe005c303445994661b3207ccc41198603e469844558b32128a228cfd10841101e15584508657162c24584910945094628d897c8343163c17f410988b20682062c2510212347a027c29f0492013a061c0c5018506e66b08d6702c2358a0d5c1ab037214ba110ccf31b8208842c2410b98e215f46a640ff8f9603fc085832a86eb0dd422a8443152d0dd654e8449156d030e2038375018632ba2ccc5991856039c663459981f2039462243cd86c20f3473b85888b1f09b43054219843235f22c6cfa716cd05fe0bf8d948b13) (ReplayFast.packedGroup 6 0x392450b88b51dce1cdc80a895b11320c842b589548023009c236843b00b6041406e80050fa61d4406f84750c2e3b1416881590a9615bc7a38f29072e2ca411d80ab012e00420acc647123223d446686a701aa12c206fc8eb114e035416d405b80b6009c23687d3087611cc23a8159032e2ddc39386590a6a1dc40d1856f1e521a0c86582f503f2037a0d1c8f511c20abc49a4197922223a415788d682b323ac46c80d51c1a1ca202dc02708da10ec23a84731c92016c0ac8b770e2e196439a8771032e074c190864709ce254a0cbc1972196170427481a31152236c363893283471d6c15d8a3b12a1065e0cb86471269065e32388b311c21cdc4ac4159800a244446b88a5057617e42808159142e3b9c80a888d0586191c3b789190d6e152c7a384e1122d016e48f890f11b2229c1f582bb1bd21c5c32c87350ee21cdc02d8321124d056646b8203117d043646188cb11721cdc44e410585de062c10982ef08e61d4476c8e61010902463a88edb1db20bbc10985751fd602160ac8e6480ab0aec3934027836a250c0da8055032e10ec01384711256246c47b808507d20d5406a84b111c63b1446740859256380448d4027836a01540cb846d087611c4495808312360fa4700854b1e8e009c1aa871b0cb2256c04888cf11c61a4c3be8af7013a084c16b8309021a0a4a013c0050222152c2f38ec5041a285c013818d07de112c0d781a3010a04140fd8f28836b18fc02a408b811610820d7c20d09a23fc44f5405580aa258a0d2c54b1e8d01564a2819708e224b448e80830576044402a8726804f001423c854b0bce180c30381fd00a2009a0d1c03d1e020e9a0cbc46d0902020c2a58baf1e8e01bc2cc41618ae2146c296816082cb035425240ef80862b72041c0830c8203ba0b0c3bb077d056e39b880e827f0f1c3ad4133876a1ca445a875111c504962b38af710a1048e15d901282332a945a68ad4811302244b14011802209aa082c52314b6415a07dca270ea2272207ac6c30d0d03ce72487f881e337a420088fa81df257c31f8960817f001411d40b385ba1ffa04fc2e10ff9025e2e3860681230aec80b4089923624dc45a88e30ef2256a042c2fd105101a648680691259020e4b1864712c101a64ab848d12c5017e091892c80b7249451d892a807f00142fe825a8073128c248403783460492018c2a70df900963e9881305461ffa00fc2ad0061001600f800502361274002401f80b6001601285c3007e18144dd90df006e14543158039003e01a47c38091000a01bc0994005800a0cb43f0821f0112017c2448b1f10862dd2034c5cf21e208fa00fc0250b8600fc30289bb003e437c01b85150c5600e4002832d0a3a14942e784b5096e120c216834f012a43c40fe806f1e9e08fc0428160807f009403b8069003e180428e85150b4600fc7cd80370b8618ac01c81a5016501a600f86010a2a024401f8f9b006e170c3158025007212d425c84b7090610b41a78069010609d40ad80ef00de0c540b0403f806e14542e1801f0c5618040128039000a0cb428e85250b9e12cc25c80831c2606bc01f83ab00ee168c08281a5006e14542e1862b003e00e421680f0807f009425984b9006e173c0418e13035e1454002832d0a4a3a7c01f40838a2a0094002832d0a4a3d3c04880251f0e00dc28a85c3003e18ac3008039012e01bc03b80f50106188404f884c812f00947c3803700de1eda048c03f10f6009201fc0370a2a170c00f862b092a11ba012c03f000a0cb401287e100e21b22012c037061600dc2938515007e00941ce81c1003e12cc300816501220c740dd4025804a14742598515096a170c2d484ff0c09009601f829f003e180487c8097004a01440b2402580720094059c4b310e602cc4364089800a12cc4ff86d913e5020e00284b3181e2e4c0cb8b02807f00dc28a85c30c5600e40da813f003e170c01f8515006e18ac250846e807f104404b851d0a2a16a401c8104806f001419685250a2a04647a7811900ee00fc0798515218604640eb806f0b86020c30289b5006e115c6fe8b7d00be0222041c01f007e03cc28a90c30c02115c0ed8b7c807f046403b81d7003e3c4408c80690a4e01bc292803f010603cc2418515218612d425b8017069e00e407d8a67011302fc04441d7823203cc002832d03ae01bc36441d781e6007c0eb811883b70c6c5e741d78a2a430c871851d0b9e01dc0eb820f0b46180412141d78a2a430c00b803901e3041404980f08233007c08c805c836b0a4400f4119803e126c08c413f8a2a14742d2810514ce276208cc0f30a2a00e4002832d0a3a16a43f085ed020b0014259885910e60ccc4254017885a005a079c01f004a0172059c005065a2c8c7c484bf1f15017600b842e804b125400fd0dd02323c4408c805d03c63e6c2e18603137600e403884a7003e145431587b70a4e173c082401f800a007c5f08b5101e62bcc5c48bad17360d740ca802503b9017608c8f1100b902260028b7d18122d645818381011102463db80050966024202ec03900ba102c60380b30a4e173c14b85150b8618ac08c8f9b0f6e001419685250a2a0e9c423897b135502ce6038005065a149428a840b074e04647cd805d007212cc11b8833108e21ac75a813710420cec059411983ae046409f8b79090a2df209fc489058904660eb85150b86))) (q (ReplayFast.packedGroup 6 0x2c407388bd026223fc38a907d08ea23ea073c3e901ce03d420040e7898a2272068c8a711fa223c2b1891e80af015c40484651e92392402b87f9020a06bc308881110021fdc3fd87fd09ca157c1b58175056214441de880f0642203202bc10508ca3d240d780571242240444888c511ba0cfc35e86af1c92406c455405788ca3d240d7843b00ae02c415b80d1121222f40fa81310d5a1b5438a8ebd019e392476c88a311aa067416f827301ce0c7a098c6bb067e041446a40d1856e010c068809d139a033c7248ed90e5e03d638b87150d5e1aec80d833f113d034615b88cd03ea0344069c7170e5d0346021836b0dc61abc07783a503320cb414988c881633d240d7888b1416221404e888b0df61aec330833f112a221c2a785e905863b6202bc92911fa223c46084751c92243c24988a680130a340a6800900ae2024146814d0012015c2328815100a2004059872f0cb21df457b8377101d015e02b894511de248430780b1210223142f0820505ba0ddc49f84af0bde034436586bb0eb208a41f38271094624ba068cdf1210223142a485b10e8a05cc45583f10ae607e40388551210606fa066c2dd040a0a9c04e81e0816323bc44880b1059a37c2058c465120224840bb82ab06ee3b1449f88dd1ea2095436688ab0d5e0cf42b9901f127a07b47e1405788ca10ec02b80cd2102034c06880d5016203c61c888bc8163035484090310e2a1c6c32c86bb0d26397c3be82dd054240ec058827d113a16dc853908f117d034606983e91176034438a80f481a31bec068878e81a723ac47e88c106d609fa066c0cd01a6239c44580d51d7a0b740f340d3819a0fa4069813101e20af2098d0310e36397c0b240f1890e3b1444340d3819a0fa4069871701e9034e44486e301de034619684cf0471033647588fd111e035421a84d480af10ec47c8721125a243480782db125a1c84486900f0e36397c34987170d5e23e4182889a80130a340a68465001220247a48ecb100a20043fd87f70e5e1c5c28f835918062032004c28d029a1194156800912023d2476588c5112237dc601893c8013053414681f1055a3b2c232843b07d2002445e85e11d9622f47a4888b0a92015c07884310dde14ac1b384e9120a061c57188a280af0ddc48385ef0c1e152438a86591d461df446a8af71b8e092416b88a3031607a471f8ef2801307c47a48ecb08760af42418df106ee0a6c00c82c5008602744e680d301a237dc2f0836b07d21604397876b034e1c5c38a871b06c21b8c39a86bb0d2603bc1e98131040e0cb41978009019a133c32886f70e1e254433a83d1085213142b0805705d50b161b5860f1196130c44e857306d60fa4397876b0e2e0f043718543074a232215ec3e9110a027439787150df61e3c330832d0a510ab6146846511fa24841468f4908763b2c460888f057a15140218549058a131445381e906d60ab470442c59d9623041f285bd07d6092448f88d9022238cc139892509d22712156c7170dc60e341e081fb071107c62328f491d9607c4427886910ba0b1431282ac861712bc2b2869a8587134c7f58a56855b300c001887683e33d24765892d121a234444d8df712ae14ac0888480829b0a340a681f1009e07c4161843b08ca07c415683e90616242439288f5214a121c25888e11d8a2332185c64103e32054232890d08762514496896111f21c840f8903111360b6e258908111a105360a6804f05b50b96320886485b7053440a42c59072209c4348e07219a21da0a6c28d029a119448684650523190448441af858e3fc4148414d829a06bc161c641128106be0a6828d035e0a3416482c705360ab432088cd112e027402189cd019e0fa420084c50e2a22cc35d8ef3067e2382148ce07052106be7038f49035e0ab43208953119a37dc44b42ad8c8224a20a6c28d128a05344b0429193d63bfa0a6c5371e9224b439787170dc61abc148829b058e226c46881f5008637dc0a6819912ae0a7e1968293825e41b2148cf49125a381c0d7850b113506be76281ae82cb059431a838a851f0a8c3b1428d892e0042134c5f504d10a2627d8f6284f7035447b4005800a166a136c005051d09ae002859484cf00142cb4261800a0a320d5c0050355096e0028fc884b300141724249800a09ea03cc00500f106ce00281b2848700141244241800a3f020b3c00502cd08ee0029060843f00143ef41a9800a06a20c3c005030d083e0028e1483d7001478141e9800a393201dc0050075078e0028f1883bb00147ee41db800a285a01ac0050069075e0028fb8838b00140e24087800a021a0ddc0051f7d06d6002833483470014509408d800a02320cbc0050741056e0028f2682b3001476a413f800a385a099c0051c4103ce0028e1a81bf00144ee40ab800a14ba04bc0050ba5004600888090022204c04b801108da10ec23a80ab100a200c5bb86590ee200943238a3b1022432c40640ab88e611d404880f3100a201c40187fd16ee191c38b88110e6a152c7a3815a812f0044409863f0022205202dc599004f01bc5d740118022250c008802708da10ec23a8473125e244c15d86471282152c86585c11e8e24f4274813f127d0046013843b0022016c49588f701aa3af438d8e5f0265016e308892b08ea11cc48d836d1c021c5c38a86bb020a24ac471833f119e00144718735126e) (q (ReplayFast.packedGroup 6 0x1ee30d81e914ce1d5434182f105ae176400281e900f60c8449783e7118a039c30682b50c461db449e850d11b901ee2ec807b11fe2ac450289d3145a150415a85f7029603d4311407b918a0f9c2ec860d056a237403d876d1d5628ec8658a6e80f7080c815893e80ab1764306800503d211e4559905f216629d45048541056a188c3b7876d0a3e1bec02a8ac3205608040d98abf0666087475d405594ea1504504856d13422afc19982c110d100160028239093e2b3a00cc90b00f62402007c49f0b55001600281e908e6003c53a80190c7e29ca007c42d001e00140f4890b0c7e015203dc10d11f901560f48473000a044453e8019150614ec534884f08e201545304019885a003a002c42d000a003e86284990011001603d84fb00320444239842d03d211b400283e1095201cc14d8a6708da0d0427d84e90b0201b434580a70cb21dc43be808b0a9a0b54762830701a2003c51d863f1545034626d867b15b62b544b980f08117299c1a0846d014e1a2c27d84e90b520c1c4d3808b016f3b1452d40a78e5e017a045c7170cb2147c3b8877d010204640078af701a102062a0804b859e188a007caad15ee2a92002c1e908da10b45338111068200141f084a900e6094403690870cfe37248348dca801719fc17f400583d211b45338111068210b423c8ff107c212a4025800b001e029c01f80b7000a01b403982ed0286019c345837f06260882025c42d1fe211c427d8d9501160472007c1e908da10b41f084a9022a11c4533807b02220d0427d8473001e0d3421085c508a20f942e880731c123b8c757806700961c6c32c82d702fa033c349877d04ee0bb412e80810b1e043c6e483811b95020604087f915ee329441a82b11045047621684fb08e612a403380730239022e26980db069a022a08ec251052e0a546f3821305fa296c0cc407b83d204441a084fb09d211cc114847104721264862807b15922afc4348a9b0576123203dc3a30476047403d423b8c7e2b0208ec11d0c7e2af208ec36909d217745a683330e46047437a87430762019c6544239885a08b61f081e0845310ec8628a6703d308a41ee8fd3002201b40f4422983d210b410c806f175e120210cc1e90ade01bc79441e9843207a427e89d107ba3f4c24c8010843307a427e849513a1081e34184808023004425441e9a1460f740f4839500de0ea20f4c49507ba428c0398fd30021076600b87ad1c0e38140ff84ff03b207a20f9c649102507c6216809283d315d43d4404b83fa012c1f081b712fd06961ea81a4828b17d40a241e783ea222a0f0c009095106ce267830106460ce2029c83f00a6215a0d3ce7308ca3ca42f4806f13a105161a284af0c260fac1b687571f6e1d0437484390a05014e417830d10390126024805306060c1c6b44053809235b2006c145001a014a0cec63f1239066612881e482e70b641474165892a00220a6cee7036504c6098854d037a27944f48e5509b504c630d813080f301e42d440b585ea0fc405a4131816a06f2086c1bd056a22f207cc2b5021a22fa07acb7b134903c63bb85090ac22b543fa836281df0b8417189b281cf150429d8a6e81cb19ec15a82b912ea2254069c5e70005034626d8ada81830b9443440b18ac2123a02bc4030e8e1482004c0b1051a119448080b1051a002402b80c1124211cc49785e306ee11d48658603127e244c49e84e90eb6177429e8333062102c61468465016220040588009051a015c06088050bc6432c378880c81630a34232800900ae030406e80b111ce035423988ff0c2a152406885e306ee11d430380bf120e0d4447d834501f102c6146800900ae030421d80e501aa02c41f480d2816311cc48f80b10882229c38d8e5f0769039647585e321961bc447940d18ade3fea060c0c1101203042328901018210ec4a088ef124214dc15080d108ea1d4448988ab0aba0da41e281f3031e1b7c3a583870a0e164c1968e591279034647789210542184c06e84650c2a11cc46e85e308ea181c05f892f05b2244c1f385f9092e0f1421e80e50432162c4628e190c4e420411d40c188ca030440080c110221ffc29b80d108ea1d4440187f90aba0f140f98ec50ff60a740c7874b0bc625e430140d18a6e20141b5861108761ff423985e308ea180c40388030bf21bc483e880d0e2e13e4277880e8183119421d80c111ce23f406a80f12102222c0bb82a108ea3b1447d88d505b206b2060c43b01820fa406880d501a740ec81884870e2e1c6c25886af0d26397c18280d3210222743a888b881a7221c3a8888281a310ec06083e908ca23d40688889210222ec15980d308ea1d4447488a10aba0f140f985e1013a14dc2f186030c0e13a413885930e9e1b7437d86bb169a1e3c116829f11e5034e45d847311a623b419f86b90e2241f423a88e881a30adc0fa80d300861b8c35780ef03320cb4149823881830dac49488eb0a6e0354150840f0162030445340b18ea211cc46c8417123d015e146800908ca3d240d781051c92015c05880d10ff22114429881f106220ec0ba81ef05621e34288886109ee218a068cf49035e24844808891118a2374455901b17160cfa058c28d0012015c724810508ca3d240d780b10ff2201440087f70ff61ff40ba81ef056214443c6880f09ee2032058c28d001211947a484731c9204140d7843b01a2) (ReplayFast.packedGroup 6 0x9840cb87cd012e11ec7078147025a3652098cf490c8224b43258923035e047623981f1012209dc764411986e2061a04ac549012903ee2ab90c281a70bec76e40b38c822432058c5dd20860ff204fc4e30bce130420a842e809f013c0698812809f000c40a80fb009e202440284651002000c40a85e302320ddc0588df1000a203c4038561091e027c17187f9029a3bca027c003102a431402740b1800620540598377000a203c05888068233000c0278814820f000c40a80fb0006205485a88010c8220441bb80051d96203c40380b3100a1584247880881a7000c31f8814816b40542f386170a9a009e01d821e8007009c0018810804f201401388130c6602d400f90cb0432202400a880d01a6200205ac1f3004f009c00190c51021009e08c8469100a0474406843b000620442b7863b0232152430b8809004e200c23d8e010e2e147c01c8edf002e3b9427480a30ff608c43fb81fd020d009e0ee83d5004e02d43f8411d8006432c4084119800620442b781a7100a20244008699101a037e0538e6c800720ac40287c708e6024c4048fd30042178c4008009000639b440640a39be215244ce80a303f6041a008c3df0ade152c2d48073041a179c30b80110266037c10c811880233b2c008811c82330464341411d8a9615bc2d4806f1d96432c23590b88233185c14281dd08f5037e10685e70a9615bc30b8119041e3abc1f780de82330834733856f1db6179c0f481d31d3a057430b867108f6365c0ef41138c96007a088c1b51c3904361a28da282070b2414b40fb8c86007a07cc649003d03d60ba811281e315cc0cc40cd8ae60332000c58100423b2431d81f1012600040ec830e81571564055818302fd039e0dd860681cb05440a982f481a305e40a240cd8a9a0fc40fc8b190ec102d67a98160814f12640b24061814e0b3201ac03500c1022e16c88f480633a6c314401f9276202c00f843b06a611347298902803f033400f86ff11e224ec045880b0ea222b41da86cf0cb23af4491401f8062040c04582130c3224ec018875105de3b6479e8edb1cc242340c580cf000215ec1378ec5122a10741b682490602007a045c0310206237c01885811016185c045894d01a223c408d8f490bc6392444987a3115a07fc05a89490aea398449d80e512063bac72981af03d60a142be81970fb5039630882b70a2e16e426240d18116253446f8279101624ec37f87290d9e19645ef89031ca6248c21d8ebc819b040c01840b58062157c0ba81f51016118c288890320fe231a045c647006300c4449808b129e185c4a590cb128e03346f8894d016a034446f87550ea223c4456906f118e179c120824a81a3252c40580cd1be2253405a893101a223c4157892281a3046c4a5880b019a37c44a680b50116253c34186171c9222b4068854b1d3a09b40da839681a3252c40580cd1be22534045894f2196251c0188893056e240c0b4901b0ee628ea066c08b129e252c40586830062224c2b780cd11e23b6c1428e4911be22b4068894d05aa183405a85e703b624c41f285f901ca25240e983431206119c38240e58062224c0f781750116253c4a590cb128e14fc34182d70ade185c40585650e7e118c1b389030a9602aa068c0311126022c4a7894b1c9222b40f781750ade3b6c46f83771d96252428888c6819b252c045894f006209e416680cd11be02063a88080819b252c405803104f20b4c862843b0bc61524166808b129e1a0c16b8893056e185c10480cd012e08bc01c89310d7e24ea066c43b04f20f9449d86ff086500c6018893b1262022c4a7894b2196251c405847b019a253415d85d70b5a240c01381a50b310336045894f12961a0c16b880b1be243147a49081053610ec4788539118d00c6405893b016a25342f18f49210223c44638031124502d64a5808b129e24ec2048ea72196251c40582bb0a761c9c491408b9296022c1c9880b1be243147a482cb087623c446389230dfe0332045c94b0726022c4788633218a11a4053c13d08fd022e1c990c5087609e431985fb1016224c155817712461bfc83c893a8103179c30b868305ea082c7628133085d0156099847a803f248c4a688c71276251c29d82b51335006622e8eaa802b00140f4801f088e006400a8055010227e45038a0f06d6382c072867b0e2e153414d89ed030237fa040c05507d2111c0f4856f08ea1d540de89e51c121c5c371813107823f6c19989e880f70f844bf40158032007c30d800503d223442b7868308ea020403d83e1016a25fc00a82b912e101ee33d89ef02da27d200ac56f05e2005415c8884802b0a6c2a680f300f600541bd86d280f70fa42238e090e2e1cd40ab867101f101564d884fd03d211e40d98ad71d05006600f807b00aa020423a861b03d20062040c56f1806126c2a1407b83d2243400f8055856a19ea00fc5d9000a07a402a868308ea0b5c03d8fb5010223fc5028a87148615041b490cb040a2664557801f13a610344ca40818102279c4fd89f1054605cc2a08eab13c61d9c3a8818f135d02061f382d70bb2183415a808b03aa0bd447781732196029c0408a22814f1db43b3902b1bf63cac518828912ed022e123875101163aac3b7876d0ece1b8c6fd88ef0a820f9c2ec860d040a2664795902b01f6259c4ea90cb0a9a137c457408b947a270486580e71331)))) (q (q (ReplayFast.packedGroup 6 0x415c414800a819f01a431f891a805707f424d802a81671cbc0a8405b80b611ea030cdf1218a11a42a38060808729244a1892b17da15bc4aa804309d2168c298890b0e5e1c5c32c88f706d622d40bc8a3306162a3a021c4db1215003607d837d00020034021831d0151010e00680e306fa000473681470166033c1a0804281c307dc254801e8087010c44a86951109010e02184c718f20ccc46440cf911e230472789248167117c07e8101111e23044928137183d0036067800c811b178c04b400d86fa0004736800d0082010c44a808d016643140568341179626443208021132502ce046800d00ea0df40208e6d02360d043168287093e269c03983070d1502360068043011a0004442888f013a029466d408d801a010400080ad00fd01d600083fe801b0df400090c5001a01d462d8071015216446c7407580da01cc637859100ea320a006c37d000239b4006889705d2254a006c00d00da051c630400d98b600346b240018bce425416386290a92000447a85e70c5215240708001112e023400081070bce18a42a49095058e17ac06e890901aa010c22684d5188e01b418e8d36811b00042f386290a922502000c641011a041c84a82c701c2037405880010166041c067c45f089a2482000c08d01c2033c000889a819f164418e8d5b00ea34da046c1f50166041c2f386290a92425416380e11cda185406e8001011a033c39081091496288422687331aa10006083800101d9042620388e4816704242f580b2821303b42f580e103ce041c000c5e70c52144c84a84730126008400084a9046e01c403b87b081db03b4405864b0bce18a42a480ed0bd639b4439884b10162164515886481ff1904084408d8c2a0be417d820b04ea16cc762808d02aa13fa076c01f01fe179c3148549212a0b1c2f580e11cda185408582f901da082c13a81b509d6090484c410b8236179c31485490bd64254085860703ee08dc1f1807108ee053403f410b80ba4252076c5e7002e028c7628603045e096c1f2864b158e190c07640ff8bce18a4289863b01c239b430a80cf0236179c3148549212a0b1c00f811305ce3e046c2805d042103b65408a5910fe121c51c40d987aa0d0206bc25704b5033e0da86568197146406540c5808e1cf201ac03b006902ae2e580aa817b031405e40cd88a601b42cf810a808f019403380cd008e03fc06782371a920c6c69b40cf819a011c5ad81d6819b019c0e681b5008d03263928940817b36940628d21049e370a058c88901aa2242051c0170c0d026e13d89428133318c0768ce2808f019c03f40458446013a017c6e508d5006e05e801b00460d5c1f9402d8dce033405182cc8053007c08b804e804f185c2f380272029007601081f10011001e496890d088a0ccc1f4801d0052001c420878f0e4240d437c4007921a1114199836b07d2001c01485df0302011438b87150cb2147c37d87711d7600bc202822512d600b444040458e5e2432016c2c90aae37fa00ec11f005200b425f80470df20074534884f005f0fa4224878e803b011c37c86df023e00b425f8029026a12f400e8205000e06442ef892d07d2111481b878f0cc203241fe822506ca1e4c32f8bc71f4a01140178fe0808f24b40148f411bf61c44534884f16ca143c04d402d805a143c0238711013229a4427809b87d2112482d4099a19224b2023c0290e46011c75d892c805b00a401683e911fa217406a8b650d9e19645ef402d805a00a439180471d76217485286d116c9011e35c820514d2213c1538dea805b00a46fd8b65109e00a46fd8b6521922172003c11f0052177c25d84ad0c22033c00383e902621f5c3ea8987147e14fc09b8205054a05dc20c80b101b230040cf816f013200b4023809b0cda08ac3f386a50d7a1ae406b851f1bf61a742648f2b066219443338253039204f206cc2a5040a04dc29f84e90bbe1ab435786dd0d761dbc264822b044e0fec13882bf1c0a2a0a04cc41902ee0a9410281370a7e0fa42ef86630ca619b4350812d013204e40cf86ad0d521b7435d825f1bf6089c1408f2b01b20934837813d09920484198864e827b135c0a74139883200b4023412d82ee0a9410281370a7e177c3f38aa701b2011a058c3e906ca0d7c27684f1016229fc540844706ee2a0a016c2a5005a0dbc09641318976033c0038029219a033c01484bb000e04c441340cf8052177c09c885d109e209c09b835906f21cb406786b30d820ac47f78a4f0ff23bcc41e41398052243449681319bee226a08fc90d09b624b2014c9f9005204c2064c3e9088a0ccc33080c907f900a6241853d14061114199836b0f7a1efc39784db19ee432438b871502d60d9437186fb070e1984064865f00521a7c39c811f0b0629e41c184f2823f047c0c98138826328345018a2b13f104b61f48177040a1f9c14086cd0d9e147c32c8def07f610da077c9d7026224a4862843b1e920ddc2f1812d1242185409e81e9000a23f40a281510cb21df44938af705ae03bc0c58213048209ba0a2c04f11fa05140a8ce0907d6247a0a2c71b0cb21a4c3be892715ee0b84184888f11b241246f1413d86e604b64968131124239247a4812d1fa611cc47e813d0287029c862413d90b226444e78a93098904b60988929012b1b9c7a485e30c2a1d542b78377218a432c34184691d2a0a141418095027a) (q (ReplayFast.packedGroup 6 0x4cc7e8841d04de09da00bc0070bc6185423e81c501b611fc3738017014a00c401d803507720084006800703fe046c01f8038806700f44ef402d800e013c08d803f001a0084037802d0b0e0b3406e8d6b008634b2016c007006611f4846802d05de09da019c06f0bc600b401080ad000e046c01f800d01520b3400b8031218601c4234839f00663ff47f582771de600e600f85f3091500ce2f18021028e02a400382cd015a005c01890c308d2180c016800d04ee13fc026815903123b446ca40318042001c16680ef023600fc2a785550c4e0d04059402d8bc6001c01680a30dcd00b6003842f1d9100360068df1058e001c0188683010200b2018c00d000e11fc0278df1058e0374003811b0a9218545ce81fb00de0bec01881b50791003601080071be20b34006806108fd008e22c826280430084019800708f90086019800721023d241ff80210b6a2622010c033000e11ec7a48033000e4204027908d05ea02c406e803f0c2a178c1ff81eb0f5a00841d7857b00b611a474e81ab0352059c0b88d07004600e476480c308aa09741eb81b90b1619f41b083ce8073001c2178033809e00cc2e380391dc2037201cc0330b8e3b5c84080330b8e1744045803f000e046c2ab82c900a2007c029808d002e00e40a080771f7a15e2029c033210200fc2e385d1011601442ab86290592023423b8007003e046c02985a7002e0502029c00700a6007a046c007003e185432580c9002e1a0c073802c80a30b240038051036211fc0288065000e046c0468ec1017d0146003811b016e02341e487af00a200c2046c2fb05f2014684e8215042e392a019c007210200cc0468f4907fe0fbc234841b00a215d473080ab01ca390a028d081000e007c0278f490c2a178c0f587ad002e023408d8ee507fe11a406e8051065601ac1cc83df14ca13fc09d8d94806700cc1f7808d8c2a0232019c557000e268c01980c1000e185406282fb03c611fa062c033018200fc003811b0aae185476f8017016e078c1eb803101a618dc37f40c18302040a05fc03101a61c8432186fe8067155c06e8feb1e1a036c1648033146e070a05bc00708fd02c62f18615048102a600386e6812b178c045c61503d5015604588e0807f001c014403d8c8625a2018c3c3007d0076058803c801b0254003c04f02860034003801d0002047403a400d814e3f4c0068908803b0074003c04f02863f4c05b803101be01540038fd3052101e62b980788063029c862892100ea00c4060405781ce0be2018c0310002178c862861903d600347e98057089229c408e86412009015e000800d1e9239b47e9888b117a24140a387868063007c01890c5000202740068e530c9627da018c0010bc60f2c8628619023602fc724862d0062003472981eb03fe015c74a80a90fb502fe014811b218a02b466d83751ca603fa059c0b3084a36241fb8cd4805b4314016846880a743146f88483023603742348053002e0f7c0a0402d80a60bd470c8549005a00e2023c063008d02de0538000816710941fa83fb19b1016e1be805a816304ac69d81cf192500d62bf803480ab029c006403780aa00dc128820d052e02cc7fb85e70c32071405840b380aa00dc1288ded016e015410685ab0c32180408840378166083402a8619018a0a5c2918543006e02fc11f40c59e2202ce059856f041a01542a18e1303fa0e3a059c20d1c26015405980c5052d02ce1068e1300aa02cc6f680c58a46150c01b40b381663b140fd82fc816702cc10685e70c3204ca059c20d0bce186477380968163091430c80db1fe2297401d405580aa08342f3861907be0f84059818d1d5e099404b83ed00ee02c47098ecd027e01ac2c484e31c22079417e8477153e0dec13540b387c20f6c23d4055841a179c30c83e107b60152058c61903690266091804e810f108c025405b88d20032029c37700b5012e0058608808702c40fa80c8807f41ac47c403d8256350200dc0cb009d001e0038a7c8027126400281e90452002c862860909fa181c1a485e7015a013c00d801305aa068200dc8fd124224ac05985410cb21dc415d804a802707a40058609000a12042d783f10a9a013c24c86070bce1a0c00d856f0c664314056834909f60d4427e82290b02120c00a80430c9a03cc3bf8013143e00f42a98337177a104c1fc8cb680370b5c2b790c50016182405684fd09f613a40028e630176024403d808705a20334029400b845a08a423c800500360f642b8852b08ea01cc03385ab0b3a13ec2fe834f014e365c19384d3018e03c401f80a10016229a01fc1bb05f9006e053822d01f608a423c81e9000a120c86283e100e601b40338251219e16ac27d801b018e096c773803f04ea097471482992112013c16880cc807f052486785ab09f60d442748251218a09dc708815d085642241c282d305ae0bc401f8815024a1dec39a84dd0c7e21e201fc29b0fe6031419b83b1019d006e03990cf0b560d0427d835100ce01b423c80f1009e006c01f80d7040d00fe3f980c5066e2ef41d889c7137e0ccc4e5401b807e019c03680730142035c6a2801b013234fa06bc17d1dce035c13b401b82c6072c6568cab1916006c64640fd80fe013a07dc479017d03b60ae81570696138a071c60115b1021e0f486330ea211d400a80428017431423c81e91eee0d0403d851b010e) (ReplayFast.packedGroup 6 0x8e1cd8d7b063a36aa010c011004201d4008803b0052008402d8027006605d4008803b0abe024c0898023000611d4301860705ae01540268271011a18441b6803d09f20f0401881e10a0a045436b8001063d009e008803b022607c401180270c05008e008803b022611cc030804d07d6184423a80550042016c2f385e50072010c01884ad0a66008c082804500a615dc7004023807200fc04182050045009e008803b022611cc030804d07d611d402a836d000618e416b81f10042016c3038271007a0f1401a8559004e00fc0bc805c804f04140138276807b13a4008803b022611d402a804d06da11cc030800305ae008402d855f04d200f427c80310a66164c3a687530e26196c83e8f4d009e03dc075831e805311cc0894021804211d4010804d08e6018400182f300a6002401f80550766013a010c011022600ea008c049009a00a403083eb00d611ec008803f0c22007c86580210ea200c401c805b040a177c3a2906f0d961b3c019902b0cb2153401e843f0ce225b427d8f47006a03640944049809a00a403083eb00d611ec008803f00a6014402d804900c600d2024c3d50091014600881c712b900a623b8055002200fc026806b219600c401480390042014c1048611003e010c04f83e920e217742df803c802300a400880388053013c10d806b00fa010c014809d00a2046c0568cda8023392402d804f009a15bc00881db016a00d41f284c5006501ae02190cb03d20134018803509b6021c67b40658ade01ea02ec04d00ba00fa031c487009d0176027802501161dd202ac05d033a018c02a801e80c7192402e405580ba015448c801d03d2432c48781bd12250156323805c8093185c341854b1d3a01e2023c88f008e18fc44d8891003a111c2ec80590c461d9c3888b77111a11d407c40478c7e226c8658647112d00863aa8080803b0aec0274017893e1274009400985e2000e74c80090d0600ec0018021003a39840c58213002e09ba010c0dd000711d42398e610012007431d8683014e008476c80030ab6185c0238941116602840a48959126a1cec48c40478c3a250447a860d1166256448c893502f212bc1b680490cd2233405782588043029c23a861700ca018c03381b501f9007600484750d0600ec31d80a712820074032806b1e36013c7d98046803b39840048683014e00ec001801d00aa22cc0108621062636ba010c8e112b2095447a401d9cc200243418941014e00ec001818b009e057c22780a11165000e03986830012007423a8e6108e60084470863b0ab6000c47a88b3007625044ac8919126a012471288cc80930aa42ed820501a1000e00e80dd08e602e4053801d011e068c01780e900050086004801d1cc211d40f6803b0c1a091c2f888f5116625044ac891902f207441b6861f0e7d007673084730d06029c0c581ff1d0e0084470801d009d008673084730426021476c401d848e00ec0ae80bb04ee02f42278940801311cc04980a7001201cc03b84a8801302540048e8708e6024400e82770091007623980930b020024048863b0a46144c730806d012a3a1c0df82770c12181c26584fe801311cc73080a70126002425483b701ba11d430b801d1d8a00bc0eb80e9009d00760ae83470c8e0084030400988e6024c0048073012a18ec2398093003a3b14017806d036d007606e84731cc211d40ae80030132191c045801c8133228445488b111561e5c0bd88a4802f11cc7314009802e019c004409588ea11cc730864700ba02360268061007a00cc02d861106da13d2010c03d0042043402e408789d2021a000c0010131022e000809a808b0004022408980020222034c00100d1017e000805e804b00040124083800208ca03fc0010cfd01f600082f680eb000480c407180020b4a030c001126d0176000891a80b7000445a40538002238a028c00108d5013600089428087000449540418002258a01fc00111ed00f6000895a807700044af40398002233a01ac001121500ce0008898806300044aa402f80020b42016c07d009d00860009010802f01ac03384a8801b000404140078002007c324864312c5000600089d7002d000600080070235000606e8001002e179c003802f00e900060008007003d0006006800700020174037804f00ee0caa006c615036900060068001000e192c01f86ff1a510036000800d009e001c0108a4d156e03540148d2880430004006804f022e03246944001805a0034027802100e200042c8831d008634ca000c0710082005c000843b0bce00340278021000e1854189831d06320c1c0218d2d1a56043c018822f0d1a1c446fd8acb148e2934332814102662912016c00700520034010804f0086005c61b802d00660654693823d046a0eb2019c007022600c60068021112d00b60068021009e010c1898d2c802f005c0168007009e046c0108033012a01f41668e490062005c0168007009e046c00680210be61f6a019c0070dce02540278021000e0b340188017005a046c05b807f0fb6189c019811908d100ce0068021000e00ca018c017005a001c027811b0bc600c413b803508fa02b4051807c806b178c010800d000e07fc016804f0236185472482cd03d61fb2018c021000e00340ff8017005a013c08d86151de6075c0934017802e3fac06e80070c2a178c72480a9050e0a2c121908d1cc2))) (q (q (ReplayFast.packedGroup 4 0x8a005c005000207f40384005801601cc0058005009616840f0400580160004114800508f212540fe81fb00fe35fc184831b1b8a370417a85ff04ea095c0378097015a3b9c016400b80220c3c071800a8023003c0008229004e009400c4001802e000400885a100e60782000c017004e005418780010a9a060403681c08003005c01380150452000400cc0a71b5a0c646e04017809600a4008c495002a08a400b80110eaa007401b849d04ee13346bf401783f607a4002805f002e007400c4017808200d40158060802b07a40028017002a006c020803500c2017c0fd802b80b60b8c2b4848f0099006e00a8017053607a431f8019009613a427e8068803307a431f890d0a82001449c81ed0452108c02f81fd03f6176400c83e7008e22dc3b7876d02ea1abc37d819b07fa04bc19989b112ad005600b829b000a004486586830eaa11d472480a705ae0a0c1428031009603b424e802b2052011c02c801500de181413b823700350056008863303d208a42ea85e70c4600543b788fd1242249c07a88a6806307a400284790b42099c194815b0026038200bc2290052009c0188475014e005c0114031805213f4274829b03d2017c034863f006200d45a687230e221cbc026403387b207a40028185011218fc034402995b2012a013c6010015) (ReplayFast.packedGroup 2 0x3e47a8009116624d40a5873b1281000e006800305ae013c01d801d020a11d43a888f500aa22cc0bc81ad1281002e01d8461009d00160068001801600440078011093a002c0008005002201c42a68b39005e01942f3802709f613f4274829b08f23f44762805700ce00cc0094011801608a4014802702ca)) (q (ReplayFast.packedGroup 1 0x140034003925200ec324801f0076000c31f847312c1000e027800b001a000c49a803b11c20abc47a847500aa002400e800f12b20c844a9816d1281) (ReplayFast.packedGroup 0 0xc32386490002007a001c021000900060008002800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22790 : (runProg 6 (evenMask 217) (s22790,get4 s22790 0) p22790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h72 h78 h79 h96 h106 h109 h111 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u72 (R u68 Z160 68) 72)
  have u66 := (R u72 (R u68 Z164 68) 72)
  have u76 := (R u72 (R u68 Z168 68) 72)
  have u84 := (R u72 (R u68 Z169 68) 72)
  have u100 := (R u72 (R u68 Z170 68) 72)
  have u8 := (R u72 Z334 72)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22790 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1235,(R Z5376 u106 106),Z1235,Z1235⟩,⟨Z2159,Z6632,Z2159,Z2159⟩,(R u124 Z3098 124)⟩,⟨⟨(R u1 Z398 1),(R Z4903 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1472,Z5704,Z1472,Z1472⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z6869,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,Z3420⟩,⟨⟨Z667,(R (R (R Z4994 u15 15) u79 79) u109 109),Z667,Z667⟩,⟨(R u32 Z1612 32),Z6010,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2722 53),Z7159,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3715⟩,⟨⟨(R u117 Z1058 117),Z5114,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6342,Z1937,Z1937⟩,⟨Z2859,Z7455,Z2859,Z2859⟩,Z3890⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4761 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1300,Z5430,Z1300,Z1300⟩,⟨(R Z2239 u123 123),Z6736,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u64 Z3174 64)⟩,⟨⟨Z462,(R (R Z4923 u15 15) u79 79),Z462,Z462⟩,⟨(R u32 Z1503 32),(R Z5773 u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2491,Z6974,Z2491,Z2491⟩,Z3498⟩,⟨⟨Z833,(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),Z833,Z833⟩,⟨(R u65 Z1689 65),Z6114,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),Z7261,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3763⟩,⟨⟨Z1102,Z5181,Z1102,Z1102⟩,⟨Z1970,Z6416,Z1970,Z1970⟩,⟨Z2904,Z7593,Z2904,Z2904⟩,(R (R Z4103 u15 15) u79 79)⟩⟩,⟨⟨⟨Z228,(R Z4825 u78 78),Z228,Z228⟩,⟨Z1337,(R Z5550 u106 106),Z1337,Z1337⟩,⟨Z2351,Z6772,Z2351,Z2351⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1519,(R Z5830 u109 109),Z1519,Z1519⟩,⟨Z2580,Z7059,Z2580,Z2580⟩,Z3570⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R (R Z5032 u15 15) u79 79) u109 109),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R (R (R Z1764 u66 66) u100 100) u106 106),Z6194,(R (R (R Z1764 u66 66) u100 100) u106 106),(R (R (R Z1764 u66 66) u100 100) u106 106)⟩,⟨(R u53 Z2761 53),Z7334,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3805⟩,⟨⟨Z1126,(R Z5250 u109 109),Z1126,Z1126⟩,⟨Z2030,Z6494,Z2030,Z2030⟩,⟨(R u121 Z2931 121),Z7693,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4337 u109 109)⟩⟩,⟨⟨⟨Z323,(R (R Z4877 u78 78) u109 109),Z323,Z323⟩,⟨Z1375,Z5662,Z1375,Z1375⟩,⟨Z2367,Z6802,Z2367,Z2367⟩,Z3352⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4962 u15 15) u79 79),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1560 32),Z5871,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2649,Z7091,Z2649,Z2649⟩,Z3674⟩,⟨⟨(R u4 Z973 4),(R (R Z5053 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),Z6302,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2817 53),Z7398,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3861⟩,⟨⟨Z1166,Z5312,Z1166,Z1166⟩,⟨(R u72 Z2076 72),Z6550,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u57 Z2956 57),Z7838,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4565 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1248 57),(R Z5396 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z4907 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1478,(R Z5730 u109 109),Z1478,Z1478⟩,⟨(R u64 Z2470 64),Z6889,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3427⟩,⟨⟨Z671,(R (R Z4998 u15 15) u79 79),Z671,Z671⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6042,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u53 Z2729 53),Z7182,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3726⟩,⟨⟨(R u117 Z1065 117),(R Z5138 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1946,Z6362,Z1946,Z1946⟩,⟨(R u64 Z2873 64),Z7463,(R u64 Z2873 64),(R u64 Z2873 64)⟩,(R (R Z4009 u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u8 8),(R Z4783 u78 78),(R (R u4 Z158 4) u8 8),(R (R u4 Z158 4) u8 8)⟩,⟨Z1311,Z5463,Z1311,Z1311⟩,⟨(R Z2267 u60 60),Z6742,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R (R Z490 u66 66) u76 76) u106 106),(R (R Z4928 u15 15) u79 79),(R (R (R Z490 u66 66) u76 76) u106 106),(R (R (R Z490 u66 66) u76 76) u106 106)⟩,⟨Z1507,(R Z5784 u106 106),Z1507,Z1507⟩,⟨(R Z2506 u128 128),Z7012,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3527⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z6130,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2749 117),Z7295,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3780⟩,⟨⟨Z1107,Z5189,Z1107,Z1107⟩,⟨Z1974,Z6430,Z1974,Z1974⟩,⟨(R Z2909 u128 128),Z7634,(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4149 u106 106)⟩⟩,⟨⟨⟨(R Z251 u8 8),(R Z4843 u78 78),(R Z251 u8 8),(R Z251 u8 8)⟩,⟨Z1346,(R Z5564 u109 109),Z1346,Z1346⟩,⟨Z2355,Z6777,Z2355,Z2355⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u4 Z561 4),(R (R Z4946 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1535,(R Z5837 u109 109),Z1535,Z1535⟩,⟨Z2585,Z7064,Z2585,Z2585⟩,Z3591⟩,⟨⟨Z917,(R (R Z5037 u15 15) u79 79),Z917,Z917⟩,⟨Z1808,Z6218,Z1808,Z1808⟩,⟨(R u117 Z2781 117),Z7349,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3823⟩,⟨⟨Z1134,(R Z5260 u109 109),Z1134,Z1134⟩,⟨Z2038,Z6502,Z2038,Z2038⟩,⟨(R u121 Z2939 121),Z7744,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4397⟩⟩,⟨⟨⟨(R u72 (R u68 Z366 68) 72),(R (R Z4882 u78 78) u109 109),(R u72 (R u68 Z366 68) 72),(R u72 (R u68 Z366 68) 72)⟩,⟨(R Z1390 u123 123),(R Z5671 u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6822,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3359⟩,⟨⟨Z655,(R (R Z4968 u15 15) u79 79),Z655,Z655⟩,⟨Z1568,Z5970,Z1568,Z1568⟩,⟨Z2666,Z7114,Z2666,Z2666⟩,Z3682⟩,⟨⟨(R u4 Z984 4),Z5066,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z6312,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),Z7423,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3874⟩,⟨⟨Z1180,Z5334,Z1180,Z1180⟩,⟨(R u57 Z2089 57),Z6570,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2977 121),(R Z4589 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1271 121),Z5410,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2216 111),Z6716,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4913 u15 15) u79 79) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,Z5748,Z1495,Z1495⟩,⟨(R u64 Z2474 64),Z6919,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3456⟩,⟨⟨Z677,(R (R Z5003 u15 15) u79 79),Z677,Z677⟩,⟨(R u32 Z1620 32),Z6064,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2736 53),Z7197,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩,⟨⟨Z1076,(R Z5153 u106 106),Z1076,Z1076⟩,⟨Z1950,Z6382,Z1950,Z1950⟩,⟨(R u64 Z2879 64),Z7477,(R u64 Z2879 64),(R u64 Z2879 64)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4791 u78 78) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1316,(R Z5483 u109 109),Z1316,Z1316⟩,⟨(R Z2316 u47 47),Z6749,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3209⟩,⟨⟨(R Z514 u15 15),(R (R Z4932 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1511 32),(R Z5791 u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7041,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3533⟩,⟨⟨Z869,(R (R Z5022 u15 15) u79 79),Z869,Z869⟩,⟨Z1720,Z6150,Z1720,Z1720⟩,⟨Z2753,Z7300,Z2753,Z2753⟩,Z3786⟩,⟨⟨Z1116,Z5207,Z1116,Z1116⟩,⟨Z1984,Z6458,Z1984,Z1984⟩,⟨(R u57 Z2917 57),Z7660,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4185⟩⟩,⟨⟨⟨(R u72 Z270 72),(R Z4854 u78 78),(R u72 Z270 72),(R u72 Z270 72)⟩,⟨Z1358,Z5571,Z1358,Z1358⟩,⟨Z2359,Z6783,Z2359,Z2359⟩,Z3321⟩,⟨⟨Z606,(R (R Z4951 u15 15) u79 79),Z606,Z606⟩,⟨(R (R Z1549 u78 78) u96 96),Z5849,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2608,Z7072,Z2608,Z2608⟩,Z3596⟩,⟨⟨Z956,(R (R Z5042 u15 15) u79 79),Z956,Z956⟩,⟨(R (R Z1816 u67 67) u100 100),Z6254,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u117 Z2785 117),Z7366,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩,⟨⟨Z1151,(R Z5276 u106 106),Z1151,Z1151⟩,⟨(R Z2055 u8 8),Z6520,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z2944 121),Z7782,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4489⟩⟩,⟨⟨⟨(R u72 (R u68 Z373 68) 72),(R Z4888 u78 78),(R u72 (R u68 Z373 68) 72),(R u72 (R u68 Z373 68) 72)⟩,⟨Z1394,(R Z5683 u109 109),Z1394,Z1394⟩,⟨(R u111 Z2432 111),Z6844,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3382⟩,⟨⟨Z659,(R (R Z4972 u15 15) u79 79),Z659,Z659⟩,⟨Z1594,Z5986,Z1594,Z1594⟩,⟨Z2678,Z7132,Z2678,Z2678⟩,Z3690⟩,⟨⟨(R u4 Z990 4),Z5076,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),Z6322,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2835 117),Z7429,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3878⟩,⟨⟨Z1186,(R Z5355 u109 109),Z1186,Z1186⟩,⟨(R (R Z2131 u106 106) u109 109),Z6584,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u57 Z3011 57),Z4677⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4754 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1279 121),Z5417,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6727,Z2224,Z2224⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z450,(R (R Z4919 u15 15) u79 79),Z450,Z450⟩,⟨Z1499,(R (R Z5766 u106 106) u109 109),Z1499,Z1499⟩,⟨(R u111 Z2484 111),Z6934,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3471⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R Z5008 u15 15) u79 79),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6084,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u117 Z2740 117),Z7232,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩,⟨⟨Z1097,(R Z5165 u109 109),Z1097,Z1097⟩,⟨Z1961,Z6406,Z1961,Z1961⟩,⟨Z2895,Z7527,Z2895,Z2895⟩,(R (R Z4077 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4798 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1328,Z5505,Z1328,Z1328⟩,⟨(R Z2321 u47 47),Z6767,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u111 Z3257 111)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4937 u15 15) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u32 Z1515 32),(R Z5821 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7053,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3563⟩,⟨⟨Z885,(R (R Z5028 u15 15) u79 79),Z885,Z885⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),Z6176,(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R u53 Z2757 53),Z7305,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3799⟩,⟨⟨Z1122,Z5228,Z1122,Z1122⟩,⟨(R u111 Z2011 111),Z6474,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2926 57),Z7669,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4281 u109 109)⟩⟩,⟨⟨⟨(R (R Z303 u8 8) u15 15),(R (R Z4864 u78 78) u106 106),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1369,Z5583,Z1369,Z1369⟩,⟨Z2363,Z6788,Z2363,Z2363⟩,Z3337⟩,⟨⟨Z619,(R (R (R Z4956 u15 15) u79 79) u106 106),Z619,Z619⟩,⟨(R u32 Z1554 32),Z5859,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2623,Z7077,Z2623,Z2623⟩,Z3619⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5047 u15 15) u79 79),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u4 Z1828 4),Z6278,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2789 117),Z7383,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3837⟩,⟨⟨Z1160,Z5297,Z1160,Z1160⟩,⟨Z2064,Z6538,Z2064,Z2064⟩,⟨(R u57 Z2952 57),Z7803,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4513 u106 106)⟩⟩,⟨⟨⟨(R u72 Z384 72),(R Z4896 u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1447,Z5691,Z1447,Z1447⟩,⟨(R u111 (R Z2448 u109 109) 111),Z6859,(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,Z3390⟩,⟨⟨Z663,(R (R Z4978 u15 15) u79 79),Z663,Z663⟩,⟨(R (R Z1602 u79 79) u96 96),Z5998,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u124 Z2694 124),Z7146,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3707⟩,⟨⟨(R u53 Z1038 53),Z5101,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),Z6330,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2845 117),Z7435,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3883⟩,⟨⟨Z1212,Z5362,Z1212,Z1212⟩,⟨Z2151,Z6610,Z2151,Z2151⟩,(R u57 Z3015 57),(R (R (R Z4734 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 Z1239 57),(R Z5381 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2160,Z6636,Z2160,Z2160⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z4904 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1474,Z5707,Z1474,Z1474⟩,⟨Z2454,Z6870,Z2454,Z2454⟩,Z3422⟩,⟨⟨Z668,(R (R Z4995 u15 15) u79 79),Z668,Z668⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6014,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u53 Z2723 53),Z7161,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3719⟩,⟨⟨(R u117 Z1059 117),(R Z5128 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,Z6350,Z1939,Z1939⟩,⟨Z2865,Z7456,Z2865,Z2865⟩,(R Z3985 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4763 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1302,(R Z5446 u109 109),Z1302,Z1302⟩,⟨Z2242,Z6737,Z2242,Z2242⟩,Z3183⟩,⟨⟨Z464,(R (R Z4925 u15 15) u79 79),Z464,Z464⟩,⟨(R u32 Z1504 32),(R Z5778 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2493,Z6978,Z2493,Z2493⟩,Z3500⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z6118,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2745 117),Z7266,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3775⟩,⟨⟨Z1103,Z5182,Z1103,Z1103⟩,⟨Z1971,Z6418,Z1971,Z1971⟩,⟨(R Z2906 u128 128),Z7598,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R (R Z4113 u15 15) u79 79)⟩⟩,⟨⟨⟨Z248,(R (R Z4839 u78 78) u106 106),Z248,Z248⟩,⟨Z1338,(R Z5551 u109 109),Z1338,Z1338⟩,⟨Z2352,Z6773,Z2352,Z2352⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z4943 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1520,(R Z5831 u109 109),Z1520,Z1520⟩,⟨Z2581,Z7061,Z2581,Z2581⟩,Z3575⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R (R Z5034 u15 15) u79 79) u109 109),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨(R u53 Z2762 53),Z7337,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩,⟨⟨Z1127,Z5254,Z1127,Z1127⟩,⟨Z2032,Z6496,Z2032,Z2032⟩,⟨(R u121 Z2932 121),Z7701,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4373⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),(R (R Z4878 u78 78) u109 109),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨Z1378,(R (R Z5664 u106 106) u109 109),Z1378,Z1378⟩,⟨Z2368,Z6814,Z2368,Z2368⟩,Z3353⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4964 u15 15) u79 79),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1562 32),Z5956,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2660 u123 123),Z7103,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3675⟩,⟨⟨(R u4 Z976 4),(R (R Z5056 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z6306,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),Z7399,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3866⟩,⟨⟨Z1177,(R Z5319 u109 109),Z1177,Z1177⟩,⟨(R Z2077 u100 100),Z6552,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u124 (R u121 Z2973 121) 124),(R Z4573 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1265 121),Z5397,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,Z3105⟩,⟨⟨(R u65 Z424 65),(R (R Z4909 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1479,Z5737,Z1479,Z1479⟩,⟨(R u64 Z2471 64),Z6897,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3430⟩,⟨⟨Z672,(R (R Z5000 u15 15) u79 79),Z672,Z672⟩,⟨(R u32 Z1617 32),Z6044,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2731 53),Z7190,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3727⟩,⟨⟨(R u117 Z1067 117),Z5147,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1947,Z6364,Z1947,Z1947⟩,⟨(R u64 Z2876 64),Z7464,(R u64 Z2876 64),(R u64 Z2876 64)⟩,(R (R Z4017 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4785 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1313,(R Z5472 u106 106),Z1313,Z1313⟩,⟨(R Z2268 u60 60),Z6743,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z4929 u15 15) u79 79) u109 109),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1508,(R Z5785 u106 106),Z1508,Z1508⟩,⟨Z2507,Z7018,Z2507,Z2507⟩,Z3528⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z6134,Z1706,Z1706⟩,⟨(R u117 Z2750 117),Z7296,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3782⟩,⟨⟨Z1110,Z5192,Z1110,Z1110⟩,⟨Z1975,Z6450,Z1975,Z1975⟩,⟨(R Z2910 u128 128),Z7639,(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4157 u109 109)⟩⟩,⟨⟨⟨(R u72 Z257 72),(R Z4845 u78 78),(R u72 Z257 72),(R u72 Z257 72)⟩,⟨Z1347,(R Z5565 u109 109),Z1347,Z1347⟩,⟨Z2356,Z6780,Z2356,Z2356⟩,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨(R u4 Z563 4),(R (R Z4947 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1544,Z5841,Z1544,Z1544⟩,⟨Z2601,Z7066,Z2601,Z2601⟩,Z3593⟩,⟨⟨Z935,(R (R Z5038 u15 15) u79 79),Z935,Z935⟩,⟨(R (R Z1813 u67 67) u100 100),Z6234,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u117 Z2782 117),Z7356,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3826⟩,⟨⟨Z1135,Z5262,Z1135,Z1135⟩,⟨Z2044,Z6508,Z2044,Z2044⟩,⟨(R u121 Z2940 121),Z7755,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4405⟩⟩,⟨⟨⟨(R u72 (R u68 Z367 68) 72),(R Z4883 u78 78),(R u72 (R u68 Z367 68) 72),(R u72 (R u68 Z367 68) 72)⟩,⟨(R Z1391 u123 123),Z5679,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6823,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3373⟩,⟨⟨Z656,(R (R (R Z4969 u15 15) u79 79) u106 106),Z656,Z656⟩,⟨Z1571,Z5974,Z1571,Z1571⟩,⟨Z2667,Z7116,Z2667,Z2667⟩,Z3683⟩,⟨⟨(R u4 Z986 4),Z5071,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z6314,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),Z7424,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3875⟩,⟨⟨Z1181,Z5338,Z1181,Z1181⟩,⟨(R u57 Z2095 57),Z6578,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2979 121),Z4597⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1274 121),Z5411,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z6719,Z2219,Z2219⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4914 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,(R Z5757 u106 106),Z1496,Z1496⟩,⟨(R Z2476 u47 47),Z6920,(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3458⟩,⟨⟨Z678,(R (R (R Z5004 u15 15) u79 79) u109 109),Z678,Z678⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6068,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u117 Z2737 117),Z7200,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩,⟨⟨Z1082,(R Z5156 u106 106),Z1082,Z1082⟩,⟨Z1952,Z6386,Z1952,Z1952⟩,⟨Z2882,Z7479,Z2882,Z2882⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4792 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1319,(R Z5487 u109 109),Z1319,Z1319⟩,⟨(R Z2318 u47 47),Z6752,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3211⟩,⟨⟨(R Z515 u15 15),(R (R Z4933 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1512 32),(R Z5795 u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7042,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3534⟩,⟨⟨Z877,(R (R Z5024 u15 15) u79 79),Z877,Z877⟩,⟨Z1729,Z6154,Z1729,Z1729⟩,⟨(R u53 Z2754 53),Z7301,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3787⟩,⟨⟨Z1117,(R Z5212 u106 106),Z1117,Z1117⟩,⟨(R Z1998 u47 47),Z6460,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2918 57),Z7661,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4257⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R (R Z4860 u78 78) u106 106) u109 109),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1359,Z5575,Z1359,Z1359⟩,⟨Z2360,Z6784,Z2360,Z2360⟩,Z3327⟩,⟨⟨Z608,(R (R Z4952 u15 15) u79 79),Z608,Z608⟩,⟨(R (R Z1550 u78 78) u96 96),Z5852,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2610,Z7073,Z2610,Z2610⟩,Z3613⟩,⟨⟨Z958,(R (R Z5043 u15 15) u79 79),Z958,Z958⟩,⟨(R u4 Z1822 4),Z6258,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2786 117),Z7371,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3832⟩,⟨⟨Z1156,(R Z5277 u109 109),Z1156,Z1156⟩,⟨(R Z2056 u8 8),Z6526,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7783,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩,Z4497⟩⟩,⟨⟨⟨(R u72 (R u68 Z377 68) 72),(R Z4890 u78 78),(R u72 (R u68 Z377 68) 72),(R u72 (R u68 Z377 68) 72)⟩,⟨(R u32 Z1395 32),(R Z5685 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2433 111),Z6852,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3384⟩,⟨⟨Z660,(R (R Z4973 u15 15) u79 79),Z660,Z660⟩,⟨Z1597,Z5990,Z1597,Z1597⟩,⟨(R Z2691 u60 60),Z7133,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3691⟩,⟨⟨Z1023,Z5086,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z6324,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2836 117),Z7430,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3879⟩,⟨⟨(R u32 Z1191 32),Z5356,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2145,Z6602,Z2145,Z2145⟩,(R u57 Z3012 57),Z4689⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4756 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1288,(R Z5423 u109 109),Z1288,Z1288⟩,⟨(R u111 Z2226 111),Z6732,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3158⟩,⟨⟨Z456,(R (R Z4920 u15 15) u79 79),Z456,Z456⟩,⟨Z1500,(R (R Z5767 u106 106) u109 109),Z1500,Z1500⟩,⟨(R u111 Z2485 111),Z6944,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3477⟩,⟨⟨(R (R (R (R Z807 u76 76) u78 78) u79 79) u96 96),(R (R Z5010 u15 15) u79 79),(R (R (R (R Z807 u76 76) u78 78) u79 79) u96 96),(R (R (R (R Z807 u76 76) u78 78) u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6086,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u117 Z2741 117),Z7234,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩,⟨⟨Z1098,Z5174,Z1098,Z1098⟩,⟨Z1964,Z6410,Z1964,Z1964⟩,⟨Z2897,Z7542,Z2897,Z2897⟩,(R (R (R Z4089 u15 15) u79 79) u109 109)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4805 u78 78) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1330,Z5508,Z1330,Z1330⟩,⟨Z2348,Z6768,Z2348,Z2348⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z4938 u15 15) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u32 Z1516 32),(R Z5822 u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2560,Z7056,Z2560,Z2560⟩,Z3566⟩,⟨⟨Z897,(R (R (R Z5029 u15 15) u79 79) u109 109),Z897,Z897⟩,⟨(R (R Z1761 u66 66) u100 100),Z6182,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u53 Z2758 53),Z7320,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3800⟩,⟨⟨Z1123,Z5233,Z1123,Z1123⟩,⟨(R u111 Z2012 111),Z6478,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2927 57),Z7674,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4297⟩⟩,⟨⟨⟨(R Z304 u8 8),(R (R Z4866 u78 78) u106 106),(R Z304 u8 8),(R Z304 u8 8)⟩,⟨Z1370,Z5586,Z1370,Z1370⟩,⟨Z2364,Z6789,Z2364,Z2364⟩,Z3339⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4957 u15 15) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1555 32),Z5862,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2634,Z7078,Z2634,Z2634⟩,Z3620⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5049 u15 15) u79 79),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u4 Z1831 4),Z6280,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,Z7384,Z2806,Z2806⟩,Z3839⟩,⟨⟨Z1161,Z5301,Z1161,Z1161⟩,⟨(R u72 Z2066 72),Z6542,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u57 Z2953 57),Z7804,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4529⟩⟩,⟨⟨⟨Z387,(R Z4897 u78 78),Z387,Z387⟩,⟨Z1469,Z5692,Z1469,Z1469⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z6863,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,Z3412⟩,⟨⟨Z664,(R (R Z4991 u15 15) u79 79),Z664,Z664⟩,⟨(R (R Z1603 u79 79) u96 96),Z6002,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u124 Z2697 124),Z7148,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3710⟩,⟨⟨(R u53 Z1043 53),Z5108,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1919 u109 109),Z6332,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2846 117),Z7440,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3884⟩,⟨⟨(R u72 Z1218 72),(R Z5365 u109 109),(R u72 Z1218 72),(R u72 Z1218 72)⟩,⟨Z2154,Z6614,Z2154,Z2154⟩,(R u124 Z3092 124),(R (R (R Z4735 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1242 57),(R Z5382 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,Z6638,Z2161,Z2161⟩,(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z4905 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,(R Z5713 u106 106),Z1475,Z1475⟩,⟨(R u64 Z2466 64),Z6874,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3424⟩,⟨⟨Z669,(R (R Z4996 u15 15) u79 79),Z669,Z669⟩,⟨(R u32 Z1614 32),Z6016,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2724 53),Z7163,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3721⟩,⟨⟨(R u117 Z1062 117),Z5134,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,Z6354,Z1942,Z1942⟩,⟨Z2869,Z7457,Z2869,Z2869⟩,(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4764 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1305,Z5453,Z1305,Z1305⟩,⟨Z2264,Z6738,Z2264,Z2264⟩,Z3203⟩,⟨⟨(R (R (R Z487 u66 66) u76 76) u78 78),(R (R Z4926 u15 15) u79 79),(R (R (R Z487 u66 66) u76 76) u78 78),(R (R (R Z487 u66 66) u76 76) u78 78)⟩,⟨Z1505,(R Z5781 u106 106),Z1505,Z1505⟩,⟨Z2495,Z6997,Z2495,Z2495⟩,Z3501⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z6122,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2747 117),Z7281,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3776⟩,⟨⟨Z1104,Z5185,Z1104,Z1104⟩,⟨Z1972,Z6422,Z1972,Z1972⟩,⟨(R Z2907 u128 128),Z7601,(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R (R Z4119 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z249 u8 8),(R (R Z4841 u78 78) u109 109),(R Z249 u8 8),(R Z249 u8 8)⟩,⟨Z1339,Z5555,Z1339,Z1339⟩,⟨Z2353,Z6774,Z2353,Z2353⟩,(R u64 Z3278 64)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4944 u15 15) u79 79) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1531,(R Z5833 u109 109),Z1531,Z1531⟩,⟨Z2582,Z7062,Z2582,Z2582⟩,Z3577⟩,⟨⟨(R Z915 u66 66),(R (R (R Z5035 u15 15) u79 79) u109 109),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1782,Z6206,Z1782,Z1782⟩,⟨(R u53 Z2763 53),Z7339,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3808⟩,⟨⟨Z1128,Z5257,Z1128,Z1128⟩,⟨Z2033,Z6498,Z2033,Z2033⟩,⟨(R u121 Z2933 121),Z7737,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4381 u106 106)⟩⟩,⟨⟨⟨(R u72 (R u68 Z361 68) 72),(R (R Z4879 u78 78) u109 109),(R u72 (R u68 Z361 68) 72),(R u72 (R u68 Z361 68) 72)⟩,⟨Z1379,(R Z5665 u106 106),Z1379,Z1379⟩,⟨Z2388,Z6818,Z2388,Z2388⟩,Z3355⟩,⟨⟨Z653,(R (R Z4965 u15 15) u79 79),Z653,Z653⟩,⟨Z1564,Z5958,Z1564,Z1564⟩,⟨(R Z2661 u123 123),Z7112,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3677⟩,⟨⟨(R u4 Z980 4),Z5061,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z6308,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),Z7407,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3868⟩,⟨⟨Z1178,Z5328,Z1178,Z1178⟩,⟨Z2083,Z6554,Z2083,Z2083⟩,(R u124 (R u121 Z2974 121) 124),(R Z4585 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4745 u15 15) u78 78) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1268 121),Z5402,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u47 47),Z6674,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4910 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,Z5739,Z1485,Z1485⟩,⟨Z2472,Z6913,Z2472,Z2472⟩,Z3451⟩,⟨⟨Z675,(R (R Z5001 u15 15) u79 79),Z675,Z675⟩,⟨(R u32 Z1618 32),Z6060,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2732 53),Z7191,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3729⟩,⟨⟨(R u117 Z1069 117),(R (R Z5149 u106 106) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1948,Z6370,Z1948,Z1948⟩,⟨(R u64 Z2877 64),Z7474,(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4787 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1314,(R Z5473 u109 109),Z1314,Z1314⟩,⟨(R u124 Z2274 124),Z6744,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R (R (R Z492 u66 66) u76 76) u78 78) u106 106),(R (R Z4930 u15 15) u79 79),(R (R (R (R Z492 u66 66) u76 76) u78 78) u106 106),(R (R (R (R Z492 u66 66) u76 76) u78 78) u106 106)⟩,⟨Z1509,(R Z5788 u106 106),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7027,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩,⟨⟨Z859,(R (R (R Z5020 u15 15) u79 79) u106 106),Z859,Z859⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u117 Z2751 117),Z7297,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3783⟩,⟨⟨Z1113,(R Z5198 u106 106),Z1113,Z1113⟩,⟨Z1976,Z6454,Z1976,Z1976⟩,⟨(R Z2911 u128 128),Z7648,(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z4165⟩⟩,⟨⟨⟨(R u72 Z258 72),(R Z4847 u78 78),(R u72 Z258 72),(R u72 Z258 72)⟩,⟨Z1348,Z5568,Z1348,Z1348⟩,⟨Z2357,Z6781,Z2357,Z2357⟩,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨(R u4 Z564 4),(R (R Z4948 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5842,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2602,Z7070,Z2602,Z2602⟩,Z3594⟩,⟨⟨Z938,(R (R Z5040 u15 15) u79 79),Z938,Z938⟩,⟨(R (R Z1814 u67 67) u100 100),Z6236,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u117 Z2783 117),Z7358,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3827⟩,⟨⟨Z1137,Z5267,Z1137,Z1137⟩,⟨(R Z2052 u8 8),Z6512,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2942 121),Z7759,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4473 u106 106)⟩⟩,⟨⟨⟨(R u72 (R u68 Z371 68) 72),(R Z4885 u78 78),(R u72 (R u68 Z371 68) 72),(R u72 (R u68 Z371 68) 72)⟩,⟨(R Z1392 u123 123),(R Z5680 u109 109),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6824,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3375⟩,⟨⟨Z657,(R (R Z4970 u15 15) u79 79),Z657,Z657⟩,⟨Z1590,Z5978,Z1590,Z1590⟩,⟨Z2669,Z7129,Z2669,Z2669⟩,Z3684⟩,⟨⟨(R u4 Z987 4),Z5072,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),Z6316,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2833 117),Z7425,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3876⟩,⟨⟨Z1182,Z5339,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6580,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2981 121),(R Z4625 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),Z5413,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2220 111),Z6723,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z436,(R (R Z4915 u15 15) u79 79),Z436,Z436⟩,⟨Z1497,(R (R Z5761 u106 106) u109 109),Z1497,Z1497⟩,⟨(R u111 Z2481 111),Z6923,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3469⟩,⟨⟨Z758,(R (R Z5005 u15 15) u79 79),Z758,Z758⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6070,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u117 Z2738 117),Z7223,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩,⟨⟨Z1088,(R Z5157 u109 109),Z1088,Z1088⟩,⟨Z1955,Z6394,Z1955,Z1955⟩,⟨Z2891,Z7490,Z2891,Z2891⟩,(R (R Z4049 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4794 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1325,Z5493,Z1325,Z1325⟩,⟨(R Z2319 u47 47),Z6758,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u64 Z3220 64)⟩,⟨⟨Z517,(R (R Z4935 u15 15) u79 79),Z517,Z517⟩,⟨(R u32 Z1513 32),(R Z5817 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7048,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3538⟩,⟨⟨Z879,(R (R Z5025 u15 15) u79 79),Z879,Z879⟩,⟨Z1734,Z6162,Z1734,Z1734⟩,⟨(R u53 Z2755 53),Z7302,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3789⟩,⟨⟨Z1119,Z5215,Z1119,Z1119⟩,⟨(R Z2003 u47 47),Z6462,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2920 57),Z7662,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4265⟩⟩,⟨⟨⟨Z281,(R (R Z4861 u78 78) u106 106),Z281,Z281⟩,⟨Z1363,Z5576,Z1363,Z1363⟩,⟨Z2361,Z6785,Z2361,Z2361⟩,Z3331⟩,⟨⟨Z609,(R (R Z4954 u15 15) u79 79),Z609,Z609⟩,⟨(R (R Z1552 u78 78) u96 96),Z5855,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2611,Z7074,Z2611,Z2611⟩,Z3616⟩,⟨⟨Z961,(R (R Z5045 u15 15) u79 79),Z961,Z961⟩,⟨(R u4 Z1825 4),Z6262,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2787 117),Z7373,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3833⟩,⟨⟨Z1157,(R Z5287 u109 109),Z1157,Z1157⟩,⟨Z2059,Z6534,Z2059,Z2059⟩,⟨Z2946,Z7797,Z2946,Z2946⟩,Z4509⟩⟩,⟨⟨⟨(R u72 (R u68 Z378 68) 72),(R Z4892 u78 78),(R u72 (R u68 Z378 68) 72),(R u72 (R u68 Z378 68) 72)⟩,⟨(R u124 Z1424 124),(R Z5686 u109 109),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u111 Z2435 111),Z6856,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3385⟩,⟨⟨Z661,(R (R Z4975 u15 15) u79 79),Z661,Z661⟩,⟨(R (R Z1600 u79 79) u96 96),Z5994,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2692 u60 60),Z7139,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3692⟩,⟨⟨(R u53 Z1027 53),Z5087,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z6326,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),Z7432,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3881⟩,⟨⟨(R u32 Z1197 32),Z5357,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2147,Z6604,Z2147,Z2147⟩,(R u57 Z3013 57),Z4703⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4758 u78 78) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1296,Z5424,Z1296,Z1296⟩,⟨(R u111 Z2228 111),Z6733,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u64 Z3172 64)⟩,⟨⟨Z459,(R (R Z4921 u15 15) u79 79),Z459,Z459⟩,⟨(R u32 Z1501 32),(R Z5770 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2487 111),Z6967,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3481⟩,⟨⟨(R u1 Z814 1),(R (R Z5011 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6106,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u117 Z2742 117),Z7236,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩,⟨⟨Z1100,Z5176,Z1100,Z1100⟩,⟨Z1965,Z6412,Z1965,Z1965⟩,⟨Z2898,Z7574,Z2898,Z2898⟩,(R (R Z4095 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4812 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1331,(R Z5524 u109 109),Z1331,Z1331⟩,⟨Z2349,Z6769,Z2349,Z2349⟩,(R u64 Z3267 64)⟩,⟨⟨(R u4 Z548 4),(R (R Z4940 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1517,(R Z5826 u109 109),Z1517,Z1517⟩,⟨Z2573,Z7057,Z2573,Z2573⟩,Z3568⟩,⟨⟨Z908,(R (R (R Z5030 u15 15) u79 79) u109 109),Z908,Z908⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z6186,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u53 Z2759 53),Z7323,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3801⟩,⟨⟨Z1124,Z5234,Z1124,Z1124⟩,⟨(R u111 Z2021 111),Z6480,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2928 57),Z7678,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4309⟩⟩,⟨⟨⟨(R (R Z306 u8 8) u15 15),(R (R Z4867 u78 78) u106 106),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1372,Z5654,Z1372,Z1372⟩,⟨Z2365,Z6791,Z2365,Z2365⟩,Z3341⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4958 u15 15) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1557 32),Z5865,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2635,Z7080,Z2635,Z2635⟩,Z3641⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5050 u15 15) u79 79),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u4 Z1833 4),Z6294,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2809 53),Z7386,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3840⟩,⟨⟨Z1163,Z5302,Z1163,Z1163⟩,⟨Z2070,Z6546,Z2070,Z2070⟩,⟨(R u57 Z2954 57),Z7819,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4553 u106 106)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z4899 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1470,Z5697,Z1470,Z1470⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z6864,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,Z3413⟩,⟨⟨Z665,(R (R (R Z4992 u15 15) u79 79) u106 106),Z665,Z665⟩,⟨(R (R Z1604 u79 79) u96 96),Z6004,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u124 Z2703 124),Z7154,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3712⟩,⟨⟨(R u117 Z1053 117),Z5109,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z6334,Z1924,Z1924⟩,⟨(R u117 Z2847 117),Z7447,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3885⟩,⟨⟨(R u72 Z1224 72),Z5372,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z2157,Z6622,Z2157,Z2157⟩,(R u124 Z3093 124),(R (R (R Z4736 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1244 57),Z5389,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2162,Z6654,Z2162,Z2162⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z4906 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1476,(R Z5717 u109 109),Z1476,Z1476⟩,⟨(R u64 Z2468 64),Z6886,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3425⟩,⟨⟨Z670,(R (R Z4997 u15 15) u79 79),Z670,Z670⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6022,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u53 Z2725 53),Z7173,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3725⟩,⟨⟨(R u117 Z1064 117),Z5137,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,Z6358,Z1945,Z1945⟩,⟨Z2871,Z7462,Z2871,Z2871⟩,(R Z4001 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4767 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1310,(R Z5456 u109 109),Z1310,Z1310⟩,⟨(R Z2266 u60 60),Z6739,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3204⟩,⟨⟨(R (R (R (R Z488 u66 66) u76 76) u78 78) u106 106),(R (R (R Z4927 u15 15) u79 79) u106 106),(R (R (R (R Z488 u66 66) u76 76) u78 78) u106 106),(R (R (R (R Z488 u66 66) u76 76) u78 78) u106 106)⟩,⟨Z1506,(R Z5782 u106 106),Z1506,Z1506⟩,⟨Z2498,Z7005,Z2498,Z2498⟩,Z3503⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z6126,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2748 117),Z7293,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3778⟩,⟨⟨Z1105,Z5186,Z1105,Z1105⟩,⟨Z1973,Z6426,Z1973,Z1973⟩,⟨Z2908,Z7633,Z2908,Z2908⟩,Z4141⟩⟩,⟨⟨⟨(R Z250 u8 8),(R Z4842 u78 78),(R Z250 u8 8),(R Z250 u8 8)⟩,⟨Z1341,(R Z5562 u109 109),Z1341,Z1341⟩,⟨Z2354,Z6775,Z2354,Z2354⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z4945 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1533,(R Z5834 u109 109),Z1533,Z1533⟩,⟨Z2583,Z7063,Z2583,Z2583⟩,Z3589⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R Z5036 u15 15) u79 79),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1802,Z6214,Z1802,Z1802⟩,⟨(R u117 Z2780 117),Z7341,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3809⟩,⟨⟨Z1129,(R Z5258 u106 106),Z1129,Z1129⟩,⟨Z2036,Z6500,Z2036,Z2036⟩,⟨(R u121 Z2934 121),Z7743,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4389 u109 109)⟩⟩,⟨⟨⟨(R u72 (R u68 Z365 68) 72),(R (R Z4881 u78 78) u109 109),(R u72 (R u68 Z365 68) 72),(R u72 (R u68 Z365 68) 72)⟩,⟨(R Z1389 u123 123),(R Z5670 u106 106),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2395 u106 106) u109 109),Z6821,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3357⟩,⟨⟨Z654,(R (R Z4967 u15 15) u79 79),Z654,Z654⟩,⟨Z1566,Z5966,Z1566,Z1566⟩,⟨(R Z2665 u123 123),Z7113,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3679⟩,⟨⟨(R u4 Z982 4),(R Z5065 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z6310,Z1871,Z1871⟩,⟨(R u53 Z2820 53),Z7411,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3873⟩,⟨⟨Z1179,(R Z5332 u109 109),Z1179,Z1179⟩,⟨(R u57 Z2086 57),Z6562,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 (R u121 Z2976 121) 124),(R Z4587 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1270 121),Z5407,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2215 u47 47),Z6694,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,Z5745,Z1487,Z1487⟩,⟨(R u64 Z2473 64),Z6917,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3454⟩,⟨⟨Z676,(R (R (R Z5002 u15 15) u79 79) u106 106),Z676,Z676⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6062,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u53 Z2735 53),Z7195,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3732⟩,⟨⟨Z1070,(R Z5150 u106 106),Z1070,Z1070⟩,⟨Z1949,Z6378,Z1949,Z1949⟩,⟨Z2878,Z7475,Z2878,Z2878⟩,(R Z4033 u78 78)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4789 u78 78) u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1315,Z5476,Z1315,Z1315⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6746,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,(R Z3208 u128 128)⟩,⟨⟨Z493,(R (R Z4931 u15 15) u79 79),Z493,Z493⟩,⟨Z1510,(R Z5790 u109 109),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7038,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩,⟨⟨Z864,(R (R (R Z5021 u15 15) u79 79) u109 109),Z864,Z864⟩,⟨Z1717,Z6146,Z1717,Z1717⟩,⟨(R u117 Z2752 117),Z7298,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3784⟩,⟨⟨Z1114,(R Z5200 u109 109),Z1114,Z1114⟩,⟨Z1977,Z6456,Z1977,Z1977⟩,⟨(R u57 Z2916 57),Z7656,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4173⟩⟩,⟨⟨⟨Z264,(R Z4848 u78 78),Z264,Z264⟩,⟨Z1349,Z5570,Z1349,Z1349⟩,⟨Z2358,Z6782,Z2358,Z2358⟩,Z3317⟩,⟨⟨Z599,(R (R Z4950 u15 15) u79 79),Z599,Z599⟩,⟨(R Z1548 u96 96),Z5846,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2607,Z7071,Z2607,Z2607⟩,Z3595⟩,⟨⟨Z942,(R (R Z5041 u15 15) u79 79),Z942,Z942⟩,⟨(R (R Z1815 u67 67) u100 100),Z6246,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u117 Z2784 117),Z7364,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3828⟩,⟨⟨Z1146,(R Z5273 u106 106),Z1146,Z1146⟩,⟨(R Z2053 u8 8),Z6518,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2943 121),Z7772,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4481 u109 109)⟩⟩,⟨⟨⟨(R u72 (R u68 Z372 68) 72),(R Z4887 u78 78),(R u72 (R u68 Z372 68) 72),(R u72 (R u68 Z372 68) 72)⟩,⟨(R Z1393 u123 123),(R Z5681 u109 109),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6825,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3380⟩,⟨⟨Z658,(R (R (R Z4971 u15 15) u79 79) u109 109),Z658,Z658⟩,⟨Z1592,Z5982,Z1592,Z1592⟩,⟨Z2673,Z7131,Z2673,Z2673⟩,Z3689⟩,⟨⟨(R u4 Z989 4),Z5074,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),Z6318,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2834 117),Z7428,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3877⟩,⟨⟨(R u32 Z1184 32),Z5352,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2125 121),Z6582,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3010 57),(R Z4633 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4752 u78 78),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u121 Z1277 121),Z5414,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2222 111),Z6725,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z440,(R (R Z4917 u15 15) u79 79),Z440,Z440⟩,⟨Z1498,(R (R Z5764 u106 106) u109 109),Z1498,Z1498⟩,⟨(R u111 Z2482 111),Z6928,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3470⟩,⟨⟨(R u32 Z774 32),(R (R Z5007 u15 15) u79 79),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1623 32),Z6072,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2739 117),Z7230,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3738⟩,⟨⟨Z1093,Z5164,Z1093,Z1093⟩,⟨Z1959,Z6402,Z1959,Z1959⟩,⟨Z2892,Z7515,Z2892,Z2892⟩,(R (R Z4053 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4797 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1326,Z5498,Z1326,Z1326⟩,⟨Z2320,Z6764,Z2320,Z2320⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4936 u15 15) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u32 Z1514 32),(R Z5819 u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7049,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3540⟩,⟨⟨Z882,(R (R Z5027 u15 15) u79 79),Z882,Z882⟩,⟨Z1744,Z6174,Z1744,Z1744⟩,⟨(R u53 Z2756 53),Z7303,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3794⟩,⟨⟨Z1120,Z5221,Z1120,Z1120⟩,⟨(R u111 Z2008 111),Z6470,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2922 57),Z7663,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4273 u106 106)⟩⟩,⟨⟨⟨(R (R Z302 u8 8) u15 15),(R (R Z4862 u78 78) u106 106),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1368,Z5579,Z1368,Z1368⟩,⟨Z2362,Z6787,Z2362,Z2362⟩,Z3333⟩,⟨⟨Z618,(R (R Z4955 u15 15) u79 79),Z618,Z618⟩,⟨Z1553,Z5856,Z1553,Z1553⟩,⟨Z2622,Z7076,Z2622,Z2622⟩,Z3617⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5046 u15 15) u79 79),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u4 Z1827 4),Z6270,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2788 117),Z7379,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3835⟩,⟨⟨Z1158,Z5294,Z1158,Z1158⟩,⟨(R u72 Z2060 72),Z6536,(R u72 Z2060 72),(R u72 Z2060 72)⟩,⟨(R u57 Z2951 57),Z7799,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4511⟩⟩,⟨⟨⟨(R u72 (R u68 Z379 68) 72),(R Z4893 u78 78),(R u72 (R u68 Z379 68) 72),(R u72 (R u68 Z379 68) 72)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5687,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u111 Z2444 111),Z6857,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3386⟩,⟨⟨Z662,(R (R Z4977 u15 15) u79 79),Z662,Z662⟩,⟨(R Z1601 u96 96),Z5996,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2693,Z7141,Z2693,Z2693⟩,Z3696⟩,⟨⟨(R u53 Z1032 53),(R Z5094 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z6328,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2844 117),Z7434,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3882⟩,⟨⟨(R u72 Z1211 72),Z5359,(R u72 Z1211 72),(R u72 Z1211 72)⟩,⟨Z2149,Z6606,Z2149,Z2149⟩,(R u57 Z3014 57),(R (R (R Z4733 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4760 u78 78) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1299,Z5429,Z1299,Z1299⟩,⟨(R u111 Z2233 111),Z6734,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u64 Z3173 64)⟩,⟨⟨Z461,(R (R Z4922 u15 15) u79 79),Z461,Z461⟩,⟨(R u32 Z1502 32),(R Z5772 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2489 111),Z6971,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3489⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1627 32),Z6110,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u117 Z2743 117),Z7244,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3758⟩,⟨⟨Z1101,Z5177,Z1101,Z1101⟩,⟨Z1968,Z6414,Z1968,Z1968⟩,⟨Z2901,Z7584,Z2901,Z2901⟩,(R (R Z4101 u15 15) u79 79)⟩⟩,⟨⟨⟨Z225,(R (R Z4816 u78 78) u106 106),Z225,Z225⟩,⟨Z1336,Z5531,Z1336,Z1336⟩,⟨Z2350,Z6770,Z2350,Z2350⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z4941 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1518,(R Z5827 u109 109),Z1518,Z1518⟩,⟨Z2576,Z7058,Z2576,Z2576⟩,Z3569⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R (R Z5031 u15 15) u79 79) u109 109),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6190,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u53 Z2760 53),Z7328,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3803⟩,⟨⟨Z1125,Z5247,Z1125,Z1125⟩,⟨Z2026,Z6486,Z2026,Z2026⟩,⟨(R u57 Z2929 57),Z7683,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4311⟩⟩,⟨⟨⟨(R u72 Z310 72),(R (R Z4876 u78 78) u109 109),(R u72 Z310 72),(R u72 Z310 72)⟩,⟨Z1373,Z5659,Z1373,Z1373⟩,⟨Z2366,Z6800,Z2366,Z2366⟩,Z3351⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4959 u15 15) u79 79),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1558 32),Z5868,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2639,Z7087,Z2639,Z2639⟩,Z3671⟩,⟨⟨(R Z969 u67 67),(R (R Z5052 u15 15) u79 79),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u4 Z1834 4),Z6298,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2810 53),Z7388,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3854⟩,⟨⟨Z1164,Z5309,Z1164,Z1164⟩,⟨(R u72 Z2072 72),Z6548,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u57 Z2955 57),Z7833,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4557 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z4900 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1471,Z5701,Z1471,Z1471⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z6865,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,Z3417⟩,⟨⟨Z666,(R (R Z4993 u15 15) u79 79),Z666,Z666⟩,⟨(R u32 Z1608 32),Z6006,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2715 u84 84) u100 100),Z7158,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3713⟩,⟨⟨(R u117 Z1056 117),Z5113,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,Z6336,Z1935,Z1935⟩,⟨(R u117 Z2848 117),Z7449,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3889⟩,⟨⟨(R (R Z1230 u84 84) u96 96),(R Z5375 u106 106),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2158,Z6630,Z2158,Z2158⟩,(R u124 Z3094 124),(R (R (R Z4737 u15 15) u78 78) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22790 ok22790)
