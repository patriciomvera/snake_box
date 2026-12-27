import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31184 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178833) (lf 127553416003606) (lf 155653)) (node (lf 15637881001) (lf 125351037190149) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1135043453861691438) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 1022405086409916438) (lf 811083) (lf 811083))) (node (node (lf 1006739467) (lf 3539325) (lf 91270471270436) (lf 1006739467)) (node (lf 1466515) (lf 1026915279751708702) (lf 1466515) (lf 1466515)) (node (lf 6107586579) (lf 1080977167783411770) (lf 6107586579) (lf 6107586579)) (node (lf 132507057660081) (lf 1130506872374657072) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 1026915281966759980) (lf 15571058792) (lf 14161207443)) (node (lf 33539064504365) (lf 131948912263198) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297584074776) (lf 1026932873683042380) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023639) (lf 5682272791614206427148) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454287) (lf 117656670355514) (lf 18144022454287) (lf 18144022454287)) (node (lf 8486466157489772093574) (lf 8855401020266358947884) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731139018789) (lf 9298276031209849946212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 108861181181966) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3490139) (lf 8560081968405024210970) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1035953265466703877) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131406606491847) (lf 9150503893848021368884) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056363) (lf 1130506870898262042) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017446539126980612) (lf 9060073502) (lf 103365904662576) (lf 81000834017446539126980612)) (node (lf 103916265447573) (lf 918833285130780702) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564237461) (lf 8456454202) (lf 14564237461) (lf 14564237461)) (node (lf 811059) (lf 1022424880169648188) (lf 811059) (lf 811059))) (node (node (lf 963853893275631750) (lf 9060171822) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548465) (lf 1135033558256893982) (lf 1548465) (lf 1548465)) (node (lf 136904298930329) (lf 1080977168723214414) (lf 136904298930329) (lf 136904298930329)) (node (lf 9187586568371679461560) (lf 87970325725196) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11208532131) (lf 136348502523962) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1026915281496997932) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 1022401787203895308) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260709) (lf 84672327663636) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3424615) (lf 999917874867535898) (lf 1105927)) (node (lf 130304812884109) (lf 1080990363466727526) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843418129) (lf 8412724202890844700724) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177933) (lf 1022420480244023328) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 126450682544135) (lf 14899675192) (lf 1187857)) (node (lf 12416508055) (lf 131948912001054) (lf 12416508055) (lf 12416508055)) (node (lf 65426780905495) (lf 1117024657037197370) (lf 65426780905495) (lf 65426780905495)) (node (lf 1859763) (lf 15235334214) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 9060728878) (lf 10805780629) (lf 10805780629)) (node (lf 14161600707) (lf 7896017206044386557996) (lf 14161600707) (lf 14161600707)) (node (lf 15034212558) (lf 1117015860944044122) (lf 15034212558) (lf 15034212558)) (node (lf 139104127525053) (lf 122060555780108) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125905692598437) (lf 1080976068271767557) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 98964502642734) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498665) (lf 1022398488803180558) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522869) (lf 101165002326036) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187975) (lf 3506545) (lf 7674692299359418548256) (lf 1187975)) (node (lf 11216124826914795094032) (lf 1135043454465704056) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556937) (lf 9298276004821570879540) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735119) (lf 1130506871569350692) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 810742499852582956) (lf 14765555780) (lf 11879456909)) (node (lf 1515673) (lf 1008919572671741982) (lf 1515673) (lf 1515673)) (node (lf 135804653068439) (lf 9298122895628379537484) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549813) (lf 127558584352872) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403070090) (lf 1026919680147488820) (lf 10403070090) (lf 10403070090)) (node (lf 47834058006599) (lf 1080958476085575724) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709890961569) (lf 8855464099248444571744) (lf 123709890961569) (lf 123709890961569)) (node (lf 3383707) (lf 999883789201260558) (lf 3383707) (lf 3383707))) (node (node (lf 3825541159) (lf 1135020364855738446) (lf 3825541159) (lf 3825541159)) (node (lf 121509793849485) (lf 1135020364117164078) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789388457) (lf 1022405086275698708) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293509) (lf 84672461881366) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 990879889286758426) (lf 548875)) (node (lf 3959808043) (lf 136347495645189) (lf 3959808043) (lf 3959808043)) (node (lf 12322920480632667160590) (lf 98962086772788) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958125) (lf 1022431474689376278) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 3441023) (lf 103365099356196) (lf 11476770955)) (node (lf 31339638464533) (lf 1135001672419213342) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 117653784674362) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 1044959919931719728) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 1116987273641295877) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 1026943867054456862) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885015) (lf 9298239989218691383372) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164312) (lf 6125012663782550487052) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1318945) (lf 9060433978) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 1026915279752085548) (lf 5436416071) (lf 5436416071)) (node (lf 107598382910851810972958756) (lf 9298240003512342544486) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227927) (lf 122060555796494) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3408225) (lf 999900282681229338) (lf 1597587)) (node (lf 97318390292621) (lf 1080989263820882020) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191291231262545068174) (lf 927840485325258804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194661) (lf 124809334964250) (lf 7584194661) (lf 7584194661))) (node (node (lf 774698310208405636) (lf 3892559877) (lf 114361021104176) (lf 774698310208405636)) (node (lf 134702322458773) (lf 1026919677798285342) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482261) (lf 1117015860944044090) (lf 16443482261) (lf 16443482261)) (node (lf 2056437) (lf 138003474776124) (lf 2056437) (lf 2056437))) (node (node (lf 3825410071) (lf 117656670355502) (lf 3825410071) (lf 3825410071)) (node (lf 1450145) (lf 1135043453861691422) (lf 1450145) (lf 1450145)) (node (lf 1558312547386998810) (lf 1080981565830021206) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1024123) (lf 96766418878476) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 8456192005) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 9150666019036560490540) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777095) (lf 1022418279878557708) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260711) (lf 7969714097152671875092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3309929) (lf 127553684439066) (lf 581639)) (node (lf 8707709976289488486540) (lf 1117019160485757030) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901283135817486237712) (lf 1008905281033994292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906676909) (lf 1022435873407041568) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 136348502523934) (lf 114361826410556) (lf 5435957263)) (node (lf 1368215) (lf 927853678659469342) (lf 1368215) (lf 1368215)) (node (lf 122610110882003) (lf 136347898544186) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389599349) (lf 1044959922079203408) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942553) (lf 918833285130780677) (lf 14563942553) (lf 14563942553)) (node (lf 11953832472922519257092) (lf 8486313016404165951532) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332287299617) (lf 1135032458745249882) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548160517701820) (lf 127552744914956) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8412526037914533249156) (lf 1135019265209892940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 6040272942) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 1022420479036063758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309881) (lf 103364025614356) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187973) (lf 3252619) (lf 107762877497376) (lf 1187973)) (node (lf 11879686289) (lf 136348368355448) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579089) (lf 963882476215304250) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194319) (lf 124809469263908) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027202705) (lf 94567060160556) (lf 122060556255302) (lf 14027202705)) (node (lf 12416622745) (lf 1135020364117164062) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 1117004865827717196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 5682236762817187397644) (lf 2023543) (lf 2023543))) (node (node (lf 1812111373) (lf 1116991671687872517) (lf 1812111373) (lf 1812111373)) (node (lf 98531217785703672605851654) (lf 7600977387255553949740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8302034753247350751392) (lf 9150621011627589025888) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260681) (lf 7674566188674247294990) (lf 3260681) (lf 3260681))) (node (node (lf 7046766629) (lf 1008923973335646294) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301325) (lf 131948912263214) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579048063176) (lf 1022418280415428628) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227975) (lf 87970996813846) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 990882088310046746) (lf 1138821)) (node (lf 1417261) (lf 138547391594586) (lf 1417261) (lf 1417261)) (node (lf 122609573945543) (lf 1080962874132086836) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941675) (lf 1044959918186889238) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 8925855751) (lf 14765293604) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 117653515911198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352149) (lf 1135024762163740730) (lf 14564352149) (lf 14564352149)) (node (lf 974965) (lf 1022420481854636088) (lf 974965) (lf 974965))) (node (node (lf 12147925139) (lf 1135001673023848492) (lf 12147925139) (lf 12147925139)) (node (lf 8389107765) (lf 123153758814238) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509721) (lf 1135019264740130892) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 999883789067042828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 53328528793625) (lf 125353251864634) (lf 53328528793625) (lf 53328528793625)) (node (lf 5973286981) (lf 1135001672419590188) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 1135033558391292006) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375389) (lf 5903633724897170210836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106501) (lf 3375461) (lf 7674692296060883664922) (lf 106501)) (node (lf 103915728511141) (lf 1117018059967332359) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092016033906830) (lf 8855401024664405458996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389501029) (lf 1044959918455324698) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 113258757996574) (lf 127555160834096) (lf 1171471)) (node (lf 9002839869819446395028) (lf 98964502642718) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854691476) (lf 1080989262411497530) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2056439) (lf 15235252284) (lf 2056439) (lf 2056439))) (node (node (lf 5972893717) (lf 126450682675205) (lf 5972893717) (lf 5972893717)) (node (lf 12416589985) (lf 963864884029014060) (lf 12416589985) (lf 12416589985)) (node (lf 16980386013) (lf 1008923972731666518) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 990895281510252556) (lf 2072827) (lf 2072827))) (node (node (lf 55528894308389) (lf 927853682350473292) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1116987274044571692) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 1022435872064864268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457325) (lf 6936714443421567451156) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3506539) (lf 90170691190816) (lf 1630343)) (node (lf 25841409253391) (lf 126452293746693) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573325) (lf 9298185932829023305780) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 138003608764448) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 138547525812254) (lf 1044956072446328892) (lf 3288604689)) (node (lf 1515577) (lf 1026932871938015262) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 8855365009061525962828) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 124809469689944) (lf 8389566517) (lf 8389566517))) (node (node (lf 6107160603) (lf 963869285229969460) (lf 6107160603) (lf 6107160603)) (node (lf 125907840311491) (lf 810742499382820908) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401054597152) (lf 126452293746778) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 210015244730486) (lf 6936651389728249266190) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 10846892702916925472774) (lf 113255738097669) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12248998395249496195084) (lf 131948912001070) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789404901) (lf 124809469083662) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473723) (lf 114359142055956) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253521) (lf 3187075) (lf 8560226086891635212320) (lf 1253521)) (node (lf 16174686353) (lf 138546921832455) (lf 16174686353) (lf 16174686353)) (node (lf 8265082710607389065360) (lf 1035940071326974010) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129454063665) (lf 1022413883576811558) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 927836090164428844) (lf 118761215164496) (lf 3422724115)) (node (lf 16711622825) (lf 1026938369496236062) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348809) (lf 8486511192379956658252) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800679) (lf 78074720927756) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093911061) (lf 1135006071204577332) (lf 4093911061) (lf 4093911061)) (node (lf 127007486189767) (lf 8486421102795223040044) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013430876934635680) (lf 1080987064327864416) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162383) (lf 6936714440123032567822) (lf 3162383) (lf 3162383))) (node (node (lf 11342766245) (lf 1080981567373705302) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629901) (lf 1117015860944044078) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579047833768) (lf 1022435872601735188) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375437) (lf 990900779739562006) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 91269800181786) (lf 1138823)) (node (lf 33538124849165) (lf 9060728922) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609573945487) (lf 7896125296833490157620) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958059) (lf 1130491477735243802) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 138547525812229) (lf 103365233573926) (lf 1155085)) (node (lf 103915996995749) (lf 136347495284766) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832836805) (lf 126450683035706) (lf 14832836805) (lf 14832836805)) (node (lf 974947) (lf 122058139525176) (lf 974947) (lf 974947))) (node (node (lf 84023517438318590189256710) (lf 94567060717612) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16980091053) (lf 1135032458745249822) (lf 16980091053) (lf 16980091053)) (node (lf 15101272217) (lf 1008919574685155406) (lf 15101272217) (lf 15101272217)) (node (lf 136904835801273) (lf 6936696424625011425292) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813465) (lf 131950321729594) (lf 15100813465) (lf 15100813465)) (node (lf 7047159881) (lf 9298167914032467279916) (lf 7047159881) (lf 7047159881)) (node (lf 9003056068993060733092) (lf 1135043453995942008) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522845) (lf 6936669407425293664276) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155205) (lf 3506533) (lf 103364428267546) (lf 1155205)) (node (lf 130304007577741) (lf 125353252077668) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 1080962874132348980) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389500973) (lf 1022407286104293408) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370651179753903570950) (lf 125353251864606) (lf 114361557975096) (lf 81605370651179753903570950)) (node (lf 12416606359) (lf 6040272926) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 1080990361923141690) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 1022431477910601798) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 136348502523950) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 94566456082476) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 9298276023513268551766) (lf 123710025162959) (lf 123710025162959)) (node (lf 1711436586065756220) (lf 990900779068473356) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88255274414894044227608580) (lf 1026932871938015237) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6107521091) (lf 98962086723630) (lf 6107521091) (lf 6107521091)) (node (lf 9076870067985174806694) (lf 138003608600588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 90169885884436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598033) (lf 3408241) (lf 96767761055776) (lf 598033)) (node (lf 1450033) (lf 131949851967493) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 1035926878798266420) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210991) (lf 1022408385884373028) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715087) (lf 9060728862) (lf 7969930296323065118788) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 1135019264605519902) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631495) (lf 963882476483821644) (lf 122609976631495) (lf 122609976631495)) (node (lf 2040053) (lf 15235530972) (lf 2040053) (lf 2040053))) (node (node (lf 10403070090) (lf 98965106933812) (lf 10403070090) (lf 10403070090)) (node (lf 15369576645) (lf 94564040261676) (lf 15369576645) (lf 15369576645)) (node (lf 123710025179345) (lf 1135043453861691482) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227907) (lf 5903651735997144842254) (lf 3227907) (lf 3227907))) (node (node (lf 1035920284480454790) (lf 1117005965339246597) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531337228) (lf 963882476215304238) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132506789404841) (lf 9530466318) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 127553281785876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646745) (lf 3416479) (lf 14899478560) (lf 1646745)) (node (lf 1482931) (lf 918828887084204062) (lf 1482931) (lf 1482931)) (node (lf 8855446076609772716176) (lf 112158642372666) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488242360368) (lf 1044959919260631078) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013707411) (lf 94566926204972) (lf 14765719640) (lf 12013707411)) (node (lf 11585104750433446215706) (lf 117656200593438) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12691900407449987498056) (lf 8486529206778466173004) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130775) (lf 6493920523659648335884) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279055281669750796) (lf 112159112134714) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 127008023109831) (lf 918828890439909420) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892579) (lf 9298194966416557129828) (lf 1892579) (lf 1892579)) (node (lf 3326223) (lf 96766553096206) (lf 3326223) (lf 3326223))) (node (node (lf 12416524453) (lf 1135024762768031830) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132620) (lf 1135033558256893998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 1044959918052671508) (lf 893003) (lf 893003)) (node (lf 3359055) (lf 114359276273686) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 6936696432321592819738) (lf 548869)) (node (lf 1400875) (lf 125353251864666) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 138546921832494) (lf 43435743043599) (lf 43435743043599)) (node (lf 811051) (lf 1022408384944848918) (lf 811051) (lf 811051))) (node (node (lf 1812062219) (lf 3359103) (lf 6936768495413189017636) (lf 1812062219)) (node (lf 1482805) (lf 1035922479140667422) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 1117005965339246650) (lf 1761491) (lf 1761491)) (node (lf 132506789224625) (lf 1022431476434206768) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 1035922479140667397) (lf 15571075176) (lf 12013756563)) (node (lf 4094124085) (lf 136347495645214) (lf 4094124085) (lf 4094124085)) (node (lf 12691900407449987383320) (lf 8855473095452583051340) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2039929) (lf 5903633720499123699724) (lf 2039929) (lf 2039929))) (node (node (lf 18144022421519) (lf 117656804573242) (lf 18144022421519) (lf 18144022421519)) (node (lf 8486466157489704943750) (lf 9298122878036193493036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 64328208785445) (lf 1117018060370149476) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326229) (lf 114358739402766) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3539291) (lf 96767358402586) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 1035953267547095140) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439662223) (lf 9298077846437966217268) (lf 122609439662223) (lf 122609439662223)) (node (lf 1663147) (lf 1022425977399590938) (lf 1663147) (lf 1663147))) (node (node (lf 112709673787531) (lf 98959536406533) (lf 107763951239216) (lf 112709673787531)) (node (lf 101716973625493) (lf 963869282075574302) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449493) (lf 1026943867054456890) (lf 16443449493) (lf 16443449493)) (node (lf 679987) (lf 1022425979681292348) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 112159112134702) (lf 1253401) (lf 1253401)) (node (lf 1548449) (lf 126452293746718) (lf 1548449) (lf 1548449)) (node (lf 9150593986187843141784) (lf 9298276019115222040654) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531562716496056) (lf 6936714439023520940044) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476967587) (lf 138546787074053) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 8855473077860397006892) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 1022405085738827788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 6789122476433113088020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 122887) (lf 3457383) (lf 122060555894810) (lf 122887)) (node (lf 6936768500368374268044) (lf 1117019159478976517) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192777) (lf 8855446060660679245876) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177901) (lf 1022424878290599968) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140973581) (lf 126452897726494) (lf 107764756545596) (lf 1140973581)) (node (lf 16577405095) (lf 136347495383070) (lf 16577405095) (lf 16577405095)) (node (lf 12618104419557713788998) (lf 1135039055815114810) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1728691) (lf 16845946950) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 98959939239941) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 810742496966901804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269340878) (lf 123153758814298) (lf 123160269340878) (lf 123160269340878)) (node (lf 1139548161054703836) (lf 1044956069225103372) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125906229502117) (lf 1080976069681348684) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893198019) (lf 112155286781998) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 1022401787338113038) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178809) (lf 7674692292762348781588) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253511) (lf 3359091) (lf 7969840204539308245024) (lf 1253511)) (node (lf 11216124826914660876304) (lf 1135043453861691399) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579145) (lf 1116991672091082804) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735087) (lf 1022424878559035428) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 810742499986800684) (lf 14899773508) (lf 14026940557)) (node (lf 2039993) (lf 1035941170838618142) (lf 2039993) (lf 2039993)) (node (lf 9076798002144061571270) (lf 963882478899740748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007269) (lf 1859806) (lf 2007269) (lf 2007269))) (node (node (lf 2214813717) (lf 1035926877187244037) (lf 2214813717) (lf 2214813717)) (node (lf 47834057990211) (lf 1116987273641410604) (lf 47834057990211) (lf 47834057990211)) (node (lf 123709890896033) (lf 9150612004428334268512) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178761) (lf 8559982882616152113166) (lf 3178761) (lf 3178761))) (node (node (lf 7046766631) (lf 113258758389838) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301381) (lf 117653784674350) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899593) (lf 1022407285298987028) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342661) (lf 6789122477532624715798) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 999887088541499418) (lf 286739)) (node (lf 11611234467) (lf 136348368306266) (lf 11611234467) (lf 11611234467)) (node (lf 114912858300615) (lf 1008905279020417076) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941731) (lf 1022435872735952918) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 3473791) (lf 107763145932836) (lf 13624254603)) (node (lf 64325255864357) (lf 94566456066078) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1008923970718318650) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 11811971120) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3556974613) (lf 1116987274514333740) (lf 3556974613) (lf 3556974613)) (node (lf 8389107771) (lf 1035951066443415582) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 1080976069211586636) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466164280) (lf 6936669403027247153164) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214846489) (lf 123151745236997) (lf 2214846489) (lf 2214846489)) (node (lf 5973286983) (lf 1035922479141044268) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 1080990362862747750) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 14765113358) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3473761) (lf 101165404979226) (lf 1597603)) (node (lf 103915460059301) (lf 1080989263955099748) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781587041621250719886) (lf 8855364995867386429492) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389533805) (lf 138003474497562) (lf 8389533805) (lf 8389533805))) (node (node (lf 918813498284261508) (lf 8925954078) (lf 118759067680816) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 1080962874132037662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443285653) (lf 1135030259721961530) (lf 16443285653) (lf 16443285653)) (node (lf 2007267) (lf 124809469460540) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 117656804573230) (lf 5972893719) (lf 5972893719)) (node (lf 12685090993) (lf 136347898544158) (lf 12685090993) (lf 12685090993)) (node (lf 12765696388194831515674) (lf 1117010363385856086) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1040507) (lf 990893082486964236) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 8926511162) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 9298239971626505338924) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777063) (lf 1022420478901846028) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309863) (lf 990879888884105236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3359083) (lf 6493992592248802672672) (lf 1171591)) (node (lf 8707709974640019669132) (lf 1135033558256893957) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461298454544) (lf 8486529193584326639668) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980484301) (lf 124809335013408) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 138546786844677) (lf 990910677894496316) (lf 2214731789)) (node (lf 2023591) (lf 963882476215304222) (lf 2023591) (lf 2023591)) (node (lf 119311441748119) (lf 138546921832506) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 15235416144) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 918833288956182580) (lf 14564139161) (lf 14564139161)) (node (lf 97926681079912863791333380) (lf 8855247897879028072492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556769360) (lf 125352782102618) (lf 193520556769360) (lf 193520556769360)) (node (lf 9335178535360133824700) (lf 5682263785514463297550) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113556504708) (lf 1135019265344110668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 123151745237038) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 1022425976594284558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 990899680093700116) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3408249) (lf 990900780410650656) (lf 1253509)) (node (lf 16174686381) (lf 136348502573176) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 112156226453562) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911055) (lf 1044959919126413348) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 918828887084204037) (lf 14765572166) (lf 1204243)) (node (lf 16711622837) (lf 113258154016798) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 1135019264605634636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523817079) (lf 5903597691702104670220) (lf 8523817079) (lf 8523817079))) (node (node (lf 4093861909) (lf 1116991672560844852) (lf 4093861909) (lf 4093861909)) (node (lf 98531217821732469624815622) (lf 7896125292435443646508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764448) (lf 1035951068054077536) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293449) (lf 990879888481452046) (lf 3293449) (lf 3293449))) (node (node (lf 3825606697) (lf 1026938371845161046) (lf 3825606697) (lf 3825606697)) (node (lf 130306155323533) (lf 136347495645230) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063144) (lf 1022420479438716948) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260743) (lf 96767089967126) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 999889287564787738) (lf 1204357)) (node (lf 33538393350181) (lf 138546787336199) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967751) (lf 1116991671687921716) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958115) (lf 15234940950) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 98965106622469) (lf 14899511332) (lf 11476885643)) (node (lf 93091568025196665124454420) (lf 6040174622) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832787653) (lf 117656200593466) (lf 14832787653) (lf 14832787653)) (node (lf 958563) (lf 1022425979412856888) (lf 958563) (lf 958563))) (node (node (lf 12147957909) (lf 1135001673158066220) (lf 12147957909) (lf 12147957909)) (node (lf 8389107757) (lf 1035953265466703902) (lf 8389107757) (lf 8389107757)) (node (lf 136903762043033) (lf 1117005965339344974) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456441) (lf 84671790792716) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6509830169) (lf 125353386082362) (lf 6509830169) (lf 6509830169)) (node (lf 7047028805) (lf 94566456442924) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229124) (lf 9298276037806919712880) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440925) (lf 6789077440436839301140) (lf 3440925) (lf 3440925)))) (node (node (node (lf 172037) (lf 3391845) (lf 7969840201240773361690) (lf 172037)) (node (lf 97318390243469) (lf 1135032458745249797) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 9298122882434240004148) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 10335576090) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863553039) (lf 117656804573214) (lf 990895284463042616) (lf 43433863553039)) (node (lf 9002857884217955877012) (lf 112155286781982) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070428668052) (lf 1117018059967332410) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023651) (lf 16845865020) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 126452897726510) (lf 3825475609) (lf 3825475609)) (node (lf 103366442483872) (lf 94564040163372) (lf 103366442483872) (lf 103366442483872)) (node (lf 139103322218701) (lf 1026938371241181270) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 999902480764993548) (lf 2072701) (lf 2072701))) (node (node (lf 55528894341157) (lf 963882479369502796) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302231115) (lf 1135001672554086444) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394278) (lf 124809334849548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506477) (lf 7231862348601457147924) (lf 3506477) (lf 3506477)))) (node (node (node (lf 139271) (lf 3539307) (lf 91270202834976) (lf 139271)) (node (lf 11142328842871013457958) (lf 126452763705446) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132505178595533) (lf 1026919679543509044) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211047) (lf 1044959918857977888) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436088337) (lf 8455962629) (lf 14765490236) (lf 5436088337)) (node (lf 1405154423310975000) (lf 1035940071326973982) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804250415303) (lf 9150512914241415659596) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 1044959922616074328) (lf 7852564533) (lf 7852564533))) (node (node (lf 6107389979) (lf 963869285364187188) (lf 6107389979) (lf 6107389979)) (node (lf 15369543875) (lf 918828887084318764) (lf 15369543875) (lf 15369543875)) (node (lf 123710025212121) (lf 1117024657037197402) (lf 123710025212121) (lf 123710025212121)) (node (lf 210015244730478) (lf 990874390923231246) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 88859811084653856798556166) (lf 1026933971449659397) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827885064449117683724) (lf 136347495383086) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835916005) (lf 138003608616974) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506491) (lf 122060555845652) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384593) (lf 3219847) (lf 114359947362336) (lf 1384593)) (node (lf 1080961228892078224) (lf 138547525828732) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855378520966094717072) (lf 1080976068271767610) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992464) (lf 1022418281623388198) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812127763) (lf 963864887183458348) (lf 14765654096) (lf 1812127763)) (node (lf 16711622809) (lf 1080981565829988382) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 8855446073854818779212) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 5682263784414951669772) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093911053) (lf 98964973010996) (lf 4093911053) (lf 4093911053)) (node (lf 127008023060679) (lf 8855355984270085161004) (lf 127008023060679) (lf 127008023060679)) (node (lf 827491) (lf 9298276029010826690656) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 90169483231246) (lf 3244303) (lf 3244303))) (node (node (lf 11879653543) (lf 1117010363385823237) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132676) (lf 123153758814254) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052578913616040) (lf 124809334915092) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440973) (lf 999907978994302998) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 6936768489915630878746) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 1026943867054456837) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405666967695) (lf 918833286070501428) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859787) (lf 1022407285701640218) (lf 1859787) (lf 1859787))) (node (node (lf 3020038157) (lf 94560953024517) (lf 114360350015526) (lf 3020038157)) (node (lf 103915996995733) (lf 138546786975774) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443482329) (lf 131948912263226) (lf 16443482329) (lf 16443482329)) (node (lf 974931) (lf 1044959920468590648) (lf 974931) (lf 974931))) (node (node (lf 10256777027746147745798) (lf 98964972404782) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 139100905971885) (lf 125352782102558) (lf 139100905971885) (lf 139100905971885)) (node (lf 16711885001) (lf 9150611994532729618510) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933528) (lf 7674566187574735667212) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100813457) (lf 131950455947322) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 1008900882987483180) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 1022395190134030348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408159) (lf 7674539170375017906196) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1220741) (lf 3539301) (lf 990899680496353306) (lf 1220741)) (node (lf 103915460010125) (lf 125353386295396) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434569) (lf 1116991671688183860) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315497005) (lf 1022408385615937568) (lf 7315497005) (lf 7315497005))) (node (node (lf 79174434898054) (lf 125353386082334) (lf 990910677626060856) (lf 79174434898054)) (node (lf 1515687) (lf 123151745237022) (lf 1515687) (lf 1515687)) (node (lf 65426915254343) (lf 1117019159478976570) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056403) (lf 124809469542470) (lf 2056403) (lf 2056403))) (node (node (lf 10805780631) (lf 138547391594542) (lf 10805780631) (lf 10805780631)) (node (lf 13624713411) (lf 810742494819418156) (lf 13624713411) (lf 13624713411)) (node (lf 123160269340878) (lf 1135024762298269782) (lf 123160269340878) (lf 123160269340878)) (node (lf 1711436586065690684) (lf 114358605185036) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 99517413499043) (lf 1026932874152804428) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107521035) (lf 1008905279020367918) (lf 6107521035) (lf 6107521035)) (node (lf 1908841) (lf 1044959917515800588) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 990888684977258516) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598041) (lf 3441009) (lf 7969822190140798730272) (lf 598041)) (node (lf 26941189365801) (lf 131950321844336) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353743) (lf 9150666023434607001652) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735143) (lf 1022413883442593828) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456911) (lf 94566925844524) (lf 8560226106682844512324) (lf 11879456911)) (node (lf 1515701) (lf 112158642372638) (lf 1515701) (lf 1515701)) (node (lf 122609976631447) (lf 8265105227498765598796) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114357) (lf 127558584336488) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269906) (lf 1008905279020367877) (lf 1269906) (lf 1269906)) (node (lf 15369609413) (lf 1008900880973905964) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179297) (lf 136347898544218) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326211) (lf 6051225688587089690638) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 1117005966212005966) (lf 1384489) (lf 1384489)) (node (lf 121510062301387) (lf 112158642372654) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835915977) (lf 16845488142) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178821) (lf 5903651740395191353366) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646761) (lf 3441021) (lf 127554087092256) (lf 1646761)) (node (lf 12148170915) (lf 927836086473162782) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1008919572671742010) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 15235072038) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161191059) (lf 94567060422700) (lf 1044957173837004888) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 123151745499166) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691792317210438467608) (lf 8855464088253328293964) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2040055) (lf 6936642381429482881036) (lf 2040055) (lf 2040055))) (node (node (lf 1279055281267048460) (lf 112159246352442) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 7896134315035445444742) (lf 927836087278747692) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859779) (lf 1035953267077333092) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 101164599672846) (lf 3178773) (lf 3178773))) (node (node (lf 15637749925) (lf 117656670683222) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 1117024657037197358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 15234924564) (lf 892971) (lf 892971)) (node (lf 3440975) (lf 122060555862038) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 7674566195271317061658) (lf 155659)) (node (lf 3154485291) (lf 126450683035653) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758551622) (lf 918833285130829876) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 614443) (lf 1022418280549646358) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 3383707) (lf 96768029491236) (lf 9597722763)) (node (lf 33538930286629) (lf 1080958476085461022) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728707) (lf 1135020364117164090) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 124809335144496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161240211) (lf 1035922481221517356) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 138546787336222) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272279) (lf 9150621000632472748108) (lf 15101272279) (lf 15101272279)) (node (lf 66528306077785) (lf 990874390789013516) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 17044242358287) (lf 6040272901) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646665) (lf 963864886713696300) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 1135032458879664228) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 990910674807488526) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3318163) (lf 6936804518712649908250) (lf 1597579)) (node (lf 97318390292645) (lf 1035953267681312868) (lf 97318390292645) (lf 97318390292645)) (node (lf 131406606491791) (lf 918833288486420532) (lf 131406606491791) (lf 131406606491791)) (node (lf 9224444023323630321834) (lf 1022431474957811738) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 112711552835723) (lf 98964972404766) (lf 108863462883376) (lf 112711552835723)) (node (lf 134702591025317) (lf 98962086723614) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482309) (lf 1035951066443415610) (lf 16443482309) (lf 16443482309)) (node (lf 111830139851395718072385586) (lf 1022431477239513148) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 113258623778862) (lf 1677910037) (lf 1677910037)) (node (lf 1515697) (lf 1135039055815114782) (lf 1515697) (lf 1515697)) (node (lf 1558312547387064394) (lf 1135020364251758670) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1121530463204868280) (lf 7231862344203410636812) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013838499) (lf 138547391594554) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 9150620983040286703660) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 1022407284762116108) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211559) (lf 6936696429023057936404) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3506535) (lf 14765211674) (lf 188423)) (node (lf 8707709976289488486564) (lf 1117019160351539302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192721) (lf 9150593965840568942644) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484325) (lf 1022425977802244128) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 131950455947294) (lf 990900782289698876) (lf 2214731791)) (node (lf 16577405079) (lf 138546787074078) (lf 16577405079) (lf 16577405079)) (node (lf 12618104419557713788950) (lf 131949851967546) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9224480056518695862450) (lf 1022435876628267088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877013) (lf 98964972453940) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 8264952087519248678956) (lf 1613893) (lf 1613893)) (node (lf 14967029966) (lf 1035953265466703962) (lf 14967029966) (lf 14967029966)) (node (lf 1139548161054703804) (lf 14765096972) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6641602578041397330052) (lf 1117004865827602437) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893197963) (lf 113254932627502) (lf 13893197963) (lf 13893197963)) (node (lf 66527500754985) (lf 1022405085873045518) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211577) (lf 990895282047123476) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384583) (lf 3424627) (lf 990895282852429856) (lf 1384583)) (node (lf 11879686313) (lf 1135043454599921784) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353741) (lf 1135006070600597556) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449731119) (lf 124809335046180) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879587985) (lf 94561892663301) (lf 127556503011396) (lf 11879587985)) (node (lf 16711622809) (lf 1080977167783411742) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 1026932871938129996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 2056414) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214813709) (lf 1080962874132037637) (lf 2214813709) (lf 2214813709)) (node (lf 56630687948871) (lf 1135001672419328044) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709622460577) (lf 1026943868799320160) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211529) (lf 84671925010446) (lf 3211529) (lf 3211529))) (node (node (lf 3288670245) (lf 117653784674309) (lf 3288670245) (lf 3288670245)) (node (lf 114912724033677) (lf 1135024762163740718) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 1022408384810631188) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 990879889018322966) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 87971265249306) (lf 548883)) (node (lf 11611234443) (lf 136348502523994) (lf 11611234443) (lf 11611234443)) (node (lf 122609573945547) (lf 1026919677798334516) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056429) (lf 124809469149206) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 3506559) (lf 114360215797796) (lf 10403045515)) (node (lf 33538661720085) (lf 98959536537630) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836819) (lf 1080981565829988410) (lf 14832836819) (lf 14832836819)) (node (lf 1085498367650955440) (lf 15235153968) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10182836929063844724740) (lf 1116987274648551468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4094074925) (lf 1080987063388209182) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 9298276018015710412876) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543862660726840) (lf 7969687071156861091852) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214846481) (lf 123154362794042) (lf 2214846481) (lf 2214846481)) (node (lf 7047028807) (lf 1080958476085837868) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132933) (lf 9298276032309361573990) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293463) (lf 14899331086) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7231970438291049119770) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1117018059967332357) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 9150512901047276126260) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194637) (lf 124809469181978) (lf 7584194637) (lf 7584194637))) (node (node (lf 918828891447050372) (lf 9060171806) (lf 14765391920) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 1116991671687872542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691524) (lf 123153758814266) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007251) (lf 138003608993852) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 8926216238) (lf 2214797333) (lf 2214797333)) (node (lf 12685090977) (lf 138546921832478) (lf 12685090977) (lf 12685090977)) (node (lf 12765696388194831515674) (lf 1135024762163773526) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007707) (lf 101164465455116) (lf 1007707) (lf 1007707))) (node (node (lf 29139809902627) (lf 8456192007) (lf 29139809902627) (lf 29139809902627)) (node (lf 15638143177) (lf 1080958477025542188) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288199) (lf 1022425976460066828) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375405) (lf 999887088138846228) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3391851) (lf 6936714450018637217824) (lf 1237127)) (node (lf 8707709976289488437388) (lf 1135033558861054054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461164236816) (lf 8855464075059188760628) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484269) (lf 138003474546720) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473613) (lf 138547391594526) (lf 118759872987196) (lf 3288473613)) (node (lf 2023575) (lf 112156226453534) (lf 2023575) (lf 2023575)) (node (lf 122610110881991) (lf 7896134317226884448332) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131061) (lf 16846028880) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 918833289090400308) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 9150395803058917769260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 193520556769312) (lf 1080990361923141722) (lf 193520556769312) (lf 193520556769312)) (node (lf 1720444884832141422) (lf 999880490666328078) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8412526040113757855876) (lf 112159112544332) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 125351036928046) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 1022431474152505358) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 107762072190996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3424633) (lf 108862389141536) (lf 1384581)) (node (lf 132503030833297) (lf 138546921832453) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 1008918473160097850) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 15235055652) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 918828890909671468) (lf 14899789894) (lf 1543675923)) (node (lf 136901614280873) (lf 117653784674334) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798001593970114710) (lf 112158642487372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 7674485122781442850828) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093861901) (lf 1135006070465789957) (lf 4093861901) (lf 4093861901)) (node (lf 98531217821735768226848774) (lf 918828888023990316) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976714698912) (lf 9150666047623862812768) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326217) (lf 999887087736193038) (lf 3326217) (lf 3326217))) (node (node (lf 7046832169) (lf 1035945570965700694) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 138546787336238) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 1022425976996937748) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293511) (lf 990895282181341206) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 90170288537626) (lf 1335429)) (node (lf 26941055082509) (lf 138547525812314) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 1135006070465839156) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056431) (lf 16845553686) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 125353386082309) (lf 96768163708966) (lf 13624369291)) (node (lf 101716973740197) (lf 123151745138718) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832787605) (lf 123151745499194) (lf 14832787605) (lf 14832787605)) (node (lf 958547) (lf 1022431476971077688) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 94566456066053) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685058221) (lf 1080989262411497502) (lf 12685058221) (lf 12685058221)) (node (lf 15101272265) (lf 1135020364117262414) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238745) (lf 6051252709085342334988) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6509830161) (lf 126452763508794) (lf 6509830161) (lf 6509830161)) (node (lf 5973352521) (lf 8855446056262632734764) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229092) (lf 1117024657439916144) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473693) (lf 82473304375316) (lf 3473693) (lf 3473693)))) (node (node (node (lf 303109) (lf 3424613) (lf 990895282449776666) (lf 303109)) (node (lf 130304007577765) (lf 1135032459349426276) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412365) (lf 1008905279020679220) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693613) (lf 15234973722) (lf 7315693613) (lf 7315693613))) (node (node (lf 43433863667727) (lf 9060433950) (lf 103366441533496) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 113254932627486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269451923604) (lf 1135032458745249850) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023635) (lf 15235317828) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 131950321729582) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 1116987273641312300) (lf 1597507) (lf 1597507)) (node (lf 16980353229) (lf 9298239994716249522262) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756268) (lf 103363488743436) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88253503491431971867082756) (lf 112156226453509) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 98959939239982) (lf 6107537483) (lf 6107537483)) (node (lf 8781695141208057757862) (lf 138003474382860) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522861) (lf 990882087907393556) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204817) (lf 3285391) (lf 7674638256163890004000) (lf 204817)) (node (lf 11142328842871013457934) (lf 1135039055815114757) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912858316945) (lf 8855473082258443518004) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523751535) (lf 15235022880) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436219409) (lf 8926511134) (lf 14899707964) (lf 5436219409)) (node (lf 11511308765289616048152) (lf 1080976068271767582) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 9298086866831360507980) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 15235481688) (lf 16980582645) (lf 16980582645))) (node (node (lf 50031738740763) (lf 98962086723589) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758963909) (lf 927836086473277484) (lf 13758963909) (lf 13758963909)) (node (lf 123710025212113) (lf 1135039055815114842) (lf 123710025212113) (lf 123710025212113)) (node (lf 1720444884832141422) (lf 999881590177972238) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10847144904496058220550) (lf 1035941170838618117) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531386380) (lf 138546787074094) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 128108608659657) (lf 9530269710) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522875) (lf 14765162516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 3375485) (lf 122060555943968) (lf 1646737)) (node (lf 1466419) (lf 810742494416699422) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 1117004865827602490) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992432) (lf 1022425978204897318) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659219) (lf 963864887317676076) (lf 14899871824) (lf 10134659219)) (node (lf 11585104750433446281258) (lf 1117010363385823262) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 66526426882121) (lf 9150593979034708475980) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798679) (lf 5903624713299868942348) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093812749) (lf 98965107228724) (lf 4093812749) (lf 4093812749)) (node (lf 118211393151171) (lf 9150503889449974857772) (lf 118211393151171) (lf 118211393151171)) (node (lf 843875) (lf 1117015861346893920) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 91268994875406) (lf 3260687) (lf 3260687))) (node (node (lf 15637749927) (lf 1117010364258517078) (lf 15637749927) (lf 15637749927)) (node (lf 8117504253868195217548) (lf 1080990361923141678) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 138003474448404) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 108861718052886) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 990888685379911706) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 1026943869403299936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439695047) (lf 8486421107193269551156) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859755) (lf 1022418280818081818) (lf 1859755) (lf 1859755))) (node (node (lf 5167521805) (lf 94567060045854) (lf 127554489745446) (lf 5167521805)) (node (lf 99517816152213) (lf 8456093726) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832836757) (lf 136347495645242) (lf 14832836757) (lf 14832836757)) (node (lf 974899) (lf 15235219512) (lf 974899) (lf 974899))) (node (node (lf 14429659287) (lf 3892690949) (lf 14429659287) (lf 14429659287)) (node (lf 138551150149804) (lf 1080990361923141662) (lf 138551150149804) (lf 138551150149804)) (node (lf 16711884953) (lf 9298185947122674466894) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933496) (lf 7969714092754625363980) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123156108083344) (lf 136347495383045) (lf 123156108083344) (lf 123156108083344)) (node (lf 14027399367) (lf 8855464070661142249516) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 1022398488668962828) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 990876590349172756) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1351813) (lf 3359079) (lf 107762474844186) (lf 1351813)) (node (lf 130304812884133) (lf 1080990361923141637) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192783) (lf 1135006070466101300) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 1022413883174158368) (lf 16175177957) (lf 16175177957))) (node (node (lf 927820697673220230) (lf 126450682544133) (lf 122060556140600) (lf 927820697673220230)) (node (lf 1515671) (lf 125351036928030) (lf 1515671) (lf 1515671)) (node (lf 48934106488855) (lf 1135033558256894010) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 138003609075782) (lf 2056371) (lf 2056371))) (node (node (lf 12416393367) (lf 138547525812270) (lf 12416393367) (lf 12416393367)) (node (lf 14161584323) (lf 7527082324569524437036) (lf 14161584323) (lf 14161584323)) (node (lf 123160269340878) (lf 1026943867054456922) (lf 123160269340878) (lf 123160269340878)) (node (lf 14020088513050675347516) (lf 990910674673270796) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565667) (lf 1035940071326973957) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893214411) (lf 1080962874132037678) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243941) (lf 15234859020) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 96766955749396) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605869320014184452) (lf 3457393) (lf 999900283083882528) (lf 79791760605869320014184452)) (node (lf 62125695688749) (lf 131949851967495) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573265) (lf 9298239976024551850036) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449927759) (lf 1022418281489170468) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940559) (lf 94567060062252) (lf 114362363281476) (lf 14026940559)) (node (lf 16711622837) (lf 963883575726948382) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 8855401037858544992332) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549861) (lf 1859804) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269898) (lf 1026919677798285317) (lf 1269898) (lf 1269898)) (node (lf 8412634141899923931268) (lf 1026915279751823404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025113761) (lf 138546921832538) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 6936669404126758780942) (lf 3416479) (lf 3416479))) (node (node (lf 2751782949) (lf 1117005966346223694) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 113255738097710) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 1022399588717477908) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195205) (lf 6936669408524805292054) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7379454317793767374980) (lf 3473789) (lf 6936723459416915230756) (lf 7379454317793767374980)) (node (lf 12148170899) (lf 94564040146974) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1026933971449659450) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 16845684774) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 1008900883591462956) (lf 14899937368) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 125351037190174) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12691900407449987498008) (lf 9150611993433217990732) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781975) (lf 990873291277369356) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279055281669701644) (lf 113258757996602) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 8486430125394151096454) (lf 8855364991469339918380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859747) (lf 9298240002412830916708) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 103363622961166) (lf 3195157) (lf 3195157))) (node (node (lf 12416589993) (lf 123151745499141) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898083468) (lf 1135039055815114798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909387) (lf 16845537300) (lf 909387) (lf 909387)) (node (lf 3457359) (lf 14765178902) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 286731) (lf 3342673) (lf 7969714100451206758426) (lf 286731)) (node (lf 3959791659) (lf 131948912263173) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551566) (lf 927840484519788596) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 109412288176133264657432618) (lf 1022425977131155478) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403029131) (lf 3408255) (lf 101166076067876) (lf 10403029131)) (node (lf 33538930286613) (lf 1116987273641295902) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 113258154016826) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 124809469362224) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7748434236364146507923) (lf 1080958477495304236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124077) (lf 8456454174) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 9150666036628746534988) (lf 14564384969) (lf 14564384969)) (node (lf 66527500640313) (lf 5903651734897633214476) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1288047087694594062) (lf 8926216250) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 4899528773) (lf 1008900880974168108) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 9150666050922397696102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 118756785979406) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3375457) (lf 990893083426488346) (lf 1335443)) (node (lf 103915728511147) (lf 1080989262411497477) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297862) (lf 7896134304032744914996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 1022435873004388378) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 98965106622494) (lf 999913478297354288) (lf 112711552868493)) (node (lf 103915996881045) (lf 1008905279020367902) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832672917) (lf 1080987063388209210) (lf 14832672917) (lf 14832672917)) (node (lf 2023669) (lf 1022435875286089788) (lf 2023669) (lf 2023669))) (node (node (lf 2214797335) (lf 113258757996590) (lf 2214797335) (lf 2214797335)) (node (lf 1515681) (lf 131949851967518) (lf 1515681) (lf 1515681)) (node (lf 1558312547387064346) (lf 1026938369496268886) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2056315) (lf 90169349013516) (lf 2056315) (lf 2056315))) (node (node (lf 12013854883) (lf 138547525812282) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1035922480751755308) (lf 15638012101) (lf 15638012101)) (node (lf 135805726957799) (lf 1022408384273760268) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227943) (lf 7674566191972782178324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3211625) (lf 14899429402) (lf 319495)) (node (lf 8707655931444491223180) (lf 1117019159478976519) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 9298167918430513791028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 1022431475360464928) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 136347495153669) (lf 108864268189756) (lf 3288473615)) (node (lf 1466519) (lf 8456192030) (lf 1466519) (lf 1466519)) (node (lf 12618104419007622332438) (lf 1135043453861691450) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007157) (lf 124809469624400) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 98965106671668) (lf 12416458905) (lf 12416458905)) (node (lf 55530505183301) (lf 8412526040109193527340) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 1080989262411497562) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 14899314700) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8412490009117514285188) (lf 1117004866700378188) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 927853687049044106) (lf 117653516009518) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642341) (lf 1022413881966198798) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 999902481301864468) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646727) (lf 3506547) (lf 103364830920736) (lf 1646727)) (node (lf 132503030833321) (lf 136347898544133) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085556881) (lf 927853678659469370) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 122056797347876) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027071633) (lf 94566925942828) (lf 114362497499206) (lf 14027071633)) (node (lf 12416622761) (lf 1117005965339246622) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 1080976068271882316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007221) (lf 15571116136) (lf 2007221) (lf 2007221))) (node (node (lf 4093911067) (lf 1080962875541815348) (lf 4093911067) (lf 4093911067)) (node (lf 98530627489893313900199942) (lf 94566456180780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714764496) (lf 8855473106447699329120) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227913) (lf 6493974567954688507918) (lf 3227913) (lf 3227913))) (node (node (lf 3825541157) (lf 1008923973201428566) (lf 3825541157) (lf 3825541157)) (node (lf 130306960662733) (lf 125351037190190) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803241) (lf 1022413882368851988) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 999887088273063958) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 6936714446720102334490) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 138546787336197) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912858300559) (lf 1035926877187293236) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941707) (lf 138003608682518) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 3539327) (lf 122060555976740) (lf 11476787339)) (node (lf 93089501971846011145191444) (lf 3892690974) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564352197) (lf 1117010363385823290) (lf 14564352197) (lf 14564352197)) (node (lf 1085497268139327664) (lf 16845766704) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268876947) (lf 1135001672419213317) (lf 10268876947) (lf 10268876947)) (node (lf 68723570810925) (lf 1135030259721961502) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904298930391) (lf 1117004866230616140) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496542763149099064) (lf 990876589812301836) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6509830175) (lf 125351036928005) (lf 6509830175) (lf 6509830175)) (node (lf 5436416069) (lf 1116987273641672748) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644005) (lf 1117019159881777254) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 127552879132686) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3514795) (lf 7305757414586021543962) (lf 1089541)) (node (lf 103915460059277) (lf 1117018060839911524) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125265038) (lf 9298086853637220974644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194605) (lf 138003608715290) (lf 7584194605) (lf 7584194605))) (node (node (lf 918828891648401540) (lf 112159246352414) (lf 14899609648) (lf 918828891648401540)) (node (lf 9002857885867424759956) (lf 1135006070465789982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990910679371776148) (lf 1035953265466703930) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007219) (lf 1044959920737026108) (lf 2007219) (lf 2007219))) (node (node (lf 3825410069) (lf 125353251864622) (lf 3825410069) (lf 3825410069)) (node (lf 12685025441) (lf 94561892679724) (lf 12685025441) (lf 12685025441)) (node (lf 15101305037) (lf 8412724221582542372950) (lf 15101305037) (lf 15101305037)) (node (lf 1007675) (lf 7969840193544191967244) (lf 1007675) (lf 1007675))) (node (node (lf 29140078370853) (lf 9060728890) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 9298276000423524368428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608413863) (lf 1022431474018287628) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 87970862596116) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3457387) (lf 999889287967440928) (lf 1368199)) (node (lf 26941189316623) (lf 1135033558995271782) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858317001) (lf 9150611980239078457396) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906480301) (lf 124809469231136) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 138546786844679) (lf 122060556173372) (lf 5435957261)) (node (lf 1107986675349635222) (lf 1008918473160097822) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653084887) (lf 927853679464792140) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566565) (lf 124809335472216) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959676955) (lf 927840488210939956) (lf 3959676955) (lf 3959676955)) (node (lf 13758931139) (lf 9297969755648862617644) (lf 13758931139) (lf 13758931139)) (node (lf 193520556703776) (lf 1117019159478976602) (lf 193520556703776) (lf 193520556703776)) (node (lf 1720444884832141422) (lf 81373390077966) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1368103) (lf 963883579015348302) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 126450682773550) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108807751488355205353373736) (lf 1022435872199081998) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440955) (lf 108861583835156) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 3449251) (lf 990906277968871456) (lf 1646725)) (node (lf 16174686377) (lf 138547391611004) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966728) (lf 1026932871938015290) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856716849) (lf 16845668388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 918828891043889196) (lf 8560262142076933308496) (lf 1812111379)) (node (lf 136901614280857) (lf 1008923970718318622) (lf 136901614280857) (lf 136901614280857)) (node (lf 1777753) (lf 8412724216084984234060) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 999877191997177868) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214764557) (lf 1135006071070359604) (lf 2214764557) (lf 2214764557)) (node (lf 118211393167559) (lf 8412634126500250615852) (lf 118211393167559) (lf 118211393167559)) (node (lf 1013431976446263456) (lf 9298240000213807661152) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195149) (lf 87970459942926) (lf 3195149) (lf 3195149))) (node (node (lf 7046897705) (lf 1035945571099918422) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 8456454190) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150634525732254580904) (lf 1022431474555158548) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 103364159832086) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 8560036932408750424090) (lf 1597573)) (node (lf 33538393350157) (lf 8926511194) (lf 33538393350157) (lf 33538393350157)) (node (lf 131406606508239) (lf 98964502691892) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958091) (lf 1022405086678351898) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 126452897726469) (lf 101166210285606) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 131948911902750) (lf 101716973740181) (lf 101716973740181)) (node (lf 14161584277) (lf 125351037190202) (lf 14161584277) (lf 14161584277)) (node (lf 958515) (lf 1022435875017654328) (lf 958515) (lf 958515))) (node (node (lf 10256524826167014998022) (lf 94566926499884) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16980091061) (lf 1117018059967332382) (lf 16980091061) (lf 16980091061)) (node (lf 16711950553) (lf 113258154115150) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238713) (lf 6789122472035066576908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10625756950164884619280) (lf 131948912001029) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7047094345) (lf 9150593961442522431532) (lf 7047094345) (lf 7047094345)) (node (lf 8707908163813707907236) (lf 1135039055949430896) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490077) (lf 5903651739295679725588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 565253) (lf 3457381) (lf 999902481704517658) (lf 565253)) (node (lf 103915728511117) (lf 1135032459483644004) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 1026919677798596660) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 16845586458) (lf 8389501005) (lf 8389501005))) (node (node (lf 81604190059559036492267526) (lf 123154362794014) (lf 107764488110136) (lf 81604190059559036492267526)) (node (lf 1515699) (lf 117653516009502) (lf 1515699) (lf 1515699)) (node (lf 1098999269854576788) (lf 125352782102586) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023603) (lf 16845930564) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 136348368306222) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 1135001672419229740) (lf 4765294659) (lf 4765294659)) (node (lf 138553499295948) (lf 1080981566769725526) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347516) (lf 990899679556829196) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414891845003001860) (lf 112159112249420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107553867) (lf 918833285130780718) (lf 6107553867) (lf 6107553867)) (node (lf 9076843046387410583718) (lf 124809469067276) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457327) (lf 8560027921910960783380) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335889) (lf 3375473) (lf 990888685782564896) (lf 335889)) (node (lf 11142328842320922066958) (lf 1135039056419192944) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 123709085573321) (lf 9150620987438333214772) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211023) (lf 16845635616) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 8455962631) (lf 127555966140476) (lf 9731956877)) (node (lf 1405189058262794264) (lf 1117004865827602462) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804250415255) (lf 927853681880711244) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114405) (lf 16846094424) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403070090) (lf 98964972716084) (lf 10403070090) (lf 10403070090)) (node (lf 125907840344261) (lf 963864884029112364) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212065) (lf 131949851967578) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195139) (lf 82472901722126) (lf 3195139) (lf 3195139))) (node (node (lf 15503515811) (lf 1080977169327194190) (lf 15503515811) (lf 15503515811)) (node (lf 12249124496039062568972) (lf 8456192046) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905372803303) (lf 15234875406) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 14899380244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 3391869) (lf 14765260832) (lf 1384601)) (node (lf 3959857203) (lf 94561892663326) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 1135019264605519930) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 1022431475763118118) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 94564040146949) (lf 127557308317776) (lf 10403094675)) (node (lf 11585104750433446281242) (lf 1135024762163740702) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 66526426882073) (lf 1008918475173527628) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 6051198665889813790732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279055281669750804) (lf 112155286781957) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 127008023044291) (lf 9298077842039919706156) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876195) (lf 1135030259856408672) (lf 1876195) (lf 1876195)) (node (lf 3293455) (lf 7674638246268285353998) (lf 3293455) (lf 3293455))) (node (node (lf 11879653541) (lf 1117010364392734806) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 1117019159478976558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 124809469132820) (lf 893027) (lf 893027)) (node (lf 3490125) (lf 990906277297782806) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 999895884634652698) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 1035951068658057312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609439694991) (lf 8855355988668131672116) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056395) (lf 1022420479841370138) (lf 2056395) (lf 2056395))) (node (node (lf 5167751181) (lf 8925855774) (lf 101166881374256) (lf 5167751181)) (node (lf 103916265447589) (lf 98959939239966) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449541) (lf 138546787336250) (lf 16443449541) (lf 16443449541)) (node (lf 811091) (lf 16845832248) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 8925954094) (lf 14429642899) (lf 14429642899)) (node (lf 1548473) (lf 1117019159478976542) (lf 1548473) (lf 1548473)) (node (lf 136904298930377) (lf 1026933973194670158) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521802424) (lf 990879888347234316) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2617548835) (lf 136348368306234) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 9298185928430976794668) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 1022399588180606988) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 999883789603913748) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3408231) (lf 114359544709146) (lf 1613957)) (node (lf 130303739076749) (lf 1080990363332509798) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 98964502954036) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980517101) (lf 1022418281220735008) (lf 16980517101) (lf 16980517101))) (node (node (lf 113259362508934) (lf 126452763508766) (lf 14765457464) (lf 113259362508934)) (node (lf 2023609) (lf 126450682773534) (lf 2023609) (lf 2023609)) (node (lf 47834326425623) (lf 126452293746746) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 1044959921408114758) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 8926511150) (lf 14563877015) (lf 14563877015)) (node (lf 13624729795) (lf 7600869300864496861228) (lf 13624729795) (lf 13624729795)) (node (lf 15034212566) (lf 1080987063388209242) (lf 15034212566) (lf 15034212566)) (node (lf 139104664395965) (lf 118756651761676) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125906229436579) (lf 1035940073407561804) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980291) (lf 1135006070465789998) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 16845471756) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 7969822183543728963604) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1106053) (lf 3482023) (lf 101165807632416) (lf 1106053)) (node (lf 11216124826914795126800) (lf 1135043453861691397) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595473) (lf 1080962875072053300) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927727) (lf 1022420480512458788) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 810742494416699397) (lf 8560262135479863541828) (lf 10805715085)) (node (lf 1515689) (lf 113255738097694) (lf 1515689) (lf 1515689)) (node (lf 122609976533143) (lf 9150548943038434689100) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072821) (lf 2056412) (lf 2072821) (lf 2072821))) (node (node (lf 10403070090) (lf 1026919680013271092) (lf 10403070090) (lf 10403070090)) (node (lf 1630279) (lf 1035922479140782124) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 8486529217773582450784) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 990876589946519566) (lf 3514795) (lf 3514795))) (node (node (lf 3288670247) (lf 1135020364721520718) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 1117005965339246638) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 1022401787740766228) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260741) (lf 999883789738131478) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1138699) (lf 3506557) (lf 8560036937906308562980) (lf 1138699)) (node (lf 1466531) (lf 1008900880973791262) (lf 1466531) (lf 1466531)) (node (lf 6107586627) (lf 1035941170838618170) (lf 6107586627) (lf 6107586627)) (node (lf 132507057856721) (lf 1022418282294476848) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 1026915279751708677) (lf 1818844) (lf 12013723795)) (node (lf 1548349) (lf 126450683035678) (lf 1548349) (lf 1548349)) (node (lf 12691900403601495359512) (lf 9298185946023162839116) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023655) (lf 81373255860236) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454295) (lf 117653516009477) (lf 18144022454295) (lf 18144022454295)) (node (lf 8486466154191170060422) (lf 9150512896649229615148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1080989263351119972) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 107761669537806) (lf 3227925) (lf 3227925))) (node (node (lf 15637815465) (lf 123154228576346) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 131949851967534) (lf 1695823) (lf 1695823)) (node (lf 909355) (lf 1022401787874983958) (lf 909355) (lf 909355)) (node (lf 3490127) (lf 14899396630) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p31184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc48c948839106304a404c86f1011220e4418c3a8fff20bc3ff4883910631843258c21076a19345a682070c8a313c2b9863f18b61cbc3138c630caa181c427885f11161d4a8abc72f02a6455a904c7d90fa9220e9098b4d18c6482443a88851106190c62d92178caa1d4a90ac85f1085484e909888510ea4822909cc3b0f96081c184910d155948461bc85b0a41f09d4362520d91061f2c3a7c72b0e9e1a7417a520ba29621d2904c72f0c4e1cd439d86cf0612313c3248b4ca40f11f429252058e5e0554294520390f220a23fcc8850ff148061b285a0a3c320b48f047458c7e1d128ffc453085547f61de83f2a39b0e9c03e484d903621348e651fb8ed201728fcc1fb0be11f2641287c8a3ef11f426251e78a0a479a8fac5af0bdd1d863b087aca3e719548e351f1a32a1d328f7c84f0c0d1d763ae8876a3db10dc33b51958e5a220c44387610eba21d440d91950bf21cea8d3c72d076a18dc8d351eb8ec221d439b51e986b60fca8e3c72d105a471c8f051e78906139a8f2c6af0d8612c28e3c8190e9a1d8434891c6a3c7221440c51e18e5a14a429385fd23691d4e3958752a3bf01d403c819ca3bb19a434251db8cc21d4a416c7291106221c3b0875d10ea206c8ed475f8ebe20b28edc5290a4e17e434a8734a3b31b7c25851a18c724682275c485090e00b2272c4eb0d6a13921e1c3c5078600b28ebc72b0e6a47568ce91d38e561bc432d874e8b4b15d42d251d18af219ac1bc86fd0b71473e2bc857d03b14736292869f0c0d472e1ea91910fe21a7c425c7611096181a39ec73d0c0e21d4442884aa3931d7c41051c790ea1cd28e2c63723871cac8df8735238321d43b08819110644da8dfc3b70cc21cac34886950e9a11d429251bd90f2206a8ddc3c1077e00b223ac475103546e60148158a36f466c44451b58d361d328d9c57b0afa00b28d8c6f30e9946be43e87f590be1fd28d6c5330c961d228d5c675235321dc43c8858a34f221c3ae881b11061d8443a87350d2a14928d2c6550e99468e2bb86dd0c8a16528d0c73b233f21d43b088830e9946768c58882a33721bc420510fa21e181a8ccc607103e217c427519784d609128a0d1410ea9450e0a99142a32b1cb429286950e711d36395874ca32714c436f8742a32314941ea918f903222143f8518d9032462e4428874a313217c3db51878df60b8c390518585ae01743e3876990aa1da28c1c33906f916ae02785ab03b10ad601e81f103420722155c2ab0d5e0ad207dc0fb01f21b128c0c701024145fe01d8279050204528bec39d082611ca8bdc55d0d15132626484cf0d8941c61cc839520e145e601d814300f945de0d081c6a2eb1b9c1575173881a1564238517183e607c4122516f8c8e19042f6441d883a0cfc1bd5107a20e45bc1c0837f08220ce41f9516f87360e741f95107883a441a8b6c66b22d70ef4312504b83da07a4825516981ee04528b3c0f7028604528b2c4dd09b21b128b1c39d082211da8b0c051074201f28afd07b0ce241ca8aec23b0151456e05480ab0c9e0912054c03901511e7e439879e8fcb21c43f2446188c201f28acc7290f961f4c3b0875f10ea208429385290d2a17e439e4187816a061a8abc2fb0d4614aa8aac0e10155454e39886450dba1d128a8c2f110c70bcc03e45f78bee1cf443a87610f96218c17a86030d4917de2fb85fb0f9f1a9417a886510de1f3a8a7c72b1b0e449c3aa514d8f5e1fcc891860507ad452e44287caa29344f42a55147910a209a23ac75d110d11be237807508e9451621a854e947f28fc58e51398e621b7c89c47cd8e561f343e9875d0ebe221c410874d0bfa14a2891c63b2245450e395866304121d4c8a0d12705f1446e2b986d30c6a446a89fc7310c9a1b7c18c8744a27715dc2c951378e5619841db874d0d3614926c3c72b029e0c1c10382f89a9b0bac1574bf582aa0bf251fcbf51b0e362c6a691371b1244ec51f513da216209a89dccb90daa1cc489d4a3f831e2fd46c38d8b1a9a44dc6c486d50e621d1451f864b0c9a340c5d19067013e3cd406f80ae8e8f1cc43a3513b860e2e8c89cc64d0e8944de65c9135861644a2899c1c3226315dc1ad859aa25f1b4431c830f0e6d44b636c871e9a9b362c65c82ff1a9a44a46c4512b8e5644aa88ac72b222944ae3a887530d2217d439b51298e56053c88ad1150ec221d439c86910d2e1d4417b9127910e449643c87cca22b1cac3e5888305ee1a743a84d4d8e5644543e687d30eba1d7c44388211a99448e04f82209a9b1cac3a887530d3617f40a7852d1a99448613b82f4a23f1cc43a24bf597ea32e288dc1b30b152fd688d8d891b161bac3958751110e1d743e68bf5222b053c17f82f905ee081c13b8ba3063631525fad1151b161bac3958751110e1d743e6814f05f208245fa5115829e445288ec4350a9544566c586eb0e561d4488d8d89222a44741818c54a22b221c3ae881b0a6a340c88a8d4ca23b1b84398874b0c9a0c1c5d1511b9b161bac395911b10ea1d844418750a2371b246c5872b0e720c2c65c5119874e17c288bc72b1032206c3b0875d10ea221c39a85f50e9920063b88871100144561da8528a2271d3c888c607110e443e43c884ca21b1cb40aa82f8a21722144415109813e05e2883c33f070544161d98365080917ae1048207166917a62f4807b0bd5) (ReplayFast.packedGroup 6 0x26943aa8277110e449417a46b9908221bc3fd45938dae17742c945218a4200e401e89610bae1ae4393862112561a0c123884f08a621344668e6f122d23363188e6f11e2470c47c484d942229bc4d28a4d1222277c10386f10cb618d41db884d10f2221c3aa484f8d06175c2b98727147618cc4798a1114de26945268911076a081c32d8607109e217c40f83b5240a233291fc50909c523ce01d803f0e4e1aec35486cf09661424737891711f2241447983b50de2445c9034e6f807200f4737522990be20da737ce8f1cde08546df4a3b939a26fc4bc89c911da1bc432d8309234124ae290803b007200f401f89610bae1ae439386bd0d76187c30a86a90d160fdc495826b09661c641588a3b139a26fc4bc88ed0de2196c5a391a0947700e401f8a3a9c1f0b8c1584cff8a2e12ca51dcecd1d6e0f346df492b8ae6284453789a5149a2724378865b04d618cc1da8911040e444a431c65b0b411d9e434876700b9210e2258811a4520172290c5210d521ac451d89610bce1854495868b0d72210c7078cff0bae16ec2bf87270d7a19b43818ecd1cae034c40887191d3e04cc138807d0a2604fc0a28e151bfa011401988631d860e2491f826b039a39bc0f39184a467017491981b4a47f1b3c318857305620abc0d582ff0b0e1cdc75ec83510de21ea431c37f00561af435881d9059d204676686a90d6233fc72b80d30e063b5c1ca81350a92112c40288691022140a290c6a90d6228ec4b085e70c2a24ac3458e0f19fe175c336870307fe3b3472b80d30a421c7c76b81350a923af41c0923f01b6218a75ececd1dae0e541ff86bb0d6212e4280881110d220142268ebd247e13a406d9155827a01f275ec3c906fa460c0128eb7079a45546df45218a42144c03e80db247e34762668ee48a430ffc1c0923f01b601f477285210a7533fe68e8cff0e3d3a06406878590e21e1267fc14719fd383e30a861f009601442158e0f0e323a0475e923f9d9a3b0c2008dda9d7b1aec02680510d6213a44e78ed7097a3b0a740c04d1c2924ae4b08a3b247e1ac43548ebd0e3e1a0c2f3892b10c539f6740878892573b5c74786bb0d620134025804f00a238546ed8e7d1d8613a412784bd12551df6439877ca47f11b4234923887a70ecc1e9523d96a20c145b352398a6e3b7a75ecebd08da48e291dc133230948d613080b70f7220943bb4ebd8e32179c28e807d1c1f013c02686b10d7a0b3a6a4c0ed0231210e4b085d70bce16ec35c8a3b0c2a352434582e30d621aa438f86bd0e4e31444218e0f01ba147403e48438ae6300c5fc865b0de21d54445885f1086142428e8be500fa480422f8be09c1f1ac4354871f0d7a31447078e7d1bb6093c7474e0fa46a187c30a82c903b200ac011802702c2383c91a845f00fa144c29f837f0861383e35d86b10a820df46e98e0f1c5e13b475e818515ee2c841b28ae8a46b1484913c46d00f9488e369886590de2194352521d90d220423b8c8710ee13a06434879c9a93352474051cb8de2196c274835f0eaa46dc2d04e818d621aa4730c2e30e3d352628b8d489007200c3b7c8730edd35264b086b10d7a1c646288a3b1dca14fc28992189a3b052467fc0e500f93146026804f059d2d1e184830511c1258635486b105c61c7235cca3b0d721ac430a86a9168e25842ee86870d0a164c38e859503fa03a401f807d003a07f4175826b0389258651d8615244e25840fe85e70d0d28ee35886150d52179434283a90e3525869138b471476314491a8eb304e22582628d227168e28ec31086150d161a1c2eb8c511d662584071824905d633fc90e8c0c99ff0c14911496185d625848a88991060a257a4b0c993060a2582628c4330e4e18846c28d49196a28d451b8d7900fa0bac32d80e308be11a462882491a3a33fc5cf81cd076e18ec10383011cc2472c10a8e80a44f2d1c51d86b10d521c742f385e5244d48d651a8a372431489e7599227060648ea913c6151326264491a922700f948ee35e86150d52488c157803b061628dc03e9219244f1a2c0738332a4470c2c6284b4794761af435886a92446177475982f30e3e3a7c0a48145055e37f41438c51181a0ccc184826b168d488e35886a90e36052c38e521d861e2d7251dc6a90d620b8c38f9223243a185451d923b247a1a2c913923f0d621aa438f871d0bae0bfc28b8d5f1a7a196c37891f0a47f1aa4358871d0bca179c38f861f0c2a151c77285090a7609c403e9161009610aa91ecedf0abe142476f8ee50a76114c29b523b8d521ac417192378a3a1c7a51dc6b10d520b8c38f851d24461aa435882e30e3a179c2f29225147628e438f8615246e4864345923988be142429d8ee4a46f28ec51c86150a42489490c846d0d1548d64c98991243148ce3cf8764a46348543df522f8a061da602e8769102548a69148766a45b0e5409a85490a061134915c811245321a440252279d9a187c01f803907ee3adc6df83cd1375489651c8a3b00f9488e35886150d521774343832b0e39488606e807ca43f052c03e521d9a9232d40a9921b82b638da410c50909cd0576379847d0a4e208441787d3111a0be42ff875482b70574010815aa43309c4137807c8a5b081c18482f8896f0be48c9852c895f12bc35684b6a427063c2a7434186820ce425651938faa1f6441151478a9e30868a38818969b)) (q (ReplayFast.packedGroup 6 0xda21b5c04906d50d9e024836686db01241b647518e561d422d1c5750b4520be43c88328fd7221441e47df90aa1f7a3d4c8550f511e8642a87a08eeb21543ba47e990aa1faa3acc8690eb11e9e43487a68f1321a43c4477f90d21dfa3ecc8690fd11f063ec87c08f6b1f643da47998fb21e62405c82f10151fde41787f68f2f20bc3cb484990be47ba41ac85f10b92096437886c8f7b21bc3de47e390de20d23ebc7d70fc5205e3eb8816900f1f5c40347ef8fae1fba3eec82510911ee641287b88f5720943d5475790e61d5a3d1c8730fb91db643887a28d4b219c352460790a6181a3b5c8510c0d01763b6805c8ecb1dac02e47638eca01723adc76300b9003e3ad800e8eb31d6400747578eae003a8a0c6630e56054c10491408fab1f543ec888f0e99206e0aa82f70d461cac17c86050d3a17fc3a6888710f2206c29551db8e56476a17ac72f05e90bf639782fc85ef1cbc17b42fb8e5e0bea39ac7290e691cee394873a8a531cb429445258e5a1492293c72d0a4d14ae396852a8b0f15cc2c345898ae616222c5c5730b15498e3219262a09f114c827524d8c824932923c641248d148639885208e8b1cc43a25181809a46022d5c1f30b55460e0289182a35b1cc48d6527b8cc246c220ec051083945de0f89176a2cf00ec8b35169807645a293cc08722b9076602781d886ff01441bf438380a20e0a1bec05106f90dee028837a870301441c041c7807a071a056c039015902ae01c80aa835315f40d443438af60d0a08ac03b022916e62bc85b88243013409040bf809602fa05dc04b017502f602580bc815f00e405745958aee16522ccc5770b3116de2bc85b68b6b15e42da45b38af216ca2d8c5790b61071601e81c4839b00f40e641c9807a07220e5c03d03950d7601f835ca25f1ca489745978aee165a2cdc5770b351d2e398874a8e931cc43a447438e621d0a934c72924d13d3601e8f4c8b2718f42c951cf809e473a10bc21704263c9a93bc0d510870e2442152758176023c04886249fb73e3c0c090489e073c0c7c881691fb549ce244848b005949c683390c90a924332937c61d0c36025c8d9526d881a1554238526b8c6a06cc10e52698e5a1cac6ae52118df219a42bc85d72421499e02884e4a4cb15f430e81c9048d48de36c9236a4c709b49015261a0460594794502b9f82058c815525f8df21b6492ec5090e3d496e331865b17f1496628484e499ff120c25947258db233fa391c7230d4e1c9292bc16302de3c3a92ac13f027a1c7a82ec6d909261b12827c669077a10b27d6d04f1f5a0a2482e4f4d80ca00740e44eef9ec23d340b48eee9fcb40247f281851ed5494e00c801b02b1493633484530d15492636c851b0e35480e334845f0d15116633485e508b21a12894c2eb055525863ea87d912c1277e39489dea103442c418472791e61c9a43bc209149915462a887b7a40621da393c7270f6e3c6601c803d05fe1f2c5a38945061e239a3e5c26b04991ede01f85930f6e18e43e5891b12be251410286cf12e629363318a3b8e523c6245fc12f23091f2e394803f0b2622fc497899122421f2c4428875225d22fe37d86d10c721ca40d988bf123e09dc10382f50f96221436c9250932b00ec01f9248917f06cc008806900be02ec1718015007a01b445f908903b20c8484148bf807a3dcc92683212102093c84247618ec21f2a3dbc729007e164c52687b71236257c4a286310d9e0824452814f13be0be23dbc7b70da21ca401f859311b6239c48091210c62277a3dbc6d10e5200fc2c98039007a09ac1239083040618743db892f123e18c451d47b78df61ca401f8593117e1edc4c848bfa4a6265489488bea4a718c4368884c949b25cc01f8593149a28e2928c57310621eec2c382910b760b4438e524f8d9e18c439bc7290e6d20662bc88188f7f1efc3d8c85f0f61493601d803d249742247e482892169492628b84aea48f00e401f846507f949160b48e16a48719a422d842e8e731ca439c51218412448240cc5d70dee2062113c2270c491ede331803f0b26082413b82f50fa21f5442f87d90f6e223c8e98a230bae2064920d083039e0964129520d9f5e47ae7908169201947560d99088a31719a422d868aa107175c3338686a0fb06cc8424f7188fa149a78cc737231648323fec85f0ff939be7078f1902d2400a707c16302de3c2a526c6310da21ca44d5893f041228ee13b82f513bf47ac3e5484d8e52475439b47278e4e277c036805f109a175c00a81d9147624ec03480390022017c01e83290646269412680bb12220c0483e9083049e3dc251dc03f0b2628d4171803b007200f41948323049a0aac48881b312dd258644791d290830a4441bc83710be1efa393c93b12c2277c01f8593146a1b4c42685d7149a16ec2b982e314761c9c199891105fe18d41028a6f134a161c3958277108220ea51dc6d30ae6096413589110c6a08142c3883510de1ebc10e83011349284641a886f0f5d258649d896113bf25bc479c6db11e5258642685d7149a00fc2c98a350366244413587278cbe29bc37887269257186434548f3807600f413c8e0e91e306cc72f48cd83ba39e2427c66908b61a12426c6d90ea9210690482f49033199c2d947fb90322214413854a8eab0b8c37d871c8b2715dc2c94727807200f412682ff062a25bc123872b0406) (ReplayFast.packedGroup 6 0x16362c6835ca7c7040c36253e184f21b129efc1a503914f7614e8114855307ec01380fb05524f6e2c781c8858b16442f942b9858a0ae436253d9810e02aa9ebc28100594eee9dd8772a7ab021406b80bc8e9f442c8a5874ea7a71b0435982cea7a321243e8888b0e9d4f3e3a693cda24e0bd29e5c08901c602aa9e4c1f7039146ae8d58734a7430f0c9d053c78306049c9de80f30ee61e2408c51cd807e47329e2d1fb00ba1e2c3f7811b001a0d9a9e1c8250e15130e37784f309854f0637384eb09654efe34e82f4a0ab031c0629054a77b020c05c4f6781a603247b353bb8f12045a9dcc033006e00d47d953b78dfe16e23eec3951d91173e3b287dd0b9d455e1cd9156a76b209444453b38466071a9d8c1eb04c54ebe3a9913d0a9d4eb631c873aa757467439d53a9813e05f29d3c0df015d4e9606c80bea74719ac0eb85b8a74319ac312539f810e05629cec08d02b14e6e06b80aea733198c3a653978d921ce29cac3b507ad4e3e8fd938ea727478c3c853918dd61d429c7c81309fd4e3637d9338a7171bcc3a84803819e113440180a0a71318dc39d538781fa04829c2c69b270717f42925381911a21fc3a987510bea4dfe3488734a6fb320421a8c72a21b0824886537b83560d142cd53478dd64d1a9bcc6e70d894dae41191c9241222349b553778c9a4dd618c911ea6e719ac37e83790b614dc61d685f2a6df06cc3698586a6db11f4980536b8ea61d442ff869d05f94da616d936784f245d29b2c69d0e994d8e182885ca6c3198c3a9534b8df64d2a9afc6e1223d4d7617186d50e3d4d6e072819ca6b31b8418b911ea6af17ec17d53558bf61cea9a9c2e324bd4d462fd8736a69f09e416e82aca69b055417d534b8db239829a4c3c30c494ab637292aca68f1cd48ce8750a68b11441de92f38cd64bca9a1c6e522754d06042802ca67f1be499c52d38da24b4a99ec30b22b2206a99dc63725514ce636d82eb0e3d4cde88b91e0a66b070c2ca515b8cca456a999c5bb0b654cc60aa82fd0c0a4812899c6e322654cbe0e1859aa65b0c44995c6d10e71095605a866504a94ca636492969a9b1b6c6a653278c460922203c3b7016a19942035325a2b20bda991c0df07ed31769918c5d0606330a991c31106163042990c07300ee067298fc07506b94c7625884af0dc60d7298dc6050a554c6624184b0a62f46342945315869e12b2989c07108f14c460a782f6847b08f4312530f8efa1d8a986c1c3261719242cd5309840e4c1e13b82faa60b081c17c481190221122981d1c9111a1d42980c6eb0d924bc297fc8870eba1cd297ec6310d9e1cd297dc08901514be60dd8244a5ef051c03e52f58f2e05e2979c379084d4a4e2e99292a5e3445c29285f90bfa467c39a52efa24e1d42976c4f30a994bae88585250bfa1d32884c15122114ba68e48526a5cf13bc38452e5a33a1cda971c6d50dee174c322915324a2165418c831705e24b860d281c4a5bf0ce41bd5277a52e10d493b887e898b05fc26252dd8e6e482c17b529d8a664a7296dc48309594b661ae84ac86971e8c1a552d781f60a5c08a52d5a37a1492969c3110e6d4b460c79078a59f0d243eb805ca59b191436e8742a5972094964c5bb0e110d5e323835722754b1e16882ac8d4b472435252a38c8a4a8a962c08d01754b0e36a9251075a1c7a960c6d90a361c7a95fc75d10d5211629785669017066c8a847ff840217b2263c825103910261db847d107e21148de87ff101614ac2048185098d4af629884b0a577050c08a52b9a55214a295bc7d510354ad60d99106a527191c94952b38aee0d6c25992b181f60452130c7650f720982957c5330ad94ab60e182aca183430488152ab8a5e15c2954d18d0e6d4a9e1ad84ac9843063c0a88c20a54b1e143ad52a38dba44ea950c52f06b6120c28286e3095947a622883bd0c8e14bc8f4529f8c8e47a294ec64b0e854a6e04680bca53309dc17e5109831e4422610c5271842153294bc6370e694a5632386e325270d6c89d4863886a218a944c20925114a463228b4ca51f1b24946c63724ea4a2e8c68734a5130c2c39b9287a4160be2942c0dd017d4a0e325911ea503192c29a8742a4ff039c0ce527d899a148a93bc75f0a9549d623e926d876a149239ec72904120c2c39e526583ee0732928c6d50e3948d60ff85eca45b0edc292520784d2099403e520182a247be1da852884c71d943dc8262a3af18dc8eb51cb89e61c228d0c20905f9464640484c2a2e7036c05f515b840a2122214c61708514306860870721f9455e19c837ea243443c41f51078da64942882c72b23953dc60249276908701244214e0f818e48d225bc72f096d352639691908bef1ca42fb4bf5809649d2442c57724c921e639491a090e70ed48ab415d8e5e0572438c03922b521be069922c90db1bd4900486980a2441a433c72f17e9218e32e910487b70f6c936485f82e2383a42ec72f224121560228d4890a715d443147cb8c861f2a428c72b1ee114b6397852c907b1cb49034833875245ca17cc72f05f116162b985848b4315d42d041b7806a06da0dac03503690d2e01b834a869300dc1a4434d806e0d32050c0310141046e022811a8233011408c4117808a045a086c033021902de02180b68173010c05c41d3808e074a0eac04703a9074602381d0837300d40dc43698092))) (q (q (ReplayFast.packedGroup 6 0x1fa48fd800306cd1e76068879caa5f076401180bcaa5b00dc1c891fa9de7020c05b485f90be3bcc0b38efaaa571b8436e81c8aa3f547c0b981671b41384625e8e10a2e345c40ec5529811a46ca9e3c0c5278d549671385491c49546630e95249d23546472e8e91051a37a2a93c0c51b994dd632686ab26e9549612593c90491548e3388e469cb31afc35583450965313e09280ed022d312e2bb85791896313c2e18c4c919b39644668e6aaa43021405d551f9c3e05946d5551d807a00e41255517a3f61c1ca8b53c98aee15f49e4551b81aa031c6e654f9a9f2315aa8cd5191bd60a146f15519850e0a2472f55178f8e0b52a8ac3e9015539660f481e31cb1398e01b80351cc548ce0cf9232aa27544c0b881671bbd544e6f581631c3d544606580d31b5d5416a828dab02de37aaa82c1712a09543e00c806101555436122950b85465322a84cec90a923b4aa83c24505b65322a82c1731b3939c67388e8903be39e2738c1ed03c639c2a70c39f29c1540e6f885491bdd540672381631c4937766f684bd1bb953fe17b94fd82ee53ee3cb87d29d03046474084faa9f316f462d54f7818647eaa56c139295953262bb857d2991359ea7b8d5f0b8e359aa7bc5bf0b8635823ddd14b0f75386e70e8e1b0512377a707c047049e383a721c5811c8553d60938118a9e703441314e078092011470354f180420452a77c6b30d7e15e42bd84e909ce10441be54ed9dce3b543838e9ca6374c6c17d54cd8d661b04a6654eb8aee15f40fd81c8a9d310649ea54e782a6539623e8526a9c709b4345488580d201cc07180e9110953862bc857b099a0dfaa6fced51d96152472a54dd87c6536e1d1835ca9b31acc3608c50a98b00eca6254d78746038c1f28478a9ab0f9425654d3910e449417b54d192c22172a50ce4b1b6605bc0b28df3294238a2a02c0e328091e763b3879ca99f48d492854cd823e0b3aa65c0e308e153260fc81c8a98f38fc71c82891bc1383675d8ed1097a38327b8c4011ee1531607b80872365530e2bb8579298301e403b85eca97f208c90482f6a97b0edc29454bb8caa52e6375874ca66b1b9499a51f5874247d2a55c04529563d5a3b4c76909f552de3f48812a96b0a24a59c1151e9d52c6324913aa95f0a247a754ad81ea0452a55c04705923dd28fac1f523e91f7e3ef88128f3b1e740cb54a983420712940c6df2501529e07080a8898711f426154a58b3607ec89d4f23a01e3c8c0b48fb0a947193c12554a1828a45a2417c6cb105d527e07080e907ed4c8e0739322a85b50b42a6549d81b24b12340c6810cfa1892a4dc68d06621c8aa4cd15100fa179c39154978a0a15baa4ac509267d524e25983ed09614de62419378a5e31bcc23e92f0a6774cec93a52e5a5ca1d32a44c47d2911524636f8742a91f1b7c3a2468fa4321a3634786090d19523632084650d0921b62ba886ca91704ec09054898e6a463491654878dde13cca42c735257f4afc38454838b421c241af84ef09c51fae3f58874a90321f441a8672a8ff0de437e84e2a8fb171c384547b850a161aa3cc6df223d45b62bc916ca8ef175c3aa54758db24a02a39d10b23a544c63719130a8e31b940e1946f862a0ab2a36c5350e91216e385882510b551ae31f8b4ca8d317443338684a8cf452c17a546590961eb2a31d229103d51863fb8838a8bf07ec0e6545d895a12bc35a848728b74aec38f54598d6a121438d9457874e0d72a2ac5d30e41514e1b2927b11161ff420248618fee2182a28c3170e8d513e32a862d087e19caa26c20705e9512e3259358a8930d6c2c954478b764a52a22c6ff0d89510e36f8746a88311448fe51338c9e44caa1fc34f06854b1e4458889245220942c3870b03564b1aa1ec6b7055950ee315873aa86750cc44554398386192412253c385d61c8a1a9c62b06a650dc39a86c917a54cbe9e1888886b3171c2c383590e1520be2e3858486b320bc4354353a65e4a5c315873b05fe1b4436786c7286e0c4c48f8921176a2f3459782eb03861924155859b055a044c088835306b209ec0169207041a0912997c62b265e2f24a1bc30b0e754cbe36c862b0caa471c39d87350d9e1b44997815317854cbe997830b06262cba997d437265e0d6ca1c532f8c9e4cbca1cc153179950de0a98bb4a86b16f42c25433906a19d2a18c62b0e6950be36883050e6d50b689e874ca85718ac969542986b612d299ac6492669509e51f8d66a84b11bc23c80dd086103fe07f81010e2b1c5438886c4a8470a240da5421820203fc362541f810a035c05d541d801a001420080b906ce506e3f78778a30304e408a86e7230245fc36244d5827e1354090541981da04321fec6090c2e0fda1fac3fd0c1e0fd2a0bc3f107c21892a0ac6490b29504e33f867b0c49504638c83ad0bde50442cd458d874e19042c654118e324fd4a07c63d0bdd50362af868aa2d70e842d7916f22d60df2a05c7ef0f1d10be19b8348885310a42174ff3809201147f954098a9243f2a03c0710a4550161f48478a807038c23b5401822e002c0e853ff87420e029fec6090c2e0fe29fdc7d70f054fe60a48522a7ef19c488153f58e3217c28d5c62b23554fce1c68766a7e3183c3118244a7df19349f6c6e10e954fae1ee83eb0c494fa60f38035008a04a48fd53e784020eb438c85f2a7cb148c36c86f70d89) (ReplayFast.packedGroup 6 0x6840ec45a38ca6170c37685a2ac6b170c376870a979f2f145e39373179d4d3e0bd82930f7a1e4a36dc6db269d58ce90a886c8b431bb42d056318aea1974424562f80560d44b01562d8cae58a298dd1e322964c6ab15c6290b8e19cab14c4370ce51806295860110c9589e0a98b06a667462441a82530cea073c999440986ca102443656258c1e188c1254d89877a3622b11c03d0072090ab10c3bd07f1587e0828160ac3b1a84424421f813e18ec10f561b87660f5a1e3c63b10910cee19d83c6ac330edc29551ed8cae47b2b0bc5c30ce93626228842c9afb364c6be85bf1b1158562e38d8c87df0f7c1f7862486b318a41ac5613876a14aab08d5590155583e07080aeac1b182430b83f2a373196433a5057804a46e280ec05d100e111a7ddd0571f76058c80e560b80a20ddc0165199a33214aaad0c0e32b41582609f8120ac0f170c6bd5465813e519205ec02501795816a5285f122754466317821e8b2b165488c859aac07166ca5281c48c0f0ed430388492412207c43952d5a36211f496a8886ac03472429455ff9e6a40e4afec087015957ee13586430d1550f6353943ca5f3082c97c4213a45220d42c382130ce957e62dd8674abef03d409055f58c621b3c2c35317876a4c5c97e446188ce1182af9c15123c14cbe99794baa867195431494bb0b8e50caa33d2e510ea17fca335241a4822062af8c1550ea61d442ff85fd0d3612daaf7c3a106f557b6011802702b14ae61da92b8abd70ed49af55e98e56198c10488490fa2207c17e86a30a55519612e820528ca087a42dc85b0ce9489e2359226aaff50bc9059362a62309dc1819310a89b09dc180944c895707fc255516b83ea45aa9f2c57927c94e862bc93a0a5671b8c95951058aea44129e2c38b2789557e1c8957eaa630e1caaf5459809254c2247c48f28b135261da8d4889f30e2c27c53bb830a4eeaa22d1cf28895676375959ca83b0324a0e518181ea4602a29c66128a550461009410abab04acaea55c987325722a37c2db28dd55560649554aaa30e4caa842238256088a050c0c9014154be06d952e885f0e2c21755e782565062a11c1e728454fd610093f4ab9f106494255cb8742573aadec1fb2b95566e1d095bca7b707ec9ed43c18782566a9e0c11127810b160fd82c4aaaf0e9caab48858c162212417c629105d5466305951890db197443654698c7a51a29d1c6ff27454ece0fb93b2a0ab032482a4f6781aa3d9a949c6d725252156092885490a71bc4429554b83e60762a55c0852a954c3602194aa8dcb1b94986546d8c9651b296fc39b25bd14863068520a3070e6c8c15177807a45daaddc27d2b75579690488810e71578e2ef8356a6bf054c294431b86364d7aaf0c47d096d577e8c982faabbb11d43a654718bea17ec9e7521f84f20b6ca3847df8bba1b5c3aa41fd83fa487a27ec1f7038913e60958337097a0d343ef84fe80b713e402d84fcabb7038c05755d98dc61662423c7a3108d575e1ce8411070112ae90c85f0892f125c25586c4abab12f4079811aa96f52dc27d558f8dfa16da9e2c049097a4f14a9880012b1d4d0e0e29343038d574e36b8594aba314bc2a055cf8b5e0df2ae6c60f0859572e2c881c8ab9304dc3838502ab8f0384ad048019002111aae2c0e307d24f62ae1c781021957060c08ef2812b182430c8244812702540498624ab7f03a40ff868304e556f62d4841306f954560719514ab7709ec01655b9899a14f2adbc669077a190431255b58c6e0ed41e7557faafe0d22ad9c641209e56c606d8bf4ab5f0ecc1e7546f84f251baad6c6d5253956ae35686b50e3d554e1ce837ca777554c07993baa80f01d4a035597ab2e0fcaad4c70109d150d63149434ab4f12f486355a586060bdaad1c0df2b43021c054559f8c8207fc34191cd07e5567636492e4ab370294accc20d012d565e32780a907e9565626f81208a0347ec4098500ab2718f42ca53e38502041a082c10527c544c63239130ab2308b4312558f8f16046aac6c037071e47eaac5c337070e0d22aaac0832aa9562621193d4aa2b0f94055424d81c65452121c2430c2209329e0c0210036004c01393c0ab0f046ca05836aab0b1bfc2f7558385060432ac0c1492a91511601381d905025112abfc7df09f539f61ce841106f5065e73e8196aafb0e841bf557b8dc60722abcc1c529620722abbc3ed015555d606f80aaaae7037c0545571840201f2ab7c12903de045c16b87c90f19020604080c3017155b62ee863d0d0d55aea108120aad30b1c16686c4857f021406b80aa856f0afc15b86c491b307ec8b048d591b2235403e53f380924fcaab3c013003601f2ab2c011003201f2152c2a5052a1b12ab1c33b06b9558608a86d901f5557e0248337259d557610085eeaab70a8495d55598112022c31255578b220d72a54c1f12951555620080b8aaa706149de5551866e167c1b440a181020f3405054e38c86538aaa7c5312885553609f9386aa97035c05455498072037c03e440f881e106c3125547870e0cdc1b3954586921e8c3f353ef86364fba427c63d109d088e25e81188437086c2fd8222858b0e9c16255438aae06722c7c58f0569550609f84d1024154fe3b2953d8f920b4aa9dc7ab03a9040626d8101024154e6211837aaa6f08040fc8594aa6b108c94d55338906142436c84b2aa63)) (q (ReplayFast.packedGroup 6 0x58cc40f5351a24a1d749a882f8ae6b0e840fd85f28b4b012402385a4ae67063c58a56a18dda18ac2e194848b4718ac2d187eb0e695776aee8850a85b2a6c12e8a88a5171bac9974d818b8616f46c0512d8a2e44b265fd4bb197b10fc8a44cbb884e32661cf837e957f2afc64c4c0f8df21c825afc26b28e12afe55f8cbf181e32ec3758b5f197a31fe36491172be531c613081eb03da1c2a5afc6df16bd303e63f8c0f18e250b2652c6370d361a44945926c98e31b645afcc7f18e2303c6528abf26ee056c5af818f02a2027c80693a71e2550b655f85372d4132e6284853c98ff2afc0a88c7f197632fc3759281197a32be364933698ff2afc0a88c0f194a51d465e882d197e47848e491e310fe209ca1692fd24261a446578c7f234a32e2607cc99181e5a8455f57318a7257dab95c6e306b60fd4a528460981f5cc4b958cbd157e14bc2ab815b193231c40a88637076a14a498b900d239232bc43f873b25a60c4c0b88c0f16be3e8425386e4aae30eacab85731957e3264b97c15b2e5b0544823572b8a622afc64c96a182b65a82b94c3b525a9352631d809f1a9131fe31e84330bba1a143348c7f086a51246385727876e198496a572586321d12b91c50926b950b697e8735195e18aca248cb8a8031baca16482189062082919c6950e69463e04f8529231e58e23d3d3b5236107760ee92328f131e243d39400ae431b543a1571f876a18ec04f83d5071e4e52b8ec14122d14c3e09880ef261d453604f863b22995c6e1de845307e55c66010971780e20452352c72d24ea11f4352571588fa48b275ed5f51d7a4bf2b89c391072a56d2b88c15329795c3e74080010ed15bfe32096fe890b12bc242835cae1b0ed442451a3a34652a42d956818aee5a02b17c6472c5d50761c4941cae1714e4b5c45a58de21692b2bc6412cad4dbe31a936ea7eb0eb49fa535d8df64d72b84c63f26b15c1e8b0807d009610a2963c6cb258d21864309638ae0b01cc2f948418c6a4dbc0d988408ba3174494a570386060c1c5a8522786661a2c17392268b6318f42e883738dfa199c9b986870d0a16c4138837308e15c061d484709aa3352ca348d50adff119434556fd903a208c43292090c060beab7dc453084d5be632593eca8a346f441e46e18dc25142b7bc6452c995bd613583150dca070ca1c80950f960834a8a95faade71d8489153ed862e4fb2b78c8352dd95bbe414854aaddb195c21e8672add7194c33956e98c8a4d62b73c3450b764a8ab72cb210b862c928f6c62d23d958ae32b843d2c555ace37e96b2adc73af439a56e186720d72a58c6e329615b7e334842aadbb195433943c78cc20f1ab6dc4330a954b9e371929506b616ec97384aca69319a49a44e8182563a02b64c6e7095a12c41aa96c8ab4b054cad256d9896212d428a835cadaf0684ade56d584d6190c8c556d38c2e0feab68c72f0cc60824424537ba6f6448ab67c14f16015b360c7843f0a9d5b2e417947d068a13bc256547d8d9651f2109c6cb04255976b2e9670ad93044c03e522785d2489ab63c5050a72159ab61c6432d850c6e326831aad8b0c1c1818b4aad8709ac1218095048a4f2cafd55f19036449caf856c1987a0c545c856bfa412223c3e991c908fa1d342fe852aad7b139c37e9182ad7714142b5530fa61e0432b5cc4830a0a51fab5bc1531719313696687430c7e3132b09c1532c2518060a98600ad6b1d7c88e56b386f213b2b58c6690c82114c34256ad8cc65ab297ad2f50fa52efe1818bbe846b089411a8624ad5f05b479056ad8cc22f82b55c4650d195aa633385b4ad4f11942b653458a724d12b52cab526e62afa1a8d27323760d4401656a38b86214ab50c15120895a7e0a98afaad3b199c37e85d10b615a6e33495b2ad33190c343569793be0bd23a4c64d0e91084e2e38212ad2b082cade560bac1616e2b49c37506855a4610a8f44ad1f051c0ce568d807e00e41fd568ba52e467493d42fd8faa0bf2b44c3ab08e10f1e1d983c6ad0f214423a91b0ad0b19548d8568384d64932b0ec307040e18bcb0e56818af217a4773567f8c5209749b78a1124d555d60439574acfb09dc14954fb83664dbc41bc8370525534e33094d28f7709dc10381b305f61eec1494fb183660c347d853cfa9f605ea977c66304124f3a6c3d2ef1b0d59ee0498156a9a7053ca69874cacf3097433a567785f659d68a58830ac7f0edcb1f5191a3222222b39c61904910d46b058351068559c6330874ca8e3190c12445a58cb61692526c309040e18e4526546784ee51c4a33942ea50f4a1c39c4d5f8b8e357aaf2c3052bc954be0f9952ea7af09fc9eb566fa19a435c38390b4acdb576cb07868aacd70a643625669807a00ec159566784fe580aafbc1392bed59962e89372acc705549b58526acc319a42298688acbf442ca5d565d88ea48b2af2d5e510b956cead9924cacb71b742cd56598c82114cb10565788a659561de83f6ac3f024cb0f4f0782ea3c1a5cecb9d0b7e2e8ab29c08f0861594641a882aac9f19142cd564d807e00f42cd564b81b22fd2245c11f0916041a3e0c7c1110159263bf8804ac8f5564056450187321402b0ed61d05f5591632383f6ac871b5cb0156418dee16c27c4c1851f1158fe3328848ac7b013c02885b88f5307443d4878aac2f194cb0b563b8c6e58e61da83d4ac6f) (ReplayFast.packedGroup 6 0x2624113911f081a260c26785092c1617ba206c47d1a9216da113c9890dbe09444be8583081a10cc2c9897b0c7e19a4398816100a2013c03396a9157e251c284911f0d0e260c9e7847d24a23524359822711d1251e0b0898d09de26844d788ad0cb6063ca00458384a225f43348051009610ac24693cd0806264c128897d0b2625ec025866900a210ac4c4861b07620584031804f0036006402f801d00ca019c2c185230bde133cb0545838dbe18cc31f85730e62013c40c85090e2a2afc88f868b130609d417f82590dea20f4352881f0da61fd43d88947063623a404f93950b06086a2c9c66900a2012c1de91fe8807100c7b5899b0b2612649664f6b880605844c692cd0a1214d44c1898912f611f421f8d4922a616de18c88e88807191436e8161131a13bc4d089af0806266c3a18535197e25ea201c01d0c8a1b74b929709259a1264b01425184a2100c0b0898d09de14244c18f6b0b6d3f961d994528b6f16dc2a54f6b887a10d44cd944912f516de41491bd2e2a2622201c25102c2263427789a10806269c364927712f64a541ad85bb0b6e1c24435875d265a35d44a386e511d116de37589ae8807019c1ff898d00c2006c00c92cd250212744bd84712a1e057c21a8f3b207e05a47e842518806269c1ff806700c20584128928108e1100e4c986cf00a2013c27789af0b6e100c4d086eb1fb6222441287090b7616fcac78abe88070ffc030816100ce094423b8403132516de1ff81610a8509467b589a704a226842db8875221626bc7edc661297116de97e899284a3264c7b589a704a2100e0278819157e26bc8e988870eba4bf2128c9931ed6269c31887290ae605844c68051009e012c4cd8657087a26bc7ed8abf0dee16dc2dd96ed1f06439c84d892110b2100c128910e9fb718c48e985bd2de2222a7b5c9af0cc205844c684ef1ed6268437592810e9a25ecb5a888c9ed70ffc0b08cb89ebf14244d04f538b7a2afa262cfdb20f505862ad85530ab2014402584ef02c225f429c8983131226bc23e84c5157e19acb1e842b0dee183c4d08b4d2602269a0b0c8ad0ab2154c7a9855b00a2006c00c804b09de3f947b5817f02c23d7a7f2c18320d610048374f5380a2012c0268ff11fee10047a944c58dea006c00c804b009a22b40b08989135e3f9432d874d2bba222440484c4a79f01849e7814b09de148c4c6871924ea478c41394410a9610fc8ee899aa88313bc4c6927523c6209cb6d53cf930626040fe53cd8cd2183c2068684a5870b8c37d92c3299d4c262eb9640a5eb0c4499687c10525236601e88d8836f04bc16c87c50efa1e7c086800b036d364e026805109d9354e327944084ff1c0413f86c487730ee42954d07897a3ffa660c0ab015e190caac46238c461844b464c5b877a0d3cb49474b8c9a1d2a5fdc307013e4bd49824ba983d653ca3e6cd531b2a33045d491e10f9a364a5d4cd95239222345fd47cd9982054c6ca8d070a4e2ea434d87cc97530bfc18c831717524c2462d53ab84ee5692982c3072609341e29483b528da341a9b2c3172a9d4d461de845108554c1e18482071477198c51d51158de65afa6bac63906261cda6b9c8870d2e4d426b6c30b22292fee3a9866317f535a62ff874c9a8311f4b0c4cf5a79e0bea654c39d06fd31166a08b971ae633d41da8ca902a631126b1c30302a64c1a67ad28119e9277e4ef82fa8bef1a7c34986990d4217da622d60126c90f6610482f887a30f642fc83d097e315e42bb85ee972f4f3431b8cf50c62358c31c8b97226631145f88ca9060a09dc9e686311ac618dc67a93ab1ada35d497786f10ba235a29e6cca9061635d4b9a8d75195228ec1048bf0a75735d4bb393ab172d28ee51d97690d2e4f329d5cca9061218ac9d58ca90612081c32a862b2ed31d343488a3aaecf35d43158ca92ed2311418286d12ecd5da690f862b1aea32a46b186cf06165d9e43b8bf0aecb1a448d257638c561cdabb0c3090c72081c3e9887f02a65d7639b869705f54d965f8888d0fa632a46ba86631a824d94bae91a0aebf16e42d9833f2bdd5d760a98ca8aeb707ec0e35759903e1492babcfef03063df2b9ac66317e15bee31b92d2ac7f442c8d25303810e00b2905d3030a511d2618c87488f371b9c01e803b056119968bb85b92e6a16ca21cc3bd2df5077602381dc880f05549a682578d46149a0c8c3090a5a482c927418782aa0edc0c381910fa2207cbab4191832202d433283b704121cbc2b991890ffa58fcba0825504ae101c31481df087253ca0c3c155076e061c3cd91bd224a5d5e29586a32341472e37791caac53195cb14575587420df2ba0c5732e815d4e102814f060e0be280ec0d520395d460a782faa9071bb4a414f85a14616048424f6b9ed6156c7c252ed831e4bb2ba7c35f0b7e214aba6c2ff249d58a62e39628ae970884066821cae93079cafa5747aa7a1e32ba2d0f50aca41e2975d1e325d55d0e04f8f44ae8318d48ad534597c22f949a28bf8ae7f0b6c19953f1a7e2193c1f9573d8dd652ec9da947ca3c3054c8f053a3a33a1d4a979c3792d664bcc9d1811f07854efe3a987510bfe4efab1fc2092c7d489e321826b062a489a04ac643012a1a2a9e8c72b0cc20ecc9e8573b8fea1e52b9cc7a10f8d4b76185814f25ca1a7496e4b1f8b7a2c7ab9bc5bd10d9102637a8408ac67)))) (q (q (q (ReplayFast.packedGroup 6 0x16eca2047c38d5616ec2bb8d850af236442df87551b3113562bc857d2a964f4a0cace431c71064e35584d5032616ec3aa911c83273b9c0ca8283279e064c26a93cd29d61f0ca568e909aef0c0472f47c38af215dc2f482ff06461acc14194eb295a531c89685770eda4dd43e1818f1aca2fcc7f88b9a8f872a7458d8ff115151db6596818f1aed06563b687c3279e1b043558dd1032a0aba6e8c6c10aee15f435583152eb6065415847c38af215dc2f4819309aa182c3558c6526ea4d745a88c172586447c3a1820705fe12741918ab117825d4c12e87d11bce38f43d8816f22311db635587552d0107566c281b3176506569e685790aee17a49a995f68327064c9e79453279a4e0c35986ab0e3e44b42848cad162255340a78e3483275204a2985bb27061c0c9e784d50c5615dc2bc854703260eb48738e9d0bda48d473d81db03f64c8474680471cda39546e880d1006a067c09982ff230a0b5c92784430f8621f43b688352dd607520c9c4d529024f3ca299259298616ec9c18703230e3a5c2a3819d1c921b3c3158579031e4bf4591887d0ca648a441a91ab0b0a07ac2a38579033a39240c9818f032a0b5c46b8b230f8e194cac68672a903514c92c94c30aee52046b28b1b033a063c72a5481a7064f3c359912ca8a74e0ca20c6ab0ea94e0e9c184d4a79f13541719383a23a5a028c3c4ef230e4e0c27786b30d561c7c9e75401adc616129e7c5790aee17a427791871dcd4f3693b93d2a30f135435585bb230e44729c1c2e32d014b2613b830505214af67368e8d042a36f2952ce6d1d3a0a246fd527783ea473a92cc5770af201d403985eca3ff15e42bd9754a23b15e488e85c70b7a363a88ec5770af2581c6c1506b8ce23a32828c5770afa08c46c5c1f7038d210672995231c791efe13b86d3040e06cc93587bf0521161e1d284b089ab15dc6bf85791b161874305857d0b0e1354662905106660b7c16d8841039241aa828d0510aee35fc2bc8d8b0d661aac192911c90830b4417182db0f9a317c36585bf060209dc42050518af215dc2f4858709aa0b8c6e8c5790aee17a435986ab06661c7c1d6923489ab15e46c586b30c26186c36085770af61aac8ff85e905c62ffc6628b2721ce1c7c16783ad0bda01cc92c84d5023e34dcabe90511a4210ac21885590a7d135659386130c361354aa084311a4202d46e85259964e02ec96280212a82355c0aa8e2ca3ff0c7c8ff522181fa54a28ffc5771afe15e46c586b30d56447638e87cd0b7e3b9a2c3c3230b0d439e35985770af21aac2f481f50e3e41be1d685ec8b0f062483785771afe1b0435590e7198a1f3488e85bb23fe4dd46cb86310d9e488415681ab0b0e1f8c43d830b249d4886359861d0aee182c2bc94eb048a4b0491a51ff8b7615dc6bf857d175a5d6c31a86db18be1b4c748827706020424a7d511d831241bc87387cd0d661aac38e50e7998a15dc6bf85791b16182c35587030b7e17a4757911f0616365a837c5771afe15e46c5861d0c160b8c16d85e90f9a532462f85bf1cd6394c0d9832d066241ae1228baca0a315e42bd83ff016a0d941c18dca9fef0ea423b4ff1840a59fa7b5c3ab17e13d7e24185050dbe4af27a9cc6318a616fc62c4cbd8a0e13a24d0c48309d1266e1d4922093271954315959c931b18ac8e14947a0ee43e42a490f290571824ae647fb9b7a37ec0b78e548d7300ec01c803d1f723c9c0b790508b6f0e4c95245b5807200f4848969121591036284871a84a3218c35c886c844f18dc36485c329024a5a0b0c5e50bce01f202fc2510096014402f8161131a089c20684510851160e36496a0844f160c4cd897b02c2263402f806100a2012c03385b512fa089c21445b587fe10dc23990f48b07094402f8161131a012c0289243081b25f4201d0f521da10047c6425180be05844c682278abe43fa0b0c05f09de089c4c1816112f601440268fff21da12fc4c4926d23c6209c128416182c24a044d3422780be1c04113425180a2012c2a5911d086610a44be4161931205844bd805f00a2012c277825112fa10a41de84330862152c3358827081a26ba128c16112f6017c028804d09de0edc128854b087a266c4d7866125aa470c8df89830c62264cb4e8abf23a61bc4444882524b24a5496489a084a320a441391bd221644dc4d7416180be014402584ef04a210a44be843502c10946277843302c1089e2418d9282c316d4b77405f89de05844c6825112fa089c4d389890b0625ec652805f080626ba02fc4ef02c22634128897d044e269c4c4858312f60144027801b0032017c00e804b234e16d4414854b086610fc215899b0b6e21d48f192751306133cb0589af23a62afa2dbd32925fa26844c985dd279916d68de875d24da1a5494b458380a2012c1de8593133618ac2da842b0866152c4158829106a46f43ae87350d2a4e0c2c145b58b26266c31586510cd626bc55f91c723a6221c446875d0ebe1cec0b3854c8b07164c4cd8051009e012c21584330ce616ec94a85b51ea6264a206d473157d100e32886690e9a32f44cd42279312089c4cd8161131a13bc2018983081a25ec21f87fb24e910360b0806700c651d42914403844e266c201899309de26bcb9e8f5e844f18fc36f87430b0610cc128897d0b2625ec31f86690806013c00d801900be007403280670dbe) (ReplayFast.packedGroup 6 0x460c1cd9157085a0d7429c94e107da3a1c0ce4df782b637dc75a80df1dba155c1f691869d0f00fc35f807700c65b2435f86ab06aa12c40a09567022937de75a87c301be38b475d8ec728823aac9618df700663b6424c83ed1b1e3b440578ee102624dd411d82370a6e39a4743854703ca19c47b8544182d64b0c6fb54018e3e4f3e30985770c1615e42f48d8b0d151f0e2bb857b07461f0a9e6c6cf0c62500298fc5770af6021c1f6931f2aed4e0e02680fd22394d06073932582920672981c0df0339363e35f85770af61aac1d38d8ea587129c76c5289828249fa93bc6b30d7e013402884e8a4b3012c9a042d583c20b52922c3a90a45359e2bb85791acd46ce07a91b2a357182c8d5523d81520fda91dc3e92bb546ae3558742a32f1afc35584aca30f02bc9ba8536811b012c0464ca98af215ec654511d8afa15ec01c9302836b0b54b9c81b4855f1b043559051055e4f2288cc12927752216309860b110a49dc34350e78b7e16f43e6408d807615f42bd808d01ee00b27a9c14f2c4d3b6e0aa93249d433a84632830b182d3a86188830319953a46a5691e69cf739ec72247dd8fba0e641cb8ec48fbb1f747694e858aee15eca6e4e779d92167c73b4e7b9c76167c7294e1b9dce39ec2cf8ec094a73b9c75a85811cd906560ca8e528327064c5d987bf86162d9a0c9c3070626332a0c8c6ab032606443a28e8514a608041718f6b0f7d294e0c981912e121aac3a28e85279a52b419082ff0afa4dd42bb81cb0646386c5a88bc1182e2ac4ba9814f0fa61e5c7488c49031e294c0bc4e91832251ac0c94e1b83260644355874506465c2474293cd295a15f49ba85770396531c7508e91196e386c58d4ea183260644b8486ab0e8a3a149e694ad0afa4dd42bb81cb16ce2a2c70dc14f02b6386a748c19303221aac3a28e850b760bfc2be93750aee5c240e586351cca06cc9b78bd71bc620ec102816f1d1b1ed41104e858c26182c190868697e72fcc91d4e65a6de59d4a264e5b81c2390eab280a89c1f245c48c81609b870eb46c548f191e236ce0b781651bbd36461008f6a9b1707fc5f841d58aee15f46c541918322075410081930c26182c1718f6b064a1a2a3dfc6130c160cac34541d58322064c0ea86130c160cac34341d583221efc0c985771d5e3644a648e6b1b8636cc0ea8c649b6736cc91e4dc38c3a182c8cb4db3861e0c2460b4d9185b606426c7d49306b935ee309860b0d1535de6d58ea1079a3a92699cda31c7a085471c4ba783ea0762478d2451bc107ce0f991ce8edb46346ba419183220ca40c888f10326184c35f86c10aee182c2bd86ab06461a2c34382ad01ce4f34a56813b033a158cb7f96d883231db4108819111e253640c9866d0c261b0430586ab174e1e6c15883211c861a2c9e683ab059203d4afb91b326a601fc5f881db1a6612740ad8d7729563a3472a8dd71cf638d40c08e0e9aef3a1473282151b6534ce309860b03261a2c1088d332579347e73f8d1f1cb934ce30986bf0c161aacb3683e929a9347e10a8da897e7079c0f58e5a974f1db41088ba6910b15e42be8d1e8edb23c4355876d110a15dc6998ba10c621b3c5b38b3917e62a2a699c6ab28de305c2bb8c530d9e18c45e08ab117e7053c944488598ca51bc5d9476d91e2064c309861d0c160a0c5f98ccb176609ac1238e43279a52b4a6395fb18062cb43b68885029e116c23293d51a4a4f6405a8dc29a3f09bc0ec4bf391e2064c3098d7704d6390cafd8d1f17ae0a0c0c993cd295a531c54e818f26222fcc904846511025bec5ed4d1f8c3a182c478819304d6091c04c87bf0aee10cc68f8cb70c6234cc1f492d318f221f43fa963b194134ce2bb828303261afc2bd86ab1db64f34a5694c7158e063c65684652db1347e30e860b11e2064c1358247007253643df85770af215f42bd93630fa2482490a88811b1e35ecb7d8d0107d202942298edb005a347c9e6811f10da34ca6c7d74d032135de1418ba7863a064647881930d8215dc35582ad032209ac5d38193032209ac4788d770d5623c436082ad18ca305c1848eb08323187435588f10d820ab42bb860b048a2e9c6bb8c6518a6305c558814f032135de2bb8d8f199607546bb4d8f8aee44bc18788751cbe452c0d9944d196d2e9e5d08bb316a22ce45b386312afd23c60c985770afa23c40c986130c161a1c5d381930c2615dc2be975b03f62fc41d595fa974f2e9c0c986ab0eaa00f4a6c86b30c2615dc305857d0d5617942f3975b29c61a2c03e925509a92e9e01e94d903261aac6c78ba701ce05240b087549b1f1acc355871e974f064c2bb857d0d561d54a7586832eb60c5419947bf8d5616ec3aa87be94a718743058099048e38f471c94c7042a2d423e1c3e506b91efe2dd81930c26182c34385770f86360c51c87bf0b762e9c0c947c38f7e16ec0c9857914a636443e18d8f174f3a44a7648f183ee09ac0e347c38f7e36443e185bf03261b042bb85790afa1aac137826b038e2e9c1908cc9055a0c244788f529d23135409f94d90c26182c90c83a90d09390e309860b0d0d294e52985bf14d12e9e5d885bf174d1efe3df8d918b76182c0c986130d0d1efe16887c3032615dc2bc82591b220b6c195826b1ea61efc5d0830f1d611efe72185bf157e1efc5d34e43976233243dfc30f0f7d3746297835c9b23)) (q (ReplayFast.packedGroup 6 0x15f473893b311990a7e001829f03c638a405882af0006076c8e742af9bca05bc6d3429f9c52000c13180b11bf2461ca64829f02e23aba001ceb51dba129c0018df101623ad476e81631c4e0abc98f8db0855f000c058816f1be101066f8816f1b61000e05880030a923ad476e8e850aee15ec02082af06ba01d40b1952502de4f646d742af9d6a3b7474280b10a920fb40b78dae808302c40018eb51dba3a1425395028007098c75a8edd1d0a1f745188041016204d416885770af6000c1e4835d094e0da415782c10ed20d6415e8ddc86b3010409a82d105821da403c8163097238d40b78dad097a4e1c6cf42af9dba3ad474287dd04c628c42bd857700060f242538369088e0d7403c807500820abc058813505a2184c30d931f057e02ac215802106b200cc0b187691c4612e425e81211bfd0d6609a85771bda377c6e0840126821dcc3bc921d0ece201c27d8503006a274c22584bb0e0a0d62223c041016204d475a8e851b7637bc019876886d33ad474280b11c220afca8840039d6a3b7474280b1148e3b7475a8e850fba098c1578a3100060104058813505a20da422382c11b7a01744038165089a129c6f6444d9d0a129c1ff8def1bbe113420086711b82379c06d929a888f3ad474284a707da37bc6f68401057e37021b4cedd1d6a3a143ee8263055e28c402080b1026a00cc02e8807290236f41f68769245e36ec381844d0cda170c68142c1806600d40188da51b39010673a82c11c0d000e05881351d6a3a1401f8577102636a46dd8447100a201c90e85030082000c2538ded0066058c02e8e230086381c9108dca80071f649f9800306d216fc50d852f137136ee25c80b11d6a3a1475c84bd1c1204f49c38e2502c6129c6f74da99d6a3a140588a4781823844a8880852aed204e09a84fb101a1f9440980d301a23ae4741836d03e639da409c4fb102648aca2c8eb894633ad476e8e85016215dc2bc857b23060e6c8ab83ff06ba12e425383c907da291ca888a30948f3b7475a85770af60e6c1ae83ed094e3a1405885492a0652046d74a31826a48ac390cdaf02de37ba157c0b1026a3ad476e8e850aee15e42bd8ec92a12034c15791830736455c1ff835d09720f2491542af81623ad476e82af298636ea157cebf009202c475a8edd1d0a3b240699509026a1f742538df900660aba131ceb51dba3a143ee80b10aee15ec9448e5d1ba2098c7698ec91b76542406984a707da37e41ae803307363afc02482af8ed237dc9c181631c61098e75a8edd1cba374405892891d0a1f742bb857b094e098c74b8e951b5237a42a480d307da00cc1ae839b1d2601243b484bd1c0a058c9c18e1c84c73ad476e8e85094e0abc72e8dd10d661aac39080b125121f741318edd1d6a129c74280b114623b146f88db101a64c7c73581632a4928c676e8eb5094e3a1405881890e0e28c42a495031b5e4c7ca804a319dba3ad42538e85016239ac62280d31c2214bc15f8dae855f1acc35587210c2615dc30585790066378c6f882af0e0e1a246f942639d6a3b7472e8dd10d661aac3908e850c2615dc30585790086098c3838a31148e1a1487342639b62098c6e74e6b9dba02c475a805d102e57246f88db102c64c7c7134e5d9cd607b40f781e91cfe41ac72e4e6b9d3607ac0f38e8920d639aa6e8cedd1ba202c475a94c382de129c6fc4dd19dba02c475a8dd102de129c6f44dd1a98602c435986ab0e424a2475a8edd1d0a1f74a408dd1094e37c26e8c0b1019600c475a85770af61c1c6228dd1094e48bc0248deca98702c475a8edd1d0a38a40b79502a90305bc0584e299d6a129c76e4df39486439c5164da59b4a542c6d4489787fe151244ace2902c637ca020c0410aee225c2df85c5112a017244bc0410aee15e451288970b9201728d9c04d2365514e36994faa4570e54223922b09f551062bb857917e217b4381866d10dd4d060c09554a0e305fc8384e0b826a049c70552c3897a1da273ac049008e39d2944c135246b04cc74b518783b6473c4664e1181a6549a6f1c033006a378a6fbced31c223afa681c5770af2340c68285c719f1312e2bc8c4b1bee439c2e38c54a0e303cc740506b894e0aba131c3ed057d02c605882631ca9412e100917884c73ad482582630d661afc6eb80d91dc64e940ce8423027613a429f504b9dba155c7714f71a0d63b9a131c2631b1f15949a042638932128413186130c36182c2bc83f91da2156c2829157084e363a768c0df264937de2bc94f91895359e6b38c449ba30e6c6e84d8fa7aa375a420ce1b13dd1f0e2ae92888f571eac3bb45878aee15e4341923484c71afc2bb857b0d56161c1ae40b19d6a056c0588e171bee392c3e18e470192010c2bb857b0932129c1f68e491b1e37841ae90710262394c019816b00ea39040578211047608dc71e904b1082098a6fbcda311e2129c72540b182b63ad46fb8edd094e02c275dd4ed0f9a37ae773906b1d9502c675a80b11dba3b4475d83231bd605ac0b48daa9bd736740b68dea9da33a1401f86130c361afc360857900a2460c8ab926f085a129c26f81069d773ad476e80b10aee15ec75d835d0a5e186c75a8e850c2610ac24c86b30d7e3b44ae884e29da314f47164ebb80ea01e4aa18e2c9d57079c3b44e878d9e4bc26fbc0b11d6a184c30d85770af215ec06f87c31bee) (ReplayFast.packedGroup 6 0x1b64a5d896a9093212443a91e32be6227c43a91e32be6452c9b188aa91234d8c4c0484990ea452c4969363130d087610e884912ce1b4449a8925252e21d48a593631331212610e88f30f9a1b2437589350cc62494399d19f252d1c963618724843b274c399844713b6249431b821d1122239c424899091232d1c43b48498ae6198c31b872b040a369c526887d128a48a43d88849061e06cc88d83cb044108764928637005e224448d88db125e247c4e1830f225e06cc103827710fa21ec91487b10f7a209488d936f043a5d2c9648293068e07bc0978c7123091cce2238643124a18dc4a789db0e663c6443b4733807200f439982ff0f951cce4ed894f0cc6190c49286370e664b9437586f31bba1c9c4fa4ddd807600fc4f6d533133d276e36786d11bb9253e4a78924938700ec01f86eb0de624dca998928929f246c36886430c6e00e401e826b1e32247c123827704065a5a492c447138624944a589d3137618c4491957f12f1249649285f50c6237744e9892f0ea6221c89293631321249601c803f2cae24944a791c312ad249636889db25fe24924edc039007e595c01d86eb0de61bc44ed9533002e01bc1bd89ed1baf199c98449c3888e270c4b3803d226228a43188dd69477082451d49db807200fc4e3965713b5377e36486d112d537764e9895e924b00e401f93990e9a248c33096571249375e49a957f133137468ce94309b9f222c41a96dc9b9b1b9c175871c9b97244424889009b8f00f401f86470b35371632a86749b8318fcb9047a9807a00fc3d44dbb8d9e4cea438c03b007a21c26dbd46324e936be2dd87549b5b14c44ca41cf839e20626d4c6cf252d369e8978737061225126d2c03b007e120c28284b29b3f1954b9447a78dd600ec01f84af0bda13bc4d987a70e1126fe01d8039005e005c01e803f00da01bc898852f095e0fd492385ed0866156422885f314520dec7a3974522063f5c87190ed025a032c2e5953093631b2c01d803f095e14c44db89c926da18c439a89b3238621f424189b1242a12ccb8585390d4e26fcba784e29b3717cc23c8d7b807200fc7a490e5079a43da681c3790bdd32a634d91a4948f597c43a4a318ce6597c42b49dba502298401e9131145e276c31891c31415274e01e803f0dc6233631e859a90e30c5c89448138ae6488a203d2050c0a101a403c63725711ffe0c28fe68fdf1a9c35a84b48fdb1b0c25947dda97e149a3ecc30d02a61eea3d4c6d726151e9677d8fa502ca3e623cdc1331f7d1de64c8849113491d9e36494868eaf15cc42587ad24d51c864fa88f312a117b601d803f0a0a12ba248c6dd2ded111e13c82db0f350e6e37382792cd10da60fa83a10b5e17b21acc39b2dc10b06018804329ed0986338839704c10656039807729e202a2041c49109461b1202ac22925f5014e2e386550c621bac8d2888b2b3a4a2c914947a801f384c00183450d7e1aac007805300aa158c0414055801e0304992805500a60654aed83e90ecd074e00d8114832b003c0ca80c1264906563b3937500a601541f4853681071594256405380a6020c059c3690005020e029800f0182000c1a286bf0d5612cc02cc14900af15840ce4053801e0154029860b0c36000c1a280c100ae008405583f3028214bc0ce405782821b042bb857d0d56016408a805727660cbc1564053801e015402980590662015ea8d8dc701923a0a029d50b001e0154060861d00420cb41988870801f015416080c106b20b040ca8e1701e6003c160805500420934725400f8582385c02a8039018215dc2be80591b8a031c0418e3d27660abc71c81f3001e0144654839d088e1c12007c0030582391419b8e5300a6015c01b8e3b1cf6067c00787570fde1e94aa880b303a5065602a82c100060d142bb85790afa1c847238779223a016402780511b8a031c71e93b3055e065473d8a248ef3000c16080550e42391cae280f706d30d1435583688e430b0406080c9258a37121acce47019254846e24059807215f42bd925880ab36f41ac872100aa03341608e3d0182161c281405583e613543bc82af0e421c1465482c100aa016402b80030f520cc47248e3b1cf6391419b84bd06d6561c3f6800b2a751ea626a82c106623802382c6b30d7e1c1427447799b7a033406782c11c8e1134741472186b2030499282c11ca90d666de82c106b21c842b285591c9d1c860678eca86b336f406786b30d7e1c8427484e70a720d6476547219b7a0b0400183450d7e1aac39087790fba1f643d48e008fbb39242b18ece8fb3151c06682c100aa016400187d91c7a391415781f3066e12f473d94b706d51f6600183450d7e1aac3d4c56309591de66de80cf0582391c3b385571d8d1d9e0018345232d1c866de80c3019e15e42bd8ca9070637342118ec68e0b0e74a77458782820672281ce59000512ee0a09542889b0cc426a42c18582032c0628d9b2a22573c6db42c1818a0b046eb444783fa13521b4c6bf09690d662bc857b2aa50b0604280c101750abe1d58586853f0cdc1b342638f52045a001ceb50006126476e40b1871247ea020c38d23f5000e0588eb50aee15ec76e8e8500060e9c1ae84a707920fb413181ff0e42510402042639d6a000c1d38edd1d0a15dc2bc82631af61ffa131ceb51dba3a1400183a70d661aaca0040038006098c14f82bb0aee))) (q (q (ReplayFast.packedGroup 6 0xa36034806d04e6124401d8039007a28a4480895f04ba42147de8f29051a0a24850909f065a05bc82c428d807600e410c828d1df1005e036801100de004c24887030be61bac2238623002e00ec01e85970796096412e87211b96239c47086cb0b8e094c9978285050e3eda2cbc6eb0022188c4cc81cf12cd0f2e00984910dd6111c311801728661de44af81cf8606094a009c447002e25bc0e78013002201a401e806d079609cc84243cb802e0f2c53081cf0022295c3118663007200f401f9433297628d44458649106a165c2dd86750cf218b421989c9134a0fdc3d396248797004c01d803d0d720f2c7dc46b98c46004400b8a57134a166642e9209111e485a1e5c28707370b8c1cd41cf802e004452b8623007600fc12c825d1222588c17f86b88027005c0088a570c4600ec01f801304b21c9200ac1692045004e00b8013002e188c00a82091349005600b801114ae073c00a89110f5228d4314803b007e0f2c2cc88571b8a16047e6828d0512430c19590b68b33188c331801705c626943a7828507350f2e00b801114ae073c00a89110f5228d431486230cc600ec01e803f1f7a3e141468675134a1d3c42b4015839e005c0088a570c46198c3958069007200fc0368211040a18bc0d98273146a428c7948e8b0dae00546e3885913920f2c88741cf802e004452b86230cc600ec01e803f14c21bac3ab8fbd0b32073c488844712de1b3414481b310b628d42dd95d8839f005c0e78a608eaf005c0088a570eae50cc51a475780d2004403682730dd6005c52b8623007a00fc32486e50b36165c4b786c70b7626941298285265d1c9612e89112c460c5417f896f0d7326943d3825314c21bcca9989f88b33005c0088a570c5e24440e7c8492c45005601e803f2c9a166431395f88027111c4b74011802e1c94008844712de21dc0d9875680230054392803b00725c240e786b9042a3cd477f801105120c7c79640118072004c0088945114a055c0a78f128d731c9400a81cf007a422419186b890ef00e401e8f2700763ee4009801102d2057c80a41cf807200f410b40158e4a005418681ce873700ec01e9087051a3f020e7c01505fe0e6c4a28015060e1c9200ac017002a073c3abc9d31469094e13b92ee839f005c00a844712de1c9401e81b3039e0c8484241cf807a422200ac6230cc61c9410284470922005c00a895f0ef2513413b87d125de462437586f104a628bc0e78a22802b1cac31186630e4a08142238039007a00fc31a801511221a040d987571e4e0f2c84546818c460814331894510ee087a00ac01500221c94108872b0c46198c10284470c7e083c3988681128a450c4ab46818c6a00e401e803f03661d5c8428e6d07621a041fb48918c460814331894b12f249ac43bc74f0f591c9600b8725291e00e401e87cb12211c9e31f86d5223d1c9600b87251222190c43b872714c121de00b8849934a1e9e37582ff0c46005c9778277062a25ba392c3192e1218fc17f86230cc62384473820904ee217497787d10dd61bc48c4890b24822412311c623002e24ec18b839b0c47188c49a80171276523c48d801712761244497872511b606cc01c803d1e4e4a0404f89228e4b005c18c893a8c47246c00b893b092224bc39586550c52188c0d988db0e4a0c64326892d092224bc2b9946d2a3a248c1018607123d1c96181891e8e430c64b114623925a004c008803d123e057c0a99014843b1b549bb4017843a00ec01f80170c4621d488587212d0a26cca9994bb138d1c8639086cf043a18ac39287a7130e0c2c43b47a78c4621d4885821d2d0a478c01d803f23c252ec4f689808e4b188c43a910b043a270c8d24721807a44c4311887523c6280caf988b88c47005c10e862b0caa00f4a1892fd0da2188c44588350e4244c4a1b89908e4300f401f89231376252caec86e50b7659e44764623843a17b6bb29430802f005c10e862b0cda01a401c803d007e01bc1e484790bda10fc390908d1e76188c43e9329252e36a439d8ddf145e0864372890a8c4701a40378017043a19b41e484790bda10fc390803f21ba00f484686550c4618ac41a86730b761604aec94bb145d1c862f6821d0caa188cb42803b007e54cc49488f312a21b44a18887522962242311c43f0c5600f401f888b110e20d43ae86730cee36a439d85bb04b20bfcaec9623125e097448045ed802e087432a803b007e17b45cb953313ce5ca44ff45ed843a00be3648a472861005e10e866d007600e40178017007a00fc036806f0e4217b46d28623095e2654392913107ea17cc21984510ab25d141bd910321263d1c7eb90e3025a43b40f480cb2a611c9601d803f0c4612bc2778721132a087432a803d138e1b243d3973d0b7657644dd46238e42087431586550a5e26dc8e3815312f117b639086d90dc617b4297849b138e26c44dd45ed8db21b9c3638721043a00ec01c803d007e12bc2f684ef0e4a5d8c17f8849138e25ac311912f2946242a424c6e30db25cf44df89ba8e4b087443a910b2976087432a91b113e91c8610e87210e4a1b1ca1847258e42087431586550e4a5ca4a1886c90d9e282c50187a911f20c4c39d47259b4a00ec01f92970e761b2436882ff13ea254439296688e43212444f8da511561c8410e86552e52111c4ab48ab90ea442ca5d821c913f21d4885821d0dce) (ReplayFast.packedGroup 6 0x1a8c17d474f8d2e1a54018803302a605ec98d879087af1d3c34a8031006e22f44de83b507ae24c63f891e30a4922f636383d31496192ca368535117a2884369831712c522f6018803700660d6c8988f371f9608ec15396030046009cb8b915c8e9f0f4c5258031006a00dc019874f02f61e5491487f50b164e5451089bd28da14d41ad91311e6e3f2c81d82a722d201c493c474f82a222f21e9c3d312060c4c31c8031006a2afc10382210f5a1ec48a5887d0e9e054c50248318da209dc97a43d392f2275445e83d3148629447ed8887237a57cc50243d3926225cc1e986310fbe28821e9c26b12f227540188037133620c43f8899914421774a2483d30d19266e885936114a1261e01880372c350f4e21983d3137925e601880371322261c4de863712f228124c3c99b120618e44c88987147a00c401a80372d6249342dd825904361ebc3d887e310fa162439b8a210d925124521499b930e5a0c51e4999806a00dc4cac6cf0b1526461858abe930f19b44b9cabf140a28f4315830b12e64824440873a92e725cc4984981807208824bcc3b50e7646bc1eb4973a21a22f2008c011236525be008899a82c300440b0496b80224bca4b3c0112e551a3e008868e92bf0044913495780225c1a4a8c01126910d460088350929f00449eb4461802211824a5c0112b7512ae00884aa928b0044a4c493f80224e8249dc01124e5202e008880a926f004493749358022481a497c01124310f0e00883c2925b00448dd44eb802213aa494c01122c100b6008802c80fb004403e492580224542491c12b2585247e331968692373cd410a9088922f04a408b491189064602109c635042502c602480b08e9f18e43a747d98da61f6200bc207002d077601a81dc921718a4b1449078c6a514a202c4370809241609d819c920304ecaa148f98c2e5d7a13fc57d04fd102632e84088b471b242d147bb86021eea14fc387053d11fe06295c0877311fc1dc44898912316a245c281091523ce373946e855b1b9c15642b38dce0aca3abc4830ead23b637393da91cf1b9c96348e18e5e58721e3c72b078d1eee36987ba91b71b44af248b98de6361a455c12b2789229601b9530891f1ab4247489f83d61e722c7c6e70b1d224611995c68163034c058487786164a1a438c01106b6121c27591bb014a0fea42dc64b22d9215e0a783d890933ff40c28f8a8f9752ec840882e8f53120c28486068f4f1824307842a8ef31a9c35684e88eaf014402685090df213a23a7c20706125d72212d6b1249a114c32083bd0cd215ec2bc80032afa0d142159657293e548220fc0112d6249340ff84530cd20ef482784272b66036c1d091610d561afc3598bf10a26495427342b9858e1b12158c425083e189209ec6e70561040609e8101057102e613c80b886cf0044ab840b98e024de2004c7750fd202e400483668e4b0cdc1c3834c8e43120c37c923e8d731c042a084e28d0301d403985f08cf3004435a871b2b56080497b46238dd61bc46a746078db212c22f9c03300623bd22dac6ef09e651f2202c3b30cae1012206c6f90db210322ccc301040e09dc0d986d30c6a21f443d88750f621ef48a58221052605a417d45979f9205bc79a449187220d22223c12b025242ea1e5c12b02310e6e21f843718f507f636a85bb0b7a1c6c37b8abe80df1f4c90491c9110214ac2fc873a80db1934035c2430492068c0e44069802201f40fe81ff0e3900fe31e85dd2ba500f6008804d22a90046223801080731ec443e873a80273c040c18ee88023004449f89ab0412004c537803f060a09dc01c8a5b0c5601a4a174039802200e44e98a38807300f401f8039002226ac10482770026004453786310da60bfc39b806990ea452c17d8153142d00f6008893e807300fc008806b00d201b4037803913a6489201cc039007a1f2c0088917002629bc18791d4807f00444b9403ba1423ca410c90848027004400992811399004e008803f12e600ec5348491147200e401e839b14b6004c48b81b3013e3c9a1cdc3c907361244034806d00de19b42e38d9a807f004401d8a690736124451c806900da01bcb84944b0be611e452d89cd0b8e35ea01dc011007621c44b9403b8022285c94089cd007e00eca9989fb24ea207c3d886d5092228e449f9377122e08140d9830d22450e6e6d6849107360044036806b00d201bc912439b892201b4037839b126e51ac2f983cb2502248a1e5d46b126a171c01c8b4d0a6219347a1809f11b50e6ea35839b002215cc6ca86290cb2282c3969281169a553c4e3864d05fe0ed4a32890a87370044a358a5b0dbe553c9b285c726ee0bfc4b98ff1122d0a36396860684a718fc3454017860e06ccb79944c802709ac390401180260a3410e8017088e25ac4cf83030c46004c146821d002e0c64326951d133e124451780110f9a18a430c82032c460964223896b0cc6094c42e86e90de21f449998a44851b111c00886230796165c146890707361664473439b90ee005c146890b0c46004422383cb0b2e0a141cd428d8c46004422383cb0b2e004c14681b310ed165e4b3825d11c10f2e0088013088e01a40368273007200f41e588e1210a3ca410c8681129614d42da43cb80d200440368273002e00ec01e83cb121642147de828905c6427a1e5c6230022004c223828d00d201b4139803d20f9)) (q (ReplayFast.packedGroup 6 0xc406691fa8f5f0364a9a47898a9e0594b1c4773a5d20dca3a9c73b0e7217d434891f084c70dcc3a8875323924e12130c1ef2e9102de13c82ac800f07b4130400583be1e243b980b7000a001c1314373911a1d4444683730ea51a7636a87ae8ba31bdc2e986d70e390dce446921727020dcc33185ff0d3a1f4c54b886717a10dce2e88373111a1f8a2e8c7b30ba20dcc446938b17c917462e88373111a474c9088bf90f6722349b045d186e622349c885d086e718fc1b994908bd7054c98243738e8a0dcc2a3888d23a6485c3f985eb284e1bdc2bc821d0daa1cc441c87b3062e1d043d785d325c6417489d47af9b5e1eba3d9c7b305c60dca3d9c7f306e6151c44691d3242e17aca1385790dee09ec8a98745043a20e492885bb0f5f30445b0936f196109ee8a9821d0daa1cc4175933924a2123424e827b0d89176e37b85db24911d161b98547111a474c90b87f30bd6509c3a282f722a61bdc10e87312d8a0bac99c925f246e4b04246849d24a24f9413dc2ab04f65d6a3a2c2ff05ef054c44687d305ed17ae44691d30fa61c9c17f85b1157e1fc417bc2f70d461eba2d8c7270c7e1f621b9c7f3111a485c9c891d30fa620e42a387cd0c7e20dcb8486df0a6a1d14b9282ff0ff217ac64785b10f660dca2f5c5eb02a60be23fccbf7157e217462b47f3911a4e443f985d190fe1fe22d8c5d10b611fe63a887530d2217d4331873518011fce446921710fe1fcc41b91db0ea21d4c34885f50cc61cd43fc4837911a4e2a3fccbfd17c248445f247f3911a1d4c446887f0bea496c9bf87508fe3054c55f47e3ad5a1d4a3ecc6f70bae420c19592508f67304c5b185bb26de32ca3d7c7dd05f21a746b447ab82a621da08fc483023d1e5622c86690d0e480c0b08925246d1e4e0f896368e9f1b7c2594431884e0eaca1241d7875611e208fd37323a207d40eb83790dfe19acb1e896b09c65acc08f813f078625bc21840398c6e0c4c01c912287a3027c3fa87b126f60f422a5c54b2ca219ca23fd27502a6577a0e8c47f0f5607422c4c25d23710f5e396970c87a7045401381c4868713ac1a1431b806200d401b80331f6a3bdc1f68fb2851f0f4c18d828f05fe00c40198589062a1d3c1eb894313161e4c969887f0f2e05f40c788a88f2718c4315898f0fbe265a1ebc31b051e162418a874f05fe00d401983d702a6053c3c989550da24bd23c9c27711450f5e018803302f61e543c9879924521ef4440893107ae25749aa87af0d2e1cdc3ef862b12c91d3e17f8031006a00cc4d1896d04ee1f640bd87930f7a0a4c3a78a0e8f5f00c40198cf48b130a3c17f8031006a00cc18e86e70f5e268c48782070b12295431782210f661e5c0bd87d982a6283a2c4c2070eaa00c401a80370b76177451986350b12284411047af8f5e239448a913511351ebe3d78207040a24723d7c639006200d44c043d78da21f62147c2ff006200d4019821d062e51d41478dc12e424b3431388370fe2081c11087af0f661f8c3cb87f702f6054c3f983d713691fce01b895b2236286a1ebc3d710951fc64bb898b132e1fcc4c7428f8daa1cc417f8037000600c401a80330e821fe44c28977128623941da914d0c761ef49ca87f123c620f44bf86f90906497c36282d104ea0a3a3fcc031006e00cc3fc89551292237c0a9863b02f65cec9ca47f984ee00c401a80330ff2231c47b47f9806200d401b80330ff21e4c8a6817b02a626d23fcc20704ee00c401a803700661f8c3de911b05260a3c3a782d113fa26d4500925f224627943d687b30ff21fdc43183d707a227444b9884a8fe71fcca3083d7806200dc1eb4973886617748ee49698c6e25ca498c035006e24263188994920706f443884ac88e7038c23948c782a61d3c9a7484b806200dc4e08a070c764e523f9c6291205162e43691b724f514ce07082728813177442743d391d6162c18d8a2d0812299c4f983d314be4a844e2863712f251cc3f844098b1628b418d83d314be10244ec91e9138a282431b83b508fa24c44b944098a66271494a8a090b76102446345338cba0f4c52f87290aea18dc1d989870fe61fc43fa919b109621f443685bb2df625a499a85331211261e31b898692f328244b9c031006e4e522c5c8eb0b15258e37d912c85e70bcc178880b08c215c247fc30b10ad23ae28b934a8fb300d401983052cf9162e18d83d314be18c44cc87e310f6493c18d83d314be0c2c4ce4533840e26721e9c031006a00dc2c59291145a0f4c4e285332df246b43a4896905fe242488d899d0c6a20ec1038e8c87a7162c5049291145a18cc36f954f26ca4ddc17f83d31211162e2c587d9252228023ecc58b0fb208742ba853128d62d34aa792cd0c4e0bfc4c788ff144e081c329828c8fb356b494889b88b170874ad6858b0c6618d4475458b843a00c401b87d90b1623dc9ca87f30fc651ac9b289628b171f64019954f05fe0c5c1e98955130a51ac13b8973140d0f4e01a8037229a1f8c1e9858b0e9e250a3ecc21d2b5a26d4475954f00660c5c4a487d912ed20de01a803311be23fc47286d304ee20dc1e949738b7a241a4b1c3d312ca240e01a80370b7a162218dc31b14090f5e21f83d087a700d401b86d30b150c6e1eb8abf07a6292c183830312060c6c4b143d7806200cc1eb85fb0bf22afc0a9817b0f22478c8a5852b117b) (q (ReplayFast.packedGroup 6 0x1b5488f862710425c0c14682091671208610e865916711d163ca827b043a20845a18b3b16a20ed413d86d50e8e0874aa78b450e8a47249af47898fea46f43af87889043002c13d882118721e5436a911f2a9e30d421f809f18120c1c43148218f2a056c13d86d5223e189c8a9800b043a553c410883b189210fc43c483b8caa1f7462085eb1815208660896c502a640e23eec37323921d7c3fb87888f2b1e549ae47c5861a06cc7d8900f1e46058c9d3904c8f2b09ec36a92830f8a1e5460d47c58f8a553c13d86d5250605840a98c048f8b1f14aa7827b0daa4a0c0b08c248f8b09ec36a92830016553c0b08509183e1dcc60c47b588fa35223cfd149242d1e56aa781608ee71954b434727843a058459e471588ba115c03e46a5a81243d213dc6d50e8e447c30586fb04f518ce0b68f468bd715cc17c42198432160446f45e58df220821cdc39b26fa329a1cdc39b18da10f463345b194ee05445ac4513a04640fc338904885f30c1c48742f5806e00d40188f24851f054cb434251840e0c040d9910726de241c8a5883b05f61ed40b4822082c308740b08887224a0944a26931114f1094610e8b5302c2222c9148283043a1b5437d82e30eaa16ec9b78c6f034b15dc0d2416184a231e413b816104a20c04147935319c50a3e676815308fa1f720d2d2cd0c8a1b54398871f24a2123424c87152c8606942cd4251851e0584005821d04a209dc180944d22960be4679862f05ea474c67842f585061b5437b866b256a0bd467742f9a89a452c18082770506002c10e86d5242e474c51f86f70cd60bd467d863525690bd637b82f4851f0a3c17c8cd6878f12649ae42f980163344b42935319990a3e0b0800b051e51343e991c905f2485cb888ce685f351343e991c92e2233b217ac5d323450a3e63c82518016485c6394161843a002c5b9921716f1002e9ae946b0f2a16ec2f586a50016399412880c1043a0b8c28e81611c1e1dcc47e400b8c7e1c9c1908dc11262002c12880c10a261a2c30987950e220b8c36a873105f2123428e920f0f3d0946393832306421e5438885eb0afe0874b84945f0bca16c431f8dc112620b8c00586a50e5e1c0c14782ff0daa1cc43198251040e0be492f848d07021bd41e387d105ea09d436286130006221473a966d068e34cc5f98d1e8deb30a46138153076a57821e3c6350ae60ecc1e3963118b10be612886a5040e24c4b8485b1183a0be4904888f23a6309217cd70912621c9c35282ff05f2053c55042518f2a16ec10e85b12e1224c4171800b167a2cfc5a4946b24be2d141288b408c671e542f5821d0b7616c449882e300161a9473287c5107e497c37a87d10fa6472442e863311de57ac5bd48ef876623bcb888b8a91df1cbc436963104122cc242ecb6916e221b45b547c5a24a1bd639382ff0d4a21743ca85bb0bd6399410e93ab1665144e2af970080170b8c36a87550c7e11646e085bb0bce250c22f855f0a26002c37a87110f8a09d428e8c5102c11f162dd85e70a2614743cfc6a50e4e0bfcb84821d02c2238c103925f12b211fc4a946f58b7617ac352821d1cca14740b088fd031e2272289c9310bd61a9410e85131cca23bc28e807c8a2724c435297090b62087459e8c1d129a01f42898c190dea309432d914f1541002e39383230016370424e8fae8ee71a9410e925f0a3a058447a88fb08fa0b660a987728017250c22f85eb0afe0874b84945f0b7618fc39389310cd259b4352870305fe0c8c00582d904ee399492f851d02c223d447d847d02d21f7216cc51d02c2027c471400b9e2e3c5409781e705120b643e2877d0f3e043400580ef17f6508a4a1c63f0e4e19a4190868a926314d46e0491daaca559c0af491582aa402c7ef81831ec117ae3ef821d11be1a9448e85eb0fa6472448a8dc12bd614d4680491d9a9624562d886a5043a237c48a97091a8a30dc4b0944c922b17ac3e991c9122a4a04af58cf8922b25842f5490f840e18ec14647958daa1d522e7c5810726173a352c7df0daa1d543528275043a5c24a2f85bb0e4e3704398935d0642243c3ca8bb5179a51ac9a9848d036614fc73487148f2b1c9c19086a504ea4d7402f86fb0b763704398848d0f2a064438a490fa6ba017c37d821d165e1e545b346a5a6ba1c9c02f87110b760bfcb84821d0daa0c843528cb716ce305c31a81b325024d4c8838ca118f2324c8f192748d4b16c455f85752e121bc43ca8bb5179a4a049a986d317922f0c3528bc68f2b16c455f85752e1218fc10e928126a61e548e9888b24524854487886d16ae31a410283c6921f2d54603936f18f922f689291bd02a64d7c2938605117923de23292aa884b17e434a8524883f107c212969a91bf2d745408b8911be2e823c4c3b50c5a10fc3c485288a3f066c0cc88f702c2147c2b2868e91ef066c0cc894502c211aca4d48e5a95e3dca3a9d1e1239221fc3a948df82a235b49b595f1173e0bfca3695eb16dd231e2a787b70e7522a636284ad068a000a451c27905ba04f2332d3ed27de1824332489b9892317c21f8c3f18a618cc43cc3b5156205448c74877876a10fc0a8818f228e14a2433c72d2331218e325864d1e6a576c864484b924a497a41ec079262520e60fd8201027920de3d3868a8ff318b421f96ea8fe73744b4247f18cb621e23f1d2eb10e91f6613b88128f67) (ReplayFast.packedGroup 6 0x26162f885e903f6593a4aac0d112a92606032894e928b25144aa4961825a25824a2c0d5128925fe7bc9023030a3faa4bcd05902fe3faa4bbc1bf005925ce06780c31f05247e0f7891e8f370e6c3cd495392a631124adc0d312b525be097812d024a3f8a393c72712de033c0648eea92df3c6c0618f688e4f032c06980c51dd91c6e393871a92db40347b781851fd125ae7f08ff91eae4d047fa49658df637324b0c133024e3e4a4aec04b01ae01f24adc0c51f05255682a8f671eed254e2e18d5e929b0eb42914949874e0ce41ac85d306f925160638f6892870f94aab49318b8e16f45d2492381da046a024c045124501060248040923f0e64a8b491b81c611e248ac6412e35244636b913a921f04fc2914907806e4b3a47ac4bd13dd23be19882ad276608cc01195729137182c30d83f6911f506c14f48799e3a05b480348638dce0a743624861a12e077c84f485fac1e02a4323955890bb15541f3883c86db502c1b6483b8f4a05cc42f48138dfa13a23ffc5c71cc91fde0b5816d1de91e9673787a4800b093c00242b989960ae23eec16502c63bfa10ec7dd043a05fc7aa47dda01608747b647d982564eea3dad0f31e8a0f3487047459ef2100485247279e9e10047e7421783ce07ac842403b8076085c48d471b9f823d3c7d091191f29005600a8f288deb0bac896434f869e00b236ac29722cd0f3e31688350fea0f3cb7386728d3b1b9c2bc86ff27c1181e0a380e706cd180e2bb86490c4917ae373966a8a9718e498344b58906141c259448f81ee4e7a23fc12901da0a1c0864431845a068e0d181c4878f1abc36184ac873704c409a81371f450da630a861f08550bde30d8613085502f606c9539084602f2178c9112bed09460d085ab009e0e9c2c89177046a24b4ab1421d83021ffa0fed311224e46c2005c1fd062e4a0400592910a62145c47783c7091e1c8c303832d257615c401494da836f058c7eb41a5876a0bda0c3c153158105867a98ac6801707f4191972303fa0c5c37d86d50eaa14fc10e928105c6069417885bb05fe002c3818161030e0da412885730c063a647338c41181a06dc350871a86d35c8c0fe831705fe002c10e854b176e306460d8151123d0946b9181fd062e08741288b4316a211fc5a04251ae461b543aa85bb26ba13bc37d81fd062e0bfc005863b11361d141288c390fee2ef20c3caa715422aac55287dd15610586b9181fd062e1bec9ae8161093a087417181a505e214fc7d68fd702b614fc0b190291f3e0a2480941618df608740fe831725020b8c36a8755078e069417885bb26ba1474b91800b0e621d0c304860b0c1e558444784b5277211ec36182cf06420c8c1b4853f08623fcc43c81fd02b60584b91853f0daa0c5c17f800b043a218c4308fbb27360e6c0c38bc117762ef442e8bb8873729d45a189151675061e1cd820504ba1bd45558c39189a061c621416183fa0c5c00581610e4e3eec5db825d183d152e6858bdb16f230947f88d0088ff1bcc10e88df0e561b543aa85bb03fa0c5c005847d08fe49d440f881d245220d4a27869d0fb22d2a23fcb4516b623d413b88131039094631d865504a2152c10385eb188234bc13b847e8bd719542f542518c761ed469e825118691ed632a863b0a951d1631d86d50eaa16ec9ae84ef00161d1464a8c9b0caa152e21f854a8e8b18ecb9181fd062e0bfc00583b50e8a302c6538c8b1946027c23e883b2eb11d1636a87550b764d74277972303fa0c5c005821d0e8a10fc34e8db719191d1631d87450f6a3232393c1fd062e1c9a47ed5ab096523d6b098b8687370e6c6a48c0891df1b54298851728b90f1e94081fd062e002c36a83c728ae123c01482e311de14c428b912d09621bdca60811491df4a041e3945720ae087401280ad2e464d7424c84a10a7e218a470cfaf1f42059477f48bd913e5a7c55d489f829e054464a488f8a3a03fc09043c7878e4b320dbc1e7051206da43cd08f217a0a247e948639e82218682181691fa5094613b825090bb18b421f8861289d20fe1de866b08552086413854c87af0f5c40f42f183fa0c5c10e81cd28be0bc4928466f903e208c3fa87b124120f5410f866f11c11e567eb816320f11d1632a854a8e37063c0a794fd2ea10a3645e888723a509ee099889e83fb1b548a9911f00161e543a2828d0e36553c0fe8d3d1a8e10fc186809f10c507f638d8745051a1e540ad827b0016087400b81fd19351e7e24e945a8e370a3410e871b2a9e2e1a38dc21d22a6237c005828d171a1e5436a911f0c4e10fc5c992170f3e222c27788352dba16ec2de871b0dee2e2a3fbc3b50cc608141eb881f11161f168da8524851b454c3e287f7196e208414647f7851a1d143ca8017051a1d143e2815b04f6002c10e81fd19891f1614688210e8a1e540ad827b0daa447c313915300160874aa787c51962328c04f8373087e1fdcb1c47c5861a07f465383730f2e442456041fd861a06cc8a981fd21ae517c84441fd8daa447c304915325061d1c2dd81fd0b7a127455f87c50dee45dc2d9483b836648a43fa87b126de0f54338821a90431d143ca86d525060874180809f02a657fa146c795076a1d14146882105ef054c181960105ed20861468795043a002c5b0935d09de553c5ad843f0f3d0a3610e8b67001608745d6821d22a6237c2b9879504f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b41ee83ad010a1dc408c84990906126c2848537168a1c6cb824119810a126c33683dd0ee214d415c87dd02322156a0f81828fbb4f9c89882db04760c7208cc66d07ba1424042849b09321f741d68771280a507c08c843b86f220fa08cc66d07ba1424042849b09321f743b8941f075a501437e82b90906127408c9371226213142a08ee50d8904669868945073e12e40ed81fb03ea0c6c5038b3908761d6c08c84cd036d1f762f4864714a91dc6042849d11c11c6e398874106320c5cb3386c4823329143b8878512d6046442a80f31f4106de0db90468b6f0cdc1c3836a8b4b28bc7de44c583f608ec4e940058e36058c7f08f65000a4062009c163002506067288e2f0302374a1eecb730a1649fc042849b0a122dcc1d4866d280a0f744fd846f01ba4dcc2db87dd02b619b415c84c5136216923eec085093a261c51a907a8b6f1264951853687bb056c042849b07ba0ae626884d71dca0ae21eec66d16e60ea404285090866501424e92950a6a12641ee87dd097216dc2a0821c8fbb0bfc27793731302056c50843dda52a0f2433684b9167e10549b98a3507b916de3ee85b71e052dce042849d17123b445b94b89810a12745008a0502b628a25b9c15b13b528a60b4851292db5b9459448c190aa00243c545f3865a1c721eec9d50cda2cfc1ff83dc8b6f17cc0228f211f5e41ec82c9069024a21540f680cd0b6d169652d8b7312d90fae46b85a51181021676e815b0cda14240428a29264a1a0437e8a291da20fac5214a29a1fe056c26783eb13c9246e71b8e571c2a4f1c6ed43eb9dbe2702042cb891da2021426890fe810b0fac59783eb1712120c28385090cda038ca01891b010a4dcc94a815b043a28a21f5cb890a0e27cc33680e32806246c1f583bd082e3b7c2764b898a162e1c93f89f2970f056c52b4b7388322cfa5b8c0fd273d2dbe3bd8b698f0a248a5aed3c71f1d26064d885508f3709e44c0412d825a1e6a2c4c62f0b112d5631596ec96a30494a0c42f785ee2cf2491c12512452d260a09302887319a421c4b4782565c3a598c033261d001e06a800680a71b3402941b583ce06d2113c653044d27b67a382152125267e6fa899f1c9913b6aac89ec87bb41b4aa39068810b0afc04283dd2806106c20a8b3109d92d169408319015d2d0e0738476967f03747fb4b3d8c36184c2164b39a0b23dbc0638a2c96671b6438e4b318d661ac44f6c9ed01512cbe87a93f7215d2c7e3719428930326049704ae3847645740e3c073038d267e0b18e2a838307044cf494b95c6252c7d581671f39252e571817112952b8e7e2906502c640d2546d0431fa6058c83a4a819e82410c0b2907494df3aa40b38e2a94d30ef43d383f2834f013c0d3834e917f00cc45f4a67956229d45578a9f0a962a32530cf63049e405a52dd079208e05fc7ff4a57a0ee3d140b2904494ab0eb4b0285e894a30bac1994a178806285a526c9d920b1282635782ce940f281c504459b837a166a525ccab0606311a523c0c901aa3de2498c93111bd285e5748ae70b062b8a2cbc59720cd1f763ee8a171f41004e0b78012948b04b40938f94843b08748234a43a08a3f540b48f44947f5d5c8334a3d8346189251cc3592ac610aa51ac9b11e9205bc7ec4a33818a032c7784a2f82de3ca2516d0591ede3fa400290529453261c8804a2782c605c481c49ed8c9e08bc31249db93aa144c4ed816313d9286e10b886091c3238450d91ea9447193c387849907ed28860b4816b1e69268e35994171345286e4708163142f05bc7894a119fb241ec0b19048941740047f586711ff1255630496d2928b25544a24a09a152426c85c8ff91f06272606389c8940f3e0c81f81851ff121264249044937f41dc8698167208926f64df89bd20c901a607080689383128c4e04a059e523d243388f3a9407019c031852294033ef47ec86711fa127fe05582412ab127f611592e093e743cc8568671220108de11b960e830725b44f98f6503063f824fdc3a908f127e633685790aee41bc6f549f583f64b824f9c18102fe3d5a4f6cfbd0ce23f624bcc9792045279e8398fd102c640fa3fbc7f720ed27967ea907702c641124edc51313aa058c7e849d99f7a058c81149d5a2be41620d4c1a9069d274e14c92e093a30ef494f49cd9e8605b486849c9825200124e2d131138a4a7a4dfc9bf1e62059481a49bf82ce26fa4e3c15b0f492716a5488f892a7182c30d83f2869f24b41a78342929705ac804483b929645d221dc43b08862b823fbd2571f3a059477e47a590761e943fb8f071f2d15464cd89530c56154439d48f191e2368c6d98d9d02c636824d8c9b1130d27064e0808293871924b0249c1853626924dfc1731e1d26f678f816d20110bdea7082f69377090c4dc89b68497182c30e824a9373182c30e8248936f051407d93dd010526d6acb80aa93673f0c0b1903092df183c99349618c1259ca1cfc96112dd08f61cf8380845708ac11e49b1831e254a4d5c3a506b926960a292b093470fbc3f7470f8c9e0fe2386c70d0d221c3a4cfc6e3282908fe11f959086870d0c016499daaf655e20e8c19f049e07424cdcd812c2a35e24ccc6d12ec5265e9e481f704624b84362499580f607324c7c3ad23f125be4b78f9102523e8a4c3c987162e170c589498b873e49f24c3c5c7163d0ad6a5494b10569) (ReplayFast.packedGroup 6 0x55ba4d9cc6d176e30ba4d8c22f048218921bac9b106ea10a21cdc6a70d5a139a1c9c045168d04ce0998d5f21de0e4c86c43979a8a26ca099c395072d04b6096839b02650c365a7830d1675352e8318d4b206504ce82d812f02663ea21cbc38f072e437a6afc3910732436a280c1ed0a0124462e98910808701140218f50936726cc8304d4daa3e39026a5c1651e5d35166a2816702e23e6a6a2d00502d63e9a6a0c20b282d34f6a56849d09cd34ce1ca8768985f31b46174cf998be30f260fd53323061c825a0d0371f8e05a4799405581c20154a0b4827904e40e2035c64f00d528f6a2f81fb0c8e28f2414c1412ac1209e5108fc88c6b06cc31a82208eef14ec86a454f887a153c4148827237a1dda410d2eb104121ae23790f48ecf472c3b3886b0bf251421a0c5bb16a908f611e8340946b1b7c51a47e3968211f43f14b3b86162cea60ac6df2e492ed63c494ba97132e24188830b17692d0660f91f090e72d044394b4f861a2d3c60a430d861a0c0c1888b648f13222c443878911191b5e67c8b9286af1b5c2f183569a5f193c0eb8248900310044004d1f815a5c640574cfb8046313259cc6692956413c59c4cf9813e33b21bfc02b06fd1cb604f963a86830d041c1469f840a0edc3968cf90d361a7c888967099f30edc396922d2cba207c34c915a96830c441898b4090cf1a4c4334c4188ca19041fc4c33a75a4e5c9c48b7492071b6428b852f22620d6c4814b83a72e4cb461d487398660c345c1466f8da230ea317d1e3229621ca295c62f040e054c62083b5013e19ba17cc3b505f20c1c2954c67876e0ed46334cf582a60ed4af4852b8d2614aa679d0671e6a059481c4ccd8dce3332678cf4521a605d47ea499b933635f25a7c303060e2d3a677c6b5096533463648708999b0bb438f4cab8dd61bcc6474ca3a95a2382300c6c90dde09dc300932c8d431bac0e7452b8d3e1a64350852a992b44c497381bd10e1322e7ed8c7da33a4e5a63dc6eb273131c618587dc8deb1bdc37a460190ea478c43d87290c0121c632788708c0311f43004039840e00e2636c3110616301a62fc31118b70c2c604474fa5020d743a74c5982a6277c2fc8528989b191c62649df8e6e21d48f181530a52149c30286a313bd315e088810698a7193c11f83f68e5f1adc38f452b8e5e14aa23ac47523a531463688806989b0d6c37196029003032440093bc988f171c9b7472f8e5e5bf2621c1531a81310623e96128f731acc3dc4c3f821205ea1f9c6f70dae51521f7c0af01522f84a0b83ef0c82022c1f94c37a596222261ac6c9257e4e5a4c5c1451315225644a8e4a9853544c7204a2d9f92419c0b19038800b00145164c27a4c2416260fc5f50e752eee2c9950e8f2b1e5482343d9a732449c1ec4a059776434a4eac49d21a5144e28989d502ca281260ec6eb2281303635b871c94531ab435a871c87870f0c1a149ff9a86054c65644ed89da27fc05744ed87e213b2500ca0114522812605c021062a0452600c0c327752fee0f081eb212928ce51980c31edd22a65828ab9060a2a9244dc003068a226a242c48523b11ee635586c10d7e22a223bc07900e211da352c6a520f1097e3dc825e8bc317842ef807c94131bec5cb47178df6282438f41d79dca505a074c0e90d06075a389c7170e261b125fcc4eb262a00b25fbc889104a222c91485c711ce1b0cb654b9982a640d25adcb9906260c2c5ad4b9997320c1c6554a4b94960c2c1888c0a8b3719242cd41bb85b606ec05b4bf3861628ea3e0c2930f821cda5f2c6d104ee277a19ec33d29b52f860718be12bb509ce0ff827297c34bec9f54bc1a1f23ff425e90ea977f12f44604bbd8d6a12b25ddd07702e23f525dcd6c516c20c346084bb7860632125d2cdcf242d2e8607193d8973f01d4b82430f96c20c3c6084b978dce4f8248fc137123d0b8699c86b71a990b7e17082df00f92cee1898b3a97171b249a34b89977e2f525b9cc95191631b46cf8ca685df18dcace42ed85de0bb22e7c1e90b9d2d76105802c868f0d1c9e64b458c1e185c3454b39a95602b4aed808b085929567eb8f4702de41e21fec2b907fa587a498d0471e8e05a47eb434f814a0d3a234c0a708d224c2522ccf7013e2e6a51ac63f0e85094e3348252945f07b40f281df20fd2896309860b279e1a1250bd44d224e4e42508c18308321502503cffb1f12410a1d4c3ad07521a224e9c41b27f924c6320893091e3006c00c815911e126c602580510851099e133826d00f91ede0c787b70a99109639d84250e711ede3db932c9303469c8e9496b8c825982498c3fd0d150bb6176807c8fbb46fc8e087388eef442c89b4771a74e3d1238dce1b144917ce29b8a568aa33e2c7fe9045278e41da1bac3750059135e4c3811889a7141c2859564836f06dc906449b8c5647ca08cd00120f62d7482440858642046426993750cda126c6f583a9010a50142bb85790afa002c18b81cb1dce4af449844d3810a0464359849b1bd60ea424e866d280a3dc42bb85790d560bfc2778ee71b7a134c2a885f31ca9134e0b78dfa893719b4042811909321aac30585790a12295208cc32302310f763e48776802b00547de411982b6046215cc60d0c3e0fda08cc66d07ba0eb40428771280a1424277849b0932046415f82b9099e134c26b86fd085208744c28a168573)) (q (ReplayFast.packedGroup 6 0x122ca3c853f0a8214dc08c80a5009a0b1c26f82c9035103e603583210652056c07c81d887df352c43c817302ce3c3207cd4ad00d60ca4021815b01c203e405494ab1a8a008c27e8541023214fa07cc06b06420ca402182330472507ca56815b0a8214fca3c8118808701ac0ad804301f20a3619483210f4903e6021806b02b609c413580af0c824bec05480f904de0ca4190894b24761a1414683ef0d521aec29f84d329250a366e18502808701ac190804280ef36a429b404380d609c42c3826b01f2094ca5680a9015e52ac6a280230042190418e830d09fa0454021807902460514759866d2ab2000c0078d8b1cbe1ee45128e851d5e398ca7685ce80d701ac18f806b064e01dc129c15b03b3365467940f98cd21502035c06b00ee094c07c828d03b20c8c03b80f9041507660ad833301ce07645cf9153128907665008bb9104d03e6129807100d6108418e811501f2121c01394ad0a8214fc2678dad00e60764227c701059d1086146825300e2045407c806b00ee0ccc07380d90842150429f8da10e6251e436f860b22ca1e9a210c0e700e201cc1e9913125022e7c18690a102b6435c01d90c9207219c4b5b85b0851b094c035828d063a18fc9018540851b094c19980e70d1a2d1406c807300ea150429f92032dbe18f46814253851a01ac03b85410a7e108499091df120a4c94129844f08f20c8c0ad8daf0be228043e68bb92cdd113e03b806b2502113a129c07700d60a342a08421264a113c482853f04a6104424195a8889f056c18e894488430a3403b820a851b161c03b815b14ae01dc03585870666113c6d2853f295a120c2a0831d099e36b439882ff02b61d0425384a90aa20a34289883d0e0a1c04958428d8a7e15046d6842102b61f3414694ed17ea060a2a8c5e9130a596ca5284d780f20f4a146d427164e2b041468b00889f14fca5684830a8201ac2c38333063a133c5f0825288571a9c677420b82b62382099c4eb1af101ae03b820b02b604cc0358537148509261219695049101ae099854100ee056c327806b00e61154470965506463702105c31900da0726990833280d704cc29f807702b62384992819d00c60c8c47093210c9e0924035820d041624ec6bc41338a7e150403b815b03920c64099831b0a6e0c8c52b431b8c9e1154b1081d1894e5952099c0770a8214fc0e4831902b6161c2f985870a7e120ca5684b90a820ffc0ad864f2d06295c24e8dad094e12a4b2a841922c6113c50884e913861ba426b813283930ccc4b0824312de4c840a0819d24fe045406c842b004e13740e4899d0c921884124419582a62c0a096c0df2d1d01de0ad85410a7e01dc9908b4901be5a3c9928905025a4e9cab992fb004607140ca83230c961cc41de92830d561ab42108624832b52ac18e830d1efa40e47f7924b030a299a096c0771b4e01dc191807701be06740318905264a2d2429f854102b635a429b83ed0906140c052848919fe10846d986a91a8101de2a08077032a0c740968d452956056c6d2950f015e02b4aed80250046008404489e500e6071403a831d0e6214fc2a0815b0e7e1d04241893f0d0216544ed874f0f9a509c26886ed0267060c390412d84a64934aed4077832a15040ad831904760904117807703a20c7ca0f8d81042e29344f2853707d2279c06a913106360f241f6854107fe14fc9868119087613442f4812d13b604cc40841d1a49a2eec6e38537004600844cf889512a101de0ca853f0a8201dc0e844d78bd2135a0e8c3190a7e52b411d854102b6507c08cc4b907fe15440c184b907fe14dc1f4843b226217a408c898713361f345938b150c622e2a03bc483295a090433496991b8e1a2c010808b0822045403b850b1ed613a435889b0832b14fc2a0815b066606548a9913f1a8a252c91d825303a20aec8e841d18bd2276c5dc8a2c832b0ccc2a0815b1b960c3451694ab2576050c68f8195004e008485083d3249a313405482bb173e42648338f7d2072422451781d09b970ccc29f854102b6372c4a5853707d2120cb418a2d18ba276c6e6941f087537369fa8d790bd1372ea0f83332576008400d853f090652b42a0815b137e14dc24e83e1049a029c210842b06de0b7a6e3d263249a02aa300c6010f9937061ad806a933b03e401395190486125c154899c8c032bcc3008b249b6f1c1c3e64db389d600b4a4986af020d18065558ac10c022c026d7c4831b5b0de44094da9acae129cb2c4be1882256a254bc41717c11c865938a971556073c5604421884256a201ec5e5081a1c841d0803c9b4f4a0436f9377274d3696940831c9b4314dc18690d29b3b0c34516406da2a601b26cdd5a1255e57f26cacd952d5e40326cac16702e63c4a6c3c68d0d160e84333837c9b0340ac82f4d7dab8a271a625d681254a312a513ca2702d640326bdc1671f4135e61ad86e3096535b623b81149ad33f54822816b21a509765c7825d17d5133e39884a3093a46ac2674d5f9bfa38dc0b18e56873f0e7c72b4945861a209a495c611125520ae334882b0d150e7e71b81651b7d00164a2839f149a00144f34d45a502347a5d3c0e1174d34f62418d3c98db13a41ac84ac974f0154b0843df8b5e2e9a19dc3df0675133e26789a486d70cdc1c3954506d530be1cd9318976f52b42f24b4fa166409c0b68f2a968f178494a4b3b8e0e) (ReplayFast.packedGroup 6 0x15e42be857b03e655cca558021167a0484271837d23fe01ec9a182b3061a3ac20f9c61301661b042bb857d03e657ec47783312766312a0f9c61d0c16541c4874135801e155c35f86b309ce01fc28181d5028204d20eac52f274d04d60598003068a184c2bb85790af657ec2f4808d126a0ebca0f8b3d0705023630e860b2a1a243a03fc00f00230cb4197890e801f003c0468503002252b40f981d50fe100462b7800f011a04d428189b902b60042007c135011a151c1238503001e0cac0ea80b30d8208649e7807922d20c94156400f81ee187430585790afa092ca85917109a60bdc0078195000600dc23c807f29da2184917407f842215f42bd802d00fe065405985770af217a433684d51caa05cc6de44d580060d147528dab1aee200a195c0b30c2615dc30585790d16243c2f4867e848f04d4046836883e752b416d890e826b023428180dba98a02fe72a8eb102ce38d2046c1950a8e15bc4828503048e41441958135017e023439384d502724e1c25c84df03e6000c01b8ed51cda3aac74e40bf920a140c123832b0ade1354008c61b0c3a004404b80db2e6202fa123c61d0c16243ca8582a1048d24162978904921f02cc30985770c1615e434585e91d75241605986130aee182c2bc82370d1617a46f587cd063e53b2452c13d0639074e03181d28b03000c72f85811d5d218643081ef03c639ca430ce9b03c239e238dc003068a15dc2bc8a530e35086600185771d623b9c6de82191cd91ee60fc84c88cff542c2644247848e0c72264c61d0c16091c00183450aee19fa0f9c1f31ce907e600183450c1615f40fc934285ef382c3dc4135826a48d4724419580060e3c1c88ec48167218426480b3029249fc26480b3029221849ad86130c161a2c05984c910c215dc2bc86ab264241bc3aa40b38166132424e8edc816702cc3fd85790af61324430850919320bdc2be824d24760064010937503290bde45284c905ee127476c48a58992229417b890512ca243a482c90505ef3b8c452840d0ff61324430941f05ed22964528ee285ef0bdc2a1490f893a5282482c4c910c2000c1a2849d1972254c15f82f6914b132438c925f10c214fa44ac1fb055911e623c8e48826b04dc09a8e3e90c3145c264483995ba2bb48e28aca8f7339240958e0089a7011c0228e0289931acc3558e6088f336c40b98ea6887730a4a898e1702d637821b4d51f1a9a368c0b68e1685d3019c030847884df094c026811900860ba45b8843b0e62183429f88390a8214dc26884df08a60fb41b4826f278252ac97c81948877046412980430dce0bc4080936685d3056c3d289bd027203d424e849505e257dcaca873100ee1ae214ac6e7099233fc14a941084a7094c021886105d21ee4398853f0a8214dc1f4826f8d760384373826b04de52aca53836909a60dbca4981131cb50ba643082530232010c3dc87310d621aec35e853f0a8214dc5dd83e912d60fb444a82e705d210ec4ae8423197910ee35d86e708760da4266836f292617bc15188cc912b12248ba82ad0222044c24e81fb1b5a13a41b788d90bde028c4bb4885804a55f243cc0e307d23302430c15b0232010c29f80b9107329bc7264827860e0c4c56247f185b602da129c11904a51a3e6228a1d0b7e287a08cc323023119fe52992bd11bd17ce309860b0be51066309860b0d1e1a1a0c8c06700ca2fc208cc3210832010c18a831702320bfc0c88edd2476056c33f41918aee15e42f481911bd65a043e6942713362e7437587f08e9f15dc2bc94271caa5a0487397331acd1a3e6c8868a8833010c08c860b0c260c84343868b1ed61a3c0328885063e0c542a0860b0c261a2c20c924d02b659b4a6689368d1f0464442831f0d82182c30983210d0e010c3458f6b107257dc9e941198646046210bc2172a7d01ae030866924061a3c035847e8e831e2c1e54595abce4fec21742c98cd21064ad8868a85370ed490541198e821d3c0ad811905363b7c02184a70226127408883c9054e0a84ae885952b2a0c841648a1b073e3b5c72b8e9f1d6e3b0ca55923b026e256c452459587fe14fc25c86bb0d6213a4211891a8537010c3a7829b0b2a010c373849510c21b122cac741170e209c08c815b00861d3c18b82ff05e252ac2a08a97030616544a384a1131629a2413c119104e56dc2a0411980860c5c91c815b00861d3c153829b062e1d0402186e705e214fc2a0853722ca295ca5580ad2bb6046404596de8e9f010c0ad8d5f0e9d2186380853e8b1b18f4320858d29b61a3241ecb9f13b517ce26885f2904f18843dcc0430e9f02e429f4741862a010a264c4c919fd1cfe6fe8dbf02de395a081c6bd020659ea390cbfb10c100160c180048e0b1334b6f45958b2a311233fcdbd1caa059471a464989524ac22f9c3a9121d01ae33f806a8b9f54146d18e4102ea37822d6c0e722c516565868b0f13262c422a8c023003200841068950867726c4aac833a8a27054c56141a9a50206a227eca2d144e35ec7d744cf87d211ba245c3e9299511fe346940f0d151086188830b153d0fc64d8831c858f1df423f41a98dbe4b3496c406b8b5a5b7a021c06b064a010a0cac34f0a6d03e60ca8ac2808701ac0ad8329064203e4146894b01c2010c05783f102b651e46ce404380d603e4021815b051a507c11c822904660c84194894b0a7e))) (q (q (ReplayFast.packedGroup 6 0x4db48e2887d10f62bcc5729215104a120c29c947f163a196c38094830b7616fc58a94b12bb206ac01c4469a69607f43e686c908d2342caf986eb222d11a63e686c9252e21d48f1914b2be6331447f8bfe889b19549d1943a87af0544a7294bd0a520ed466b853919c50da6380948284bb04dc699424b95ae2cac6cf8af483fb4d2c2a3856f049609745078ceb160a3564509862d03fa12e429c8d5d1a2a52ec21b888b20e643c486e8835031606341c887690b9658b20fec25d160a34b46ae865502b6327c45c81fd172230f4b6082db11e60764119833284bb15bc2a3825d0a720da45948b2d15b207e4a5d862d076a41cc44588870fea46f41ea81650a510da625c815106d2056c81f83d7297a10dc8e48d11111a52ea1ebcd2519aa1bac14d436982a236646868a6314be348ca5e862d086e207c83990f1106a062c0c691ed0a025b7212ec2f702a20da40ad8e3304ba1954b4386eb07ad097669d8d111996300ca72862d0cb2097217bcb2d0caa0bda1ebc29b19c10da669c87731b31097610483d6849715bc9a5862b06d2092c29c843b04ba2e2c89a8c9c84bb056c12e8ca11ea640fa21dcb03005e2c1a12ecced086e345a125c62b08761954226825d18be5674337824a889b2c0c55c830b2b3909760ad862b089a0acc27e8a4d062a2e2c12e444d8caa056c31595f703060afc1258b8b17d63654348869725de327221dcd5b160e3284364943110ea452c20cc8ff17dd0da6315856f26960da48e1808d093605445648ad70a724db45654369a6960da21d7c6c929110e0e07b939c86d305841b48ea106160e0c63c416182a205821d4c15129c90e0e1da8529262e472443f943b28620c4c3648bb10dca360a1b4c62b287621d48f185290a4e0ed434a89df18f10cbe001814325ae1c4a195cb8516f249d45c9431b960e49b456d42f7960a2bdcb948ad880732c9456a8ac100722a12173c31119150b5618a9368849718ac12542b389fa08dc47042af8cc207f2136c6eb0de62bd2125d43125ba21d4655963e848f1bac385424595b610dc57542398006238415f956903050866001956883f32ba421b8ad883e71abc39741d58472583a01ec03d24bd072e1828be483770c1c29541958c9e240a02bc52f00ad0646053831a826b026451940db84da11a205fc12905a902ce18a81ba811b469c65291a4810f27444e2407f8d5a19e2024c38b0091015e323896680231ac44d1400f8db223f2001cedd0006018c007806100ae021a007c003001e004403f4087800649dc059819100a2013c02685791daa384c70d88f51d8101fe059819100a2013435986bf0aee15e46c98a031c1a27dc4f589ef0b7e3b82008c00300320044126800f0006018c030806500ce02cc08c891d06d1004600780b30006064408c8011093a04d4046401181660644028804d0aee15e493b94df13d21a3c6fb400f8166000c0c88051009e013435986bf0af2003c6c980110abe383442040118006003c2b7849d0a5e543c478400f8166000c0c88051009e019c2bb857d0aa61554512800f1bd6004403f871a8023155405980030322154c0338a25001e37ac028804f20a21c6a007d27701660644028804d0aee15e44f88a2b1482439c6fb40039dc6003c00180e512021132001c00f0166000c04386c10aee15f40218011055a01fe9d9815b06d100460ca950b0022021c03f80bf2476086205fc1952a16021c06d824a8023021c30586ab223e06540438011017d0656001800f010e04d605986c10aee15f402185cf27660aca03fc00f065215e42bb800f0166182c3558087223e362c1d082af1b8606542f4800329be140c008826b16b63a947518e1f06d2583ca5583c91b92227c400400f801e000c30586ab00fe447a007c00f026a0504001927f0396003c09a8003093a182c3098687016637ac3e694ed2a162d2426441cb801e04d400180b30af215dc2f481410c26182c93f868a8023000ca628010826b021c0078003093a187430581350666542c12281cb247613220e5c61d0c16091430986870aee37aca6f8d611ade2e541898580826b02cc2bb85790bd210641994011913614da007c5030022052400186130c16003c1d4813524fe1a2209ac0b326422fc2007c0870a0600440a48003016615dc2bc85e9026a003c4dc80df2a85003e36085770afa003c0e540118a0600440438003011904d605986c10566010a046c0b30c261b043058687008610ec2e7917505ce57144fc874e810f000c03fc0b3023100460598503075a2fc40fa80030af215dc2f485f32aba4f4a001c0030aaa3b8a001c003093a004400185610ff50046001849d0006182c008861301661b042bb857d00fe4ecc6e182b30d0a312c192807f8022000c2b086130c16503419980b30af215dc2f48deb0d56447c360807f03f20acc62e8eb080ff000c00885610c160ccc30e95068023000c24e83210006184c2a985610d8215dc305857d281a0c7c03f80111b36021c57188a48023000c2a98561002101fe059823b062a312a008cdfb1c9e058c716400f83f245d2001c531001e000c008832906550046001800f002201fc1948613016615dc30585790d16243c2f487b880ff1b044dc9519066245d2001c00f0d8215dc03f8135000652b40ea88ef0119000e03f86c1026a1afc007813b0d66155c00183450c16) (ReplayFast.packedGroup 6 0x1c540ed824b1a7a357c27e83f111c1092e001828301723a7c76b8e571c6e376c09b82d3018a0f749de4101834a09b4080824b26da2adc185815307b22a42164c161057b056c8234047808e2c8a002c52f00090ace31586c903f10a5637381bf119908e61858c8a844f054499e41f98616277a0d2c03901e21f32080c7cd26da2bca078c151093500aea18929715a9001e0a982f8800b15bc11c800702b6001401580f1094e124c25295fb04d61854328866905660b5417f82c9052a2c1456c8aaf034a2b12078c005000e08e40ad802b0c8614840788493094a04042a240f1800614843348409057900ae47584a713ce238427e8d5f05fe00ac18a800304820bfc177853903f20cec07886510e9a089c37587dd16050bbe136860105ee19548f8843a85932b6c5968b071d422ac40b08c5083f307e45924245848a2c9a159c003059100160ad80070006129c2498d5f11c213f415980ad015e0c7401080710172000c47082bf1abe048416d869d172e455c165800485930adc19942bd88b20b2451c4101800614e437c925f081a04044a484e88473001c0ad84a7092612946af823884bb05440a78c9e831758ccb8a415d862605720bdc65b0b7e520a035d1c5156900e63758c7e800f01ac9a580390ade14e4241800703160bfc177831b2bf609acb6186150cce1a3419985bb02f61c0415e825d220a2c8218dc31b0657209c544431b862629f453c91c514f50bbe596829b86162b1a0c5c02b031657ec3288295160a2ca454d8c1d15890a561138c8b15ae2c0c54c8ac30c6e33d2113cac905de2b9a0c5c18b15d22a2456c8a9b0c76198434f8b048317062c37586c91916445c56f8c591569062e5438ae70c721984581869f153100ae5968b2b160e2b6c3648161100d001e00184830ade49a429c800703160bfc11386432bf609acb6186150d1a0ccc15b82bd11da1de40158d8684bb0c2c1888cf9180e47146024227844e112c375825d052a2e441838c9e844f0c4c0fe86eb0d92445caf98b7b16da3f6c8ce929683fb0c2c1898b628317062cafd86510cce07f411386eb04ba0a545f68751110e449442b8c9e84bb345466a81510535089e6ac8d23044e36320fec1fd0dd6322cace91f10c6e333a0fec1fd19d2334c682822782a211d4a5e41fd8c6e07f41d9821b0c46353c5f587510aea222cb688c9c83fb344c0fe815118a21b94616418b8316089c375825d19aa2ddc330914f18ed097612e8661052a2e448a78c9e852b0544a5e91c9111a59c212ecd1502a20ed429488232412206c64242279ab2348c0a894bd1046482440d8cc68317062c37586c9191630cc88b88752be6442c9b08bdc8317062c674815122b2206c63a41fd9a26346c0a886cf100d062e31b818b0cc20ecc0fe821b171e08141138d750d221a4c889422790fa21d48ad910b0d321d4210dc151237e201a0fecbeb166a054411394bc831718dc5bf8d1317be05441da8663040a07f440340078ade001c17f81932bf609acb6186150cce1a341998ea102f7000c1518294800f001c0bd818b0436357460183d7104648248868cca84371b2439b863719da2f6c0a89159221a31e20c5c87523c6452c1eb8bef10ae32820bdcd5b1b32343c1eb815118a218dc8e48c6310fe5bd412e4007a4d214e418d832b1a4a34446ae8bb314da29c41d9863b07ae054404f881f104648a43fa87b10f320f540bd81790212062c67f86e70dc631946c281b326de5d04003821a86571b2419584410c6e0ecc39b887d10ea478c1eb8b9317de0814ba096311aa111066768b790eda0f5a195cd1719ae0544403431b9ab62ec46cc8d0f07ae0544113c807013e208c3638799187e33fa0aec30b14ed03c6443875d232a2e0a035c0390ade151433495fb269600e40ad856f0a8a11a4220856f0a8a0ffc2a393c1063601ac0788b0515ee2a24562882702a60572078c28324d219b4195815101e2089c8e4888d2722112e6638307175d0cae6ac8c9f17221bac8a7866317d903c60a88227103e207441187f50f32482440d8cc7192231dc65a8b65195611f404f971f0ae61b2c4328d4902f205ec0c6818b01e20434b24844a80d70cac0358479157229f425bc54b152511e613684790d924db488b8c59156d11e658b8ad71b762bd2195c31306162d5c5ac936d16c501ae2a28669065611e415f80ad015e583c045966d0f4e01d4039807100d61a348fa8121063e12ae13c82ce88f311e4255814f0b62327431c8b8a895711e46198f13207a40fc43a83cd2216452c9df8c6a88f305448ac881b195632bc63a8c8f1b7632ca195c1d92c1e5cfa18dc31b1a2234ec6ae8bb319960ed423e8161060e081c25b431b88f212ac43e887510fe1ec48f1914b0f2e0cac264831b160e11f457c44c988f20f5c6508ced0dae3d4c103817b05f6448c084827503560b6c09e44aba49e097446f863b1a0111e618987be88d319a431e9469109e462cb3685df095611a4220c30d063a1102234c1130519110627e8d1f19e5097639b924f0d92360a113c52910a20ed467040478d9250c443d882510fa20d431585830b46089cb0b9635008e077c220825c83fb1a544334039a69607f43e680391aaa34241da8d97164a0544375920a80734d2c0fe803919ce355c3e686c9252e21d4885939080734d2c0fe87cd0d9211a456a8b27252e)) (q (ReplayFast.packedGroup 6 0x17de7de85eb20b2034c07a90ad09de0e54a0f81011ef201448528745177d17ce1ca8e80856b0a8c15a433f804a0cfc4da407b80f6076c1bd8335120d17ae85685df8aae42ba2e7c41125bd03d60c480f502b625e207ac1891d1e03d41788a4d273e1692245ce8f05e103f60ad902281eb062407a80fd1499000e126923b280a122c32180028b9703b49f482892b850bf6100892885b3054c16c83730d361a8c8e4935f0c0a17f417e451f8336066403e45158a3e145c171804d009e1c5a276c5190a2a24ba0eac1010ad50156276805503a9168e91b92c1125d160e07d879e8b03495423a40058aae154c002457d809a499a2bcc0b9008515de316962c8adf2f642bb8c190ade33840058cdf18d21a8467145778ade33849b2839e8adf338c6348acb061657c466c4569820215a212bc30b22b2081cbb082fb2392095a1cfccdb0a223384565818f19b214dc0a88c6902b60e7c19190088a2709dc10397508a23144489f8b6a8a23338c2888cdd0caa002c66f86eb1596453c63445118016337c671970918321b7c9bb8c69142e2daa286d1d3284d134e37c86d90906086a239c62b2911112e361849522e907f60fe844a88db18e439b440b8de646c423e9190802f14c436f87430c9a1d1c940929128d6145c28284ef062e056c00b846d081611cc6358b6d19ca33a43ff8c1a88e713bc28285170a624a4494086df0e8e1d0c326831728d6005c0ad846d081611cc36b8f4488e713bc28285170a624a4494086df0e8e1d0c326831728d6005c0ad846d08165d0c5c7973d11bd102e0ad840b08e65d0c5b38d9f16ad11ce6378c792e7a31d2236d5db046e347c05793a71079005e0ad801700d6411200bcc9b19ce2e3461c80171a8d11ae0a0813b185d02ce29784512d8e02ca1e8c6a90d7612c2059d281016647a45e48bcd17aa2f5c7438bc681670ffc1e880b308324a045f68a9b17fa300c0aa8655060e206c95b91150de24d1220cc52f077a106462040b387a214bc22883bd25022fb454d8b37127a354c38780a502b6300caf882ff171235a437380b3094204445fc44198a5e0ef432086690b26462ca4680e12b3e14640cc88f687a30f44297815b0817054c82243d197de2a4c8f48be70d9e18c42058be90cd20ef42978c41283e362429c8be30de61d44443875d0e6e0bfc1e8440b8caa4b721e8c15b073e2fbc89a8a92873f0c2c5cc4369841a2d72004c0c908020022173c50d0a2224ba16fc6c929090abe0ad904702c33d4c0b08ca084bf154c08042398202154c24e815b0f290866772821884171e4c167418d95be2bb44368afe830f1a2c21983d0830315d432f876a820314c4002406b82a2061a02dc1510a2500f66be84fc805720941b44005805601ac0028555160a056c12e904680570014015810100d6116c2368555007a056c0c0805b1dca02e43ca9079208e52b40b38a5b19162b7a02dc46d007a12e4232845b0cda151c6748d13160618dc64e830b029e17dc9e8900b208240dc1038209031a016c190881504be407a0c0c4651ab633b420c8b0682030404002802b00d6116c235846d0aaa0b7c173815b0472082c0c090c11a56344c64e82af1875060633d9285043a57dc47081810add08e62aa845b05ce0e7c5818adf04722ae21cfc55508b611ac23682df05ce0e7c8608d2b1a263274379830b2ce2534c0a78d72873f116c0ad85550cf6257c91d928511c257dc10e42e7960e056c823814f1941082e5818adf05ce2a92080c005020200ae29780050056102c1cf84830aaa1c042718d3d073a11cc105439f881600142aa802b09061c0405c84e302b60e74239839e881700142aa802b090611742bb870102b6138c69e8ee509fa45f420584d311c115de01580050aaa15da015c52f0af201ac2be88eb04da2c0c58086c9005658fc43a457d800a15540ad8ee514b615ee17887948af301ac5838ced11d6356c20cc6c9252e21d48a58419194100f6206925f040200f22bbcee5017101ae03580050aaa056c823855182a2054c5624003800615422b7c00310f1152e00194128207000c081452b80061922281c0032c95094e001825284df000c1374501800628f202ac00300a913b60018ba689cf000c41444df800634ba26ac0032561134e00184ec8993000c62941d78006075a252c00310c5125e0018a0887fb000c1fe449380062e5a23cc003138111d6001956a88d3000cb084457800627f2220c0032c8d08fe001823e8457000c115443b800626da207c0031349102600185ea87e3000c42f425180060942178c00305e102e600180b88563000c1584235800608d2041c00301050f760018cc087b3000cb0f43d780062542049c00301250f5600184968767000cadb433b8006103a082c00302090a9600182a4856f000c15b431b80064de217cc003284103fe00180fe85ef000ca0b42ef800645aa154c00305510b560018bf481f7000c07d42d380064592164c0032cf5092e00186248437000c362410188da11ac080406b8a5e01aa0d2c62b2db904760a894bc820324944b1406b800a1554219815b11d6040408e81a5057a054c0358ab2834b054401c900b044e31d46338c830c6e14a440f87f507aa05cc10d411d800a15541644101800623ac0ad80050aaa0ffc22b845b08ba0b240d2810109060b7c38091e709c6047420a840b0826) (ReplayFast.packedGroup 6 0xbc438080e8825b002c39885788253120c36f8731025a4b6c98c94910c9619140944135811e0ac2096d4430a120462094c35905e256a207ec0d90b0d03a62418c6c817f1cc431f83d68163402c81b817102e63e7c78882f1283e087201fc03f15f62aec05f8c4501620acc58740b1816202fc08c804315762bec01f873128da02e45678aef037644e453f40bf917a2bec01f8b110016126c58740b1952a02c45878abb061600fc3158a3b162102c601f8b110caa1cc455d80b106322bec0ad88bd051e2bbc05c8aa7060640da058cabb007e002c6228b110dd6195453f8207016214d457d96f9154e1f546b140b1957629fc01f8b110caa2b3c0038afa807f2c44586803f0162190c1359083017e03a42a08509267e2edc60f40e98c8622dc9318459109502fe321826b21062c2c57d800b161e2bbc05f8ae10cd25a0cab68acf16121b3c55d830b267502fe23e86f12cb902c601f8b0d182a2aec587830b016231149cb8b0e81632aec587830b01622a9c90f8b090c6228ec54a40b190ea452c5878abb26c62a5201fcb0d157602fc37d803f01d202c4075c6db11464ce4290847881d31f7c05f40b1817e29fc0588b0f0c720c1c58491770d9e20644268b0a807f02fc058831d007e0b8c3ef92650392073201fcaa7016202fc53f8b0f0c7200fc5848599285d02fe0588b0f188a1b2437588bd266e2bea058d281001618fc3988a7f159e027c183815b117a2bec003865108823c2c08c8f1080bf1bfc2f84041853a0f5200fc3ab00e20f6c2a5847710ba105c125400d8d4e2ef2000c0011ef601347ab80610036006400f80ab00823df40068f6f024e05c47a78f8b257602c4141806300ce0194030801f1c8608440008f7b00a23e040278f750546017c0ee8f7281630fa44ad401f801a3dbc77880630036007c08a816f1e9d0106000831f1ef5007e00082db1ef5003600083271ef500060278f75009a3d5c09481e1003e01040008f4f2e8e248a000c0b1003e013c0268f7503c23d5c09480511f02018400c930d0156017c1e480bf0f1a1f8408d8001001a1d941a480eb1efe3dbca8a895a817f0104027804d1eea07847ab81292a7902c6020804f009a3dd40f08f5700a23e049868ef10062017c05880bf019a0ca400a40bf825254fa058c0310082013c0268f7503c23d5c094930d026a54fa02fc38707163dfc2508f868083018c00d801d00ca0a0c0588f73038a010411d8f7d050e52ca020c065050600740588f73038a007c027804d1eea07847ab812900a23e049868ef10062017c7a78923050e1e2c7be8231002a03343d98041070e3e3cade8f7e81630a0c074405f8506074a00fc04d1eae01447c08f8d097a3e1c05f805f01620a0c0268f5700a23e0425e8f8709720b4400e8a030e061bec599801f1efe1284ade88e480bf01347ab80511f023e3425e8f870972018c02f40b1809a3d5c0288f811f1a12f47c384b900c6017c0268f5700a23e047c684bd1f0e12e403180671f0602c429180bf8aa63e2a02fc559248a1c0c02f40b180a23e041c4804d009e0b447ab8f7503c204a498687030df602fc16787c704f2224c05891fa803f3e0c026804f1eae01447c08f7503c204a49868037003e02fc3e3958d016302c452383291edd007e01b80511f023e0c1c4804d1eae0b4402782cf04f23dd40f081290032007c98680fd050a3dcc8c2879b12e6291c1198ef081fb01447c08337006e0e2436186af009e3dd40f0804d1eae04a40328ddb261a3df40748f7327be265c262857f148e3bc43b183cd069503a6031801b2969017e0268f5700a23e0425e8f8705a2013c37d82cf00be1abc38e827904ea3e3425f84c102523dd40308019003a376c6ea8dd90ab203f441989fb01d2152c33d956d04063d347b9819f041e08440da828b050a1f3a07ec0511f0201347ab84bd1f0e018c25c8f8d0ab24914381804f1eea0f2407e8f7b025207840968f7f070e0cdc1a487e10f920b5a096c3e31f1503f625c84bd1f0e1c6492240f5a9ae19a4a6540eb8282037c0ce852f1f1500560b1905902d603ac0ad897f01b203d42c3941f002903ae0b1905902d63fac24590ab0256011407a812d1f7a05045a4858724fe3ca406080d9215200c47bc839501fa4284196909f042e5c7408a9023005203ac600891716760ffc3a2878b2162572c39082c0842f0a0c153821681fb03d40b19059025a3ef45a48f2902da03f2096c549214204b40ba8f28825b1524850816320b203d40b58feb025a427c0768917058e1e1a2a4c16306464162245c16320b205ac7f580f5029242b42a4909f24fe067485480d901be3de4794849d1f7a03b448b878b0eea020424590ae8a9303d40b19059215a12747de812d065a3ca40ba90a0891703d41ff95b90e89058e07e90ad091642ac24e81631f79122e0c4848b02b6309a245d0ad215e13bc07a8e8f02b6408c4ec8167214204642a4848b21511526126800300420eacaad8722891703d42a488bc86ff0e841ef85af06fd05ae191815b2046122c7de816b214103d685680f50c0242aa07ac0f51fd6013427785df020103d685680f52152155485740f58b4a42ac1ca85f71ef217ac82c80f5215a151c0808051214a12f4a0e8e808b4b169424e90ac8bef012c2d285eb215a127408045a58bd641642d285f7215642b4300c553215d)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c17186fb17ae1b641439477249a2afc8eb8bc285e72f140058bd517ae476c443875d0fbe4bf45e642ed826a0f02174c20d078a092a15dc2bb016d0b9e29c84e285bb1c0424942538a1e094a16bc0b90add0b56b3186a326610b1e1da843f079d0ace31485c70dd609e447394ba81bb186430880dd05a9056628b86f70bb6056489641cb8df2072c206429d8dce2fda147c6c90ecd072e24186d924be0cbc3d441738412072a000c00102e50a1e00085a284cf0004276425f8002097a0eac00103a9095e0008c9484ab000428f40bf800202fa129c0010ad100160008004849f00041b4424d80020b9a11cc00104710406000810084630004666421f8002181a099c0010265085e0008b46832b00040ca421580020f0a107c0010bc10816000834e8407000417641dd8002099a0e9c001107501a60008068835f00041a1418180021c520acc00105e5055e000887080ff000403f40e98002560205ac00106cd026e000904a80af000402b409580020f5a03ec00106a101b6000894e80cf0004230406580025522031c00123990186000880a80a30004497404d800224b2025c00109d500b60009178803b0004016401b800201f200cc0011249004e2a394e50a520ed41cf40018096014403680010852004c458800100da014402584028003000400c853e8003004c031806100ca019c46a801900da004c00080510096231445986550de6006c45888b50e9a5ca444588af24524d44297960d107e47a41a288c3117650d436786d311a24d94453401b912e0066009800100a2013400c88c50036139407480948037141400cc75700da0004028801b00320074025809b02320dd42be80850806275a04dc4b9013602d4036801300360064468803f02ae22b4147830b09fa127493840b58032018436f92830156026c92981d8812b004c468862b00c6018403280670a72235445a91c3116100f601e8a0480db006c10b806d00c601840ce806d00260144026855d0aca158c272818080db004c03180610036006404a8115114e02d44568159063201b20acc01300022314468862b2afe228204ac159012a00049b287490a6a0ba204ac013115a056418a88d10616076404a90d282b3056418b8013000206bc462889d11a20bfc096844d143106be00988ac82b3018400c80a903b104b60a98256816b1e944a5809587d2543a009c06300c2004c0ce8202809f04b429f40138406004c2ab801b0032012c02681591091004e00c801b02b208c2000c0b511d602d404a8051009e012c02683270652004c2ad85570aba000400a8721018e43cc87c90eb1ffa10044554013812a0ca405a81af0aca1a342dd84ef00a2012c92180130806278c4ee89270dd633449da8c7a835f025419180b50026014402684e5035e158c86a830b053a260a0d7c051016a012c9218051009a139402584030566273a0c0c29d116502d604a809b80c601840ce4083810645d204ad25303a6004c031806100ca019c04a82ff03ba235446188ad01361bc414388a70da2519a04ac04b009a02540c1809b802622b446486c9114208243d588b4812b074c009806300c2012c026806500ce0a1c04a821d11aa230c45688a708425344450409580c6006c08a87a511d62eec2a0406d81522382009c013001624f40288dd7149e197c53986f111a229cc4d3828712e20c0c95b8a148027013c00d801900960194033806d134e299449e8013122609ac0ab88d1029e074c527809512e2487c51b85ef0b7e2984810409594ca1a84539401380da19b449e809500c2006410880a9134e0c1c104801b009601340ab88d1029e215c3e887b12312026c4e5859313c202d412a8f5d1dd208541918f5b1eb20a9c0098f4a8137018400c82110152013c025809f043e3ba41278f08812b018400c82110152269c183889900c6014400d801d0096019408a831d12e2071413b815711a21e94791814f0312067481a94ff035e3c2c7ae902f0a8e158c2ab810b0136085405a8843051a429a036c06300c2006c00c801d00961cc431f9709022a055c03680a9041e074c04a824d115a24844d78abf030225f405a8eef28d6010a0c0c72b040a164c334897b049618ec1d8818113124724900424d849a24e4450894112661bac32d914e849b0c1c1268975114e05bc33186eb256e2562126c307049a29ac4648a490cc61bc495b8a0c849b018c030806500ce093435088d4849b018c030804b009a51ac0ce82530439025646e889d11d2243447189190606198c37592b711f501b6b848019003a01949bb8749063209aca958095049a01b215bd6850a190ace028804d056343f468390ec853b01440268bc0851f012c0008051009a43ac7fe90f3208a41dc20093c685171b9c15b80b6850f013c02686fb05ba12aa142c3232a9d08c6025804d00023ffc0c29046842f00640af4203a4a60776025804d0305074e028804f0cce4eda09ec6c30d761fc416d847902790736a168b2483932c0458185c715f906d6323960482df05bc6308883036a2d3462241b582b6304c556814f0a8e067e021904682df30ec6318c13061605ba0b9c55704bd05c640f888b195214920b7caad2be2304a0b5c4e50736120cb5e92da80e70364072845f0cd201cc03a847f06f220da0b1c1eb03de19d2074c12d0dbe4a7409685310dbe005c7af87312522) (ReplayFast.packedGroup 6 0x161c06c8f7c80bb155c86940038006275486640038006430c018c4a721a5000e277906721aa034c01882731fde049c1a2839100ba4284070800300fe42d40a1808105fa02d48639271097a0cdc838955f20720f249ec4081a1ae07a40f19089056a426203fc03101c23acc0f781e703c2435c8449099046606842d583f122ed017683380d1000607ac02e90b4800713bc018833921aa09cc7f79067024e0114759952d0f1601fc93890d32b8a40e400180f302fe0e7411190c680ff09cc7f78037009200fc8639589147d01760f681e503be422484c82a300fe4aea018c1d921a612741a79271094e430c8668f350672435413983831efa28fc02e80310eed01761398fef0822569c0404031a0ce0d3c13990d521a60e0c51f8f7d01ee127493884a72186433425484951e6a032c01883391fde011475984b90102017486382d30daa42d492f804304de0a0c237891f20ae057c1f390d72b36024a02ed0cd04e63fbc1af805d1342204c1d586f904de17a40da846e81030ffc2088081111e431a1a7c33904e607641c18a3f007d0ce686a825f21a50cbe2e790c28453032c1148f3484e709cc86a42a9944240e2139c15b04e63acc1788fc9207235a451080df1201080e85a81e704064222069c0d3019603148648f3529d23df2139ceb305e213f45b889c684a31c0c141804280bb04ac25e90c321ae0e34018804504a24284154872509f21f6c3eb87e50b6e0a7c2ce859f0b8a0ffc84c827300b90aa602290d7218612f40958251214213bc1c6803105521f9440684ff2cde17243ad80cb0662419a154c25121420e3401885b7053e16742cf85bf0b820ffc84c938f04e754bc0618f7c84a30e3401880cd03da1d8c3ad938f0f461f9439285bf0b6d08a675980d301a2031486490a11efa0afca55864f04520cec9ea4217809a5912101d0b51d6607840f581ef2132428486b96d704a209f4088917481af0e2c1c890c70672430a03fd0d70586163c759810505520be424393e2805b056c81c401f82323b92007c3bd0dc60d6c94a91e9005a003c35d84b3075a007cb2b84530bba2ce4a5582172dbe02a42668884803f4a5401686e306b6003c35d84b3075a185432394a523d20ef42f895330a3a0d2c00d965501ae14fc216400f803e09cc03c8071252a191c371835b294a01fc2f88203005a1474007407facae4bec1d9401f84e601c403c802d065e191c371835b294a47a494a9131034631341d980230be202a428e96551af2007caf6807f036d09ce01686470dc60d6ca5291e9252a44c41a59655295609cc218962f189a0ecc01180a90d0254ccabe835084e70d6c32392950dc652941a59655295600b48f49131037e09cc1a783a1096a0d4629f8428869f0d6c32392950dc652941a59655005a47a400d80a302661c6410b434b8756115400d427386b6191cb2a94ab005a0cbc8f4929504e60eb41d085e31af210a408c844a84e70d6c3239655226206fc01686e3294a47a400d80a30266012c24b82178c8e5954a5583bd036a501c3828b38805b191c371835b294a00b4af196570686085c72d9202805b0cbc13992950756191c371835b294a115400d8113028200b429a95bf063a0cca139c35b065e127489886470dc65294b2a834307a64a548f482a7054609cc9c6868084e7390c13991df06650d0e038811319f602a2197c6470dc60d6ca529295077a0fec8fe891501c602a41d58e43004617c428e9643022612ba196c54b2b2503d607183a307ca03d4a6b83d107b902de111940b097a16da020c3a7016e01040fd85910df6561218fc7eb08d90bce43e888b0bd90b1e8d4890a83eb015420b84ce834f158c0804129a74a274c28140b3801a0b3a009d1bd002502161de916f049501ce0398bc7179211f41798085179613cc6108a8e810b02145e48129178a2f5c0398bc705e602cc5e181a7251e2f520d3d46b034e19545e841a780e62f1c059831e825301cc44b4085951e5cbc5e4407397ae0cbc5ea8073179651ac0424073865e2f5404282f30a8e04a45e286690e621c0cb848043151e107c968807307ba161c0ad893082530cbc5ea81291796069c0fa818f151d07d61798fdb111a1d7c8a2832c834f0cbc5ea8a35010904a6042832f28d62f52042c32f17aa02142988129065e2f540d3888b03e9069e1798bd1106a4b345e6890b25022f0a042c2f317a2021455f85c302520cbc5ea8bcb1fb6222c41a87f92c56120c36f81a7178502160948bd10caa0bcc37e83431fb6222c5e4832f17aa0bcc5e588352c562f3436e8731058e2f0c241853528da0d6c10d8085078d0d0e1798bd10dd60cbc5ea81f51116222491488250a62120c36f96cb25222f320fac1291fb60bca094cbc5025214e40fa96b9157d07d60948bc517a20cbc5ea8483002e195417986eb0e9a222c90a96a306be1c04173412997a204a417981f5111652ea0fac32f17aa1b7c24182f30b862f2c25c9229242a20d4b51944f2a8e2f0c41781a78a6a51b45e68085254d04a65e58bc505e62f441978bd50e6212e455f8bcf0dfa19ac1bc91d10b7607d4a5d888b106a513c24186df1786086ca228535077a216c0d381292ca50cbe5eb82f3179200e4547432d8a6a2f0a18fd72917850bce5e982f317a2002c5ea8bd7151e0d4c43a91e32be62f22179cbd305e6002c5ea87df179a)) (q (ReplayFast.packedGroup 6 0x3040ad809f00f64112060c3c90ee241da014c6e1022a00a424381a8805b002c06080eb063a00b2050c31d01410306016832301d60b8c06086fb0a42002c0ad86d926964d4c896851d0196135429f8a8d0a6e126406d40c185c61bec2f38b32805b03ac9a582e301920ccc28a932123be002c0a4932501d249fc060892b16be0c3401640eb8dce1d54a4a85d705d61b9c29086fb04f203ac2c0820a81d71bec075411b8d5e3032020c04126cd045e32782ec81f30c0428940f5829211aa068c29901a103b61df943e81bb157c0d340d788f226ea069c30b18b1034635e84568197146c28e801a81930b8c37d828681872b1c1828b2c817b18cc82340b78d5e1fb2050c30d0005016e07c805b029e327204ac8df060e0c4c65a409381260c2c1838baa81272d841898cc2812314bc1ad929f0c8e529403340838dd631f49cc403da83e00f2018c25d006101fe282816a807b411401e8a5680ab037419d403d948603640a083270b0e0c8c194807f05e2020c9d2917f01760b3c0118021011e1ad408a828b007a04a404a833b026a159c04984a113e61ed40358ce6807b290c06c8141064e0c8c5a793a50176008408a807f05e2020c8bf82cf0dfe1bec0488025089e0ca42c38609016e015401e800d0aba01042c680a0816f156c2b28cba814327344f98db6807b036452181410646015403f82f1007a0c9c5a783290b0e159c0c0841509ca028425e80b703f60ab4121944310e6433a05bc0550e462734383805b1a5502d603596cf1935024e1d681fb12ad020e06c8141064601fc178803d0b0e0c9c9d280bb004204548bf83ff064601fc15681f10f260b2c12a859d06e2020c1c2805501260286862816d1e71024e25e836d2ba901fe6da816d1d5101ee2d88153029e29f202ec6f924b9015679e816d219500f6782816d1fd900c62a88b04800700b4001822920cd000e016808100063acc0188f7d0192030c06390c91e6a428486a855d007a03d4257403d80aa19f40fa4031a83e00b479a80cf00b900b604090cd005a00c486490d5072a151c1398fef00063f240768125008a00f425c84bd09e6431c03d810d0506010c04990b500fe22fa049c02d010200c4193927080ff020416881e101421c8a03dc081219a09cc7f7803d097a431c01890c9072a000c7e48125006601143c091fb00f642d42e581e103de422484c90d703420f7a03dc2731fde01140018fc90066049404090cd006243241ca878123f61dec3c2803d097a431c25c802d21aa49c4198801503da435c0498c4e807b09cc7f780031f922dbc1398fef00063f2409280ed010243340168547006243241ca90d5021a0a0c0218703017a13fa018d0d5000600f4016854700fe02d4863839d010243341398fef00063f240768125008a3acc07385ad08e219041e48031097213c496f837b2bae107486183350cce01ec48383490496006c3eb81470f0642d408681eb03de0a0c92590a121ae08942804031805a151c05a90c70b5a039c04090cd04e63fbc0018fc901da049402280b700625a3c85a81eb03de428434190d6816b01fc0168547010243341398fef00063f240768125008a0e2c25e90d50062032c07380b5218603441e4842f0b2a1e8c141880f00861c0c27f40d181ce477c23840cb800600f203fc07f04e602048668fef0196431c25e83ff1efa000c7e480d1118228fc07390d5005a151c0768125008a00c405a90c3053e1f9c3f2877d101a043412884fe806300cc9c787030061034604090cd0716431c065c41121a901fe03f90d4816b0e8c05a407f805a0204ae79271293a40e4a0f807f1e6902d60ed8203028e006a03fc00302d23f22016c081219a000c1398fef0196435425e90c7016a00b403f80031f9256243d782a8816b020486682731fde12f486390d509720e541c880b4805b09cc7be8fef005a000c7e482731fde04940658f7d0972020486a80d1064e42d42e59089219a12f48638033008a3acc01f80010aba35a467880df2aea568c448864f045a0054434916d03d6272496f922f21320cfcb0682ef2cdd03460018273147e281412f803e819702dc04090cd04e63fbc0018fc9024a13ec05ecb69101902de04090cd04e63fbc0018fc901da04941ca83910732035c86490c321ae00f410f811b0f0e1df405b924b16a102deaab894307c633c205ac32f219102861bf9098812709cc7f783a1017a3df4016c1850059020604083390102156c86a408182b6000c27e903900063f240a49303144101fea0f8596806300cc8fd80430f02560a004c3890011000e001803121921f0c86a405da192573c86a40318062000c1398fef02b640e402e80c101ca036406f80151efa3cd40c289d5219a04ac1ca808107fe100486392df218601fc3c3878b0ede1dd416080a104b63bca03fc15b2072017400180d91efa275486682731fde04ac03f408184e61f647f7407f81e6061408b405da1a6000c25d90d48063056c86a800300ba40e404090c721a6137426c82731fde03cc01890c313aa43341c884b900060504759852b00fe1b9c25283cb05a642243c58297216a4fa40608586810340e401890c3066e09cc7f780f313aa43341c8812b0972000c03f83cb1d0202dc3c3878b0f1e1e8c3f4881709220d3414f84ff079216fc1ff843521ae4324073968880ff000c1398fef030a) (ReplayFast.packedGroup 6 0x1c5bb4129800e2c62061c00701862ac2004c4bd0011031600385370a0a040202dc14116924d6ca38403d800e14da019c007000a056c823803102c200cc55c830b191623ac02d4033800e054c01891c523862acc31892a1041d0026004941d0e8100160ad8007025200cc0028ffd0272001c25c8129000a00cc7fe904501e600f47c5854720ee0314a7a8127032d04e682280f30972151c2ae855b21e617cc87c4129800e00cc00280d5807a2122019c007000a03e42ae8329002a134427084db0972151c09494ad064e43cc06a90f9217e00f47ea81eb026e4c340198d3282533b7c24940f99dbe04e2014c6e30051005e17c9608800f005c003405580aa4a1203bc171129500a6898962f0251005e0148531002e0a142b840298dbe4a7406e9291002e00a403b84b0805303743a1864d26ca3514014855d170d036e32a8a30817f2a6459580bf165218ac5f98ac281932b0c064816f26ca2ca41858003062a03240b7936515862ca4543812d1605032614180c9160503060a892a929c902ee29784512d8d02b6119853280df1ce439d86950d2e17ec03782fa80f709dc3668864809f57dc9b44029802e14c42b3856b028200a2009c14b0e322532005c4cb05b9001e009800702b6002c0218319208e4a0403d804f0f2a41e468f81651e8d013e1949321274e005449889ed02820f4a003c013001602b4a47804302b6001c0359046800f02b4027800705b251b400980bf000e013c0568bb502b6002c021972d156502b6a4780bf000e013c375946d015a326c6358ab90caa1d3489e96cc815b001c027801328da02b41818002815b30e460d8aa50caa10fc0c793ae80270c5ca369709000e02fc39880b900262dcc0568c89191a2ed428840ad817e001cb8480ad1936082c63540ad817e13cc00383170fe206acb8486eb08fa308441092eb0f5a2b0432a96850f121dcc96a913f02ca059c30285f904422d4a009c013009f22f40ad804f208d004e39880b9062e51b4b84800701765ba406082b7015a221c0a9801281830b6c18b87f12e12002c39886ff0d3a112c33240ad817e13cc003970900160adc2f4888d0ebe02b4976831726d21b9c3a5849d2e12002c02781c921f502b618b87f128da030405680af0046071a060c31726d21b8424e854d0312056c1f740bb817e001c39880b9062e5c248a982d91a520acc69340078302078405d8181079232b436f803f1a8603046b897090c7e0144b928c492e062e6c52280db01f2081c0038d650fa219440c340c18176350c65680c1030208945cd80070376194c32b8d311ad6047c68c42258176056c0b0803f018208943988319016103060c0804f00020302112c189044a060405d83c9195a1b7c9bb8d4313fe2e6c5228207060e05e43178790844b07840c040bb81765c240058547044902ee05d8229227e2eb2114c0bb03021b7c9bb8b9310ee2a2a05dc1810182084404f80bb087e05840ad903f24763c4a05dccc5060e06046ab80bb164d06060c092811a024a4494081811a025ba4005804325022b6c114814f057906060c08229a50231e20c0c18128d6002c0c09709044b010c1574181817e4a046858225184a2b6c0a78181227e2de2112d28119da4d949408d0b017e1cc467b82d729ce131c2da418184ee311c10383012ced05c63d283e9072d02fe940800b045202fc0058229188a060436f93772e124d643e68627044a05c41838b8f05b22ec20b8c43f16c6327404f83b52c721fd40b88cc88303002c36f937719d231d45ba8307040e08940a9816f04ee358c56b87d3030247242fe85270d364adc68742298dbe4ddc00593650a62005c948816f018208a40ad805b18ea33f43dd81b3021240444ca84848453002c3a480c116e9089618b80028447069c1a5929e841f083c64b814f15f9083e0a881531579082e2798cbe840714142a242018036026c44a41df840222520ebc1ed03be427209cc2f113c9032605f80c90a6203049408ad6819305bc594932d10ea478c36880d3158502fe021815b00b6411a05dd20127264422047c55d24fd01de19e84ae80a30324194805100ee099c13740518652032403b826f00a215c413584652bb62e1a03bd0ff00a301dc0288329019207d452a407784d60ca406481f52b8e1e54028c05106521274080803f019207d43528329019207d4135815b24763d1c823816520f101460ad8203065203240fa8077043a023ca568139094e0bc4b8480510c1a185430f86210a6e118c0eb83f6811f0ca419084fc80ef080c138941f017645cc0118021011e02fc03b828c84070ca4133810083eb000413741f1895e07c499091df01d2056c52141f1895e07be2ad90fe83d30ca434641e781aa033479d41e38cd257ea0f0c531018106a611c856c834f4a541ad8647253e0fec1d5940283434a542dd913106b6195437594bb0d92222c4448835104a19cc38492e7086613bc243929f07ea12bc0268343037e0452094d4a9025106069029193269905560aa939702ff456443a91e3080d05ae43a8169a216098a0afc263110e44941b991c905a9050e37987e2826b4a4c007412b8332066c194820f0d1904a62dc95ef0b650496321918b0a8903063a483c90dc203040c48125018206245c340298dbe1b8439884d500520e8c0064125abfa35144f240db840e03e43b086348183))) (q (q (ReplayFast.packedGroup 6 0x16ec0f4408f99a213bc42240818606061a03fc07f269608cc284826f0de608b40e7826680ff061c075807f062a0734063407f830e4d2c040807f14a205741328269019501fe475818701d6089417586e7007e4d2c194814923be4c9493f801501be073412181c3025218a403f85bb0b7a19c408d8a290e3a08a476686f927c901fe4b78233174a288c21f817080c3539412d405380a608945808ad5238a2c9a029c13900c21b9c0294061827218ac32b83ff0a0a151c25c8061048a2b6c583807f01ba43c4766822f10fa1fd441a95b52c765c4c3398677068a02742dd825903da33fc1c982f11415018609c808f131a0184566408f8272023c4c68acc811f023c8e281610516264a029c6c70db21b8c047818d0406036c0298ad081b7023c3158437238a072406d418d95b62c6c1639296827305c409c818c80ff141498c80051dbe0bc403f4139803206140b88061886e04e200cc1a10a0a120c37c82e706de14e400c806104a5068637c912c82731be409c8185225a141424186f905ce0dbc29c90f50033117400c413987fe04e40198184831b19b404782331fb6222c41a87fd0a0a120c202857706be0a1437e800509c504e60c28657031a08cc137813902e20566b94825a827306343368139011e09bc0c282331fb6221c8de825b188608b209cc18d046609bc09c818524f6222c90a81590452162cb9b85bb252a04a20c6c139030a195c33681d70a5e07c40c681d304025a14379888b1112221c412875d02b2023c0d0942b0c56567417f883524522aa42e387cb042657d40d28dc5068a29d40d5843304b24fc20d0c6c90a5e18ac12b81a082b314bc0ac42018a5e18ac551820102b209b2100c6d106224b920e9c18d03e204e40eb866d030a08dc0e9887522161bd4a5d808e83a714bc315866d03a61bcc93d8887237a5c5457e924f05fe0a7410041d383a62bc211bc18d03e204e40eb852f0c5619b494991330342023a0e9d24f06162ada0c6c1f1030a074c0f881d7030a49ec4458887242a46f411b92950b765c540c6423783e2061493d88870eba222c90a8139046e2c4c2c585bb130e145ca1593c3155108deb9b8991249d07c657c813903ae18ac0c2866d03e22c6c583823725260ebc0474237830a2be42a286e30a5e2c8c11e836521d107c6367862b29122c1a0ebc18503e2075c5839715239221fc117c29b287507c60eb818524f6221c8de971503e22b32101caa1238a2a92100c6f5011d07c693d88870eba222c41a87fd0fea18ac21b8fe5080a47b42bb929706c20d8c0f695af25fa1b241a688470b99075e41c8af8827306142a1813904de2be40e9c62b23862bb209cc18503a6075c01f8185087a19b4367886b0c5607c493d8b07163604e494a8859068107c6315888b110e20d409c8b55288e2bf20ebc18503a611cc3f98b0683a708cc0e3d72704b506165758ab504d60c2c0c241b98646000a0c2c75315bd058605c816102b602d471b4161805e023a0a5c1f3075a046a09cd1bd0eba48cc916406fa31a01ba097ca5701f252ac0c1401d803a04440e94127807a212207ac24f0c0503be053801a81af1b8c1ad859b02ae12b2063c321002902ae8de875d0849023e05f87cc81174bc42b7407598d601d463a8c79029600e4559407580ea00b4639407598f2052c55980f118d5019613e8c5680b35a9c10188f6807700ec18a8b9319420bfc0e38b0702b60584191852d201a48240c788811a8611b447586c91ab500ee65081c70616000a012c02500ea050401d819b0a4500ee24e802501be039c25083f50946039437d87b51dbe035c23c843b000600ec5a9830b027101268238fff030a3e32012c05903de4c92010cd6913ca290c11b93a701be0afc00a82110476090411780ab261a009404581f11dbe41147ea8f8b212211a407780c703ca008402481491356127c1d280650afe54dc0dc90bf0f4204bcae140499faa3b7c87c8b31070a0e541c5931d06ba43cc87586ad065a45f2010c289064e42fa004c0f521fe57dc15f8ffd109200240108035a0ee049c15f8f8b046e00540638547011e038c2ac95db015643e411d8025212239f401a81e5009243aa047d077046e005476f82bf261a151c87985710942128c23c90e1006e0e3c13d90bf0542347c11d86ff058650440eb879c80434e9c06f8141181602aa004c2bf1f164114afb88491ffa26fc9d380df0282023c2ad80ab065243cc87c8021041a002408a90eb024a50e41ac80b5078e27cc1d0820081eb141400282a30ad6039caed93cb01ea02ac0128021022a1b9c96d83a329b6006c99a81ff062a50e2058ce2f016105760ae829e854700142b340a1a92600f2003c0070141064e00381928063001c0184095800e025214fc0070655073600381cc83fb001c0fe4299800e0c3214bc00713650a360038ea08517001c4544287800e3172049c00701250a16003896c8507001c5254273800e233a138c007119509be0038af684d7001c5744267800e2a6a131c0071651097e0038d6e84bb001c648425b800e2c12128c007193d08ce0038b2c845b001c5624229800e2c82112c007164908860038cca841f001c69a420b800e2ff20f5c0071b2d07860038cc2838f001c6ae41bb800e35520cbc0070639061e0038aae8303001c61e4171800e2b620b3c0071845052e0038c768273) (ReplayFast.packedGroup 6 0x10c06b80b5092a02240689036811338dc10d400f80ae004c1ad92952262191c1d585d52caa017c00740578212004c00f92950b7644c402b85d5035602440348831018d017e11d82870005015e89880d3037a4a540fd835b0dc6017c2978157095a0514077805680bf4a5489881fb011217c406981bd003e004c1ad86e300be028c02680950b52045423b8287042e1324021823b1d59017e94a913103f6017a069c01f0112004c898929503f627d4a5480d301b617c429d8ee50dfe1b8c47c821b092a069a06dd131252a07ec00984d681a744c494a81fb0026022400f84d70a5e44c494a81fb06b617c4069800d028a0f4a069c52f22624a540fd81c500460d6c014808712aa119c0544089803e4a5494993ff00261b8c0448195012a1bec05140af90f64caa051c0f701f614ec05a8e2e812b44c40de835b040a35b410b4091986230e462a818b185502269498013003e4a542dd8069003a022455f8c11191a2d84640886d0da20c7a044d2930212004c00f92950b7644c40d580690e52022431c8207012230c461c8c55185615d432e886d076e4482048c639021244c40d586d104ee1f02044c06916962e8c5be8b810da209dc149923110d90076187830506122d2a009d1312266024c05791330112024c297801f252a16ec0348013026a0072009d1330112024c297801f252a16ec0348013003b007469f8ca7025a2e5200ec0690f9a1b249cb887b10ea20948f191cb1a52034c6464013803e4a5494993ff0026007c044852f2266036c7724013812a004c03b9131037e4a540fd835b0dc6024425980ed054a102406580a3003902461ab8089012a44c40df804b091a028c1184077a26206fc1ad86470dc60ff410b82b904fa121c17c810680274a541d580890a5e004c5a1801f07d201f2009c08907d24a541d584330a5e44cc04a801f06b644c432386e3026a003c335809109664fe400980770e7e102203bd175020601da048d133001e19ac09a808907d24a54219852f012a191c37186bb07b20244225821f00ed024608c8930811344c40df929503f60d6c3238091163e12bc35d848700960eb4026929f07f6038c04480cb0036263c28c916d08ed024689881bf252a07ec3718111022601340488222812b44cc1ad92950126025489880af854e000a04ac6e90b7601a421584ef0e2230d43e6407d8a76295200fd2a109060d6c898807d012a44cc04980af003e1424a99929306ae1ae4153837d20ae02d4710401f8126007c00140af89720d6c1e4800f06f21674761836b1d6d02561438095015b065c001409580fa12e4898929506b60f2404a8509131e167475b836b1a3a3b0a04ad131037a01f435e87012542120c94a81fb06b61b8c96d84b3295a34f44d083a1012a043c00d81910a810256a56870125760f7c167407d8e020d6c37180b9012a01f42c1953280fb44c405c929503f61b8c380848304364b84140827f009a0d6c03e84b3256652b403c89a10be20ddc2d480f480fb1c0405c92a122624a540fd86e30906086c970828104fe01341ad86470a0e142c4c7801b00fa029c106821722da2cfc0ad8096812b120c1ad86e3163e103c96d406980d2097c0dd81e105b207aa034c069044a06ec002972e80d3082c0f58663041e0894379874d110e46f41d481ba80a302b4190832902b60764a0f84fd000601a402888f3295a060c040c421010208b2028c0e100a209640579131012902b6190832902b6076402880ac80d30c84194815b03b2507c27e805100060c9492f95f7030601fc21080ad0db2044c156943d03e6052c03440958326024c0fe9433012902b60fb80ac80ab039c1788a5b01ce03ac01f849d0d4a00f41f3805481d7127408040e78646000c1c180bda83e02f2072ce511c5e05946dc40df844232b43db8c1680bb1aa402e853e81b704d429d40cd958e07e458340c7957e320464d818b19190096062853f02b603140a4819d01be009449840c58ab6158487f408f81ce023a04ed1770575023e07280d9105500d6016802b15b643fc947800515f100863648009005a00ac375933721fe053400280f9137e279452b80351ff9002619480090c1e185c8bd90fe801300240478c4103720c2c03a400983de0ca404e846517420024010409d8ace0a8c09293a7249a1512047c09d03de023a04ec3c9013a33c4aba8d68813b0f2404e8f452aea002204ec00302da056c822408f805a00ac87c8edf065200540c4866d05fe4e2443e887f0fea1e5c4b49713011e04241788ffd064e4ea40be8045088e42fc06693b0811f00b4015938910ea478c1e491ef029a0082015c25b0056061455c845b03c629f425b8b06805700ac047825b16061b24576968b160d00ae047825b0c6e2c0c1e4809d08b65c2c29c86c92d8e120c5838aff018a196c39a8afd10fa21ec2df92150055031606e812b018902760478b0716061bac12d86c9030a2c1c3308732811f096c5668419011e2c0c58386eb08ca1b240c2809d047215c4277824d2d5630dc7ed409d88ca027419496ff0a5e583204ec09d06525bfa04ec18508ca199c9d29183000a100a047c4651606023c04e81850a8a4b7c0d493a5080502762328641249a5ac40ff852f2c420384031809d0a3215c204ec3292499023e047852f1229023e5768b070dd611940c2854524f606a44448825011e)) (q (ReplayFast.packedGroup 6 0x2344c682f300ea0614914806f156e1fcc3678abd243e04d2037c01b05fe1fc40d582db04f2018420685bb02ba57d49568abc80d301840a187dd01562adc0c28859110e474c55f96a500d216ec0398abd0cc63af4a5c81ab158623cc016858914ed016603080590ea62a4c0418a3b00de2c0a02cc30b00c1006e030805900362ae446d8a9280df18ac016401b807e006c02c406b80d6018200dc0610da2006c0b5873480d3018403485d300d700bc05f401b80c217d42fc8311003501660408061153e1d4c552400980c2002402c4061846601fc13186eb00d61d341168031110e4494030870100de099c8d0929904ea061c90d831a80df0824133406b80d608ca030c23300c201ae331826680c301841378233038e0612030c06102e208cc0ac826e80c30ffc137823300fe098c375827304e20f2403081290d961d344458889106a2024412806b28fa171c2da862909ee13d438596dd1b8a058c80e406b84b609bc03f8263005600fc29f84c306be01ba030c3c900c209bc119807f04c61bac8f4929506b6096c3a6803f0a7e16ec44484f31012209420591f70e1a03cc48b87870f46562c871406184de01ac44391bd00c10296028807080d708cc03f82630dd64e64133402b80a2012c03540078056001a029c66d00a500d601a80068043008400340098012001a047c08f000d016602c800680b7016c00340a383ea001a04dd6d5000d00b60168006812b049400340938256001a048c295000d02264958006810f2ce40034085968a001a03ec66d173d01e60ee800680e325ac003406f8872001a035d6ff000d01a6b32800680cf57ec00340658cda0b1202fd449000d015e8c58006809b1764003404b8cd2001a022c667000d00de3208006805318f4003402788a6001a00fc45b000d0076346800680271ad409e400f890e0192003c00f0026009c43a91e3000e00741d48d37023a348400f815123de02ec685401f803a004c007802710ea478c0348007023a054443f87970ebe21ec3de887d2452297452c8d71031e484c8f783b90a52149c0bb81790a9a0e540678449003e0eec34a86a3090204c440288110efe1d64130810d035a0a42009c06906163314007c007003a01a40a882272be620b48e4887f265a44ac97e8c110126487c0094007964e00a40c2800f003a01a400391e901762c547438af2800f2c9c00e806915aa00a40c2800f11d61f34364936d252e2bcc43e887b0906141429c970b0e02058490a882509c6075458e835f06de196c2d0817b04aa001c2dd81c1162900a65938ac1003a31c4034402780d2493c9c4801e80470edc185815300de4d7a00dd32b015621d444391e30f89003e01f800f003621d40118b26803701a497e92970035008e0b4801c801f008c00e80690d921b4436787cd15562c5428482eb001e0fcc56a8b271302509a011caf3158201a400e806b061601bca73401f9a16003c6bf401d9aae01a464d91351601006e56a800f1629004e0348cb1226a2c52008c0510665003e3239131252a0d6c00f800f003600440de801d0a5e004c243804b009a02941fb83ab168601f2009c01b003e003c008801d0a5e44c494a81fb06b6191c37184b30026032c0538023264601f2011c01122624a541ad800f0dc612cc0098711037a187c02680ff020a4f8a009d29506b6003c37184b3075a006c00f8011003a14bc9fc80130a760f8452a40138036003c008801d0a5e4a5400f894d08ee004c898805f1445007689881bd02ae2c7a008c00f0026007c898929503f60d6c008852f0fde12bc28b8519131e019c0434011a52a007c009801b0022185c30f913103f6071401181a3001e0d6c323801d095e0eb401395732bda14f45464027838a0fd45a195ed0fed007601382f717720b2429e81b706462d02008c01122624a540fd8013038a009c011801b001e007c2dd835b0c8e1b8caf6853d003a0d5c01494ab2ae602a40388121043a2bcc0c28b0103162c72014c3f7168606da00ec647036a1a041d5923c80234a5400d801f00261b8cb1795ef226207ec0e2802713ea003c1ad8647079201a42ce89110f9a14ec77290ed21c60dac00886170b4e069c10d848d056257b4a45879480230f241ad853b252a1b8cb1795ef21da1674871836b0dde3f5c89881fb034616ec014801108563d1c27781751869006e009801d003e006c8f483bd001e004c898929503f6191c37181bd006e01e42f8866b050e056c04a80b5008a08fc174822b02664fe44e340458d761af40444037a26206f48f4929503f60d6c323894d069604cc052965480370ef40079131252a07ec1ad864725260d5c09a81bd003614746bc81330d76121c10680a5010a085c0ad80448037006c1a580a72ca9003e0099131252a07ec1ad86470792015c00780910e0604d40c880cb0036050401b96550476123c14380b5200640cc4379030806f056c02b8091026a44c494a81fb0322032c06b83e9001e006c08781410246026c0de8013295a0ef41ad86e3008a0a1c05a803704561ac438f40458826106cacc8214806f08441f7902d20063f748128e21006e0e4402282351752406a048c057252a44c40fd800f0be219ac1de8013003a0a1c04a815b01210256358822b00050076034801d015902460098057252a44c40fd800f0be219ac8f483bd0dc6064400d8287028a) (q (ReplayFast.packedGroup 6 0xfe2000c009002e002c002804f0002001c0ad800f283e2122007c009001a031400b934b05b6002c002804f0aba00040cd832926d205043f882790036077c031800f0126025404e80b2801f1574194801c801b002c16d801080170c8c007832300160034003800102b604ba005c00d02320b8c37d800900ba1b9c13c93390016086c16780130f2617448bb401d818a066c000800513e6236403283f50f6a2f042b7401b93e60072007c15b001d005e0ad80039dca000c178800f002e0022001c00f0646000c00380bd0091005e1919368801f3b9400781d5000e005c10e8009001704fc373800b059a11d200bc01705e2006a00bc01f002e003c06e96ba803f005ca4b800e802f002400b941f0fed005e0038a5b001e040437382cd002d003e772800f0af6003c09d8ee500121b9c00f86b5090611d200fc0090dce08640074019807a3b7a007cee50036002400f800f24fe363c089814722ea479405b83e30079003e00f801b001e006407e8049000d0066004801b2642477c193800706522cbc010917505561adc00c8025264a179406c807d00ee049a00cc2e1003100860748b4905c245d4155801980ca02da007c01f003600240078b4926d1003e00d801f064e0ca4044801d010a477c9908009001e001c9b4858701fa023c04b8021006e0062010c0090496011401685ef017201040488381035d007e191801b94b6001a00cc03d140d003618a800982b60034004801b000e507c10e94ad0f29002600d941f00120004006800700322792004c01b001a0024a568855000d00260048119003600344f2803d07da54cc29f401b801a2384a56800d000e060c004800d00361ac435d8edf01ca005400081190a7e108c2848ca309d1006e006801b150201540db401b8012003452b800d11c2000408c849d26950036191800980060a640048023001a01440028094801b00b4021400985fe001c004801f001a02c400ac541000a1512006c0090042007c14c82ff000e0a340589217110e46f48f78015001a0a0c29f819f031e386408b84d3091201b2006c0070012007c17f80b1000226f44a5941f0031002600d8283000e0084006801f06520c9c0c4829905fe21dc00a864f051a067c2a7877302be0a5c12e86d9090614246078027001254cc0508248804f1be43d48e2b09cd006e00d8023803e411a010c02118b60602010c3110606094200fc007029e054401883111811006e17f8001000e35a4a5680d4803352b40c1401580ea0c2c1818166801b001c006803901e257cc8e4887f265a0052006c00702a20a34006815b003205fca1d40198c560a340a889a9195a26b460b899910ee063c368887d10fe01d406f88c7018248a43cb84ef088611146498177090604240858d79196e067c3819533271e0d140d88908801b056c0038151033e003460b828d000e05446568c5100ea00dc368818f0db2017c65b8631249e030443e887510fe324c91491e30f2e142408e8179190e02640139655068a0d5488d858516ce16ec0388c0f05ca01e2006c28d000e00340aa8015805a05ba006c28d04ee3b6c00340098322161a003c01b00c2007c46b800915b60034028802d002a03243648035252e037411c887f003a024c0c480c50f2e16ec58d8ebd03ca001c54593a7013e0c4c0d993a903ce3cfc0bc83471661001e00f800d00360184004802d019200d411c80dd01262c6c56d85730d92001c1da863700ce2b1c328873d15390036030801f00122b6c117887523c6003457c9275160d0036030801f00122b6c469801b0a8e12e4029818500325c2c02380c88013007c00d8061001218ac00681f1160e47a458d86cf00b10036004801b0a5e007c03092a1000a2c6c76f822f10fa48a40068345105e072c595400d8a0a4b6c00684af0dce3a42004c01b0056002200fc01b0042007c0178060804323ac064401f8036018401680c9004600ac01080510036008c00f801d0b76015c0148627010a012c04d802b00c200b406486eb0d9200540038547000208e4978873505be021c2138199033621f443d81e706be0d6449488d90fea485441282f503b60134429824707d62b4c54181371a661cb2011c061003600b406486c9000e06148e280090066022a004c01b0a5e002200dc01b00462b1c030803f163618c436781f9007500fe00d8b070046006c90f8a8b158e04b4030402380c2008c016801b156250ac43a914b158e3d4c034402380362c1c0308ab10da200fc595802300b62be4147928d0b762b6c94a8b1b0b8e029202dc0230036016c5918043023d008e0c2801b160e01840118ac680d3006c5588ac704ee030c9ab801b156201840b98a9c80b701bc030801b160e2ac402d802d01864cac034847d15f211ec59586d100e601ac2dd85bf252a2c6a039c06100362c1c558805b005a030c9958875229621ec412887d242a2b1c034847d15f21c0423d8b2b00a21b4403885bb0086358c2ff948280df018400d8b071562030c995887523c62b1caf58ada80d721ec412887d242a1c040c285410cba520a034c01b00b600b459586ed00c215d45588729158e030c03d80ae80b7006c558801b00c21b4431580cc80b307e4563401b8036018402c8ab900d20bfc9b4806f158601ac980936d00a211ec55b82dd0c2a18840ae8edf00b600f405184de80df006c0348061005a) (ReplayFast.packedGroup 1 0x9001a002c9b4814100022d2493f815b0006005429f848305ba183430f801903a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31184 : (runProg 6 (evenMask 217) (s31184,get4 s31184 0) p31184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h47 h64 h78 h91 h95 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31184 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R (R Z7292 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u68 Z1016 68),(R Z4625 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R Z5310 u87 87),Z1984,Z1984⟩,⟨(R u53 Z2731 53),Z6174,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3879,(R (R Z7500 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4915 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2102 57),(R Z5538 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2901,Z6456,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z428 65),Z4166,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1505,(R (R Z5032 u79 79) u109 109),Z1505,Z1505⟩,⟨Z2267,(R Z5697 u127 127),Z2267,Z2267⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6748,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z707,(R Z4386 u93 93),Z707,Z707⟩,⟨Z1816,Z5161,Z1816,Z1816⟩,⟨Z2576,Z5860,Z2576,Z2576⟩,⟨Z3417,(R (R Z7021 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7341,(R u65 Z28 65)⟩,⟨Z1101,Z4673,Z1101,Z1101⟩,⟨Z2020,Z5360,Z2020,Z2020⟩,⟨(R u117 Z2750 117),Z6256,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z251,(R (R Z4056 u79 79) u87 87),(R (R Z7651 u64 64) u128 128),Z251⟩,⟨Z1326,(R Z4940 u79 79),Z1326,Z1326⟩,⟨(R u106 Z2177 106),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2927 57),Z6538,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4200 u87 87) u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5049 u79 79),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2287,(R Z5749 u127 127),Z2287,Z2287⟩,⟨Z3102,(R (R Z6792 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z840 65),(R Z4412 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R Z5182 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,Z5966,Z2634,Z2634⟩,⟨Z3493,(R (R Z7067 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3787,(R Z7389 u47 47),Z88⟩,⟨Z1122,Z4696,Z1122,Z1122⟩,⟨Z2046,Z5397,Z2046,Z2046⟩,⟨(R u117 Z2782 117),Z6310,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z334,(R Z4103 u79 79),(R (R (R Z7731 u47 47) u64 64) u128 128),Z334⟩,⟨(R u91 Z1375 91),(R (R Z4975 u79 79) u93 93),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2209,(R Z5581 u93 93),Z2209,Z2209⟩,⟨(R u121 Z2943 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4252 u87 87) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1700 65),Z5079,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5820 u109 109),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3204,(R (R Z6878 u46 46) u47 47),Z3204,Z3204⟩⟩,⟨⟨Z903,Z4497,Z903,Z903⟩,⟨(R u117 Z1907 117),(R (R Z5207 u87 87) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2670,Z6030,Z2670,Z2670⟩,⟨Z3570,(R (R Z7127 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3831,Z7447,(R u68 Z160 68)⟩,⟨(R Z1207 u32 32),Z4722,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2067,Z5415,Z2067,Z2067⟩,⟨(R u53 Z2820 53),Z6364,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4126,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5005 u79 79),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2234,Z5678,Z2234,Z2234⟩,⟨(R u121 Z2979 121),(R Z6702 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4292,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1770,(R Z5111 u93 93),Z1770,Z1770⟩,⟨Z2493,Z5839,Z2493,Z2493⟩,⟨Z3341,(R Z6929 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z978 4),Z4548,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1959,(R Z5266 u87 87),Z1959,Z1959⟩,⟨Z2705,Z6110,Z2705,Z2705⟩,⟨Z3639,(R (R Z7187 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R Z7303 u46 46),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),(R Z4637 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2003 u47 47),(R (R Z5332 u93 93) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2737 117),Z6210,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3883,(R (R Z7530 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1302,(R Z4919 u79 79),Z1302,Z1302⟩,⟨(R u121 Z2123 121),(R (R Z5551 u93 93) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,Z6486,Z2908,Z2908⟩⟩,⟨⟨Z440,Z4177,Z440,Z440⟩,⟨Z1509,(R Z5036 u79 79),Z1509,Z1509⟩,⟨(R u106 Z2271 106),Z5703,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3073 u64 64),Z6766,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4392 u93 93) u109 109),Z758,Z758⟩,⟨(R u4 Z1825 4),(R Z5166 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2583,Z5864,Z2583,Z2583⟩,⟨Z3425,(R (R Z7031 u46 46) u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7350 u47 47),(R u65 Z32 65)⟩,⟨Z1105,Z4678,Z1105,Z1105⟩,⟨Z2025,(R Z5365 u109 109),Z2025,Z2025⟩,⟨(R u53 Z2754 53),(R Z6278 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4065 u79 79) u93 93),(R (R Z7677 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1334,(R Z4946 u79 79),Z1334,Z1334⟩,⟨(R u106 Z2181 106),(R Z5569 u93 93),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2931 121),(R Z6556 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4218 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5054 u79 79),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5792 u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6828 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,(R (R Z4417 u93 93) u127 127),Z859,Z859⟩,⟨(R u68 Z1862 68),Z5187,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2645,Z5986,Z2645,Z2645⟩,⟨Z3503,Z7077,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3799,(R (R Z7397 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,Z4700,Z1126,Z1126⟩,⟨Z2053,(R Z5402 u127 127),Z2053,Z2053⟩,⟨(R u117 Z2786 117),Z6330,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4112 u79 79),(R (R Z7758 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z4991 u79 79),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2216,(R (R Z5585 u93 93) u127 127),Z2216,Z2216⟩,⟨(R u57 Z2947 57),Z6666,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4265,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1734 u42 42),Z5083,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2472,(R Z5826 u109 109),Z2472,Z2472⟩,⟨(R Z3208 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z914,Z4506,Z914,Z914⟩,⟨Z1924,(R (R (R Z5227 u87 87) u93 93) u109 109),Z1924,Z1924⟩,⟨Z2681,Z6062,Z2681,Z2681⟩,⟨Z3586,(R (R Z7136 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3854,(R (R Z7467 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u96 Z1222 96),(R Z4726 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2072,(R Z5523 u93 93),Z2072,Z2072⟩,⟨(R u117 Z2835 117),(R Z6390 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4136 u93 93),(R (R Z7827 u46 46) u47 47),(R u68 Z379 68)⟩,⟨(R u96 Z1432 96),(R Z5010 u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2239,(R Z5684 u109 109),Z2239,Z2239⟩,⟨Z2999,Z6715,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z657 14),Z4301,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1788,Z5127,Z1788,Z1788⟩,⟨Z2502,Z5844,Z2502,Z2502⟩,⟨Z3355,Z6940,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z986 4),Z4596,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1965,(R (R Z5288 u87 87) u109 109),Z1965,Z1965⟩,⟨Z2713,Z6126,Z2713,Z2713⟩,⟨Z3645,(R (R Z7201 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R Z7316 u46 46),(R u65 Z20 65)⟩,⟨Z1076,(R Z4642 u109 109),Z1076,Z1076⟩,⟨Z2008,(R Z5336 u93 93),Z2008,Z2008⟩,⟨(R u117 Z2741 117),Z6226,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3907 u87 87),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1310,(R (R Z4928 u79 79) u87 87),Z1310,Z1310⟩,⟨(R u106 Z2166 106),(R Z5557 u93 93),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2914 57),Z6494,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4182,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u14 Z1519 14),(R (R Z5041 u79 79) u127 127),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2275,(R Z5707 u127 127),Z2275,Z2275⟩,⟨Z3086,(R Z6776 u47 47),Z3086,Z3086⟩⟩,⟨⟨Z765,(R Z4398 u93 93),Z765,Z765⟩,⟨(R u4 Z1833 4),(R Z5170 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,(R Z5868 u127 127),Z2602,Z2602⟩,⟨Z3451,Z7038,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,Z7356,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,Z4683,Z1113,Z1113⟩,⟨Z2029,Z5386,Z2029,Z2029⟩,⟨(R u53 Z2758 53),Z6286,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R Z4080 u79 79),(R (R Z7687 u64 64) u128 128),Z281⟩,⟨Z1338,(R (R Z4951 u79 79) u127 127),Z1338,Z1338⟩,⟨(R u106 Z2185 106),(R Z5573 u93 93),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2935 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4233 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1649 96),(R Z5064 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u106 Z2386 106),(R Z5801 u127 127),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6844 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z879,Z4470,Z879,Z879⟩,⟨Z1871,(R Z5191 u127 127),Z1871,Z1871⟩,⟨Z2660,Z6010,Z2660,Z2660⟩,⟨Z3531,Z7085,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3808,(R (R Z7410 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1141,(R Z4705 u127 127),Z1141,Z1141⟩,⟨Z2058,Z5406,Z2058,Z2058⟩,⟨Z2806,(R Z6340 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),(R Z4116 u79 79),(R Z7764 u46 46),(R u4 Z351 4)⟩,⟨Z1394,(R Z4996 u79 79),Z1394,Z1394⟩,⟨Z2222,Z5659,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R Z6678 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z603 14),Z4278,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1744,(R Z5087 u127 127),Z1744,Z1744⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5831 u109 109) u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z6907,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4521 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1946 u46 46),(R (R Z5231 u87 87) u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2693,(R Z6090 u47 47),Z2693,Z2693⟩,⟨Z3594,(R (R Z7162 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3866,Z7477,(R u68 Z168 68)⟩,⟨(R u96 Z1228 96),(R Z4731 u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2078,(R Z5527 u93 93),Z2078,Z2078⟩,⟨Z2878,Z6402,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z395 1),Z4146,(R (R Z7836 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u96 Z1438 96),(R Z5023 u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2247,Z5688,Z2247,Z2247⟩,⟨(R u57 Z3010 57),(R (R Z6730 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4308,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1797,Z5133,Z1797,Z1797⟩,⟨(R Z2506 u128 128),(R Z5849 u127 127),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3382,Z6949,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z999 68),Z4608,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1970,(R Z5295 u87 87),Z1970,Z1970⟩,⟨Z2717,Z6150,Z2717,Z2717⟩,⟨Z3671,(R Z7274 u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7331 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1093,(R (R Z4648 u109 109) u127 127),Z1093,Z1093⟩,⟨Z2012,Z5354,Z2012,Z2012⟩,⟨(R u117 Z2745 117),Z6236,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,Z3966,(R (R Z7596 u64 64) u128 128),Z228⟩,⟨Z1319,(R (R Z4934 u79 79) u87 87),Z1319,Z1319⟩,⟨(R u106 Z2173 106),(R (R Z5561 u93 93) u109 109),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2920 57),(R Z6521 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z515,(R Z4188 u127 127),Z515,Z515⟩,⟨(R u96 Z1541 96),(R Z5045 u79 79),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u106 Z2281 106),(R Z5737 u127 127),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3098,Z6783,Z3098,Z3098⟩⟩,⟨⟨(R u96 Z803 96),(R Z4406 u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1838 4),Z5176,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2610,(R Z5872 u127 127),Z2610,Z2610⟩,⟨Z3458,Z7058,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3782,(R (R Z7361 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,(R Z4690 u127 127),Z1118,Z1118⟩,⟨Z2035,(R Z5393 u109 109),Z2035,Z2035⟩,⟨(R u53 Z2762 53),Z6294,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z303,(R Z4098 u79 79),(R (R Z7722 u64 64) u128 128),Z303⟩,⟨(R u91 Z1370 91),(R (R (R Z4971 u79 79) u93 93) u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2189,(R Z5577 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z6630,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4244 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1689 65),(R (R Z5072 u87 87) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z5814,Z2432,Z2432⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6865 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z890,Z4489,Z890,Z890⟩,⟨(R u53 Z1888 53),(R (R Z5200 u87 87) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2665,(R Z6020 u47 47),Z2665,Z2665⟩,⟨Z3550,(R (R Z7094 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,(R (R Z7433 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1182,(R Z4717 u127 127),Z1182,Z1182⟩,⟨Z2062,(R Z5411 u127 127),Z2062,Z2062⟩,⟨(R u53 Z2810 53),Z6350,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4120 u79 79) u127 127),Z7803,(R u68 Z365 68)⟩,⟨(R Z1420 u32 32),(R Z5000 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2226,(R Z5672 u109 109),Z2226,Z2226⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6690 u46 46) u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4284 u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u106 Z1752 106),(R (R Z5107 u93 93) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2485,(R Z5835 u109 109),Z2485,Z2485⟩,⟨Z3321,Z6917,Z3321,Z3321⟩⟩,⟨⟨(R Z966 u87 87),Z4541,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1950 u46 46),(R Z5249 u87 87),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2699,(R (R Z6099 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3620,(R (R Z7172 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3875,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4909 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2082,(R (R Z5531 u93 93) u127 127),Z2082,Z2082⟩,⟨(R Z2884 u64 64),Z6442,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4158 u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R Z1471 u31 31),(R (R Z5028 u79 79) u127 127),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2263 u42 42),Z5693,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z3028 121),Z6736,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z4374 u93 93),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1808,(R Z5137 u127 127),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5855,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3390,(R (R Z6981 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z1010 68),Z4614,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1974,(R Z5305 u87 87),Z1974,Z1974⟩,⟨(R u53 Z2724 53),Z6162,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3680,(R (R Z7282 u64 64) u128 128),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7297,(R u1 Z7 1)⟩,⟨Z1023,(R Z4626 u109 109),Z1023,Z1023⟩,⟨Z1990,(R (R Z5312 u87 87) u127 127),Z1990,Z1990⟩,⟨(R u53 Z2732 53),Z6182,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3880,Z7502,(R u1 Z186 1)⟩,⟨Z1288,(R Z4916 u79 79),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5539 u93 93),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2904,Z6470,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z430 65),Z4169,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u14 Z1506 14),(R (R Z5033 u79 79) u109 109),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2268 u42 42),Z5698,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3052,Z6749,Z3052,Z3052⟩⟩,⟨⟨Z710,(R Z4388 u93 93),Z710,Z710⟩,⟨Z1817,Z5163,Z1817,Z1817⟩,⟨Z2580,(R Z5861 u127 127),Z2580,Z2580⟩,⟨Z3420,(R (R Z7026 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z7342 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1102,Z4674,Z1102,Z1102⟩,⟨Z2021,Z5361,Z2021,Z2021⟩,⟨(R u117 Z2751 117),Z6266,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z258,(R Z4057 u79 79),(R (R Z7666 u64 64) u128 128),Z258⟩,⟨Z1328,(R Z4943 u79 79),Z1328,Z1328⟩,⟨(R u106 Z2178 106),(R Z5566 u93 93),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2928 57),Z6542,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,(R Z4206 u87 87),Z546,Z546⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z5050 u79 79) u127 127),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2293,Z5750,Z2293,Z2293⟩,⟨(R Z3103 u128 128),Z6796,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4413 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z5183,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,Z5970,Z2635,Z2635⟩,⟨Z3498,Z7071,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3789,(R (R Z7392 u46 46) u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1123,Z4697,Z1123,Z1123⟩,⟨Z2047,Z5399,Z2047,Z2047⟩,⟨(R u117 Z2783 117),Z6318,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4104 u79 79),(R (R Z7747 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u91 Z1376 91),(R (R Z4976 u79 79) u93 93),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2210 u47 47),(R Z5582 u93 93),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2944 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4257 u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1706,(R Z5080 u109 109),Z1706,Z1706⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5822 u109 109) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨(R Z3205 u128 128),(R Z6879 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z908,Z4498,Z908,Z908⟩,⟨(R u117 Z1909 117),(R (R Z5223 u87 87) u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2671,Z6038,Z2671,Z2671⟩,⟨Z3581,Z7131,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,Z7448,(R u68 Z161 68)⟩,⟨(R Z1208 u32 32),Z4723,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2068,(R Z5416 u127 127),Z2068,Z2068⟩,⟨(R u53 Z2821 53),Z6370,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4128,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5007 u79 79),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2236,(R Z5679 u127 127),Z2236,Z2236⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4293,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1776,(R Z5112 u93 93),Z1776,Z1776⟩,⟨Z2495,Z5840,Z2495,Z2495⟩,⟨Z3351,Z6930,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z980 4),(R Z4552 u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1961,(R (R Z5277 u87 87) u109 109),Z1961,Z1961⟩,⟨Z2706,Z6114,Z2706,Z2706⟩,⟨Z3641,Z7191,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R Z7304 u47 47),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R Z4638 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2004,(R Z5333 u93 93),Z2004,Z2004⟩,⟨(R u117 Z2738 117),Z6214,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3884,(R (R Z7545 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1303,(R (R Z4920 u79 79) u127 127),Z1303,Z1303⟩,⟨(R u121 Z2125 121),(R Z5552 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2909 u128 128),(R (R Z6489 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z452 14),Z4178,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u14 Z1510 14),(R Z5037 u79 79),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u106 Z2272 106),(R Z5704 u127 127),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3074 u64 64),Z6769,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z759 14),(R Z4393 u93 93),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u4 Z1827 4),(R Z5167 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,(R Z5865 u127 127),Z2585,Z2585⟩,⟨Z3427,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,(R (R Z7352 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1107,Z4680,Z1107,Z1107⟩,⟨Z2026,Z5369,Z2026,Z2026⟩,⟨(R u53 Z2755 53),(R Z6280 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4066 u79 79) u93 93),(R (R Z7681 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1335,(R Z4948 u79 79),Z1335,Z1335⟩,⟨(R u106 Z2182 106),(R Z5570 u93 93),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2932 121),(R Z6558 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4220 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1643 96),(R (R Z5055 u79 79) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2320 u46 46),(R Z5793 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6835 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,(R (R Z4418 u93 93) u127 127),Z864,Z864⟩,⟨(R u68 Z1863 68),Z5188,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2646,Z5990,Z2646,Z2646⟩,⟨Z3505,(R Z7078 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3801,Z7399,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,Z4701,Z1127,Z1127⟩,⟨Z2055,Z5403,Z2055,Z2055⟩,⟨(R u117 Z2787 117),(R Z6334 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4113 u79 79),(R Z7759 u46 46),(R u4 Z345 4)⟩,⟨(R u95 (R u91 Z1385 91) 95),(R Z4993 u79 79),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨Z2219,(R (R Z5586 u93 93) u127 127),Z2219,Z2219⟩,⟨(R u57 Z2948 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4266,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1735,Z5084,Z1735,Z1735⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5827 u109 109) u127 127),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3209,Z6885,Z3209,Z3209⟩⟩,⟨⟨Z915,Z4508,Z915,Z915⟩,⟨Z1931,(R (R Z5228 u87 87) u93 93),Z1931,Z1931⟩,⟨Z2684,Z6074,Z2684,Z2684⟩,⟨Z3589,(R Z7148 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3859,(R Z7470 u46 46),(R u68 Z165 68)⟩,⟨(R u96 Z1223 96),(R Z4728 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2073,(R (R Z5524 u93 93) u109 109),Z2073,Z2073⟩,⟨(R u117 Z2844 117),Z6394,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,Z4141,(R (R (R Z7829 u46 46) u64 64) u128 128),Z387⟩,⟨(R u96 Z1433 96),(R (R Z5011 u79 79) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2240,(R Z5685 u109 109),Z2240,Z2240⟩,⟨(R u57 Z3000 57),Z6716,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4302,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1789,Z5129,Z1789,Z1789⟩,⟨(R Z2503 u128 128),(R Z5846 u127 127),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3357,(R Z6942 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z987 4),Z4600,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1966,(R (R Z5289 u87 87) u109 109),Z1966,Z1966⟩,⟨Z2714,Z6130,Z2714,Z2714⟩,⟨Z3647,(R (R Z7237 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R Z7317 u47 47),(R u65 Z21 65)⟩,⟨Z1087,(R Z4643 u109 109),Z1087,Z1087⟩,⟨Z2009,(R Z5337 u93 93),Z2009,Z2009⟩,⟨(R u117 Z2742 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3910,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1313,(R (R (R Z4929 u79 79) u87 87) u109 109),Z1313,Z1313⟩,⟨(R u106 Z2167 106),(R (R Z5558 u93 93) u127 127),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2916 57),Z6506,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4184,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u14 Z1520 14),(R Z5042 u79 79),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2278,(R Z5729 u109 109),Z2278,Z2278⟩,⟨Z3087,(R (R Z6778 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u14 Z771 14),(R Z4400 u93 93),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u4 Z1834 4),(R (R Z5171 u109 109) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2607,Z5869,Z2607,Z2607⟩,⟨Z3454,Z7042,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,Z7357,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,Z4685,Z1114,Z1114⟩,⟨Z2030,Z5388,Z2030,Z2030⟩,⟨(R u53 Z2759 53),(R (R Z6289 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z291,(R Z4088 u79 79),(R Z7693 u46 46),Z291⟩,⟨Z1339,(R (R Z4967 u79 79) u93 93),Z1339,Z1339⟩,⟨(R u106 Z2186 106),(R Z5574 u93 93),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2936 121),(R (R Z6568 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4236 u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5065 u87 87) u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2388,(R Z5806 u127 127),Z2388,Z2388⟩,⟨Z3158,(R Z6845 u47 47),Z3158,Z3158⟩⟩,⟨⟨Z882,Z4478,Z882,Z882⟩,⟨(R u53 Z1874 53),(R Z5192 u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2661,(R Z6014 u46 46),Z2661,Z2661⟩,⟨Z3533,Z7087,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3809,(R (R Z7422 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R Z1151 u31 31),(R Z4706 u127 127),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2059,(R Z5407 u127 127),Z2059,Z2059⟩,⟨(R u53 Z2807 53),Z6342,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4117 u79 79) u127 127),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4997 u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2223,Z5660,Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z6682,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4280,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u106 Z1746 106),(R Z5103 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2481,(R Z5832 u109 109),Z2481,Z2481⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z6913 u46 46),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z940,Z4529,Z940,Z940⟩,⟨Z1947,(R (R Z5232 u87 87) u93 93),Z1947,Z1947⟩,⟨Z2694,(R Z6092 u47 47),Z2694,Z2694⟩,⟨Z3595,(R (R Z7167 u46 46) u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3868,(R (R Z7478 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R Z1231 u87 87),(R Z4732 u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2079,(R Z5528 u93 93),Z2079,Z2079⟩,⟨(R Z2880 u64 64),Z6406,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4154,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u96 Z1439 96),(R Z5025 u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2248,Z5689,Z2248,Z2248⟩,⟨(R u57 Z3011 57),Z6732,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4310 u127 127),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1799,Z5134,Z1799,Z1799⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5850,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,(R (R Z6958 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1002 68),Z4609,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1971,(R (R Z5297 u87 87) u127 127),Z1971,Z1971⟩,⟨Z2718,(R Z6154 u46 46),Z2718,Z2718⟩,⟨Z3674,(R Z7275 u47 47),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7333,(R u65 Z25 65)⟩,⟨Z1097,Z4649,Z1097,Z1097⟩,⟨Z2013,(R Z5355 u109 109),Z2013,Z2013⟩,⟨(R u117 Z2747 117),Z6238,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4049 u79 79),(R (R Z7622 u64 64) u128 128),(R u14 Z242 14)⟩,⟨Z1320,(R (R Z4935 u79 79) u87 87),Z1320,Z1320⟩,⟨(R u106 Z2174 106),(R (R Z5562 u93 93) u109 109),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2921 57),Z6526,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4190 u87 87),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1544,(R (R Z5046 u79 79) u127 127),Z1544,Z1544⟩,⟨(R u106 Z2282 106),Z5740,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3099 u128 128),Z6787,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4408 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1848 68),(R Z5177 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,Z5954,Z2611,Z2611⟩,⟨Z3462,Z7062,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3783,(R Z7373 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,(R Z4692 u127 127),Z1119,Z1119⟩,⟨Z2036,(R Z5394 u109 109),Z2036,Z2036⟩,⟨(R u53 Z2763 53),Z6298,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4100 u79 79),(R Z7723 u46 46),(R (R Z328 u79 79) u87 87)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R (R Z4972 u79 79) u93 93),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨Z2197,(R Z5578 u93 93),Z2197,Z2197⟩,⟨(R u121 Z2940 121),(R Z6642 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4246 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1692 65),(R Z5074 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5816 u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z895,Z4490,Z895,Z895⟩,⟨(R u53 Z1891 53),(R Z5201 u87 87),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2666,Z6022,Z2666,Z2666⟩,⟨Z3563,(R Z7114 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3828,Z7439,(R u4 Z156 4)⟩,⟨Z1183,(R Z4718 u127 127),Z1183,Z1183⟩,⟨Z2064,Z5412,Z2064,Z2064⟩,⟨(R u53 Z2817 53),Z6354,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4122 u87 87),Z7806,(R u68 Z366 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5001 u79 79) u127 127),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2228,Z5673,Z2228,Z2228⟩,⟨(R u121 Z2976 121),(R Z6694 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),Z4285,(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u106 Z1755 106),(R Z5108 u93 93),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2487,(R (R Z5836 u109 109) u127 127),Z2487,Z2487⟩,⟨Z3327,Z6918,Z3327,Z3327⟩⟩,⟨⟨Z970,Z4542,Z970,Z970⟩,⟨Z1952,(R (R Z5257 u87 87) u127 127),Z1952,Z1952⟩,⟨Z2700,(R (R Z6100 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3632,Z7173,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3876,(R (R Z7488 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),(R Z4910 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R Z5535 u93 93),Z2083,Z2083⟩,⟨Z2891,(R (R Z6446 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z422 65),(R Z4160 u109 109),(R Z7846 u47 47),(R u65 Z422 65)⟩,⟨Z1472,(R (R Z5029 u79 79) u109 109),Z1472,Z1472⟩,⟨(R Z2264 u42 42),Z5694,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6738,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4376 u93 93),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1813,(R Z5140 u109 109),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5856 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,(R (R Z6991 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4618 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,(R Z5307 u87 87),Z1975,Z1975⟩,⟨(R u53 Z2725 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3683,(R (R Z7287 u46 46) u47 47),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z7301,(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),(R Z4629 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1998 u47 47),(R Z5328 u93 93),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2735 53),Z6190,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3881,(R (R Z7511 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1299,(R Z4917 u79 79),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5540 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2906 u128 128),(R Z6478 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4170,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1507,(R (R Z5034 u79 79) u109 109),Z1507,Z1507⟩,⟨(R u106 Z2269 106),Z5699,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3066,(R Z6760 u46 46),Z3066,Z3066⟩⟩,⟨⟨Z716,(R (R Z4389 u93 93) u109 109),Z716,Z716⟩,⟨Z1818,(R Z5164 u127 127),Z1818,Z1818⟩,⟨Z2581,(R Z5862 u127 127),Z2581,Z2581⟩,⟨Z3422,(R Z7027 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7343,(R u65 Z30 65)⟩,⟨Z1103,Z4676,Z1103,Z1103⟩,⟨Z2023,(R Z5362 u127 127),Z2023,Z2023⟩,⟨(R u117 Z2752 117),Z6270,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z264,(R Z4058 u79 79),(R (R Z7672 u64 64) u128 128),Z264⟩,⟨Z1329,(R (R Z4944 u79 79) u109 109),Z1329,Z1329⟩,⟨(R u106 Z2179 106),(R Z5567 u93 93),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2929 57),Z6546,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4210 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5052 u79 79),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5752 u127 127),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3104 u128 128),Z6798,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4414 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),Z5184,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z5974,Z2639,Z2639⟩,⟨Z3500,Z7072,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3791,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1124,Z4698,Z1124,Z1124⟩,⟨Z2050,Z5400,Z2050,Z2050⟩,⟨(R u117 Z2784 117),Z6322,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4108 u79 79),(R Z7750 u46 46),(R u4 Z339 4)⟩,⟨(R u91 Z1377 91),(R (R Z4977 u79 79) u93 93),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2212 u47 47),(R (R Z5583 u93 93) u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2945 121),Z6654,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4258 u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,Z5081,Z1712,Z1712⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5823 u109 109),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨(R Z3206 u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z911,Z4501,Z911,Z911⟩,⟨(R u117 Z1913 117),(R (R Z5224 u87 87) u93 93),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2675,Z6042,Z2675,Z2675⟩,⟨Z3582,(R Z7133 u46 46),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3837,(R Z7449 u46 46),(R u68 Z162 68)⟩,⟨(R u96 Z1219 96),Z4724,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2070,(R Z5417 u127 127),Z2070,Z2070⟩,⟨(R u53 Z2822 53),(R Z6386 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4133 u93 93),(R (R Z7817 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u91 Z1430 91),(R Z5008 u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2237,(R Z5681 u109 109),Z2237,Z2237⟩,⟨(R u121 Z2981 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4297,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1782,(R Z5113 u93 93),Z1782,Z1782⟩,⟨Z2498,(R Z5842 u127 127),Z2498,Z2498⟩,⟨Z3352,(R (R Z6931 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z982 4),(R Z4589 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1963,(R Z5283 u87 87),Z1963,Z1963⟩,⟨Z2709,Z6118,Z2709,Z2709⟩,⟨Z3642,(R Z7198 u46 46),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R (R Z7306 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),(R Z4640 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2005,(R Z5334 u93 93),Z2005,Z2005⟩,⟨(R u117 Z2739 117),(R Z6222 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3885,(R (R Z7556 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1305,(R (R Z4921 u79 79) u87 87),Z1305,Z1305⟩,⟨(R u106 Z2163 106),(R Z5555 u93 93),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2910 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z464 u42 42),Z4180,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u14 Z1517 14),(R Z5038 u79 79),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2273,Z5705,Z2273,Z2273⟩,⟨(R Z3077 u64 64),Z6774,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u14 Z760 14),(R Z4396 u93 93),(R u14 Z760 14),(R u14 Z760 14)⟩,⟨(R u4 Z1828 4),(R Z5168 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2598,Z5866,Z2598,Z2598⟩,⟨Z3428,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7354,(R u65 Z34 65)⟩,⟨Z1108,Z4681,Z1108,Z1108⟩,⟨Z2027,Z5370,Z2027,Z2027⟩,⟨(R u53 Z2756 53),(R Z6282 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4068 u79 79) u93 93),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1336,(R Z4949 u79 79),Z1336,Z1336⟩,⟨(R u106 Z2183 106),(R (R Z5571 u93 93) u127 127),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2933 121),(R Z6560 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4222 u87 87) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1644 96),(R (R Z5056 u79 79) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2321 u47 47),(R Z5794 u109 109),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6838 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z866,(R (R Z4419 u93 93) u127 127),Z866,Z866⟩,⟨(R u68 Z1864 68),(R Z5189 u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2647,Z6002,Z2647,Z2647⟩,⟨Z3527,(R Z7079 u47 47),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3803,Z7401,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,Z4702,Z1128,Z1128⟩,⟨Z2056,Z5404,Z2056,Z2056⟩,⟨(R u117 Z2788 117),(R Z6336 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4114 u79 79),(R (R Z7762 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R (R Z4994 u79 79) u109 109),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2220,Z5654,Z2220,Z2220⟩,⟨(R u57 Z2950 57),(R (R Z6672 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,Z4268,Z599,Z599⟩,⟨(R Z1736 u42 42),Z5085,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5828 u109 109),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6898 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z916,(R Z4510 u127 127),Z916,Z916⟩,⟨Z1937,(R (R Z5229 u87 87) u93 93),Z1937,Z1937⟩,⟨Z2690,Z6078,Z2690,Z2690⟩,⟨Z3591,(R (R Z7151 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3860,(R (R Z7473 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1224,(R Z4729 u127 127),Z1224,Z1224⟩,⟨Z2076,(R Z5525 u93 93),Z2076,Z2076⟩,⟨Z2859,(R (R Z6398 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),Z4142,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1435,(R (R Z5021 u79 79) u109 109),Z1435,Z1435⟩,⟨Z2241,(R (R Z5686 u109 109) u127 127),Z2241,Z2241⟩,⟨(R u57 Z3001 57),Z6725,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4305,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1790,(R Z5130 u109 109),Z1790,Z1790⟩,⟨(R Z2504 u128 128),Z5847,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3359,(R Z6943 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z989 4),Z4602,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,(R (R Z5290 u87 87) u109 109),Z1968,Z1968⟩,⟨Z2715,Z6142,Z2715,Z2715⟩,⟨Z3649,(R Z7253 u46 46),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R (R Z7319 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1088,(R Z4644 u109 109),Z1088,Z1088⟩,⟨Z2010,(R Z5338 u93 93),Z2010,Z2010⟩,⟨(R u117 Z2743 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3950,(R (R Z7577 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1316,(R (R Z4930 u79 79) u87 87),Z1316,Z1316⟩,⟨(R u106 Z2169 106),(R (R Z5559 u93 93) u109 109),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2917 57),Z6510,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4185 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1537 96),(R Z5043 u79 79),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u106 Z2279 106),(R Z5730 u109 109),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3092,Z6779,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z773 14),(R Z4402 u93 93),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u4 Z1836 4),Z5174,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2608,(R Z5870 u127 127),Z2608,Z2608⟩,⟨Z3455,(R (R Z7052 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,(R Z7358 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,Z4686,Z1115,Z1115⟩,⟨Z2032,(R Z5390 u109 109),Z2032,Z2032⟩,⟨(R u53 Z2760 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z301,(R (R Z4092 u79 79) u109 109),(R (R Z7696 u64 64) u128 128),Z301⟩,⟨Z1340,(R (R Z4968 u79 79) u93 93),Z1340,Z1340⟩,⟨(R u106 Z2187 106),(R Z5575 u93 93),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2937 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4238 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,(R Z5070 u87 87),Z1659,Z1659⟩,⟨(R u106 Z2391 106),Z5812,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z885,(R Z4481 u109 109),Z885,Z885⟩,⟨(R u53 Z1879 53),(R (R Z5194 u87 87) u93 93),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2662,(R Z6016 u46 46),Z2662,Z2662⟩,⟨Z3534,(R Z7091 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,Z7428,(R u4 Z152 4)⟩,⟨(R Z1153 u31 31),Z4713,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2060,Z5408,Z2060,Z2060⟩,⟨(R u53 Z2808 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4118 u79 79) u127 127),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R Z1418 u27 27),(R Z4998 u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2224,Z5661,Z2224,Z2224⟩,⟨(R u121 Z2973 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z615,(R Z4281 u109 109),Z615,Z615⟩,⟨(R u106 Z1749 106),(R Z5104 u93 93),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2482,(R Z5833 u109 109),Z2482,Z2482⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z6914 u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R Z941 u27 27),Z4533,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1948 u46 46),(R (R Z5233 u87 87) u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2695,(R (R Z6097 u64 64) u128 128),Z2695,Z2695⟩,⟨Z3596,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3873,(R (R Z7483 u46 46) u47 47),(R u68 Z170 68)⟩,⟨Z1235,(R Z4905 u79 79),Z1235,Z1235⟩,⟨Z2080,(R Z5529 u93 93),Z2080,Z2080⟩,⟨(R Z2881 u64 64),Z6422,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4156,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1469 u31 31),(R Z5026 u79 79),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2250,Z5690,Z2250,Z2250⟩,⟨(R u57 Z3013 57),Z6733,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4312 u127 127),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1802,Z5135,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5851 u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,(R (R Z6970 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1006 68),Z4610,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1972,(R Z5303 u87 87),Z1972,Z1972⟩,⟨(R u53 Z2721 53),(R Z6156 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R (R Z7277 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7339 u46 46),(R u65 Z26 65)⟩,⟨Z1098,Z4652,Z1098,Z1098⟩,⟨Z2014,Z5358,Z2014,Z2014⟩,⟨(R u117 Z2748 117),Z6250,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4052 u79 79),(R (R Z7632 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1322,(R (R (R Z4936 u79 79) u87 87) u127 127),Z1322,Z1322⟩,⟨(R u106 Z2175 106),(R (R Z5563 u93 93) u109 109),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2922 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4197 u87 87) u93 93),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z5047 u79 79),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R u106 Z2284 106),Z5741,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3100 u128 128),Z6788,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4409 u93 93),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1851 68),Z5179,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z5958,Z2613,Z2613⟩,⟨Z3471,(R Z7064 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,(R (R Z7376 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1120,Z4693,Z1120,Z1120⟩,⟨Z2038,(R Z5395 u109 109),Z2038,Z2038⟩,⟨(R u117 Z2780 117),Z6302,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4101 u79 79),(R (R Z7727 u46 46) u47 47),(R Z329 u79 79)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R (R Z4973 u79 79) u93 93),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨Z2198,(R Z5579 u93 93),Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R Z6644 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4248 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1694 65),Z5076,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5817 u109 109),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3183 u46 46),(R Z6874 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z897,Z4493,Z897,Z897⟩,⟨(R u117 Z1900 117),(R Z5204 u87 87),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2667,(R (R Z6026 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3566,(R (R Z7117 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3829,(R Z7441 u47 47),(R u4 Z158 4)⟩,⟨Z1186,(R Z4719 u127 127),Z1186,Z1186⟩,⟨Z2065,Z5413,Z2065,Z2065⟩,⟨(R u53 Z2818 53),Z6358,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4124 u87 87),(R (R Z7807 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u91 Z1424 91),(R Z5003 u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2232,Z5676,Z2232,Z2232⟩,⟨(R u121 Z2977 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z4289,(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1761,(R Z5109 u93 93),Z1761,Z1761⟩,⟨Z2489,(R (R Z5837 u109 109) u127 127),Z2489,Z2489⟩,⟨Z3331,Z6922,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z973 4),Z4544,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,(R (R Z5260 u87 87) u109 109),Z1954,Z1954⟩,⟨Z2703,Z6102,Z2703,Z2703⟩,⟨Z3633,Z7178,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3877,Z7491,(R u68 Z174 68)⟩,⟨(R u121 Z1271 121),(R (R Z4913 u79 79) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z5536 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2895,(R (R Z6448 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),Z4164,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1473 u31 31),(R (R Z5030 u79 79) u109 109),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2265 u42 42),Z5695,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z3039 121),(R Z6744 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z4380 u93 93),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1814,Z5144,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5858,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R (R Z7000 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4621 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1976,(R Z5308 u87 87),Z1976,Z1976⟩,⟨(R u53 Z2728 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3684,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7302,(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),(R Z4633 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2001 u47 47),(R Z5329 u93 93),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2736 53),Z6206,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3882,(R (R Z7521 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1300,(R Z4918 u79 79),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5541 u93 93) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2907 u128 128),(R Z6482 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z436,Z4174,Z436,Z436⟩,⟨(R u14 Z1508 14),(R (R (R Z5035 u79 79) u109 109) u127 127),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u106 Z2270 106),Z5702,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3072,Z6764,Z3072,Z3072⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R Z4390 u93 93) u109 109),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u4 Z1822 4),(R Z5165 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,Z5863,Z2582,Z2582⟩,⟨Z3424,(R (R Z7030 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7349 u46 46),(R u65 Z31 65)⟩,⟨Z1104,Z4677,Z1104,Z1104⟩,⟨Z2024,Z5364,Z2024,Z2024⟩,⟨Z2753,Z6274,Z2753,Z2753⟩⟩,⟨⟨Z270,(R Z4060 u79 79),(R Z7675 u47 47),Z270⟩,⟨Z1331,(R Z4945 u79 79),Z1331,Z1331⟩,⟨(R u106 Z2180 106),(R Z5568 u93 93),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2930 121),Z6550,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4212 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5053 u79 79) u127 127),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5790 u109 109),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3105,(R (R Z6805 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z851 65),(R Z4416 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z5186 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2644,Z5978,Z2644,Z2644⟩,⟨Z3501,Z7076,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,Z4699,Z1125,Z1125⟩,⟨Z2052,Z5401,Z2052,Z2052⟩,⟨(R u117 Z2785 117),Z6326,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4109 u79 79),(R (R Z7753 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R (R (R Z4978 u79 79) u93 93) u127 127),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R Z2215 u47 47),(R Z5584 u93 93),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2946,(R Z6662 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),(R Z4260 u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1724,Z5082,Z1724,Z1724⟩,⟨Z2454,(R Z5824 u109 109),Z2454,Z2454⟩,⟨(R Z3207 u128 128),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z913,Z4502,Z913,Z913⟩,⟨(R Z1919 u109 109),(R (R Z5226 u87 87) u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2677,Z6054,Z2677,Z2677⟩,⟨Z3585,(R Z7134 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3840,(R (R Z7452 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1221,(R Z4725 u127 127),Z1221,Z1221⟩,⟨Z2071,(R Z5521 u93 93),Z2071,Z2071⟩,⟨(R u117 Z2833 117),(R Z6389 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4134 u93 93),(R (R Z7822 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u96 Z1431 96),(R Z5009 u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2238,(R Z5683 u109 109),Z2238,Z2238⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u14 Z655 14),Z4298,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1787,(R (R Z5114 u93 93) u127 127),Z1787,Z1787⟩,⟨(R Z2501 u128 128),Z5843,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z984 4),Z4594,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1964,(R (R Z5286 u87 87) u109 109),Z1964,Z1964⟩,⟨Z2710,Z6122,Z2710,Z2710⟩,⟨Z3644,(R Z7199 u47 47),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,Z7310,(R u1 Z18 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4641 u109 109),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2007,(R Z5335 u93 93),Z2007,Z2007⟩,⟨(R u117 Z2740 117),(R Z6224 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3886,(R (R Z7561 u46 46) u47 47),(R u65 Z213 65)⟩,⟨Z1309,(R (R (R Z4923 u79 79) u87 87) u93 93),Z1309,Z1309⟩,⟨(R u106 Z2164 106),(R Z5556 u93 93),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2911 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u106 Z470 106),Z4181,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1518,(R Z5040 u79 79),Z1518,Z1518⟩,⟨Z2274,(R Z5706 u127 127),Z2274,Z2274⟩,⟨(R Z3078 u64 64),(R Z6775 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4397 u93 93),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u4 Z1831 4),(R Z5169 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2601,(R Z5867 u127 127),Z2601,Z2601⟩,⟨Z3430,(R (R Z7036 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7355,Z35⟩,⟨Z1110,Z4682,Z1110,Z1110⟩,⟨Z2028,Z5371,Z2028,Z2028⟩,⟨(R u53 Z2757 53),(R Z6284 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4076 u79 79),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1337,(R Z4950 u79 79),Z1337,Z1337⟩,⟨(R u106 Z2184 106),(R Z5572 u93 93),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2934 121),Z6562,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4230 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1646 96),(R (R Z5059 u87 87) u93 93),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u106 Z2385 106),Z5796,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6843,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z875,(R (R Z4420 u93 93) u127 127),Z875,Z875⟩,⟨Z1865,Z5190,Z1865,Z1865⟩,⟨Z2649,Z6006,Z2649,Z2649⟩,⟨Z3530,(R (R Z7081 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3806,(R Z7408 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,Z4704,Z1135,Z1135⟩,⟨Z2057,Z5405,Z2057,Z2057⟩,⟨(R u117 Z2789 117),(R Z6338 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4115 u79 79),(R (R Z7763 u46 46) u47 47),(R u4 Z347 4)⟩,⟨(R u91 Z1391 91),(R Z4995 u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2221,(R Z5655 u109 109),Z2221,Z2221⟩,⟨(R u57 Z2951 57),(R Z6674 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4270,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u106 Z1743 106),Z5086,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5829 u109 109),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z917,Z4520,Z917,Z917⟩,⟨(R Z1945 u46 46),(R (R Z5230 u87 87) u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2692,Z6082,Z2692,Z2692⟩,⟨Z3593,(R (R Z7157 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3861,(R Z7475 u46 46),(R u68 Z167 68)⟩,⟨(R u96 Z1226 96),(R Z4730 u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2077,(R Z5526 u93 93),Z2077,Z2077⟩,⟨Z2869,(R (R Z6400 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),Z4144,Z7835,(R u1 Z392 1)⟩,⟨Z1436,(R Z5022 u79 79),Z1436,Z1436⟩,⟨Z2242,Z5687,Z2242,Z2242⟩,⟨(R u57 Z3002 57),(R Z6728 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4306,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1796,Z5132,Z1796,Z1796⟩,⟨(R Z2505 u128 128),Z5848,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3373,(R (R Z6945 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z990 4),Z4604,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1969,(R (R (R Z5291 u87 87) u109 109) u127 127),Z1969,Z1969⟩,⟨Z2716,Z6146,Z2716,Z2716⟩,⟨Z3651,(R (R Z7256 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z7330,(R u65 Z23 65)⟩,⟨Z1090,(R (R Z4646 u109 109) u127 127),Z1090,Z1090⟩,⟨Z2011,(R (R Z5339 u93 93) u127 127),Z2011,Z2011⟩,⟨(R u117 Z2744 117),Z6234,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,Z3954,(R (R Z7587 u64 64) u128 128),Z225⟩,⟨Z1317,(R (R Z4933 u79 79) u87 87),Z1317,Z1317⟩,⟨(R u106 Z2171 106),(R (R Z5560 u93 93) u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2918 57),Z6514,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4186 u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u96 Z1539 96),(R Z5044 u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2280 106),(R (R Z5731 u109 109) u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3093,Z6782,Z3093,Z3093⟩⟩,⟨⟨(R Z783 u32 32),(R Z4405 u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1837 4),Z5175,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2609,(R Z5871 u127 127),Z2609,Z2609⟩,⟨Z3456,Z7053,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,(R Z7359 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,Z4688,Z1116,Z1116⟩,⟨Z2033,(R Z5391 u109 109),Z2033,Z2033⟩,⟨(R u53 Z2761 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z302,(R Z4096 u79 79),(R (R Z7711 u64 64) u128 128),Z302⟩,⟨(R u95 (R u91 Z1368 91) 95),(R (R Z4970 u79 79) u93 93),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨(R u106 Z2188 106),(R (R Z5576 u93 93) u127 127),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2938 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4242 u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),(R Z5071 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5813 u127 127),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3180 u64 64),(R Z6859 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z888,(R Z4482 u109 109),Z888,Z888⟩,⟨(R u53 Z1885 53),(R Z5196 u87 87),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2663,(R Z6018 u47 47),Z2663,Z2663⟩,⟨Z3540,Z7093,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,(R Z7430 u46 46),(R u4 Z153 4)⟩,⟨(R Z1155 u31 31),Z4714,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2061,Z5409,Z2061,Z2061⟩,⟨(R u53 Z2809 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4119 u79 79) u127 127),(R (R Z7768 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4999 u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2225,(R Z5662 u127 127),Z2225,Z2225⟩,⟨(R u121 Z2974 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4282 u109 109),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1750,(R Z5106 u93 93),Z1750,Z1750⟩,⟨Z2484,(R (R Z5834 u109 109) u127 127),Z2484,Z2484⟩,⟨Z3319,(R (R Z6916 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z958 91),Z4540,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1949 u46 46),(R (R (R Z5234 u87 87) u93 93) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2697,(R (R Z6098 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3613,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3874,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),(R (R Z4907 u79 79) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,(R Z5530 u93 93),Z2081,Z2081⟩,⟨(R Z2883 u64 64),Z6426,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4157 u109 109),(R (R Z7842 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R Z1470 u31 31),(R Z5027 u79 79),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2252,(R Z5692 u127 127),Z2252,Z2252⟩,⟨(R u121 Z3027 121),Z6734,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4373 u93 93),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1805,Z5136,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5852 u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3388,Z6976,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z1008 68),Z4612,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,(R Z5304 u87 87),Z1973,Z1973⟩,⟨(R u53 Z2722 53),(R Z6158 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3677,(R Z7279 u46 46),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R Z7340 u47 47),(R u65 Z27 65)⟩,⟨Z1100,Z4656,Z1100,Z1100⟩,⟨Z2018,Z5359,Z2018,Z2018⟩,⟨(R u117 Z2749 117),Z6254,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z4054 u79 79) u87 87),(R (R Z7642 u64 64) u128 128),(R u14 Z248 14)⟩,⟨Z1325,(R (R Z4938 u79 79) u93 93),Z1325,Z1325⟩,⟨(R u106 Z2176 106),(R (R Z5564 u93 93) u109 109),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2926 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4198 u87 87) u93 93),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5048 u79 79),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2285,(R Z5742 u127 127),Z2285,Z2285⟩,⟨(R Z3101 u128 128),(R Z6789 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4410 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),Z5181,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,Z5962,Z2623,Z2623⟩,⟨Z3489,(R Z7065 u47 47),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3786,(R (R Z7387 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,Z4694,Z1121,Z1121⟩,⟨Z2044,(R (R Z5396 u109 109) u127 127),Z2044,Z2044⟩,⟨(R u117 Z2781 117),Z6306,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4102 u79 79),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z332 u79 79) u87 87)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R (R Z4974 u79 79) u93 93),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨Z2204,(R (R Z5580 u93 93) u127 127),Z2204,Z2204⟩,⟨(R u121 Z2942 121),Z6646,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4250 u87 87) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),Z5077,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5819 u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3203,(R (R Z6877 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z899,Z4494,Z899,Z899⟩,⟨(R u117 Z1903 117),(R Z5206 u87 87),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2668,(R (R Z6028 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3568,Z7123,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3830,(R (R Z7443 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z1206 u32 32),Z4721,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2066,(R Z5414 u127 127),Z2066,Z2066⟩,⟨(R u53 Z2819 53),Z6362,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4125,Z7810,(R u68 Z371 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5004 u79 79) u109 109),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2233,Z5677,Z2233,Z2233⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4290,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1765,(R Z5110 u93 93),Z1765,Z1765⟩,⟨Z2491,Z5838,Z2491,Z2491⟩,⟨Z3337,(R Z6928 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z976 4),Z4546,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1957,(R Z5265 u87 87),Z1957,Z1957⟩,⟨Z2704,Z6106,Z2704,Z2704⟩,⟨Z3637,(R Z7185 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z175,Z3878,Z7499,Z175⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4914 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2100 57),(R Z5537 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2897,Z6450,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),Z4165,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1500,(R (R Z5031 u79 79) u109 109),Z1500,Z1500⟩,⟨(R Z2266 u42 42),Z5696,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6747 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z706,(R Z4385 u93 93),Z706,Z706⟩,⟨Z1815,Z5145,Z1815,Z1815⟩,⟨Z2560,(R Z5859 u127 127),Z2560,Z2560⟩,⟨Z3415,(R (R Z7015 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4622 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,(R (R Z5309 u87 87) u127 127),Z1977,Z1977⟩,⟨(R u53 Z2729 53),Z6170,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3686,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31184 ok31184)
