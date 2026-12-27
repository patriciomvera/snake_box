import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s26752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123151745236997) (lf 90117) (lf 90117)) (node (lf 93696104730988573316399126) (lf 1026943872423198816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332689952801) (lf 1022431475763118118) (lf 53332689952801) (lf 53332689952801)) (node (lf 14020088513050675216444) (lf 8560181054193896308774) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14026940559) (lf 7527055302971760164908) (lf 14026940559) (lf 14026940559)) (node (lf 12027736550504384708614) (lf 1135033558256894006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751488355205353373736) (lf 78071499849742) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326229) (lf 936857580318883910) (lf 3326229) (lf 3326229))) (node (node (lf 125905692598437) (lf 8486511174787770613804) (lf 125905692598437) (lf 125905692598437)) (node (lf 999913480043151502) (lf 8486529206778466173004) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906480301) (lf 127550328635412) (lf 15906480301) (lf 15906480301)) (lf 3424599)) (node (node (lf 1062946280693907620) (lf 1080959575597465646) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 118211661586583) (lf 9371981942711529554020) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 936845484885409824) (lf 1859795) (lf 1859795)) (lf 3408255))) (node (node (node (lf 303109) (lf 1117004866834595916) (lf 303109) (lf 303109)) (node (lf 94905178124558541550665770) (lf 1135039059573309552) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564909264) (lf 1130525564609478712) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358887647) (lf 1153035865627951152) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1677910037) (lf 1035926881885274156) (lf 1677910037) (lf 1677910037)) (node (lf 5973286981) (lf 1144026463994478650) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 999877188910546958) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162407) (lf 1044953867785830488) (lf 3162407) (lf 3162407))) (node (node (lf 1035920284480454790) (lf 9298276000423524368428) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15101206733) (lf 8855446079352376918102) (lf 15101206733) (lf 15101206733)) (node (lf 2089199) (lf 140753058463764) (lf 2089199) (lf 2089199)) (lf 3318163)) (node (node (lf 7010555477762724118670) (lf 9298194936729743179822) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12691900407449987383320) (lf 9372081032898448162936) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2007221) (lf 17180360736) (lf 2007221) (lf 2007221)) (lf 1026915279751708677))) (node (node (node (lf 598057) (lf 136348502523994) (lf 598057) (lf 598057)) (node (lf 12819308721) (lf 112156226453558) (lf 12819308721) (lf 12819308721)) (node (lf 130307766132933) (lf 1022431477910601798) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304224751841) (lf 936853181466918972) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1826967) (lf 918828887084318764) (lf 1826967) (lf 1826967)) (node (lf 6107537483) (lf 1135030259721961530) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 82465519747092) (lf 1941731) (lf 1941731)) (lf 3227961)) (node (node (lf 12416524455) (lf 95663551856686) (lf 12416524455) (lf 12416524455)) (node (lf 6107619411) (lf 1144037459110920282) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 828744800982728726) (lf 132507057660081) (lf 132507057660081)) (lf 3391851)) (node (node (lf 132503030849709) (lf 139650057355318) (lf 132503030849709) (lf 132503030849709)) (node (lf 9150593986187843141784) (lf 15234465812) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783959) (lf 999913472794427424) (lf 17114783959) (lf 17114783959)) (lf 1116988374160179246))) (node (node (node (lf 13691617424) (lf 1080990361923141637) (lf 13691617424) (lf 13691617424)) (node (lf 11953832472922519257092) (lf 131948912263222) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 1044959923018727518) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178761) (lf 1153030369009254462) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 9371864818334892130348) (lf 11208532131) (lf 11208532131)) (node (lf 15906513101) (lf 8265105227498765598796) (lf 15906513101) (lf 15906513101)) (node (lf 7584194605) (lf 140748494503956) (lf 7584194605) (lf 7584194605)) (lf 3342661)) (node (node (lf 11745452195) (lf 1135002771930955822) (lf 11745452195) (lf 11745452195)) (node (lf 52232775721031) (lf 8855464099248444571744) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 140747555438614) (lf 974931) (lf 974931)) (lf 3375481)) (node (node (lf 12148170915) (lf 1080976072835465292) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451415) (lf 124807857881120) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445854497302812360920) (lf 828752497564123172) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 139650057429118)))) (node (node (node (node (lf 548871) (lf 126450682773511) (lf 548871) (lf 548871)) (node (lf 1405154423445192728) (lf 1135030263480287328) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332287299617) (lf 1022418282294476848) (lf 53332287299617) (lf 53332287299617)) (node (lf 1153060609606975724) (lf 8560226090190170095654) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1543675923) (lf 8412499018511429255212) (lf 1543675923) (lf 1543675923)) (node (lf 127008023060679) (lf 1144046255204073526) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 7969732108252646506510) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277079) (lf 140750776664134) (lf 3277079) (lf 3277079))) (node (node (lf 1026915284316102818) (lf 9371954890327439704108) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1071978770662473870) (lf 8855473095452583051340) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8523751535) (lf 1044939574134423572) (lf 8523751535) (lf 8523751535)) (lf 3227993)) (node (node (lf 34637904994319) (lf 8412724199592309817390) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191327264458147414166) (lf 9298276031209849946212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599349) (lf 140749299908640) (lf 8389599349) (lf 8389599349)) (lf 3539327))) (node (node (node (lf 319495) (lf 1008923973335646294) (lf 319495) (lf 319495)) (node (lf 11585104751532957909034) (lf 1144052855897833596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 811075) (lf 108858295500860) (lf 811075) (lf 811075)) (node (lf 9445881521099734106302) (lf 140749300269104) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2214797333) (lf 1144013272942362668) (lf 2214797333) (lf 2214797333)) (node (lf 7047159881) (lf 1135024762163740730) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1153025967741452302) (lf 893027) (lf 893027)) (node (lf 3457325) (lf 140752387293276) (lf 3457325) (lf 3457325))) (node (node (lf 2751782949) (lf 98967723917358) (lf 2751782949) (lf 2751782949)) (node (lf 16174948553) (lf 8855464093750886432854) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913457) (lf 855766396733489174) (lf 62129856913457) (lf 62129856913457)) (lf 3473761)) (node (node (lf 8781505959783715618958) (lf 9372026949020989390894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384921) (lf 1022431474152505358) (lf 14564384921) (lf 14564384921)) (node (lf 8121147479) (lf 999903577189629984) (lf 8121147479) (lf 8121147479)) (lf 1080958477629521964))) (node (node (node (lf 1384583) (lf 1035951068658057312) (lf 1384583) (lf 1384583)) (node (lf 12752191664) (lf 1080976068271767606) (lf 12752191664) (lf 12752191664)) (node (lf 9003074085041039229124) (lf 1130522267685158992) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249050849) (lf 140750776483900) (lf 17249050849) (lf 17249050849))) (node (node (lf 12819030159) (lf 1035922479140782124) (lf 12819030159) (lf 12819030159)) (node (lf 1679437) (lf 1144039658134208570) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 972859988789870612) (lf 1958115) (lf 1958115)) (lf 3440955)) (node (node (lf 15637749925) (lf 1080959575597170734) (lf 15637749925) (lf 15637749925)) (node (lf 1728707) (lf 1144039658134208602) (lf 1728707) (lf 1728707)) (node (lf 141303419117745) (lf 140747555176470) (lf 141303419117745) (lf 141303419117745)) (lf 3285391)) (node (node (lf 16174686383) (lf 123157382692922) (lf 16174686383) (lf 16174686383)) (node (lf 12765696389844770185290) (lf 138004279394324) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 13872496543863466164312) (lf 999917870841004064) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 112162266251271))) (node (node (node (lf 1215997189231337478) (lf 1135033558995271782) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 125907840311491) (lf 1026943867054456886) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 936826793187508238) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293449) (lf 8560226103384309628990) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 8855401020266358947884) (lf 12013854883) (lf 12013854883)) (node (lf 14966989003) (lf 9298122895628379537484) (lf 14966989003) (lf 14966989003)) (node (lf 8389501005) (lf 140748628738068) (lf 8389501005) (lf 8389501005)) (lf 3293511)) (node (node (lf 59927477723173) (lf 8265060175009817395246) (lf 59927477723173) (lf 59927477723173)) (node (lf 52232641372183) (lf 8855473106447699329120) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 972867685371379744) (lf 679987) (lf 679987)) (lf 3473785)) (node (node (lf 101167217918116) (lf 117659824504918) (lf 101167217918116) (lf 101167217918116)) (node (lf 1843423) (lf 138003608223776) (lf 1843423) (lf 1843423)) (node (lf 9445854497302006923448) (lf 972867685640241188) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 123154362794038)))) (node (node (node (node (lf 286739) (lf 136348502523962) (lf 286739) (lf 286739)) (node (lf 12416622761) (lf 1117018063994028132) (lf 12416622761) (lf 12416622761)) (node (lf 123710025179345) (lf 1044959919931719728) (lf 123710025179345) (lf 123710025179345)) (node (lf 2089087) (lf 1153022671488221232) (lf 2089087) (lf 2089087))) (node (node (lf 47832447000599) (lf 9371729710346070769708) (lf 47832447000599) (lf 47832447000599)) (node (lf 15503909063) (lf 963882476215304250) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388489) (lf 7674638246268285353998) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244321) (lf 8560262142076933308496) (lf 3244321) (lf 3244321))) (node (node (lf 56628540203047) (lf 9298185928430976794668) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192777) (lf 9298239989218691383372) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735087) (lf 936857579513495572) (lf 8523735087) (lf 8523735087)) (lf 3359067)) (node (node (lf 91277957943849737030778894) (lf 9371954891426951331886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798001593970114710) (lf 9298240003512342544486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 1044936275599491104) (lf 16712114405) (lf 16712114405)) (lf 98967589584903))) (node (node (node (lf 1368199) (lf 1117010364392734806) (lf 1368199) (lf 1368199)) (node (lf 1564735) (lf 123151745237046) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 6644531260) (lf 1859779) (lf 1859779)) (node (lf 141304359002361) (lf 140749836877880) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 5972959257) (lf 94564040228908) (lf 5972959257) (lf 5972959257)) (node (lf 15638012103) (lf 131948912263226) (lf 15638012103) (lf 15638012103)) (node (lf 1007727) (lf 7969930266636251168782) (lf 1007727) (lf 1007727)) (lf 3211569)) (node (node (lf 3288670245) (lf 1008905284255219758) (lf 3288670245) (lf 3288670245)) (node (lf 123709085556937) (lf 9372026971011221946454) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 140747554947094) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3424613)) (node (node (lf 62125695688749) (lf 12080070710) (lf 62125695688749) (lf 62125695688749)) (node (lf 136903762043081) (lf 124805575901204) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800631) (lf 107758314094624) (lf 8523800631) (lf 8523800631)) (lf 95661404307461))) (node (node (node (lf 1646737) (lf 1135030260460388448) (lf 1646737) (lf 1646737)) (node (lf 17181376688) (lf 1008923970718318646) (lf 17181376688) (lf 17181376688)) (node (lf 1892455) (lf 1044959922079203408) (lf 1892455) (lf 1892455)) (node (lf 17248952545) (lf 140751447654460) (lf 17248952545) (lf 17248952545))) (node (node (lf 158331889188880) (lf 1144008871808286764) (lf 158331889188880) (lf 158331889188880)) (node (lf 12249124504285802504266) (lf 1144040757645852730) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1859787) (lf 101158828113940) (lf 1859787) (lf 1859787)) (lf 3195197)) (node (node (lf 1400875) (lf 918829986595946542) (lf 1400875) (lf 1400875)) (node (lf 134154915823812) (lf 1144040757645852762) (lf 134154915823812) (lf 134154915823812)) (node (lf 9445818464107209818288) (lf 1153029266813255702) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3457393)) (node (node (lf 11879686289) (lf 136351522422842) (lf 11879686289) (lf 11879686289)) (node (lf 68725987057755) (lf 1022431474689376278) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956299993) (lf 127550328897568) (lf 141303956299993) (lf 141303956299993)) (lf 123157383012448))) (node (node (node (lf 2214731791) (lf 1144046255808168048) (lf 2214731791) (lf 2214731791)) (node (lf 15369576645) (lf 1144037459110920246) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755045) (lf 6051207674188580175886) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260687) (lf 1153040264614051902) (lf 3260687) (lf 3260687))) (node (node (lf 10773096719422698307588) (lf 1008900880974168108) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027382927) (lf 1117004865827717196) (lf 14027382927) (lf 14027382927)) (node (lf 16980517101) (lf 1044931877552914452) (lf 16980517101) (lf 16980517101)) (lf 3457357)) (node (node (lf 11068532865973856059428) (lf 8412679163596036030510) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 103367511432038389123694614) (lf 9150666047623862812768) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 792724797103849504) (lf 2007267) (lf 2007267)) (lf 3391869)) (node (node (lf 134152768102564) (lf 1135024765922148438) (lf 134152768102564) (lf 134152768102564)) (node (lf 17114587351) (lf 1022408385884373028) (lf 17114587351) (lf 17114587351)) (node (lf 1007707) (lf 7674674288259443916838) (lf 1007707) (lf 1007707)) (lf 136347495350279)))) (node (node (node (node (lf 1597575) (lf 1008918475777507404) (lf 1597575) (lf 1597575)) (node (lf 136901614280857) (lf 1117019163505655910) (lf 136901614280857) (lf 136901614280857)) (node (lf 1153045214564909264) (lf 1022425979412856888) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 14093884496544365527102) (lf 1153029268558086192) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10256777044238889312262) (lf 963869287847215148) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 5436416071) (lf 1035940071326974010) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803273) (lf 828740402936217614) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195173) (lf 140751447752784) (lf 3195173) (lf 3195173))) (node (node (lf 127004935774371) (lf 9371981911925203976236) (lf 127004935774371) (lf 127004935774371)) (node (lf 12396716473473078755344) (lf 9372081008709192351820) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175194287) (lf 1044949469739221012) (lf 16175194287) (lf 16175194287)) (lf 3490139)) (node (node (lf 97318524477583) (lf 9298185929530488422446) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332287348761) (lf 9372081023002843512934) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072821) (lf 118753161871392) (lf 2072821) (lf 2072821)) (lf 963864884028997637))) (node (node (node (lf 204817) (lf 125353386082394) (lf 204817) (lf 204817)) (node (lf 69823216672815) (lf 136347495383094) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280644) (lf 17181925436) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249067257) (lf 936849883737489464) (lf 17249067257) (lf 17249067257))) (node (node (lf 14564139161) (lf 1080958476085542956) (lf 14564139161) (lf 14564139161)) (node (lf 14564335817) (lf 1026943867054456890) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 1153040261392826382) (lf 811051) (lf 811051)) (lf 3424567)) (node (node (lf 7046832169) (lf 1135006073821823022) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353737) (lf 1026943867054456922) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347177) (lf 747680007689912342) (lf 141303419347177) (lf 141303419347177)) (lf 3424615)) (node (node (lf 11216124826914795126800) (lf 125356405981238) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272217) (lf 6644269076) (lf 15101272217) (lf 15101272217)) (node (lf 17114800375) (lf 1044943972181000224) (lf 17114800375) (lf 17114800375)) (lf 95666572050478))) (node (node (node (lf 900812294652559494) (lf 1117018060974129252) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 13356277955) (lf 1117010363385823286) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 140754334449752) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293443) (lf 122052099670076) (lf 3293443) (lf 3293443))) (node (node (lf 1297089471455625232) (lf 8412634126500250615852) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027432139) (lf 1135043453861691450) (lf 14027432139) (lf 14027432139)) (node (lf 1941613) (lf 17180131348) (lf 1941613) (lf 1941613)) (lf 3547567)) (node (node (lf 3959775267) (lf 1026916379263451182) (lf 3959775267) (lf 3959775267)) (node (lf 16376283332) (lf 1135043453861691482) (lf 16376283332) (lf 16376283332)) (node (lf 958563) (lf 8560226081394077073430) (lf 958563) (lf 958563)) (lf 3424627)) (node (node (lf 16174686353) (lf 112162266366028) (lf 16174686353) (lf 16174686353)) (node (lf 1826911) (lf 1044959918186889238) (lf 1826911) (lf 1826911)) (node (lf 141303956185305) (lf 140753058463776) (lf 141303956185305) (lf 141303956185305)) (lf 131953476034672))) (node (node (node (lf 5436088337) (lf 1144052852877934716) (lf 5436088337) (lf 5436088337)) (node (lf 12027664485213765386246) (lf 1135032458745249846) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642341) (lf 1153003977508569102) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 1153049060707205182) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499043) (lf 1116987273641672748) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966939847) (lf 8855446073854818779212) (lf 14966939847) (lf 14966939847)) (node (lf 15906676941) (lf 1044936275599491092) (lf 15906676941) (lf 15906676941)) (lf 3260753)) (node (node (lf 11879686309) (lf 9371909855430677545006) (lf 11879686309) (lf 11879686309)) (node (lf 122610110881943) (lf 9372063005305799114848) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 972868784883023904) (lf 2023635) (lf 2023635)) (lf 3506557)) (node (node (lf 31339772698647) (lf 131953475846234) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690051153) (lf 1044959919126413348) (lf 53332690051153) (lf 53332690051153)) (node (lf 2072701) (lf 7969849215037097885734) (lf 2072701) (lf 2072701)) (lf 112155286781959))))) (node (node (node (node (node (lf 155653) (lf 123154362794042) (lf 155653) (lf 155653)) (node (lf 1515577) (lf 1035951071677956192) (lf 1515577) (lf 1515577)) (node (lf 53332555800657) (lf 1044959919260631078) (lf 53332555800657) (lf 53332555800657)) (node (lf 14020088513050138345532) (lf 1153030367398641702) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1450129) (lf 7895990184446622285868) (lf 1450129) (lf 1450129)) (node (lf 13490512067) (lf 1144040757645852726) (lf 13490512067) (lf 13490512067)) (node (lf 132506789404901) (lf 1044913185855111182) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162391) (lf 8191291226307494019142) (lf 3162391) (lf 3162391))) (node (node (lf 125906229469349) (lf 8855446056262632734764) (lf 125906229469349) (lf 125906229469349)) (node (lf 1071971074081079438) (lf 9150611993433217990732) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9298240007367613317292) (lf 17180360724) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473751)) (node (node (lf 1433647) (lf 1116988373153300526) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 9150666049822886068324) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 972874282441244704) (lf 1728691) (lf 1728691)) (lf 3441023))) (node (node (node (lf 565253) (lf 1135019265344110668) (lf 565253) (lf 565253)) (node (lf 11585104751533025091634) (lf 1144046258828066928) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140752589619408) (lf 1044959920468590648) (lf 140752589619408) (lf 140752589619408)) (node (lf 141304358887615) (lf 972874282710007856) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214797335) (lf 1080962878159061036) (lf 2214797335) (lf 2214797335)) (node (lf 7047028805) (lf 1035945568885194810) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 140747018305550) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227943) (lf 140751984623704) (lf 3227943) (lf 3227943))) (node (node (lf 1035923583082487942) (lf 9372062976718496792620) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16174948557) (lf 9150593984532266614870) (lf 16174948557) (lf 16174948557)) (node (lf 17114718383) (lf 747680004065984534) (lf 17114718383) (lf 17114718383)) (lf 3375457)) (node (node (lf 8781505959783715651750) (lf 9371981913024715604014) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272279) (lf 16845135932) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 936853181466918944) (lf 2023543) (lf 2023543)) (lf 1026915279751708679))) (node (node (node (lf 79791760605869320014184452) (lf 138547525812314) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 17248542905) (lf 1008918473160097846) (lf 17248542905) (lf 17248542905)) (node (lf 134705812644005) (lf 124807858061382) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249050873) (lf 972881979022753852) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 94564040261676) (lf 1564815) (lf 1564815)) (node (lf 1679563) (lf 1144037459110920250) (lf 1679563) (lf 1679563)) (node (lf 2056429) (lf 792716001010696212) (lf 2056429) (lf 2056429)) (lf 3309881)) (node (node (lf 15637749927) (lf 1008901980485500974) (lf 15637749927) (lf 15637749927)) (node (lf 6107586627) (lf 1080989262411497562) (lf 6107586627) (lf 6107586627)) (node (lf 141303419314385) (lf 1153022669743390742) (lf 141303419314385) (lf 141303419314385)) (lf 3457387)) (node (node (lf 11879702697) (lf 112162266251322) (lf 11879702697) (lf 11879702697)) (node (lf 52233044189259) (lf 124809468690452) (lf 52233044189259) (lf 52233044189259)) (node (lf 16577781975) (lf 1044949469739221024) (lf 16577781975) (lf 16577781975)) (lf 1135002772669693998))) (node (node (node (lf 1171471) (lf 1117019159478976519) (lf 1171471) (lf 1171471)) (node (lf 97926681079912863791333380) (lf 136347495645238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 1130531064717836382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211529) (lf 7969930293024530235454) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 963864884297777196) (lf 11476967587) (lf 11476967587)) (node (lf 15906480325) (lf 8412679180088710447180) (lf 15906480325) (lf 15906480325)) (node (lf 8389501029) (lf 936839987327189012) (lf 8389501029) (lf 8389501029)) (lf 3162439)) (node (node (lf 95669055742114) (lf 1144009971319914542) (lf 95669055742114) (lf 95669055742114)) (node (lf 52232775720983) (lf 9150612004428334268512) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 1153043560464629782) (lf 974899) (lf 974899)) (lf 3408249)) (node (node (lf 12081062050) (lf 1117004869854494796) (lf 12081062050) (lf 12081062050)) (node (lf 1576329145255452758) (lf 124808529051680) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 9445854497302812360888) (lf 140748494700580) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 112159246352438)))) (node (node (node (node (lf 155659) (lf 126452897726522) (lf 155659) (lf 155659)) (node (lf 11511308765289750265880) (lf 1144037462735044704) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12986944728738600517712) (lf 96763667513392) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140754468946164) (lf 1153040263003439142) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1243006692703223812) (lf 8855220876281263800364) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 14430036163) (lf 1135043453861691446) (lf 14430036163) (lf 14430036163)) (node (lf 132506789404841) (lf 1153011674090078222) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293463) (lf 1153043563685855302) (lf 3293463) (lf 3293463))) (node (node (lf 1026919682362613922) (lf 8486529189186280128556) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1712209) (lf 9150621000632472748108) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 140750239547412) (lf 7584210991) (lf 7584210991)) (lf 3277145)) (node (node (lf 61027123601455) (lf 8855446057362144362542) (lf 61027123601455) (lf 61027123601455)) (node (lf 9076798002144061571222) (lf 9372063007504822370404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 855785088431357984) (lf 8121131109) (lf 8121131109)) (lf 9060139013))) (node (node (node (lf 581639) (lf 1026938369496236037) (lf 581639) (lf 581639)) (node (lf 68723570860077) (lf 112155286782006) (lf 68723570860077) (lf 68723570860077)) (node (lf 811043) (lf 114355853721660) (lf 811043) (lf 811043)) (node (lf 9445881521099733975230) (lf 1153043562209460272) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825410069) (lf 94561892745260) (lf 3825410069) (lf 3825410069)) (node (lf 13490512069) (lf 123151745499194) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1153029266276384782) (lf 893003) (lf 893003)) (node (lf 3522861) (lf 140753058463836) (lf 3522861) (lf 3522861))) (node (node (lf 3288670247) (lf 918833291707645998) (lf 3288670247) (lf 3288670247)) (node (lf 16175079633) (lf 9150611998930776129622) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 936831191234117654) (lf 62129454063665) (lf 62129454063665)) (lf 3490145)) (node (node (lf 8781505959233624260750) (lf 9298276001523035996206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709622509769) (lf 140752723230734) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147447) (lf 1044939574134423584) (lf 8121147447) (lf 8121147447)) (lf 1135001672419213317))) (node (node (node (lf 1646727) (lf 1080987064931844192) (lf 1646727) (lf 1646727)) (node (lf 17181425848) (lf 1117004865827602486) (lf 17181425848) (lf 17181425848)) (node (lf 9003074085041039229092) (lf 124808529150032) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141303956250849) (lf 972891874627551292) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 14966513807) (lf 1080958476085575724) (lf 14966513807) (lf 14966513807)) (node (lf 51132727140421) (lf 1080990361923141690) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 1044917583901540372) (lf 2056431) (lf 2056431)) (lf 3473723)) (node (node (lf 12416589993) (lf 1116988373153005614) (lf 12416589993) (lf 12416589993)) (node (lf 14430134467) (lf 1080990361923141722) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014928) (lf 7674701301061115166742) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3375473)) (node (node (lf 132503030849681) (lf 125356405981242) (lf 132503030849681) (lf 132503030849681)) (node (lf 12765696388745191374922) (lf 17181728788) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 13872496543863466164280) (lf 1044953867785797664) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 112162266734668))) (node (node (node (lf 11745239183) (lf 1144040758250029158) (lf 11745239183) (lf 11745239183)) (node (lf 15369543875) (lf 1080987063388209206) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 78071499751438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326217) (lf 1153035866567475262) (lf 3326217) (lf 3326217))) (node (node (lf 12013887651) (lf 9150548925446248644652) (lf 12013887651) (lf 12013887651)) (node (lf 14027415695) (lf 9371909871923351961676) (lf 14027415695) (lf 14027415695)) (node (lf 8389500973) (lf 96761050169364) (lf 8389500973) (lf 8389500973)) (lf 3342663)) (node (node (lf 90673421238059478307651620) (lf 8412634127599762243630) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151174) (lf 9150621011627589025888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 90166127788064) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3187075)) (node (node (lf 134152768102578) (lf 1008923976355545174) (lf 134152768102578) (lf 134152768102578)) (node (lf 17114603743) (lf 138004279394336) (lf 17114603743) (lf 17114603743)) (node (lf 9445854496202495295672) (lf 1044925280483508260) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 126450682740741)))) (node (node (node (node (lf 548883) (lf 138547525812282) (lf 548883) (lf 548883)) (node (lf 12416622745) (lf 1135032462503542884) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490649) (lf 140752723509296) (lf 141302345490649) (lf 141302345490649)) (node (lf 14093884496544902529118) (lf 140749300006960) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256632912558071889926) (lf 98967589666860) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8486466154191170060422) (lf 112156226453562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 792711605917188110) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277089) (lf 1153040265822011472) (lf 3277089) (lf 3277089))) (node (node (lf 88858040197222780681601030) (lf 9371972904725949218860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192721) (lf 9372026965513663807564) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 1044943972181000212) (lf 16175194343) (lf 16175194343)) (lf 3391835)) (node (node (lf 97318524510375) (lf 8486529190285791756334) (lf 97318524510375) (lf 97318524510375)) (node (lf 1777753) (lf 9372026979807314968678) (lf 1777753) (lf 1777753)) (node (lf 2040053) (lf 140749836845088) (lf 2040053) (lf 2040053)) (lf 98967590330412))) (node (node (node (lf 1630343) (lf 1135024762902249558) (lf 1630343) (lf 1630343)) (node (lf 34638576148527) (lf 125351036928054) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 122052435230780) (lf 1859747) (lf 1859747)) (node (lf 141304359002353) (lf 7674701319752812838968) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 5973155865) (lf 1008900880973873196) (lf 5973155865) (lf 5973155865)) (node (lf 14027399365) (lf 136347495645242) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 936826793993306126) (lf 909387) (lf 909387)) (lf 3260721)) (node (node (lf 3825541157) (lf 1026919682764734510) (lf 3825541157) (lf 3825541157)) (node (lf 132505178579145) (lf 9298276023513268551766) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 738672808435154966) (lf 132507192074449) (lf 132507192074449)) (lf 3457381)) (node (node (lf 62125695688745) (lf 112162266251318) (lf 62125695688745) (lf 62125695688745)) (node (lf 136903762043033) (lf 124805710135316) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798679) (lf 1044942872669356064) (lf 7986798679) (lf 7986798679)) (lf 95666571788334))) (node (node (node (lf 1384601) (lf 1144037459715145824) (lf 1384601) (lf 1384601)) (node (lf 1597507) (lf 1026938369496236086) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 140752723771472) (lf 57731273252903) (lf 57731273252903)) (node (lf 9482770506747171700960) (lf 118753430536252) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1297089471455625232) (lf 7896125292435443646508) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12249124504285601153092) (lf 1117024657037197370) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056395) (lf 114354578259988) (lf 2056395) (lf 2056395)) (lf 3244349)) (node (node (lf 3154485291) (lf 963865983540740142) (lf 3154485291) (lf 3154485291)) (node (lf 14497235140) (lf 1117024657037197402) (lf 14497235140) (lf 14497235140)) (node (lf 9445818464106941382832) (lf 7674737329858134196246) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3482023)) (node (node (lf 16174686381) (lf 138550545711162) (lf 16174686381) (lf 16174686381)) (node (lf 68725718605901) (lf 1130517865746268182) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956299961) (lf 17180622880) (lf 141303956299961) (lf 141303956299961)) (lf 125356405981189))) (node (node (node (lf 3288473615) (lf 1135043454599921784) (lf 3288473615) (lf 3288473615)) (node (lf 15369609413) (lf 1035953265466703926) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642343) (lf 6124994650483552600078) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293455) (lf 999903577189875774) (lf 3293455) (lf 3293455))) (node (node (lf 88255274378863047984037892) (lf 1026915279752085548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040845521) (lf 1135019264605634636) (lf 16040845521) (lf 16040845521)) (node (lf 16175177933) (lf 140749299908628) (lf 16175177933) (lf 16175177933)) (lf 3490125)) (node (node (lf 97318390292645) (lf 8486466139891008454702) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110882003) (lf 9298240000213807661152) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 828753594659684384) (lf 2007251) (lf 2007251)) (lf 3416479)) (node (node (lf 31339772796951) (lf 1144031965176905814) (lf 31339772796951) (lf 31339772796951)) (node (lf 2089183) (lf 90166597746724) (lf 2089183) (lf 2089183)) (node (lf 1007675) (lf 828753597075750950) (lf 1007675) (lf 1007675)) (lf 138547525812278)))) (node (node (node (node (lf 1597603) (lf 1035940071326973957) (lf 1597603) (lf 1597603)) (node (lf 16711622825) (lf 1135033562015170662) (lf 16711622825) (lf 16711622825)) (node (lf 123709958062288) (lf 1022431476971077688) (lf 123709958062288) (lf 123709958062288)) (node (lf 115457101795695841518534718) (lf 1153030368069730352) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429659287) (lf 98967589961772) (lf 14429659287) (lf 14429659287)) (node (lf 5973286983) (lf 1080976068271767610) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063176) (lf 1153022669206519822) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227941) (lf 1153043564356943952) (lf 3227941) (lf 3227941))) (node (node (lf 127005338427555) (lf 9150666019036560490540) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396716473473078722576) (lf 1080981565830021206) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718439) (lf 140751447654420) (lf 17114718439) (lf 17114718439)) (lf 3539291)) (node (node (lf 131403519221927) (lf 9371972905825460846638) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526963769369) (lf 9298276037806919712880) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549813) (lf 6174507040) (lf 16980549813) (lf 16980549813)) (lf 963864887317676076))) (node (node (node (lf 335889) (lf 126450683035653) (lf 335889) (lf 335889)) (node (lf 1564847) (lf 138546787074102) (lf 1564847) (lf 1564847)) (node (lf 107598678076773038304280612) (lf 1022431477373730878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249067249) (lf 972878680756518968) (lf 17249067249) (lf 17249067249))) (node (node (lf 118759605084310) (lf 1116987273641377836) (lf 118759605084310) (lf 118759605084310)) (node (lf 15638077641) (lf 1035951066443415610) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 1044913185855602702) (lf 614443) (lf 614443)) (lf 3473719)) (node (node (lf 7046897705) (lf 1144013273076580398) (lf 7046897705) (lf 7046897705)) (node (lf 132506252353681) (lf 1080987063388209242) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 1153012774138593302) (lf 132507057856721) (lf 132507057856721)) (lf 3457383)) (node (node (lf 11216124826914795094032) (lf 131953475846198) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711885001) (lf 124807857881108) (lf 16711885001) (lf 16711885001)) (node (lf 16712130791) (lf 140750776483872) (lf 16712130791) (lf 16712130791)) (lf 1008901983103090734))) (node (node (node (lf 1417361) (lf 1135032458745249797) (lf 1417361) (lf 1417361)) (node (lf 13624713411) (lf 1135024762163740726) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 124809468690524) (lf 131407277777063) (lf 131407277777063)) (node (lf 3416479) (lf 17180622908) (lf 3416479) (lf 3416479))) (node (node (lf 1297089471455625232) (lf 8855355984270085161004) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13758980293) (lf 1144050653250650170) (lf 13758980293) (lf 13758980293)) (node (lf 7584194661) (lf 936838887815544852) (lf 7584194661) (lf 7584194661)) (lf 3195205)) (node (node (lf 3959775243) (lf 1035923578652409902) (lf 3959775243) (lf 3959775243)) (node (lf 16376332484) (lf 1144050653250650202) (lf 16376332484) (lf 16376332484)) (node (lf 958547) (lf 1153035863883120662) (lf 958547) (lf 958547)) (lf 3506547)) (node (node (lf 8855234388183685070992) (lf 1008918478797406284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332690034775) (lf 140754333909014) (lf 53332690034775) (lf 53332690034775)) (node (lf 141303956185273) (lf 747687704271306788) (lf 141303956185273) (lf 141303956185273)) (lf 136351522422791))) (node (node (node (lf 5436219409) (lf 810743601981407276) (lf 5436219409) (lf 5436219409)) (node (lf 12027736542807803314182) (lf 1144039658134208566) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642313) (lf 792711602964267022) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227925) (lf 999906875724759108) (lf 3227925) (lf 3227925))) (node (node (lf 125905692565667) (lf 1135001672419590188) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845511) (lf 9150593979034708475980) (lf 16040845511) (lf 16040845511)) (node (lf 15906676909) (lf 140749836845076) (lf 15906676909) (lf 15906676909)) (lf 3342673)) (node (node (lf 130304007577765) (lf 1008901980485795886) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804250415303) (lf 9372081019704308629600) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 91265639432224) (lf 2023603) (lf 2023603)) (lf 3539325)) (node (node (lf 34638307581975) (lf 136351522422874) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690051105) (lf 1022413883576811558) (lf 53332690051105) (lf 53332690051105)) (node (lf 68727329366109) (lf 855775194840023078) (lf 68727329366109) (lf 68727329366109)) (lf 112159246352442))))) (node (node (node (node (node (lf 548869) (lf 125353386082362) (lf 548869) (lf 548869)) (node (lf 66524279136297) (lf 1080987067951743072) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555800609) (lf 140752723427366) (lf 53332555800609) (lf 53332555800609)) (node (lf 114852565098911132447113276) (lf 7969930279830390702118) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1712273) (lf 783720899202629676) (lf 1712273) (lf 1712273)) (node (lf 14430052551) (lf 1117024657037197366) (lf 14430052551) (lf 14430052551)) (node (lf 136904835916005) (lf 140747018076174) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211543) (lf 1153035867104346182) (lf 3211543) (lf 3211543))) (node (node (lf 125906229502117) (lf 9150593961442522431532) (lf 125906229502117) (lf 125906229502117)) (node (lf 1071978771065159822) (lf 9298185946023162839116) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1957999) (lf 936853181466918932) (lf 1957999) (lf 1957999)) (lf 3178841)) (node (node (lf 34637904994343) (lf 1135002771931217966) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804116066455) (lf 9298240002412830916708) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056518695862450) (lf 96763197653024) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3473791))) (node (node (node (lf 122887) (lf 1144026464598868044) (lf 122887) (lf 122887)) (node (lf 11585104751533025091626) (lf 1135043457619820664) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 827491) (lf 104460248924220) (lf 827491) (lf 827491)) (node (lf 141304358756543) (lf 1153040263674527792) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3825410071) (lf 1116991675178090540) (lf 3825410071) (lf 3825410071)) (node (lf 5973352521) (lf 1080981565829988410) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052578913616040) (lf 7674701296663068655630) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260711) (lf 1153043564893814872) (lf 3260711) (lf 3260711))) (node (node (lf 1035923583015338118) (lf 9372080991117006307372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027432081) (lf 9298167937122211463254) (lf 14027432081) (lf 14027432081)) (node (lf 1958063) (lf 792716001010778134) (lf 1958063) (lf 1958063)) (lf 3408225)) (node (node (lf 8781442908838841073806) (lf 9150666020136072118318) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384969) (lf 124804099473422) (lf 14564384969) (lf 14564384969)) (node (lf 8523817079) (lf 972881979022753824) (lf 8523817079) (lf 8523817079)) (lf 1026915282100977708))) (node (node (node (lf 1187975) (lf 139647037456474) (lf 1187975) (lf 1187975)) (node (lf 17248542897) (lf 1026932871938015286) (lf 17248542897) (lf 17248542897)) (node (lf 128108474179749) (lf 1044959921408114758) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304224686305) (lf 140750239547452) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1826959) (lf 1008900880973905964) (lf 1826959) (lf 1826959)) (node (lf 13758980291) (lf 1035953265466703930) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 828744798566531092) (lf 1941707) (lf 1941707)) (lf 3359035)) (node (node (lf 11879653541) (lf 1026916379263418414) (lf 11879653541) (lf 11879653541)) (node (lf 6107586579) (lf 1117018059967332442) (lf 6107586579) (lf 6107586579)) (node (lf 141303419314353) (lf 855766396733718550) (lf 141303419314353) (lf 141303419314353)) (lf 3506539)) (node (node (lf 132503030849705) (lf 117659824472122) (lf 132503030849705) (lf 132503030849705)) (node (lf 104576584825608357357961290) (lf 138003608223764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2039929) (lf 140751447654432) (lf 2039929) (lf 2039929)) (lf 1144009971924451374))) (node (node (node (lf 1215980696489771014) (lf 1117019160485757030) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11953940559313576148996) (lf 138546787336246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 140754334498910) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227913) (lf 936853182272372798) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 8265105209906579554348) (lf 12013838499) (lf 12013838499)) (node (lf 1062963875027697860) (lf 8855401037858544992332) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315693645) (lf 91265639432212) (lf 7315693645) (lf 7315693645)) (lf 3211591)) (node (node (lf 1417261) (lf 7896125293534955274286) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 9298185957018279116896) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 792723697592205344) (lf 811091) (lf 811091)) (lf 3424633)) (node (node (lf 101716973740197) (lf 1135019268364009548) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101321431) (lf 138002668584992) (lf 15101321431) (lf 15101321431)) (node (lf 9445854497302812229816) (lf 7969930278730879074340) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 117656804573238)))) (node (node (node (node (lf 286731) (lf 131950455947322) (lf 286731) (lf 286731)) (node (lf 11511308765289750265880) (lf 1035953270701211748) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12986944728738600517664) (lf 1022425978875985968) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 140754468946156) (lf 140748629180454) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 151734215417860) (lf 9150368781461153497132) (lf 151734215417860) (lf 151734215417860)) (node (lf 15503777987) (lf 1144050653250650166) (lf 15503777987) (lf 15503777987)) (node (lf 136904835915977) (lf 747675609643401230) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178785) (lf 972891874896052304) (lf 3178785) (lf 3178785))) (node (node (lf 1026919682631073957) (lf 8855464070661142249516) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 62128917192781) (lf 9371981929517390020684) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735143) (lf 1044942872669356052) (lf 8523735143) (lf 8523735143)) (lf 3293529)) (node (node (lf 34637770711055) (lf 9150593962542034059310) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076770979996205891734) (lf 9372081021903331885156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 936849882931986464) (lf 8389566565) (lf 8389566565)) (lf 126452897726469))) (node (node (node (lf 1171591) (lf 1035945571099918422) (lf 1171591) (lf 1171591)) (node (lf 173726931304492) (lf 117653516009526) (lf 173726931304492) (lf 173726931304492)) (node (lf 1876195) (lf 138002668585020) (lf 1876195) (lf 1876195)) (node (lf 9445881521099197104318) (lf 1153049059767681072) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972893717) (lf 918828887084285996) (lf 5972893717) (lf 5972893717)) (node (lf 14027399367) (lf 125351037190202) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 891790797719519246) (lf 892971) (lf 892971)) (lf 3457327)) (node (node (lf 3825541159) (lf 963869287981432878) (lf 3825541159) (lf 3825541159)) (node (lf 15101206673) (lf 9150666042126304673878) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 82469546360854) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3514795)) (node (node (lf 1450033) (lf 9372062977818008420398) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 140754333843470) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800679) (lf 140750239547424) (lf 8523800679) (lf 8523800679)) (lf 1135001672419213319))) (node (node (node (lf 1253521) (lf 1117015861950873696) (lf 1253521) (lf 1253521)) (node (lf 17181425840) (lf 1135019264605519926) (lf 17181425840) (lf 17181425840)) (node (lf 9003056068993060733092) (lf 1022439175163199568) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249018097) (lf 114355383959612) (lf 17249018097) (lf 17249018097))) (node (node (lf 14966841487) (lf 1116987273641410604) (lf 14966841487) (lf 14966841487)) (node (lf 100344827939109294114947140) (lf 1117019159478976570) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 140747554865172) (lf 1958091) (lf 1958091)) (lf 3506491)) (node (node (lf 15637815465) (lf 1135002771930923054) (lf 15637815465) (lf 15637815465)) (node (lf 14564352197) (lf 1117019159478976602) (lf 14564352197) (lf 14564352197)) (node (lf 9445818464107210014896) (lf 855766398747000854) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3408241)) (node (node (lf 11879686313) (lf 126455917625402) (lf 11879686313) (lf 11879686313)) (node (lf 12765696389844703002698) (lf 1022413882503069718) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 13872496543863466033208) (lf 140751984590880) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 12080332805))) (node (node (node (lf 1187983) (lf 1117024658043895920) (lf 1187983) (lf 1187983)) (node (lf 13758963909) (lf 1117015860944044086) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 1044913185855012878) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 972881979291402302) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 9298122878036193493036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966988999) (lf 1026932871938129996) (lf 14966988999) (lf 14966988999)) (node (lf 7315497005) (lf 936845484885409812) (lf 7315497005) (lf 7315497005)) (lf 3375437)) (node (node (lf 11068532859376786292772) (lf 9298077843139431333934) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 103367511432038939215151126) (lf 9298194964217533874272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 1044925280483049504) (lf 2023669) (lf 2023669)) (lf 3219847)) (node (node (lf 1098979476296319140) (lf 1080981570393604182) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 17114587351) (lf 17180680224) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 792724800056721446) (lf 1024123) (lf 1024123)) (lf 126452897726518)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456442) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16711622837) (lf 1144039661758300260) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490641) (lf 140754334122032) (lf 141302345490641) (lf 141302345490641)) (node (lf 14093884496544902529086) (lf 855780692398161968) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777027746147745798) (lf 98967589699628) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1646665) (lf 1008918473160097850) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1153018271159943182) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293473) (lf 999913472794525776) (lf 3293473) (lf 3293473))) (node (node (lf 88859811084653856798556166) (lf 8855473077860397006892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716473473078755400) (lf 9298276018015710412876) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114734831) (lf 114355383959572) (lf 17114734831) (lf 17114734831)) (lf 3440987)) (node (node (lf 97318524510351) (lf 8855464071760653877294) (lf 97318524510351) (lf 97318524510351)) (node (lf 53332287348809) (lf 9298276032309361573990) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114357) (lf 104457765879840) (lf 16712114357) (lf 16712114357)) (lf 918828887084204037))) (node (node (node (lf 204807) (lf 1144031962157006934) (lf 204807) (lf 204807)) (node (lf 69823216705591) (lf 126450682773558) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 127550328954940) (lf 1876069) (lf 1876069)) (node (lf 17249067261) (lf 855785090444673080) (lf 17249067261) (lf 17249067261))) (node (node (lf 12416393367) (lf 1026915279751790636) (lf 12416393367) (lf 12416393367)) (node (lf 14564270277) (lf 138546787336250) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1153035863346249742) (lf 909355) (lf 909355)) (lf 3309873)) (node (node (lf 7046766629) (lf 1080962878293278766) (lf 7046766629) (lf 7046766629)) (node (lf 132506252353741) (lf 9372062999808240975958) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363537) (lf 1153011674626949142) (lf 141303419363537) (lf 141303419363537)) (lf 3359079)) (node (node (lf 62125695688721) (lf 12080332854) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101272265) (lf 124806381305876) (lf 15101272265) (lf 15101272265)) (node (lf 7986798647) (lf 936857579513495584) (lf 7986798647) (lf 7986798647)) (lf 918829990555516974))) (node (node (node (lf 1646745) (lf 1035953265466703877) (lf 1646745) (lf 1646745)) (node (lf 4765294659) (lf 1035945568885194806) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 140754334384208) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195139) (lf 999917870841004092) (lf 3195139) (lf 3195139))) (node (node (lf 158336117121048) (lf 918828888023990316) (lf 158336117121048) (lf 158336117121048)) (node (lf 12249124504285802504260) (lf 1135039055815114810) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1663147) (lf 6174277652) (lf 1663147) (lf 1663147)) (lf 3309885)) (node (node (lf 3959791659) (lf 95663551889454) (lf 3959791659) (lf 3959791659)) (node (lf 16376332498) (lf 1135039055815114842) (lf 16376332498) (lf 16376332498)) (node (lf 9445818463007429755056) (lf 8560181045397803286550) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3359091)) (node (node (lf 132503030833297) (lf 139650057355322) (lf 132503030833297) (lf 132503030833297)) (node (lf 68725987057741) (lf 124804636835862) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905775456473) (lf 1044957166320730144) (lf 136905775456473) (lf 136905775456473)) (lf 125356405981191))) (node (node (node (lf 5435957263) (lf 1144050653250650119) (lf 5435957263) (lf 5435957263)) (node (lf 1026932878649893058) (lf 1080989262411497526) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129454243881) (lf 7305586271203111387150) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326223) (lf 140750239793214) (lf 3326223) (lf 3326223))) (node (node (lf 10773348921001831055364) (lf 1035922479141044268) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14966988943) (lf 1144026463994593356) (lf 14966988943) (lf 14966988943)) (node (lf 16175177901) (lf 936849882931986452) (lf 16175177901) (lf 16175177901)) (lf 3539277)) (node (node (lf 11879686315) (lf 9150548926545760272430) (lf 11879686315) (lf 11879686315)) (node (lf 122610110881991) (lf 9372026976508780085344) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 855775192826560544) (lf 2007219) (lf 2007219)) (lf 3441021)) (node (node (lf 34638441930791) (lf 123157382692954) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843297) (lf 1022431475628900388) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 140748628918310) (lf 2072827) (lf 2072827)) (lf 139647037456438)))) (node (node (node (node (lf 13020446854) (lf 1035940073541779532) (lf 13020446854) (lf 13020446854)) (node (lf 16711622809) (lf 1144040761269928038) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668568) (lf 1130517868027969592) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358953183) (lf 7969930285327948841008) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 117657945956486) (lf 1008905284121002028) (lf 117657945956486) (lf 117657945956486)) (node (lf 7047028807) (lf 1117004865827602490) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063144) (lf 855761998687207438) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260709) (lf 1153049061915164752) (lf 3260709) (lf 3260709))) (node (node (lf 783718705347707014) (lf 9298239971626505338924) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 101553901350691461164236816) (lf 1117010363385856086) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958119) (lf 127550328897556) (lf 1958119) (lf 1958119)) (lf 3277149)) (node (node (lf 131403519221903) (lf 8855473078959908634670) (lf 131403519221903) (lf 131403519221903)) (node (lf 12691792317210438467608) (lf 9372063014101892137072) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007269) (lf 122052099407904) (lf 2007269) (lf 2007269)) (lf 1008900880973791237))) (node (node (node (lf 598033) (lf 126452897726554) (lf 598033) (lf 598033)) (node (lf 17114325167) (lf 139646432919606) (lf 17114325167) (lf 17114325167)) (node (lf 107598382910851810972958756) (lf 1130517868430622782) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 17249067233) (lf 999900278654992440) (lf 17249067233) (lf 17249067233))) (node (node (lf 1237135) (lf 1135001672419295276) (lf 1237135) (lf 1237135)) (node (lf 15638143177) (lf 1080987063388209210) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 1153043559927758862) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178809)) (node (node (lf 11342766245) (lf 918829986595913774) (lf 11342766245) (lf 11342766245)) (node (lf 8855446076609772716176) (lf 1117015860944044122) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419347153) (lf 1153018271696814102) (lf 141303419347153) (lf 141303419347153)) (lf 3309929)) (node (node (lf 11216124826914660876304) (lf 136351522422838) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711884953) (lf 124808529051668) (lf 16711884953) (lf 16711884953)) (node (lf 16712130775) (lf 972891874627551264) (lf 16712130775) (lf 16712130775)) (lf 1035923578652311557))) (node (node (node (lf 1679505) (lf 1135032459483644004) (lf 1679505) (lf 1679505)) (node (lf 8338874188302428700867) (lf 123151745499190) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 127558583386204) (lf 135805324288167) (lf 135805324288167)) (node (lf 3514795) (lf 140752387293244) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 9150503889449974857772) (lf 1335331) (lf 1335331)) (node (lf 130306155323589) (lf 1144052852273938490) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 90166127788052) (lf 8389533805) (lf 8389533805)) (lf 3227973)) (node (node (lf 11745468587) (lf 1080959575597203502) (lf 11745468587) (lf 11745468587)) (node (lf 1761367) (lf 1144052852273938522) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 972859989058846742) (lf 958515) (lf 958515)) (lf 3539315)) (node (node (lf 1466419) (lf 1026932877306921036) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 6644269088) (lf 69825498701915) (lf 69825498701915)) (node (lf 141303956054201) (lf 1153012775078117412) (lf 141303956054201) (lf 141303956054201)) (lf 138550545711109))) (node (node (node (lf 1187983) (lf 783720896786710572) (lf 1187983) (lf 1187983)) (node (lf 98531217821732469624815622) (lf 1080990361923141686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 936826793187606542) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277077) (lf 140750642446404) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436579) (lf 1144008871808548908) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966907023) (lf 9298167931624653324364) (lf 14966907023) (lf 14966907023)) (node (lf 16980484301) (lf 104457765879828) (lf 16980484301) (lf 16980484301)) (lf 3359063)) (node (node (lf 15906250925) (lf 1026916379263713326) (lf 15906250925) (lf 15906250925)) (node (lf 119311441649815) (lf 8855473108646722584676) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 1044926379994693664) (lf 2056403) (lf 2056403)) (lf 3359103)) (node (node (lf 93696104730989123407855654) (lf 138550545711194) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690018385) (lf 91266109374502) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020088513050675347548) (lf 8191210143922015158310) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 117656804573242))))) (node (node (node (node (node (lf 155655) (lf 126450682773509) (lf 155655) (lf 155655)) (node (lf 66524279136281) (lf 1117015864970772576) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555735073) (lf 140754334040102) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606975724) (lf 936839988132839462) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14027202705) (lf 8264925065921484406828) (lf 14027202705) (lf 14027202705)) (node (lf 15503794375) (lf 1135039055815114806) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803303) (lf 7305649321597894688782) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227927) (lf 999907975236386886) (lf 3227927) (lf 3227927))) (node (node (lf 810742502202319010) (lf 9298167914032467279916) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1071978771065127054) (lf 9371972922318135263308) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584211047) (lf 104459779162132) (lf 7584211047) (lf 7584211047)) (lf 3211609)) (node (node (lf 26941189316623) (lf 1144009971320176686) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571270) (lf 9372026978707803340900) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 1044931877552914464) (lf 2007157) (lf 2007157)) (lf 3506559))) (node (node (node (lf 188423) (lf 117656804606038) (lf 188423) (lf 188423)) (node (lf 11585104750433446281258) (lf 1144050656874578040) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 843875) (lf 107758783856700) (lf 843875) (lf 843875)) (node (lf 9445881521099734106334) (lf 999895880608481328) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5972893719) (lf 1135006073687605292) (lf 5972893719) (lf 5972893719)) (node (lf 7047094345) (lf 1117010363385823290) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 855762000700489742) (lf 909421) (lf 909421)) (node (lf 3375405) (lf 1044957166320730204) (lf 3375405) (lf 3375405))) (node (node (lf 1384489) (lf 98967723884590) (lf 1384489) (lf 1384489)) (node (lf 15101206729) (lf 9371954913417183887446) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 828744798566613014) (lf 1974385) (lf 1974385)) (lf 3440993)) (node (node (lf 8781505959783715651726) (lf 9298239972726016966702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16711885015) (lf 78071969841166) (lf 16711885015) (lf 16711885015)) (node (lf 8121147495) (lf 104459779162144) (lf 8121147495) (lf 8121147495)) (lf 1035922479140667397))) (node (node (node (lf 1253511) (lf 1035951066443415557) (lf 1253511) (lf 1253511)) (node (lf 17248493745) (lf 1035940071326974006) (lf 17248493745) (lf 17248493745)) (node (lf 130307497435301) (lf 140752723689542) (lf 130307497435301) (lf 130307497435301)) (node (lf 17249050865) (lf 140750642249788) (lf 17249050865) (lf 17249050865))) (node (node (lf 1827007) (lf 1026915279751823404) (lf 1827007) (lf 1827007)) (node (lf 1663171) (lf 1080989262411497530) (lf 1663171) (lf 1663171)) (node (lf 1941675) (lf 936831191234035732) (lf 1941675) (lf 1941675)) (lf 3391803)) (node (node (lf 12416524453) (lf 1035923578652377134) (lf 12416524453) (lf 12416524453)) (node (lf 1761491) (lf 1135032458745249882) (lf 1761491) (lf 1761491)) (node (lf 132506789224625) (lf 82469546590230) (lf 132506789224625) (lf 132506789224625)) (lf 3539307)) (node (node (lf 11879702673) (lf 12080332858) (lf 11879702673) (lf 11879702673)) (node (lf 12765696389844770185298) (lf 127558583386132) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 66527500640313) (lf 118753430536224) (lf 66527500640313) (lf 66527500640313)) (lf 112162266251269))) (node (node (node (lf 9961448974183116652550) (lf 1135033558256893957) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 13758931139) (lf 139646433181750) (lf 13758931139) (lf 13758931139)) (node (lf 8781695141208057757862) (lf 140753059471464) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260681) (lf 8191291221909447508030) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 8412679162496524402732) (lf 11476983971) (lf 11476983971)) (node (lf 14027415751) (lf 9150548943038434689100) (lf 14027415751) (lf 14027415751)) (node (lf 7315693613) (lf 1044926379994693652) (lf 7315693613) (lf 7315693613)) (lf 3260743)) (node (node (lf 33538393350181) (lf 918829987535618094) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834326425623) (lf 9371972933313251541088) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 936838887815544864) (lf 811059) (lf 811059)) (lf 3449251)) (node (node (lf 134702591025317) (lf 1144026467618766924) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101321431) (lf 16845078560) (lf 15101321431) (lf 15101321431)) (node (lf 9187586568371679461560) (lf 936838888621211684) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 9060433974)))) (node (node (node (node (lf 548875) (lf 136347495383047) (lf 548875) (lf 548875)) (node (lf 1405189058262794264) (lf 1080989266974998628) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12986944728738600452128) (lf 1022431476434206768) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 139105000128748) (lf 1153049059096592422) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1237015) (lf 9297942734051098345516) (lf 1237015) (lf 1237015)) (node (lf 127008023044291) (lf 1144052852273938486) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803301) (lf 1153012773601722382) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211553) (lf 8191327260602071187536) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 62127843418129) (lf 9150666036628746534988) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 140750642249748) (lf 7449927727) (lf 7449927727)) (lf 3342681)) (node (node (lf 91277957943850287122169894) (lf 9298167915131978907694) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061472918) (lf 9150666050922397696102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980582645) (lf 101161244229664) (lf 16980582645) (lf 16980582645)) (lf 98967589584901))) (node (node (node (lf 1237127) (lf 1080981567373705302) (lf 1237127) (lf 1237127)) (node (lf 173731159187500) (lf 6040272950) (lf 173731159187500) (lf 173731159187500)) (node (lf 1892579) (lf 118753900298300) (lf 1892579) (lf 1892579)) (node (lf 9408965512754617893054) (lf 101161244262456) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825475609) (lf 963864884029079596) (lf 3825475609) (lf 3825475609)) (node (lf 14564270279) (lf 126450683035706) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 1153030365788028942) (lf 909411) (lf 909411)) (lf 3178801)) (node (node (lf 7046766631) (lf 98967724179502) (lf 7046766631) (lf 7046766631)) (node (lf 16174948497) (lf 9298239994716249522262) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 1044917583901622294) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391845)) (node (node (lf 26941189365801) (lf 9372080992216517935150) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709622509721) (lf 124804636262420) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800663) (lf 936856480001851424) (lf 8523800663) (lf 8523800663)) (lf 95666571755566))) (node (node (node (lf 1384593) (lf 1135030259721961477) (lf 1384593) (lf 1384593)) (node (lf 140750240546992) (lf 1144026463994478646) (lf 140750240546992) (lf 140750240546992)) (node (lf 9003074083391570215076) (lf 1130525566220091472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249018081) (lf 999913472794427452) (lf 17249018081) (lf 17249018081))) (node (node (lf 122058542596238) (lf 1135001672419328044) (lf 122058542596238) (lf 122058542596238)) (node (lf 12249052440094493458500) (lf 1135033558256894010) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1958059) (lf 96760244731924) (lf 1958059) (lf 1958059)) (lf 3522875)) (node (node (lf 15637881001) (lf 1144009971319881774) (lf 15637881001) (lf 15637881001)) (node (lf 16443449541) (lf 1135033558256894042) (lf 16443449541) (lf 16443449541)) (node (lf 8892402629997261095088) (lf 1153025968278323222) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3441009)) (node (node (lf 132503030833321) (lf 131953475846202) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332555817037) (lf 82470016352278) (lf 53332555817037) (lf 53332555817037)) (node (lf 113643491687329514818043960) (lf 122052099670048) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 12080701530))) (node (node (node (lf 1433743) (lf 1135039056553410672) (lf 1433743) (lf 1433743)) (node (lf 125907840344261) (lf 1135030259721961526) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 140747017977870) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244303) (lf 8191327250706466537534) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 9371909854331165917228) (lf 1351717) (lf 1351717)) (node (lf 16040730823) (lf 1080976068271882316) (lf 16040730823) (lf 16040730823)) (node (lf 16175177957) (lf 96763197653012) (lf 16175177957) (lf 16175177957)) (lf 3440973)) (node (node (lf 11068532865974057410602) (lf 9371864819434403758126) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 103367511405016791359471638) (lf 9371981940512506298464) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056437) (lf 140748494503968) (lf 2056437) (lf 2056437)) (lf 3375485)) (node (node (lf 134152566751396) (lf 1117010367412633686) (lf 134152566751396) (lf 134152566751396)) (node (lf 1827031) (lf 17181925408) (lf 1827031) (lf 1827031)) (node (lf 1040507) (lf 1153018272770555942) (lf 1040507) (lf 1040507)) (lf 131950455947318)))) (node (node (node (node (lf 1335431) (lf 112159246467148) (lf 1335431) (lf 1335431)) (node (lf 136901614280873) (lf 1080990366486626406) (lf 136901614280873) (lf 136901614280873)) (node (lf 141302345441489) (lf 101161714024504) (lf 141302345441489) (lf 141302345441489)) (node (lf 14093884496544902398014) (lf 1153025970023153712) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84023517546404981246148614) (lf 918833291573428268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4899528773) (lf 1026932871938015290) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899561) (lf 7674674275065304383502) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326241) (lf 1044949469739319376) (lf 3326241) (lf 3326241))) (node (node (lf 96218610196643) (lf 9298194935630231552044) (lf 96218610196643) (lf 96218610196643)) (node (lf 12396644407632368042000) (lf 9372062994310682837068) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1974511) (lf 999913472794427412) (lf 1974511) (lf 1974511)) (lf 3473755)) (node (node (lf 105015240155303) (lf 9150611976940543574062) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526963769431) (lf 9372063008604333998182) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 114354578489376) (lf 16980549861) (lf 16980549861)) (lf 918828887084204039))) (node (node (node (lf 598023) (lf 123154362794074) (lf 598023) (lf 598023)) (node (lf 69823216705583) (lf 131948912001078) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 17180680252) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358969585) (lf 7674737348549831868472) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 14563877015) (lf 1035922479140749356) (lf 14563877015) (lf 14563877015)) (node (lf 15638012101) (lf 139646433181754) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 972855591012335630) (lf 811083) (lf 811083)) (lf 3408183)) (node (node (lf 3825606697) (lf 1116991675312308270) (lf 3825606697) (lf 3825606697)) (node (lf 123709085556881) (lf 9372081014206750490710) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 7674593214670058078230) (lf 132507191877809) (lf 132507191877809)) (lf 3408231)) (node (node (lf 11215841098488869093392) (lf 123157382692918) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950553) (lf 124806918242324) (lf 16711950553) (lf 16711950553)) (node (lf 7986667575) (lf 108857825738784) (lf 7986667575) (lf 7986667575)) (lf 963865986829303854))) (node (node (node (lf 1646761) (lf 1080989263955099748) (lf 1646761) (lf 1646761)) (node (lf 5570601027) (lf 1080981565829988406) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798886) (lf 1130525566756962392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227907) (lf 140751984590908) (lf 3227907) (lf 3227907))) (node (node (lf 158336117121040) (lf 8265060173910305767468) (lf 158336117121040) (lf 158336117121040)) (node (lf 114912724082885) (lf 1144046255204073530) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023323630321834) (lf 127550328406036) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3350935)) (node (node (lf 3959808043) (lf 1008901980485533742) (lf 3959808043) (lf 3959808043)) (node (lf 134154915823812) (lf 1144046255204073562) (lf 134154915823812) (lf 134154915823812)) (node (lf 974965) (lf 936831192039817238) (lf 974965) (lf 974965)) (lf 3391859)) (node (node (lf 16174686377) (lf 963882482523619404) (lf 16174686377) (lf 16174686377)) (node (lf 1567305453124927564) (lf 1130525562327777302) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 141303956283577) (lf 140752387293216) (lf 141303956283577) (lf 141303956283577)) (lf 126455917625349))) (node (node (node (lf 3288604689) (lf 1144050653854679160) (lf 3288604689) (lf 3288604689)) (node (lf 1630279) (lf 1117018059967332406) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 7674521152677973508110) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178773) (lf 1153043563148984382) (lf 3178773) (lf 3178773))) (node (node (lf 10773348923201055662084) (lf 1080958476085837868) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16040730767) (lf 8412724216084984234060) (lf 16040730767) (lf 16040730767)) (node (lf 16980484325) (lf 101161244229652) (lf 16980484325) (lf 16980484325)) (lf 3244369)) (node (node (lf 11611234469) (lf 9298122879135705120814) (lf 11611234469) (lf 11611234469)) (node (lf 135804653084887) (lf 9298276029010826690656) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056439) (lf 936839987327189024) (lf 2056439) (lf 2056439)) (lf 3473789)) (node (node (lf 34638441930775) (lf 125356405981274) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690051161) (lf 124805576359972) (lf 53332690051161) (lf 53332690051161)) (node (lf 2089211) (lf 7674701309857208188966) (lf 2089211) (lf 2089211)) (lf 112155286781957)))) (node (node (node (node (lf 172037) (lf 1080976069815566412) (lf 172037) (lf 172037)) (node (lf 1116994424494424216) (lf 1117024661063794800) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 140752589668560) (lf 124806918537272) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304358953151) (lf 936845485690978352) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1253401) (lf 1026919682630516780) (lf 1253401) (lf 1253401)) (node (lf 5436416069) (lf 1135019264605519930) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 936826793187835918) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309861) (lf 999917870841036888) (lf 3309861) (lf 3309861))) (node (node (lf 8486285992611741450374) (lf 9372026947921477763116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027432137) (lf 1135024762163773526) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 17180622868) (lf 16040911023) (lf 16040911023)) (lf 3162463)) (node (node (lf 105015105872015) (lf 9150620984139798331438) (lf 105015105872015) (lf 105015105872015)) (node (lf 12691900403601495359512) (lf 9372081028500401651824) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16443547829) (lf 127550328635424) (lf 16443547829) (lf 16443547829)) (lf 1008900883591462956))) (node (node (node (lf 598041) (lf 131950455947354) (lf 598041) (lf 598041)) (node (lf 2089151) (lf 963882476215304246) (lf 2089151) (lf 2089151)) (node (lf 107598678076771388835266596) (lf 138001460723774) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304224751857) (lf 1044936275599786040) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1564823) (lf 1144008871808253996) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 1117015860944044090) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 1153049057485979662) (lf 1958125) (lf 1958125)) (lf 3211577)) (node (node (lf 11879653543) (lf 963865983540707374) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 1135030259721961562) (lf 1728595) (lf 1728595)) (node (lf 141303419347121) (lf 7674674279463350894614) (lf 141303419347121) (lf 141303419347121)) (lf 3359083)) (node (node (lf 11879702701) (lf 138550545711158) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930329) (lf 138002668584980) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783975) (lf 114355383959584) (lf 17114783975) (lf 17114783975)) (lf 1080959577141149742))) (node (node (node (lf 1679533) (lf 1144039658738401380) (lf 1679533) (lf 1679533)) (node (lf 1613893) (lf 125351037190198) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 17181925468) (lf 128108608413863) (lf 128108608413863)) (node (lf 3383707) (lf 140753058463804) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 9298077842039919706156) (lf 2617548835) (lf 2617548835)) (node (lf 14027432133) (lf 963882476483821644) (lf 14027432133) (lf 14027432133)) (node (lf 7584194637) (lf 1044925280483049492) (lf 7584194637) (lf 7584194637)) (lf 3260741)) (node (node (lf 11611234467) (lf 1116988373153038382) (lf 11611234467) (lf 11611234467)) (node (lf 48934106587159) (lf 8486529217773582450784) (lf 48934106587159) (lf 48934106587159)) (node (lf 974947) (lf 8560262110191096102934) (lf 974947) (lf 974947)) (lf 3252619)) (node (node (lf 3959873587) (lf 1035940076561678412) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701911) (lf 138001460477984) (lf 69825498701911) (lf 69825498701911)) (node (lf 136904835801273) (lf 1153018272636338212) (lf 136904835801273) (lf 136904835801273)) (lf 138550545801340))) (node (node (node (lf 11879456911) (lf 783720897055146028) (lf 11879456911) (lf 11879456911)) (node (lf 12027736550504451858438) (lf 1117019159478976566) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108807751456828358694338600) (lf 972855590743441422) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293461) (lf 7969930297422576746566) (lf 3293461) (lf 3293461))) (node (node (lf 99517413531813) (lf 8412724198492798189612) (lf 99517413531813) (lf 99517413531813)) (node (lf 1071978771065159878) (lf 9371954907919625748556) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16980484269) (lf 114354578489364) (lf 16980484269) (lf 16980484269)) (lf 3408215)) (node (node (lf 15906218149) (lf 1035923578652672046) (lf 15906218149) (lf 15906218149)) (node (lf 135804250415255) (lf 9298194966416557129828) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 140748628738080) (lf 2056371) (lf 2056371)) (lf 3383707)) (node (node (lf 93696104730989123407855638) (lf 139650057355354) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690018337) (lf 1022425978204897318) (lf 53332690018337) (lf 53332690018337)) (node (lf 14020088513050675347516) (lf 1153025969352065062) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 9060433978))))))
set_option maxRecDepth 524288 in
private def p26752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f428889371e3201bc18281a707b208c430b4f99871e289c4e885ef09b23e6c3be877f0ede3e647cd877d0efe1dbc7cf8a11084a1e143a98743071e289c28489fb13a217bc26c82c1097a055445284ff1f393e7e4fd89d109f213dc4f18f9d944a0f4c7cb4f9b871e289c7cd85090bde3c6430a4f9b9e4227427ccc9e30a0213f479988a5045628927cac29108c5158e3be86c50bde18542b18220871f0e3c4fd4f919d661dba1c7c38f13a23e4431a8a251f2e1dd43b387591f2a278c27c8a11084a163411f83f30be6130c25f862f0b4617044de89ef03be0d042b54f9593a23e4431a8a251f2e1dbc3bf871105823e527cbc5f309b217f4301858d0456284427d88a49f2b17cc26184bf047e3e4c4f783f10b8218ba7c9c34107b60f127c8c63d140e0f441e78a2509fa278a7c7c3d313f53e362d6850d0c253ce63898f389f17099c00e460989e2191c3044f8986460c0a7c3c2c305c93e1615b80589f071a4c7c0c45b00853dfe34886c18ebe1b02361c7210d850db61a0836c9efb0e8c20e4f7b89e6152a7bcc5091ec53dde28486129eeb14642a84f738e8612f27b8c5150c4d3dbe28c81a28ee31704313465b8cb61dc2794c5f1058213a4794465f8cbe1dbc2ff4f6d80de0c127b5c27305c93d8e2f887131ec63ce27b4c32108353d9e2ba858306a93d961c983549ec71c44309865f0aae1dbc2fe4f618efe1c4279cc5f107920f1c2598f388c3317bc30c4f5f8a2e152a7aec5990c153d6e28a862c8e5716c430b47138bda1df43c0865f0cb61dbc3898f5a8cbb19743954f5b87920f1c255855b0bf93d662cc83549e9313ac7a486129eaf0d2400e438f8c7a281a1c4c38f0af20e227aac5110bde16c411c86149ea7145c26b4f51858e00727a7c5ef0bfa3c7c7a6c5ef0b5a143430a4459884e11627a5c42f0a3a0a442e1846a9e933c7c3014f47828604f42254f45885e10cc08f4f439d76184a7a0c65f0e7e12f238cc65d0e313cfe1dc80589e7b1dcc38942c5858a00725c7cb8f0e253cee39c87829e7315843094f37886210cc00e4f3389fa13e45128f3314213cd63bb86f18ea61bc2306c4fd0c193cce2c685fe9e631dc43b9874c9e5f3abc3a54f2d8efe1d2a795c2c10bde3ca63c0865b0e261df432f876f07a617f42ad83c49e4f1424792c5ef0c293c8e27d81809e4308d44de4f1f9e0a1df239cc7670e713c760ab818e9e37054c0d8818e8e831d0425e47038e761d4c3814f198b6226f278bc61b1e073c0c0c74f15897a1c5c789c7530e853c460ef82209e1f055c0ef82288c2717bc3094f0d861614b2785c5990c0d3c261e282d10e221dfc3764f078e223c163bf876e8d5b1d4c35641918bde055c11b81910c363c0e35687530f093c06018811d0a3e3b7a22dc7490ccd066e018845b0336047a0f8c13d01c2042a0f4c1e90aea07c277fc031027e065c08e4efd8cf21db43474efb8af6160c1c3437386e60ddc2c24ef99df2372c1538dbc9df30aa41528dc29def117c1588ee69deb03840844ef38b4207aa778c2f91dde0a4c176825905c93bbe15582ad05c93bb605c82bd0d613bae28e82c309ad3ba609581391af93b9e0188ee69acb04e409a8d648d6300c40a08058801b04c4006800102ce03c435881b69dcf048400d82929dcb00cc15880589dc737642958dc49dc310bc2fb85bf0b091ac635886998eda1a6276fc13d006203840904edd806204fc09146e38ed61b8a76dc5f70b723b6a198c33100b13b6e291823d0c513b662fa84f70b2e182276ac21b043a0162769c2bb00b13b4676886050ede197c3628755044212e42b54ed1895212b42b582210eb21d9c3644ecf876e107275fc52506113ace3bf86c49d6317bc0ef85b104523b1c30a4b939dae102a5c7c65b0f012df6145801c969701bc0d34b098bde08dc28881570c323b1c11246c7972617bc76d8eb117221b1c3b7865f0d8a1c443be8b4b1d66158476c46c78d8e3ac45c88b930bde285c5848b8f1d7e2df427185fd07aa3b5275fc5a1085a13ec082844f089607c4138814f1d7d2e3e2c385890b1a2e3c5be8ed315952c2676785870b1a2df421684fb020a113c1398b0909d20f543014ecf9d9e180275fcacb1da2128a758c5990d8e29f627f860e8d8f1b1c5a54915885a1122363cacb1726245475f8b911dba1e0432d86c71d623afc5c88a7d142d3b761ee85ef0b1e2e3c2d286171d622b2a75fcebf0cbe1dbc5c985ef1d9e13ac301822b15953afe5c985ef0d8a1c4475f8b911db62b2c0aa822b1db215a41134edb87ba2d2a76ccb4b07a20f1a759c5ef0c2612cc1e883c51d662b2a75fcb4b0bea2e4c76c8ebf16113b661ee87110bde0f3c16083c89daf3abc391458f8b1e17d4321860a9dab017c5844ed384562454082821503e13b4676786010bfa08ac2718915142e2df410a8595020a07c2767c3d116953b360828ecb885a09cc2274ec98bde185c30c8557094e17fa763c7811d8b1dcc363460f8bea183a53ec59b0bea2e4c2f7860f09fe24540aa822903be29f2761c2b709453b062f787110e26197c32d876f0f0217f425386129d7f166427e860e9d7b17bc28881530c2a3aee25e87810e831dcc3a04eb98bee18f475bc23f0c593ad60ef82269d6715a425a84b104523ac611a8a7c9d5f1dfc3be4ead842a07aa24ec5990c1d126e24d80570939) (q (ReplayFast.packedGroup 6 0x11c42e44eb58bde3e92758c5ef1e2d1dfe2f88f088ee717b47684703884e1c0a3b6c5ed1e911dae03c8f2c8ecf137479541918a2206423b2c0331de11d7e11a8eb08ebb109c801475b804e3eda3aac4271f9d1d4e2f78f048ea317c47c947498a163c6a39ac2331e1d1cae2f7872a844b17cc1124439884a10e222ac42708a903ce01080f281eb008407a40f1804203c2131c02304c50986011826084cb008c1324097804e025a04ac0270129026601380988127009c0494067804a019a032c02500c901a60128068822b00a408a41138052044a046c01f011903de01080f68117007c045472f8be63ad213dc02b04f509f6015827c84f300ac13c428180560a0213fc02b04fd185e2f7861688af109c22b472d8ee61cba335c77f0cd51bf63bf87348df31dfc37e46df8e921b7a352c7490d491a763a4869c8d671d2435946718e9219c2373c7490df11b763a486e68caf1d7c32b46d98ebe1b72351c75f0d451a1e3af86868cf71d7c33d46ab8db21aaa379c72d0de51d1e3a98f728e7b1d4c3a847318ece1d92370c7670e611b5e36b86e08e1f1b5c38746fb8dae1bea375c6d70dd51c86390873c8dab1c8436a46b58e421ad234fc7210d3d19563b686548db71db436d46d18eda1b4238fc76b0e3d1a863b586a08ad71d742b547458eb615aa335c7550ad512f63a384bc8cd31d1425e40438cd6010a331c6690085198633180428cb3198402140158cb2005232bc6570029195632a80148d9f1b3c36c87890c3508862f98220845317cc11442238be6088a113c5f3044d17f62f685fc8c0b17b430246038bda180a30dc5ef0c350f262f883c8879b17c41e643c58be20f121e3c5f1078d0f2e2f883ca8877109421d443d884a10f221fc425087d075627a81d49fb717dc7ed4fd5885e3f527fbc3231fed3fc62798ff09eb717dc7ad46098bea18227b8c5f71ee11dc62fb8770833704fc0cd4f01827a3c027aec5f51eb93d1e2168f468c1b17d43064ef5827a3bd277bc1431ded0476018811c823f00c408f412180620482092c03102490a4e01982928c5717dc31546298bee18a2316c5f70c59189e2fb86268c5f17dc31741238062048a305c5f50c1503b621980ec84bb10c412e446b885e11aa04ec02f0139112e216844a889b10b42264469885e11a2233c42f08cd1196217846488c710bc231444f885a113a303c5f50c0d3ffe2f68ffe9ffb17b47fe444989de11227a2c0311e893b6e31c8edaa00f01dc03d8d8ca00b0d2c00e50038a1a115a800c02d006206927ffc5f10be62ad27fec5f10bde2d727cac5bd0a2e10bc2438f949ff700cc1c44f8f8b263e3a0eac1d51e6532a665481871bfd3fe62de8593074e17924d0c5110a1a26826d8cdb1086e35aa2f5c34706ad17a62f4856d0bd53fde28b82c306093fd61d983889fe7012400b810a9fe3145c19185509e67145c799465f8bda197a7f7c4270a1e16d408884568ac717b42b14fed8b1a138c2ffc5ed0bfd3f9e2178fe68d531d4c3544feb840607a27f4c51706560c1a300c5ed0c013f9e24385bb1fa93f9628b832b0aa13f8e289854c9e0b0d041f083c68ac717fc78285628d8b0f84309465f8cbe1b127f0c5f302ae08cc1104fdf8d5a1b2a3acc767067e1d627eec12918053f6e28a86289fb3145c195854a9faf145c2a64fd58a261192388c7110efe1c8c2054fd38a3207242a64449885a164424784489fa30e9c1c347338ea61cca7a4c3d107ba3d22336c0250ed619b40324fcf8a1a11527e6cfc906353f2e37c87490d2519963af866500853f2637d80d30dae1a5a7e3c7310ece1dd27e2c0b500b13f0e1ba837d019d3f0638286838ed61a0a3abc7730eae15aa603cbdb03f2301a333c66700853e9e7d386868cf31db433c4aff87a62bfa7dfc2a107411c26384875f1f7b1a4406d4fbb8d6a1c843394fb987a60f4440c4fb7811202527dac33b00b13e6611c8960947728ec7cc8a8e9f67077c4df4fb18f061ae63b386b89f5f1d9c3acc7590ad53eb63af87089f571a347d4c76b0cd93e9e3af86909f4b16b4286838d07160f6413b861b1e7611527d1c73b0d953e8610e8eb89f3f08cc54747038b660dac38184549f3b08e451d4f9b846a3e6611b894c9f2f00cc1814f8f877a1792799c32f0aa120e641c80588ccf199c04587490cf9116e021845b0e153cb615280b108120e8418e87090ebe1bda34dc75f0d353c6604080589e1702e402c4eb983b2075c02c449d8a32069a1adc5f509390d4e1a9857306b53ade2f982350e551cfe2fa8f0a871f0e3c4e847018ece1c0230ac4bd0a5a3cb439f438f8c2a28941c784c31eb91df604380588e871b6436746158c2a1d0c1f98a268e8718541ec8743114a14044f184f5143e142478c86130efa1dfc3b78f8f1f2d18563a188a50a02278c75b8a271f1e3e5c3b7877f0efa3c6427a8a1f0a1217cc79086149d6f0e3c26184bf1d6d1aee35d873b8ea61cea1f5c3eb1d711d0e3a1877f0ede08ac2f984d91f2e3ccc7c789e29e2712f478986ca9e2317cc11a8f108e871b140aa822b0be60e3c26184bf1f32289c1f9862d04621d0a7cccf2102aa08ac36285f30e8708840ef89bc871f136426384c5097e0e3c51385ef13a227ec7cc8a1f0a7a13cc29f84f509e213bc4f188a5144a2844160815507a610947cb87770ede1d4c3bf87430efa) (ReplayFast.packedGroup 6 0x32d41768cbca32b038408350e58682439281bc46b206e118a8c9c44f029224528a2c58b228946461258549049114de2a0853709ad463e0e9854ca31b16c4792505585860c8c82a5139a2721d828c5c1470219462621785c3216f0d1c85b51878b5e0d042aa50259f9e0f4c8125185a08a184a2aac3d120a1154e2aa84bf0aa5460e27983350a953c1e78383ca8c5318e431451818b520f441cb902b8bfa40ac2e4517f88aa172413b8393070d45f613b830b05fd45ee37e876ea2f31ddc39e852ca2ef0a442e183868d8b16bc36251758cca3ef28b9c30b08da14b28b8c4790b913bae2178eeaa007164c3219002a2df1e0c39885c8a2db3abc7c6516b8e861e247924ecb8b3a3b2a8b4d1430875459e8a185c8a05f17248178454a2cb3c9425a8220a2c7170c23151618906144c2a543af875e10828afc5150ee1457686c8f24a2b7052408651598af20d242f09157856e09d28aac4850bcd454e38c87790c05454628484df061a14b28a7c46d229b06b4297514b84e611228a4c0e1023944ce28485a508f244cc7924ecd8a023b3289ed13d0f093c8e0828f22a1d343a43c146b584e61ad41a98359057a451e1a383c0a28b11e421c51438e5a1d8a8a0ceaf1e491d9e28483dd0ece184a89fc4f905ca24540428497092a016289ec73d0a5d44ee2bc85e6a2733abc30951379e5e184a89ac4531d55421e27d9086a2673cbc29651318d8e2da2040c33d01020c22897c0b5013919d637586749f9301e47e48316a25b022c104912b8d8619fa88bc29704aa022c88b8260a253006c13a80610b3a03ec893c4fb0895110605a8141043d0b7622082dd04e914ee15d833d0a7614cc26b512581b61a3c33c808c8e131c241ce43078bbe445427784a086030c0418351238a3618ba890c4091d49447e02983c0a23b021c19e511b809a0f02089c0930022044a88cc56d0af20d5288bc6d70d0144562ef84a2a2270a743325111898a13540c0510f84220922886c4ff2217166c30742e185b20b8426b51098266008401380a51f01441e0a782bd0bbe1292882c3c10b2616ec2c25103869a0d3c2c2510180fa018287fc67b0cdd43f6044808aa1f7022486645d58baa129425085c307820cd419d827500323e12221c443021543e622284a4a1ef19e404550f5807e010407a808d21e71a7c33f50cd8116433404a50f18abe159c877cf2521db3b1c1105005a00a2df41c350cb9ea2432a875c5a103d607bc0a38108a1030f441ee908080273e0402186890dd6025c0098278a1d31cc42e550e787c24172872c5a9072e0f6c1b550e39caa392c2008d98a1c3129c79247738b6e077c3b950df9f8e10e286ec07300e2360218cc07900ea31ea18ac315007a0c62240c6630e42120286dcd851c46102470f4f0585563c1286cc7310f05435e06f80f0a1ab05e40844ed79dae103a869c4eb0c05434678f8602a19f022c866c6790d09432e28e84d6a193144430d50c7826a3e02862c5a50c2d430e2748602a183158485fc4b3078942f63c387792177186430b84a70aae17f285cc5a5213542de2d085849d63144475850b58a3a170c1488462a1670af425246d5897608a200ac22f0daa0052858c59b0c0d42be2568604a15b05740d350ab835a0922854c4e309d62432853c3b70bc1429608281eea1470c2c18150a1971e0f2284fc5210c5942767a884d6a13717f478f8616a11b0eb484650558a3a415284cc59f122941062c89040896f12dc1e2509789d22be284ac6390c5716e4315509389d617f2848c5bb08d5423e288899ca11b16f42ca508b8b6216ac5ce5089820a07a2812c4e9204916562ca82150bc93b067608f38a10f041422550859e763fba35dc6bb03f9420e21385b51f5d420638986169d9b1674766507f8cd61dba0f9c1f30b9941f62b287469f073e0c068507b8b12404a756c5951d5941e60a08122a0ef014413a50758b420d52839c35506a6167413a5071868e0d52837cf07079141b6290862ea0d7013419e5069847a18ba833c6790cc14196082906389f6113a830c7310d91417e1c982030b9941762d2858920a1416e3c0865b0bf94166271858d0bf9415e07c8180a08316ec820505585220bfa829c4850d69189e2df851b0c4d414676083c5095612cc2fe8f1f0c25413e39287230cb63abc826c5fd094e184a825ceaf078a12cc3095041890a118c23484bf0a3e3d1c820811ca09311b4823c3930b91411678f85fea087147c231504181c2112a81fc27306b140f60f08f8b06b140ee02e8058a073146c2df82af057a118a131c6e50db6098a81bc143023940d63bc85fca0673cf41e250318b1610e2817c6fd0ec109be27c826f12291d1638c8744a05b164c1dd85e4a057196c3b15029829e127a813c58b08e2172a795c1a70352058409046b589f23caa0ddc6b5037540967838604a047167448a50218642407e161901d89f23daa0e3c1c70386016280dc3cf05821d4280cc5230ee1405e1e78fb6a02b08f4291862ca0270f54808c4e90bf93cb627c8f2ca01f1624806c4e907a63f3c805cf070bf940261cb8ea4a00713f43034fcf86820f4c7dbc2c107893e962e083ed1de13e4e0a2810c9ee7053424f4f4985820f22796c59d1e5709cc48a4f1b872e172278bc15704513c3e0a684a29e1316e47784301899a0c02782c25905253bc629086269da3))) (q (q (ReplayFast.packedGroup 6 0x3ed619c8fb4a49b08ec12651af815246ba89fc591227d44162179104a19710bc865500587de401275ac4271d693aee2f78ebaa47f137491f523d89ba48f2001c29b000514ee15c853a800b00ac002519d815246728acc34d22b144b6055912c8d6b167435a45d5856a17523bfc2c10efd45ae2d8916aa44f0aa491351a181464682925c3fb238543c625790f0a4931924306524183be49028c6c5092319491e055808ca43f0acc90f51a78546469a0e7c4f5039d48de09980f0860f0af41835115829e445290ac3e7075d409e2d39026a40f16fc91b42dd85760b728eec2bb2429110e0a484428217051c08550f9829243e28edc14f23b946ae15b91aaa2c3050c8ed50d78252435a8a2c4db228943762779160a1ab051486a50a980ea437218cc07b0631414e2c89052a11b137485450878c9e42323aec5ad0eb91d6e050875a8eab16b43aa47358be61cd2357d0870d5d19163229206a29304f48a44035804a00d2891c5bf224541962cf9064a48b13f41ad4f0181c23c02921c52500de06aa8b5c23522d63c42920c155046a088275dc4271d763d3291fd05b231948f6822918c9ee316e47b8523b879248e65c7861aa1df129c25690eea46f0fc48915235950e2b5411989a69e17052c78540138b8611a2001c02b06ca004c00280030d12025a84cc10721320422079c0df01e548ce2c8844aa4630fbc1c4522f801e019a916c5170a9e1314182522b875a0e22914c5250605489e09d80b30cc9489627a854e8013008c36c866500120982336c4cf09aa0c22005c0d3233a1a34005866ca44708ec0d05221897e133c0c0521f810a0b7c90ec059003209d290dc1bd24331acc34951f9810a47e2769c14d1da547ee2ce91faa42f021c0a6854703b548562a38f0ea427078400e521180360422907c517058613cc26b520d89d20b041e982cc9fb717047ed4f718c6e3dc2905cf310a6148262b985790bc9481e278873ea2373ea434180650016024a0d4c051223506860d484cf0341116e27b845aa40b03ec07652038eee1ccc21f520189e605342a38f8505c947fe0ab875e97f302245fc51fd8c763f6a8fdc4ef089547e616f80608cc7198c23f4ecb89f23b2a8fbc4f9089547d60bb84d6a3e70fec06951f180460a7c7c051ef855e01627d8cfb1226147b637d8316a3d71bac02151e99eae0d528f3c6c3041d479634291e38cf2478605090fca3bf102406c51dd8172177c10f419d84fa067413251db88be04828ecc25504f1470e05491c2a3af17041f6906ca3ab0a6413c51d3829e0162106c0a50276024c10686c30d152fe605090cf17f147462628308a39f123c8e6c4ef0a99472e04491c6a39303447bf820ca38f022c8e2c6790d1e03428e1c089233947061658260a37f0da487d51bd8cf60232889c02b222546ee07281e283cf079c0f28584a25744ac04651b9809a01448a351b784b609d2085c1e5021546d60a784a095ef2bdc59c83d316c946ce78291b18a3a119229dc149010a0b7c8d5801904b6016403083b902ee14ea8d7c01f01b61a3c3488679235b1994003808aa357111413a5195827a46528d4c69101a1199e00f8666a34f0954229827a85ef0d1c1c842eb85d60bdc26b51a58572105c19e46e5852e095413c8261033b1b6c3724195832a067426b42d9810a0b6403050f9856e43e28d1c6c30411468609981f70411467e09480df01e943ee05090fa800b1b747c0800504f146760698efd01153b4e0438ed2a337008c1508f808e5b10ec3968736975301c45d451978156022a7eec0a117f302240494bf197e23f745fc5133802203c25f8c135025e2fc2601cbfb182204ac6014bfb827204bc5fd4375855e0dd287bc4db22653f0604a8fc10739421e7d48066a0333ec45af847916d13ec6238847316c12eae051809490eb0af4250486380da0c12407c4bb07951fc61ed8341078d198e390866286eb10bc218837505251f6e1598274839f073c0a7854c8e1f0acc04282df0679178e156830888b7165c30744418a121694792439f8b3e421a01ac027006a31e21c1c45b073900de25f84c7034d00d60158029195e323c01b845f08c20e7c01a85e10bc60df48974035806a00a46478441193600ac657803708be32fc387838319711f5607481e28e1f00ac0ee8cae873f00ac6578029191e00dc22f8cbf08c200d45d68bab0aea164c2ce844103e2326c645839f1972440c65584370fa90e0627d8914806f00a4647802b195e2eb45d58037024203a4387838123360272387c02b195e00a4647803703ba32e401a85930b3a110464d839f197e0ac4250439f8b260e0e2e387da83bb02dc0ee4037805632bc0298037197207761be809c806f00a464781411936050c65f80350726171c2f487da806b00a4647802b195e023c5d68bab0b420e7c01a838306fa0e0465c81dd01d200dc09081250286050480c8cbf1936171c3f8880f10ea218c2d8823504023ec47a64037805632bc14880358052323c0158caf006a027405a80b72336326c65c845f0b8e32fa01ac007006a027401b8c6f21ee1c1a01bc035006e02dc6428cb9232e0e821cfc029191e00ac6578007006a1714637808b0d021c3c1cf8ef7013a02d405b85e8873f00ac6578035006e0d741be839f19710e061c083850b09466e02a80531dcd46660a08120a32f00ac657840907fe) (ReplayFast.packedGroup 6 0x4cfc3d088d90f460c341e7852d0a62102c1cd840ea67f110499ec7811d8a0cea99dc5f303be16ac46d823508821e0c3c287330b324cdc1ad84ff08b64cac99d88fea66f1cc499b533b846a236c220878126733b144c5c1df06750e6e23e847b00ee0e6a46dc6c7046a077c7ae924506b6191c27f898b07ba3adc3c08ec526720cec46d53398d8e262c1ee8eb70f023cf4975c2c1079e0f224c5c35b09fe136422d8f5d0c8e4cac92286c7046a16ac0ef85f316c2240c57c84250b1605541608ebd131608a43a192df0f122c8498792ea967317cc28881570e8d1b1e11a85ab03be17cc36384410f0a1e0c39987310b320d6c22d84ff16724cde212858b0eb31d649974b3988821e04762833b11e51b1e59c82350b56077c7ae835b0c8e13fc47b81550d8e4cc63c08ec504511b1e1fa82350c223adc7a692ef07be1b1c4c0930f16352ce611a93370a1211043c287811d8a0d6c995845b09b213fc59c933111e12ce659c86490c16166c4fb53379eba4cac3238b3aa66b0fbc8bb439b87363e0a999c207040a3e0a998c58b24c24902997d14522e24cb612f839306a145c62c59170a65719247ae532986560fa420f5327856a0d62992c05b00b10cee0aa82288673031c20f841d06720cec05c80590e6a1f0a91dc229096a12ec91d532383be08a439a8155111d0c1e0a783068877162c272843aa643084c7da53178a4a4c5a98fc06f047606fc29290ac964b0e5c20540d78476035c592531d868e0e8c83a46cd8e861e24366871906820f8430d84b3079905ee19a817aa5bf1d0c3c486c906820f8496f8faea63716ac2c49044a6330f7480b531780de069298ac34722ed4c4e1d19176a62308d42208eb707ba23da987c23b01ad216e7b285cc8fbb00843ee843f073e216a97ec291072141160ef823521de17fc97e904488cb170c28f84649eeb013c026821e82f713cc7ba417382e605ec26b525fa4be08a2986c2511dfe092a984c1d326114c2e2898466a61313d47f252158136084c05d43ab87ce485421083ab1d710a2624485c30a260a24231530784060942982c335083d4c0e0e4924ca60311043c2873d0a124964297820325ff06b412851ff8a2247fa94cc5c90a5a0e4c94c426989f20b1400e826905c941168779044a5fb1dbc25a8eb31e21458e28f9162a5f713d42a652db84423e4430252cd8a264b328a0c63b1f4912a696d84a9095e45042fe523d8a1248f2930c47924c14be6147846aa5ef13742fe4f15884e143c78a52f5809a076a979c42520fe4162978c28b04b94bbe11c92aaa5db06fc97052eb88823d345b452e9828e48840e752e78c8e13c40e485190a9a01bc97140d787de01bc97340d5809e01ac795403981aa00e406b52e78a4a42d41488ebf0cda0c0416181a70576072488e50af9d8a196c85782209f4711cc39a8fa31fdd4b9628c8fd325c706840a18f2aa59b13bc966523f8a1248fa970c15d1e454b7e257861a901f203c114516788f2459c8a252dd82224a2296dc5ed0eae3ebc3c0877521c14b662398454a5af16947bb52d58a121b12969c4e70cd112de2f886130f0612dc3c0460f846e110227ec4fd0c1d3dd60e48f74878f2e3c1e352d19f5e1c541e252cf89e2191c39f52cd89061532965c1d304993e9e0e481a081333e9c04c52c989de2452870d0e10bf94b1e3b78eaf1d6645923aec4710eb911662868458a58b08dc9554b5f88f22d7a961c4db0e8d4b0684685fca4bb057492e52bf8b82161295ed0b516494aee14885c30a3a40da75dc50d1d754ae63bc9010a56f120c85a52b580de0682959c11108b112de7d78f3d096d4ac628b92af8646153a2b5c5ef0ad54ab67d48068a557144479252a99d5e11028a0d1410edd43c603780ce8ad743c42b58faf0e861e0c8b250f1897243c2928c51924a14a9e241854e9c3b101c70e52a587e641b2951c51b08c541a618583008a4717042919068a5430fcc891529f8ed21722834c3f120d14a7637882cca4eb0fa493a529b8a3a118a94cc30b083544ee2b9913aa52f0a9c33252958a4a0c1293ac32124e94a4e2dd84628d4b1a943495291806200cc23552798a0e49e2947c05f161d4a3616082d08e9304443a4528b81c2047a944c50708e6169c22b4fab9f56034a943c4730b4e172a942c953216a256a112c3cb09760892941c4fd22154a060478390866f078419b527f8be61c5438d8faf0e8612e4114433782be0cda076c161023603b293ec4df09b62c12852c59f214949ee2e18fd4a4f311cc2974b8597362e142388b90972b11e45ca527785b60b8c26b527585863db2939c4bf099a0b92938c48524df16ec232526d810601828f6c2a523da010a147c033051e007237ec6fd0e9549ae017802d019d49a67a3844b1d86113a933c44f2326041a7b6c5251ed940ce362834107c240cc3c0526583a6498e27a8550a0af057c82b52618e661cf421d81670a5d01b60368300a4bb14640e084f50a9a060423680ef24b9497e25a8f24a4bb138c2c6843aa0df0b041e9906f20b10cde07c80ec86630cdc19842cb89b611e4399873d228a0b2c296525b88f249668748440a4af053c252513d8a12136c220847922791aee08886bb24ab11c47f752538a3205740e084f5034607c40c0525182ba13d426b524f8bde14440ab82370e8e1b2c38b82290ad20f2a822d0451e49)) (q (ReplayFast.packedGroup 6 0xf541e8820580be276206bc4410f061cc487b840322e100561cd8015040e08d406b84410f023b14102898b120d081e10285c50c220e6c06b8527002a194c11a84410f061e1439985ab03be17cc2c486c709ba48fc44e85a1266e23fc10388d707a623c2103cf2d08da4c02102c39b002a081459f839b002a0814504884f03be16ac11a80d708821e0c35c871d0f262d9497691ff131d081611a80d70b12077c2d584410f061ae438e8015040e081426e85c50c220e6c29386530f023b1439887850e7a14242f991ff0452054425c8faf067e27d41eb907513120e4c0df93070b99081e0ef85ab046a162446d80d7247e137400a84410f023b143c2873d0e661e0c284839b0be608a40a8820707ae0b2c2d093368597017c57b420780be276a0acc0a71f81005611a80d708821e0476287850e7a14241cd81df23fe08a40a884ad002a12ec0ac858b040e0f5c98f8938840f4c7c4cc4159897600540ef823501ae11043c08ec5045205540ac815b097212b411182cb0b561e0c35c871d073617cc7d7834506860d0422087850e6608bc3698fad0cae081c011846d0fb912ee16585f303be08d406b84410f061e047628229097216ac2c48faf06820d0c1a288db095a00540ac815b02a21e1439e87330a1212ec01191450caa0f5c02f87c68cab1f4c98e882a8977077c2d5823508821e0c35c871d0f0a1cf428487930caa1c1c103846d08e612ec3c7931d00be2b8a3c7c05f13b912ee79683d713be42d44eb401583be08d406b84410f023b14114815509720b2c3c185ab0be600542c488db1f5e0d0425d87910f1e4c743cc47918be6077c11a84410f0612e42d58faf06820d0c1a2815502b2056c25686b90e3a1e4c32a8707040e11b4796889f263a239a25dc897263a234a103c4410f061cc43c2873d0a1216ac29685c924b20a94103839c802b077c11a84410f023b14114815509763cf41cd80150ab60f3445383e1263a23b200ac1df046a11043c08ec5045205541cd815902b612e411185ab0f0617cc7d7834506861eac00a471d8052009c10040158f5a0052165c2cb01ae1c743c884dd046a11043c085891d8a1e0c2d581df0be647fc114815109723ebc19f850908821e1439e83d709f61f3c49781bf0302040402d859d06b20d541388f3e8597035c38e8791046a11043c085891d8a1e0c39885ab03be17cc11484b91f5e0cfc16585a120ea017c4438393076a0ee402d80190b9a016410180ff03d10b2e02f8589247e11043c2850913ee081416587c88f231b1c2c487910b3a08d422087811d8a1e0c39885ab03be17cc11484b91f5e0cfc44d907506b20e4c139826b0b9a01841018045242607aa3c8c23508821b1c3c187850e6616ac0ef85f30f22168499b88f28f23227c3c882048e3b035c38e88e9073608d422087811d8a1e1439e850903be08a40a884ad07ae27f2474c23508821e143998783073616ac0ef85f313fa168499b8b468e3b0e6c11a84410f023b140ef822902aa23ea1ebc39f229e3c8a102c589247e11043c187310f0a1ccc28485ab227a496c87b914522e20b2c03d8207040a466c38e83d68f2708d422087830e621e1439985ab03be17cc212858b227a496c87b914522e23ebc03d8207040a0a841a0838281af08d42d581df01ae1624363879311d2240c59d88db00be2be2474c79301ae162411a85ab03be17cc474891d11b62ce498e805f15fa2b9259cc05f13c124768ff931f130123a606b87930d8e162411a85ab03be17cc451931d11d22bf447b488786aa0d641da82748f27221c98f85ab01ae24740ef82350b12236c3c9888700be47fc4b4488781ae24743c981df0b5608d42c488db0d8e1e7c44e88d723fe221c28c81c9066608ec124910f1107084c81d433389e60ccc136854f057a0d4a3c9c1df0b5608d42c488db0d8e19443c981d325960944974924d1106017c06391ff083e1ed47da48838772031c20e47938ca24c0c3c9417b8ca205ea3c9c2350b56077c2f98793263a47fc4418afd86820f8496f927f0dab1b541e647938ca216ac43d8793112e4bbc19a878308461cc41c983b50772173475c9306923b035c48e8afd23fe4c7c4bd4afd81ae1b1c478491d8d8e19449848651260647fc44240d7873608d40ef80d716e62d548ff89a715fa1e04762833b263e247257ec2351d6e3d341f08b9106722cba1afc42509ca2ce219cc3a307ce4c5206bc39b0b56077c2f9835f06724c6c0e984f523fe263c06b815d00be1e143c181810e6603bc57e8b6525c2282257ecafd084a162c21d8faf08da11c41a092bd16d94c6e1cd833906be08d42d581df120e4c6c4c7933d01ad4c6e11a81df267a4bba06bc2351d6e3d341f080d716d90ce632893030671497e2368464867319441cd931b0f023b1492f81d3259609449748338a4bf08d4991435f87364cc459f839b0ca20d7c277925f11f50d7e328839b046a16ac0ef85f326761e0c35c8731168e23ec212858b03a63ebc128820303fa07fc81385cd0b96043c5a7835f08da49ec58f533187362cfc0aa823503be4cc499dc65126373adc1ec832b083d497e0e98fe491b70f4c80887a38ede3abc759925e8f431944984442186561082363c22b26350e6e11a85ab03be17cc36388db0a1211043c287830f0e1ccc39e865d248a16641ad845b09b213fc99b933b07ba) (ReplayFast.packedGroup 6 0x2b3427f88c909c23da44ad8f6d06163b6455d83dd0c261e1439e852d08da11e45628f2d1ef53da611c81b1227a116c562441987de2b2c3cb8ad1079210647b48a350b622aec55783dd0c261e1439e84e11f6a256c0d88531061a400c54c4fb5a0063dee292823b1eda227c97382ad223a035419e4f6989fe232276cd31d13992df614283008ee317f4291c3d1155d0fc61a383a707150f261e48acb0a12142c568852312b50f2628283c912b6144456883f10c761dc21e4c3c900de141411d81c91e550f262918ad100de0fbc7fb8a990a0a12cc0e28ed906562aec5be81a704622abc1ee83cf07923cf43c0872b14692df603783ef101605845be866c9db307140378305245a13540a19316945b01bc1814687827e039c0c9811c8c8342d4516441987460d1c2cc86410b7a3b647fc84190bc20e1c156902882271a1c351811280ff0ad4016807f1e153d961618f3f86460b923a2c5f120360d043a24f238b4207ba789c3230a2e3dea5b6c71925712d961398352969f0d4c1a48274968f02243334b3f82ba07047914b3985821d1a582c3dd230d12a627784a888b316b422c4b0189ba49f246ac2bd2229042e27888d481cb03940854afd8aea40f248bc211122d2bde1f38f7c95e7013c25242d185820f3c168443b88e210ec81344ff89fe0d6a576c4831e592b8e0ab8f130f252626128855112d70844990491d8b7e4a8a48bc14903d1241e0e992e891eb14841f548f18c763d6a474cf3d0ea1166e2cd860a91c718ec8af48d58c8e42c244fc06f1d7d20ae39a89a88fbb1c9420547d39f221e4a3d6c5070a591eae119893a8f4741648bd92548f3308fc9034797847e475a3cac3ab0aa51e4e0ef8fe08e3b0f947b4470782ae088236ac5c325f910ee8a1843a8d8f3f1c2fe44ad82be04721cdc25904e908167628f3d0da9035e2ce8380802b08d42d5839b002a0fd410280d71d6e3d3425683dd07be2d3c9878b1e8caf145c181433b8b3a40fa06bc1df046a1e04762833b01ad11962b2901681af1e0476280d7040a0e6c11a932301ae08141cd88fb0f061cc411a85ab03be17cc32b8911084a162c7d7833f068223b43638203114e16840f481eb1dea0784084814908ca245c2388f650b911b1e2c587310d7216ac81381fd0b96245c087925e8caf035c102839b002a0fd42e286570f22229a32bc0d7040a0e6c00a88fb07ba077c2d582350f023b1446f83cf2475195618684df0a61167e284852c87af137c46f40d7840a00541cd80d70ab6162c1eb8843168e27f425dc39f020a41940f482b70ca90f5e1ee8eb70f023cf480b83d70976167c1cf810520ca0adc766882303d2195610882132649167e8ff89388977017c58243d782ba017c0df8b051e46279206bc0d7040a0e6c1eb931f23fe26121ebc015046a16ac0ef83dd1d6e1e04762923a81af017c1028015073616ac06b859d0976167c25687830e6227f408283d70b0607ba2cfc39b040a017c06b84bb25da27f225dc205002a0e6c1e784bb23fe25b225dd2ed13c9035e1cd805f002a08142d581df0be6167c5a38af309ca035c256865713f9035e102839b0b5608d400a8b4701ae2d5427a81d3108612ec11d92528b3f0e6c02f8015040a08d42d583cf160a208c06b8b1103a613d48ff896d09762792256ceb725de0f744c244a98a264a9a1a2c5ab0b921c1c2e642058caa077c2d582350b121b1c10284ad0e3a167c00a878f247e12a419f834520ea0e4c2e485cd08da080c0f481eb0af61e4c25384e91e4a1e5c3ca88d50f0e0f7432e87068f270fd41a1909b1e9e23dc1ef88f51faa238c98791488e3b225c46d889a8cab16ac11a80150b121b1c10286550e3a077c256878f09520cfc1a285a120ea0d641c982b50b9a09d48ff90810406006c44281e9021208ec0e4910e8f1f0f441ea88d4895b081400a83f50b8a12b43c787918b3e09cc35a835906a602e42c181ea8f1f1b1c2c482350b56226c1ee83d10aaa0d1419f8206895b12b42d58235002a162436382050caa1c740ef85f3068623cc32b82351d6e3d341ec83df11ea415447146578b4210943c287830e661cc47d7833f20ea0d641c9825f0cad195644f865511351c763638589046a16ac988908d0f020d0c32d88f311ee035c2fe47078b8e10342058079054e4cca32ac4e306850d163b187610cb63abc87042058b12005411a85ab03be0d1410284ad895a129c3af43d7873e412483a435180ee06f4165d21901a1081e2ce8f2d04e611b48238350840b081c2c48015046a16ac1a191ff040a4bb47668966840f162400a82350b56077c1a282cb0b5608d400a858907ae138c1a1820700be195232bc43f0b9a03bc7f54655902e2bbc0e984f5097647fc4b344bb8b4205740c0805b01fe03e47ab907506b20ad411d80590172092225cc51721390f5e16585a10b12005411a85ab03be42041eb84e907aa404c25487770ede0cfc3788eaf06b23c9412f84b305a50f5e02f8aec8597162400a85ab046a077c16584e3068608141a2c7a320250d0e1ee83d121350b2e11a908113ed081e2d58235002a162491f80d707aa137410385a1046a11043c08ec50f061cc43c2873d0a1216ac0ef85f323fe08a40a884b907ae3ebc19f907506b20e4c15a85c90b9a11b4239820303d615ec02f896b04ea2c0412c9042840f08d400a8589247e)))) (q (q (q (ReplayFast.packedGroup 6 0x16c411a8f250f023b1486c89050cb6281c426805f21622bea86cc22b248142f611a918ca1630f4c82c909d89762d8a84dcabf1fbf08d45364f478c6a3d72397c4dd0bfd1a9e2d891648cd7281c59f8fed16c518b6272858d07a618120f7c4250be60554969416b8462475c5918521157e0fcc952862d224629b42b686350c762dac1198b7716e2263426e931f00de24140aa822b02d619ac0d6858d03423cac01b8f4716c505ae50384e104622afc2d08a6d254a15ec0f780ef02d61a9c759872e831f08cc3c981111fbe063a84ac1490211421e6ca8cfd20ab02a4892505184d60d62827c34107c216bc828504b8b6229b2367c5690ac208dc3678f16a09315a42ad84b5094e197c110466b8b66109c3358341167919ae0ef85ed0cd61dbc2ff504787e64052822c32510c53e462008e6295473e4438347478e8e2a8a821cf911fd93c6e2d48f1aa06f144c81b503f81c6058a81ec4f5231d40ee26a82e4886f386421b8dde8f2b19443ca4f0d9e1a3db23aec7770eea1cec398875d03ea409a532cab5002a2992817c471205d40d67578f54a057145c17f468ba3461a2a814cdc1082e375a805cf6120953fae543801515a93ac611b8eb09f9b02c403c8fcc9fc30a2c17f4fd5815e036c7bf82089d63055c7584fc78b4a4b5c86c91709f8342d406a4fa184760922778c1550e5d2e26115904495a308dc30c494b929608d44af4acf835a069a4c4c4f503a6262219ac33508452b3627a92210aa12b2e1f48300958b080413b92809577142430c4aaf88de1eb2551c77720b12a6605491c6946b0ac40a484a4939b153c26282fe92b714640e4854e9193169c26e84732055202e26e928922f617f23a9c3e124721d4a404c5a521d24b5a403c47308de2e222f2c3b70b26179239fd2d70cc70c345c9463389d20f3c2b085572016405a291c3cf1e5242f430b87190ac24c6220cc3971d450f263898f392102186438c8557094e40d21b5c26d06a50d1615d91d281ab03541a2932b15750d161e48aa3068a106428b852307b20fcc5688aaf0b5e0d0480d82c1079e40cc38a87191ec2144438087870e46256c30b806f046218cc1b5840b04ee0c2c51684d50392069a319c3c91546106406a84f1072e18cc56645238832035427885230c6718fc39f4631881609dc8344523955e0f24551852315a20f7c56685a9072e0d1480d82c1079e1c5438c90330e021e1c288836d0c2e256c047823121e1148e20c80d509e218cc39f4419868a0f2455184190e4a3cf480d8aae88332b2c5578345061a03541e48aa307b6406c1e7871908161e1c2078ad107e610641cb8acc883316e43188ef0881f0f7c206c5af1eed0d1654c80d52506273206acacf0a462b3c20c8abb068a2b441e48aa30b5e0f7c4048807081a0e4c1cb839507322b344648fa101aa2b2c7bb87850f021e1c39e865b0cba4164331840e81ab2b3c20c8abb068a2b441e48aa30b5e0f7c405864d146a3f04562858d09c6426c118823912b614640e480d5049e0ca476a4fc18c9a123c2f4821513993e8656688c9159e106455d834515a20f2455183df1012201c4058fc10e461d2c3b7840f20b22b143318acb0c9a112424785530bd209c47d046638a121374298852d027201dc33148c9959e106455d830b1f821dbc82c8ac51f8e2324565440d959e106455d834515a20f2455185af07be10345658f770f021e1c32d865d20b2102c562830b11930c3480f8a98881b2b3c20c8abb068a2b441e48aa30b5e0f7c40488071192102c20680791f821d843b79059158a3f1c56685890b921734153813b015e3e0a7e3c4ef061619342478f5e9f832b3c20c8abb068a2b441e48aa30b5e0f7c7b08eaf0c2612cc3a88aae91931c8c8278eaf0b1216343098acd158a1414288864d239e07244ad4345959e106455d83c91546148c7bd8acd072e08fc1a284ab09ba13ac56588c90a2a18ec932862d155e0c2c1ec87110ea10d167bd8acd0b120f2455184191576148c2fe834507b62aba1a2cf7b159a0f24551858908322aec1cb87750e621de432e8a350a46202440383448a4710642918aba9ef708fc76cc3f32129106620c88f515a1106620c8aae8ee30edc21144198ee22a641f483210832106c1db8acc88330f2455185af08322b142c683e10ee22a6427183e924ea0c8402f895b083e232428886c5230a1e14930865115951dc65578419158a16341e48aa30ecf0f84806441987922a8c2d783e9155e0f848108a991e520f4c7bb8ea91596192c8078acc879328d420c8acf07922b2c3cb8ed915a22aec2d8877115321d9c557477188322b3c1e48acb0f2e2b4476c8abb0ee22b342de83a7146a16c44058aaf07a20f747bb87810cb641645628ecb139a03f48024771946a16c426e85890ee22abc3b783dd1d5e3dda471c59d08950f261f783c911c62b421e4ca350b62145c1f783c91ef61e047928f550c2608c44ad806f03924b8c916832b15760f745574f7b88322b3c5578f7b07a22aec7dac65126513dee32d8f3d20b22b1479f8a992022156c2c49319159a27348438aba9e7f13bc16182731e7d3da61e8905888334b3c565841905862a6455782bf146a1e5c56885b1068e0f247b48ed915753da626f859907ba0c341e786130f0a1e1c378865d059a4cb42054419959628d41f7879715a216c41e48aaf0832) (ReplayFast.packedGroup 6 0x10bc218837d05252d8e27483d50c052d4e1e78b5c8b6744ac10444578b66115a2f2c64f0bc92bfe5a983d115fd2d4e5a083d515e91b1e3638438965b01dc7ea4b0f8a56304a542c2b506a9232605480d090230ae478c44599f1a3cec22c47299ba63a642008ea88cc7374c75184091d3118fe27d84852465183620384051d25181e1d385e08b2f0d04873437389d21624239917920210d9e2cb836710060dcc019802d0b320c0420b8607097e47422cbc36710060dcc019802d0b2e0c84180459790260d9c4018373006600b43fd8597102a0c0420b860d1d520f4c3ff460d86ce200c3ff83e107461ff22cbc81315f603542cb880d0ff60d9c4018373006600b41c98301082e1ffc78483d3102217462c488c88b2f00b4019837306ce3fa4401436787ea0dcc019802d06ce20542cb87dd07ea0114019802d009618321b3c66310260fd41b9804700960e4c54287fd078217443fd863f07be00cc0178d631d160d9c3ff9017079e3d8439187288c7f0fd41b98045006600b4025863f0c1b0cf418045d187ea012c0238a8507821ff4331881306e600cc018802d0c1a18fc2e885d9101a3cb42348509081e201406a878508de136c39e90690a592a163318813248a1fec54283cf0ffd2a163fd8373005e0e4c3ff83dd0e521c943918f3d1d5e405c7c6833f0daa0352394c033005a41a420546638ffe0dcc019802d0e521fec33183dd102a1f7629082c30611198e39487fb07a20dcc019802d07260c04161830b0612102c290851d0e46198c40a4597808e012c7b8859707811ca61b98033005a0c041b9839306160ddc1ed83dd0ffa20542cbc5c1068e2a121bbc3d1161e1f721b9c39307b20fa4401837310261ffc1e887290ff618cc1bb85210b2e20521bbc39307d2200c1b988130ffe1ca43fd83d107b200cc0188017005a3ca4587872508160c2c1868303101a2cb43b78f611f9e1ff41f6837725f2205459ecf8d01a92cb61e8907b20b22044402848f0c9a0ba2587cf3d0cb6405c2ad87908e530f441ec8033005a0b0c27b880d09ba2cb4181830b08161ca4392873d1e7a196c2fe855b217e2c3a596c2c307a20f6425f85210a3a0bcc40a80d51f1a1e0432d90591ed62012587c4f7101a00cc018802d06060c2c296846d1e5a119c58788048cc745b406a45978a0a145c309866310190dce3ff92cf101a0fa440183d907260dcc3fe85970ff60c341e787112035165e1f4804b008e400c1e04373a59e20341b9880507b20e4c1f688151f8e0e9c40844f78a2e00cc01682c31f110dce1b984f70b2e190c303437389ee165c21685f507d2011c00b804b07820dcc88581e29647169c7684b0f88de035257dc51b0b7e4a42174c517098a0ba42a54ad3855e0ae417f4ac5890e4a4a55fcabf07be0f8459d4abf96420f7458d4a85805e00cc1c84a6d8b5a04447aa82390f0a1e0c39d86b9158a116250fd27109f612148a49232940f0ff46d149a5806647ba48dc2c305be0964181486d9eea0922426c2c304ce4bc225acb5310da21345ce83dd15a612d475b8a84896b21344368b9d07ba12d43c08f3d143e4a0c9758b0e90db3d1c25ac84d096a0f741ed8b9d0f2e2cb225aca1f15a621b448d8b9b096a281c4d28b9c940f2e6c436891b045621341e883f31cb112d61158155109a0f4425a876f1d6608840ef8a8490db2e6c02f8b0f10da12ec8378b828dd702bc8ba404380861994375866f245e09ea426c16b109a23d45ce418f8a1e063a426cad3109a269611a8a84909b05ac9958b9b140e2694426891b15a601bc115823b193a36540389086940f4cac5cd884d123613ac569898d8456055411b89058a22158a366c5af0d992136947931f134a4cac5cd8a1f109a2b4c5a982c109d2493c436842509762e0a426cb5307a64a3a3eac14b03b51e461e99010896b180c3008a1f0b1a2e0c27584e912363b34587420587c20d04366820504521e0425a861a8ee70b0c94a456b8aba17fa0b5c16b16790b562d6861a82d705ac5bb85990ad62de455f85f3248a182457d8b710582142427f890508b605545b182d50f0a42f4536462d885e170c148851d0b0a1f54235456b82d63d1c5bb42d5884a4b0a0b5c16b05aa281a113c76f0c0505ae55f8a6d03be24142b5816b15f608ac0aa862d044d197e32f82268c5b1d0c3bd8fed16c61e4450342d58c5a0b5457d816b0ad518b655f931f131a017c57d82c102d643845bc8b6306be1ddc31642d5957e08ac02f890482d72afc0b5822b120a0b54503416b87a605ac3b9879716451dce1a0877282d70f4c2748abf0aba16345038b6321c224140aa816b04421d0c3bd86028ee72afc0b5877314d90b56426909d07a6163411f8abf0be61e5c9528b2314da168c1a081df25e50b3e16a84ab059d2dae27483d3251919ae7bf80da8ad715ac275890509d2017c57d456b957e15ac1158a07120a438433548dba06a1dba335c56b157e08ac482805f157e2d8c2c68b7914da16c40ef909b15f6236c59e456b96f22afc7ef90b116e22de455f866b096a14348248b6b14da077c2d88f110ad61d0c2c6877b0f122d8c76492b716460f8459e466ba1622dc45bc8abf0ac619ac3b78eaf20963c92335cabf02aa24140ab866b1319158e2b190e90aba43b2874cf250aae158a858cb7914da42c459e50e1909a12ea858cabf0a12)) (q (ReplayFast.packedGroup 6 0x2fda611c02d0066307e60d835a871b00cc01785bd074e0d1c1c64c1b897e13141814c198112028488b4c11880637025fbd24510f1044e0c2812b022507b62d081ec8917122c7f14671853a2fda007c6710dba01940078278981f095414b8264981b09548e04c09868e16f47e84c0580a2013c251489f8a4a170c148846b113e046c7a84b4d8b4a16b45a64c038b260d522d4c5a9072e45c2600c189030e37ea5ffcc93191a061465346078b7a164c3034bfb861a406c1ed8f610e462c925fbc021218d0256053809497eb13bc247923297e300bc7e24be380ea01a25f0c1f71fb92f66659818d1c0d07ae2d081eb15fb160c57e4bd5a4da09325e8d043044118a673c818d1c1d16e62dc8628979b0d041e5418f82ae063a3a2c5a90e89241611b8904978f16bc5e34bcb8b4a1732562c513158924160ab89048ac708ac2b14bc787be184a5e1cf7717833c7c97b444d8b2211325c4c5b117112ef6284852e977708d41158ec8976f0a5c5a3c027168d2ed62c69012975f0f848124b9b85820f4c8194b71802a0352587c5611eed1bee18691788dd70f7496b444f89de113a34bc3970b52173233dc4dd0c05182e2c183588b0315b42bc83588993164483144c19b623742219c06f0cda490a218c589230110be2c5902e873719243054375806200b426a84cd03550c76203919c862b0aac1cd4199830e06da03fc69f233d018e792806316ee1a5a031c063062a02a4068868f1e4a0c54031867900fe47845bb8f8917a2101c5ea407f9e4a2ddc03f86970dd60c741ba8c511822066409b8c2286eb0c7403f842f06ea04ec09c8c08885f0a9c14e8c4100663cda1bac697062a46bc031431d8dd61a5c37d842f063a06660cc802b05320dd2217c07f085e10cc093812118050dd618a8b471f122f6218ec6fb06ea0a6401588df017201fc37586971e4a10c4031831501520b2415a805d0d622fc45a3831d1f122f321bac6fb0b02237c05c84c9098201fc375854f0d2e3c942188063062a02a416482b5085e066402e86b11ee22fec18e83a31e0a30320ccc3151e4a237c15a806318ba31141ba8b7103310c7600f82a70a560c7437b867b23591bee2c088df01721324260807f0dd6153c7928431056a10bc6078c51027201743588c0100521bec14e8c411e0a0e8c7b846fb8d2e0c545a38f8917a1160646f85dd18a610bc79288df074e3c1426085dd076e02e4264807f0dd6153c21882b50b022da402e86b118091bae46f8f250dd6177c5cd46eb8d2e3c9446f82b5085a10bc587849b093e0e9c0938f050dd6018c18a80a901b646bc34782990cf21bea375c31518363cec3754b0f80fe3c9446f82b5099210b4260842f0aa2176425080491e6d1bee18a924718311bae34b8063062a02a406d469780fe018c03c8077181d134603b80da862b01fc79288df08620b2415a8063085a10bc5e08bb500ee1344782837516e20e9c5e18baf07f6028c34b849b0a4e0c8c5de80d91f960c5234bcf2511be10bc2688f05074e0e8c0318bc106ea2f0c1fd816b00fe10c426484c1178e4abc7a244d19e4a10c4164806300fe2ed403b8bbb09a22ef414c8bc1080e1bac18e86fb0d2e00e2375c07f11be2ed4216842f0a4e14ac5e58f7f178d13465bb8f24833331849258bd880ff020c7928b7711be0ad426484d1033201fc7cb8f0a8333018c37580a911be10cc21690d517c2023433e867f0d862edc0cc8b0f080e10045fb8c1f18b604cc1ba8c4300562ea614c8f80961f018c37580a9086610b486a8f2511be023433f86c3176e066433e8be116ee0ad46258c1b17ea0fec0998c4d18a60dd45878ed117fe31046288ba5853a3e020cccf2516ee237c031803b00f22ea46258c1b033208241fd8c0103ea313461d837517492ede3758063176702a40468bb18cf21a3c01c46eb9e4a237c219842d21aa2f840418b77056a018c5e08bbd080e01e45d8802f016e2dc4785805917762edc093802b05321baa5d8c0631e4a2ddc5de80791782101c219842d21aa2ec45d78be3176e3b440998bb303f23f525f1c06301463c9446f8b77177a2f04203808308620b2415a8f0b00662eec14c8be282b302240ac4bf1885a10cc60190d517e13f7e0a78f849e23060c0344bff805600a45ff4c6781623f225d4c07917512f8e7e48bbc97c3007c0108bb0974b132426880cd05fd2c3e216842f1e21018e0318ba5005a3cda2c0cb0f18cd15c60fc8bf880c73c945f18be116ee018c26484d10b0215c4182837506a92f8e7928fdf17c52d1e0508b4697c72ddc5f14fdf84ee018c26484d121452a1611586048863160421684310ae22a1413a415986ca05625bbc42d08620acc5bb46c78b1a138c3634f89805e3cda7bfc5d90935237e2c0857106a9235e46f878f11ad3dc67a2816a9ac71a0c6b14f6b85720f027a2c42d085e40620ccc13f03323d1279dc68f0cf2491a792c5810ae20d6278cc07901a53c460a68545093d0b2e03b82cb036d3c26238846f09693b462178433027e0482766c08d00560a748334ec983be055496d4e9980ce3a2e7d48d638d1a0342602cc0518cd311e271858d24064162602cc0508a6311a64ec7f510d604443e24c1393821eae3d589d4973b28a4454822b13a92e6e216842f029e0adc2504b8395fe2dea08fc143023d2de609b807703792dde16f827496e3) (ReplayFast.packedGroup 6 0x1a2e05081f70d162f827adc3dd21421e327a7c0a30142333a2f2c2150bc9327e0388c9e8fab020c3ea456b84560554275856b044110b621684fb09ad158e0aa85628d4f3acc75781df046a1a9a4c6c4eb13193d160aa822b22d53cee8428f5488cb17c418682c10a621d3479e84650e81204601688109e6f038c0834f358276007c05591129e4b111490891aa9e3f02c438440e5888a03941a38584833703840cd8031056e111477a8173058a46da5d5c08917553c1e8a481430fad28b602992f4921f149451648898a4a243a321c64311113b5e07481209da331f46bb81871b013b260ef89c088d703a42354e938b6216b42d78a549cf326cc0ef89c2969708cc11b8a4e9113222446849eb854a0e82489c2c30a3a0c0a0b1c0eb02c52446018814300b1243e0378f2a921b2e4c55d490b8186093247fc8ff07ba0f7c4f448ff93ea0f844f548f3941627fc1ed89f291cf448474d466b827602bc335820e91b3273c11a89ba918f014402b81da87e316f41f848b580de00da455c40107fe3a4a444c87f047222aa321c6431111070e0e18ac314e208cc4c841c38386255c11c8a30838708dc11a89428347465408681c30345222645f82331121190e11b823510f90d7e160835e8bf712ac2ad85fb0789189e1868ed682e305c4463449b8a0a1c6498c41718936244c0b888b5047647fc44441718936244c45a81710c4e244432188e68c4f23cc46c81710936244c31383d107ba243c326890d211a3de246cc1710936244c45a88ff0c9e239a38ec3a30e391e960f0810882e305c47ae891082e323cc5a5890b0f4a0f441e988ff11b205c41254b4b916a231c24d8913046a39d2485c8b50936244c473c90f002a231a313c8b50936244c5a583dd0b621624760449b8936189c31e88fe8c4f08fc473849b0c7618d44888639121e162431392c10eea1cc4380890d072e3c6c2e8846d1216247413b90e511e5189e24d86350c4e2442473d1d711cd2d2e1e883cf1222491446c449b87e6126a313c3d111e5126e313890b118e126c47943cd85820f32315c5251695126e24d863d0c6a18e431d88ff1222243c48683d1211a16242d3850708e64bdc21887770eea239c39d87310b820d1c8bf449ba02a222411f84511eb618ac45a890d0936243c11984731cf13ad603185849c1f143c9594e078656108a6e0c05520d5218e77a88631dbd0e662838a1c872b01dc1cc83951f051eb626f830d0f5936de27491532035337615082649783226c11589c696732f0420748678a1a2e6a431c4832591218605180d090ab00545374847802a297241dd32706a9206e1d383a302d51fae2868509211d1eae0af92048d5f1eac11a8239125100360398131031206dc00686ae895b057425647d783da078408e47bd822646a23d3c089232d1e362d283dd0c2512be25984af25a1181e1ee85050c2e186438c90c08ad313ec91941ff846e43220b8c3b702e1023e2d885bd074e3fe41a38607040611b40ff808f1d6914161ee87870c2e0f743c386190f7a0fd41ee878705aa2aec30887a70ad244c486284b50b76141494885af0b621e323dec3dd0f0e2aec3d385690a2216c44a447a78f0e1de41ee83d1217515a63de8569259e1e1c1ee86170e5616bc3d347bda59e0f743c382d50e562a022b4d2cf07ba1e1c86285690f7a2a2a2b4c3dd0f0e43143bc83d10fad088e2b482228faf185c30c872b0aae129c2fe8a8a8f7b0f743c3872a8f4f3e5452d47938b622a023c6c89f14ad0b5628682d48deb0b043c883d31e0d04f609e928a8ddf0cbc431445d88ba3b7a355c5f1167114a62948db7080636d2294c40508123a0221ec021003e33721d7c4dd21a2103a1cdc2c120650cc604181da85a73b547fc41ef89de0f941958fd91fca12441d78eb882e3087410d864f0662108a0b6c83b02da05c44338599248a206c1e7839b108d05b63eb817110ce05b422d885482db05c4433928310360b0406a80210046139416986ef0dea1bcc27f810b0dc21aac3d38861087a05540f7852902d905c6011878d02e2206c2748dc1107505c641d817110c20c8c161878d00be1e9c275901d10aa383c37087751c0d1e363c987bd103613a43f5802310760b0416986ef0dc2383c42a878d09761f5a707c0210046163421f47eb90760f4c40d87bd80be1e4e3d3822b01a905c629380d51076218426e879302e21d0c3bd8e068f271e34010802304561f5c3d387eb10360f4c62384bb10a905c643084dd00421e4c3de931f0f4e05540b886a90eee381e7f6860310aa0f441e988472042206a6e0c3d30582180c79a82d28fd708ac02f87a68f271e4c3f54c93a1ae28e634e867d23c11d4e28887529297252c11c823714711d76271858b20b21d747a74c8d8bee4afa630c09b019d1df615c877c98bb02940494c5b854a3f325d4c02b1751044e0fd8112833301cc0cc4bbb89d62eea102c5af04091d4e2d787528a470f742914c518b1a3142338c02b0ce1227e1f7889e97f70f3c5fd4a8589d62a12367c5110d9d314e161904490171624405484d852e47621a5c34b1099110e2d0844298a317b497946bb8b6a1aea626c58b22cd2dde2d292588007029c001453b96ee14ea625c57322b115561ee8554975301e45d448db91b64042622c1bf1f41310e28e92909883170c9484c3b868e0e9c6014bf787a2))) (q (q (ReplayFast.packedGroup 6 0x3423dec0a3177e01dc2ee8a5519c61ef44f54a558b42018c05c803101c23d5c41d81e70782170c76f481b814602e41fa83b509a21a347d4881b13d7090c68246719e46336c5f386711a21206e05180770f7a338c358807d18d2062403440f78a5601dc0cc80db018203dc05486c313d6023463286791d023a0c34791f281ef030409c852b00c633fc68a8bbf1a2e0fec01c868f0d3214a41a3837f1036079c23c8cdb02ce03da294c0b9013908be05680db033214a460e822e8da30fd4335422f80ee02b40cc80db0a4e34646808d1d1996101c05184d10d1a1a3c7d486d119ce29542fc928309fe08bc88081b100d231b252acccb0146346468e840709a21a4c0138bc900ee02e45d28243199200c452a813119be07940708edf1eae40e48c4910494ab16848f88a551a1a079476f834d1dc1339e66580a30332346468e840709a21a347d4807701b602b405c83b519ea04ac0d98ce700d21ac403e8c6c99eb332c1da80a31a32347420384d10d1a3ea43498077017229541218cc90d6201f48a48f1118d929567918cdf17ce00845d48d128a5301dc5f7852893d70fd482a4529805e16840318d191a3a2f2420380390d1a1b8c897835d068e0dfc1be85851a26484c12991d488d310244f541598486368a056c19920ea44641a98349068e2f5c8d980ad0a5605647718d1b0d863a120acc0ad0a5641d41a3819901b644bc88c8353236611a412181591a1214a43618d2b1aee36f46d1845306ca07ec52a46c3803e04e403b80a91d9914a62948e7e815b06640568d211dc633e433540ad833233d483a834722320d4c8d980db225e02b43614cf999f2101c2048ea099f33a5c2028e90815b33d41218cf9015a02a48e24159848634243358d2b1b6a3be40ac8dbc9a13334c6718b2d1a0a331c03b87bc99f32cb46644bd780622f5a67ac07700f6370a664cd1919ae332c6738d0900f61ef2056c08d23c202b46af4c75804a31d2631d2ad0d19025e044809698af0a745a34c49974a17741e0824323ad2f5e909801d01c23c8a5d2c2150ca501967458064965b028c0588cc88d873ba46e58db905362f5a0cfc3371ead066606d8527010a067c15c80b90332313c19e85831e5a017c79190eb028e005c02c41998a4e036c33f819f017202141fa931d013a066405c82b90d6208443358811134a3ba46ec8dbb1a62321414e8073168d066606d8085033e0ae405c931d013a149c1fa867f0d62348409c8ce919b201dc66680a309a21ef434886931a161acc361806102ca06640618c6e8d870b2416f8d0f0546002233fc19f01720ae420b85dd228e313a0cfd07506a6160c1a482b305be47e4852827482db02a48e540db81b614ac0b6819f19ea007c09c8d8d200e02a4046867d08c638dc5f38ef288c700ac5d2419f8a4e118c0cf466b8152023477e84d088c7118c06d852b02da33d41fa8d8d200e4152231c5a11de607a42c1907506b247e41dc80ff073e487a0cfcef30b06313a0b6c0db08c63bcc2c1816d0a5606b42939075033e19ac0398c4f0492030c63e466b81b605b42318ef30b0641d40cf81390156023433f86c3041e11ec33e801f0a56149c7c0802b189e3bcc2d9cbe71b69067e09c85b3015607a429581ad04a2092420b80bf1a5619ac0fc80731aee31f40cf914888c71684779858306b206b406d852b02da118c293870f19a5118e779858304a2334c20b907482db02bc03b80db02723bcc0f48b2d004e05b4231866b811a2d1c33f847b23cd118e293852b21563bcc2c1813917ce313c688829d004e07a405780770476030c7c1914918d2000467181871d3105b62bd80af07ea19ac5f3847308f645d40b684631e0211a2596c0af00ee2cb4779858301b614ac2938c49215602fc6638c4f8b421c3c1ac4c49a63a41d41dc809d199a105c6634c21810a0cf206dc0db1b2233e460ec07717df02a4596d1c50119036e7798bef01b62cb41fa8c1c965b029409b8b2d0b6647840fc86791afa1a3c2684c1d8a4e029409b85830b420d645f3870f183a007c2d991e103f219f46be8e011752382260eccd71a3234742038b2d826e339c66b81f91659036e09b8527184202ac04686790d1e19f400f8ef30b0606b42d0835917ce30746978d5500ee2ea406d8d5907ea1c3a5f3c03317cd308666581ad183b02fc1244bef9de615ec0f480311e023b7c2318be78b0616841ac8259242516ce05585b297af335c5a38d2e922b13cc7b244fb89f6164448a4bc59fa6072401b4bab97ce2eac5e28401177d2f165e28bab97ce3f2c5f783f517563074627840918ae0abc2ee80b918ca3f345eb4c1d87ea0ffc2008c49055e177405c8c651f9a2f4a5d5cbe7175630842008c1c97570fd45d58c630bee15fc77988f298c72f9c7e58bef07ea313c2048c5700f202a400f80d1238e1a4400380891f122f5c63185d918c92eae5f38fcb06ba2eac627840918ae0df45eb8089015243325d5c35d01520ffc2008c4906fa2f4c5d58be98112433a5f3cbe517d20fe45f348f391fe23ca7e6c3c106ba43ea632c2af06fa02dc1e04c55846a08dc4a04bef98aa2fbc2008c64837b14ac0de4fcb8996134c17f4fc582f249b277fc0e11dfd3e5e17080609f1304ec94b4f7f8ada15e41ab4f71827e0472049c13303ee468435e86bf0d061a648998092925b27144f982371259) (ReplayFast.packedGroup 6 0x3ab42bd859488fb22ac4734413a3ae0f021bac9eb02d50c461ba9228833f01e433f40ab815602a40508d2681b70a7c132404380620162006c0db00860e7c0cf83110572010c07f80db073e0034293805f00b6199c19e91a507ea0ee4408851e8623010c07f80db073e00342d0805f00b6199c188931d07720ed404e807500b2006444386710b06104c4408ef28623010c06d839f00b603fc02f847d01f2199c27f85a10a4e0c44361883b00ea02e43ce82508623010c06d839f00b603fc333800d0ce2003402180db073e03fc02d86670632017c27f85270f3a0854109888d174a26942fb891d062205ac4f58b5e8f3b168477982490b060d6441d82750032016411f83bd0ca503fe07f821103d11b0e0168f568ccf017c0bc847c833f017c83a835306922f5c13a804b033d11f62d08f2303d2160c05c835910764872105c1f904150c4e2d082170bcd08be7a88ebe8087010c027804903ce2bf403040f7815e028c6624075805a01f402c404381b6168429387bd0d86084c021802d00fa440402c9283107615e403a890b04864a945d240758a4e01bc3ea40438a4e03dc36180db0f7a08541098075001a223433380430ce101d662782b9228d010e36180f701b61ef4446866704260854293926d0faa020c1648183134a08bc021807508fa2fbc189867f80e232d223ecd31190a37148f090ff17c501d666c8d1f080e346a021c03502d619fc00f8bb31a6232146ec8dc51b76028423d847d08e601d4021467f99b234846668d1b08f6028c7e4422f989e1df42c1822e8ccf036c3de821501ee003429382470cfe23542fb8f4706321e74188c319110a2fbc63d8d251b02361c0128f4f01120c443338d65025e29546b8479d8f3a05aa18cd0a9063232423cecb5f08fa11ec3ce9055168e34923cecceb1986333c0138f4f1f061e74427822b10012d7e6c3905519e127ae2398b5e91ab149c33f821501ee1684329928306b6116c03091b906b20c5460d488d842608542938c65013a03041a38c4f060122166778ced080e333a361c0db0f7a03dc00683f5263a0ed41dc809d0d8607941178059010601f4442851e8d873c8c446802d0d85223607b83b90b423c8c2c1835923f24c7404e83f501b61ef400688850a3e3c8c2c185a106b22f9c293926d0faa0b6c91448858826220612180ce8f7b16840f48ef30b0607841ac81091e5a09ac3de806088c3118470e8e2288c310242028e1e81ef41d42c180f703cf084477940f781b641d42c183531e4603dc11781e700a209b4030422f802e01148758f2d00c1079e1a480591eae017407e827481ef41d42c182131de5036e06d80f70b42017c02d81e70bbe0af41de908903d23bcc0a4858300b20d6400c915683cf41d41a98583069246ac79140f781b6168410a8ead03d2160c0f08359088a425206dc52701b6079c07b910711aa429425d857b1885036e4408461001a149c10981e7057a08bc1a383c107ea1f5406d824d0186147a117c1e711aa441c109814f0b420d6487c8f230b420d64139926d045d220629380f68da32bec00e46719b1238a428f84071c41147e64a8d8919e601c482a44618a4e079c15e85a1122e1294251846106b2160c79180fd0a3d11860f382bd122e43e43688f2281ef168477981e90b0619c2006c0f7042a00320dac25b060500360da8881069a149c00680f7220e419405c82bd068e0f042c18f2308c240840304881801a149c0f341b5801a03dc0a781ad0a4e41d488388d5017206d40f2822f9d9616841ac826b045d06d6293800d0b4206d41ac422f8af61ef41178f848a3f15e428f8f5690373fb42c690de8f7b011490946d18af61294251826b0a3e484a361cafd220103de07b92fe8a3f147c9484671a1f20d62335c88d110222142c486f48b670c349064529815644ac10740f7801a03dc0d6852701b51186028804524ae0dfe07e8f5686f701cc63e40db8bb6079c15e910711aa02e41bd80db020a03f42bc83470782105c7ab804525220184266901c86f716847918ecb0af6160c0f0835904d60074022822fa522488403041e7a0ea0d4c2c181b5a1f23c8a0ccc4a315f601620acc2df235503de00685271de607a42c180db8b4241d41ac85d921f102b601982ab00b100360cc800d1dc601dc05680db0a562fbc68d40db9d3a101c75540ad9dc602b4295866b1a3502b6771866b1a41003605680db0bba02e40cc806301ee08bc2958cd302b200346958fcd0a56334c8f0867d0dbe19dc35081390b42012c14a82af056a20ec5a38db51b5e0d247ab81b5181e2f5c06e846f022a35da006c1990a562f946cb80ad01b602fc1bd8da3068e0dfc0f38d67017a059c0068c7c82b3036c0cc80ad01ee08bc295931d076a104c814837b1a5605645f28cd300c643ec5fc836903f636d42d98d7700663c8c0a08ee701c211847ab81e686f7036c29480ac845f018c2ee80b91b86335c6e8822f1a5e478433e86df06f63f3414a82af056a36e46068db286f74c741da84131baa0dec1218daa86f7335c87d8bf906d207ec6dc8d7d02823b9c1468bd6845f2fac6cf80bf1b5644bc1a3837f03ce35b405e8167001a320a07bc0ad01b6177405c819900ee08bc295813901ee19c436186d106f62d1c14a8fcc86f7018c5e98d5317ce0abc1e0837b216d19c603b8cc70146206c3de86710d26)) (q (ReplayFast.packedGroup 6 0x1ccc21c89e308e2277a2f1cc11193d13c61ad84f1248a131425f860b0bc6308263dd07518ef0d241a9907700c1178663d85e08cc736a473784051ce5183630686628ad731dc64642199d8a196c2b542178432085a2f0ce531b36102472645738ae615e42f04c9f995a327c1ff84011d1932b66e38dcf07fa36fa652cd8502ce35aa608cca5182132a60718145213131ee63d8405080e392a64fce9508123a7a646cdd31d460ffc754460d8c1a37342018dc49823327c6088dc898ef31dc6464ca587ee0fec1fc8dbc993f10142038e8e993302140304c978b1a4612648c3d507a21e3c07c89d8991b375c2028ea49907406c38c850498f736642018d9681f341d42c1834901f23c8a63bc3f707f63732560c855158131d627a8f5298e71314266855098db26bc7cf8adc96f30fbc7a886ee96cf2a4c00a8a4091f72de403b88fa95732d9c55c801514d1215642a8b7a98d72dd455e801514d52d2e4b78b4b15412e5e4d6850f172d24ce4998a9492cf02147cb4887910e259c1e8896c8cbf13ac32f4c698c2e1e04762865b139228242b5889c8cbf055432f4c5b9a0e369c8e18d4c9623316c58883d115dd316e1e783d516a90c2628b8308989f0f3c1ea8a6596b229945ae41178342146408d81171e55310e15e82b90aa51fb608b81a48dcb39f43728e8888a7114c3f64c1d805a00cc1804c0d9d1244d470641c5838a072c02c45fb8c0617ec30049cd8a2e2732602c51900d642b2600c4f325612ffe37784c51e65085e10b805897df402c391479383be26d23c4cfb3046e1c1c3a1878905aa1e4c0ff4beb89c605c25f3cab1046a29825f2cad5046a2a1a394c72917ca37141fd8e9a97cb0fe42038dd697a713747bc4bc989ba482c33d4bbf995206140c48c8e85ef00544a1428f851e0bda5dec40101a52ece8848692972b01c4069442f8b4e10ba5c0c40918b5182e2cc860a9037138c40d4469816211a25bfcec913a91bbe28b86ee812f028404b4b2d81522cb22b4c1491e4903ce09480f2892f125c2b443ab8ca20eaa1b9c50706e5134e2e192f88997132c269830896bf06240db4b478b121cba0dbc07300d23eec0db4a7d9f8629561f7830093d7232406880af19ed07de34686911f5201a464c8c6b19763cd465641f583ee07d469c49a580f246724c7c4071e310bfe161927305fd083666a8d2d1b1e0224235820c885b1494216494b9296263c56d82331519263e4a589ac92f7005452f49699e4e3cbc5de48fba4320362080c1010c5d182e9228a7d2201078e0fb860a81d746ec0f180eb030109760a288fa81d300c4074825c8ad304042b4493395560f4c560491da26e14c2270c4db09c205c247dc2c5021919fe33f8d1491cf085412847d585721f520b1c16307e608fc84f48d5826604b46ee48ab9e6e135a446d2131e45111e79b844709ad221e1ea83cf130922164c7897b07a625a2134c1e104d20b1233fce390cfe379a440cd931a6207e46bf486d858648a21bdc0a3015e350a0cac19506f5213e4008823079e210a403c3cf11f5200640c885107a620da3eacdc1078110de21b8e2c8da31b445ff87d51c291e961e88db683db3b7c76b81ec858b1e94779425d858a3e2c12e47a58f4a07a23eac18d1bd91ef69098ef281f303e400e45f7804e17da3cec0b70139087e05c821e8f33015c88f46d198022ffa333c17502fa135a07bcf570ccd02ae07b80aa8d1710942138b808ce3136c2c5916922e1199e2ce9051003918be2ce91268c4727944ec83d113b505fe0bf91f4885b069c26a830284bb00747ab825c82c70fcc0b1431987a20f545784163847e0c6411f91d702c618e415a80b708590f5e26e84e107ad187e4038b9516fd187630e81b102e211e4452461d926611e449b460b815e47222fbc02b18e902ae05587bd1981170616183028b7f02e41e0858580ae087a09ac135026604ec6f5416387e6058a2bac5751c66352c0fc8df68aeb15d469f81f51a6d15d60fb81fb1be1146e0fb81fb1be511ae0fb81fb1ae5058e0b18581047e41b2225c5750c150e464008d811ace059c6cb434f898e40ea1a6c03b00f201c464b8ca518ee1a2c63443198b0241b2171c0270ccd0b6e18082c70525008e01180790f39058e1c8806302c618841a7834d0c3a003417182db0ce1065603b831882c70e4402f834f056a0d3431c81950172058c8eb842d8c7a0f020cac63d032908f603c8c9e832b0e4417182db00be018c1a782b5069a18e42fb8527085a0f040298163047a017402f8249032a076a11ed1231e0a1f720b1c0630bee188c30f823d24ee058c2c2442d80c617dc64691d70c4649dc11e8162882707d4691437b86f60c621c8c63d056a18e411f8413056a0d3c1c885270c7208fc02d80630bee02e4124842d0fa903de05480f68133028c04c80d08723149c31c851b069e0d3431c800d00c2020c0d4886d0b82018c646862507220c548dd846b0895146e03081a90f323012235c4bf047e18ba1bdc07b06f510b61a782b5069a17dc7878245029a16fc28d8ee100c2448c252817504d610b436882f908d520066958cd31ace324c6bb47d582f205d40be844b236e148426b47bd814a33423cec29f22e919fe09985288ce317dc2c284d701d6078a333c029004a31ca09acde1026a38fa2cac031027e016217ec36306ca38ac17e8e1a8a3f) (ReplayFast.packedGroup 6 0xc8c0b58b831266005442a8a5d07a6290a049c4d100ee486a001c0930bc613c4001411382e60972049c0c50126083400185f5183e0be417d92450106199c03040a782f20972049c003041a03042f0845b02ce031423081950126031c5b8818900d219bc7d4868d0316371c69680a7022635ec0db81f1221a3bd20dbcd6b194a04c40db418b859e03420b3c283018a18341218b7108c21784967858f08b6065460f818b02ce28d466381390376100c63e8d2b031201a40db80a70cde05940898ef51aed06ee09c8c7f1b7a0624034852b037619ca0b3c2cb080631f40b38d66859731fc6b48167831204c40b381b6831706542308407165a1014068818b19610a0e0638248841b000c9678cc083ef0534772886d03b5024e0498cb6837b3a8c6b083651d1106ae2308cd1080e100c63f81871af1068e0e98c98812732cc2048c808007024c00185e301d70b7c1a940d79d5a245c2bd83128127000c06b83910586031406080c707b20174331860d0bc2024c07586530b8a068c12380bb03ee09dc17d820d052a231c158828305560a1c66387bd069e44fc7c98b9d035619fc08781bd08b236c4506420d815602ec5b880590b2a049c0a2814d05c610f4663820d069a334c7c141f7815602ec5b8886d0bee231c0ed8595024e05140a6843d198e08341a689eb1f0607dc1538bd8834718343298b710bc21184124819502ce2e9476a85db0bae0b2c137918b087103ae30682c30a2e2454181891b1e0a007429c82c30a2e0c0c48a8b710bc211841248c010952059c7ef845f022e084c368915b124e376c0fd8d3281272dc430682c30ad2194c0758247017602ac321886d0a4a071c141829505560ac43de834f227e068c0b88093037a13022b4c517122a246c00e85690a73091c05d85388723000c06b83908cd7465479b92428723031406080c700ba198c3068b710cd60e4412380bb0a72194c1a991190b2609b42f3814d00b114e61618517122a075c05683028723178430684610492059c1c88653174a086c2ed85d71daa09bc086868b1ad2100c6b343918c1a0b0c28b8915180214e41818fdf0eca084c241845f23161a2c1c884031ad11a2e20384051bc919ae1a9826704da00742b482470176071c3214569849215a432181170ca5198e1918cc08ba70c8c124824d0cc6194a001c0d7000632642f1456984363b54321842d0a4a0a1c7954003818e035c64c80c5018249b40308051009e000a21ccca50812379a165cdc7196e2cb4068818b8312318a001c60d0bc22dc42308195000609241a9818b174a194c0758c0302ce15f41a4827508720bec17c8447059510e6216904102461b44357892683170d4c230860d16e2178428b864d035e306c181842d0a9e0afc163856920e6223419f8b9d0316059c165cca51bce10246f4418b831619ac447418b846e062c4618f5b1199000e165835302ce000c3298b11180606c47ab88870613058429281a6800719340d7842d0006221c1198239189e2a820d7c31509523c12001c517183610b42a788870ad206240d78c871912000c63842cf8162028c6ae42cb8f1e201c46b41bd869a10244f58e3b1aba2ecc6f440eb96e218342308249032a176c663813901d62d7c64040eb82722cb406882cb0d26062435981bd1965035e075830900be183432984390bb6035c2f180c50c1a10e4123805b0ca6086c10e80590bb6174c0638b71263e03e46098b710bc60f640b28c0306a60cfc7ab825f0556057c60d818101de45248d887eb19961e0479e82cf19221b44623871312f910e62f180c7018218343298249039a33246018353056e44ea184c0eb19810b3e16782371f390b3e4c2931912d906d611b8f1681d703e427a81d300be0b3c2f180c7018a4c7c12481b5095203dc07590790f5506d60e98517244a0d4c8ab831503690b3e66785e90616017c07c868b0ad6150c12180d707ee494c02d83530612097c15991290d860d542c3843918da0b3c5a5443981f223cc07c925304060d4c02d82b3062a10e2345c2030616017c0e980f907b20bd417680c7263e0ca419792cb0a86035c1a991190872097c3ed9129206e2dfc1a481250d160d542c38cd515fe0b3c368896e88730c2c1a9911904be1f6c894903706920d542c38977059e291c7c689dd09c610e2167cc4f059d25de7498c111342332c3c187810e623b142e68397155225dc39a8a5a999f017c6674cd596ba2e8459b87451631333e65680d72322031c66740d781ae18bc13580fb0039333e8c880c306130c241a982b3236d0c261a983150611198e192831f1da90fde1fb866288c3118486d8ccf1b01024e6df8d571bce024c71c4cd3854e0aa47464cd19da211842028e05030e32c2667c4031b052bce0288af299973a4c3094cbb923e08ac56b4b7199762dc420184051b45332602d80bb00b1331e67c8dc31ba2100c6e54cc5a2361a32661d2450ca50196038806487ef330c1ff83f71b4d330e73683fb1b4902661b2809899831c3c1a945e9865e0ca432685e897d713ac5f54cbb96e2398c2038da48bd33b542f48cad8a86151c1284a4d953e2c5400a8a4c96e339b473284091b4d2c2e2c490b88fdb05843f64a47948e2dc45854c9f933625144ac8015132d32362d291390b95304656c89ab23fe2a2a167d0130eee1bc4167460ba2ae1f6c2a744398f0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48041dc833491d3017c006887a91cf0af41068ad291bf08dc58548d79ea23f8400e466982a619a2466c46d08e63f022c1c583118119a6213850f0cd11d2e954874a8ce7074c12844c5898a2ab2031c0630ce5230e0318c748227018c08948ab80c6259a223c063088d05fe031817e8337018c0cd40e580c6039225cc0630971221e0319250910b018c90742eb80c60baa29bc0630a6d220e031910285c3018c17044d780c6135a42ac4eb09d22382427c07b23d9206e2d080fd089d202e1c184b4821309ac084480989de153a403ca490ba3005454d438396ae298400a8ab0861f162497b87750e621ddc39e84dd0ba2202c1b99279250e00a4095830f0705200616084dd0bda4bdc37a907d0eed0e0e0598382866f2f5c19b47eb8a0e4b623edc5a50b9502ee04d80ba8f7b0f7c80441f783ee0c020cac1950aa51eae0228b78823b1a1c08e41c183823012105c0a5041504962d28124896f0f4c7948f770aae0b042b08b6d078912c605c8c4888cb137c23244af896e12c425747938ca226222b1c4eb0ac5082e096820a83df19440f7478f8ca2107a3b5c08705723c2a3b2c801109e3ee41ea88168eab19343a2448d947612347cc47458096011419e412180b20a24090472f9cd6102473846fd814a02bc698411d898e039c08e46719b1607e46ba458580aa16122f1ca4d1631122e64f881b0939118e2d2915d0b9904be0978462824b16ac338411d823a122c092451b8b7a0e9c2f141f58a3607d46a040bb875202ea24ec9af093a2582368c1b71e5916b62d285b10b5919c62d38a8287fb438c1fe86708b5b16b453f43b3862a0e22147c5c3051d0ec61d983b100b11b0e0b58a0b136e00544e444138826349a359c47308f2264a1c1c2a507050ff61ff83fd1b2d1a2e4fc83db13d919fe22285e68ce7456c0a484f91155189e1ef8627081d19c672784091b3910c678d84310ec612ac474454b88da152a333c3970ba1198e2f7851102a63d0a32bc6a7137918fe2c587448c3f3cb48b9901e892b0d94205426f8b22125413744fb892a09c427d45f7836205c22f4c4270a1e1aaa26ac5af09a9178e2c985e68a973cb42a545e18b26429a2ebc58925ed174e1db841a89ab16c426a458391ba0054456456988f219c22a5c61f170912367cd8c6c850f1474143848d252514e604e80ce89e30f847e34469846e11a226ac5a514b113462d285af154d13362d384338a0e11cc9448455021e09dc21944c592f62d12260c9bf002a289224ec94d002a26aa248c015117911f62d292aa88d308d44a4446195ce005451f445f820a18fa22cc23f11e108962ce92c88447088c112442d89f210b221ec6fd0a5910e628e926e885b09cc2ce9266879b11b4789439180de0dfe45a92e486eb14640e4834d8c9a473a189cfed0bfe13ac0b842fb89ba1624284872f230a1ddc3ba873b0e6211cc3aa83610b910be62368f3a85d316ec2c8915485c7083417242cf8b6e077c7d742cb849a177412442958e321de433d428383fe09a676381b4847b0ef41dd81c6841b1314266854a83ef0ba432b41f18386391207cc0f90939078e0b583751f6106ee5a78f5883730c5408080ac81af06e423e80d6837311f46e641b78926124402c41a1898a13342a741958646145c8e687da82c30adc488413589ba425a07cc4c7099e153a06bcdd707fa3712001c8df000613fc922845b18ee3d62049c64d11cd000e001809320ea160c1a98ef303ce09b444140938006024c83a8c7b0b060dfc791400391e6000c049818b01ae367401c86911f5a395407c813501ae367472a81610b8a11a46608e4e82c3194c72e41358a4e0c8c5c08e4e81f3000c04980d711e6062c72c8d9d00721a347d489331706062c584888500de32840388068812703e402f80d7000623cc0ca8dcf1d3e02c401c86911f5a024c09a85c507423efc154829b1cf63a9c7438315090a3c12049c0390d261acc3488fad0162059429381d31c4e01dc47d80930372010409c8a09074216245058511191904d63298ea8822f1e4c4e340d780060f6406b80c709fe116c08b928318f5045e2c7816b259e116c1ad84d914162ae4635858b08f2142496b88090f0a080c39e914d0491038e1a083cc81af045c0dd80c70182031400181f1038604d40b0808324da07241648cc101c6035c76a818b052a394c6cd8c671c99038e0db80e30315058629281a7034213540b08141003a0484146890f0ba6326209ac24b049202ec041926d0392071c161831f10da07dc777865309f2171406b8f93031604d46cd8d471c5e08f40f141f19b4e353401c868f0cf2478468341bb822e000c98f80c7018203140e18da7194e01c462d41b78ca6396a0d7c2490a7e092a0b9cd951c862e04720416783a61934126411787b2000c0b380c7018203140db80e3022d035e10a8ead01ae09a2071c00d20ea15f42c18f571d5a3c8c07e816b01c631ec9078c6a822f000c0db818b06a6045c0b98267003a06bc0e1886d02c23c1408d9242835f36546a28cfd047a470a0b9cb83126649b45ea86531612300c44283091ead045e1a9818b0a4e06bc1648267003a05cc0e181c9022d05ce0c58d951c82390c3b58173141506be5c1893324da06bc2168b09110906de02f80f9032b28244fa83d30c45062e50489c9045622720b9c5a518d1059e0018cc10bd2) (ReplayFast.packedGroup 6 0x49a20cac3db0f2e27ba0b0c129045622944fd8161263e24dc11b8157032a0f741f0816b13de017c4f182c109d23aec19c8a18832b27ec389861882c31444097d31f126d04a64fd812902d60f4409784b50c76289c1ee87131d6e26f2097c9fb02d60f442fc85270cf6194c3b78f611d661fc411189ef0462475a094c63d0ca2289c25a84dd120a24dc094927513c504a64fd83d32186047e32b876e823b0ee41a941079e9642d4579891081bf2a8c2ff4097990a025c06f8c8b1fe6012400b81070062323c0bc8019025601dc637802f18f200cc657811d176e32aa08ec033195e00bc63c844518ae32fa06fc02f18f2028c0198caf0062323c010812901be32ac6378c9323c2059433e91f9175232d206fcc6f0062323c0178c79006632bc0228c9302ca01841648c18812f00cc6578031191e00bc63c804518de025c03b819f003204746458c9302ca47e406f8060823b00cc657802f18f205e47e291f901bf0b2460c8caa812f00bc63c8c6f23c219f436f8679003e028c04b8c9b006632bc0188c8f002e00d40978cbf01be322c0f2811f0cc204ac00c8161195604740188c8f0256006400b90d482c3111486a411f806632bc0238049175a0a5c14c829b195632d465c84450baa220a06fc02f18f231bc8f0867d0d3a007c0518033195e00c46478047009200d409480df01ea2ea47c08435196a0a5c90f8caa812f00c40178c790ba2047c04b8c6e823f00bc63c8161032a19f408f4195806632bc65a8031005e17443c58c79191e04b40528ba919090586018802f18f200cc6578369197a0d9465c835d191e011c2088f6b0b8a082c35f8679023f47846374097a3ca025a08ec435181d027e106902a8033098c04f8e251b12065469e80a3023e1a0c3468255023a325408f86890dba006417881611c31047e0ca811f1a79098e0ca8d3d013e389408e82fd19290956710807923bd027e08e8c9504aa362404f8e2108020314715409f9b12065469e80a3023a325404f8811017233cc70882631c2e2fa45f0426399e6047464a80cd1c560bc40ca8d3d237e386a12ac1951a7a047464a809f04aa388440880b919e638441318be11c2e0bc43ad80cd1c360da47154263832a34f467980891c221a1433c919684ab065469e8cf3011226946c441cf86c23c7a0cac11d017a325208ecd89049a02fc69e80710239047e3ad8cf2813f4c1c7088d89023e388403c814f032a051c6ef8021009e015c02986b11bde00a4093809f1f021a4c4c78e28823f38440a3814f003210dc70c81951c5a013c02b80530d6237bc08f81cf067a0b2413a8e1b04aa098c8d342759c22053c0a38057009e362471481951bbe008402986b11bde00a409382ed05e238ac64a83fb00e2027c8ba41cf809e3fc428b81cf00c1006608f870f0a2e00620cace2d023e0a9c151829d1c42386470d870f04b206520b0c84d1c35047e08f8d8907ea33cc0518bb121f9047e69e80bf049904760b68cf2813f02a46794019810a0b7c03092fb00320b1c8d591108033305404282df00c20594443817f1186377c08f8019013e33cc046867d0d3a435c08e8dee80330b7c15982750032021403092fb02ca487c0b08345024e37bc70880df0cd603c208fcc15010a0b7c03088c302be05fc6ef888725f605949668493023e37bc3598f85005e34f46498cf28d67021416f8061182a05fc6ef92fb02ca33cc6498d3d016a32b2335c69d0cfa491c679464b8b4a3b0221ec50b08e610f496e461d8b620d0a210c3e5075a192c2104615807a034a2e8cc8f03f231e22cfcb73072e12d22b4c3b9076a3ae217fc13f05fd14be7c7902d1d71136e5e089fc86df00bc7fd410382062fd218bc2730bd50a7e2f98ae284c3003463540098b1e118430a800904af16641ad8609096a00341c7400980124b3c2e8400980120e5c995800d13b50026004845b001a2772004c5090b5e313426d84790ad23f1c8b883df0ed21d8439e86f90b3e14bc14f807b02620c5c37b86d900120984048825704aa0dba30aca4b2656166422d8a430c1229141ef83971f8e292228fc66b232a051495a44618ba623d45488aeb08c2193c2e988f515d62a444eb84610a3e174c47a8aeb1522174c1db84608ba718547a385d315d518564eb8ae90ba62bac5488a3f0c2a00341198ae512ca18ec9814615952208fc0068ae50c763914965822b11a5174e5708a91147e11842e988d30b1e2ba486c822b0e861dec86983d115bd174e2e989d6844f43bc35382268ba708540068ae503a6193412844f19f1a44c2245c5bd0b260d1c75a442f884a11e430a42ffa2921f5a17dc4eb0bfd099e4788267051b2574136c00d1251099e19083e90f1e4924133805f11d2222a133c26d04ce2604006892e84db08ac47d89a684cf23d419083e9183a4084161826705fe49cc02e82770836174c1c983a315a60ee402c826d051a187449d8937002a249a136c26d085e26644cb899b132a264c4b885a705f510be24584f1085e26b44ba834107c21c0a278c50d0a0e26a2136c26d1e12122e4d1899d133e13c44b9426d932e1acc4ca426782aa0c841f48c1d2042097c136826700ba106c2e983b900b2122c30ed21303cd122e0b28c9f093a122c2718fed0eee1aa40b7861d12690a4e95091d7052523ee006893891e3194416184f30a2e13dc7f291830106)) (q (ReplayFast.packedGroup 6 0x3adc3f7409784761f12032c1fb033200b404b8031005e026405180651a9e063469d4099862206641a28c1d07b200b41818045006600c402487c51596142c5df881510a6211400c815708ca076c02f882480cb028c2848199005a025c019802f1596026411c80651b5a0d9c39788028133066401680310146092c0198a551596025c023804b01320d9c1e085df046e10e43148e6108a637fa04cc199005a025c01980310132063411b8e031c160d943fe4099833200cc0168dad1cc239c40cf8098814714241888199005a025c01787b30f5e019611a875f1a9e36b40ad80a300c90d161f98c1c862300cc01683108607066427b8517008a499403042c7846e204a0d5c1530bd1066660e83f303560b1c0cc83b906060d141b041ab858e06642fc83b90ca63074181836107d614241ec8033005a01240fd83ed071a21b4489805f066209242ee8ccb03561e040e188030fd24ce43cf43ed87da1c4c206c00d0f9d06ae018802d03560f443dc43eb87b20faa1f6c50909ba184c2d88f630fcd0fae284838d001a0fac3c0840d0c2620a42308633104d0fae2fc87651e7a196c97b855b0fa21f2c80b87ce87730c0c0cc82c7183a0f6431d864d10ee05ac27b882110823ca431985230c2608c428883870f810d862fc8033005a12d4425863910e2295441f882f07a216bc827858d10ae1f645d2880d03d2410408291310f521434115876c860706641638c1d06c217e42e286530c4216241ec8033005a0fb418182c30eca0ee497b87790cba0fac40c8837201e20a21f5cafb07d62074333846087d70c341b98b2510590ee640f883f201e20ba1b0c199058e30740fd84f706c10e3e3ff87e723fe1ee21b0c3870c760d821c3c031005a3e9a1b0c5890bf20f643b2838706c2205432587fe870f1624412864b102d0d862fc87650b120f6427490110ede3d84759836111be0dbe39a87f486c31f1479c87b883f7031c60e4199858e30741b08c23070e21442e28047008a00c40178049009621bc3298afb0c4a18840cc886906de11cc7048d591cd207ec3f94387902618ec43c80150fe50d86611836105b50dbe019802d061a170441142db85b621ba1b0c2c7183a0f64019864710e6214431b8ac510f221a47c687811e7a0e3441984f71046406c4214345801a1f82192c033006221ac28e909085fb192443c42db801a1f7a163c3e918390a9e1d1836e840f44648388353070e167418a41438b6a383a040c5a522de1102036c339216a0af47a581430b86147494883470daa02dc02c806d068e1b5405b90b5074e170c28e9291057a3d2c0a18059065e0c9440890b30102132c2ce82c7040e18b20bdc95712a625540bd89508507406c2f882c102a63c5213ac39707b6406c1e787151ec21c04391863121c9098e7a3816284ab409c1018ef284471f4c300420d85223022031c2c3001a017c031420b8b16003450942078b42484c75a41198a02057c26b4043a5763d2c14882870232010c04d8ff480c73cb40318eca82c70fcc2908459047e0fac3cb85b9254a4a842bd85790b46058c0b58fff040e003450489c9136e280c26e816b1f46083449842079ffe2af45b98b3b16d22c8453581df0b120d04213875721061d8c3ba879115f2081c5b0902704063bcc502416387e608fc95085210b721e5c1f5845902c6082c111825504c6273c50b84b5126a27b4345823302220e5c6fe8e6f0f32048a131c27504ab08fc9529119047e0fcc84f84590a424a942bd85790ada0fac779883b0961082e13183f308b2058c4e7816304aa082c1f984590f2e0a0c4f6420b847e4a8410590791dba0922141c23f0a4216e41f9845902c612d413a81df0be64a942d192a10b120a9c1418427142d0a9e11f85210b720fcc22c8163096a0e5c18582a707a227e2153c72708160f6c4fc42839f5e0d044fc427587e611640b189ba84c708fc29083f308b2427c952857b07d6446415c84b11de5082e11f85210b720fcc22c92a10f2e0fac4d38ad5246a2a1c5978b910222167c287820b1bf2115c2a587d484ab08fc29083f308b24a942bc856d25421e5c1f5806f21e214e43ce8dc10fba3c141ab422380de3db416d80550a71083621987390e9e01bc106927902a22b3a106c4270a0e11cc21987370e721d043a782bf1e19058e11f92a502c64462105c7371d8a1cd20cac00d025d05ee1ed900e82c3224c11589be825f047c0978a24823f047c4fd412983be16c4141411f823e289c0b089370252411a0b0c11f144e058447a816a82c3058408f8195144d05864e8811f144e04a411f89bd04660fcc73b411f82f6278c4e8816102d60f4402f88a50456047c869417b93a205840b58f210a4505864e8812902c224dc4de823502f6278c1e9823b1ce905ee4e8805f02f6229425a85090ac505864e88129131a1444452805f13c62e6c57b89ee825f0e3c1ad412993a227ec0948a2502c204bc4f183cf041505860948a2502c2082e324816a82c327ec09789e3058204a451286350c8e289c25a816103cb0f7438b8785161e0f120b0c129144a191c25a830d09be27ec37882d0825f04a49228a24825304a411588a5025e27ec1e9805f13c504be094822b114a04bc0c189fb02c2289c31e816b032a08fc31d838f0f2e0fcc95292a113de26f42b685a314320d040ef823318a204445088dfd027a) (ReplayFast.packedGroup 6 0x16942c4835d1ed21dd43b787311d5e3e3406a92851e9611b42e582031e0d004e14680130c9a257a009c26d12ba257c494821504a23ab42bd8012871b193c767426984d20d121c3ca692632297a021c3ef00850dde0a78bf086eb40f415d92648087071c02d804286df0fd455f8b5707b62cc21b3c25900390bce28b83ef2462026c17987ab06520112036c29100d90d8605b81fa868b144456843258ca20cd2110c1df04410c461e8858908610c0e21284e30e8d004e009852e85fb004c2b442f38026235a16dc01312d50b4e00982d285ab004c3b5412180260482163c01323d10a9e00986d0851f004c1d8423d802608f20dbc013036d085e00982168007004c00141c58026071213ac013111903de00980f6845f004c11741ef802607ba0ffc0131fbd07ee009877c83d7004c0f541c78026227a0dec0130f2906960098792831b004c25d415b802612e2094c0130755038e0098f0a8147004c769409980263e1204bc01321950196009900480c7004c57e40598026071a025c0131d7101260098f50808f004c7ab401d80260072022c01300b100ce0098ed4806300c423586708063104c694402f805e39bc2048e66805f0ffc7c8402d8a0e11cc3f5917d0a59005e284891c8027004c00b823b07d249aa009c013071e005c1f4926b04620194190802f00261b3401687b50ff61cd43f1402d802e0fa4935823100620194195802f005a004c25b83d30ea61efa018c01700ca0c84009802f0b5e00c401687c310461444163861b0f023cf4071884280634cac00b402f802e0fa401787fd005a004c935823b0fca04a43db402d805e004c1ec802d07c249ac3fe823b0fca47fc3db402d87b2004c935823b071d005e0178013012e00b40198013012e00c42c78017008e0114024804b108620f47c687810cb6103441f84f7102e2ed441c8375071d00ce009815b0b5e0d04019806309ee00c42c782da80c7028c04b80310b1e004c03287451046405c38c87870a0a07fc11881fa8067056c04b83d100ca0c2c00983410b5e00cc1c98031002e0264326871300c5056e05180970062163c00b802f002620b441988271f1a0f4479487810ba63cf432d85fb0456017c3cd40a3805e1ff400980970062163c00b87ff10260d9c06a8f8d160a3ca42c687fb16ca201204bc8030fd200bc4148013106e0f8401880171092163c428823505aa1e0479e8ec51f9e436440c805f0f3d018e1ef8611081e13c2018c013005e00c441885a5034a20cc2c48829104e0f741e88ec080630694009803110a205ac41b85970eca13dc3e8800d109500c601881a510e6004c1ef85af005e011c0c688410aaa163442c811f001a12d435a80a31042219c0ad4031872e004c1ef85af00ca0c2c031840b00621c9439184b30a22142479e8eaf0ea2185c3dc883f04620e1a031c065012e06f41cb801307be00bc02380651ed61844022804900961d9427b8653107e31643de8fc705e6018c41c41bd802600bc03283d1079e06f43b28323072e004c1ef802f008e01947b586110ca621bc62c87bd1f8e0bcc031885c837b4914004419987ba00ce5f7840a805f0e3401781bd034a0664009402f837a00cc01783ef002648ac995819883f70e1c3e141bd87de0a9c019802f07de0e2400981bd24d60d9c3f4823b23fe1eea0dec3ef002649ac118823b071e0f741e883c8834b019404bc0450096025a0ccc7f31026005443940978b32182427e833c80632e4c309402d87be0f7441340178a3a00cc018909080270194019802f0026066400b8415082e0e2441a81a5104a00b4935884505820d041e588150e361d0c1b78096834b005c1908064805b06640098017104a21141e982fc802f06644298017005a20941e78844805b005c0cc885317ee211200bc01700ca00b419181bc805b00cc0fd802d0cda066400b887710a6004c0328031005e1d1441285490a6a0a3c0d2884504ea327469c90fb19c9005e00980650eaa0664032832510a60c8c00b41fb802607ec3268065033207ec1928853008a012c19e8017802e163c43c4017833221c422880650616137400b8f2d10be2abc3a6865b1ed2211200bc19910e2005c024804b093e003402f842c851f00cc0188543261507ee0cc887707b2214c0098065061600cc01781bd0c8e21e42c484f7104a404c1ea87790cba102c1c98397246220d20dec19900260194022804b19860cf20ccc0130c6a058a009c2630025063642083411061028e01980310145004e00983e9002606340328f7d083a20d41db88770b1221141a086f5064220920c6cf5d10f1004e131801282b720f440e8869105a403c4324099806600bc0de401390a6211404c887907a200c470680650616056c0c68835068e004c0fd8199072641d43f041fb871a00cc00b802d005e012402583d9051e128c8ee85170cda400464e419987a200cc1bb882504e61b920c6c065108a026443c815b10a60f440198e89005e358462f830b07b60d947548377104a13dc179806310e1056e42983d100663a240178d610616217c82c87790cba056c1c6883507b612520adc853008e012c43b815b106a0f0420c415b8092012c00984a5094214cc6204013806600c40098c0d10d5028e241930a8133166c3f04065806600b45658345060601940cc8f5d183a0f64437884b10e2203441f83d10e26))) (q (q (ReplayFast.packedGroup 6 0x2fc05e8e451946003c034829d0312397c0518e1281330bc4651407b9c6204cc03d8de2812b021c485408b8152340a043d101187205d40be82ea80ff01c465180791ca2396c1fd82f51cb901ee7188c39025a04dc09d8df51c26066c72f406780f201c472882f51945010605c8217078100ee27c859d04e6464c7968f3f1f0e021415d84a3008a0ef41a940298036042200fc347040d000600f8c2f008200045e78bb9011202543428001179e478c5dc401f80022f3c5dc8089003e309c01d82b306aa2e8c16f808500fe308403084f5011601ec33b8c350dc600a4614831500ce238a03fc087186200ec5dc8001179e10445ee8c3306d2492c614807100fd021e0008bcf21f62ee2014c29d005101ee01d801f184e47e40b28085177200045e78ba30a762fcc51c842b084a03cc91b8bfd1dda305a033c08505be0bbc173817f00c1010601d8001179e0d8c1b28c3305da30a201dcbb9186200045e7808917ba30ac03c831c803f007c1e58bdd00022f3c5dc8089003e10a4212803b07ea467401e826480772ee401d8c2b057200045e78041182e02e47e685dd186d01065dc801f00022f3c214842504ca303c5fc90fb054630a40fc835d186a3bdc5fe403b803e10a421280da805310a4213827a803f1b5c3408001179e47845dc4001800203046194001800200a45ee83ff013100060148bdd0002309c2148427084a0d740608c3307fe30bc0ee801e805302f45d38001184e00a461782a117ba0d541e386db0d1e2e52014c0b7013a00046138429084e10941ae837d003f30a414b819c800300ec6058001185601ec1aa801f017a02fc0608bdd174e30941fe81891f562f8a00fc001185600ec6058429017e1e7405e81dd184a0d745d38c290312475433a8be280032f740008c2f016e007c04e8001185e0de461983fb1861007e00f8c290076302c03b8001185e0d54069868d0dc602dc2148427013a0d74140401f800207746174001803e0002012c085008900060008c35055200ec605813917ba01dc0338c2905da30cc1ff835505e22e9c012917480032f7401d8c0b174600a40008bfd008230a400f8067026e04c460b8bf3016a0384221845d01ca027200fc01f1771019e015807706aa3e0434988c91771010612c82ef05ba021a000c12b000100a601d8c0b17ba01dc1aa8ba300820a6c614825905da0bbc16e8c3307fe021c5fe802900cd021e8b080e705ce135a033c42b084e04540c28187184a03245d3400180ee0d54215842700022e9c06580c9186630941ff8185022a00a635280d8800300a42158427030e045435086a30cb219bc000806680772f7401d808701331e7461740878132052c60b8bb9010e03d45f98c370a92073c39083c9186a044c87c85c502b1073e1aa8695172a02f45d340f5826603d487992468227044c5dc415986aa10a421383a10e0a3eb4371869104f62e54614807f85e22e9a01dc0990296305c159807f185e00ec043c405186101fe04380b706c2028c2ca8145186a2ff403f8bf28297052c1e6403b86ba00ec0e782a902b230d20e7c355073905661018bb90132044e5d1842b084a0a6c614811321ea2fca089c25905de11148d582d7022500ee1c9835d06aa1c343828fad0d3e1c843718691079230d430a80990852109c149827d007630a407a825902b22fca04cc099039e0d745ee8c2b185e10241528079052730bc5ee83550e11073e0e78ba7004a2ee400f8bdd185602646178409054a01e41d88c1706aa3ef41aa8ba3244e199461a8133025a2fcc0cd8bfc839f2f746158099185e102415280c9184a027402a81cf019630a420d8259052601bc0e1409997ba0ec460b8c2b016e0ad41d58c35029a020c04c43ab816e01e41d58bf3028a020c02243ab827600841da879c80ff10941d5807f0dd1073e6178c2b081201e406581cf18650f36159808717e103d6215842501e90f2e6178429084a33721e4c427084a171c09d82a908fd0f1e214842504c90ee603c8bbc876b0df4614802b06aa0eac14e91ea8763091c61b43ab8852109c1ae837d18520a7413e435597ba02a45dc4345868a1b3c1e343358eee1e42188c07900090c3e1f2931284db282c18689e682f7123c404411f86aa312c1a940e98b12047c031c00d0969004e00980e900c609b44b0817b03ce24a4006895d0c76004c136896100c6255c074895312aa0f34188426d9e8e079e4b1801300c6255c0748953125209b44ae810b12c216245828954834b0f442fd4063925200344ae8651034a017403181eb066a079c10983b500890696494800d12ba0c3c28b8651034a49b464c8550861f24a4006895d0ca212fc26184c709ea22ac5ea828d818e107a0b1c05d008903a6074896302c63d1c4b040e982c6258496780e902c64cac4b040e992ba03a44ab8013051a1e143758954851b058c4b0801308e6255c39e9151248a2542074c957002625740b189610bea0d7406a92850b860a447a5846d12aa1bac3c2873d22a20d1c2cc895101d23ad20b1c30f12ae0a344ae84dd002616242fc895507a217f43b78eaf0dd6058c4b1430f92aa0fd4009828d12ba0d743d8826712a20f4c187833901a90a36146895707ca0a344ab838f8ca23df2146c28d2282258a146c929002625541e883dd0b120a344ac818d10fe424c3b78eaf256e2cf2146c3dd0026) (ReplayFast.packedGroup 6 0x123c12f8271115a2e6c90685110a1a0c2c43e88b702f6072c7f3808b042e04320e7c06f14a906ee04e80d48357253c2f48a82834f109431f41a38dfe1c0479e87830ea212cc5e3402b89da06aa013c02b004e0dc20c4c51506ea19cc0ea814a82fb08d49208ec70e550026995800882eb14243a5852c82b349d413341278a2e498a089c1790661042e7f58b9e81530034449407d82f2051416c8331034614dc2a082df195101460ba817d02f2151c15d8c210e1e3bac089404f83b6221488040378152358c7ee400980a218442c780370d8600dc922818900a216942c7859906b6116c30484d9009e01f40048347100e1bac3c287830e661cc499781bb152d01f603e89bb002a273a03ec3cf07ba1844093873f04be0e4c0ac404f8b4a18442f78383030a045c26284250b1611e48a8874f0dc21cc43ac403782160144308818904c213fc9418051021606240e781a7002a00347ae835b08b649b40308a61009e01f41ee83cf058a0d1412180371291069e0e784ff2506014408586110312169400688cb070613b41ee82c11eba0d6c22d81e3097e131c5638243048e1094030866300fa069c0f341cfa506042c0e781dd801a2a6a0e7d28300a2042c0c48015001a29220ddc01501b1041e2b28567095d01460288f472656282c7a3805108b628540288f4709fe22a40dd8189039e0c347a3805108b627542f985990b1e05540ee914504be041c4f98bfb13fd041e26f85270bd627fc1d483a50582041c1cc842e83bb11e42cc85f50dc21ccc3a787690f5a16a450e89f3068e18b20ddd2cf00a23d1c5114051839e0b2427f845b03c600340858f470312073c22d8b8715120d6c26384bf1eba162c27f8ad705920774030839300a206ea0f1c2c5009e01820eec5ab0406090c12385cd0ec6440476281a71055073e9228f47039e4b3c58941cf9e8e067600689e68337406c1ed87108313163c12b41879f4208ec292806f04223caa0c1c183121106165b38af0830705ac4598015118905fe117837d070a01920b6c01305ee264206cc0d9030629e206cc17f14a605b453a826314f6036453483e7071d05fe0c18a7902fe098c06c8a7a830705b49678a7482ff29a41f48a5f14d205b453a8651083a05fc1db8a7682ff29a40b68a7508b229ec1f0865102fe29e48079305148905fe0b6864514e905b600689b882cf0eb408440d994660364522816d137205fc0b8800d14ea162453b8a5f0a4608c40b3417f81b229140b6855b07aa0fd411590d30ede3d841c340d994be0f741e8805f02e2263411590d3128a03643b78a531d5e071c7c68a7282db404c3b78eaf1ec20fd452f8387160a0f7419f8a531f1a0fbc04e8a7282c313b475e41598bd6000a014c0290039052e1098211008900a6014909882630fbc604412b84e60cec40d8046824f0b041e7830d253a079208ac7750f064132089cf0f09923dca086c5a10bce16ec0f641098c9e107207ac4f3056a0af417140f397062bfc5a98b1880630ea41d2804a801f00c42ba8407001d00be0178da5140e36a2075c0590491039e329800481cb139c64b40e187de032a06dc23503be16c411340d98b5e0d04805876f0c06129c255903281a7414c01d40cb852201b4918409380fe024a05bc0a30d9102d632683b71c0d02c62468c6c814717cc16740698b3a01a2050c58b1645027e1d49214813b01b48bb4099888e043204ac5d1193501fe0ec81d700fe022e1dd83bd008901fe326807f2412300a03fc64d03b200cc24c83bb0ae6164c03f821d03ae0d5c056808783ee031404f407f83b20ca4019407b89e60b9203cca31045622ca03bc161136101a613881b72591003e0fa800e80cf1244467403f874a41d201ec5770afa0e2a007cdfb03ea35340fc8e3480170af40714005801639440028d491a06368403c816c8017002c0028d491a0602240508da100ce471a005ce5d000a35240078e4906d2002a007ce5b1a0600146a48da107f6470c03880988017340c00290fb1a91001601e8d031b42001472b80b1001e02f40058ca2807b00146d0807900e2394465180eb01290016002879c801f3684060809d1cb900166d0800f1cae02c40608e5d07fe0d740028e51054a0e747d686911b4202c406083b91cb900160028e491b42003c72b80b1018239741ff82f1194600f43468b94807b030405a8e5d1b42003c72b83ff194601c41ae8fa90e3e01a41f181830c2202fc0f840059b42003c72b80b1018239741ff80b506ba09dc14d839d0e0a1b8c4268e47007a394416f8005181205aa002c03d1ca20d740078e570536368405880c11cba0ffc1ce87050dc609e4129884d1c8e09fc385803f000a01dc0388e13010e328a01fc12708ee01ec1e68e5f003246ac0988de2807b0d740078e570536368405880c11cba0ffc1ce87050dc609fc228884d1c8e1c2c37382771df630e403c83110636049c23a85271cbe122c761400f9b42022c6d080c11cba00fc728840100f200f41be8e4906ba02f46d08ca3001e1a4c5ca403f874e02dc05a8da10182032c01f807700e201fc7098ca31f4a01b405180871cbe0c8c01d81e28197022c6d0403f9b42030472e803f013b0fec72d403f86fa39241ae80b7013900f61be8e49016e0d746d080c11cba00f401f82991ca2396c1fd809c816b03047be409d9b42034c34686931f52)) (q (ReplayFast.packedGroup 6 0xfd404a8bad00be014419e8dc103f60acc15681231efe4a6a046c6790d3202346668ce103f204cc0788ce901ba3dc2008c0bf054a09146b7813302ca0904698801111024c3406e80f10d3a19f43d38cd880230a941228d31014a35bc099816504121af435f86830d3203c40088c5c855702bc155813304121af435f86830d3203c4008912d18ba3332155cd3517f23382152c241048a364c06180bf19360dec6a1807101a21a3c33c91e119f504261f4810882270514089429f8a4e0d1214acbeb0bf90a3e0f68207079e0a6a141c06705d5035e28b832911ce035a13ac29b11e6281450589f5096e276a135c16b06320b3c1e782e68003000414f41ff851e087a0fbc22b0cbd079628e81f0835f0d841e983d513e9060e1948b7c82e70d2419b804682db0d7400a807681c705ac0b68379030628c44c68a708017075c0e4826b04c607940058275049606bc2a28029010f0a6c49889c91416263444e402983d20b1407e80288017098c0eb826b03ca09d40ec85170a4e091c071808700160abc47380c503ed021e02a835303fe0aac04340e38296038c0c581c302e509d60ec851707d2194420d88e701c6092a0f2c26b03ca0bf41ce41e584d601fc1318241048a079486e803b24d909ae191926c83cb0b1436141bd863e1dca0ddc51d143d069613582748347068c872402d8b4e00b20c4c6fb2025049e1ee83df0549018e2b285611e8500961728aa704c62cd40128063096a14247a28a5880c7049c1318b3500c62a9c328816b14b21a9c097876f0349049e0318004820b055427586ab07a61b2c3bb87070aba2a12031caa705ca08ac012c12f00c623ac0e98105024e00940b582db04a1009608288eb14b206ec093805f08c20b940128b2b0b1a404c3bb873324ba25d446d81891669049e17288eb020a009459586510c7605ac59a81bb20b21dbc7578a591eaa049a082c8eb05ca0414328863b02d62cd40dd818d14b22cac2c6805f08c2236c093d31f12e9041647581d3024d00960e9839f020a150c6568213004906ee0dd82e4834b0b940d28b2b031a23ac11590d303770f4458e41a585ca3da458e41299e7a196c0d240cb87aa0f4452040b589da0a0a059c2c107a60a545e6408188de1eb47988bb480db28ac036800d138501b6549806d08c2098c55081e51536020454b858d160a3ed454a406d816a2a7454d8081152e098c55081e507de2a4c0598a95065619440de846d00d902ce2c685b107a215543ae833f037501b605a8a9d1536020454b82631542079403690b501aa1d740599329152901b61f7826315422a6c06581c90a8e04a40098a951e76035c03680d481970fbc5ff82f900263cec06a848901960ddc12842f9847601bc0e3837e816b2a6c1318aa1016a3d540f382c780fe193411d806f0722121c5e240b581022a5c0f287810cb602d454a8f6915250aee03f834c810302044e141dd87ba0f445e141b38c9e1782040c081153a06cc24781dc8367020454e800d153613bc28b864d00fe1532040c9c301020772059c1e507a22a4a040c2631542020423684830926035479d81e703920ae2040c4ef03ca020446084eb04c62a842c480b3152a06cc06a850d15260f4482d878c857308ec44441b389de02cc54a81e50b12098c55090b508c22c1454940b38ca23f62040c9c3073e11b415d8263154207942c485b10fee1fe415c92ed01aa004c2418a9b09ba48fc0408b7702ea25a40d980b30806213a15dc263154208e498f81e685734bb41cf82f9002503b628f82c71ece03b2056c3b70b260f9c2f58c09015a125c18a4085810a0ae40194025a4422b3448392fb057600921cec65108450e6600689d4857b0af405c8044871f09640ef82708217416497b8b288013002408540e78012039a033c00900cd01de004807684170024105438b8012136a1c3c0090bc50e160048a648707002424e437d80121302058c00901610de60048ac0831700240c5437180122f921b4c0090f1103ce00480f286c700241eb43618012188a1aec00917390d6e0048b0086af00247fe435580123eca1a2c0090ca50c760048b8c8637002454043118012296a17bc00913090bd6004893885d7002449042e780122c52172c00916650b8e0048ad885bf00245b942dd80122aa216bc00913a50b3e0048b588553002455a42a580122c7a151c00914410a860048a6e85370024504429980122dea14bc009151d0a4e0048a8a852300245d04281801226ba13fc009166d09f60048adc84f700245cc427980122cba138c009150d099e0048b1884cb00245cf42618012249212cc00915a9095e0048b5c84a700245aa422f801226fa113c0091451085e00489f0840f00244fe41f58012229a0f8c009143507b600489e483cb002454f41e38012223a0edc00911d9072e00488ce82f7002428141418282087a086c4d51e4d02a64588009015222e40868103116622f41e988f11159043608680a9117104364588009020622cc195865104c622fc45e841f07ca22bc2cb87711175040e13188b1001222fc1ee88bd07a2040c4578009068e22f41f7809d116e3e343c08f290cb622b482c803b02e1040e00488bf117a0f7c45883d10b2e413c08188bb0b1a22e40b884b701a622b2081c00907be16bc45e83d10b2e413c1a0900b11761634376851702e2224c224914b0206) (ReplayFast.packedGroup 6 0x2401c84b50b1200d4014803b16620d0402582c900be00dc48f842504560bec3ba80a31511012e0148341006a002437a8b12807700e425a801514ae00e400484b5002a00ec2c480290ece201a01dc0310012017c0ac898d015100e60118030806b23d4018c0350f2e00c201ac031007212d401d8a23068e00a450283dd006a1dbc7578f8d2262011e1f7809c806b00a40048f6920f600d201dc039096a00a4004803b07a231aa01dc03900760e4c00484b50b120d1463580470096013e2e68203005d012e004858900521d8c398865b1ed241ec01b83dd0229011e25a85a521162a2201dc031068e41d201cc03100720d1c1d39074807300c4004803909d2138c01a403994460e9c1a38a05005200241e883dd1ec6143499a913080432b1c010806c8063098c0184037962600845c34031806200a41b7800907a200dc5988039162600845c38f690ede3d843f840398052002480687a50b1a288c5c3818d197500de018802906de00241e88037209e00e47948a571d6e2a9201cc029001200c41e88037209e0dbc230802102161dbc7b08f38806f00c41b780090b0e155c2c4858d096a00dc01a8215005200240f4803902260924118908080730854779857b03d231147d0823d04ba19fc1a940378aae00a400483d10ab6402c3b78b631e52148c7c6913111b2155c3098511046200242c484b5042a092401b8469002500de0048589096a08542c681bf006e3adc563823d05d100de0048a370456040a018c02900122c840188341006e2be41e9826316ea0f842d7905d1f6e12d438c87790f0e180c82c86171f1a2d845b4827508be01e411a8abc806f098c5ba800900422d842c68abd14d6017c5c489028053098c405803914c200240148f7b16ae2ac40ef822b13f223dc10a8c451de626042bd85e5157e09a2014cab100523dec5ab803700462cea014ca6117ce08cc014403794c2077c01c8b1b0b6e4b1c01b40398f2e202c1d3834720ea27e201bc0091fda2d8c5a1802115dd00d64f08021141d00c600484e3026a00845b0402f84a2001c125402993023b6c5ab402180423b2c7968149058600ec02f901d0676147479b857d05c1008676580fd008e0cea004c029047e002425a8021074e0d1c83a82a2805300a425a802123ae0022014ced904ca0dc401083a7004200a416f83ef07ed00a6010931d05450086010827080470edc084402184c6099413c8259046a0e3c10282528017002c0188021000e008c1f78c610306012a011c0070046074c0e4807f017a031491882f10051008e31d8fda801701fc01182fd006a002c63280c1017a0c02007c22706fa0b5a005c07f03ae00840118037043e00d40e981d9000e002c007868700c2074c005807f03ae00840118035000e00bc0e488850d5e30fc61e840717bd00de011800703ae01fc010802f03a6072405489c1136208bc4c68926806b001c16a9190805f18ec10f824a8053002c1fe802f025e0d740b680770472079a011c1d303b2001c030911923fa0c94001402183a6075c01082470a7e1514014402183b2001c125814b00420b54159835280430764003824b0296074c01080f517a9008600381d303b2092c0a5836b17a900460da822902aa078a003c0bf000e05e411d8011000e0a9412282410226008401c8037229202540118c07009d008e038802303f2218434786790f4e33a2011c0350dfa34ec6ad812d00a2356c27780231aa211147af4037800e044c0108039048a0044152803718f22f6c038804f21ba04f469d812d1faa356c028c4071ac1008608980cd220200841918bab001500de003811300220a941228039006e485c02791f90ade4b2201bc6fd033e00dc4308cc518dd013e90b807c8073090412e4011848a001c1208d31002208ec1228007054a09040898cd9014e0224896813b025a37646bf8483027900860418145207e013a008ceff1101001e05282a5048a00140038011047e090411881ad004207d44548893007216c40b6812f00fe228c28484dd217a25a43c2846d0d5a08ec43d8f1d021e044421c88a08043008411f8227045e16c40418011046208ec16b82f5258a0df43c2807f0d5a28b415188c706621d242ca814d03e207949374021848a001400380111ba60e2c1228005047e00441ae80770b6208ac0038d6f02d22fb4118823b03ce3af41e180c71bad001e1528245011a029406e8133015e004411f81ad01a21a443608209041e001c2d5800504620d740b68051112a0b5c99481690b12062c30e838a800f02bc0688693026600847c19109000e00d454c80c9199901461ae816d112a273c0b4805081bb030c03882a5048a00440cf8bad0476037464780bf18f215c463740dd85b204fc34385370661029612081e8811b09140468ddd054a00440028241017e34d40fc81e900ed02360cb824105fe043c0468011048a001411f8231035a0d7403b85b1014a01fc097816d03ce144495581531e05029609f8330811b09140088005047e090404680a5027e065c3eb816d025e01fc19840a5848a0a9446a808d00220a941228005047e09040f48ce102da14a2046c2a5048a02bc0028ce1045a46f4369405188f625a201cc0051ade08b4369869b246e435c06e930d1afd004606180bf054a004405781d303a206fc0e68165048a0904155808d0d1e034401c8071033e)))) (q (q (q (ReplayFast.packedGroup 6 0x6940e44035806a01120c8c00b049106163b78eb31de105d60b182630d85058e0ac822502c601cc0ba8185136e272411a8191247e017c0d74191a17a1e047628f3d046a077c2ad805f13ea06bc4074185936e05d444e80730a123d144e4417584c6282a0b1c2251401056614d826306f208940b54149a0fe3fb20a3c4e909d6050e021805f0151050609580d8827f245c162413d814a029c0a541258bda0c0a090c05f0085047610b88990456271206dd053008502b61378ecb1e5a09cc0a4811d02c5024e1fa804304ae03cc0cd406d84c600341134043808601b4131826680db098c056806d0086024c0ef8a4e8127010c4f38093162e162406d800b149e03cc090818d03ee2382090c04315ea16ac2c48b0718a2416419f83410eea1184398812112de3e8410190270b961734586846d0726458c18a83528243010c3d1804716190466005823b036a057409081ee81b7036c088c095027d036e47a80ad80860672048c0f100cd01ce06481d480cf002c0648197021e07d40e980330399010e03389d900ce01b408c80db002a04bc02183d907c20f7423089db075a07c41f8841b0a12026c1968f45015a225a021c06d01b6019c00a812f0046036c0368eb70f02196c08c80671cf2276c0d78f6913ba046411a8eb70f02086444b89db002a04bc3e387c9263e24ac021846100e606ec4ef40739d6e1e0c35c87850e76005411a85b11e7604440a1820103223ac40fe829d012201cc09b823f0901010e1f785bd068e010c53689de81b7019c4d940cba63e0852033c2250232036c0928a4300da184452585890196160c115898d05f6019c49e87750e6208ec7d0910f1112080c0e3869708c1032e00680db1496169408c8125148601b40a087630ec2196c75792c5127a04f406c80cb20b1050608c80db149616242d281251486050423685c9072606341a980d904be032c3634141a63e046406d839f01b2138c52585890b4a0494521806d127a08dc1a18184824b036c0368119001a002c04a8251000a079c115820900fe02a402d803081b7003406d800b012a094412681e70519036e0368015046a0464112816b024a036c11588dd031a2c0c2c684e30c3a0612092c22504d5013e2d28397081e1e0c398804e823318441c3822503d9040e05e810303f5043675786a71eaa004a07ac6131f1a16c418d401b80360cda075c847168103a60058082815f0a1c8cc40a380fa17fa042c0f50452056203bc07d0c01019e073800a807301f42fe402d847603aa00cc263053d001e051800d0476028c13180070486080c118800500320c9c1968321083a00cc1c991db0172087c0a08af7005a01b400983990a1600e4231858905ad00e601282e3156603a43b3402d828e098c101830b00ee18bc888922100ce0d6c09780390059019e23391b103721602016c1250b9a1da43b0873b0e7a3abc016810d00ce268a03bc16d0329019e4e0812f087a287200cc2430462028c0028263061602142c28f75015e00648ed85bf1e5a017c270819506ba05d40b688cc80330014003801904c6000c161823b04c608c401e838905de0a2c00e8119032a0d7403b838b031616ac8408066810b098c04283f10005028e12180a3014a027406480a704c6052c01980050d8615ac8ed81d3025e0d741c5816d07ba01b41e78ea880cf06541c181b100cd08fe1ef918d0f061ae43c2873b0b623cec08881430a5608041b2890c845f193c3b8422d84be16ca114c2ed00fd08960068092841f1cf4107421583ee02a2107c61f029d042e005817a81af0254085400981ae0022005c00b0011082e8fd800881f303e40044209873a002203dc07b00110816163800883f73f5c004412b82560022073c52701cd07e63d08008806b00d400441f586ea00220f9c2f3001103a629380e883e3108400441ef9ede00220f3c2db0011024e049800883cb08940044121824200220f1c2a7001107664ad800883af2bb400441d5857600220dbc1b70011074e81e80088343068400441d198e600220e6ccad001107262278008838b182c00441c197fe00220dfc1c5001106d60e08008833f310c0044197a4c600220c1c9cd001105ee600800882f31bbc0044169a60600220b3c1ef00110586431800882b70a240044159958a00220a7cf3f001105361998008828b4adc004413fa652002209ecb3f001104ee2548008826b056c0044133a4f60022096c9070011048e9668008823f499400441158a4e4472089cf950011043e0ea800882173f9400441099fee0022083cff10011040e247800881eb121c00440f18c9a002206ec5430011034629e8008819b146400440c98a2e0022062c5130011030627a8008817b13bc00440af8a4e0cf2053c32f00110296194800881470c8c004409d8656002204ac65100110236293817a8113154400440838a9e002203fc553001101f62c4812e80f3162417a407187a2181a034ca4314ba0f4c15040518abe041a025c59d062d00ee0d7828e80731624105403787ce059a01ac05500d100c60a782bc80530b0428886190f023cf41e285650ac20582010c3d31001007e2c9811e801300c400483e707461c7400f4009801200e425a8589006200d401485ed006e2b5c55284d107d20d041f0876700da00841908159084a106c28883930d8a1e0c38087311f5e28dc0f9836c806f) (ReplayFast.packedGroup 6 0x5c01080b1003a006c28286f30022010c26f830d05a1004600b8021003a006c1ee8abb0f023b14006805f05ae0d540084021803a006c1ee83d117a500760118018802f015c00b804d00a64c7c11d8019001a164c04580ec802f006402b805300aa008493a801b07ba4c7c00b80d309c1005e00e82b9035a3a4c037823b002e0c2c4368ee71e0a0d3c92140578042007493a806f00ae016418f886d055e000a02bc23b0032018c02b82871111018e010805d003200cc7d0401d80de149411d801c8043142400c8043004200dc0e3801b07ba4bac25b8b8f01e9008602182c1263e0d8c284804f00360f741e784b72066008416e815503b5013e037823b0032193c1f4841d077e14e2010c2c10bde0f741e780632066126c188823505b90066006800f004206542c4800d04d2045c00c8b470f2204840b64019804200341208269009e06542c480cb0ede3acc3bb873b022e008400c8269001a013c11d81950b124c7c1f49275099a08a402186f501663bc419f80cd061e031208bc02101bf00340d2404f804200340dd8021001a085408b84dd0032008400681a5048206542c48233009e052406f833902da075402f83410dea010a08bc02104d1039e0068148809f3e8c0ca4021832a013c3b78eaf0882039c2368473022e4b54010814300260054097893e828708dc7aa864101a904be239846d119a42d400a860f128d008608b8195009e1dbc75784410462142400c8589263e49d4021802102a249b43154117801a0654027876f1d5e11042c48117025e28bc0658c54825f0654027876f1d5e110411a89c681cf0654027876f1d5e4b5c1ec87750e621ddc39e85a50a1200642c484dd2531013e0ca8b47009e08ac00a858901ce1e440a140e7832a013c00a800d1369013e0ca85d7009e010c1e9800d138d013e027819500be2d1c2d2801909ba0fa41909275001a106c009838b07261c7480f811d07c2005c7e385f6809f065402f8b4700320c2c1f4841b072600341c5871d203e04741f08fc7139500660ca858900360064097802f0406013c11d824d035a06fc5e580e70726000a0dfc50909ba1da43b187610e7a196c75785310bae0fe496b404f832a0064097802f040606fc00d8589009e1424001839308c6003412941bf825e006400d8195005e039c3b08eaf08824b5c11883d90e52093416a856a81cf039c09781950b121f6c0ca847908da006c09785890b4a0774466801504560364054839f136906c608981b1037504be00680e70452003400c802f0406006c0ca858900be099c02183d5202204bc3ba87310d2e07541a38046825f04bc1b98148836f06dc0f240f9837e03e2131c00b044a03c403f91db0c19024e131809284d3098c1cc40e784c6039a007c263001d05b6131816c8357098c0d5426784c609b2132c26310a90986131838484bb098c1c140b184c602c212dc263193d000e131800284b3098c5cb425784c6252a079c26301e5094e131892c8497098c321424584c623ca120c26316fd08fe13186ae8453098c1ae422784c60d5a10cc26311a1085e131831c842b098c4e0420184c62a320fec263129d07c61318a8283df098c4d141ed84c625e20eac26313e5073613189ac838b098c5c541c384c62b6a0dec26316b506ee131893a8373098c51e41b584c62ada0d2c26313fd067613189868337098c5a8419784c6299a0c5c263052d061e1318290830b098c140417b84c609fa0bac26304f905ae131827a82c7098c130415984c6095a0a6c263044d05261318a1c824b098c4ea411384c622a207ec263124503de131889081d7098c47e40cd84c623ba062c2631231023e1318ac8810f098c4cd406984c62d2201dc2631429006e00d8225010d006e13180f702b21634034800b0076006c21a816b010e2b0c518808f0026033411d8fa1040603143ba873117961f6c1c9846d06a604f40bd88b5062a071412d890e818b002c3c88043029a038a047c58d00163d543c287810e76196c92a879101aa010c0628124810f006c4e44069803600344e4401b803600ee075816b044a27d200dc08700be098c01d8a0b0086098c04380ff0036003401d8069164e0d1c07b82990b1a027c08c899102ae0cd413180f70532138c2f4804716dd01a6131808701ee00ec14c858d00d2077c1ab84250b6e0d047d7877500be1e44021408784c600ec4848263007601a404385ab02d60894505408784c600ec14c822b02aa03dc03481df17a2098c01d808701e60a6411580f70b1a01a40ef8357084a08c40e1808f164e0d040a4408f8a4a01bc00ec3ef0696314c63081bd003a011402c87ec810f098c01d8299045603dc2c68069030a2a1201dc06903be03dc00a823502d60894043858d007603f40c5923d0016041c02183d3175e2eec85788e50d6e044c047890081fb021c01d80f70b1a01a400a816b046a017c02183d3247e019a01dc0f70b1a01a400a816b044a08d40788b89247e227402f803a810f01a400a816b044a0a6a034c2a101fa01a44db800d001603340438043024b05340f580e380ba052a043c00d0016297407b858d0ece29441a38047030d01a6043804301ee29744a18069058214440ab8124810f098c043805f01c5021e131822500be021a07ec26314e103de131816302d62ae40ba819701fa03da075c26301d62aaa0cbc00d0b3a)) (q (ReplayFast.packedGroup 6 0x2e41e08107027a029c0ff812d00c1007e006801f0016067c00d802f04c6029c019401f804600340058107003d00260048207044a0982004c00d0016006c01283ef038200240148027001d00a60a5802e804f003400583ef001207041694025801a00a4005810700860094013801b079e00441ee8ea8804b004400d8225004900a6006800b020e010c00d83cf00220f7406485c5006e05a401780b104ba04f46418029023e076a01bc00d0022169400d800b020e010c1e783dd006e0e5c64181a306820e6c0cc823104ee402c288830b049e1d840e8890f040601e434b403780220b7400a8310804b00941718c83046a0a4a013c00d00360044093800b004e0b3c0338205010a0e2c17b83690551009e006800b020e010c00d8011024e009c64182310499009e0068011004a019c188811d03b605f416b4023801a002c0814019956623e44c68982802f05dc64c4011801a004403980230032009c01b8043001a002c00880bd01ae05ec00d8159001a05ac005801702c6004405e80b5030a0324037823b25c6076201bc00d029e0042013c00d0032061c008814f001a0c2c013809d0035009e0bd83970125008e006801902f6002c0c38011024604ec04a830b00360e5c0eb8092803300340088019003b012c1d4805d03c5006611380270316005c0b18011008613b40118019030a02c400e816b084e143c25e81750e86262a00ec00d0289006600681870022007412f8019028a05aa00ec00d0022167400b81c902c2002c1a983a9036e01ac9114019801a062c2d58011017a0064236801d2045006600c8027802e058c0aa8174803300340218023044e002c008816701e6009c2878018804f005c0b184ed084e062c7a087410dda1cdc16684551fde0c2c13b81cf0309008e1608158803b003400b8163002209cc02184ed04be002c05e80c902ce020c113815901e60c2c16082cd0de619a400cc02d0309005e0a6818d002300340c58217002203040058017003203c40c3858b003a010c272814d20ae03fc01384cf02ba008c2568185040607a426980ef02d611c43969254804f003400580110182053482b8217003a010c00c80f1030e005c0c080ef004e05ac21d82031de615fc09a4027801a016c00580c120ae056c0a58ef30afe025a011c00d0316004400c80f102ea077c0c38017042e05740af818501621aec95d816a803b017c0084019802e0044006802f025a002c06080c900ce07ec08781f509422fc40704017801a00440ac8091001a00440fc801b031605d40ef817b042e061c0d38120802300340b1814d0022085c0c3858b002e062c2d584e700323bcc00e813f058a07a422583930f3203bc77a825f026610fc0b5873308e24a7a00cc1870b16005c00682110426062c2d08175003a04f400c401d8b4241c40014019801a10942d5858b040617cc0ef80190d92139c1c9898b046202c42e687690ec61ccc3ab833f06b220ec12f8075206211b407c40198e623ebc19f885a802f0034005818b030e16ac04a8251049a080c0f381750462082403f839308da173c830898a802308940a6400d802201b401b8011001a006401d801700360f4400e82950eee1aa4013802309ba06c40898153045205ba01dc58d0075005e0068011006e006400b8241003a08a40138023009e054c10a81250076075411f804d0441013e0b880a904320334029804d884a0d0405b40278022003401181ba803300340088125003200dc01383d107a6006c0568042804f003400e8011045200dc0118019009a15640d882150376044c11f850b031e041406d8026809b004426e8023001a090400e8229003218143bb876f0de23acc029804f004e16ec24281b3001a0064242801d003601348ca843880a703dc1258706809f141c213803709ba00640aa86ab01a6010a026c0190b2200dc8fb844d045a010a01bc01101bd00b611d806f07de013406740238046013c011801d002200341148019000a00b42ec8002805b0074008800d0452006c11d802309ba0064016804307aa0c3430187770de200dc0d68bc90966141c166825f0a3e113404681490036010c18680190b760a1c8d881150326046c6168096806f08ec02a8002805b08ec00c806f005a092402e92b5061202bc019402d8046000c11e801880470074008800d0452006400280230a36086c12381c70571008e01b801d0022003411480050032176c01682b10261007600e800d0046004401d81d5003213ec24b803700b6011201bc019043a02ea00ec121003a006c0118081006e014c00c83ef041a009a029c50b00224c7c0f64037803a006c040858d00461374008818908da009c85a800d03a9009e00880e68047009c02c8022804f003401384dd0bfa1dbc7b0801d0036004402f804320360692013c011001a069400c805f0086156c26e8027003608bc1c6830b07b21dfa013c05f0086156c26e83db061a1dfa008c5090022008c01b805700b2014c2d7840f07be2ce43c287830f0e156c006873d0e021974013805f0f9a010c186862722a2195420581390729014e0298011001a27a202cc3d50241015e00680110716014c01b84dd00460fd428488ff13d2226c2d7840f075e03943c281af041e27da02ac2cb0031014e61d8018809b0c240bf4037802200341034023803a006a010c3cf0085005e01b80188023) (ReplayFast.packedGroup 5 0x3c40098589038603f40e682010456011c12c80008027001c01282650086006c1e8834720261ddc009801f0432011c0ab85e90189007e01580190456088c02381f08033011c06a4013804a010c00d90130ede3acc00381fd002603dc1158ef08013001c0ce81a5001a00140788007037a16240cb8025036a03cc1158222800f0d1c0048019003e010c003800d046200bc005802d001a13a400280f100360f5401c876f04ae092c0138047005100be006800b221d00a6006801b20f61dbc7578589000a03c42d684e907aa0f7416080511f1a198c06a8015128d009e62a838b021a28ba003c00d003e010c00c80090016001c1f78027041600bc0148045050a02940c14029801a001407880bb013e0ea404d83b3005100be00680a7034205e2014c21f06a5009e006801b000a03c4005802d04ae41ec3ba87310b120d1c02385ad0462009c1a9905f0491009e00680ef00360014078800b005a095c83d87770de213a41ea825f188e009c12d823901b1009e006825f07de032405e80e90616029c1668035057e027c1d4809b007a0262003c027001a00141a380f1008e128443a8006804f007c00c800904620034880800501ba167453e9070803f0d1c19d800d001208c41a3800501e2002c12480250b0a007c02391b4803f003408540198242003400280f1003201f4004823100160924101801b00b203041a390130eee1dd437887310192011c98f82570fb62f2c236839301d20c2c00f8b6b18aa13140098a2f0f46035200fc00d0c5e040407d859d07020d9c0f94019801a0024118800b0492080c060800501e2006c04f8025221e063482b81190086095c2c4907b0eea1cc45e5839306a60c540f94009801a002c01683470036007c00483dd07a21c4a004c347003e1e0432d80090032010c012805f071500961a381eb007e038a00cc00d000a03c400d907b07aa13a45da8019007206345a2401f801a0014078801b00e23d340238b4d255625fa004c0090046007c086876e803f003400f800501e2006c5b18fed0086009403e807700b2053c1894025801a0014078812b0989008e006800b0059007e00d83dd00e204a43c04009801a002c00f876f1d5e00b4004401f801a051c00280f10036028c5b18fed0282010a004c00d000a03c400d807114c611f44a04005801a002c00f8005014a01fc003c2b706a5001600f8003001a00bc011800b049a00141f78006800b00340178023014e04f4005824d0462041c02180c90012006c1bb81d3000a08a4291838a8047007c306801a803f0034017800b0192007c0cf80b907820d1c011807f0112011c1834023801a002c00f819f005e))) (q (q (ReplayFast.packedGroup 4 0x1c00480230162003c02f8020801f004400d83dd0a0a1c647a48120801300240098043001a0014078800f0029004e006801c801f003400d801107ba0014078800b079e0b0427680130f023cf498c85610aca003a00ac2830021004e006801b0022002c00a4009801a006c008800b0012009402183cf00260056303802d0161004e00682c1003600441ee800501e21e0479e93190ac2159400a82eb0026072a00ac00d00220014078800b09da003e331800e802700340088785000a03c4005801501b20d7c007c02d04b90026006800501e2003a003c00d000200140788260800300341a3800501e2002c00d8007000206f40cb8047005a066c0ce800901d601643d18069031a0692000c007000200340058013031a009402180270eea1cc40609057013e03fc08c8347000a03c40238019039a07bc04380a104aa0e4c2bd8064803300340058013031a0094021802709d2030482b809f01fe046400d83d1068e007c00c4027801a0014078801b1ed241ec0e2401f82ae1ddc3b781ab1d661cd200cc00d000a03c40e181b900321e8c0474013801a0014078801b068e01f4023931f00be010c80987770376049427481570bd20522000c0070002044c092800d04820014078807d03ed0006006800b005a003401280430582001c1328347000a) (ReplayFast.packedGroup 2 0x3e00680050012090c0f48ef303c215fc0f5800f01a2005c09a400f800a090c0638ef303c20034064804901860c12004c009001a002c124800d04261684000800501e2002c00181a9008200c47b582b5107606840b9807b00c100260068001000a03c4004800d032100262df8002800f0914000c01b0002)) (q (ReplayFast.packedGroup 1 0x3400280f10002002400181a90486010c03081650022001c0054011801a001407880110035002e006800b1c4e38f46e7813706a1004602c83cf04c1) (ReplayFast.packedGroup 0 0x800d0221000600480c7001a003c00280090486030c05f80ab0212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26752 : (runProg 6 (evenMask 217) (s26752,get4 s26752 0) p26752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h79 h91 h94 h96 h103 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u77 := (R (R (R (R u78 (R Z701 u74 74) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z704 u74 74) 78) u80 80) u94 94) u110 110)
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u69 := (R u77 (R u70 (R u65 Z206 65) 70) 77)
  have u6 := (R u70 Z228 70)
  have u13 := (R u77 Z599 77)
  have u73 := (R u79 (R u78 (R u77 Z626 77) 78) 79)
  have u93 := (R u79 (R u78 (R u77 Z628 77) 78) 79)
  have u109 := (R u79 (R u78 (R u77 Z629 77) 78) 79)
  have good : Claims4 f s26752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4393 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1367,(R Z5397 u26 26),Z1367,Z1367⟩,⟨Z2463,Z6426,Z2463,Z2463⟩,⟨(R Z3181 u64 64),Z7616,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z5061,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1791 u39 39),(R Z5501 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2692,(R (R Z6942 u80 80) u110 110),Z2692,Z2692⟩,⟨Z3420,(R Z7819 u110 110),Z3420,Z3420⟩⟩,⟨⟨Z903,Z5173,Z903,Z903⟩,⟨(R u103 Z2025 103),Z5693,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2789 117),(R (R Z7135 u74 74) u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3719⟩,⟨⟨(R Z1124 u94 94),(R Z5288 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2230,Z5856,Z2230,Z2230⟩,⟨(R u121 Z2942 121),(R Z7428 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4504,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1469,(R Z5413 u26 26),Z1469,Z1469⟩,⟨(R Z2505 u80 80),Z6524,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3245,(R Z7677 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z548 4),(R Z5083 u26 26),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1833 4),(R Z5531 u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,(R Z6998 u94 94),Z2716,Z2716⟩,⟨Z3498,(R Z7844 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R Z967 u91 91),Z5190,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2058 103),Z5798,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7172 u64 64) u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3756⟩,⟨⟨Z1176,Z5305,Z1176,Z1176⟩,⟨(R Z2268 u42 42),Z5872,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7452 u64 64) u80 80) u94 94),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,Z4165⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4640 u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1637 96),(R (R Z5446 u91 91) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2598,Z6630,Z2598,Z2598⟩,⟨Z3302,(R Z7735 u94 94),Z3302,Z3302⟩⟩,⟨⟨(R u79 (R u77 Z744 77) 79),(R Z5103 u93 93),(R u79 (R u77 Z744 77) 79),(R u79 (R u77 Z744 77) 79)⟩,⟨(R u53 Z1879 53),(R Z5570 u93 93),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),(R (R Z7038 u74 74) u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3583⟩,⟨⟨(R u68 Z1004 68),(R (R Z5214 u91 91) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2095 57),(R Z5822 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,(R Z7244 u110 110),Z2901,Z2901⟩,Z3803⟩,⟨⟨Z1212,(R (R Z5326 u26 26) u91 91),Z1212,Z1212⟩,⟨Z2293,(R (R Z6154 u74 74) u110 110),Z2293,Z2293⟩,⟨(R u121 Z3037 121),(R Z7476 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4244⟩⟩,⟨⟨⟨(R u70 (R (R Z277 u66 66) u69 69) 70),Z4693,(R u70 (R (R Z277 u66 66) u69 69) 70),(R u70 (R (R Z277 u66 66) u69 69) 70)⟩,⟨(R Z1734 u42 42),(R (R Z5484 u91 91) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,Z6702,Z2659,Z2659⟩,⟨Z3351,(R Z7781 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z5137,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u70 Z1966 70),Z5673,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u53 Z2757 53),(R (R Z7094 u64 64) u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3641⟩,⟨⟨(R u117 Z1062 117),(R Z5233 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2194,Z5839,Z2194,Z2194⟩,⟨(R u57 Z2921 57),(R (R Z7289 u64 64) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3858⟩,⟨⟨(R u121 Z1270 121),(R Z5359 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2413,(R Z6322 u80 80),Z2413,Z2413⟩,⟨Z3099,(R Z7518 u110 110),Z3099,Z3099⟩,(R Z4312 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4403 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5401 u26 26),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2472,Z6450,Z2472,Z2472⟩,⟨(R Z3206 u94 94),Z7621,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u1 Z389 1),Z5067,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1799,(R Z5505 u91 91),Z1799,Z1799⟩,⟨Z2698,Z6954,Z2698,Z2698⟩,⟨Z3427,(R (R Z7829 u64 64) u110 110),Z3427,Z3427⟩⟩,⟨⟨(R Z913 u66 66),Z5177,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u103 Z2029 103),Z5698,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2808 53),(R Z7143 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3727⟩,⟨⟨Z1137,Z5292,Z1137,Z1137⟩,⟨Z2237,Z5860,Z2237,Z2237⟩,⟨(R u57 Z2947 57),(R (R Z7433 u64 64) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4596,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1473 u13 13),(R Z5417 u26 26),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6541 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3259,(R (R Z7684 u64 64) u110 110),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z557 4),(R Z5087 u26 26),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1838 4),(R Z5557 u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R Z7008 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3531,(R (R Z7850 u64 64) u110 110),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5194 u26 26) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2062 103),Z5803,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2866,(R Z7193 u80 80),Z2866,Z2866⟩,Z3761⟩,⟨⟨Z1180,Z5309,Z1180,Z1180⟩,⟨(R u106 Z2272 106),Z6078,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3002 57),(R Z7458 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4176⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4656,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5450 u91 91),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2607,Z6656,Z2607,Z2607⟩,⟨(R u96 Z3306 96),(R (R Z7753 u64 64) u94 94),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5110 u93 93),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1924,(R Z5576 u93 93),Z1924,Z1924⟩,⟨(R u117 Z2742 117),(R Z7048 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3593⟩,⟨⟨(R u68 Z1012 68),(R Z5218 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5827 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2905,(R (R Z7256 u64 64) u94 94),Z2905,Z2905⟩,Z3823⟩,⟨⟨(R u96 Z1217 96),(R (R Z5333 u26 26) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2319 u13 13),(R Z6164 u74 74),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R Z3073 u64 64),(R Z7480 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4267 u26 26)⟩⟩,⟨⟨⟨(R (R Z306 u15 15) u39 39),Z4704,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1744,(R Z5488 u91 91),Z1744,Z1744⟩,⟨Z2663,(R Z6895 u74 74),Z2663,Z2663⟩,⟨Z3357,Z7785,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),Z5161,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2005 103),Z5678,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2761 53),(R (R Z7106 u64 64) u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3649⟩,⟨⟨Z1094,Z5251,Z1094,Z1094⟩,⟨Z2207,Z5843,Z2207,Z2207⟩,⟨(R u57 Z2928 57),(R Z7406 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3862⟩,⟨⟨(R (R Z1335 u74 74) u94 94),(R (R Z5382 u26 26) u109 109),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z6340 u80 80),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3103,(R Z7557 u110 110),Z3103,Z3103⟩,(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4412 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z1431 96),(R Z5405 u26 26),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2485,Z6486,Z2485,Z2485⟩,⟨Z3211,(R Z7642 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z503,Z5072,Z503,Z503⟩,⟨(R u103 Z1808 103),(R Z5523 u93 93),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2704,Z6976,Z2704,Z2704⟩,⟨Z3471,Z7835,Z3471,Z3471⟩⟩,⟨⟨Z935,Z5181,Z935,Z935⟩,⟨Z2047,Z5703,Z2047,Z2047⟩,⟨(R u53 Z2821 53),(R Z7152 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3733⟩,⟨⟨Z1155,Z5297,Z1155,Z1155⟩,⟨Z2241,Z5864,Z2241,Z2241⟩,⟨(R u121 Z2974 121),(R Z7442 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4127 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4612,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1553,(R (R Z5424 u91 91) u93 93),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6553 u94 94) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3291,(R (R Z7696 u64 64) u94 94),Z3291,Z3291⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5094 u91 91) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1854 68),(R (R Z5562 u93 93) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2727 53),Z7022,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3546⟩,⟨⟨(R u4 Z982 4),(R Z5201 u26 26),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2067,Z5813,Z2067,Z2067⟩,⟨(R Z2883 u64 64),(R (R Z7201 u64 64) u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3778⟩,⟨⟨Z1186,(R (R (R Z5313 u26 26) u91 91) u93 93),Z1186,Z1186⟩,⟨Z2276,(R Z6114 u74 74),Z2276,Z2276⟩,⟨(R u57 Z3012 57),(R (R Z7464 u80 80) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4668,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z5474 u91 91),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨Z2613,Z6666,Z2613,Z2613⟩,⟨(R u96 Z3310 96),(R (R Z7758 u64 64) u94 94),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5114 u93 93),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1948 u6 6),(R Z5580 u93 93),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u117 Z2747 117),(R (R Z7071 u74 74) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3599⟩,⟨⟨Z1023,(R Z5223 u93 93),Z1023,Z1023⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5831 u109 109),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2909,(R Z7271 u64 64),Z2909,Z2909⟩,Z3829⟩,⟨⟨(R u96 Z1222 96),(R (R Z5337 u26 26) u93 93),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2351,Z6210,Z2351,Z2351⟩,⟨Z3084,(R (R Z7484 u80 80) u110 110),Z3084,Z3084⟩,(R Z4288 u26 26)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z4720,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u106 Z1752 106),(R Z5493 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2668,Z6903,Z2668,Z2668⟩,⟨Z3386,(R Z7790 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R Z885 u26 26),(R Z5165 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u103 Z2010 103),(R Z5684 u109 109),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2781 117),(R Z7116 u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3675⟩,⟨⟨(R Z1101 u6 6),Z5279,(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨Z2215,Z5847,Z2215,Z2215⟩,⟨(R u121 Z2932 121),(R Z7411 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3874⟩,⟨⟨(R (R Z1340 u74 74) u94 94),(R Z5388 u26 26),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u79 Z2446 79),Z6350,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7582,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4359 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1436,(R Z5409 u26 26),Z1436,Z1436⟩,⟨(R Z2501 u110 110),Z6506,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R Z3235 u64 64),(R Z7666 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z5079 u26 26),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u4 Z1825 4),(R Z5527 u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2709,(R Z6988 u110 110),Z2709,Z2709⟩,⟨Z3489,(R (R Z7839 u64 64) u110 110),Z3489,Z3489⟩⟩,⟨⟨Z947,Z5186,Z947,Z947⟩,⟨(R Z2054 u39 39),Z5707,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2836 117),(R Z7161 u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3739⟩,⟨⟨Z1161,Z5301,Z1161,Z1161⟩,⟨Z2249,Z5868,Z2249,Z2249⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7448 u80 80) u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,Z4153⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4628 u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1571,(R (R Z5428 u91 91) u93 93),Z1571,Z1571⟩,⟨Z2581,(R (R Z6568 u64 64) u94 94),Z2581,Z2581⟩,⟨(R u96 Z3297 96),(R Z7719 u110 110),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5098 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1862 68),(R Z5566 u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R Z7030 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3575⟩,⟨⟨(R u4 Z989 4),(R Z5206 u26 26),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2073,(R Z5817 u109 109),Z2073,Z2073⟩,⟨Z2896,(R Z7223 u110 110),Z2896,Z2896⟩,Z3787⟩,⟨⟨(R Z1206 u32 32),(R (R Z5321 u26 26) u91 91),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2281 106),(R (R Z6129 u74 74) u94 94),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3026 121),(R Z7472 u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z4684,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u65 Z1689 65),(R Z5478 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R Z6688 u64 64),Z2639,Z2639⟩,⟨Z3325,(R (R Z7763 u94 94) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5132,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u70 Z1954 70),(R Z5584 u93 93),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2753,(R (R (R Z7081 u64 64) u74 74) u80 80),Z2753,Z2753⟩,Z3620⟩,⟨⟨(R u53 Z1041 53),(R Z5229 u93 93),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R Z5835 u109 109),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u57 Z2916 57),Z7281,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3837⟩,⟨⟨(R u96 Z1228 96),(R (R Z5355 u26 26) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2401,Z6226,Z2401,Z2401⟩,⟨Z3095,(R (R Z7488 u64 64) u80 80),Z3095,Z3095⟩,(R Z4300 u26 26)⟩⟩,⟨⟨⟨(R u4 Z352 4),Z4732,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1787 u39 39),(R Z5497 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2677,(R Z6916 u64 64),Z2677,Z2677⟩,⟨Z3413,(R Z7796 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z895,(R Z5169 u109 109),Z895,Z895⟩,⟨(R u103 Z2014 103),Z5689,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2785 117),(R Z7126 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3692⟩,⟨⟨(R u70 Z1114 70),Z5284,(R u70 Z1114 70),(R u70 Z1114 70)⟩,⟨Z2222,Z5851,Z2222,Z2222⟩,⟨(R u121 Z2937 121),(R Z7418 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3878⟩,⟨⟨Z1349,(R (R Z5393 u26 26) u109 109),Z1349,Z1349⟩,⟨Z2456,Z6394,Z2456,Z2456⟩,⟨Z3158,Z7600,Z3158,Z3158⟩,(R Z4375 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4396 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1394,(R Z5398 u26 26),Z1394,Z1394⟩,⟨Z2465,Z6442,Z2465,Z2465⟩,⟨(R Z3182 u64 64),(R Z7617 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u70 (R u68 Z372 68) 70),Z5064,(R u70 (R u68 Z372 68) 70),(R u70 (R u68 Z372 68) 70)⟩,⟨(R u103 Z1792 103),(R Z5502 u91 91),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2693,(R Z6944 u80 80),Z2693,Z2693⟩,⟨Z3422,Z7820,Z3422,Z3422⟩⟩,⟨⟨Z905,Z5174,Z905,Z905⟩,⟨(R u103 Z2026 103),Z5695,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2805,(R (R (R Z7136 u64 64) u74 74) u94 94),Z2805,Z2805⟩,Z3721⟩,⟨⟨Z1129,(R Z5289 u109 109),Z1129,Z1129⟩,⟨Z2233,Z5857,Z2233,Z2233⟩,⟨(R u121 Z2944 121),(R Z7429 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4508,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1470 u13 13),(R Z5414 u26 26),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6526,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3246,(R Z7678 u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z551 4),(R Z5084 u26 26),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1834 4),(R Z5554 u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,(R (R Z7000 u64 64) u94 94),Z2717,Z2717⟩,⟨Z3501,(R (R Z7845 u64 64) u110 110),Z3501,Z3501⟩⟩,⟨⟨(R Z968 u91 91),Z5191,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2059 103),Z5799,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2847 117),(R Z7189 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3758⟩,⟨⟨Z1177,Z5306,Z1177,Z1177⟩,⟨(R u106 Z2269 106),(R Z5914 u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2999,(R Z7455 u80 80),Z2999,Z2999⟩,Z4167⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4644 u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1639 96),(R Z5447 u91 91),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2601,(R Z6638 u110 110),Z2601,Z2601⟩,⟨(R u96 Z3303 96),(R Z7736 u94 94),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u79 (R u77 Z745 77) 79),(R (R Z5107 u93 93) u109 109),(R u79 (R u77 Z745 77) 79),(R u79 (R u77 Z745 77) 79)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5571 u93 93),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2739 117),(R Z7041 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3586⟩,⟨⟨(R u68 Z1006 68),(R Z5215 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2100 57),(R Z5824 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2902,(R Z7247 u64 64),Z2902,Z2902⟩,Z3806⟩,⟨⟨(R u96 Z1213 96),(R (R Z5328 u26 26) u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2297,(R Z6158 u74 74),Z2297,Z2297⟩,⟨(R u121 Z3039 121),(R Z7477 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4248⟩⟩,⟨⟨⟨Z281,Z4699,Z281,Z281⟩,⟨Z1735,(R (R Z5485 u91 91) u109 109),Z1735,Z1735⟩,⟨Z2660,Z6704,Z2660,Z2660⟩,⟨Z3352,Z7782,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),(R Z5157 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u70 Z1969 70),Z5674,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u53 Z2758 53),(R Z7101 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3642⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R Z5234 u93 93),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z2196,Z5840,Z2196,Z2196⟩,⟨(R u57 Z2922 57),(R Z7291 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3859⟩,⟨⟨(R (R (R Z1282 u73 73) u91 91) u93 93),(R Z5360 u26 26),(R (R (R Z1282 u73 73) u91 91) u93 93),(R (R (R Z1282 u73 73) u91 91) u93 93)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6326 u80 80),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3100,(R (R Z7530 u64 64) u94 94),Z3100,Z3100⟩,(R Z4324 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4404 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1418 u26 26),(R Z5402 u26 26),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2475 u64 64),(R Z6453 u94 94),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7626 u64 64),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5069,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u103 Z1802 103),(R Z5506 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2699,(R Z6958 u64 64),Z2699,Z2699⟩,⟨Z3428,(R Z7831 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R Z914 u66 66),Z5178,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z2030,Z5699,Z2030,Z2030⟩,⟨(R u53 Z2810 53),(R (R Z7144 u64 64) u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3729⟩,⟨⟨Z1138,Z5294,Z1138,Z1138⟩,⟨Z2238,Z5861,Z2238,Z2238⟩,⟨(R u57 Z2948 57),(R Z7435 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4597,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1509,(R (R Z5419 u91 91) u93 93),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6545 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3260,(R Z7686 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5088 u91 91) u93 93),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1848 68),(R (R Z5559 u93 93) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z7015 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3534,(R (R Z7851 u64 64) u110 110),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z976 4),(R Z5196 u26 26),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2064 103),Z5804,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2878,(R Z7196 u80 80),Z2878,Z2878⟩,Z3762⟩,⟨⟨Z1181,Z5310,Z1181,Z1181⟩,⟨Z2273,(R Z6098 u64 64),Z2273,Z2273⟩,⟨(R u57 Z3003 57),(R Z7459 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4181⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4660,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z5451 u91 91),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨Z2608,(R Z6658 u110 110),Z2608,Z2608⟩,⟨Z3307,(R Z7754 u94 94),Z3307,Z3307⟩⟩,⟨⟨(R u79 Z749 79),(R Z5111 u93 93),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1935,(R Z5577 u93 93),Z1935,Z1935⟩,⟨(R u117 Z2743 117),(R Z7051 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3594⟩,⟨⟨(R u68 Z1013 68),(R Z5219 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2123 121),(R Z5828 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2906,Z7259,Z2906,Z2906⟩,Z3826⟩,⟨⟨Z1218,(R (R Z5334 u26 26) u93 93),Z1218,Z1218⟩,⟨(R Z2320 u13 13),(R (R Z6166 u64 64) u74 74),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R Z3074 u64 64),(R Z7481 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4268 u26 26)⟩⟩,⟨⟨⟨(R u79 Z315 79),Z4708,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u106 Z1746 106),(R Z5490 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2665,(R (R Z6897 u74 74) u110 110),Z2665,Z2665⟩,⟨Z3359,(R Z7786 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z854 65),Z5162,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z2007 103),Z5679,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2762 53),(R (R Z7108 u74 74) u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3651⟩,⟨⟨Z1098,Z5252,Z1098,Z1098⟩,⟨Z2210,Z5844,Z2210,Z2210⟩,⟨(R u57 Z2929 57),(R (R Z7407 u80 80) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3866⟩,⟨⟨(R (R Z1337 u74 74) u94 94),(R Z5383 u26 26),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u79 Z2437 79),(R Z6344 u80 80),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3104,(R Z7562 u110 110),Z3104,Z3104⟩,(R Z4349 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4416 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z1432 96),(R Z5406 u26 26),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2486,(R Z6490 u64 64),Z2486,Z2486⟩,⟨(R Z3232 u64 64),(R (R Z7651 u64 64) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z5073 u26 26) u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1815,(R (R Z5524 u93 93) u109 109),Z1815,Z1815⟩,⟨Z2705,(R Z6978 u110 110),Z2705,Z2705⟩,⟨Z3472,(R Z7836 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z938,Z5182,Z938,Z938⟩,⟨Z2050,Z5704,Z2050,Z2050⟩,⟨(R u117 Z2833 117),(R Z7156 u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3735⟩,⟨⟨Z1156,Z5298,Z1156,Z1156⟩,⟨Z2242,Z5865,Z2242,Z2242⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7443 u64 64) u80 80),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4128 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4616,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1564,(R (R Z5425 u91 91) u93 93),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6557 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3292,Z7699,Z3292,Z3292⟩⟩,⟨⟨(R u4 Z566 4),(R Z5095 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1857 68),(R (R Z5563 u93 93) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z7023 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3548⟩,⟨⟨(R u4 Z984 4),(R Z5202 u26 26),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2068,Z5814,Z2068,Z2068⟩,⟨Z2891,(R Z7211 u110 110),Z2891,Z2891⟩,Z3780⟩,⟨⟨Z1189,(R (R Z5315 u26 26) u91 91),Z1189,Z1189⟩,⟨Z2278,(R Z6118 u74 74),Z2278,Z2278⟩,⟨(R u57 Z3013 57),(R Z7466 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4672,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1659,(R Z5475 u91 91),Z1659,Z1659⟩,⟨Z2623,(R Z6670 u64 64),Z2623,Z2623⟩,⟨Z3311,(R (R Z7759 u94 94) u110 110),Z3311,Z3311⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5129,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1949 u6 6),(R Z5581 u93 93),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u117 Z2749 117),(R (R Z7076 u74 74) u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3601⟩,⟨⟨(R u53 Z1027 53),(R Z5226 u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R Z5832 u109 109),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z2910,Z7272,Z2910,Z2910⟩,Z3830⟩,⟨⟨(R u96 Z1223 96),(R (R Z5338 u26 26) u93 93),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2356,Z6212,Z2356,Z2356⟩,⟨Z3085,(R (R (R Z7485 u64 64) u80 80) u110 110),Z3085,Z3085⟩,(R Z4289 u26 26)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z4724,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u106 Z1755 106),(R Z5494 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2671,Z6904,Z2671,Z2671⟩,⟨Z3388,(R Z7791 u110 110),Z3388,Z3388⟩⟩,⟨⟨Z887,(R Z5166 u109 109),Z887,Z887⟩,⟨(R u103 Z2011 103),(R Z5685 u109 109),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2782 117),(R (R Z7117 u64 64) u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3677⟩,⟨⟨Z1103,Z5280,Z1103,Z1103⟩,⟨Z2216,Z5848,Z2216,Z2216⟩,⟨(R u121 Z2933 121),(R Z7412 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3875⟩,⟨⟨Z1344,(R Z5389 u26 26),Z1344,Z1344⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z6361 u94 94),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7584 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4493,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1438 96),(R Z5410 u26 26),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6510,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3237,(R Z7672 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z5080 u26 26) u109 109),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u4 Z1827 4),(R Z5528 u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2713,(R Z6991 u64 64),Z2713,Z2713⟩,⟨Z3491,(R Z7841 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z956,Z5187,Z956,Z956⟩,⟨(R Z2055 u39 39),(R Z5792 u109 109),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2843 117),(R (R Z7162 u64 64) u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3741⟩,⟨⟨Z1162,Z5302,Z1162,Z1162⟩,⟨Z2261,Z5869,Z2261,Z2261⟩,⟨(R u121 Z2979 121),(R (R (R Z7449 u80 80) u94 94) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4156⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4629 u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5429 u91 91) u93 93),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2582,Z6578,Z2582,Z2582⟩,⟨(R u96 Z3299 96),(R Z7723 u110 110),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z5099 u91 91),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨(R u68 Z1863 68),(R Z5567 u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),(R Z7032 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3577⟩,⟨⟨(R u4 Z990 4),(R Z5207 u26 26),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2076,(R Z5819 u109 109),Z2076,Z2076⟩,⟨Z2897,(R Z7226 u64 64),Z2897,Z2897⟩,Z3789⟩,⟨⟨(R Z1207 u32 32),(R (R Z5323 u26 26) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2282 106),(R Z6142 u74 74),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3027 121),(R (R Z7473 u64 64) u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u78 (R u70 Z268 70) 78),Z4685,(R u78 (R u70 Z268 70) 78),(R u78 (R u70 Z268 70) 78)⟩,⟨(R u65 Z1692 65),(R Z5479 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z6690 u110 110),Z2646,Z2646⟩,⟨Z3331,(R (R (R Z7765 u64 64) u94 94) u110 110),Z3331,Z3331⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5134,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u70 Z1957 70),(R Z5585 u93 93),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u53 Z2754 53),(R Z7089 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3633⟩,⟨⟨(R u53 Z1043 53),(R Z5230 u93 93),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z5836 u109 109),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u57 Z2917 57),(R Z7282 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3840⟩,⟨⟨Z1231,(R Z5356 u26 26),Z1231,Z1231⟩,⟨Z2402,(R Z6232 u64 64),Z2402,Z2402⟩,⟨Z3096,(R Z7497 u110 110),Z3096,Z3096⟩,(R Z4303 u26 26)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z5057 u26 26),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1788 u39 39),(R Z5498 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2683,(R Z6934 u80 80),Z2683,Z2683⟩,⟨Z3415,(R Z7812 u110 110),Z3415,Z3415⟩⟩,⟨⟨Z897,(R Z5170 u109 109),Z897,Z897⟩,⟨(R u103 Z2020 103),Z5690,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2786 117),(R (R Z7127 u64 64) u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3696⟩,⟨⟨Z1115,(R Z5285 u109 109),Z1115,Z1115⟩,⟨Z2223,Z5852,Z2223,Z2223⟩,⟨(R u121 Z2938 121),(R (R Z7419 u80 80) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3879⟩,⟨⟨Z1358,(R (R Z5394 u26 26) u109 109),Z1358,Z1358⟩,⟨Z2458,Z6402,Z2458,Z2458⟩,⟨Z3175,(R Z7601 u110 110),Z3175,Z3175⟩,(R Z4376 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4400 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1403,(R Z5399 u26 26),Z1403,Z1403⟩,⟨Z2467,(R Z6446 u64 64),Z2467,Z2467⟩,⟨Z3183,Z7618,Z3183,Z3183⟩⟩,⟨⟨(R u70 (R u68 Z373 68) 70),(R Z5065 u109 109),(R u70 (R u68 Z373 68) 70),(R u70 (R u68 Z373 68) 70)⟩,⟨(R u103 Z1796 103),(R Z5503 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2694,(R (R Z6945 u64 64) u80 80),Z2694,Z2694⟩,⟨Z3424,(R Z7822 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z908,Z5175,Z908,Z908⟩,⟨(R u103 Z2027 103),Z5696,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2806,(R Z7139 u74 74),Z2806,Z2806⟩,Z3725⟩,⟨⟨Z1134,(R Z5290 u109 109),Z1134,Z1134⟩,⟨Z2235,Z5858,Z2235,Z2235⟩,⟨(R u121 Z2945 121),(R (R Z7430 u80 80) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4512,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1471 u13 13),(R Z5415 u26 26),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6533 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3247,(R Z7681 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z554 4),(R Z5085 u26 26),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1836 4),(R Z5555 u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2718,Z7003,Z2718,Z2718⟩,⟨Z3503,(R Z7847 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R Z969 u91 91),Z5192,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2060 103),Z5800,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7190 u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3759⟩,⟨⟨Z1178,Z5307,Z1178,Z1178⟩,⟨(R u106 Z2270 106),(R Z6042 u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3000 57),(R Z7456 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4168⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4648 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1641 96),(R Z5448 u91 91),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2602,Z6646,Z2602,Z2602⟩,⟨Z3304,(R (R Z7740 u64 64) u94 94),Z3304,Z3304⟩⟩,⟨⟨(R u79 (R u77 Z746 77) 79),(R Z5108 u93 93),(R u79 (R u77 Z746 77) 79),(R u79 (R u77 Z746 77) 79)⟩,⟨(R u117 Z1903 117),(R Z5572 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),(R Z7042 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3589⟩,⟨⟨(R u68 Z1008 68),(R Z5216 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2102 57),(R Z5825 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2903,(R Z7248 u94 94),Z2903,Z2903⟩,Z3808⟩,⟨⟨Z1215,(R (R Z5331 u26 26) u93 93),Z1215,Z1215⟩,⟨Z2316,(R Z6160 u74 74),Z2316,Z2316⟩,⟨Z3052,(R (R Z7478 u64 64) u80 80),Z3052,Z3052⟩,Z4252⟩⟩,⟨⟨⟨(R (R Z303 u15 15) u39 39),Z4700,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R Z1736 u42 42),(R (R Z5486 u91 91) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,(R Z6708 u64 64),Z2661,Z2661⟩,⟨Z3353,(R Z7783 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),Z5158,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1971 u110 110),Z5676,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2759 53),(R (R Z7103 u74 74) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3644⟩,⟨⟨Z1076,Z5249,Z1076,Z1076⟩,⟨Z2198,Z5841,Z2198,Z2198⟩,⟨(R u57 Z2926 57),(R Z7399 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3860⟩,⟨⟨Z1316,(R Z5361 u26 26),Z1316,Z1316⟩,⟨(R u103 Z2432 103),(R Z6328 u80 80),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3101,Z7552,Z3101,Z3101⟩,(R Z4336 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4408 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1419 u32 32),(R Z5403 u26 26),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2477 u64 64),Z6466,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z7629 u64 64) u110 110),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z5070,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u103 Z1803 103),(R Z5507 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2700,(R Z6967 u110 110),Z2700,Z2700⟩,⟨Z3469,(R Z7833 u110 110),Z3469,Z3469⟩⟩,⟨⟨(R Z916 u66 66),Z5179,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z2044,Z5701,Z2044,Z2044⟩,⟨(R u53 Z2817 53),(R Z7150 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3730⟩,⟨⟨Z1146,Z5295,Z1146,Z1146⟩,⟨Z2239,Z5862,Z2239,Z2239⟩,⟨(R u57 Z2951 57),(R Z7438 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4604,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R Z5422 u91 91) u93 93),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6548 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3261,(R Z7687 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u4 Z561 4),(R Z5090 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1851 68),(R (R Z5560 u93 93) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),(R Z7018 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3540⟩,⟨⟨(R u4 Z978 4),(R Z5199 u26 26),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2065 103),Z5811,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2880 u64 64),(R (R Z7198 u80 80) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3763⟩,⟨⟨Z1182,Z5311,Z1182,Z1182⟩,⟨Z2274,(R Z6100 u64 64),Z2274,Z2274⟩,⟨(R u57 Z3010 57),(R (R Z7460 u64 64) u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4183⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4664,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z5452 u91 91),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2610,Z6662,Z2610,Z2610⟩,⟨(R u96 Z3308 96),(R (R Z7755 u94 94) u110 110),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5112 u93 93),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1945,(R Z5578 u93 93),Z1945,Z1945⟩,⟨(R u117 Z2744 117),(R (R Z7052 u64 64) u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3595⟩,⟨⟨(R u68 Z1015 68),(R Z5220 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2164 106),(R Z5829 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2907,(R Z7261 u110 110),Z2907,Z2907⟩,Z3827⟩,⟨⟨(R u96 Z1219 96),(R (R Z5335 u26 26) u93 93),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2321 u13 13),Z6186,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R Z3075 u64 64),(R (R Z7482 u64 64) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4281 u26 26) u109 109)⟩⟩,⟨⟨⟨(R u103 (R u79 Z316 79) 103),Z4712,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u106 Z1749 106),(R Z5491 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2666,(R Z6899 u74 74),Z2666,Z2666⟩,⟨Z3382,(R Z7787 u110 110),Z3382,Z3382⟩⟩,⟨⟨Z859,Z5163,Z859,Z859⟩,⟨(R u103 Z2008 103),(R Z5681 u109 109),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2763 53),(R Z7112 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3671⟩,⟨⟨(R Z1099 u6 6),Z5256,(R Z1099 u6 6),(R Z1099 u6 6)⟩,⟨Z2212,Z5845,Z2212,Z2212⟩,⟨(R u121 Z2930 121),(R Z7409 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3868⟩,⟨⟨(R Z1338 u74 74),(R Z5386 u26 26),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u103 Z2444 103),(R (R Z6345 u64 64) u80 80),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7574 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4420 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1433 96),(R Z5407 u26 26),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2488,(R Z6492 u64 64),Z2488,Z2488⟩,⟨(R Z3233 u64 64),(R Z7656 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z5074 u26 26) u93 93),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1818,(R Z5525 u93 93),Z1818,Z1818⟩,⟨Z2706,(R Z6981 u64 64),Z2706,Z2706⟩,⟨Z3473,(R Z7837 u110 110),Z3473,Z3473⟩⟩,⟨⟨Z940,Z5183,Z940,Z940⟩,⟨(R Z2051 u39 39),Z5705,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2834 117),(R (R Z7159 u74 74) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3737⟩,⟨⟨Z1158,Z5299,Z1158,Z1158⟩,⟨Z2247,Z5866,Z2247,Z2247⟩,⟨(R u121 Z2976 121),(R (R Z7444 u80 80) u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4141⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4620,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1566,(R (R Z5426 u91 91) u93 93),Z1566,Z1566⟩,⟨Z2560,(R Z6561 u94 94),Z2560,Z2560⟩,⟨(R u96 Z3294 96),(R Z7701 u110 110),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5096 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1859 68),(R (R Z5564 u93 93) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z7026 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3550⟩,⟨⟨(R u4 Z986 4),(R Z5204 u26 26),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2070,Z5815,Z2070,Z2070⟩,⟨Z2893,(R Z7214 u64 64),Z2893,Z2893⟩,Z3784⟩,⟨⟨Z1192,(R (R (R Z5319 u26 26) u91 91) u109 109),Z1192,Z1192⟩,⟨(R u106 Z2279 106),(R Z6122 u74 74),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3014 57),(R Z7468 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4208⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4673,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u1 Z1663 1),(R Z5476 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R Z6672 u64 64),Z2634,Z2634⟩,⟨Z3319,(R Z7760 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z5130 u109 109),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1950 u6 6),(R Z5582 u93 93),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u117 Z2751 117),(R (R (R Z7078 u74 74) u80 80) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3603⟩,⟨⟨(R u53 Z1032 53),(R (R Z5227 u93 93) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),(R Z5833 u109 109),(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z2911,Z7276,Z2911,Z2911⟩,Z3833⟩,⟨⟨Z1224,(R (R Z5339 u26 26) u93 93),Z1224,Z1224⟩,⟨Z2362,(R Z6218 u110 110),Z2362,Z2362⟩,⟨Z3086,(R Z7486 u80 80),Z3086,Z3086⟩,(R Z4291 u26 26)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z4727,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1761 u66 66),(R Z5495 u91 91),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2673,Z6910,Z2673,Z2673⟩,⟨Z3390,(R (R Z7793 u64 64) u110 110),Z3390,Z3390⟩⟩,⟨⟨(R Z888 u26 26),(R Z5167 u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u103 Z2012 103),(R Z5686 u109 109),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2783 117),(R Z7122 u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3679⟩,⟨⟨(R u70 Z1105 70),Z5282,(R u70 Z1105 70),(R u70 Z1105 70)⟩,⟨Z2220,Z5849,Z2220,Z2220⟩,⟨(R u121 Z2934 121),(R Z7414 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3876⟩,⟨⟨Z1346,(R (R Z5390 u26 26) u109 109),Z1346,Z1346⟩,⟨Z2454,Z6378,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7596 u64 64) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z4368 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4496,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R u96 Z1439 96),(R Z5411 u26 26),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6512,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3243,Z7673,Z3243,Z3243⟩⟩,⟨⟨(R (R Z543 u73 73) u91 91),(R Z5081 u26 26),(R (R Z543 u73 73) u91 91),(R (R Z543 u73 73) u91 91)⟩,⟨(R u4 Z1828 4),(R Z5529 u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2714,(R Z6992 u94 94),Z2714,Z2714⟩,⟨Z3493,(R Z7842 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z964 u91 91),Z5188,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2056,(R Z5793 u109 109),Z2056,Z2056⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7168 u74 74) u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3746⟩,⟨⟨Z1165,Z5303,Z1165,Z1165⟩,⟨(R Z2264 u42 42),Z5870,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7450 u80 80) u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,Z4161⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4632 u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1588 96),(R (R Z5430 u91 91) u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2583,Z6580,Z2583,Z2583⟩,⟨(R u96 Z3300 96),(R Z7727 u110 110),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u79 (R u77 Z742 77) 79),(R Z5100 u91 91),(R u79 (R u77 Z742 77) 79),(R u79 (R u77 Z742 77) 79)⟩,⟨(R u68 Z1864 68),(R Z5568 u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),(R Z7035 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3581⟩,⟨⟨(R u68 Z999 68),(R Z5210 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2082,(R Z5820 u109 109),Z2082,Z2082⟩,⟨Z2899,(R Z7237 u64 64),Z2899,Z2899⟩,Z3799⟩,⟨⟨(R Z1208 u32 32),(R (R Z5324 u26 26) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2284 106),(R Z6146 u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3028 121),(R Z7474 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩,Z4233⟩⟩,⟨⟨⟨(R u78 (R u70 Z269 70) 78),Z4688,(R u78 (R u70 Z269 70) 78),(R u78 (R u70 Z269 70) 78)⟩,⟨Z1706,(R (R Z5481 u91 91) u109 109),Z1706,Z1706⟩,⟨Z2648,(R Z6694 u110 110),Z2648,Z2648⟩,⟨Z3337,(R (R Z7767 u64 64) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z811,Z5135,Z811,Z811⟩,⟨Z1962,(R Z5586 u93 93),Z1962,Z1962⟩,⟨(R u53 Z2755 53),(R (R Z7091 u74 74) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3635⟩,⟨⟨(R u117 Z1053 117),(R Z5231 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2189,(R Z5837 u109 109),Z2189,Z2189⟩,⟨(R u57 Z2918 57),(R Z7283 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3841⟩,⟨⟨Z1235,(R Z5357 u26 26),Z1235,Z1235⟩,⟨Z2404,(R (R Z6309 u80 80) u94 94),Z2404,Z2404⟩,⟨Z3097,(R Z7500 u64 64),Z3097,Z3097⟩,(R Z4305 u26 26)⟩⟩,⟨⟨⟨(R u70 (R u68 Z361 68) 70),(R Z5058 u91 91),(R u70 (R u68 Z361 68) 70),(R u70 (R u68 Z361 68) 70)⟩,⟨Z1789,(R Z5499 u91 91),Z1789,Z1789⟩,⟨Z2684,(R Z6940 u80 80),Z2684,Z2684⟩,⟨Z3417,(R (R Z7814 u64 64) u110 110),Z3417,Z3417⟩⟩,⟨⟨Z899,(R Z5171 u109 109),Z899,Z899⟩,⟨(R u103 Z2021 103),Z5691,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2787 117),(R (R Z7128 u74 74) u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3716⟩,⟨⟨(R u70 Z1118 70),(R Z5286 u109 109),(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨Z2224,Z5853,Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z7421 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3880⟩,⟨⟨Z1363,(R (R Z5395 u26 26) u109 109),Z1363,Z1363⟩,⟨Z2459,(R Z6409 u94 94),Z2459,Z2459⟩,⟨(R Z3179 u64 64),Z7602,(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4388 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4401 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1404,(R Z5400 u26 26),Z1404,Z1404⟩,⟨Z2469,(R Z6448 u64 64),Z2469,Z2469⟩,⟨(R Z3205 u110 110),(R Z7619 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z379 68),Z5066,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u103 Z1797 103),(R Z5504 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2697,Z6952,Z2697,Z2697⟩,⟨Z3425,(R Z7827 u110 110),Z3425,Z3425⟩⟩,⟨⟨(R Z911 u66 66),Z5176,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u103 Z2028 103),Z5697,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2807 53),(R (R Z7141 u74 74) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3726⟩,⟨⟨Z1135,(R Z5291 u109 109),Z1135,Z1135⟩,⟨Z2236,Z5859,Z2236,Z2236⟩,⟨Z2946,(R Z7432 u80 80),Z2946,Z2946⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4592 u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1472 u13 13),(R Z5416 u26 26),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6537 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3258,(R Z7682 u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z555 4),(R Z5086 u26 26),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1837 4),(R Z5556 u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),(R Z7005 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3527,(R Z7849 u110 110),Z3527,Z3527⟩⟩,⟨⟨Z970,(R (R Z5193 u26 26) u91 91),Z970,Z970⟩,⟨(R u103 Z2061 103),Z5801,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2859,(R Z7191 u80 80),Z2859,Z2859⟩,Z3760⟩,⟨⟨Z1179,Z5308,Z1179,Z1179⟩,⟨(R u106 Z2271 106),(R Z6061 u94 94),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3001 57),(R (R Z7457 u80 80) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4169⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4653,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1650 96),(R Z5449 u91 91),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2605,(R Z6650 u64 64),Z2605,Z2605⟩,⟨(R u96 Z3305 96),(R (R Z7747 u64 64) u94 94),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u79 (R u77 Z747 77) 79),(R Z5109 u93 93),(R u79 (R u77 Z747 77) 79),(R u79 (R u77 Z747 77) 79)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5573 u93 93),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2741 117),(R Z7047 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3591⟩,⟨⟨(R u68 Z1010 68),(R Z5217 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5826 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2904,(R (R Z7253 u94 94) u110 110),Z2904,Z2904⟩,Z3809⟩,⟨⟨(R u96 Z1216 96),(R (R (R Z5332 u26 26) u93 93) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2318 u13 13),(R Z6162 u74 74),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3072,(R (R Z7479 u80 80) u110 110),Z3072,Z3072⟩,(R Z4265 u26 26)⟩⟩,⟨⟨⟨(R Z304 u39 39),Z4701,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u106 Z1743 106),(R (R Z5487 u91 91) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2662,(R Z6710 u64 64),Z2662,Z2662⟩,⟨Z3355,Z7784,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),Z5159,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2004 103),Z5677,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2760 53),(R Z7105 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3647⟩,⟨⟨Z1087,(R Z5250 u109 109),Z1087,Z1087⟩,⟨Z2204,Z5842,Z2204,Z2204⟩,⟨(R u57 Z2927 57),(R Z7405 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3861⟩,⟨⟨Z1329,(R Z5362 u26 26),Z1329,Z1329⟩,⟨(R u79 Z2434 79),(R (R Z6336 u80 80) u110 110),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3102,(R Z7553 u110 110),Z3102,Z3102⟩,(R (R Z4340 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4411 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5404 u26 26),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2478 u64 64),Z6470,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7632 u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z493,Z5071,Z493,Z493⟩,⟨Z1805,(R Z5508 u91 91),Z1805,Z1805⟩,⟨Z2703,(R Z6970 u64 64),Z2703,Z2703⟩,⟨Z3470,Z7834,Z3470,Z3470⟩⟩,⟨⟨Z917,Z5180,Z917,Z917⟩,⟨Z2046,Z5702,Z2046,Z2046⟩,⟨(R u53 Z2819 53),(R (R Z7151 u64 64) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3732⟩,⟨⟨Z1151,Z5296,Z1151,Z1151⟩,⟨Z2240,Z5863,Z2240,Z2240⟩,⟨(R u121 Z2973 121),(R (R Z7440 u80 80) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4125 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4608,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z5423 u91 91) u93 93) u109 109),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6549 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3263,(R (R Z7693 u94 94) u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z563 4),(R Z5093 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1853 68),(R (R Z5561 u93 93) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),(R Z7021 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3545⟩,⟨⟨(R u4 Z980 4),(R (R Z5200 u26 26) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2066 103),Z5812,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2881 u64 64),(R Z7200 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3776⟩,⟨⟨Z1183,Z5312,Z1183,Z1183⟩,⟨Z2275,(R Z6102 u74 74),Z2275,Z2275⟩,⟨(R u57 Z3011 57),(R Z7462 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4665,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R Z1657 u80 80) 96),(R Z5453 u91 91),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨Z2611,Z6664,Z2611,Z2611⟩,⟨(R u96 Z3309 96),(R Z7756 u94 94),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5113 u93 93),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R Z1946 u6 6),(R Z5579 u93 93),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u117 Z2745 117),(R (R Z7070 u74 74) u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3596⟩,⟨⟨(R u68 Z1016 68),(R Z5221 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2176 106),(R Z5830 u109 109),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2908,(R Z7264 u64 64),Z2908,Z2908⟩,Z3828⟩,⟨⟨Z1221,(R (R Z5336 u26 26) u93 93),Z1221,Z1221⟩,⟨Z2350,(R Z6193 u94 94),Z2350,Z2350⟩,⟨Z3076,(R (R Z7483 u80 80) u110 110),Z3076,Z3076⟩,(R (R Z4284 u26 26) u109 109)⟩⟩,⟨⟨⟨(R u103 (R u79 Z327 79) 103),Z4716,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1750,(R Z5492 u91 91),Z1750,Z1750⟩,⟨Z2667,(R (R Z6900 u64 64) u74 74),Z2667,Z2667⟩,⟨Z3385,Z7788,Z3385,Z3385⟩⟩,⟨⟨Z864,Z5164,Z864,Z864⟩,⟨(R u103 Z2009 103),(R Z5683 u109 109),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2780 117),(R (R Z7114 u74 74) u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3674⟩,⟨⟨(R Z1100 u6 6),Z5257,(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨Z2213,Z5846,Z2213,Z2213⟩,⟨(R u121 Z2931 121),(R (R Z7410 u64 64) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3873⟩,⟨⟨(R (R Z1339 u74 74) u94 94),(R Z5387 u26 26),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R (R Z6348 u64 64) u80 80),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4356 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4484 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1435,(R Z5408 u26 26),Z1435,Z1435⟩,⟨Z2497,(R Z6493 u94 94),Z2497,Z2497⟩,⟨(R Z3234 u64 64),(R Z7659 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z517,(R Z5076 u26 26),Z517,Z517⟩,⟨(R u4 Z1822 4),(R Z5526 u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2707,Z6986,Z2707,Z2707⟩,⟨Z3475,(R Z7838 u110 110),Z3475,Z3475⟩⟩,⟨⟨Z944,Z5185,Z944,Z944⟩,⟨(R Z2052 u39 39),Z5706,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7160 u74 74),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3738⟩,⟨⟨Z1160,Z5300,Z1160,Z1160⟩,⟨Z2248,Z5867,Z2248,Z2248⟩,⟨(R u121 Z2977 121),(R (R Z7447 u80 80) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4143⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4624 u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1568,(R (R Z5427 u91 91) u93 93),Z1568,Z1568⟩,⟨Z2576,(R (R Z6565 u64 64) u94 94),Z2576,Z2576⟩,⟨Z3295,Z7712,Z3295,Z3295⟩⟩,⟨⟨(R u68 Z581 68),(R Z5097 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1860 68),(R (R Z5565 u93 93) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),(R Z7027 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3574⟩,⟨⟨(R u4 Z987 4),(R Z5205 u26 26),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2071,Z5816,Z2071,Z2071⟩,⟨Z2895,Z7221,Z2895,Z2895⟩,Z3786⟩,⟨⟨(R Z1203 u32 32),(R (R Z5320 u26 26) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2280 106),(R Z6126 u74 74),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3015 57),(R (R Z7470 u80 80) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4680,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u1 Z1668 1),(R Z5477 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2635,Z6680,Z2635,Z2635⟩,⟨Z3321,(R (R Z7762 u64 64) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z5131,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1951,(R Z5583 u93 93),Z1951,Z1951⟩,⟨(R u117 Z2752 117),(R (R Z7080 u74 74) u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3613⟩,⟨⟨(R u53 Z1038 53),(R Z5228 u93 93),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z5834 u109 109),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2914 57),(R Z7279 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3835⟩,⟨⟨(R u96 Z1226 96),(R Z5354 u26 26),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6224,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3091,(R (R Z7487 u64 64) u80 80),Z3091,Z3091⟩,(R Z4293 u26 26)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z4728,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1765,(R Z5496 u91 91),Z1765,Z1765⟩,⟨Z2675,Z6911,Z2675,Z2675⟩,⟨Z3412,(R Z7795 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z890 u26 26),(R Z5168 u109 109),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u103 Z2013 103),Z5687,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2784 117),(R (R Z7124 u74 74) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3691⟩,⟨⟨(R u70 Z1108 70),Z5283,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2221,Z5850,Z2221,Z2221⟩,⟨(R u121 Z2935 121),(R Z7417 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3877⟩,⟨⟨Z1347,(R (R Z5391 u26 26) u109 109),Z1347,Z1347⟩,⟨Z2455,(R Z6386 u110 110),Z2455,Z2455⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7599,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R Z4373 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4500,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1444 u91 91),(R Z5412 u26 26),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6518 u110 110),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3244,(R Z7674 u110 110),Z3244,Z3244⟩⟩,⟨⟨Z546,(R Z5082 u26 26),Z546,Z546⟩,⟨(R u4 Z1831 4),(R Z5530 u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2715,(R Z6995 u94 94),Z2715,Z2715⟩,⟨Z3495,(R Z7843 u110 110),Z3495,Z3495⟩⟩,⟨⟨Z966,Z5189,Z966,Z966⟩,⟨(R u103 Z2057 103),(R Z5794 u109 109),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2845 117),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3750⟩,⟨⟨Z1172,Z5304,Z1172,Z1172⟩,⟨(R Z2266 u42 42),Z5871,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2981 121),(R (R Z7451 u80 80) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4164⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4636 u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5445 u91 91),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2585,(R Z6588 u110 110),Z2585,Z2585⟩,⟨Z3301,(R Z7728 u110 110),Z3301,Z3301⟩⟩,⟨⟨(R u79 (R u77 Z743 77) 79),(R Z5101 u91 91),(R u79 (R u77 Z743 77) 79),(R u79 (R u77 Z743 77) 79)⟩,⟨Z1871,(R Z5569 u93 93),Z1871,Z1871⟩,⟨(R u117 Z2737 117),(R Z7036 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3582⟩,⟨⟨(R u68 Z1002 68),(R Z5213 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2083,(R Z5821 u109 109),Z2083,Z2083⟩,⟨Z2900,Z7242,Z2900,Z2900⟩,Z3801⟩,⟨⟨(R u96 Z1210 96),(R (R Z5325 u26 26) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2287,(R Z6148 u74 74),Z2287,Z2287⟩,⟨(R u121 Z3036 121),(R (R Z7475 u80 80) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4240⟩⟩,⟨⟨⟨(R u78 (R u70 Z274 70) 78),Z4692,(R u78 (R u70 Z274 70) 78),(R u78 (R u70 Z274 70) 78)⟩,⟨Z1712,(R (R Z5482 u91 91) u109 109),Z1712,Z1712⟩,⟨Z2649,(R (R Z6700 u64 64) u110 110),Z2649,Z2649⟩,⟨Z3341,(R (R Z7768 u64 64) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),Z5136,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u70 Z1963 70),(R Z5672 u109 109),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u53 Z2756 53),(R Z7093 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3637⟩,⟨⟨(R u117 Z1056 117),(R Z5232 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2193,Z5838,Z2193,Z2193⟩,⟨(R u57 Z2920 57),Z7285,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3854⟩,⟨⟨(R u57 Z1248 57),(R Z5358 u26 26),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2407,(R Z6316 u80 80),Z2407,Z2407⟩,⟨Z3098,(R Z7511 u64 64),Z3098,Z3098⟩,(R Z4308 u26 26)⟩⟩,⟨⟨⟨(R u68 Z366 68),(R Z5059 u93 93),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1790 u39 39),(R Z5500 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2690,(R Z6941 u80 80),Z2690,Z2690⟩,⟨Z3418,Z7818,Z3418,Z3418⟩⟩,⟨⟨Z901,Z5172,Z901,Z901⟩,⟨(R u103 Z2024 103),Z5692,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2788 117),(R (R Z7131 u74 74) u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3718⟩,⟨⟨(R u70 Z1121 70),(R Z5287 u109 109),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2225,Z5855,Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R (R Z7422 u64 64) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3881⟩,⟨⟨Z1364,(R (R Z5396 u26 26) u109 109),Z1364,Z1364⟩,⟨Z2461,Z6422,Z2461,Z2461⟩,⟨(R Z3180 u64 64),(R Z7604 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26752 ok26752)
