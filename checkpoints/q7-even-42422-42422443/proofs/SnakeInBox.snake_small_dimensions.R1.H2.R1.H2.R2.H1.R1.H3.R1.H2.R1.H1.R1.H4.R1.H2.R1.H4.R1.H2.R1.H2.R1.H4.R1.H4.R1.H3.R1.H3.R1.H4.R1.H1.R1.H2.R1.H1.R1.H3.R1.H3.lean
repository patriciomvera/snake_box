import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s9783 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 958515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11215908654132681310224) (lf 3440987) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 869298094524989600) (lf 1032238) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 69825364451359) (lf 1044938474623008828) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 14026940557) (lf 1040507) (lf 14026940557) (lf 14026940557)) (node (lf 106115288703145) (lf 3391859) (lf 106115288703145) (lf 106115288703145)) (node (lf 51132458639373) (lf 119859653066816) (lf 51132458639373) (lf 51132458639373)) (lf 128108474179749)) (node (node (lf 1318945) (lf 8389599297) (lf 1318945) (lf 1318945)) (node (lf 12953559227) (lf 3473791) (lf 12953559227) (lf 12953559227)) (node (lf 102762974726248130400632852) (lf 15301640276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1941675)) (node (node (lf 15637815465) (lf 3473717) (lf 15637815465) (lf 15637815465)) (node (lf 1564735) (lf 105563719991326) (lf 1564735) (lf 1564735)) (node (lf 14899962058) (lf 16912449656) (lf 14899962058) (lf 14899962058)) (lf 15906676909))) (node (node (node (lf 1171591) (lf 13651140117477859147826) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 3318163) (lf 3959857203) (lf 3959857203)) (node (lf 7047094345) (lf 138550545711156) (lf 7047094345) (lf 7047094345)) (lf 69825364353055)) (node (node (lf 12147957909) (lf 8389500989) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550600218) (lf 3449251) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8707800064226900869260) (lf 138551351017536) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 66527500738633)) (node (node (lf 12953329809) (lf 3383707) (lf 12953329809) (lf 12953329809)) (node (lf 139100906021037) (lf 12885426183) (lf 139100906021037) (lf 139100906021037)) (node (lf 12617996333166656897046) (lf 983126) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1941613)) (node (node (lf 11611234467) (lf 3440955) (lf 11611234467) (lf 11611234467)) (node (lf 69823216705583) (lf 10604183582) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718556749) (lf 78071970070542) (lf 68725718556749) (lf 68725718556749)) (lf 8523735143))) (node (node (node (lf 1155085) (lf 8389566565) (lf 1155085) (lf 1155085)) (node (lf 103366442524836) (lf 3539301) (lf 103366442524836) (lf 103366442524836)) (node (lf 6107553867) (lf 12482936890) (lf 6107553867) (lf 6107553867)) (lf 827491)) (node (node (lf 10805747853) (lf 16980345020) (lf 10805747853) (lf 10805747853)) (node (lf 12617998506) (lf 3441021) (lf 12617998506) (lf 12617998506)) (node (lf 8781650092566125297806) (lf 138552156323916) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 893027)) (node (node (lf 88255274414891845003001860) (lf 3178789) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139101174472885) (lf 1106040) (lf 139101174472885) (lf 139101174472885)) (node (lf 104576584825608357357961290) (lf 138553095848026) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8389501005)) (node (node (lf 90673421238057828838834188) (lf 3547567) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12953575583) (lf 11543412780) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 104460249137214) (lf 16980353229) (lf 16980353229)) (lf 7449731119))) (node (node (node (lf 927828394321764486) (lf 7852564533) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 66524816023605) (lf 3506539) (lf 66524816023605) (lf 66524816023605)) (node (lf 14698520779) (lf 12483280954) (lf 14698520779) (lf 14698520779)) (lf 1876069)) (node (node (lf 120958896734348) (lf 14093884496544365527102) (lf 120958896734348) (lf 120958896734348)) (node (lf 68723570860085) (lf 3359103) (lf 68723570860085) (lf 68723570860085)) (node (lf 5839167571) (lf 138552290541646) (lf 5839167571) (lf 5839167571)) (lf 909387)) (node (node (lf 1368103) (lf 3522863) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 16912539772) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825607806998102042) (lf 15301853284) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2072813)) (node (node (lf 91277957943850287122169894) (lf 3490133) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 106115691323553) (lf 12885426222) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451415) (lf 1044923081460219936) (lf 69825364451415) (lf 69825364451415)) (lf 130857723297968)))) (node (node (node (node (lf 303109) (lf 811091) (lf 303109) (lf 303109)) (node (lf 12953460909) (lf 3473755) (lf 12953460909) (lf 12953460909)) (node (lf 1613893) (lf 105565196386356) (lf 1613893) (lf 1613893)) (node (lf 69825364418639) (lf 999903577189843006) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1220629) (lf 1007707) (lf 1220629) (lf 1220629)) (node (lf 106115288703129) (lf 3424627) (lf 106115288703129) (lf 106115288703129)) (node (lf 100344827939109294114947140) (lf 125357211287616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 129757741613220)) (node (node (lf 1297071879269629976) (lf 3162371) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 139101174472891) (lf 3506559) (lf 139101174472891) (lf 139101174472891)) (node (lf 102762974708232082422267924) (lf 983124) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1958091)) (node (node (lf 3154485291) (lf 3522869) (lf 3154485291) (lf 3154485291)) (node (lf 35738356244527) (lf 113260301500446) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 1032312) (lf 1810525) (lf 1810525)) (lf 16980484301))) (node (node (node (lf 79791760605869320014184452) (lf 8121131109) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959840803) (lf 3514795) (lf 3959840803) (lf 3959840803)) (node (lf 1663051) (lf 12080627764) (lf 1663051) (lf 1663051)) (lf 122610245034143)) (node (node (lf 1237015) (lf 114852565098911132447113276) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 3187075) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8707854109071898132620) (lf 12885934144) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66527500738601)) (node (node (lf 2617548835) (lf 3293449) (lf 2617548835) (lf 2617548835)) (node (lf 16980091067) (lf 983045) (lf 16980091067) (lf 16980091067)) (node (lf 66526426882133) (lf 16912449622) (lf 66526426882133) (lf 66526426882133)) (lf 8389501029)) (node (node (lf 12550774955) (lf 3473723) (lf 12550774955) (lf 12550774955)) (node (lf 69823216705567) (lf 138549069316126) (lf 69823216705567) (lf 69823216705567)) (node (lf 139103053766861) (lf 6644498458) (lf 139103053766861) (lf 139103053766861)) (lf 7449927727))) (node (node (node (lf 13758734477) (lf 8389566549) (lf 13758734477) (lf 13758734477)) (node (lf 103366442524820) (lf 3309929) (lf 103366442524820) (lf 103366442524820)) (node (lf 6107521091) (lf 119859250413626) (lf 6107521091) (lf 6107521091)) (lf 843875)) (node (node (lf 14832378005) (lf 139104060407996) (lf 14832378005) (lf 14832378005)) (node (lf 1548349) (lf 3473789) (lf 1548349) (lf 1548349)) (node (lf 14027448525) (lf 13691240524) (lf 14027448525) (lf 14027448525)) (lf 893003)) (node (node (lf 99517413531813) (lf 3457325) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559213) (lf 16912449541) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357961242) (lf 14630764634) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389500973)) (node (node (lf 6936768500368374268044) (lf 3457357) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12819325087) (lf 11543707692) (lf 12819325087) (lf 12819325087)) (node (lf 138553297944780) (lf 120952923586648) (lf 138553297944780) (lf 138553297944780)) (lf 1958095))) (node (node (node (lf 3288473613) (lf 7852433461) (lf 3288473613) (lf 3288473613)) (node (lf 66524279119897) (lf 3539307) (lf 66524279119897) (lf 66524279119897)) (node (lf 14698537163) (lf 112163071557696) (lf 14698537163) (lf 14698537163)) (lf 107598678076773038304280644)) (node (node (lf 1302559) (lf 8523849849) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 3383707) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107603027) (lf 13825458254) (lf 6107603027) (lf 6107603027)) (lf 811083)) (node (node (lf 2751782949) (lf 3309873) (lf 2751782949) (lf 2751782949)) (node (lf 139100905971885) (lf 1032197) (lf 139100905971885) (lf 139100905971885)) (node (lf 14899970267) (lf 983142) (lf 14899970267) (lf 14899970267)) (lf 1941709)) (node (node (lf 91277957943850287122169870) (lf 3424599) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 869299194305118384) (lf 688174) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 52232909938719) (lf 846777890921480248) (lf 52232909938719) (lf 52232909938719)) (lf 130857723101360)))) (node (node (node (node (lf 1351813) (lf 811059) (lf 1351813) (lf 1351813)) (node (lf 12953460905) (lf 3490139) (lf 12953460905) (lf 12953460905)) (node (lf 55531042086981) (lf 12080283700) (lf 55531042086981) (lf 55531042086981)) (lf 52232641437727)) (node (node (lf 46732801122323) (lf 1007675) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 3473779) (lf 1531963) (lf 1531963)) (node (lf 100344827939107644646129676) (lf 12885737536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 57731273252903)) (node (node (lf 12953329823) (lf 3514795) (lf 12953329823) (lf 12953329823)) (node (lf 139100906021045) (lf 3539327) (lf 139100906021045) (lf 139100906021045)) (node (lf 102762974726246480931749908) (lf 16912449620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1958059)) (node (node (lf 3959791659) (lf 3359035) (lf 3959791659) (lf 3959791659)) (node (lf 69823350956091) (lf 10603888670) (lf 69823350956091) (lf 69823350956091)) (node (lf 51133398294605) (lf 16912466044) (lf 51133398294605) (lf 51133398294605)) (lf 16980484269))) (node (node (node (lf 756688309946728580) (lf 8121131093) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 3959840787) (lf 3457381) (lf 3959840787) (lf 3959840787)) (node (lf 5302231115) (lf 105565599039546) (lf 5302231115) (lf 5302231115)) (lf 14967062686)) (node (node (lf 5972893717) (lf 16980476124) (lf 5972893717) (lf 5972893717)) (node (lf 104466222637226) (lf 3375485) (lf 104466222637226) (lf 104466222637226)) (node (lf 8707854107422429315212) (lf 13690896460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13282196222757367775272)) (node (node (lf 1351717) (lf 3490079) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 1089656) (lf 106115557138605) (lf 106115557138605)) (node (lf 1794139) (lf 1032278) (lf 1794139) (lf 1794139)) (lf 7315693645)) (node (node (lf 90673421238059478307651620) (lf 3506491) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 69823216607263) (lf 10604232734) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832853197) (lf 87967574720544) (lf 14832853197) (lf 14832853197)) (lf 8523735119))) (node (node (node (lf 1171471) (lf 8389566517) (lf 1171471) (lf 1171471)) (node (lf 104465954029718) (lf 3391851) (lf 104465954029718) (lf 104465954029718)) (node (lf 6107521035) (lf 12483231802) (lf 6107521035) (lf 6107521035)) (lf 811075)) (node (node (lf 14832377997) (lf 139104060407996) (lf 14832377997) (lf 14832377997)) (node (lf 35738222026805) (lf 3506557) (lf 35738222026805) (lf 35738222026805)) (node (lf 14027432081) (lf 119860592590926) (lf 14027432081) (lf 14027432081)) (lf 892971)) (node (node (lf 125906229502117) (lf 3522861) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472877) (lf 16912523388) (lf 139101174472877) (lf 139101174472877)) (node (lf 104576584825608357357895706) (lf 15301804132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 7315497005)) (node (node (lf 8707709976289488486540) (lf 3490125) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1581121) (lf 138550008840236) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 999877188910776334) (lf 1826911) (lf 1826911)) (lf 15638077617))) (node (node (node (lf 5435957261) (lf 8121032761) (lf 5435957261) (lf 5435957261)) (node (lf 12953526453) (lf 3482023) (lf 12953526453) (lf 12953526453)) (node (lf 1679437) (lf 12885590080) (lf 1679437) (lf 1679437)) (lf 107598678076773038304280612)) (node (node (lf 18144022421519) (lf 8523849793) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221977645) (lf 3408255) (lf 35738221977645) (lf 35738221977645)) (node (lf 6107619411) (lf 704596) (lf 6107619411) (lf 6107619411)) (lf 811051)) (node (node (lf 7046766629) (lf 3375413) (lf 7046766629) (lf 7046766629)) (node (lf 16980091061) (lf 1032199) (lf 16980091061) (lf 16980091061)) (node (lf 122060556427466) (lf 16912449638) (lf 122060556427466) (lf 122060556427466)) (lf 1941677)) (node (node (lf 1450033) (lf 3359067) (lf 1450033) (lf 1450033)) (node (lf 869299194305118368) (lf 983086) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 69825364451407) (lf 855787289199493180) (lf 69825364451407) (lf 69825364451407)) (lf 958563)))) (node (node (node (node (lf 1613957) (lf 679987) (lf 1613957) (lf 1613957)) (node (lf 12953460881) (lf 3539291) (lf 12953460881) (lf 12953460881)) (node (lf 1630279) (lf 12080578612) (lf 1630279) (lf 1630279)) (lf 69825364418591)) (node (node (lf 46732801155093) (lf 2072701) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665770) (lf 3539315) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8707854109071898132676) (lf 12885884992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1908841)) (node (node (lf 12953329817) (lf 3547567) (lf 12953329817) (lf 12953329817)) (node (lf 12685107373) (lf 12885426181) (lf 12685107373) (lf 12685107373)) (node (lf 12617996333166656897094) (lf 1032276) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 1663147)) (node (node (lf 3959808043) (lf 3391803) (lf 3959808043) (lf 3959808043)) (node (lf 34638576082975) (lf 119857371365406) (lf 34638576082975) (lf 34638576082975)) (node (lf 68725718605909) (lf 76972458442764) (lf 68725718605909) (lf 68725718605909)) (lf 15906480301))) (node (node (node (lf 1812045835) (lf 8121131061) (lf 1812045835) (lf 1812045835)) (node (lf 93091568025198314593337380) (lf 3506533) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107537483) (lf 113262180548666) (lf 6107537483) (lf 6107537483)) (lf 14966964382)) (node (node (lf 50031738740763) (lf 16980476092) (lf 50031738740763) (lf 50031738740763)) (node (lf 12752224443) (lf 3416479) (lf 12752224443) (lf 12752224443)) (node (lf 8781587041621250719886) (lf 13691191372) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 15638233256)) (node (node (lf 55528894341157) (lf 3178785) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559221) (lf 983047) (lf 12953559221) (lf 12953559221)) (node (lf 52232909840411) (lf 14630715482) (lf 52232909840411) (lf 52232909840411)) (lf 7315693613)) (node (node (lf 90673421184014633310388236) (lf 3522875) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12953575611) (lf 105564659515436) (lf 12953575611) (lf 12953575611)) (node (lf 16980353243) (lf 103360737509436) (lf 16980353243) (lf 16980353243)) (lf 8523735087))) (node (node (node (lf 43433863667727) (lf 7852564565) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 3457387) (lf 1515577) (lf 1515577)) (node (lf 13893214411) (lf 138550948364346) (lf 13893214411) (lf 13893214411)) (lf 811043)) (node (node (lf 14832607373) (lf 8523604031) (lf 14832607373) (lf 14832607373)) (node (lf 33539064504365) (lf 3539325) (lf 33539064504365) (lf 33539064504365)) (node (lf 114912791199888) (lf 13825409102) (lf 114912791199888) (lf 114912791199888)) (lf 909411)) (node (node (lf 8412526037914533249156) (lf 3457327) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980123837) (lf 16912449543) (lf 16980123837) (lf 16980123837)) (node (lf 104576584816600607743361050) (lf 138553766936676) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1941733)) (node (node (lf 8707709976289488437388) (lf 3424597) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4362592305) (lf 11543756844) (lf 4362592305) (lf 4362592305)) (node (lf 52232909938767) (lf 747685504979615776) (lf 52232909938767) (lf 52232909938767)) (lf 130857723298000))) (node (node (node (lf 11879456911) (lf 1024123) (lf 11879456911) (lf 11879456911)) (node (lf 12416622745) (lf 3359091) (lf 12416622745) (lf 12416622745)) (node (lf 51132458688581) (lf 12885606464) (lf 51132458688581) (lf 51132458688581)) (lf 107598678076771388835266596)) (node (node (lf 86441664369572614550798358) (lf 8523817025) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557187757) (lf 3441023) (lf 106115557187757) (lf 106115557187757)) (node (lf 102762974726248130400632900) (lf 14630469716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 109412288176133264657432618)) (node (node (lf 15637749925) (lf 3424565) (lf 15637749925) (lf 15637749925)) (node (lf 16980091053) (lf 1106046) (lf 16980091053) (lf 16980091053)) (node (lf 14765744330) (lf 1032294) (lf 14765744330) (lf 14765744330)) (lf 16980484325)) (node (node (lf 35737416622125) (lf 3391835) (lf 35737416622125) (lf 35737416622125)) (node (lf 869299194305052832) (lf 16912449582) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 52232909873183) (lf 999902477678215228) (lf 52232909873183) (lf 52232909873183)) (lf 958547)))))
set_option maxRecDepth 524288 in
private def p9783 : Prog := (q (q (ReplayFast.packedGroup 6 0xe0c073830083cb034c04180fe839308ac0d981c88317027406780fa815f0304057417f819e027407e40db81820de2062c20d0272052c1b782a2816b0e1c12e830f005e0b8a036c06d018e02d412080c5062d02d606d806d041a08fc025834d061604e40a58301011202d411280e304d20a8c06f836e818b01b406281e501be05fa06dc06d0096079406d40998236062a036c22d018a01b402580cb02de037411f81df06320bdc199830b01320d620c5c18b02b909561b282eb03120ce2116c39d0095078e0ec817f82de08ca062c23f02fe08340f1804b03b2031406482f6818b032c0ea80c506160a7c1ac804f048e0a4412a807f0601078e036833282ff08fc106804b06a60c64111813b073a037418583010112038c098c26902620d7a07bc0cb01e502f60f782fe80db01b41cc804a80db012c0f1817f047e0c64185817103be08cc1ac80df05ee02f40e7804f01ee01b20bfc0d5009503d607a817f0312060419a417f86a605fc19d40f585da0b9c0be82e2809703d4025824106c903560f180d48257005c0c283748253076c099812a822f04cc08b8128813f04cc08b822c805300a404f8092834304ec0d0417782ee0e1a12ec167054907260b381c884b7069c14b424b83e20a22107c02f041d04c60c982a28133075405a820d009e041404c828d026106f60b282aa80db019405a806d04c2026201cc023007102ae1128281050e0a8c13781bd0155079e0b281e68257045c095420f827605fc08881588397085c08281cb03cf04ec0878156839706bc09841c98276055a09bc08303ba07ea096c1190026079c09640bd816a013c0cc8137013101fe05e807f00c60eba02dc0b700b5066604480b70331016e0448065014e09ac134825304be086402783af011e01f404b80fa8007016c001406b842601aa0d0c2170495017e0ec81ca809708fc025400580be001206ac0dd04fd02661078098815b0354056831d039206841a3823d068a072e06f82328343072c056831d02e206841a241cb865a07441a280d501be073414f8340838304640b6815c81b7036c11741a184820d0a093c17d02a9035617881cf0682074c1a281d5065a05c40ef40ad81aa0d0409382f103a602b2093c347024e0d1411d8342824f03541cb834081ab07240e781cd03960bc4196834501aa09fa056c29b0689024606b839c80ef0274048400583420012035c16901590186077806a800f076c03081f5000e049a039c073038201da071c0b501c609c209bc38f04b9002e12d800a8043008409b40c5818a08ba048c055019a024204cc099074d0e561448242835f0abc141419980ca029a007c00f0001012e11d83288007012c0018199035d001e003800c871b019c03d40ed81da0e260f7819e8163031411781c10161030e061837981de02ba14ec21305390dde0e682468557043c09240c983ca0324117407983de01e20cec04f04320672154c09d012502fe05c827080d702fc03540d181a208ba153c0e700ce0a1c137828a854b04ec0a94247820a04c20dfc247037d05260a5814883c3005c0f8807a818f031c1ca41a380aa07840d140ad827204fa035c06b01590a8608c816d02bd08b60f380130255014608281cd05060abc028420b841604f40a5824a83bf077c1164299844203ac044819f05420af2125c105053106961bb81a506f10206005824b01010a5e0e682968533059414c8150853b074c115428f84f20a3a14dc0d7053d05ae0f1816b04590a6609f827705010a5e08280508527019c055401f803e00220a8c10f02a101e611080788363087c0d8428b844a0e320f5c22103d509c61128388833707741d440a9844a02a20a8c22302a101460c8819a8007000c028426384e2098a12ac27104a909e6145827884eb0a2c13a424d85160932144c29d052d097e154825e84ef0aa413b425b85120a4a125c28904b50006155800084130a9c1044243854a08220dfc29b037d08e614c81be8017092c00540a7844a029a055c225015508ae10f822a833f088411c4155844605520acc22302b1054e111815282af088c0ab419d83220672098c191033d015e09981308033076c1d5400980120062002c00500ad00061218000875f073c027806c875b0d440c082ea83d707ac11c413183e6045c09843ab83e604cc0fd43a9810601da130c26104a70a74129438782220e1a1c4c06707110e9e044808e874b023c146c28d053a09821c8c39104110abe14e828c85430abc1508208874702e40da42a385520a8c104403f80920402015c02b007d0e860438085001902a603280bb015109ee154827a84df09c4137439f871e0ab21cec1d9045d0e6e06080f2852f0a5c0df42bb83ce004c03a427d857609f21ccc0cb050b078c13fc171046503ce07980ae848b09141424273855e09fa12cc29d04e5054609d816502a1091e1238258852b0a540df439781aa0a7a03cc23904ca01e212bc29d04ad099612b829d0581092610f826504da092412282ad050a054c0aa81ff036608aa1cac06b01610a7e0ef822e836b084c1108139036306c411582ad0492099414f80a7037a08220d8c1b1036a0e4e10480a707230a8c1548268871f0aec132438d805e02aa029c04700a600321c5c2bd04cf0abc13343898112029a14ac2af05290e1e111813b02ce05421c2c223005e02a215cc2bb0571) (ReplayFast.packedGroup 6 0xd1a005c181001500760b383428017043c0b2813b039a04141108191007a05440d0828305020abc12c828904ee00ec092812303d2051402e8109003a00b4005404781e201140bf400b801606b201ec151035e00f2021c04b06c208f41b14041821e0a2201fc217048d00f610b83768077085c14b40058106001201bc0d70509001615d81c500090036067800c8027033c0418055002601ca01ac067014d001e13782c504d204f40bc8007054500c611d8344805707b40be819e804f07b40c1819e801b020c15d81c5001900160ed80d30106003400281f8804301d40108136803f029c1cf822a801b0774041813701a6004c09a800d0336014c0804005810605b400982bb025a066c0348004801b028c05083a1001a04d40fd401b82de006a003c1b7033d00060008091004e007c0368001000e0c3407b82e105f2060407682bd04e605441cc831a804f001c000806d004e035c0f18001000e01b401380c30625009e190830d0047032c0f14017808a03c407f40078002001c000816f002e006e06b8026802f00040b7801f00da083416382c903b2005c1918023060608cc05980df05de006c09c831e8047037411a401782de077a003c09100da0c8409d801f0002083400b81710636043c00380df01ba0bbc181806503aa022419282210045001e03683210002005c0b8831b003e0c7c0bc8006804b07640014023832607a41ca4017800201b40ec813b05920b1c00f820d004602cc06f80dd05de0c0c00b801b811201941108191039e013c1218209055e094c131826f033a0ebc038808f014e06ac0d4801b013603a404040238466000200fc001041a007c01180f101ee011418c80d703b2009c0f2829f01a203f40b882f706b20c2c04b8333039e013c05b8089074a091a011c001003e035c176802301de0c64180802503c60d4a013c1d90465009601780d703b208cc068817106160ccc04482a703cd008e000801f0046030c18c402385da000400f80d703b2034414f823306160d640b1816f02e20d4c199802f039a072c026804f05ee020c0f2803500e5007e036832a802f077c191400f82de002606e8230800f082c14f8322800703741174001800e0d94036832900060bfc0f780f105d603bc18b820d00020c241a58139030e0a640c9835c8003001c0368329000603bc18b82ff00ce0d940f780f105d60004110820d013a033c1a581390296061c07682c1057e0af4157827704f605240a3800f0202012400481f300320cc400b81dd00ee07e412d8356802f033c04e82f503aa005c0118092802f033c0a081430242047c14a82a900620d9a004c34b05d60bfc19c818f001204aa007c10705fe0d9407882eb01da0b0412b80ef062e019c0f780e100fa03e4007807900f607cc08d8059002a00f4097835d03ea0692007c2eb06ca0ce412a81e104ca03b2001c00700da0ca400180db062d000e0038365044201b4194820d000601140f2834b05ea04e40a5806505fe03a40bf8309011202dc05a4003800e0d9410682eb01d6000c184834b0272052c0c38371017a0a62001c00705b20b540368329013a033c0c580fd008e0e82000c00706ca0b5c169806d065208341a8813b001e038407780f1062e0bfc17583ad002e019c076802f05820af4129827304ce083c0a8815902a60a2c19c83310366044c08a8163011a022c0f9809f03b604a4099801900020bd400881f700fa0214128806f000601e2007c00700da0ca400780af062d003e003835102760d94110806d0652083400783090112005c02281e505ea019405b834b029602d407482fe802f02241a882eb075a03ac01780ab02b206e40dd8298801f0d4404e80cf031603f403e8041008a0bfc17583ad01d2019c01780ed00f20b0c02c824d00560252003c051001e08ec036832b01e20c04077831901c2087c106834d0272001c1858089026202fa003c23b06020d340a5806700da0cac10f820d013a033c003833303a2005c0f9801f01760bdc0ee808300ee07e41ac81a7020a0a5c147806a803f07440b4806d06560d340a58139041a08ac15882770282008c1544017869a0bb4180833b031e04340958017007e0022003c23b023205b400380bb05ee027c0c7815c800f033c04e82df06f608741c0801f0032021c0148006803f0d34176833b031e06141bf4017802e07c403e801f03c20da40df400f847601b4195813f04760144036832b014a00ec16d82dd043e083402281e5069a0bdc09c814b017605fc185808901ea0a741588277018a0a8c0a08195032e0dcc1b5836d004e009401b804306ce003c12740f582d20a8419940b586e20e4a052c34d029604e4176821f041a0c040738371014a0c2c0448391017d0296067818b06fa020c05d82f680a308ec036811700a20cac077831880a3038411d806d041a0294195835301e20c041768067005e05ec05c80bb04520c2c17b81dd010601dc1ac8191016a07cc00c81f90666069c02881e6816b0d4c10f80f5067602d40bb828282f700bc0b3838504da09bc12282b7039105de088824a822f045c036823b065604fe0578318822f01b411d832b043e08340bd804506a60d340f2813b02ce052c17b817f01760a7418582b1055a022413b827d018a0a8c09f817703220dcc081833b06b205cc01b81d7022d05ee11d835305da0d340c6814b02f6)) (q (ReplayFast.packedGroup 5 0xd82003c005060e00340238326800b0014193836300060d3c005831501ca00341b0816f00be02641a482f3000e0cda002c34300060d3c00d800506c1001e0cc838b004d0016001834f00160c5405c834901120a84197804902d206d41b1400386920d8c0028361004209140bc800305e6037c1a18151050a0cba001c36302f20084122800300260c9a001c00b062a0d8c072800506c2076411280110006001c183401380260cbc0a883428027001401b83608023000c183821b068500160028054801b089c021400580160c54008800d060e004c17482fd01ce0012009c011001a0c1c022801701c20792008c2f3003a0d8c005831501760084122801100ba0cdc00981b9021e0cbc00c807d05fa03a4054826b0492095c0ba838d002a015a009c1d3017601940ab815503fe081c11b801e80230bf41b181d300160c5405d8065044a07bc07480110056080410a8211006a0c1c1aa826b00260a24087832e805702ec074801103de074c032822504560acc15682890572053c0cf4011840607f410281b0801b0534006832f023a089c0b98010801b0b44166800c802303641a1803b005600441098169004209e41a4813900720512015c16903a2008413a81bd00a2049200bc2fd000b002c18a80bf04de0b1406982d1059a0d8c00b81d101060cbc00c8005066e00ac1a7401781a60d8c0058315017e09bc16282b7042a02e411580830096005c174404b82c6013419b809f00960cba026c1ef0016013418a403b820604140d1835480270d8c02c80130076014c109834280270d8c11e832700160c5405d801305e501660f782fc80a70d8c11e832700260bcc0e9805904560ab415c819f00a605d40e0834e80b30074150834e8077002c01d83148043008402c832680430bf4161800b062a0d8c0f780e900420d3c029c19f02f20d22010c00b062a0d8c07481ef00ce0b0c13682b5044a0084179805304020814048819f06c205d40e980bb047208ac085816302b90086005831506c603a40f782c301060084044819f060e027406680fb01e20ba40c383488043020c0ee800b062a0d8c07482c304da00d4059835b03d605d40b081c70386046c08c802080b30bf4136800b062a038c18380250085002e00583790182002e005805501960d8202ac05506c5002e07982e9064e016417982fd00c60b3c16583630086032c01180b1050a0a7c183834f065e0d0c1aa821900150176088812680b3018419380c90085015611e832680a7019405380b301760e741b04051869e042c0af404d81d606240cf404b82d20d0a024c03b06c500f607382fc807703a417e400783320224003402d8002) (ReplayFast.packedGroup 4 0x300020d1c0038311000a0b940048345047a0e6c18e4009800e0c4400280f705c90016005831d000a001c1888009018e0bc2004c0090582094c003831100460cfc005831d05f607bc0568063001a0d040c8800f00fe0cb406a83048013001c1888023067e0604004400d800e0044188400b800e036c188400981da0bea003c007068a00240128304801300241a3800b05ca0114003834501ae0bec14f80f101d20d040f2805b05e1001e113800680170d1c19e818700160d1405c800c80170024005801b067d002e1a38089005e060400582fa801b003417d401181960a7a006c0e9001a09c2005c0110716004a003c003000e002a009c0e90525002e0058346801b0e2c008400980060024006401181d20e22007c2230081002611f8008801b00b4001400b800200c2004c0010639001e0008002800b08f41a2400380060d3c0058315000a0ba4007800706c205bc02f81df05e60d540e7800d065e00240cc804f04d60abc01f83428013000c1a7800706c205bc0048306801b001c1b0800302d60d3a003c349000e0d0c0b1800505d2003c005831506c600341838089074500360068327019e001c16882cd00520274049803307420402007c00b007a0c52003c00500060d3c0ad815f0236063a002c003069e00141838007001e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9783 : (runProg 5 (evenMask 217) (s9783,get4 s9783 0) p9783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h91 h100 h106 h112 h120 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u128 := (R u64 Z3264 64)
  have u108 := (R (R (R (R (R Z2289 u100 100) u106 106) u107 107) u112 112) u124 124)
  have good : Claims4 f s9783 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z2918 57),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1207 u56 56),Z3737,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z1658 u128 128),(R (R (R (R Z5297 u48 48) u87 87) u112 112) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2417,(R Z7761 u108 108),Z2417,Z2417⟩⟩,⟨⟨(R u68 Z373 68),(R u57 (R u53 Z3116 53) 57),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1431,Z3835,Z1431,Z1431⟩,⟨Z1942,(R (R Z5625 u48 48) u112 112),Z1942,Z1942⟩,Z2602⟩,⟨⟨Z758,(R u64 Z3277 64),Z758,Z758⟩,⟨(R u78 Z1529 78),Z3884,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2159,(R (R (R Z5768 u48 48) u106 106) u112 112),Z2159,Z2159⟩,(R u117 Z2741 117)⟩,⟨⟨(R u68 Z1015 68),Z3568,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1553,(R (R Z4984 u48 48) u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2347 u77 77) u105 105) u125 125),(R (R (R Z5850 u48 48) u112 112) u124 124),(R (R (R Z2347 u77 77) u105 105) u125 125),(R (R (R Z2347 u77 77) u105 105) u125 125)⟩,(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R u57 Z2929 57) u59 59),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),Z3756,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u4 Z1837 4),(R (R Z5401 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2421⟩,⟨⟨(R u78 Z478 78),(R u64 Z3173 64),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1471,Z3861,Z1471,Z1471⟩,⟨Z1973,(R (R Z5636 u48 48) u112 112),Z1973,Z1973⟩,Z2680⟩,⟨⟨(R u78 Z798 78),Z3341,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1535,(R (R Z4443 u48 48) u112 112),Z1535,Z1535⟩,⟨(R Z2212 u59 59),(R (R (R (R Z5799 u48 48) u107 107) u112 112) u124 124),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z2753⟩,⟨⟨(R u117 Z1056 117),Z3593,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1568,(R (R (R Z5039 u48 48) u112 112) u124 124),Z1568,Z1568⟩,⟨Z2365,(R Z6081 u108 108),Z2365,Z2365⟩,(R u53 Z2817 53)⟩⟩,⟨⟨⟨Z228,(R u57 Z2951 57),Z228,Z228⟩,⟨(R (R Z1336 u89 89) u122 122),Z3783,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u53 Z1885 53),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 (R u53 Z2512 53) 57)⟩,⟨⟨(R u78 Z689 78),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1498 u77 77) u89 89) u125 125),Z3876,(R (R (R Z1498 u77 77) u89 89) u125 125),(R (R (R Z1498 u77 77) u89 89) u125 125)⟩,⟨Z2027,(R (R Z5691 u48 48) u112 112),Z2027,Z2027⟩,(R u53 Z2722 53)⟩,⟨⟨Z888,Z3488,Z888,Z888⟩,⟨Z1539,(R (R (R Z4664 u48 48) u112 112) u124 124),Z1539,Z1539⟩,⟨Z2316,(R (R Z5821 u48 48) u112 112),Z2316,Z2316⟩,(R u53 Z2761 53)⟩,⟨⟨Z1101,Z3620,Z1101,Z1101⟩,⟨(R u91 Z1585 91),(R (R (R Z5150 u48 48) u106 106) u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u78 Z2394 78),(R Z6581 u108 108),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u53 Z2822 53)⟩⟩,⟨⟨⟨(R Z332 u87 87),(R u57 Z2955 57),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1407,Z3808,Z1407,Z1407⟩,⟨(R u117 Z1905 117),(R (R (R Z5571 u48 48) u112 112) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2560⟩,⟨⟨(R u78 (R Z703 u77 77) 78),(R Z3237 u59 59),(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨Z1507,Z3880,Z1507,Z1507⟩,⟨(R u57 Z2086 57),(R (R Z5736 u48 48) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u53 Z2728 53)⟩,⟨⟨Z917,Z3543,Z917,Z917⟩,⟨(R u78 Z1543 78),(R (R Z4668 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2321,(R (R (R Z5842 u48 48) u112 112) u127 127),Z2321,Z2321⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z1151,Z3713,Z1151,Z1151⟩,⟨Z1640,(R (R (R Z5240 u48 48) u87 87) u112 112),Z1640,Z1640⟩,⟨Z2413,(R Z7481 u108 108),Z2413,Z2413⟩,(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 Z2926 57),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u120 Z1223 120),Z3738,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1712,(R (R Z5345 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2418,(R Z7788 u108 108),Z2418,Z2418⟩⟩,⟨⟨Z440,(R u57 (R u53 Z3122 53) 57),Z440,Z440⟩,⟨Z1432,Z3837,Z1432,Z1432⟩,⟨Z1945,(R (R Z5632 u48 48) u112 112),Z1945,Z1945⟩,(R (R Z2611 u113 113) u122 122)⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z3317,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1530,Z3885,Z1530,Z1530⟩,⟨Z2160,(R (R (R (R Z5771 u48 48) u106 106) u112 112) u124 124),Z2160,Z2160⟩,(R u117 Z2744 117)⟩,⟨⟨(R u53 Z1027 53),Z3570,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1555,(R (R Z5005 u48 48) u112 112),Z1555,Z1555⟩,⟨Z2348,(R (R (R (R Z5851 u48 48) u112 112) u124 124) u127 127),Z2348,Z2348⟩,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u57 Z2948 57),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1253 57),Z3763,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1871,(R (R (R Z5402 u48 48) u112 112) u127 127),Z1871,Z1871⟩,Z2442⟩,⟨⟨Z493,Z3183,Z493,Z493⟩,⟨Z1473,Z3866,Z1473,Z1473⟩,⟨Z1974,(R (R (R Z5637 u48 48) u112 112) u127 127),Z1974,Z1974⟩,Z2681⟩,⟨⟨(R u1 Z814 1),Z3357,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1536 78),(R (R (R Z4661 u48 48) u112 112) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2245,(R (R (R Z5800 u48 48) u107 107) u112 112),Z2245,Z2245⟩,(R u53 Z2758 53)⟩,⟨⟨(R u117 Z1058 117),Z3594,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1569,(R (R Z5040 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2382,(R (R Z6273 u77 77) u108 108),Z2382,Z2382⟩,(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u78 Z274 78),(R u57 Z2952 57),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3799,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u53 Z1888 53),(R (R Z5559 u48 48) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 (R u53 Z2518 53) 57)⟩,⟨⟨(R u78 Z691 78),(R (R Z3208 u125 125) u128 128),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1500,Z3877,Z1500,Z1500⟩,⟨(R u120 Z2059 120),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u53 Z2724 53)⟩,⟨⟨Z901,Z3531,Z901,Z901⟩,⟨(R u78 Z1540 78),(R (R Z4665 u48 48) u112 112),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2318,(R (R (R Z5822 u48 48) u112 112) u127 127),Z2318,Z2318⟩,(R u53 Z2762 53)⟩,⟨⟨Z1123,Z3675,Z1123,Z1123⟩,⟨(R u91 Z1591 91),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6673 u108 108),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R u57 Z2956 57),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1410,Z3809,Z1410,Z1410⟩,⟨(R u117 Z1911 117),(R (R Z5591 u48 48) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2581⟩,⟨⟨Z705,(R u64 Z3265 64),Z705,Z705⟩,⟨Z1509,Z3881,Z1509,Z1509⟩,⟨(R u57 Z2089 57),(R (R (R Z5737 u48 48) u112 112) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u4 Z973 4),Z3550,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1544,(R (R (R Z4669 u48 48) u112 112) u127 127),Z1544,Z1544⟩,⟨(R (R (R Z2344 u77 77) u105 105) u125 125),(R (R (R (R Z5844 u48 48) u112 112) u115 115) u124 124),(R (R (R Z2344 u77 77) u105 105) u125 125),(R (R (R Z2344 u77 77) u105 105) u125 125)⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z1153,Z3719,Z1153,Z1153⟩,⟨(R Z1654 u128 128),(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2414,(R Z7692 u108 108),Z2414,Z2414⟩,(R (R u120 Z2909 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 Z2927 57),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u120 Z1226 120),Z3739,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1729,(R (R (R Z5375 u48 48) u106 106) u112 112),Z1729,Z1729⟩,Z2419⟩,⟨⟨Z450,(R u57 (R u53 Z3123 53) 57),Z450,Z450⟩,⟨Z1447,Z3839,Z1447,Z1447⟩,⟨Z1949,(R (R (R Z5633 u48 48) u112 112) u115 115),Z1949,Z1949⟩,Z2623⟩,⟨⟨(R u78 Z787 78),Z3337,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1533,Z3886,Z1533,Z1533⟩,⟨Z2161,(R (R (R Z5772 u48 48) u106 106) u112 112),Z2161,Z2161⟩,(R u117 Z2745 117)⟩,⟨⟨(R u53 Z1032 53),Z3589,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1557,(R (R (R Z5014 u48 48) u106 106) u112 112),Z1557,Z1557⟩,⟨Z2353,(R (R (R Z5852 u48 48) u112 112) u127 127),Z2353,Z2353⟩,(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R u57 Z2949 57),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u57 Z1254 57),Z3780,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u53 Z1874 53),(R (R Z5514 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1495 u89 89) u125 125),Z3873,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z1975,(R (R (R Z5665 u48 48) u106 106) u112 112),Z1975,Z1975⟩,(R Z2691 u56 56)⟩,⟨⟨Z864,Z3465,Z864,Z864⟩,⟨Z1537,(R (R (R Z4662 u48 48) u112 112) u124 124),Z1537,Z1537⟩,⟨Z2295,(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),Z2295,Z2295⟩,(R u53 Z2759 53)⟩,⟨⟨Z1098,Z3595,Z1098,Z1098⟩,⟨Z1573,(R (R (R Z5041 u48 48) u112 112) u127 127),Z1573,Z1573⟩,⟨(R u78 Z2383 78),(R Z6329 u108 108),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u53 Z2820 53)⟩⟩,⟨⟨⟨Z281,(R u57 Z2953 57),Z281,Z281⟩,⟨(R u91 (R Z1388 u89 89) 91),Z3803,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u53 Z1891 53),(R (R (R Z5569 u48 48) u112 112) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 (R u53 Z2524 53) 57)⟩,⟨⟨(R u78 Z693 78),(R (R Z3209 u122 122) u125 125),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1501,Z3878,Z1501,Z1501⟩,⟨(R u120 Z2072 120),(R (R Z5725 u48 48) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u53 Z2725 53)⟩,⟨⟨Z908,Z3534,Z908,Z908⟩,⟨Z1541,(R (R Z4666 u48 48) u112 112),Z1541,Z1541⟩,⟨Z2319,(R (R (R Z5840 u48 48) u112 112) u124 124),Z2319,Z2319⟩,(R u53 Z2763 53)⟩,⟨⟨Z1126,Z3677,Z1126,Z1126⟩,⟨Z1606,(R (R Z5176 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2401,(R Z7028 u108 108),Z2401,Z2401⟩,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R u64 Z3070 64),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1421 91),Z3830,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z1924,(R (R (R Z5610 u48 48) u106 106) u112 112),Z1924,Z1924⟩,Z2582⟩,⟨⟨Z710,(R u64 Z3268 64),Z710,Z710⟩,⟨Z1511,Z3882,Z1511,Z1511⟩,⟨(R u57 Z2095 57),(R (R (R (R Z5754 u48 48) u106 106) u107 107) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u4 Z986 4),Z3563,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u78 Z1545 78),(R (R (R Z4671 u48 48) u112 112) u127 127),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2345 u77 77) u125 125),(R (R (R Z5845 u48 48) u112 112) u115 115),(R (R Z2345 u77 77) u125 125),(R (R Z2345 u77 77) u125 125)⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z1182,Z3733,Z1182,Z1182⟩,⟨(R Z1655 u128 128),(R (R (R (R Z5295 u48 48) u87 87) u112 112) u124 124),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2415,(R Z7736 u108 108),Z2415,Z2415⟩,(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 Z2928 57),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u120 Z1228 120),Z3741,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1765,(R (R (R Z5400 u48 48) u112 112) u124 124),Z1765,Z1765⟩,Z2420⟩,⟨⟨Z456,Z3158,Z456,Z456⟩,⟨Z1469,Z3841,Z1469,Z1469⟩,⟨Z1971,(R (R (R Z5635 u48 48) u112 112) u124 124),Z1971,Z1971⟩,Z2666⟩,⟨⟨(R u78 Z796 78),Z3339,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u78 Z1534 78),(R (R Z4441 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2210 u59 59),(R (R (R (R Z5773 u48 48) u106 106) u112 112) u127 127),(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u53 Z1038 53),Z3591,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1567,(R (R Z5029 u48 48) u112 112),Z1567,Z1567⟩,⟨Z2354,(R Z6009 u108 108),Z2354,Z2354⟩,(R u117 Z2789 117)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R u57 Z2950 57),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1310,Z3782,Z1310,Z1310⟩,⟨(R u53 Z1879 53),(R (R Z5535 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨⟨Z615,(R (R (R Z3206 u122 122) u125 125) u128 128),Z615,Z615⟩,⟨(R (R (R Z1496 u77 77) u89 89) u125 125),Z3875,(R (R (R Z1496 u77 77) u89 89) u125 125),(R (R (R Z1496 u77 77) u89 89) u125 125)⟩,⟨Z2026,(R (R (R Z5690 u48 48) u112 112) u124 124),Z2026,Z2026⟩,(R (R (R Z2716 u100 100) u115 115) u124 124)⟩,⟨⟨Z882,Z3469,Z882,Z882⟩,⟨(R u78 Z1538 78),(R (R (R Z4663 u48 48) u112 112) u124 124),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2310,(R (R (R Z5820 u48 48) u112 112) u124 124),Z2310,Z2310⟩,(R u53 Z2760 53)⟩,⟨⟨Z1099,Z3596,Z1099,Z1099⟩,⟨(R u91 Z1580 91),(R (R Z5120 u48 48) u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u78 Z2384 78),(R Z6549 u108 108),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u53 Z2821 53)⟩⟩,⟨⟨⟨Z301,(R u57 Z2954 57),Z301,Z301⟩,⟨Z1394,Z3806,Z1394,Z1394⟩,⟨(R u117 Z1900 117),(R (R Z5570 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 (R u53 Z2525 53) 57)⟩,⟨⟨(R u78 Z698 78),(R u64 Z3221 64),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1505,Z3879,Z1505,Z1505⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R (R Z5735 u48 48) u112 112) u124 124),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u53 Z2726 53)⟩,⟨⟨Z914,Z3540,Z914,Z914⟩,⟨(R u78 Z1542 78),(R (R Z4667 u48 48) u112 112),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2320,(R (R Z5841 u48 48) u112 112),Z2320,Z2320⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z1128,Z3710,Z1128,Z1128⟩,⟨(R u64 Z1615 64),(R (R (R Z5177 u48 48) u112 112) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2412,(R Z7418 u108 108),Z2412,Z2412⟩,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u68 Z366 68),(R u57 (R u53 Z3110 53) 57),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1423 91),Z3833,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z1929,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1929,Z1929⟩,Z2585⟩,⟨⟨Z728,(R u64 Z3271 64),Z728,Z728⟩,⟨Z1528,Z3883,Z1528,Z1528⟩,⟨Z2157,(R (R (R Z5761 u48 48) u106 106) u112 112),Z2157,Z2157⟩,(R u53 Z2736 53)⟩,⟨⟨(R u68 Z1012 68),Z3566,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u78 Z1546 78),(R (R (R Z4672 u48 48) u112 112) u127 127),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R (R Z2346 u77 77) u105 105) u125 125),(R (R (R (R Z5846 u48 48) u112 112) u115 115) u127 127),(R (R (R Z2346 u77 77) u105 105) u125 125),(R (R (R Z2346 u77 77) u105 105) u125 125)⟩,(R u117 Z2784 117)⟩,⟨⟨Z1184,Z3735,Z1184,Z1184⟩,⟨(R Z1656 u128 128),(R (R (R Z5296 u48 48) u87 87) u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2416,(R Z7760 u108 108),Z2416,Z2416⟩,(R u57 Z2917 57)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9783 ok9783)
