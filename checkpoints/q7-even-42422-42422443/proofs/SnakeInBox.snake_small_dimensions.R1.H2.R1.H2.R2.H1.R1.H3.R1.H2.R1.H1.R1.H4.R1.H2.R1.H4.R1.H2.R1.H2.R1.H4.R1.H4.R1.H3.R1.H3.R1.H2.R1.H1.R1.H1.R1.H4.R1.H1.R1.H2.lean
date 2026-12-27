import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 1153040263674527792) (lf 90117)) (node (lf 11476967587) (lf 9298167914032467279916) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 1022425976996937748) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307497435301) (lf 8559964871516177481748) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2885787659) (lf 3391851) (lf 17181573200) (lf 2885787659)) (node (lf 12550774955) (lf 1008906378532208694) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 1044959919931719728) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 1153049057888632852) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 13691297868) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 125358687682646) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530389) (lf 81373255860236) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783927) (lf 8560145018799807512602) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698373275) (lf 1026940570734198874) (lf 14698373275) (lf 14698373275)) (node (lf 12416639129) (lf 9371927890719907987540) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 8191020979543525720078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 1153018272636338212) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3490125) (lf 122058139484216) (lf 1335435)) (node (lf 125905692598437) (lf 119858445107246) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 15234940950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1153009475469443092) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 126456320278586) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104501263) (lf 1022435875822960708) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718439) (lf 8560027923010472411158) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253525) (lf 14630469639) (lf 1253525) (lf 1253525)) (node (lf 1466515) (lf 126459138850916) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 7305631306099873546252) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753998905528) (lf 8560027928508030550048) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 87971266199692) (lf 138547525812336) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224227824150620029082) (lf 8486529214475047567450) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321431) (lf 7674566188674247294990) (lf 15101321431) (lf 15101321431)) (node (lf 3326223) (lf 96768163708966) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3227993) (lf 8191291221909447508030) (lf 319495)) (node (lf 8486285992611741450374) (lf 1144009971320078382) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 1022435873407041568) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 8191147083631627206676) (lf 909387) (lf 909387))) (node (node (lf 11745239183) (lf 1105925) (lf 11745239183) (lf 11745239183)) (node (lf 8707709976289488437388) (lf 9371954898024021098554) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192721) (lf 1044959922079203408) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 7674701301061115166742) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 16912449541) (lf 1677910037) (lf 1677910037)) (node (lf 103366442500244) (lf 8412670172889455689804) (lf 103366442500244) (lf 103366442500244)) (node (lf 53332287348761) (lf 96766418878476) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347516) (lf 7969822190140798730272) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819062935) (lf 837764096207568940) (lf 12819062935) (lf 12819062935)) (node (lf 1564735) (lf 1022408384273760268) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 8560081961807954444302) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 1153040263003439142) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3514795) (lf 7969930297422576746566) (lf 1384583)) (node (lf 11879653543) (lf 8264979114614571089974) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 1022413883576811558) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 108861583835156) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 12214919222) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155279) (lf 15033172046) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916739) (lf 5903597691702104670220) (lf 14295916739) (lf 14295916739)) (node (lf 1126035161941164210) (lf 17181098006) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14563942553) (lf 9060614222) (lf 14563942553) (lf 14563942553)) (node (lf 135801968320663) (lf 1135024762163740750) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 1153035863212032012) (lf 15101272265) (lf 15101272265)) (node (lf 141304358887615) (lf 7969930276531855818784) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 158331889188880) (lf 8265060173910305767468) (lf 158331889188880) (lf 158331889188880)) (node (lf 1597507) (lf 1022408384407977998) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 1153035863346249742) (lf 827491) (lf 827491)) (node (lf 3391789) (lf 107763951239216) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 1153043562209460272) (lf 548875)) (node (lf 8338730055520019054755) (lf 9372080991117006307372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 1022439171136667668) (lf 125908377182403) (lf 125908377182403)) (node (lf 1062975421309026468) (lf 6789095454835348815892) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403029131) (lf 3285391) (lf 1153043564893814872) (lf 10403029131)) (node (lf 11745452171) (lf 963870383332311094) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 936849884207251512) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 7305604289999667413014) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161207443) (lf 1089614) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526737) (lf 139652339056726) (lf 97318524526737) (lf 97318524526737)) (node (lf 972894631594852500) (lf 5903633720499123699724) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17249001705) (lf 8560226083593100328986) (lf 17249001705) (lf 17249001705))) (node (node (lf 14698373275) (lf 1135026961925505114) (lf 14698373275) (lf 14698373275)) (node (lf 34638710399003) (lf 9371927891819419615318) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 6493929531958414721038) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 1153029267752779812) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 107764756545596) (lf 7158066364012550996100)) (node (lf 1368103) (lf 11677859886) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 1022407285701640218) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960214593576) (lf 1153011674492731412) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13758472331) (lf 3416479) (lf 13758472331) (lf 13758472331)) (node (lf 95119232770189) (lf 918836583800078394) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 140752723673156) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722499121) (lf 1153012774138593302) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10256632912558071889926) (lf 15033491552) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12550824099) (lf 15435956326) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 8560009903114404757516) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 1153012774809681952) (lf 1040507) (lf 1040507))) (node (node (lf 103364831641740) (lf 6862972516317008347180) (lf 103364831641740) (lf 103364831641740)) (node (lf 1548349) (lf 9298194964217533874272) (lf 1548349) (lf 1548349)) (node (lf 17114587355) (lf 6494001589552452780046) (lf 17114587355) (lf 17114587355)) (node (lf 3277077) (lf 8560118003799113007142) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3359067) (lf 122058542137406) (lf 1368199)) (node (lf 1384489) (lf 963865985285799982) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1044959918857977888) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 101165002326036) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 11543085061) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 116561923440716) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159329734856) (lf 1022439175700070488) (lf 123159329734856) (lf 123159329734856)) (node (lf 811059) (lf 107762206408726) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 17046741118) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 981896876469731404) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438467608) (lf 7674674273965792755724) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153060609606910140) (lf 7674701306558673305632) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14966841499) (lf 11543363628) (lf 14966841499) (lf 14966841499)) (node (lf 69823216672815) (lf 1022425976460066828) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 8560117990604973473806) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326241) (lf 1153049059096592422) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384581) (lf 3457381) (lf 1153035867104346182) (lf 1384581)) (node (lf 12416524453) (lf 116560447045686) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 1022425978204897318) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 7969930269934786052116) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 981884783251111990) (lf 14026940557) (lf 14026940557)) (node (lf 96218744414351) (lf 16912449614) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 7674485122781442850828) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 8560009910810986151962) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707987) (lf 1026937272333533268) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 1144034160575987790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844703002698) (lf 127552744914956) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099734106302) (lf 1153035864554209312) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1297089471455625232) (lf 9371864818334892130348) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161584323) (lf 1022425976594284558) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 17181032462) (lf 1876195) (lf 1876195)) (node (lf 3457327) (lf 108863462883376) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 7674728341350577111096) (lf 1138821)) (node (lf 10773348921001831055364) (lf 102266258800686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377247941) (lf 1022401787874983958) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 6051252713483388846100) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350187) (lf 9372080996614564446262) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062963875027697804) (lf 140754334187576) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211023) (lf 7305631311597431685142) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 14228168788) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 14630649946) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 8191029985643268849676) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577798329) (lf 17181130778) (lf 16577798329) (lf 16577798329))) (node (node (lf 10403094669) (lf 123154362925152) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665754) (lf 8486529212276024311894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938767) (lf 8559964868217642598414) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 8560226089090658467876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3391829) (lf 8560262131081817030716) (lf 565253)) (node (lf 88859811120682653817520134) (lf 8265060175009817395246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789254) (lf 1022407286104293408) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638241481) (lf 1153012774004375572) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758734477) (lf 3539325) (lf 13758734477) (lf 13758734477)) (node (lf 130304812916909) (lf 102262098214970) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434569) (lf 1022439174492110918) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225344864161882050265136) (lf 96767089967126) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268893331) (lf 15301927012) (lf 10268893331) (lf 10268893331)) (node (lf 12685041829) (lf 17046683760) (lf 12685041829) (lf 12685041829)) (node (lf 8191327264458147414166) (lf 1153011673955860492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 7674638256163890004000) (lf 2089211) (lf 2089211))) (node (node (lf 14966595739) (lf 8486285994806401679404) (lf 14966595739) (lf 14966595739)) (node (lf 1548475) (lf 9372081023002843512934) (lf 1548475) (lf 1548475)) (node (lf 53332690018385) (lf 1153012773601722382) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 8560145025396877279270) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335889) (lf 3490139) (lf 7674737355146901635140) (lf 335889)) (node (lf 7046766631) (lf 9371927869829187059758) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 1022421580024102948) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 7674701299961603538964) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 94565516541959) (lf 2214731789) (lf 2214731789)) (node (lf 34637770711055) (lf 125358016593996) (lf 34637770711055) (lf 34637770711055)) (node (lf 123159329702032) (lf 15571116136) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023635) (lf 7969930271034297679894) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 963882479503720524) (lf 5972959257) (lf 5972959257)) (node (lf 30239992635415) (lf 1144026463994773580) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 104463000387596) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902529118) (lf 7674728328156437577760) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966841487) (lf 123156845821996) (lf 14966841487) (lf 14966841487)) (node (lf 12819325103) (lf 1022439170599796748) (lf 12819325103) (lf 12819325103)) (node (lf 141302345441441) (lf 8560145012202737745934) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260709) (lf 1153022671488221232) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646737) (lf 3424615) (lf 1153043563685855302) (lf 1646737)) (node (lf 15637881001) (lf 125356540198966) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1044959919260631078) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 1153035863748902932) (lf 8389501029) (lf 8389501029))) (node (node (lf 7674638256168252850316) (lf 1035927978913873974) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781442908838841073806) (lf 123159530176596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 5903624713299868942348) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 7674638252865355120666) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270064576834265098) (lf 1008923973335646294) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1405154423445192728) (lf 1135030259721961550) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 104576584825607806998102042) (lf 5534689832924518449166) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067233) (lf 127554087092256) (lf 17249067233) (lf 17249067233))) (node (node (lf 1843361) (lf 954857686519414828) (lf 1843361) (lf 1843361)) (node (lf 8338874188302428700867) (lf 1044959917650018318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069)) (node (lf 3473719) (lf 7969930285327948841008) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 114361557975096) (lf 1204359)) (node (lf 11611185315) (lf 112161863598126) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 1022420479572934678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394310) (lf 7674566191972782178324) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350157) (lf 117660227125306) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 1022431477373730878) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927727) (lf 8560009908611962896406) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243039678253408260) (lf 14362386518) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 3959873587) (lf 126458870415456) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 6493947545257412608012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248755897) (lf 6789140497428692369440) (lf 17248755897) (lf 17248755897))) (node (node (lf 12684894357) (lf 1035953267681312868) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559963) (lf 1144031961552912470) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 6789095451536813932558) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 17181212708) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3408215) (lf 108864402407486) (lf 1613957)) (node (lf 127005338427555) (lf 1008901980485697582) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 1022421579755667488) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 7305703368091958116372) (lf 893027) (lf 893027))) (node (node (lf 9961593089371192508422) (lf 3441023) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709976289488486564) (lf 9298122885732774887482) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 13959454800) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 101165136543766) (lf 974965) (lf 974965))) (node (node (lf 14429642899) (lf 917509) (lf 14429642899) (lf 14429642899)) (node (lf 12685090965) (lf 1026932871938031692) (lf 12685090965) (lf 12685090965)) (node (lf 9076798001593970114710) (lf 7010555458514021908492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756268) (lf 8560081971703559094304) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819112079) (lf 100067101294636) (lf 12819112079) (lf 12819112079)) (node (lf 1548461) (lf 1022399588180606988) (lf 1548461) (lf 1548461)) (node (lf 1585320401457315920) (lf 7674638246268285353998) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326231) (lf 114360350015526) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598057) (lf 3408225) (lf 1153035866970128452) (lf 598057)) (node (lf 3825606697) (lf 9371954891426951331886) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 15235055652) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 107762072190996) (lf 1958091) (lf 1958091))) (node (node (lf 5436088337) (lf 963865986829303854) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510375) (lf 139651667968076) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107603027) (lf 1044959923018727518) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 8560262110191096102934) (lf 2056371) (lf 2056371))) (node (node (lf 12416393367) (lf 116557292929102) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 1144030862041055310) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272277) (lf 8560172032700990390284) (lf 15101272277) (lf 15101272277)) (node (lf 115457101795695841518534718) (lf 7969885240535582031904) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999903581619568782) (lf 138550008840236) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 140200551833775) (lf 1022398488803180558) (lf 140200551833775) (lf 140200551833775)) (node (lf 1153045214564909216) (lf 1153030365788028942) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227943) (lf 104465416306736) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7379454317793767374980) (lf 3211625) (lf 8560262142076933308496) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 139650191573046) (lf 3959791659) (lf 3959791659)) (node (lf 100344827885064449117683724) (lf 1022431476434206768) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389500973) (lf 122055723565076) (lf 8389500973) (lf 8389500973))) (node (node (lf 3422724115) (lf 12482723847) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 7231790286609372577804) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023639) (lf 7674674281662374150170) (lf 2023639) (lf 2023639))) (node (node (lf 1794203) (lf 1135024762768031830) (lf 1794203) (lf 1794203)) (node (lf 12416639145) (lf 139646433361998) (lf 12416639145) (lf 12416639145)) (node (lf 1126021967331868874) (lf 6789068429939049660430) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195139) (lf 7010555471708161441828) (lf 3195139) (lf 3195139))) (node (node (lf 15100813457) (lf 8265123224305089069100) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 1022405086275698708) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598382910851810972958756) (lf 7305586274501646270484) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277113) (lf 1153035865627951152) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 122057602613296) (lf 90119)) (node (lf 12013838499) (lf 1026915280557473836) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 1022431474555158548) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062977070778040516) (lf 1153003977911222292) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 5033271307) (lf 3441003) (lf 1153043564356943952) (lf 5033271307)) (node (lf 11611234443) (lf 100063074959414) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 140752723509296) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 6051225692985136201750) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161191059) (lf 13690830855) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672337) (lf 126458199326806) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 8559955859918876213260) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 7969930273233320935450) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 1026940570868416602) (lf 12550627475) (lf 12550627475)) (node (lf 1515689) (lf 9371972926716181774420) (lf 1515689) (lf 1515689)) (node (lf 1826911) (lf 8559955861018387841038) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 101166076067876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3359055) (lf 127555697705016) (lf 1597579)) (node (lf 15369314469) (lf 123156980039726) (lf 15369314469) (lf 15369314469)) (node (lf 98531217785703672605851654) (lf 1022439171270885398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 6493992585651732906004) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238057828838834188) (lf 12483166266) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465414) (lf 15235317828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 7305658333195195957270) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295441557) (lf 14630838362) (lf 14295441557) (lf 14295441557)) (node (lf 12550856883) (lf 15301738596) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 7674566187574735667212) (lf 119311441748119) (lf 119311441748119)) (node (lf 135255501242552) (lf 1153011675298037792) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 103364831690900) (lf 139646903238768) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227824150619963546) (lf 9371981937213971415130) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114603743) (lf 87970459942926) (lf 17114603743) (lf 17114603743)) (node (lf 3178773) (lf 8560081975002093977638) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3277145) (lf 8560226103384309628990) (lf 581639)) (node (lf 8486322021408760414342) (lf 9298113871936450363438) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 10738229280) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 8560081965106489327636) (lf 909355) (lf 909355))) (node (node (lf 11745222795) (lf 9060614149) (lf 11745222795) (lf 11745222795)) (node (lf 1433647) (lf 1144016568390123578) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 140751447810128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 104463671476246) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 16912523388) (lf 2214797335) (lf 2214797335)) (node (lf 101167016476820) (lf 9298113888429124780108) (lf 101167016476820) (lf 101167016476820)) (node (lf 53332287332377) (lf 8191147079233580695564) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436585663037500) (lf 101165807632416) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14966546583) (lf 9297996777246626889772) (lf 14966546583) (lf 14966546583)) (node (lf 34638576148527) (lf 1022413881831981068) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345490649) (lf 1153018271159943182) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211553) (lf 122056931524646) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3375461) (lf 114362497499206) (lf 1646727)) (node (lf 12416524455) (lf 9297996782744185028662) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1022418281623388198) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 8191246162823429537812) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 918834388467810358) (lf 14026940559) (lf 14026940559)) (node (lf 131404458762415) (lf 15301640270) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 6124958620587021942796) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 1153043560464629782) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 138547525812302) (lf 14564139161) (lf 14564139161)) (node (lf 7010591510958326464662) (lf 1144031961552699470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 118756651761676) (lf 15101272217) (lf 15101272217)) (node (lf 141304358756543) (lf 114359947362336) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1297089471455625232) (lf 8486421102795223040044) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4765294659) (lf 1022413881966198798) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 118756785979406) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 8560172052492199690288) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 1153049059767681072) (lf 286739)) (node (lf 1351717) (lf 100067235512366) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1044959918052671508) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 7305604288900155785236) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3375473) (lf 127558247841886) (lf 11476770955)) (node (lf 12550758563) (lf 8486484158687564480566) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697860) (lf 1022431476971077688) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 8559982887014198624278) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 638983) (lf 12013756563) (lf 12013756563)) (node (lf 797232803100295312) (lf 123159932829786) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 117112082825364) (lf 6493929530858903093260) (lf 117112082825364) (lf 117112082825364)) (node (lf 17249001689) (lf 1153035864151556122) (lf 17249001689) (lf 17249001689))) (node (node (lf 10805797013) (lf 1026943867054456839) (lf 10805797013) (lf 10805797013)) (node (lf 33539064422427) (lf 1008923971792142422) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690001999) (lf 7305586271203111387150) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 7674737337554715590692) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3490127) (lf 7969930291925018607676) (lf 106501)) (node (lf 56628540203047) (lf 138550143057966) (lf 56628540203047) (lf 56628540203047)) (node (lf 963880284776317062) (lf 1022408385213284378) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257893) (lf 7674593213570546450452) (lf 15638257893) (lf 15638257893))) (node (node (lf 11611021453) (lf 3441021) (lf 11611021453) (lf 11611021453)) (node (lf 103915728511141) (lf 8265060181606887161914) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1022431477910601798) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 6789194535126662774806) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777027746147745798) (lf 15301640197) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 138553901154406) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1153009474932572172) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 6789194540624220913696) (lf 1007707) (lf 1007707))) (node (node (lf 10805797015) (lf 95669054717996) (lf 10805797015) (lf 10805797015)) (node (lf 68723570860077) (lf 1135030259722092640) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114587351) (lf 7305658328797149446158) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 1153022670817132582) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3391835) (lf 127556100358206) (lf 1630343)) (node (lf 2751782949) (lf 8265123225404600696878) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 140752723378208) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 8560117993903508357140) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 11543814188) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994319) (lf 117661435084876) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229187940496) (lf 1044959922616074328) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 679987) (lf 7674737329858134196246) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 17046683655) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 9371954907919625748556) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210304249880) (lf 101164465455116) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140754468946108) (lf 104464342564896) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12819030159) (lf 116559775957036) (lf 12819030159) (lf 12819030159)) (node (lf 105015911309487) (lf 1022431474018287628) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345490593) (lf 1153022669206519822) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178789) (lf 7674674293757002055728) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646725) (lf 3506533) (lf 8560262136579375169606) (lf 1646725)) (node (lf 15637749925) (lf 117659958689846) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 1022431475763118118) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 114359142055956) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 981884783385329718) (lf 11879587985) (lf 11879587985)) (node (lf 105015105872015) (lf 17046683726) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 1152999579327774732) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 8560027925209495666714) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707979) (lf 1135023663390621780) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076653869361651826838) (lf 1026943867054456910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844703002650) (lf 17181016076) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445881521099733975230) (lf 118757993938976) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1297089471455625232) (lf 1008900880974069804) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 1022431474152505358) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 1153043559927758862) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 8191246178216592326704) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 7674737348549831868472) (lf 1335429)) (node (lf 10773348923200854310916) (lf 8264979110216524578862) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 1022405086409916438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563297027211302) (lf 6493974571253223391252) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 112162668904506) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1022421581634715708) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 7674566193072293806102) (lf 7584210991) (lf 7584210991))) (node (node (lf 1243006692703223812) (lf 14227767303) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 97318457376912) (lf 138553095848026) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775720983) (lf 8559964867118130970636) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577667257) (lf 1153049058291286042) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684845205) (lf 1135030260326170720) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550600218) (lf 9298194958719975735382) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451415) (lf 1153003977508569102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 1153035864822644772) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3424597) (lf 17181409340) (lf 1155205)) (node (lf 100616656707747) (lf 9298077843139431333934) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035945575395639430) (lf 1022408385615937568) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241449) (lf 6789194534027151147028) (lf 15638241449) (lf 15638241449))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 1135009369000886330) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 1044959921408114758) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 1153018271696814102) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12282175639) (lf 15435874309) (lf 12282175639) (lf 12282175639)) (node (lf 12685041813) (lf 139654889193596) (lf 12685041813) (lf 12685041813)) (node (lf 9076798002144061571222) (lf 6494001588452941152268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 7969786161343779700768) (lf 2056411) (lf 2056411))) (node (node (lf 10805764239) (lf 9297942734051098345516) (lf 10805764239) (lf 10805764239)) (node (lf 16980091067) (lf 1144052852273938544) (lf 16980091067) (lf 16980091067)) (node (lf 53332690018337) (lf 6789194530728616263694) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227927) (lf 1153025969352065062) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598033) (lf 3539291) (lf 8560181070686570725444) (lf 598033)) (node (lf 3288670245) (lf 8486511175887282241582) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1022424878559035428) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 104463537258516) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 1135001673158066220) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 126457528238156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008921229187940496) (lf 2097251) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023603) (lf 114359276273686) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 981896878013235276) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 9372081008709192351820) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 1153025967607234572) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 107762877497376) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 855771900466610318) (lf 125355869110316) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 140200551866543) (lf 1044959917515800588) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345375905) (lf 1153025967741452302) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309861) (lf 103365904662576) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384601) (lf 3457383) (lf 1153049061244076102) (lf 1384601)) (node (lf 8560118009301034123428) (lf 126456051843126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 1022421580829409328) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 118757188632596) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 100064484524086) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651726) (lf 125358553464916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972254741) (lf 6051198665889813790732) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 96767358402586) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 1026938371845161046) (lf 1269907) (lf 1269907)) (node (lf 1405154423445192728) (lf 1144037459110920270) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610245066907) (lf 5682263785514463297550) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249050849) (lf 17181179936) (lf 17249050849) (lf 17249050849))) (node (node (lf 15100813465) (lf 9298113870836938735660) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 140752723230734) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 6051207677487115059220) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178809) (lf 114361021104176) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 8191291218610912624696) (lf 1335431)) (node (lf 125905692565667) (lf 11677581358) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 1022425977131155478) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870068535266394278) (lf 7969714097152671875092) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 119859250413626) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 15235268670) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 1153009475603660822) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220755) (lf 14362402902) (lf 1220755) (lf 1220755)) (node (lf 1499315) (lf 15033303136) (lf 1499315) (lf 1499315)) (node (lf 103367511432038939215151126) (lf 6789095450437302304780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15638143161) (lf 7305649331493499338784) (lf 15638143161) (lf 15638143161))) (node (node (lf 12684894349) (lf 1135032459483644004) (lf 12684894349) (lf 12684894349)) (node (lf 103916399648923) (lf 1008926170815397978) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862875) (lf 7674539167076483022862) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 1153049058962374692) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1153030369009254462) (lf 1105927)) (node (lf 127005875298467) (lf 1035923578652573742) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286983) (lf 1022424878290599968) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 7674638249566820237332) (lf 893003) (lf 893003))) (node (node (lf 81605370723237347941498886) (lf 3473791) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707655931444491223180) (lf 9298140900131284402234) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 15235416144) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 8560117995003019984918) (lf 958563) (lf 958563))) (node (node (lf 118209782145171) (lf 1089648) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416491669) (lf 112157702864972) (lf 12416491669) (lf 12416491669)) (node (lf 1777753) (lf 7231916387398939181068) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 1153018272367902752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966595727) (lf 7527091331768779194412) (lf 14966595727) (lf 14966595727)) (node (lf 16980091053) (lf 1022401787203895308) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315872) (lf 7969786151448175050766) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162395) (lf 8560226090190170095654) (lf 3162395) (lf 3162395)))) (node (node (node (lf 79791760605869320014184452) (lf 3440993) (lf 122058944790596) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 9298194936729743179822) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 1022439172210409508) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 1153029266679037972) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 837769595174993974) (lf 5436219409) (lf 5436219409)) (node (lf 97318524510351) (lf 14227767374) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 140752723886174) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 1153040261929697302) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 117656670355534) (lf 14563877015) (lf 14563877015)) (node (lf 101717107859607) (lf 981902372551442510) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493337) (lf 7969930265536739541004) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304358953183) (lf 108862389141536) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 999903581619536014) (lf 139649520484396) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 17114325175) (lf 1022399588314824718) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564843680) (lf 7969930266636251168782) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260711) (lf 8560145030894435418160) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138699) (lf 3260777) (lf 1153040265822011472) (lf 1138699)) (node (lf 3959808043) (lf 918834384776822838) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386380) (lf 936845487771353136) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315497005) (lf 127553281785876) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688749) (lf 139652204838996) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308434414017740820) (lf 7305577262904345001996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023607) (lf 8560117997202043240474) (lf 2023607) (lf 2023607))) (node (node (lf 12550627475) (lf 1135024762902249558) (lf 12550627475) (lf 12550627475)) (node (lf 12416639129) (lf 1144052852273938510) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967331868826) (lf 7674512145478718750734) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260675) (lf 7674638258362913259556) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 9298140892434703007788) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1022407285298987028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 7674521155976508391444) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309881) (lf 118759067680816) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 127555160834096) (lf 155659)) (node (lf 11476983971) (lf 9298194935630231552044) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 1022435872601735188) (lf 117111747289283) (lf 117111747289283)) (node (lf 1062977070778040484) (lf 6125012668180596998164) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1812062219) (lf 3457387) (lf 127557845188696) (lf 1812062219)) (node (lf 11745452195) (lf 8486457137089800208438) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 140754334122032) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484269) (lf 6493947550754970746902) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403111059) (lf 13691314252) (lf 10403111059) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 14362214486) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761551708356) (lf 1153002877862707212) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577781943) (lf 114359544709146) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 119855828041818) (lf 14698111123) (lf 14698111123)) (node (lf 1515673) (lf 9372081013107238862932) (lf 1515673) (lf 1515673)) (node (lf 53332690034775) (lf 5903633721598635327502) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 1153024869706203172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3408207) (lf 17181376568) (lf 1335443)) (node (lf 15369347237) (lf 125356003328046) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 1044959918186889238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 7674584206371291693076) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731940491) (lf 3375485) (lf 9731940491) (lf 9731940491)) (node (lf 90673421238059478307602444) (lf 138550948364346) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364581849158054887438) (lf 1022439174357893188) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718383) (lf 7674593214670058078230) (lf 17114718383) (lf 17114718383))) (node (node (lf 1745045) (lf 15033171973) (lf 1745045) (lf 1745045)) (node (lf 12282388643) (lf 138553766936676) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 7969714092754625363980) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753059381432) (lf 7674593220167616217120) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 103364831690892) (lf 139647037456496) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224218816401005428890) (lf 1144034160576168026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612375) (lf 8560009904213916385294) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 1153018272770555942) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3293529) (lf 1153035866567475262) (lf 1171591)) (node (lf 8486322024707362447494) (lf 8043744282121173909550) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973352521) (lf 15235022880) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 1153018271562596372) (lf 811083) (lf 811083))) (node (node (lf 783705509597364358) (lf 783720902222528556) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189349391) (lf 9372080998813587701818) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085556937) (lf 140752723771472) (lf 123709085556937) (lf 123709085556937)) (node (lf 974899) (lf 8560145016600784257046) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 16912539772) (lf 3825410071) (lf 3825410071)) (node (lf 103366039732372) (lf 8486466156383682871372) (lf 103366039732372) (lf 103366039732372)) (node (lf 103971162662587912732344344) (lf 8560081960708442816524) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224653501) (lf 8560118000500578123808) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12819062927) (lf 9371783753541599313964) (lf 12819062927) (lf 12819062927)) (node (lf 69823216705591) (lf 1022420478901846028) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 7674674275065304383502) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 127554489745446) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3391845) (lf 8191291226307494019142) (lf 1187973)) (node (lf 15637749927) (lf 112162400469046) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1022420480646676518) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 8560181044298291658772) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715085) (lf 100064618463286) (lf 10805715085) (lf 10805715085)) (node (lf 131403519221903) (lf 15435874382) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 6493893502061884063756) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 6493974574551758274586) (lf 8389566549) (lf 8389566549))) (node (node (lf 7969822190145161576596) (lf 963886877550231636) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651925158) (lf 119854284357710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8265118743802991411352) (lf 8560262104693537964044) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 140203773386943) (lf 8191291205416773091360) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 158336117121048) (lf 918828889500385324) (lf 158336117121048) (lf 158336117121048)) (node (lf 13356277955) (lf 1022418280012775438) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 122055320911886) (lf 811075) (lf 811075)) (node (lf 3522861) (lf 7674737344151785357360) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 7674701319752812838968) (lf 548883)) (node (lf 10773096719422698307588) (lf 8264961095818015064110) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125907840344261) (lf 140752723279892) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 7674539170375017906196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3408241) (lf 17181687902) (lf 13624254603)) (node (lf 12550758539) (lf 9371954895824997842998) (lf 12550758539) (lf 12550758539)) (node (lf 936861435992506508) (lf 15235219512) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211047) (lf 6493974572352735019030) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 1105998) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409704) (lf 125358956118106) (lf 97318457409704) (lf 97318457409704)) (node (lf 118761551593620) (lf 7674521151578461880332) (lf 118761551593620) (lf 118761551593620)) (node (lf 17249001657) (lf 8560262112390119358490) (lf 17249001657) (lf 17249001657))) (node (node (lf 10805797005) (lf 1035951068658057312) (lf 10805797005) (lf 10805797005)) (node (lf 32439015923739) (lf 9298167937122211463254) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 7674521152677973508110) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 7969930278730879074340) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3342673) (lf 8560226102284798001212) (lf 172037)) (node (lf 88858040197222780681601030) (lf 139649654702126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 10335576090) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257865) (lf 91269397528596) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758505101) (lf 3473789) (lf 13758505101) (lf 13758505101)) (node (lf 97318390243469) (lf 918836586081779770) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 1022435875957178438) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 7674638250666331865110) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546404981246148614) (lf 15301910628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685090995) (lf 139653412798566) (lf 12685090995) (lf 12685090995)) (node (lf 135804250415255) (lf 7674584201973245181964) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 7010555469509138186272) (lf 1007675) (lf 1007675))) (node (node (lf 10805797007) (lf 7822203208151649861676) (lf 10805797007) (lf 10805797007)) (node (lf 173726931304492) (lf 1144037459111051360) (lf 173726931304492) (lf 173726931304492)) (node (lf 1144037465621479638) (lf 91268994875406) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326229) (lf 7674701309857208188966) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139271) (lf 3440987) (lf 17181425726) (lf 139271)) (node (lf 3288670247) (lf 8486484154289517969454) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 140754333990944) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1153022669609173012) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 11543830572) (lf 3288473615) (lf 3288473615)) (node (lf 25841409253391) (lf 119860458373196) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912656949392) (lf 140752723837016) (lf 114912656949392) (lf 114912656949392)) (node (lf 111830139851395718072385586) (lf 108861718052886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 17046757502) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930775) (lf 9298185946023162839116) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509781) (lf 1153022669072302092) (lf 123709622509781) (lf 123709622509781)) (node (lf 139105000063164) (lf 8560145022098342395936) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14966513807) (lf 117659287601196) (lf 14966513807) (lf 14966513807)) (node (lf 12819325111) (lf 1022435872064864268) (lf 12819325111) (lf 12819325111)) (node (lf 141302345441489) (lf 7674701296663068655630) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195173) (lf 101166881374256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253521) (lf 3539301) (lf 122059079008326) (lf 1253521)) (node (lf 12416589993) (lf 119858981978166) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 15235072038) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 8191291198819703324692) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027071633) (lf 1008906381015384118) (lf 14027071633) (lf 14027071633)) (node (lf 7010555477762724118670) (lf 117661971955796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 5534689831825006821388) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 8560036932408750424090) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064574753816586) (lf 981902375437156438) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9076653868811560468630) (lf 1035951066443415630) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844702937114) (lf 1153043559793541132) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9408965512754617893054) (lf 8560262115688654241824) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1319065) (lf 94565516820524) (lf 1319065) (lf 1319065)) (node (lf 14161600707) (lf 1022435872199081998) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 1153049057485979662) (lf 1859779) (lf 1859779)) (node (lf 3260721) (lf 8560181059691454447664) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 108863999754296) (lf 1597573)) (node (lf 10773348923201055662084) (lf 8412553062806469427246) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8412634141899923931268) (lf 1022407285433204758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 6789122476433113088020) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476885643) (lf 3539313) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350181) (lf 12482887738) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963875027648652) (lf 12617277500) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735143) (lf 7969714098252183502870) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182981044251920580612) (lf 14228185172) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97318323159184) (lf 139652607492186) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106488855) (lf 1153003977374351372) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248887001) (lf 6125057710773940551712) (lf 17248887001) (lf 17248887001))) (node (node (lf 12684845197) (lf 1135030260460388448) (lf 12684845197) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 9371981935014948159574) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451407) (lf 6125012664882062114830) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293453) (lf 122056797306916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3473749) (lf 1153049060572987452) (lf 1220741)) (node (lf 100617059377319) (lf 963865983540903982) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 1022413883174158368) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 7010555462912068419604) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 9298113878533520130106) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412305) (lf 972891875365814352) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488242360368) (lf 7674674279463350894614) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14429659287) (lf 15436128358) (lf 14429659287) (lf 14429659287)) (node (lf 12013838485) (lf 981896874993238092) (lf 12013838485) (lf 12013838485)) (node (lf 9076770979996205891734) (lf 7674593209172499939340) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 96767761055776) (lf 2056379) (lf 2056379))) (node (node (lf 12819112087) (lf 9371729710346070769708) (lf 12819112087) (lf 12819112087)) (node (lf 12685107373) (lf 1022395190134030348) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 7010555459613533536270) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 8560181054193896308774) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335897) (lf 3318163) (lf 1153030369411907652) (lf 335897)) (node (lf 3825541157) (lf 1008901981559586862) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1022425978070679588) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 8560145015501272629268) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 11678031918) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169870) (lf 13691125836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 2097379) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 8560226081394077073430) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 1008918475643289676) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 116555749425230) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 7674728317161321299980) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902398014) (lf 8560172043696106668064) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999887088542466190) (lf 126455380754476) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 17114325179) (lf 140752723214348) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564909264) (lf 7674737325460087685134) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162407) (lf 1153024870511509552) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646745) (lf 3506535) (lf 118761215164496) (lf 1646745)) (node (lf 1400875) (lf 12214730806) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 1022425978875985968) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693613) (lf 8560262109091584475156) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 12482723845) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 126458065109076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308436063486623812) (lf 6124985642184786214924) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2089207) (lf 8560081968405024210970) (lf 2089207) (lf 2089207))) (node (node (lf 1269899) (lf 117656670568534) (lf 1269899) (lf 1269899)) (node (lf 1405154423445192728) (lf 1144040757645852750) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610245001371) (lf 6124985643284297842702) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304291885280) (lf 1153043561135718432) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 15100813457) (lf 8265105209906579554348) (lf 15100813457) (lf 15100813457)) (node (lf 46734412161093) (lf 140754333843470) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 6493929535256949604372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211577) (lf 8191291214212866113584) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 8560226100085774745656) (lf 1597575)) (node (lf 15369281699) (lf 116559910174766) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1022431474689376278) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 87970862596116) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90671650296583557193433100) (lf 123157785346106) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784527) (lf 1044959920871243838) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 7674584207470803320854) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295408787) (lf 14630469637) (lf 14295408787) (lf 14295408787)) (node (lf 1532083) (lf 138553498501216) (lf 1532083) (lf 1532083)) (node (lf 103367511432038389123694614) (lf 6493974566855176880140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999036632) (lf 7674584212968361459744) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12684796045) (lf 126452897808486) (lf 12684796045) (lf 12684796045)) (node (lf 105015911211163) (lf 9298167939321234718810) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321435) (lf 6493974567954688507918) (lf 15101321435) (lf 15101321435)) (node (lf 3244303) (lf 6789194543922755797030) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3178841) (lf 7969930293024530235454) (lf 122887)) (node (lf 127005875364007) (lf 95665028448302) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 1022425977802244128) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 7969786154746709934100) (lf 892971) (lf 892971))) (node (node (lf 9961593105863934074886) (lf 3506559) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8707709976289488486540) (lf 1008908578629353530) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 999913473130086480) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 1153022669743390742) (lf 958547) (lf 958547))) (node (node (lf 14429905047) (lf 917511) (lf 14429905047) (lf 14429905047)) (node (lf 12684927125) (lf 1135019264605536332) (lf 12684927125) (lf 12684927125)) (node (lf 53332287348821) (lf 7305703363693911605260) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436586065756220) (lf 7231952427191074488352) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14966841505) (lf 9371765739143089799212) (lf 14966841505) (lf 14966841505)) (node (lf 2072765) (lf 1022405085738827788) (lf 2072765) (lf 2072765)) (node (lf 1585320401457250336) (lf 96766553096206) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244315) (lf 1153035864956862502) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187975) (lf 3473761) (lf 17181474884) (lf 1187975)) (node (lf 7046897705) (lf 9372080992216517935150) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 1044959919126413348) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 7674737328758622568468) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 12214255621) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155303) (lf 14362001486) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 5460875833932270125068) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 122055857782806) (lf 1859763) (lf 1859763))) (node (node (lf 14563877013) (lf 123154228576334) (lf 14563877013) (lf 14563877013)) (node (lf 100617327796375) (lf 1026938369496236110) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 114358605185036) (lf 14564368585) (lf 14564368585)) (node (lf 141304358953151) (lf 8560181050895361425440) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 999903581216882830) (lf 918828887218683948) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 17114325167) (lf 1022405085873045518) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214162190496) (lf 114358739402766) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309863) (lf 1153025970023153712) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006739467) (lf 3309929) (lf 122059750096976) (lf 1006739467)) (node (lf 11745468587) (lf 8486421108292781178934) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 1022435874480783408) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 17181081620) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 954865384510095418) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 119861129461846) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308436063486509076) (lf 7674512144379207122956) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783975) (lf 1153022670011826202) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 1008926172224684122) (lf 12550627467) (lf 12550627467)) (node (lf 1515703) (lf 963886876006727764) (lf 1515703) (lf 1515703)) (node (lf 1126021967331803290) (lf 7969660050658608447502) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3416479) (lf 7969786163542802956324) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 8486511174787770613804) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 1022408384810631188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 7969669061156398088212) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 8191327243009885143088) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286731) (lf 3309885) (lf 17181311024) (lf 286731)) (node (lf 12013854883) (lf 9371981911925203976236) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 15234924564) (lf 125907840311491) (lf 125907840311491)) (node (lf 1044961022799544484) (lf 6493947549655459119124) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9597722763) (lf 3506539) (lf 17181638744) (lf 9597722763)) (node (lf 12550791339) (lf 8486466144289054965814) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 1022420481854636088) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 6789095455934860443670) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 638981) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526761) (lf 138552827412566) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761551708308) (lf 5682272791614206427148) (lf 118761551708308) (lf 118761551708308)) (node (lf 16577650871) (lf 8191291202118238208026) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 1135026961791287386) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 981902374027870294) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 6124994650483552600078) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 7674728330355460833316) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3440975) (lf 1153049060304551992) (lf 1597603)) (node (lf 8412490009117514285188) (lf 126455514972206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 140754333909014) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 8560027921910960783380) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11610988683) (lf 3391869) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292645) (lf 139650460008506) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 1044959921273897028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139654017630382) (lf 8560036930209727168534) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1237015) (lf 15033475168) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 139653278580836) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 87970325725196) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024123) (lf 8560036935707285307424) (lf 1024123) (lf 1024123))) (node (node (lf 103364428988556) (lf 6715398563727063498796) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224227823600260169882) (lf 9298185957018279116896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070935) (lf 1153009475066789902) (lf 14967070935) (lf 14967070935)) (node (lf 3227925) (lf 7674674288259443916838) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3342681) (lf 1153040264614051902) (lf 1237127)) (node (lf 8486322024707295297670) (lf 8265105211006091182126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094345) (lf 1022439171941974048) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 7674674278363839266836) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 837764097751072812) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 13690847308) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085556881) (lf 15235481688) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 1153025968278323222) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 17046683653) (lf 5972893719) (lf 5972893719)) (node (lf 103366442385556) (lf 963882477960216652) (lf 103366442385556) (lf 103366442385556)) (node (lf 12691760790363645214744) (lf 1153018271025725452) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140754468946156) (lf 1153022670414479392) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14966546575) (lf 112161729380396) (lf 14966546575) (lf 14966546575)) (node (lf 69823216705583) (lf 1022421578413490188) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490641) (lf 101164599672846) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277089) (lf 17181229094) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3424613) (lf 8560226107782356140102) (lf 1253509)) (node (lf 11879653541) (lf 12214452278) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 1022421580158320678) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 1153030366190682132) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 963870384741597238) (lf 11879456909) (lf 11879456909)) (node (lf 105015105904807) (lf 917582) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134467) (lf 6789041407241773760524) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 7674566195271317061658) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 1026937269984591879) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 1135026961187029070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 122055186694156) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106334) (lf 8560226086891635212320) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 158336117121040) (lf 9298077842039919706156) (lf 158336117121040) (lf 158336117121040)) (node (lf 13624713411) (lf 1022420479036063758) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 127552879132686) (lf 811043) (lf 811043)) (node (lf 3408175) (lf 7969885249331675054128) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 8560145035292481929272) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 9297978763947629002798) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 140754333892628) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798918) (lf 8559982885914686996500) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 3441009) (lf 17181769832) (lf 10403045515)) (node (lf 1417261) (lf 8486529194683838267446) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1044959920468590648) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 6789122477532624715798) (lf 8523751535) (lf 8523751535))) (node (node (lf 7748434236364146507923) (lf 14227767301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 126458467762266) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 7969669056758351577100) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 127553684439066) (lf 16577798361) (lf 16577798361))) (node (node (lf 12684894363) (lf 123154228707424) (lf 12684894363) (lf 12684894363)) (node (lf 94905178124558541550665770) (lf 9371954913417183887446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701903) (lf 82472901722126) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 114360215797796) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3375445) (lf 1153035866433257532) (lf 303109)) (node (lf 88859811084653856798556166) (lf 918829986730311726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 15234973722) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 8560036929110215540756) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 1008908577555464250) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 15235334214) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 7969786155846221561878) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10256777044238889312262) (lf 15301640199) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416606373) (lf 16912449648) (lf 12416606373) (lf 12416606373)) (node (lf 9076798002144061571270) (lf 8560027917512914272268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 7305703374689027883040) (lf 2072827) (lf 2072827))) (node (node (lf 12819112091) (lf 7895990184446622285868) (lf 12819112091) (lf 12819112091)) (node (lf 12685107373) (lf 9298194966416557129828) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 8560036925811680657422) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 104464745218086) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204817) (lf 3473755) (lf 1153049060707205182) (lf 204817)) (node (lf 3825541159) (lf 9298140893534214635566) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1022408385884373028) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 7674692292762348781588) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 981879285827190828) (lf 5435957263) (lf 5435957263)) (node (lf 34637770743823) (lf 123158993305676) (lf 34637770743823) (lf 34637770743823)) (node (lf 123159329734800) (lf 15235530846) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023651) (lf 1153030366324899862) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 963882479369502796) (lf 3825475609) (lf 3825475609)) (node (lf 31339772698647) (lf 9298194953222417596492) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384981) (lf 1153024868095590412) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 1153025968949411872) (lf 2089087) (lf 2089087))) (node (node (lf 14966841495) (lf 119858310889516) (lf 14966841495) (lf 14966841495)) (node (lf 140200551866551) (lf 15234859020) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709622460577) (lf 104463134605326) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227941) (lf 8560118009296671146032) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384593) (lf 3408231) (lf 17181491270) (lf 1384593)) (node (lf 15637815465) (lf 123157516910646) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 1022439172344627238) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 8560226080294565445652) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027202705) (lf 1008906381149601846) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 119860995244116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8043744303020015894674) (lf 5682263784414951669772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798679) (lf 7010555466210603302938) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064576834265106) (lf 1008923973201428566) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1515577) (lf 123152819290190) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 1153049057351761932) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067261) (lf 122056528871456) (lf 17249067261) (lf 17249067261))) (node (node (lf 1319057) (lf 1135001672419491884) (lf 1319057) (lf 1319057)) (node (lf 14161633475) (lf 15234875406) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 5682272796012252938260) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 1153030368069730352) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 7969930289725995352120) (lf 1138823)) (node (lf 11342749859) (lf 9297996778346138517550) (lf 11342749859) (lf 11342749859)) (node (lf 8412670170696942895236) (lf 1022408384944848918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608413863) (lf 7305631310497920057364) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624369291) (lf 3359091) (lf 13624369291) (lf 13624369291)) (node (lf 26941055082509) (lf 116560715481146) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139599) (lf 15235252284) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927759) (lf 87970996813846) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243039678052057092) (lf 14362001413) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1466419) (lf 125359358771296) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 6125012663782550487052) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248886969) (lf 6493992592248802672672) (lf 17248886969) (lf 17248886969))) (node (node (lf 10805747853) (lf 1035953267547095140) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124557991190806554) (lf 1135024762163953750) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418639) (lf 6493947546356924235790) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 127554355527716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3490133) (lf 107764890763326) (lf 1351813)) (node (lf 100617059360931) (lf 981880382318821422) (lf 100617059360931) (lf 100617059360931)) (node (lf 4899528773) (lf 1022420480244023328) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 7231916391796985692180) (lf 909421) (lf 909421))) (node (node (lf 9961448974183116652550) (lf 3408255) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936768500368374268044) (lf 963872582355566650) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434513) (lf 1022435876628267088) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312604388730732592) (lf 7969822184643240591382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282159251) (lf 15436144742) (lf 12282159251) (lf 12282159251)) (node (lf 12685090981) (lf 1008918473160114252) (lf 12685090981) (lf 12685090981)) (node (lf 9076798002144061472918) (lf 6789194529629104635916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 8191147090228696973344) (lf 2072701) (lf 2072701))) (node (node (lf 14966595735) (lf 6863008545114027376684) (lf 14966595735) (lf 14966595735)) (node (lf 16980091067) (lf 1022398488668962828) (lf 16980091067) (lf 16980091067)) (node (lf 53332287299617) (lf 7305703364793423233038) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 1153030367398641702) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598041) (lf 3375457) (lf 8560226106682844512324) (lf 598041)) (node (lf 7046766629) (lf 9298167915131978907694) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1022431475628900388) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 1153025968144105492) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 11678048302) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 138552156323916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 2097403) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 1153035863883120662) (lf 2056403) (lf 2056403))) (node (node (lf 10805780631) (lf 1135019265344110668) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091751) (lf 1135023662652096590) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493385) (lf 107761535320076) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093884496544365527102) (lf 7674737335355692335136) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 999903581619568790) (lf 11543642156) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12819292335) (lf 140754333827084) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976446263456) (lf 108861181181966) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211559) (lf 7674701315354766327856) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646761) (lf 3178857) (lf 8191327260602071187536) (lf 1646761)) (node (lf 3154485291) (lf 138550679928886) (lf 3154485291) (lf 3154485291)) (node (lf 12248998395249496195084) (lf 936845486160740400) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501005) (lf 1153040261795479572) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812111379) (lf 12483338298) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 14227996756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544182333624451366932) (lf 6493920523659648335884) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023655) (lf 1153018271965249562) (lf 2023655) (lf 2023655))) (node (node (lf 1532059) (lf 117656804786262) (lf 1532059) (lf 1532059)) (node (lf 171527639466008) (lf 138546787516494) (lf 171527639466008) (lf 171527639466008)) (node (lf 120410684874907) (lf 6493920524759159963662) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 1153049058693939232) (lf 3162371) (lf 3162371))) (node (node (lf 15100813465) (lf 9298122878036193493036) (lf 15100813465) (lf 15100813465)) (node (lf 55531042054213) (lf 1022401787740766228) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 6789077440436839301140) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227961) (lf 8560226095687728234544) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1153035866164822072) (lf 1204363)) (node (lf 11611218085) (lf 117659421818926) (lf 11611218085) (lf 11611218085)) (node (lf 56630687948871) (lf 1022435872735952918) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 8560009907512451268628) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90673421238059478307651620) (lf 125356808634426) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 43435743043599) (lf 1022431477776384068) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 90170020102166) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295408787) (lf 14630821978) (lf 14295408787) (lf 14295408787)) (node (lf 1466531) (lf 139653010145376) (lf 1466531) (lf 1466531)) (node (lf 122610110882003) (lf 6789122472035066576908) (lf 122610110882003) (lf 122610110882003)) (node (lf 140753999036600) (lf 90170691190816) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 846764701211852940) (lf 1135033558995271782) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029098) (lf 9371954915616207143002) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202833862871) (lf 6789122473134578204686) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 7674638259462424887334) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3211609) (lf 114361960628286) (lf 188423)) (node (lf 6715398561535624495238) (lf 1135002771931119662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416069) (lf 1022431475360464928) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 96766955749396) (lf 909411) (lf 909411))) (node (node (lf 96216999387275) (lf 3539327) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 9298167921729048674362) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 1022439175163199568) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 7674692293861860409366) (lf 958515) (lf 958515))) (node (node (lf 7896026202252887867526) (lf 1106032) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103366442500260) (lf 1144026463994495052) (lf 103366442500260) (lf 103366442500260)) (node (lf 53332287348809) (lf 7674638245168773726220) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065690684) (lf 7674674284960909033504) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10403111055) (lf 102266124582956) (lf 10403111055) (lf 10403111055)) (node (lf 16980091053) (lf 1022407284762116108) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401054597152) (lf 8191147080333092323342) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277083) (lf 8560262118987189125158) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253511) (lf 3490145) (lf 1153043563551637572) (lf 1253511)) (node (lf 11342766245) (lf 102266795671606) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 140752723410980) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 7969885233938512265236) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 12214902838) (lf 10805715087) (lf 10805715087)) (node (lf 97318524477583) (lf 14630469710) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 5534662810227242549260) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 127553416003606) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 8926396494) (lf 12416458905) (lf 12416458905)) (node (lf 105015642742935) (lf 117655261069390) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 8560226075896518934540) (lf 14564368537) (lf 14564368537)) (node (lf 141304358887647) (lf 1153030366995988512) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1318945) (lf 7896125292435443646508) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298414) (lf 1022407284896333838) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859683) (lf 8560226076996030562318) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 7305793455477668479024) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1812045835) (lf 3359083) (lf 127557308317776) (lf 1812045835)) (node (lf 11611234467) (lf 9298077847537477845046) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531337228) (lf 15235153968) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906676941) (lf 1153043560330412052) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 13690830853) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688721) (lf 123159664394326) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307530437) (lf 7969660049559096819724) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783959) (lf 7674701303260138422298) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111115) (lf 1008926172358901850) (lf 14698111115) (lf 14698111115)) (node (lf 12416639145) (lf 9371909876321398472788) (lf 12416639145) (lf 12416639145)) (node (lf 1126020317460381850) (lf 81373390077966) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3514795) (lf 96768029491236) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1008900882047959084) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1022418280415428628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 82473304375316) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 8560262124484747264048) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p31817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e2607a812a96c72e242c285870b122d8a5c4d10b16e616445c74b699712162c5b44b5b8b1a163c5ad51eb9616442e2c98afe8f1f442c3c751e996660f1c5154a918dd21bc454847ef913e1fba44dc89f11361b32420c89d1081479e3e0879991421e628f2c89d0f89478e55283c514ed4786451878ea3bf05848eec0eb00f1476e22c871c93071e3c45187b09303260c4c0807896bb164c2ca8b5ca3b31f343c247898f12045444487a8a3af152c888c05b2222210a8eac04505ed1f3e44e87cea3a7038c03c51d182c601e28e7c27907560e4a8e6d0a30dca18ec39c474d8e5e1d328e5c4e507da10aa8d8c7330afa15ec32c91b0a39346a42bf866509da13ac141827f0051429e0bb83b5214d471e0c78f4aa38b0cac194915887a71cc435283d2900b20144058852a3871cc437e86a10ed1470639683c510bd43262de90c910911d1e39787469077227c41d51bf89be15e2415c861105546f60778078a377202c40247f18fe221ce4498872a37305e40eb51298e5a0f1489448b391661ff43a9c7290ea61b141c751b790b216ea8dad0cf114946ce35782f905dd46c6368876ca35f136c2c28568a35b22a442c4823916a208a309c5e30c2534e614d8d38a3571ba434a8750a353197436d857ea34f107c30751a5880a00a28d1c45700f1468623484df0afd467e39a909d074a427c194832b22b946763e087bb91421eea8cdc7c72333444402d509d8e6a198c145828d2139465e3e287f7913a1fda422c8450ff721543fd5195826601e28c9c68f0ea12216442864aa3231bfc3b3515b8e6a1b7c194832b22b616028c6c735231a15ea8c7c735030215f42bd8663231b1b7c1d3477d8efa229a8c5c4af0d6544fe39584630cee44fa8c4c2870cc9461e208848aa2eb05dc8ba518589ba14ca8c1c68701620af28c0c8b510911d5e3948756a2ff21642de517d8d361d5a42fc6ed0ea91dfe3bf885ea227016c8898376a2f71a3c3768750a2f30ed418651778a7a146a8bac73506460f341d0516d8cf245b43a8431189c2138c014430d862201bc186514f8e6a06248a745378e0e04f41b645318a6e1b4429851738d3a1ca437683c90ea545c63948739226a45be39486e90d2a1d4a3a1c6770dca1d0a8b6d1350e7d0f4e1e98768a2d70f643b4516984ca097c30251678bd617bc120487fa14a1d423c0c78110fe192a8b2c64b114a22d443f48518efe21428a0c7352281458e33b91618b2a1ca48af8739114a1e0442488b3216d457e2ca84650d361ca435c86bd0ea2133c2b4484b9152212a8aec46f22b711b4014515988d6119c01451578ea2133e267884aa2ab188c3085153a26622e28a8c5ed0bde00a28a7c4e50b4e16028a6c6eb0b2e1d428a5c8ad103f224c40f51498d5e451e45388a911194516850888aa287118c394913ea2830edc3a6513f916e1df442588b30f02229439c86bd0ad144f6347913b8e521d4a89cc28705e544de383813d06cd44d688d88b2a267227c438513184ee0bec16948819102192a309c41f0c2544be0738312a25b192c4278893110944ae05882bea2530c641c742c58c7a192435982c5094d449e13d8319072d449626b8518a247139438385a7027a14e23a8c7290ea144862b4847b223f212445a881aa23b212488dc8b511491fa644987e8a23308fc3518242a22f012411f86a321c944561ba805b22271fe4888c8890f11443e1f2842ca21b1e94885c8a30f8505c6272857a82df05c4002816e820703440f04101820604043705109863a0e7a883c31b06cd42663829098a20b113426651038da61b7c29751018a3e149c37050ffa1fe3cac12e8f38a1ff096412d8f44a1fb043427f857309dd43b68768f6d088e3d82876c449088a3d9a30bc61708a243b287dc1ff044d0fae02583ea9eab098412f82b89ea33d447aa843f1ecd43e633f863487d70fac2154f51888e110c7a85097a12e10c4225844d091543de39a82810cc93c5678a8f2704963c8278ac25104ae3c5287ac24d04b63c9a876c04921d93c5e12d82571e2d43ce024826300f143c612c8370a1df09f434384690cc943b61218027085d3dde7bb86ab1ed143ae1578314a1d3062c0c78344a1cf065c0cd83448f9b228c3e650e584be01240ff8242a1c73d9c38b8f68a1c30024001800100b610843c188139142204a86fc4c500f143760f885a30bb11d063c088a50e81436e397867d0e91436686c8741114a1e043fe8897071e191c36650d98c7218f4366838f21af226c44f8800a1ab01b42b250d39042192c3bf8886830f135c29e8518830b06140c38028a1a31394399858108da10b2867c8b50ff9433639483190dda0e5c8558752a19742c42dc50c9916a215a267c77d116d13262648071099d431e09e81dca18b12b4230847aa137426c2c050c3827a14ca860c31d068942fe29e85b8a17b17a430150bb8f6622743ce50b98e6611a42bf50b78e521a6c23287510d8615a285ac72f0d061d32859c4550e3942c68508856a15f101c01450ad8bd2104430450ab916e1ffe45487fea1531ca4424884b0f021df445288b70e7218dc3a850a785020e8a852c64b116e22064548880a1471cac26c8568a14322d4459509f8afe1b7c1d2509d8afe426e27584ed005142662f586a3047a187a84bc3eb08654256380876ca127162c230841f0945424603680730629) (ReplayFast.packedGroup 6 0x14f426b86e709e94956096877b8f5e1dea929c41109ba153428251878cfe461a928c6a5249f1bd43b3524d88c6221a925c5f509ea20dc43552498cee1ce2923c67f082242f25c4c4ad1711491633e8746a40719dc9019227a23a1ce2911c829109d483e3bf85b8a41b1a0c3a3520389b647f62318568a3bb09bc31a51cf88ca15a28e6c4f5106621328e4c599235f13942bc51a787f217d21cbc27b072d209e413916d907614628b5c27710cd450e1f2842ea263118c851512b80564832893c7272405448639991c8858b1a7c162511b8e56448287ec72722d9436639390d8a1d71c9c8e6509b8e66426a301c5e90c05434637791a6a19b19ac8a150978096425a85bc04b21a1427e39a909ea127165485b4fb3878a43325c4c697212522d63838fb291531b4491148a38e66489a450c73122d5227e39a920e913b00fc5c44897809247f2449c26d23b92246394911a91131cb48e748878e5646ba442c6932261220e343912a90fb0f0c893485f8e52217a43dc51f21f9219607390ea87271cb41c945f58bc217d2089c02d0225183e2f1860e842700bc109420f805e083a108c02f04210836017820c87fb00c41fe43fb80620fea1ffc03107fd028601580a0813b00ac04e409f8056027a051c02b014504b601f812c825700fc095412f807e04ba094c03f025102de01e80b6817700f405d40b9807a02e205ec03d017908be020822e84630104118422d808208b208cc02d023108560178214822f00b408b4115805a0452211c0430845109602184248843010c21047558e521d52308c5e30c211f8645487e0906322a4418486191522192366c8b50d99003e444800e901b222440647db91121f6a3e8c8890fa11e4e4448792902b222443d47ed91121fb23cfc8890f3d202e44488148fb322743ec47b3913a1eca3d3c89d0f4d1f9640587e4906f218441b482190c22082433c8931109215644988909067227c4194811913e219a404c8091021211e4048846905b2024416481990122062403c85510f91f7642a88068fab21543ee47d390aa1f4a3bcc8a30ef11dde45087768f1b22843ea46cd912e1b32325c8870c951e2e441864a80b71e3402d47858f16016a3c1c78500b51dee3c1805a801f1dec00747798ef2003a8aac68d0bc645528bec72922f90e3e396838e872f1cb41cb43918e5a0e421cac72d07291ce639387388e7f1c9c39f47598e521d622b6c72b0ad915c639585708ad31cac2b4456b8e5615aa2b7c72b0add17de2f085f68bf317842fc45fb8bc217ea915c5ed2455472e02591caa14f1cd485351918e62464288bc25f222d44660249118a2d317a48b4510f8096443a8a6c69b229905c63998170a2131cd488450fb84be43ea30bc2650c2d08fe024823e8483012412042438092090a123c049048d10be025842e8867012c219442d809610b2215c04b085510c602584308ed71cc43b547698e621da23b3c7310ecd1db6398876ca12b1cc484a424580920912113c037044d15f6399857c8af71ccc2bd43a78e6a0e9a2c0c7330b0115e639985788aff1ccc2bf51bf8e6646fa3a5c72f0e9508262f7820887e317b41f840c5808a031230fc5eb0c3d04fe023813e816700cc05946058bd21812303c5e90c0d18762f5861c8c3717ac30d46198bd6186220ac0390829104e01c8412883300e420c44178072105a20dc03908350e7e39a839e87431cd41d043a38e6a0e8a1d2c735074918262f486088e931cbc3a451a18e6646828d4c7332351459e02491669a630a6414a8d308eef1ddc007524381ae036c79f409381261992920c05b02261e943c2523f9f921aac7de523d965e28ac17d89d8a47710bc2f683ed0dc148e6370810f246548de32f828d05161b8491ac4e709d200a2919c65f246547c60a6803123e148ce32e809922a148c61b281cf06d148be0d481a3011202ca916c6cf0e39430e022804905e12ebe2f085e3175d42ce23084ad094d2e4e37486eb17253ece2d090c29ba7374c1648fb2a0b7416c2c7858d16c1416e5b8859717193e568458f950be6416a301d0b30c053d4e37c854f0e413c7e7a985f31e3d48ae227845507e148a60ad81590e41489e26f86e0a44b2cac20f8b0687031bec1c0813306cd1d063938740a35b178c34c86f12449229e8d688a6a44b08ac30848b38e4e22ca90fc0350072487a911c5230e41488637186710e771c9c39d43d38dea0f4a3f1c8930fc5487e2ac850ca43b1194851521b8762430601a803721811cf6393873ca237136c2c9856a91671cec88d88b29053224c41447fd8b261d423a0c7410ff947c627991f0a4331cb413d83c3071d485e3f48802a1af435c3665215806a00dc909c31b06fa0d0a908c24b18e1442e885805aa41f0b6c17083a6a41b016c88580a2a417137c2854849909222d442b85b8a413447c23a487190e2227c41352078a9e14ba434c89310d148162ac85088f0f22743c3805a8f9320b40f188090f91476602d91d90419480e37186710bc20d0c1a0820b075217dc39d920190ce227c45551ff82b201e28fec2dd048147ee292852b03b547e68ef91dd0e4147de41e87af91421eba8fac873109d47760af91dc913322a444c86cc8f131e2402d51f383c647968f287b291b30b2428a88d8a3e347b408a91ef907e1e9645187a4a3db11042a5510ba3c21e125c7c7c503d5)) (q (ReplayFast.packedGroup 6 0xc1404e91e10fd54fd689d8643071d4fce3818618a7e30c8c1cf53ef90d2213a9f6c5f508ea21ae410886aa7d7166c3b353e988ae106a9f3c6d109c21c749f2c45708294f8e3158722a7c3107c8a68597117620a425153df90a222bc39f485b90b616e29eec7310e024f6e18d86e0a7b31a3c33684bb0d594f5e31082f90d5d4f560ff823ea7a70cf428653d1844a1a0415c486190c222329e7d0a1227522563f28894a79b0c8408d8340a79719fc2458493217a03a4319863100f14f2616082bd04320a0c01453c789be4b2a9e2c6fb06fa441a9e1d1450ea14f0625d85b8a77f104428553bd83024eee27290b8a5b71a0496d52ef8e6a4bba9dcc6e50e7149de31792770c3d4ede1ed813ea76b1c3c37053a580ae01641b993a502294ece09f81078212041c37053b190321e829d7c4f326d54eb63268659091d4b7e96f8634892b1254329848c8f9303643e484c2a7570ca414583a4a753044c9d3c371274b1fec3d5422f8c1a08ba9d1c6810c094e8624384caa73f03645c7539d8f5e04a22fec5fd090a10529cdc0d1005600fc07a8788a73319543318490a72f057c06f91a28f7320643dc48098d421db21fdc3fb10121e5a8edc45b23b54e567f784a11b854e4e07484d0a62f01cc98b53918252002c116538f862609b41378724a71b137c0bc857aa717114421851bf88d246fa9c4c6d10a0d4e1e326865909214bee34392fa948b05148954a35946a16142c58a36946b29142c38a34a70b01dc03784d0a7070c4c13382bea29319ac8a4538180ee0c4a9bfc31b26854df638286a3047a186a1b5c255005e00fc0a2919886c70dac3698362a6f7053407a851502594de63fd8372a6ef1bdc370537589fe1b829b9c14101ea04549b780b8a6e3011c02281daa67b037499e536f8f4e1e729b6c5ff082d042e08586e0a6d703d408a47d38f561fec1bb47958fee0dda106c05700a6016410687d30f561e549b4c113000a02729b2c05700a6001c0059364a6cf19fc3025365813a4c6408a536381ee04529b0c7a502294d7e002809ea6bb03d408a87a30f5e22729adc34f03fa08c29a8c07d26a11e6e8f0879aa6b31a0433282a90c094c7e089931f02554d5e1908028a6ab0f9429c535380fa02ea9a8c0b926a21e6a3dec0fb02da04ac3d987bca6a3478404f534f8dba1b3c1b447538e5a4d34433880311761d4a9a6c6c10d924d2e89d9349a1560e3a8a4d1490e714d1e092934586820d141348226a6871bec1b253418f3a1ecc09551a38072468a99fc5ff08354cf604380b2a677139429953398c6e44ea99bd2010be91b16362838ea66b03340658f30a66703640678d9ca663111466046298f0a201c314532f9ff616dc7f9532d821e00a2995c27b05a9450e2259142a65307f41065327855a089a992c6790e7d0f2e19183caa647135c27c532182264c7e3d287b09047208c40d531d850e4bc298dc2572331497e372925ea5eb19cc97a53198f261ea298bc06d06250f2e1e58287074d11f6231847ca6071bec9815315847a0db2989c6c30c8215a2985c37d26152ab655884ad15594c463428748a61f0c8c370530d8a764a4a985c31b06814c26372873ca60f14ec2dc48a18e021a944505305864a0902981c37d0e414c069018ad4a5ff0c6c1be833ea5fb09f417952fb84fa199297cc0d10145280e3388679140515ae26c856aa5ef1bd42ac871ca5eb0fe42fd52f3844a0d12978c3b122110e861d883a0a5df0c7491b9108a5db04941a052eba46e0e92974c7030dc14b9e33f90bca5cb19142b44831906220e2971c6f50ed54b860438028a5bf1bdc30f52dd844a0d1a96dc2250c091fc63f88354a5b3178c378889a87430c741d0516b8d3e45aa96bc6210c354b5631c8738a337466c0f0517789ae45da969c66305794b4618c8390a59f098c12252cd8c7e1d42965c1250a0d4b2618e8340a4d30ed493452c78f4a1e0a962c2250d021822961c67f082d4b063729249223a44c295fc63b0e71467e0c0919ea57b11a494f52bb8d0a0efc3a652b989ae13d295bc31d0dc14ad642888bd0ea94ace45b877d0e714ac633886e30e714abe0588492a55b0a2c1468310a557086415c52a989b24a52953c15f00f14a962348578a51f1bdc94745bb8dca1bac29e929b0b754a8e1f48412a5431bf43508766a53f1a1c0588490a15342a42b4863b0c821ce489a8750a52b1b9492c90a90ad222dc94a529d85d2199294dc85910ae1df485092998e7218dc3a85297a14215a494ac6410ea1146638e86190a76107428c52938c421c72948c621083a1862947c62b250f186430e864d0d4645a4943823ea51b44d439d528b8d46186241bc837115d4a2607182f2a50f07fc302528587ca10aa941d249095a483e90788aea34b049418f91a50a154a0639d91b5072149fe339853d0dce135c1fc84f508ea207c41a527d8d421bf4227845d0c3149ee3389160a4f3099411f5277840e08fa93ac84b0ad149ce3729248a4e30fec404805aa4df113c228871c8c0718c4301440d8cfe103485e526d8cfa42f28e6c3f9239949ae1388634a4d30a041d251b78a7a49648db526787620e92932c2f305ea0a1412152638a3220ec42651a78ce6469a8e6d1cd2261411e112833e9d8f3b1c28a9046a4c3447439d525f8cf21cea92ec4df24b71044282525990961df4875525787f2) (ReplayFast.packedGroup 6 0x4cce06d9332940719ac501489d8282227244bc261112d21f6396887c90f70fa443d486584da2192a9dc77324194f5612f93d4812303840485539807a37a2a14c44b2851518e06e946290131bf4404511783fe445a887c44b221d43ee01b90fa917f0f1445f9128a4f309e41e2838ea2df1bf493c50a58bc642948b752b3a5665042a86c3212a1947168ac91c502f60e92a9bd28d282147be0a691eeaa6b0efc3a4553383de07b403c5421844a220ca10828304fe00a4190811b068915b62ca856caa6309f4177552f899e1d629a5c6370c7a4d2aa96c7050c3d54ae2d58808a3a309b48e85529882a008c059552784ce0ab418a55258a5a04faa91c35b0a4604faa90c41326ce105aa8fc0210165547601f81470f0d546e85e8226841f09442f981fd041d024e07080c50122024aa8cc6f70c3102ee00480baaa2f1544298533f88ae4cfa9b2c40d21f5152628885b10a9108369b2820caa2b0b24a4555138c9a196c15c47cf80ae014c3e75511807203a424380792a1f007420a47ed8fda1f1a086c0e30189025e074810c812b025c04a8664aa1b0c7c014550b852e0832a84c027044d541e33b846308e94ade39a92b6aa0b1a941ee8768a1ef49a487b950382fa05ec8a8550188c211d2a7fd1470d6553f63688720a9f7113421642f58f321ebc05c800502510bb617a865b05d953e634982d4a9ef0f341d054f58cfa1d32961d2c30921123624684910cfe50a2a79c8ad10d217eaa78c5ed0bd2105aa77c4e50b4a15e2a0bc6df280e505aa76c27b1f6546be2d391aea9d716a43b5536b82824daaa74d19910861522086c4870165042e086810aa9cf01f4a7350ad8cfe42b2a73c0c9013d0aa61548664a9cb07f411654e3889e01e2a70c0852945537e3e381e285831c2c08342b7856e1954160412d825a4dee3dc8424901b13cc1f1937b101a0ffa9b0c161293520fe2a39361107d185630a8242a9bb115c20b54db88a210baa6cc4510855515ea2b81e0a9af52f408954d587ca112c20954d388aa1592a68c0d508e6027aa67c07f013d52e60a494b8a99b09c403c54cb89be15faa64c14504ba531e09494c586ea530e3fd87b6a9830324239849d26a152fe03e80c90171465e0f0919706e952f63d287c303c152ee227842aa97303d4a4754b787a2518aa5ac7010ed552ce26f857aa6bb145c9ae54b18022005c03c432f865e1b82a57c45901da132a938c04307c649c23e7c059052e4d9410787cf0fa21e443d4809d000a04529b1c14926c50236045808d0cc952b622c815b0a521592422c54b108a0ddaa55c5ff082952a624e80b8a6db115c9b654a785a202daa52c7c503c1528e24d80b88f1300b43c454a1805a05342228788a93f0ac4186549d80fa11cc050549b8066039403c549988b2173426947d587d2106216dc2db05ca1992152c51502550a7614e863d054908c63ea8230a92f00bc0a3803f08924c6a8f9c14301f647cc09451ef822a47bc2a25495886210cc03880230189435603890d4a927092c0fe8210a92313742a78508a6bb05049ae409181220b6c062548f83c6443408a528588964a12a46c2df04820084062548b810a02da7aacf55112e0d9c1215489962e188c58c5487811e4542a42c04700924d3aa00c4d92801520e022805d05ee0c4aa40ca9d28ff0f14537547d808e0414a3dc17522a151e60658beaa8ef2fe40a68c40a8eb050407a8128a8d321544274c9f993e329c21f8cc0a42351a49088c5ca8e705440a48c04a8e300dc01982bea8df01fc04e546d81b603345f5546b83760bdaa34c25704a2313a64fc4470886327a8ecc1fd23b1519ea3387829797034406c8bcaa6d31e1c3c187910f4a4da2a33c7a502315196020803d17c1518e04380c498c33184640824d18e1318612d825118c1510e2279442a8c31ed4095545f81ee47c2a2ecc7119020b245f8545b99761aac63f5459828e144c8fbc12b23ee15123c7c78f03c5515e9ce87c0987717cc61d5455828604aa406c80d0f69514e021803f1835514636786db0bd617b42168534a89f3114a26ccbb0b6e331a925c67307f2492aa25c4bb07f2327aa24cca909e63332a23cc3b09e63102a22c8070f09510e2f585ed0a4a10baa20d1e1013950de01a9436a87f1b3c36e85eb0bde0d9c1b483d704814e8622980e9274150f62f485eb00c6018431a543b83660d9aa1cc0e9099549be1208368a3b71b3c8ed4cc98d9e49ba611ccb119921454611543781fe02248a854358bd217ac03a80730c6950ce22d943181de1342888d1110a8950be3c287fb21e150b6326865505e550ae34090bca8530f9420b542784ca1c920f4c1e90f861e94089542584c6090aa11c32905160e7a93cc61f24f21862517c4bb096628baa10c67f080e1822a0fc687057d5076023804503b9506e8ad9416a83311a42be5417831250541d3515b8dbe456aa0ac66305160a3484d541389b615c29f6c3f927d94a5626c859525295046376913aa81f07241d2540d8f3e1efaa05c6eb09b642a2a04d28d0ea143462f190d0a80f1b7c2b9909d074d501639c9403a23a473aa00c849239d4ffe2d2876ca7fb113421853fb915a2154356515b8b0211bc8ad47fd8dd61ff25c7c787171d4c3e37d930ea7f3453c0c48663074d4c3e39a930ea7ef42848d5535784fe0a0c9ab48bfa37622fc89d47eb81a6))) (q (q (ReplayFast.packedGroup 6 0x591e0bc8170ab07560c3ea8580ac8b05e4b2251c5a9de19648e256458cb258f2b21c18902e1590637f86e082e3169c0b852eb8c124baab1fc3310dc157fe3ff95ff110158f627285a50b0158ee331857eac7300dc01a8344a7ff1bfc9ff50a58d2a42928abd157226158de111821d0481431e1eb90c6ac6b214489856338312557ab18c595243958be44d884b25c945d61db9174ac5b164c95452b58b264ad4448562b8d3a44eab14c1812831589e347866b25194f3e9e788a4ac4b0f5c883534d899e473a323c6472699588e0ed81d7011e0312a7bc17729ed028603e80c90141462639886a523114e0603893808ed716ac3b5558b830242728e2c5a5232143de2d483d50312562a441c5a92b690a061dc831d050243dc4418219238958861ed9094ac3f0f6c2d59094ac3b074c3b181d4a64303d40a093208ef71dec095561b863604841bd8340ac331a8430c561788aa106a869d0d32a0155e637f86a52af1217642a885cabf316ac3b655798b5657e2304c039006e18220bec5e902f94baeabc9596a56f0f54b05417da56e0c7427392eb2b2e05f410e9234ac2b0f5485356138b0e4872b08c6a52bf30f743b651cd89b24732ae5c0ab035150762ce857b0da21b7c0f895f907ae5074ae58364ac1f178c34b846510cd583606c81e8ac1705dc1d0559b8922566c2495609a2ba581e32e86e0a8370f34a0d55b3831256cab00c6f9063a48dcafb43f587ea58028aec31f22b958161dc9558a08f0ee48235603aa1a1b82b00c4b908e956be372872709ae56baaffc6470d920e3a99dc5510df24ceaafec12704520db29ebc23927ad57ee37d837d0e45201e403862687fb17cc1fe55f9806600d40d055f7863a499aafac4470f0d0e8e14383d1074557ce058830cabe31b4c39155ef88c2219aaf6c69f10cd57ae024804b0c3d57a633182ba8fb708b43ed87b4abcf118c23d55e5830249a2442c22b1109578e0ff8240abc30a1410455df8762467aaeec1812b19576e018802b08fd479e8f381e2a6434c8409455d981ee044a0f4c0f7029207a2aebd10d03c55756016803109f5574e34886aeab5f178cad75557864a555aae8c4af2a012186373866d10c2469aae7c46f08da543401495cd84320cfaae5c2372aa557261eb9314ab8f0ee40589399230546560ec81d701824652ae2c1790b3a15eaae1c4e50dc1570634b8780ab7f168409e81d6ab7b0c9c01455b98d2256e2addc41709292256341953c853b225414e55b9895e1ab2adbc59d2b6b05e4a0c55b38b3a5062ad8d33d034156be377889aab5b200c96bc7e910aa0b4c357822925ad569e058958f2b4d56ae31092daaa970c7caa555a98d421bf430d441388aa104a9cfc787273d561ea109586ab1f0ee40fb81212b1d569e343865b270e507ca38821f21bd552e13f954aab4b194c33182beab330fcc24a55878bd21a0496295872b31568e14282390411123624a844b0919568601b8033056d567e35283d92129565e30495970c0956761f49596ab37131420b5599a58a4b6cacbc45708252d36336866916994c761e8931cab2b19ec433559384da0c2aac8c219057d563e05881a8a3171a448c5558d8af615f436f86630749562e1d3865b0cc61db436885808907120c2448664ab131364231856e90c32184357558787ce1992ac2c64d0cb2122aac1c3e70831560622a8416aaff1a4c357557d8c5655ee37b861aa15f19fc85e90af0c0955e610e8028aaef0f9c209555b87a2556aabac05b105a130aab9c04b085200a2ab8c263048155be32c8580aadb43ec17782f704ce5582ab5c26f06294c563829314aad313642b7518d81de0c521f7c3ef09dd2e8e8c686630af92e562c88b9896eb2e8c5ca859116e9559e8b48240aacb1254248803922b1558e01184eeaac3038418a432382ee0c8aa0dc1890b3a506a857c21d215d0c8e19183cd074d557e14383d1074d49d63fe84db0b2649d445b555d8f02222a955c27f25554f5e35182ef27ae186aaadc2872211556605881f10349555e14282370411555633886e30bed457636f832122ba1602aa9c59d2aa3553c0c2857b0afa13b42378028aa9f13ac2368578aa9b11a405886870925552e10c8208aa9305dc934c31d24d1437e26390deaa8f046c0d151b38d464df411e86212365551684c94d926f94a36946913a8fe31bc411587f12a87188c8d6484582a62112975c73525d5429639490a4a56719ac95955378cd654da41fc14d107d49c621b9270a98f0514a63548380c2520a9bbc5eb26ed523e0a4948ea7cf13fc9f353a982964ea293bc6d324ed4d662f49358a46f1cd491b523b809648ea88dc463223522fe37688bea8430ee4a1045498876152295cc6e52571203621d880caa83050c0f1539b82864e6a9f0c69b27c14d3631f934ca36f16148db51cd8dce473293cc31924f145be350916ea8231a3ca08552382b6548a9b2c03726c954462299510a9c3033ca7054a3819e528aa54c0cf29510a960a382a4a93b033ca4e548d81c25232a9fc14902294d460649350a72f09c49cb53af828e4eba117c251045d4bde3b892f6aa571bf4a95552781ce549aa92c15b2a4917f622d85fcaa7b0ef43a654b781ba52daa56c5c1295952ae22b94aaa95f173ca57532984964ca29bfc37d26fd434634b90d0a6a703249a9532784ce4c9a99ac0cf2669) (ReplayFast.packedGroup 6 0xe9a309c6970c255d6e26d85930dd642a22b6c4650ad95d661328362ab87022401447418e66570a321c6cb0d7a190c31b8740aeaf00dc01a8342abef05dcafb4b6996c62da2baac46f08d24baaab3c1ff2acd5cc62f097308fb301043ec57238ce209ecb915753960e54ac595575188ca2b6ab63c3b92d8d55beab7876ca82b0eac44491b5a36a48821cec39d28295d3e1d589da8ceb178433a566d8e5a59b2ba4c6712e515916ba491a6a247198c24550b7ac8a448c22790b6ae9b0f1c1e48a5eae970ea491052b987f249cc41b92b8ae9348049395747879259baba2d0a122e55d0eba185bd01ae0344150574381b603541505297a3024a5a5abd613099f133ca974b4396ae2d0a33ac67522d558ee0c0963b2bed5d0689a8756ae7f19c49dc53238a7a4c8a9f9c3ab27e55cf61e387568d8b1d5c3aa86430d8957f6afe851ca1a70fe4869573b8b525842b9cc27b2bd95cde930921cae630fe43399730ae67135cb9957358b2a45f2b99c53d09e95cc625690d2a1af1ca418c90d72251452e33483f9229649ca904c66907f2118c89884bb241158be376962eac5b1bacb16572f8dda4d32b96c68f0ead5cae13b94f985f653e2b94c4d928095c9e25993b9114e42fab92c0ef0999452e8a595d0ae471c9c2f095ed2e4322b4958571f89b2161ca02571d81ee535e0a494d6ae371bb49f942818d0e0a02b8cc66b27710a06ad38280ae2f1164a18552f8d3616543a848918b2654bc448570988ca5c22b8ac6910d26290293fc4ad08c249fab89c44f085d5c4637c8722a44f19dc36186b9244e47f2b87c0eb06295c3698c936aae17126c76b54cd88b65332b84c69b24e95c1e3479274ae0b12b42c590beae071634b80c6eb232542e60bc90b8a34305e48d056ff896619ac2dc88a70e7152d61ed94b4adfb137cae252a98b124aa28abc58922ad5bee3ab9259116d4e4635e8738a3b31bd43b647d9849647623d9c7b30fb24e42b7cc07d016d5bde22a8039008a03848e854b3831252cab7ac0e706295bce0bb955eade308ac596558bab16427ab77d5b103b15bb61d8812525915bae26d8591239d5ba6aaa920125614f4e856841127a55b9e42a8802adc3443408c53578772049496296e125e610249ab56e581ea1e22b71c46310cd5a0e1de94f487fb110c1fe50ef8e6643baa05c5892815548e3759682a5eb1b9c97a476b8dfe1daa99dc5992675469e37391a6969b19ac5a641098212548a9cbc045272d427e1db81812d76427ab4dc1f10b425a6ab70c681077204949628225057e4bcc20480a72a195b7e0a48788ad9f19ccb6748018632200490c56dd8b464942b6dc0c503b1132e22c84caaa6b1a14a9a56198dfa586216bc7e705ad5b660b3819eadaf194cb6ac1790af95b2e03a96caada70ef43a556d19096221a304c67d0c115b3e1fc96cca1a7118486956cd895a5402b65c06d0999216642c85b8ad931a4425986acad8f02c415b526d87e6188493656c594320bec4e356c384b61faa90cc31924315b060bc81d4a63f03d498f56bf84f60e3a8c5c66d23155af658d858916215aee329874cad7305e42bf52dd824a4b72b5bc3e50829594e0f89652a8d706f4a3556b58d8e47f2b59c4b30d655ac625d866d0d655abe34786acad5b03448cd49e78cda279aacac69b2b291fb63f681e0a3ef051c8fb56ab8ce217eaaf7c6772bdd5aa620a850aad4f196424956a58e5a1a7413d8866ad471cb413c866f10cd58be18c872d0b121364b174b39896612ec59c56a181ae466ab48c4550a154d36b48859526995a7e1f9850aad3b13742a692caad3715342ec4b57895e2d5ab4cc58923f952ce2ce94b2ad2f2b842c48adead2b491459156938b2e2bf2b47c2792d1d5a4634d85950eb15a0e34d85970eb14fce18c83c526961cec9f99682ad1f1a3c45f461b8e061a8c30d435586de0d52a76c69d29d95a3620e84a2ad1705d406181d8ad1302a40ba81a4ad0f02a42358490ad0b19fc8ac9685005105560aa813eaca705e42ce9652ad0b101c2455683a6964a32b40c4d90c714fce4528643219e44a2974c5eb25d14f3e35193f291331c0c0b447418e820e3a31cc8990c7218fc9e78738acff1964178435584520d52b3ec68f2a6d59ae18c966aacf755cc30f56778c9a59dab3cc66b0e7159de9c38493250f114c2684169a17a5354943400f82d205ac00752e989ca4ba2b3ac279117d200611588010fde0d520f3c4610d5a4a44251400f801e079a972c8ab114a226c8c092e483cf1f1c0f2c1e5009e079ab39d249226a45329ebc28527ad59c60ac813eacdf1a3c959566d84f65962b17d1c12c5e22e431f889aacd709e41d5964b236a0e3ab34c72d04f25652b33c469235d56562309594a7f3099412253398312169c8ad93f891331c9c44c889b116e22ac99c56658b4e2c2a875c8ab21d5598e26787fca5df0ecc97756618d1e1ff2b2fc6750c9558be3958751117258bc45b565da1f60da2b2dc69b15c1596634f84610f0157b623295eca3cb4794097516da2da22e2b2bc65b05795956455883309f14ce699c8738aca70694a3181d8aca3101c1f8564f82fe11bc2c055c18bc6570295fc84b0efa4afcab4564d878e58aab1bd6370685592e1d5925eac9319a4433548d84c25232b22c70709ca04f42d38532aa2b0334a8a55bd864a56f29ffd64527fd)) (q (ReplayFast.packedGroup 6 0xafaa42cc7f18b20a5c5e7544b890e1052217c5eb0bda14ac217543baa060e9aa17c50310c14d3ea8183a4a55f1b3c36e85eb0bde0d9c44b934e987730ec6185115832e062c91950d98dde184266cc65d0c9e43620c2c5ef0bda061211ac37d04692d6658f85e9164e197436d864f0bd649ac38d845b08ae141457d944b16b108d611a8cd498bf317c641829717a93296132916699031b3c36d86dd0daa06d40d7923898b717a42f58a0380e201bc31a4235940608d25acc48b15b1280e327953c846b17a411a87150c422cc436e85ef16b25d7c5998a03164e1b8c5bf83f30bea2044455922107520cfa5bfc5eb165a1a342f48b270cba1b6c327850515f6591456c848b09561ab4446877d25612d665998b31046a2d642f487150c42197436d864f0cd62c9c5bf850515f659149578ad896ff1b8c310865f0bd2193c2f58b7e970317ac5964b7f87e6115c2fa8635102209ac455974b05712d662f585e9046a2cc432e86db0c9e09bc8ee807108b6115c22e83152576122c2828b58846b2cc45bf83f7046906160c291a890c31154a7843f78bd217ac5c08b26846b21845988c5b17e20fdc624823519023294653ca2d05f6276a652c6570cbe0f5c17942358d9e1b7418680eb062a0f5c11a836487ef00f4647942f18ba095401783490196053c2f483f7164d316e647942f18ba09540178861069217a462d8c81194a31240a780d7164e252c1fbcafb222a10d41fb94f1194d329636786dd037250ea5bfc6dd285e2dfa62dd77b06192e063118b2c96ff04941a14b758d9e19742f4864f0e3e1c8c3ba85610b9a53c42458b59964e2ccc5758ad922962bea430d42f16621b3c32e86db0bd2193c95d871f0e465dd43ba85610b9a170c2ac857929e2122ca4282f910c2336462d8ca50be62c9a430c5e90bd62dd43468b59164e2b64311886096b32dfc5ac85911701521632786dd0db650bca42865f0bde17b415c82bb006606740538195005204dc08757758d9e50fe38f87230aa21dd2a17c037290a1b742f485ef287e0d04a178267264e089cbba80fd22a25df4bbfc17524655df6070977b06255dd6367865f0dba193c2f585ef2ee95dee36786dd05c20b7c1b257798d9e1564391542f8dba50fc1a0803716620d2432f85e90c9e17bc2f693cd024a5de411382bd2306065c0538419005250bc0248c60aef31b74a1f8341024a2cc41a486cf00ee092412f94f106ca0da40da942f8bd217ac5938b2d1296251c57d8623191e32046248ca7029e035c1fb942ea87f1b3ca1f871eaeef17a42f782ab2c1b099c113543f877a50faa2dd45b19a150fe36787230cae197c36e85e90eea17442e6960d2ece43ec12f82ab287e459c0df835f05e558363ba85af067a301c6228c2f2c1a32eabbacf55269d5dce62c85f319455dc632e86db0bd2193c2f6845308aa12442838418aa7f0014a9f576fa79a029c8a856438e4211748ee5487820a521ab19c72108ba18d2b15c45909a156ce068959382920782ac6c46308ca2b1aac5c0eb2b25474e22c91d2aadf19ac8b04f239e4634ac14b8f3aa54b15442d085d7254a038c0ed54b3a23a4c22a0bca2105f6273a9f0cf73210216d484650879ee6421c2db9080a5d33fe47c982971ac11a06340862b0c094a962d09622a51b03140e9515b8a9e1c72836d07d1bca126c8364bb39bc212848344b97a10641c424d8dea96fb13949524b778dfe13944b04b558b0e12b45a3c8591677212c3be8ac3a3fa1af492449a588c24f8237ec6a10dfa57aa4d1ca77078628aa4bac9750b1a164c5cd4975971616245c3439daade2b0c1ce964312ea268c5cb859716ed268e1db81810b0656324bacbb3134a268cac54961808e012c29c495f8a2239821ced56f16622b0c2c1918f2ade2b0c1ce83d1079a0f044af88a52142590c4b08a8922e629224b0c6eb0b2e58ac51e495f92c2165cb21895e92c356cc59d927329662d524afd5b3168e49cca598b7c873b0e740c485831652257c4c7899112e9257e0c485830b1e25844af8975a2b625d45b785972c862e2a4bac58d0b1e2d7c39992e8873b06242c1857b0c161b7c27284df2c661a9c4ba928d073a1b945aa859716f94a364bb859712c125d64ba859712bd0e762c181892b1a0ea427286db0d2a1ba43999417073a0f0494686670cee19942348b3b0b2e2d1a561d56f15862ac42cb9647156d55beab783d5154555be5518583231d43de0c490f70da61b7cab7576d8df6228abb5c5110a2a3b8a488c911122a01e2a71c04b29c541de2d7858b095a132483b51f5895a420205dc465110e47d4309405b80b61e1c40c879d0176108a169c69905a55da634e88b2aecf0d940e08368ac7b1194b75922309515826226842eac0f1afc39d46138dde184ab01c7330cba11bcb0145818e66581c2c0552d8e6613942d286ff2c1258f23acc6e90eb108ee11d952caeab13ac27684df0ca65d52400c6f1100159268559522a693050c8cd51658bc2592286cc0a909251b262f0867122ca488223fc6c70d761b0436490d888ef11fc31d8476a5eb19dcaf35201a4e6480497a48b391665d9c35f9348aecf44ec35c88b2aecb0f14a085763877a0cfab2fc66b0e754fd637693f4872b1afc1ca52178bc21cb413c965e85a70f0c90c822b242e0b4abb0d3d5047e098c19f575f84d6089abaec3290516) (ReplayFast.packedGroup 6 0x315ca708c54a2cf09248b39210a353479ca454cdb81b251e23e4c49b0f91177e016802f17f5047601c86db0bd2193c2f694f1082a141cb43811d22a1151e65185df188a151c66d81972352114c09294f0a35319742f4864f0bda1244092841899b7336c01c86db0a0e53c45f9977099b700e406f8455285e5d5c2e8865d0c9e2fcc26884908a8f151c5f74cb18ba61342625c6cf0e45308e17094628bbf151c2ef8c4a97e717bc2f68045010e00a436d86dd036606b408745df994607c45f980450cae00e4367947b037606cc8d487671962336a2a3cca3268a151c651977f29e2114c2f5910f2ad6308c2f685e900c6106405a8ca30bbe00e436786db0dba1b54a3d81b72472043c0549150aeff328c05a977f0bbe1b6c28385e90bda1154bc78414af23330424d8cb2af1f1b7432e864f092217a42f7929f03364d1abbfcca3024a1b6cbbf8506af1b050498f577f88a603b48f5c5cf09a1311e2c791ea8a8f17ac8878c3d0936128461f8c470bd217b4229841508e2512c5de94e70f221e9ca7884f10a8e2fe40d0936b0386304a2a3c8412896114ca7884f1007250bc620843b2efe304c28a81470a8d5dfe08e80b5008e5dfc8a8547b82e651eabc4c79301394d1665193452f11177e0cb85deaf135e2465d578b8db6141abc4c5e90bda114c20a847126a25e22b72c1412dc95e26a258bceaf0f17a42f591dcaf0b0d6c6545345988a4d146515779998e1454610577587561ceabb1c4d709f54d1605a84ab0bbe197436e85e90bde066c0cb9757253e4d12babc6db0bd217b420c841508aa141a2efc65d0bd2193c2f68491083210540319771023a177ab22c79929c1590e2f5910ea3ef14548fb56098b963312ae1c34d2991512e2f485ed08a6512a658c2350d9e1b6c2f5910f0a722d8c5adcb5b23d5308e65f849b1961144661195c30a22144c60d55c3995a145c60f4c93808e0414649556b893a128465554fb8f360272a2bc6cf0db6011c0258534a5c30114970543b828603eca2b532d8c1a2a82920c0fd22a103fe02280fea3ab17ac2f69608a22b0334165948a992717bc2f680332b85319613082df22cd317e03f80d30139316e3e287f7029609541bb4be780fa02725c0c0c92df12dfe2f585ed29f52dd602380fd0366177a5acc007013927a636e977706811fb607a9240845b093c1a7822c860b035c3f683048c87197c32796448bbf00d488a43f7808a012417b42358bbe0fdc1e089e90cbe1b74bab823507862a9c4a6943a846b28b432183f7078208d432b865f0bd217ac5ac90e505de0bdcb068307061201146498b750e2a1884a1a91a316662c9c598867116fd2d66321823517ce27a436e83432eae0fdc1e086570cbe0bdc022932c8c87190c5ac83b7154d2d661fb83c10cbe1b741cf8aa68de3323c1a58c708c870fdc2ef83c325760f044f486570cbe1b742f48a2d2ada5d8a2efc23514f10fde11a8a7916b228b41fb894918bd0fde2f58b2d0de217a45938c5b16661b8c338872718ca0be45c083a90bbe2a9c18c9221115a22ac42a889b0c862cc41fb86ae992727a436785e90bd6590c38f4c878bd617bc130824298bf317c02486570cbe0f448ea8c5e98cb08d46328c5b0cae197c64982f117cf2f9c6438b7596622dd43ba4c939702319436e89e92eae324c32f865721864cb62f785ed0186046c0144b7593d22dd262fc6dd18bd324e4f482350dba324c1a152018232010c21e92c69927197c32b90c30db61b742f585ef0bda439419e82f105de030c0e581c52659321e4f486cf0e3d2dd6bbc8b7481ff00d42f785ed011e03fc0144c6596b228b262dc3bd1701306662d956a97cf17ac2f7826504852e065ac8b81192627a464392010dba319460c9757068203f40da81cb22a230dc5f3807b029e032cbb7d555016d31964f48c87046a1b742f5834f18ca439419f55558f321f040f05201808e0124bc24b81970227a432f86dd0bd2193c2f7833f0682082c59392010c425d7c95d8b330ce25dd4aaa82bd10220be4598888f0d1a1aba900c9e90dba0d04367864f0e4650bc3a689e90dba0d040928afb0bd22c9c19f820b0cba193c59992012eea124c56c5267982e30943068c1a98cf1b74bab976e96b308d42f585ef0586091c93383df16b2319a933c65f0dba499c4a689492a055e1660c834f18c95e0e6538b30af034aec36e85e90bde17b41de8895268e1062b78d6f1195553cea798c3ca6634cc42248447196d4cc69988ccaade333043068c6aa9e730cc3068c48a88f19c437194f3256132862218449194132a62f585ef2849317ea81955e93d32cc44f483f719a12f56136918c970b511c5fc4b83987631225acd6f1145927a62f485eb04e21c6c38b8b59287a50d49358c5b2346116cbc08b83067627a436e90e70bb927a632e865f0c9e0afc2478315198a32a45ea8c5f08e627a25c1c7170c9e5e043a48271286a17a4a1e8c5b23462d6438d86210db61b741a29205041651245c196e917095e06a1e8c5b04e250d48d186db16b20ce490287170e365e029a7c65f0dba4d3abc0d44915f55bc6b788a7896b32d64598577d8bd217ac935560d8bd217bcb064c5398ae2efc2398c52aef730d414a8c36aeeb253401a865f0dba17bc2f69437074a2a9c1d589db0236029c0145449a8923032ba5cbbd186a0a5c6185645814e)))) (q (q (q (ReplayFast.packedGroup 6 0x315c02b83f30cba193c994828f091602ca0b5c0d9026e047466d8c6518d60114019808722a203cc02780c70f961f443d481cd183a05ac64c82e1018907360198ccb0226300a0b5c04f06a64e7209bc5ef023a17a499380cb00ae1b3c2f585df026e2fc45ef85f316fe05ac0e68049190e225c1a4820f2f0a1c8a107cbed17d2077c02b8bdb101a2f64a1b81d2839b032c09b816b16fe2fa402b811d0bbe2fc42f785e9264e2f7c2f9805300a22f843068c4b0c4e21e43e68bd5051e083a0b5c0cb026e2dfc5f48057023a177c5f885ef0bd24c9c5ef85f30066031c2f58459039a2f6c0b58be10c1a26648e892af17ca0d3c54741cd88b2015c065813716fe2fa41f1811d0bbe2fc42f785e9264e2f7c2f98033018e011c0ad807904c22f8430681cd101e0ff423884cc839b014c028880682d7012464391d1255d04de09b80450066021c0b99150826f0114019808722a2047463285df0bde17a4993804d018e1b3c36e85eb0986031416182e1113e1bc45bf816b039a04dc3bc9611189e315462882350c1a2a841e28a7282d703cc02b865d0db617ac6088c15182e306c93381fd07c608bc550857f02d61f5a3bcc0570de217cc04380c7018a0474022803322a2319436786db0dba17a42f58ccb039a04e42c0961123aa08d43bc8c0917fa1e3c6004779810e1b3c06380c52c2208d402b85f3008a00cc8a880f318ca1de23c7cb5d0c1a2e823bcc04f00a217a408987a30f521eec3e89493042230ac637800716ba05b2378c11d010e031c06282e10586130c022803322a203cc63285df0bde17a4993804f00a230946388c5d193a332c60581130f461ea43c687d129ca4ca4378828f17a905ae02b80310bd217ac0fe85f30ef205ac5d045df88b65e1a2a3c3e30841130e2f7811d0bd24c9c043804500664544079811d18ca013c02880c718b231b40fe80c505860b8464d8353085f1f6c094411d81ae31fa02bcca30a8e015c08e8bc3289610ba08ec547268a05240f087c31946047443084f1268a151c3d29363285e5d5c23884c326d62f3c6178c931841130e8f087a52a7e027a217c0570a8e036406b8c788497035c0f540579946047422a942f2eae015cbc3847110c213c42a38c07179e3344217814901a232bc021843d0496539c04f92f917de00141478c650f125834908424b99460474a1780570a8e2f3c0688c070292092c3c7442fac86328a125c5af0c9e328c08e942f2eae197402b849101de1154268405799460474a178c0700ae5a1c0ca8ca3023a21842788547049653742da8bef185e333c9b194430f465914657424b8a8e0524b43819501ce328ca25811d10c213c422a942f00721b6c36e8045010e31948a880f3021e056c217807918d232bc124826f04961e2421c843d1981092e2a381491946047443084f1008a00e4043915101e604543d587fb2dee308a02bcca32896151c02b80d91975015eb4381951946512c08e942f2eae11c42a387c918062fdc1258bd90bbe1e843cc882d0f82078c02b84c32c86126c60045df99460474a1785eb29c2443c600424b8bde17a49938ca3023a50bc3e48bfb2896300cb4381950bbe11542a380390db61b74022808718ca5bdc8a88bfd17fe043c020824b029e10bc6008439273d1f26651811d10c213c42a380390f920114043915101e6523a3e4cca328961f242f785e9264e328c08e942f01ce00e422a91d10dba0d0abb8c0f7291d1f262a381491946047443084f1008e012cbb894b919460474a17975708e2151c60d8bdb08721f22b43c5ef0bd24c9cb4357718a8e336c651811d10c213c4a5c8c1cad0f328c08e942f2baf1b741a2556b88724662a6ecca3289632eaa3cc43d2331308e651944b0a8e014406c8cdb191631941b88c6b0696308c64c544dabae04629a2cca3023a50bc60353318bd217bc630932724214a2685d9474a48331a4bc29452a35317a42f58634a347096c129825918ba0cec647516784e2468a1abc6570cbe17ac2f782630482090c879835701de4a22665c04724810476651811d0bd217b436d92cb29b90476651811d08a65e54a784bc381ae03445e14c2982a2050c60f44198a2a444208ec54719465134998978f2efe5dc466d811d08322fb45ef956b28f110662a38ca300721b6c2f4864f0bde17b4614815128e6050c60f80fd008e00a4b438418985304742a38ca32f1e5dfcbb88cdb2662513401c91a91996484412b804928f630a2665cca32f1e5dfc665803d0a8e51345c74ccb805e177c9a28191185104762a3977119b6328cbc7977f266251345f88ccb18ba00f40a8802f03c61f043e287990f0e48448b380490586047405e844b2f2151e60a8802f28f131a6021804118d15dc665197932ee248b4bc08774aee3328cbb89799008a17b42f78039010e00a436d86dd039a51ec08d810eaef35de465757998d9e195c3b683dd28c55dc62a38c4b1946011408e81df2ee203fcbcbc33903495e5636d92caaf27151c0ef85d719465e3c02280392efe197436d86dd0c9e17bc2f6979309225a1c014811b068a06540e6810eaf27328c36d85e90bda1062bc7c07700c20472bbfc65d0db617a42f785ed044e4a7c20cd2cb083155ae021803b17d2112c08e547984ae2e3a9a2c02f00562efa8d4c03d0a8e328c2f591a903c60b0c3e087c70f32443c8b39199005e) (ReplayFast.packedGroup 6 0x487c42448e98dd623a2476c27b2ed122ce1d588b291d316343a848e38dca1654b9b47cb875e23523ddd193226a59e23bcc4a126a1182637688e2889b22ec42a96ae875f113430483af04fa48543bc87bb11be24ec47b89432eca44d43e5444d889a18223e5c8e9006600dcb2f92730752507c4804609a42a1de43dd88cb11be23a43048943102e1bb49f9460991961de40328033007201a4304892d11da225448087cb07f20a6c14a83151a7523b690a88df076623dc3dd88cb121259d2474c6e70dca24b4304894291cf1a3c35747cb8ef2019401b803900d624041fc8f890ee6249c26987cb1275238e13c90d68ef348543bc4817a43623da3d0c03f2dc91de6033806500d201ac3bc921f12211de63dd803500721e84a48877911ce23b42c6850b09aa137c47488f3131e22dc42591fd1092238a3bcc7bb007200d4a488779132e22dc4258849102e142c48f84d523fa24024cbc7bb007200d4a4887790f761bb43a889098d3624224c9c6e3249108be117858d0b2625f24c7c68f0ffa205c47449878d1e19aca04497988c649d24aec03f24a9256e3619192923312ec9fd489f8b1e1a6ca04484980ca00cc01c806b09a212523ddc7bb129200d401c94910dea205ca8296110b461dbc2c18848912f43249264849806e00e448c891f1212249c49d894309b619acb759405109e1b8c42a892d2d921884303483d8cd61cfa416c4bb168d205e01c803524151eee3dd8948901b1bd4b9d47bb8dea55e4a8296110b465cec3b785830f42203448487bb127520364be895d131e264c3edc6e50cd65ca23ddc4b30f76261c4bc96130a7a21223ddc6e50cd65ca43dd896c8f9b19ac3dd47cb89763e1a3e4cf1f1ee10ece1d990c08f77162cb9347b9883e44923d0c06b00ce01a40328910875f0ebc860478f80fa0324a7d96f88ef31de44ad858d12b91de62c7859712dd1bc6373924a8ce74df411e871b06c5177e13e83148a8b1c1c18d8740889b0efc22644c3863658e2226c27d0d0a51c2118c049008a198c32c82f6841f038c882418388965ada09bc1830656557a08ac67327d900460088c2080a731fc0668bee8023004408e8053032e3112029c011023a014c0c68c4480a7014c08e8c4480a71b6c36e810f00a60044027805707e605842858115019e32ec2e784590aca143c98f8c06822b04b45f740538dba00440298137022a07362f785e9264e439a08ac11d009e015c6208bf917ba13cc07a80cf022a30fc3d1816b23aa1ebc1528c3c826f004401986db0dba0114096947b021d014e08e8137186a31045fc80db01ea30fc5bf8c3d0a2a014a09bc0110db61b740c6810f025a04dc1078bed0a2a0732107c50f019e033463c8c7d23aa145463a41cd97c62fa40e6946c826f31fc0668bd901ea014c5f6412d806617bc2f692e080a7014c02b84f3107d00465e780d318fe083c008816b23aa04dc5e780c9023a031c02b83f30bd217ac2ef844d025a0d24643854518262f746208c49186653cc61e83530a2a30e45c88c3b038a5ddc19d819e825b2f3c064812d18ca2fba096c44d041e177c008816b23aa04dc08e804f00a601440638057098615146208c3329e630f41f18515084a04b440b800b046115162ef922d04da1b3c32b865f17aa0c4c95d946b2c221dd2261c20f0bbe00440b591d5179e032408e86cf0dba17ac6098bdb24ce06e41b681bb0a222a1a226c20f0bbe0044625416b8d9e1b6c0b58534841f00445e780d30192035408e8c3f17d631e46328c6b196e307436786db0dba06e464c836d03760d4c65f85330a2629aa008c20f179e03540698c7901922fac6328c6b008a047461f8c1d026e031c36786570db61b742f5801100d611742278cc12de211340dc947b19320db40dd858106a61c6465f85390ece2d8c545444d979e03540698c7901922fac6328c6b183a015c1f9865d0c9e123c2f485eb19164abc1a78a8f14fa17cc1fc8c53150a04944f4401198ca31ac0228161183a015c2f485eb0bda10b400891d100f2322c957826704de0d3c62b8cc12de217cc54740119956307436786570db6197c36e8011018a51acb0881ad197e14e411a85810a2e08be623895a841f04dc063962a826f2f3c08e8137041e173c622420f81aa047461f85d1198904de5e780d5023a1b3c36d81370a6a14cc5bf9609187d04de5e78137041e1134663822f1841113602b83f307fb19743278492845f16bc06980c9023a013c02980570bd217ac1178bdd186a30f42ef8c6507c61454a798425168a2e4440983f9107a1512117c5d319a9083e5e780d5197507368ea816b889a514209bc5eb0bda10ca08ec053018e015c06880cb023a04dc5e58bb50bbe31945e98bc116fe2f241f1860d02d62ee40e68bbb01f6083c21287b928a9083e5bf8bc90a2e14545e88bcd0b8258aa0e6c05716fe2f241f180ff038e2edc5e8851726f622720b5c0d1026e04745e585df17a6032c5da8c6517822dfc5e4860d039a0114a43816a839b015c2f485eb006e07344cb416b826e034408e80cb176a31945e08bcb0bbe2f4c5bf8bc90c1a197c36e85eb177605ac5e283a515420e240e58bc6839b17cc5df416b826e034408e80cb176a31945e08bcb0bbe2f4c5bf8bc90c1a015c2f485eb2eee2efc2f98b20826f047406c80c7026e336c0438c6518d605ac2f785e9264e)) (q (ReplayFast.packedGroup 6 0x1c9c2f1802f006200b437784d72ec620d4417883310d21b34455831706322f1446e88c906fa411cb55892a9aaf4344483486d824a00ac018802d082242b42858cf9043a02a418847e58062355c81445f9926625042fc87732a6a23222fcc773005600bc49c866f0e9649141d4892b03ea21b43f282a304f20edc47a41f58cd217e20f9c1f303ea01e281bd0d122a64532115c3c9045539660178031288d17e601780310c4617e223bc4bb08ed355e0158031005a355c0ce8e589fb71364aea4fd58dca1364aea8835103e11f601580310cee11f22fdc6e30bf508060138201090610527e4c145069a2f7ca6190f09f5f0d3c9904f89a216317a7c3c24d069e4ea2413c245048e01dc013842c86af1bbc20f86970b22119426d88270945004e00983569f0b004ca3d4ccb8026332a7bcc01323a53c7e00994869bdb004ca814c81802632026d6c013269d0616009818497e7004c5f94d4f802654b269cc0132c05336e00995329983004ca71428180260a0265fc01326ad328e009967a993b004cb424c99802656f2645c0132671321e00992ee82fb004c0be4c7d8026580263cc0132bbd31d6009941a98df004cae74c6d802655ca635c013215d31a6009919498cf004c86f4c658026561a62ec0132aa1315e009915c98ab004caa94c5380265082628c0132a19311e009919e987f004ca3e4c3d8026501a61dc013279130e600992ac986b004c9e54c33802648d2615c0132349309600992369847004c9174c1d802648e260dc0132465305600991f89823004c8ef48938026224a605c0132139302600991209807004c8ac431180260c42600c01322a12ffe009909a97fb004c8794029802600a203cc01300f110660a3841897db35047f984731fc108ae1158bec8fb30a5c3ec4bfb828a2a2a5fccd4f052e3e125fbc6db2d3e015a5f8c7312c812fb630991532a452fae12292cf284d2fa6ba0965e97cb1a6c375858b0ea242c4b824be38d4a1a841204be1802611648de4bdf828a04a25eec47120ed25f6021897c872b19e41ca493b86a624ea5edc3b918cd2f662c8963c8d931c9c36447d9805e1f625b4c5af16d12f4e373974891231bac4484bd18e565ce25e6c6e52e512f2e372973697931b94b8f480b8086202a46ac4af11a92f1e22d91a8978b19e4bba4bc38b4e42da400c3c310012f0637292be8fab4f9c3ea45bb8b1a16ea089c1410225151e21b854686c309941b04bbf8196522a5ddc3d521ed2ee634797148a6b137429a4bb7807e3b725bbc5a516ed2ed6372968097431964b3b4b918e564b925bfc7272bdd2d763949594968f1cacaf64b4582f25072547c3b92b4d2a2e0189270950b0124a414a7d8b1242a24ccc66d2ba1265e009845d04de477a4c7d4a90b6a479a089c0f5022525f606c956a8013050407a8517001251824b7c701027a153c2d5918492db13742a785068a6b012c023854f0df214d24aad13127de469a4a7d24d24462e224a4c8ab10665cca4a1d719226a5c0a1cac27907560e5439d493b858e09343d949358926124422980e309a124b614c8c5e924f004ca66480b887a13f2210c0cb2ee100263cf880b01720024210491f81ea0a921bfc37f268521c626e86f9240d183e30788710945244600986d10e3a53f413892a692030d8c982836691fb40e46e7849b207d23de21f844720a5237e016802b19e1079e3488855105212bc0f348d588c21a44251412f849e0d3c1ba94c3025d232e16582c91f5d205e6de8dad058e373a3f8c6f922b51856337827705f60a7a27ec02f26350d861b0861489ef0c841a243af897612bc557406b89fa1af427b40698026437c94f4067802601e48e8826f0e3d00e6009804723fd00de067849b017900d61a69474806740fc6a88473206d005637292612ad1004e01c8067075e004c0349215047e205c49d894911aa237c18c83c300660dbc3f889352b521c5c00a4033902e0ebc46a921511be00cc01c8035006e0d1c1d491b5243100e690d88f7007201ac962892c80d7232c01983ab242a486c01b8039125a181c31588fd127500561d78013002a01ac8b7890125411d266e08fdb05a23e8a342cded209e0b447e443bb89423f92032c66d05960b3c8c59659111500ce4a183bb077a0ebc03280690e921a1418788d5119624ec17d83bb077a00cc01b89099faa351c14d8f8087771dbc1dd48fd875e235446582fb11f924062d5842a91fb0ebc46a893511ee237c169c27b05a523ce34995ac91b71da43e5c64d0e8d0eee033894887675b3c88f9612845f1194896961280cf1f2c11787cb00ce24ec1d7806500d20c4c34e874f006600dc1dd88cb05f60ecc90a88f711be0f7cb3a8d391ef10eee1dd806689871dcc3a5406780ce250a1ddc3af00ca01a41dd83132b41019e3e58067045f0f2490a88de80cf130c117806700ca01a403588db21820ea447986e5122123ce49d868f2a6e237a46dd4f709870ebc46a822f1276130c47988fd11b61b94ba348f3878e08bc033806500d201ac488893b0d1e1b9495988de91db1b94b3744c3927619ac26183a911ee21261e388ec905b12ec840422f909200d401c850d0a76487c49d94910a16137c11788f32e0225bc416896c91e722f489f877f278225f2424d21f127619ac01a803910922554a48850b129e1b7cb8188b70efa1cfc1d496389093) (ReplayFast.packedGroup 6 0x19340de876697f3095412c8f80921324246988bf8a13b09ec84e5153880a00a28a8c88f2d9144962048606a243114c26950fd8da61c7c318863300f12d762c7869b0cee0eac13c90fd0e7e1b045ae88aca23f136c93196eaa23b0eac13c86792c0e0e3a882c66d10aa207c23a926d0d594406552887d14ed1c162f5870527b543de2ec85d521e7057c07689268ad715ac88e925e916709e445950f1a19e428418c83c527e91b2623286910d9143ae34788bf84f20eac45f4f798e5612ec23186b3111a212cb5a888096b301147bc421581920022109c4550e26058c88093750ac9014608987a90f261f4410a821300a22d62211c49b29c24ec421150e782b6098c1ad8cc104864464a928618a1bf11240a885b32221435e0169368a19717fca8494aa9033116c2684797886e0f8c24d949d084620643cb50c981ea5152284c42b250a13842844f138a2a03d441f491182c21592283c9110a0d26a629e97030b1a432a4d3c9a713513bde1038242973f368479282c91e612da625689ec950f0d3ca634a618dda1ba43758a86938b12ec53049a993522712560c0e100f12af655e8cfd01a638ea55ec0d501b633da556caad19fa03646784aad81aa034470c4aab808e01241b14aa98092099403c4a8da28a44f251dd0cb2e591a3634986910d1a28ea52aca55095e28e2530c4af13d50a6e14d85f313a5296607a95c294270ebc5568abc875f0ebc55584b3155126de77b8f0b0d563c4a4dacde1170235821fbc6550c9a0fda4d4c9a9079226da4d3c9a7136928365068ac1151a0f0c52c4a0d941a284c1e48a60941b0f1c1e28a0c93c70b2c3c749df93ba278c86889de937b2d8c4de4b5b80ee01cc2b249bd96b62da45cf49b5937a0f0c4da49a7878e0f144d346bd8c761af42b4467386c619cc1328634a1834dfc87d9212a17711b42378028a16f0c7c11350b186fa1c7a857c5a92719229e2de88a70e7d42a6370850507e6015a84ec6930f0120864108474a1371bd48e196330e3d41de13582710685414e33b93df2499413e25d8acc9fb73f6c814831102ea029c0d35029ad22141a7edccdb2b9601e27eac4571cc30fa420b4e5981ee4ea249dc93b2949355e064946e958700ac069919892bf0354a674955895e286a4a0c587143524ce34884b30d0524aeba68a0b078a28421fdd4d108e60fea492c0fb02d9245e13c96a310060e4a483cad505f6286247fc773248923762f486e091931d642c496348eab16243ac87550eae214498947b392aa4c348e6442f86360cfa003c24d0f661e7405b8005000e10ba460c15d0a06534a436c0c923ce2e02435c4db0176107c1a9851c8eb3162445e87550b1222f43ac875690c71bdc315871e8eb3218c34d86eb0dda162445e972d0eb22ca45418b5f26fa08f409e83d706c61c5c82648638b1222f4b96869b0d3a28f228cc6f70a311d6634a875890bb04944b648238b06208c42e86a12c4121762c38ae490630c6c1be83bd06d20cfc12f95e29047161c2c48aea8fe342eca5f47df811a02ca341c5b910ba1ab2324c2fb2afd17e639596e28b4b02c4ad2929e89bf3d6c2db906288fb121c0548c9c88f30d3ca1d44779c5a183473042a38c2a5d143ef41f589ca24cc2fc8917124a11e448e81f512820a8c47f8939005e00c4a2388dd1256243c26e854f24b50a8e0fa894108fa206c40f9181115a2b0c2c3890683eb24e40fa88ff08ee208c40d892b214249143b789470fe246aa0fac939118200ac01786830e8e1d343b783a9128e1fc48d588bb116e21a43f1884b03ea24ac436890f09b215a4324863b25760a8a23cc5f9122e249423c89412cce241c4928939096600ac01688ff0992208c6ae8e6b12560674a7a4479920e00ac01885a511fe39642308677095a24ac23c881f115a20c426f890e906300c433b8907095a00ac2308479103e22b49dc45a5805e00c45be84690b0616944a391ab288e22dc495877d1062355a3f8c58f120d17e649285f912561fc447f8939104707d443584768fe339644a086830e8e24e43b781f5128e218c2c693f68bf324942fc89410cfa208c4a3876f0e8d0a8e15188c888ef00ac01884768bf324942fc87f11239208e2c691ab1046241a418c8c109be3f6c47f44df89be230433b873f2c7632fc47a83ab1191208e45d882911722e2441188fe8fe31bbc46087f111fe11a44af88ab1faa160c483841f1062243c7edc41124ba157c61a48318dca135c0c388312ba93f568df8d57921e5c6449c495f920e208e899883b0dde162c20f90d1030e1884923890e8fe300c433b89072d9a208c5c445f9924a17e447f847d223e49322fcc585118200b42fc886d121e4c8c4178833230243aa2fcc8c10dca21b448744e58bf213943f8890f0dca3f6c41988ab2cf224e23f8c95f11fe24cc6ab891724a61fc44958771208e251c43186e9214254bc4834d578ab2355c45c9029128e3d4e3b890dc8fe3156426e92530fe23d4c2828271081618d26abc8112266411c49592470c42355a4afc4631faa11f4487881b0ab2460401692cb2d3a049426a89170a1a39cc2b4914312bd411e01780310bf719c42fd50298d2a1ff269cc5590ee21bd439048dd8dca3f6c41b9678906b114c26644e589ca5bf448e44e58bf224cc487891d118231e447a8835122e1be427285992392553c69c48358dca))) (q (q (ReplayFast.packedGroup 6 0x46a28e8c045018a5784188403980720de409f4a2593a60bec51251c985322f9a8dfc4490f41437e03e8d489b03314401481ff068935f66fe961903ea397c8df8d711afa360401f851321bd46fe01e919aa37b05340a08e94a36b555405c4dfd828605446fe4e5f889210f472f4d839b0601f468150f5a1ea3db47ae843b232946a60668da6a1af552c05383109b93372486b9027234f03b4b1550d7824a002c6e490d70b9e467e9c4871c89a703b40af8125233e11642e784d32742491c058850b0dbe0d149a3826900364d828cfc1252596143436f84e108a6121c1a2841504d24b6c04bd4b1012d435e07681250ba64a1c38c850c9b93002c09281a901d23c6422c816321ae372426986df248e02c41a2934704d2006c03c50d78ab23c6279ec03906f23b1278cc1250352068c04492cb0a1a1b7c2708453090e025c97984149ddb17bc32786dd2a360d0a6c8c73127ba1fd6160813e83d30524b7095b280171fd400586ab03d240620f5c04328f107a60f580ed03d258ac7d8484593a20bec51141eb8fea07ac27881251c9a36447a341eb83d23bb41dc83bd024a1fd40058fb108b24e4c0d0884512da157c12d84f11c9207ac7d48f3d06360cc47628f191d1e0a5c3d0862500a13cf65fb87750e621bd408584f11e793ea62788bde9e7b4dd477d8f3d1f523a3a125c1490232443412541eb89e22f7c68f41e983d207c4092800b0d561fd472385af09e23cfc9218efc83d307c42d787f5024a13c40f4884503d63d1c7268efd829251320f5c7f503d2211409285af09e217340f54e55829a112408c90d70f52000cbc4484581ae034c68f41eb9c9207ac0a4814d1e8107ae08c87a50f8607ac7a141e9908a16bc09281951caa3d1c7268efd01ae07a272ac1251ca9211609288450351445635582f91ac240bc49689b6a04f03b4092900fa50e14327d8c12527121c8a7d4c4430f411fd627887f50016096c1164ec5820a04fa72ac0e90b9a14342438834908b0494976834703461b7c04492cb0a16025c2ad821f25b654423face5500161aac17c8125108a3ea43fa80d31f623f247388ec515793ec6092819b1a011fd6092800b0d5639ac7d488450fea3ec4368871e8feb3ea407687f5077a21143ba86f50e46157426847f59f52211472a800b04b61aac09292ed279a1b4c18d8fc91c9e39c476281a719fa0a643e98dfb028a0ddc3fa91e1013b027403e81ad1af53b160928fc925da1b7c814850b06361b4c1a393cd1d8a0394706900f0eea1f4c6fd80fb29921e341a783dd27aa38aa807c895257653d4a944fc9a5da1b7c7d8c125205203b42684fa9824a395470e4efb92da1dd437a87230abe070c3e993b72c225d9c404963721813bb697686df1b91211672a800b0d56049427885af108a39467288e1b1cee174c734484584b611244224e519ca2173c2e88e709ca338642e68e208f1b38343c68e509d8b06349d08e189cab002c06b814f1caa0782753cd0519fa173467f4e55829e096c3ca4dc9824a06a49d0850a8017002c6e48f4501ae13c40928bdf1c9538be03e82cb2edd1e563ca87c49b930964278822d02ad364606b8bdf829252f408c47d38e46157c2a7813e8017408c278800b024a39ec9b587ab0ff6051412c837686e3049481483708f1b03ec7e4400b84b213c40058349233e055e0928e7a801709640ab800a884f344c62f8e8a82af13c4092822d02ad0dc69b092ca82af06d4700400b84b2002c0ab84f1045b052c3e9811882af012417c81251c0239540d98d830596055c1dc819b1a061e3c14b8e2704be4f5487d942d217a103c66d415782ae01249e68347027e097c87293d503de4f3c2138078801736440058fa909e20494725936b0f461e64116900f035e06e477d95151b91002e2788d9100164dac3d587fb028a0be47ce8376801704947178d9105f23e740058e55069e05141b887f30f5e04945ef80fb035e383a005c34f028a002c1b8422d86a64c82005c7f30f1a0b1c116800b1f9136460928d911c96380475381251b22380418d81b526853a9e0928e2f05f206cc6c182c91ba206d472a4dd187820d2c1768a0a9b2313c46c88ebb1f52469c16381b31b9203340d58efb01ee522c6d7d36f022d364681384f1029604643d187991b5e37447538ec5035e06e474595151b2137460da8fb1036606ac6e895151e0136be1a58ea7036606ac6d791151dd9409e17c8f9d09e2409c8cf91a7a01e06d475d502785f23e7427883c1233e3aec7d482c7204e469c380831b06c9469e50581b305d9409e0ab83c1024a409c1de93cd12da46969bf813ea04f07c43ba9026a33f052c9d38118a32b387c3d08e98a30b0584a694fcf8e621cbc3ba4fa38b0e163c58a4547893653849d885469f3b3e8c7ce825b049a3ea27cecfa31f3a09447e74fa3849e097412c8fa29f573eac1268fd086b30d64b38515d887e0fee03e83faa03700f424d843900b5404e0ad8cc08fbb0974afa43adabb20e243d587dd07592abe0a0834d298a00d2003c2c9000d002625080089003050c0a08e12801b2db45578a3910022a02002d1f109e6001400683faa02310e424c80089a935c3404e42159a92371480d90132022391c21b84a1042941768408d6b08e641728adc3f118a145665cb849d093237623b3c767037a1da2698c76f0dea236c3b786f50e8e) (ReplayFast.packedGroup 6 0x138c3d183450f5e09a42258edf19da093467888351f7d33c6a3a891f06923ed488b861921c933b607a803f0f42528421c906a8897012c2258078981f03eca2c475d813a00e4005812509e23c2473780f7022e1ea43c9875d1abe034c496946f205a0a5c19b8f908ebb00e40928e6f013a3c24028800b033640b426f8ed502821d740668303075a377c0dc90428ebb00e4005805109be3b540cd80e502be1c640928e6f09e24b2c28690790dbe138427184dd068a1d743d0824d1f7620d65fe8a8b03fe103c05393468ebb10ec942906689bf1c640af92cb041b138c26e820c813b002c028815f00720494278818f031a027484786ab04b639c46b0902f01a60a640d58ed70f42352421a843d0c4a01f483487cf1bc2012c7c980df04d201e204ec00b0e32027426f86ab00a206ac0c6818f0072049427892cb0a1a13743ae80cd01a606b4674475d84b61d7440a87a1089210f49429060902b3b4472a8d0c8ebb096c3ae87a1089240ac14c8d5a8ebb343414c8ebe813b137c12d86ab00a2002c0d5818d031e00e417c81251c9e33f414c8719024a063467e802b1bf62af473484492a3a1e4404e44df80161c6401c805120fe055c0d5818d031e049427892cb0e26138427187a90f263b7c01f80f509be35a406d8d49014601ec25c8a8b0f4209347e244df81b60c04a508d65053240c2028c03900a2423c355908084973bdc872834484231cc49db875d020d01460288719001507ee134834480a3084400581fb024a06a419b92cb09ba143401c84f1250a092c87680510d563d5c7498e191e263d82028c83500a233b2125c0d704961aac73581491b1604643d48ecb20c2525c7c5424b9a52092c676421183f6049496584dd0342349400541fb99e21aac60780390016049427892cb0a1a138427184dd06fa0e1409f8e6b03f63a4c8768f611e2633fa0fdc6ab03460cdc1c28e6b0706096c0a48d8b02321ea440a87d11afa137c025844b228601e430580ad014a060c01485f103f6189c10884491f1935f6355824b1cd533c660780390016049427892cb0346138c26e83372bf60e1409f8ced1afa3dc2676c8351cde387c7008e751c4e37f42228d29007e00bc12991d6981f04940ca8089259613842718a8b1b021aac96584dd024a4e2428692850c3a00e400584f11a4a33c460784df1b163a4c7928ced1ec1362e016825b01ae052490044df89be41826c0c039106a4b2c26e81250a1a4a1400584f11a4a43d473d8d7d849634a683f85b7210934960ac837d1d8933fe9428f56981f092c6074cf19c5639a46fd8e5d19db14543068b02981f3a4c7ab90ed1ec203d428a91ee951701246c0483581ae036c7b34039807203b441a893b88b247aa41ac03901da0494286845309a200e409293890ba61c723ecc1190226053476d47138232044c0a68ed88b830e0c03c4485807a362a240d3a10a19081606680d319c100e60058dc9065a0cdc17c812509e200e4264938508e2081422c816316b2134406380e903421c6424084850b823a6c7918d2b21be369a2e0c4f1029204643d287c3018e0782242c7190b821214710448182c60df424045c192da38c2242c0c717ee39ec12d84f10e321c4c7018e67181e4dd40a18a8b1cb512064b68ec4840b00e426484710016372419b812509e24b2c28684e309ba114c9d08481090a4a14268893500da031c106820517be46f4028811919da1ea2102c12500164b2c27184dd00da08340638337040a38446f88e1b19e2387c12b8297007e11240a3912a840b13c4092800b077a4b2c27184dd0a1a4a140d0806d041a031c02e8e7b04b639f43ba8d7d25961b5c0928bf70ec61d7c0ba85c10cca081418845c19bfa37fc729893b1c5908361be813e8073156401c40519e423a646948253052e08343d040398b8200e4b4e85af0016372419b812509e24b2c28684e108a64a1441a8415018e03a42f887d9049646f408c87a919da3c8474c8d29052e0142676d1bd005a096c0f58f59237e3a423ecc5af0956399412d8e5f1ca233b42e38e031cee399c3ec8e2899db37f472f825b1a4a00fc6768cff1586537a676c03f19da00ac20c91110a26398a692cdf31bf2202ca6f4ced99e633ec67687d9805e10622e0c0392d3a002c6e4832d066e15640ac8047024a4b2c28684e109c6114c41a8415027e03a4302835b034219540ba8209062100e6b4e85af0016372419b84ab024a13c426384c5007206842e08d250a7617340b18bfd1c621f641258ea701a634aa753cf151d4e3d7c74d843d0f413a9e78a91951e4234a479381fd2a151f663ec8e209c634a1421583ed0a151f6606b8e811cce380c7148ea71c6210f40a187d89a4b002cb4e84c7098a049401c81a10b8216bc6e48337077213c49c4850923a23c6c06b80d3060634946848d210a2a273278dc02d1eda096c12591bd02321ea40f58f591d22525c78d4f6d84963c8474c8f5d1eda094c21d87a0a3a3474406b80d319e147462d78e651cbe096c2558e511bfa131426385af07060e146338bfd007618742728b8e9e7b58440624e518b5e237c7288df11c2e106601f84189ccb387c7008e751a06399471380d71bfa00fc015843b0a2a094c88845c182b23cf201cc4c5098e5a740058dc9065a0cdc09281950152121c286850b02c617042718bfd007247440ea51a981ae)) (q (ReplayFast.packedGroup 6 0x142c2ff975e817f1adc31b86b4812b370c79d8e4501963bf201ccfef1c8a3acc9ae900880170be4005809504e21c4438d8039011b0ee409292cb0a1a1b7c27084e308ae0d1497994ab0c6a02c48c186870cb657ac61d4039811a0254005871b070a0df41388039024a13c4965850d12da138c22b9397027e02fc3c68507293607e40768845105a35ac6f48e7d29ce4c643ec40bf812a0df4005871b2596138c1c2812512da04fc046850d272e4f1c388827100720be427880bf0faa18ac0f89505228607bc8908610817f049428684572596138c36f84110c6a1a8c27b8507293603b49cc82f121f608e48748c0301320c42046ca550dbe0254005871b0072049428681e9012a002c38d81250a1a0fcc04693c700725b4c31080bf0752122491e866b21ba1202244c0950016023438880392a0902fe04a800b0e3604942868a550db61b7c36b838504e2080405f878d22cd023652a86df012a002c38d8039024a143404681e987724bcc0d480b10fa9023601c96d3012a07a4005871b024a2954286845707e61b7c9e3838504e21884046923d0f1a19ac03c80bf075212064aa8a2527a6175205fc1a9068a02b4865408d807202540f4800b0e36049452a850d08ae0df4271838509ba04fc36d86df0dae4f1c388827105f213c41008337090202348a1863527a61324308408d88ae138436f84f72b46023403c83110bfa02fc07844818dae1b7c36d871b024a1434100833706fa138c1c284dd027e4f1c278848109121f5431591430c2316b44de8a2e8913115c2088489011a49aa100c457024a06a41a285ff24d64d1c351820083d3002c04a871b024a143422b838506fa09c401c84f10bba3c641dc83b1012e07a4005809504e20e1438d8a55007217642ee8f190762049428684570772025c0d081c7066e0ea427085fd095613741be96d30c4202340b3858305f2072493282ed0d1608a430886b9141227dc502903713dd1ae641a8b328c2319ac356888f111a222c89987ff0efa428439d86b9232618445508395140d025e074809694ab0254005871b259528be8388e7f1dc64224841893388723c4a469c0a512651c26335866f11a5023636f95a301190256092803909e21c22046c6db0da21b5c35184f70622023404a81a0925b0c7c1908c2b18064e6404c4661868624b486586518ca219842484955a4421b8c99b4907920e271a499c17503411c2681287091cf924b6387845d20ee4ddc46e8634907f0174628483594ee59d45524815813a4cf23e7c125003a57ac32d91832d511e3646b82fb11991d7603c801d2d5107a6bc183df12563d3c72b81e91aa51c2612c822c8b97417c8388deb210635b41f1915c89ef1a8caf54051963a24cc574403980161c5c005871500720ee41de800b0c4204943ae833109ee01442ff850c89ef00e43ae83310b961cc400581250e1242a41dc86a509ba09ac28684570bfe43ec27b475d824a0d0c389c6df25951756422923d0cd61cfc456881f0e26271c2ea89ce8e270bec4838a210bab12eca8345cb80720ee41de800b0c4204943ba969d2596143436f8457068641dc2ff90fb0c6a014435184f7a50a4b7a26fc427075b12ec2578ae08603391c3c68dfa852f28bc52a8a30841b03346d041098212271c25789c882130bec4aa8906813b0c8436f80a91855014691e9127144900e600592ed0dbe1c54965400b85f20494278800b0072027410689b700a204243558e711ac203dc06981170f521e4c88a946f066e4ba2084cd6f1d02034c07b81170f521e4ca37892d052e3e6c19b903480a300e404e82f9041a26dc005805102be0494278819b01ca0c04355825b1ce240bc01680f7022e1ea43e881091dae050426f84f704d2330483481eb019a0c0c1d68de10372411227bd02f068a172c7c944df824a08348cf410989e20c043558125041a00e4738809d05f226dc07b81170f521f44028819b205e039400580470baa137c13481b520260dc41d0904520d21b440848389247e187499644dfa05e0d1427b84df1f2517560af93c72596138c26e81b7027e1754a5a89bd2105172e36f8295265240a45fe923e89bf0c7c14a932921ce48fa180d08f041b137c18080510016027401c812509e2069c19b8ced041a1c6412d86ab0b961c4c3ae84490c4a356c3e78f8c8ebb4dac3d48141007e2b0c6ae4713807e096c17c8abd1c1a33f47348e25005611240a382971f11172e12d8dfb1a1a3a7406982971029137e0058719024a014400584df01ca066c180825b0d5602740af803909e24b2c28686df068a09a422587130b9600b40a0936b0f521d748158f0320c207ac0668303075a376c0dc903c8ebb03d412d84490f420334789883f1baa144c0dd90648b97066c072812525961b7c1a282690fbe057c286844b09ba13c47068e691cbe39742e585150eb91f7e44a92bb29ea02cc01082268ebb049472e877506fa58648728b030c1a38aa2e5c5af0b96303c73647138d5600e476944458d121f7a213cad72dd22b42180c8350eba0144005809d024a13c40d3833719da083438c80db1cf61c4c3d48793084e11143d0825306023bac62f8d2e888b111425c8d6512be3c32213c4271a260a5c7504ced8e324b2a106c15f041920d60058719001601443ae815709be03940cd80db02be049427892cb2712143438986df09c2) (q (ReplayFast.packedGroup 6 0x4b2c27193890e461c74afd8383070a137409f8071066e02541de8775012e1434278815703d207cc997816483e707a471f9287018e052408c87a903e63ffc7be82e7250a3f9a0f9ceb11efe525c80241e99e66367468e8e131d1a3ce478b844901921e820b2c2711c8638f467b8df51c4637f4224802b01a200fc0f44157824a002c04692cb09c64e24391871d2bf60e0c1c284dd027e01c419b8095077a1dd404b84f1061a463418a82c3018e055c0b281f3237a04643d48f6b0f2608b425d8d2729ce368a116d0e31d26525c78e41f3829234a408c87a30f521e640f9822d0966378c9a98d62845b376c5c08d5a83e716dc76994971f1d059670e8e730b6e39aa0abc1252596137427193890e460e14afd813f09e2115c96584dd09c604949c48723070a57ec09f84f102ae43b446f8df11c22387c70d803f028e07a20abc1252596137427193890e460e14afd813f25961374092850d250a055a04bc50d032a0594b0e4095824a4e243918383070a01c419b83b12596137427195fb027e1c7428684f125ee0b6404a81a1072a16bc09f80971c7e09c42108f171e71025e2d7813f0b8e025c1388f331d1a3cdc289978c812f37d4400829c812b14342788097032a02540b2c04501ba4cf42058078812b16bc0b2809483d3095c8eb41658b5e074c0b2928507be07a416180fb03e6045c3d187a50f321ebc3e1822d2a822efc20c42d9866e0c348c6831510ca01740638125034216bc96584dd0dbe1434278817506224a14ad184e505b2115e77e90ed237a04643d688470a963daa16cc12509e2055c87682d882af04942788dfd03c61f1442081571cbe152c73942a385463e02210c27121da367474693350f41106606c8db883f7099c1368342826704940fd92ec80e34b2c36f81250a1a06a40d1834502660224038440581a23bf21cac045038e175c071845300f109c60a48119221a09c204bc453012d0b9e08c880b0f510b6670f8e111c3637c470b825708310a767218e231c8238f467b8df51c2600bc12b84490a26034401f911084e3078c132c0d101963392116cf331d1a247c79742019c8233dc6bb87791c7107ce71e8e5f23ee38e20f4cdf51d1a10846c441659dca381c7788e85266652e204acf391c8637042108ef480e30254038840b184504ce092801b00ba4d1c9238c22812b138403c8311015a087420a408d801604942788095051e0ee40b281a9034e06ac046871b08ba1c542af870f25ba0d1c976826b0dbe18d4099899700f2031c06f8e451d66351c6a4807d1b8504ce1dc805d0f9e13dc189408d877204940b281a9259614349c481330dbe115c208907725da49ac0468717182a03ac27b938e82cb0ee409280b1015604cc38d845d0abe4b741a392ed04d61b7c03c850b003a4f92099c1252596143436f84e129560d1204ac00b02661c5c138837d070a1c6c04a970f024a25b496584e3027e143427890011c8a3acc3ec80f50f461ebc15292851fdd025609987170016401c186813300161c5c80387112a0a0494099871b25961b7c36b850d17ee080443281a104e20c5402e918d09e2002c38b8385278e138c22b896d06fa04fc04a83370e2205d418895a32476184204ac5af0bb217745ea809702ca0252099c12512da002c27881e902661c542af81f3053a0c8418d8331027e08b4132826f03f108b6b878fd11c8a2fe4116429d83e604cc38a8125001641dcb87900683e704cc2af8715024a25b400584f103e60924132907704de0c8418d8fd11e7639147d2813f029e046475987ab069e4de20f9c1f302661c54092800b09e20a7428586df068643ec16c830d1fa239147d2824f04590b66099845d03e6049414e850b0dbe0d0c87d86350e1e25b43518e310c3d0a76099845d03e618d4305855f0e2a07a4092896d17ee002c27884ff072a0c8418d831f066204fc14e823f061a3e947e88f3b1c8a3e04759824f26b6053c08c87a50fad0a76092896d00162fdc099855f09fe0e54190831b027e07a418f86d908ba07cc38a83bd0c6a1a8c14e840507ca0f9c34492df0cca0b641738fd11c8a3acc7ee8481869a4c821cac715276a0d0c6429527231a1982151d4931f4907ce31981330abe1c5422e8125001607cc28586df09c2138c1a1821d053b0a7401488d300f10a76023804900ba0c540fccfd11c8a3e947d78eb283e704cc2af8715024a002c20485ff068618cc0f9805d062a401a0f9cc5111a643f2099c1e9077a04944b692cb0a1a4e2439086df08ae41dc1a185ff2ebe43ec31a801b026607cc0fc4133824a4b2c36f83430a1a17fc22b90770c6a43ec9c4872103d20ef44b6813303f31dd435081f88267049496586df068614342ff975f0036115c83b863521f61384a55938912da1204186813300f2319c05680f10bae05960e381a0826704940b28133024a01b44b696ed0a1a4e2496584e10dbe0d0ca5585ff21f6115c83b86352ebe0084240830d1a7216bc10583f303d20ef41d48621001613c41ef85091772031496f83950342026c14e82a30912268c71a8f2d084236d2244c9a31ddd0a7633589550d5e0a744e943958752059c0ca9387095602fc446888b0ffe1df43f083950546440452e90f1141d0a8e56289c3142e0a8c53143958cd625544e983950c2a2852240c6a303f34a1430f41e9824a0d1c97686df063e) (ReplayFast.packedGroup 6 0x130425e84b7166d025e04a807180e2341a04ac0c901aa366a038cd171f5e346a01cc0010336023401c84d31f924bb42e7871280730004072819b024a00dc01c88950fbe02cc1a280170dbe0dc201cc037000203940cd808d024a01c40fb80392596143436f8094807300040fb970f01ca002c09284f10ba217142ab8cc100f2011c01c4071800200dcb8780e5031a066c046800b024a13c403889b71c8a03dc08b87a30f320274965850d0dbe4bb40af8ff91b86112c04b409d82c233047fc8dc3012f53847f7407181ca066c09287750dea01c4965850d0e461b7c0af8095812a103c205951f268d025603c94b1003602cc923934680e303940b087190aba526c1a394b1003602cc9238226806f0004072818d03360234005812509e201dc03081330dbe027428595290be2088c1a3826304da33b44db8e4501ee045c3d487d105450006046800b024a13c4038809500ee025c0d481a1077a000404781bf014a00dc0e393850b5e5a742e682651c6238fc0a481190f461ebc20282db9a16350c69e8517219109960058f3a806f023404a8125012e06a41de80010342023c05282490016099413885af024a06840df84f1006d09c613880d101b234fa138cd1d01aa3cc2132c08d012a049404b81a9077a00040d0808f014a01c40df800b09e21064082c3bd014a01840928bf70eea1c647e784890dbe0c8418d831f066230ac628850b04e644941f383e50d12586412386a525390296030812517ee0c3413381fb0db21b7c1908c2b18a2142c89283e70d120b6a000c09700e2000404a80a50ab204940d4800b0a0e401a052c097024a06840008105012a023413681fb0da60c6c3e94001824a025c04a8071001613c4000826504e24e142d780a484e3025404b8001024a0684037806100ee07ec36f8321099a05d461542658b9a4e1210bc2651b3a032468e4001824a0254038800b00020e520f4c1e904e2085a1cac07300de018403b900705b307ec3698066806f0e5471f4001824a0254124808d001613c40008157084238fa000c125012e01c44b68719012a01dc046830d058600dc5568000806f025c04a8077011a0494278803703d22f7a01bc03704e20b646d0427181aa033c67042179a4603246d041e981a203640658ce8812f085c092809504e2025c0fd80710016401c28481e8842f049404a8271012e4cf404381e9032a01842a582170686098c104828528c5152e188850b021e454a244c12500c21c647e7870b06861b8410b831084e301c404a81e904e2122400590070a131564283c3bd00e604945fb87751f9e25b41608d91027e084436f921304be0dfa244c00b04e2401c038855909110e5677e8394891302540f48195077a58743ba44579f960d347eb4271812a01dc038807300de018409281fb0da6019c04a826100de018409281fb013a02cc045830d011a099c03b86df0a1654a4302864d05ee07a41de827107ba1dd2138c08d012a07a4136812503f61b4c190831b0fa6065403885c303a907a60378061024a04cc04e8c22812b01c40468125001613c404a81a9034207a41388457037e558420cce451ff23cec75980d90832044a22bd18d200d09c602281250342023400584f10e32157c2ae81bf16b201e406380e11c7e09c47988f391d1a43fc14e4271824a002c2ae855f008a01e406380e11f5238fa0f5cff703d63f920f4c125012a002c13881e9200e0c3418a80c71ee639f416184f1029204643d187991dfa26d42598d6b26a637a2204c6fb216107a613881e9012a463400584091e76002c278814902321ea43c98dc31a8e539c23884c8881304940058e4484e3049400584f1081209c40ab8e3f17be3cd2210cfa9072b3cc479c8e8d053b111c3d04271881204940468095034206a41de81e900e21c644b6855f17ee1dd4398870b021610842ae830d062a031c161896d00023ea401bc39505b209c408987a30f322e0401b8e311a4109c601e802d1a123a647478b8102961f743ce40039b8a363401a8dcc80033874161896d045a00046bf8003097612cc9a88d00800733f403e976e8003078c3e087c50f3209c400180011b0638c414e81e30f821e6443680bd19fa126c67d4409824a023404a81a103520ef40f480710e3225b42af8bf70eea1cc4385810b0842157400584f1231a38fc22b876309a2031c5ef8d9d1a3a3cdc746807d26e61284204445789e213440638fa91d1a43fc7958f2d01ea1e841a693a488433b1418d8efa88331ea40a48ff92016351c7598447007e4e6c27e825d1f020cdc7e844099c623cba1cac02d1b3e36846c28da5029600fc089825d088e4b1a16ccd231d262e049b78112853b35e43ee8d7a84e302dc6bf422d829e050c6fb40a59c8a09c479d40958016023403881e9012a5bd48034095824a2fdc04a83bd032a1dd44b6855f0aba0594052961c83e7400c2da8ff2814b1cc42ae855f024a011c16082111b2201e409f84e1014a4dfc90981ff0051025638c809483d315640384165808a037403c4095824a068c044809482af4cd49998db8812f011440a4095824a0d1c97686df063e142c1139247081220fc6114071811a002c09292cb27121b7c27184dd0e461c74afd8383070a04fc03883bd066e02543ba80970342055c022808f038e0c440e2961123b22024122865b0411055e092800b011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc7f6429d888610f47ef4295829e465a132c98b171d07f614a89d283db1aac7b841839c261aac70f41339f9a1aac81141199c661aac72541179e561aac7a241059cf61aac71f40d587b20d8a055c04300823a8a052c041007a361a04fc09f1f06095c811409f84aa09747cb409d8092098403c408d89563d442238439250a3d7203dc03d221501c607b94a080b316d42db8ffc80ab00b4a33404f88620fc201bc14b02920504747400d813a38ea005c0451581000e1f59618800300dc02a812500020ee400192cb0dbe0d14099850d006e4bb40af808d25b601c427082190772049400595c7082a018c7ed400b843204941dc81a7054e06bc7ed8a8500c64e1c20a4003806e07c4005800d200e013c006803702c2023400092db0772049427880eb0626330413e8059034e06b40d881af02f2494400182191fb6018c00e8a85270e1054285905d0b9613745b1895280070ee409285a5000501661dc812501620ab4001404f80020ee4092821f07060d1a006c03702c2023400092db07724aec005812509e21dd438c800d0aba1c2c98592ed068e069c0d586df043e142c03d95c703061054b0c801d1dee01e47ce80df00b2013a03dc0eb0626304415386a5009251acb084037811a000496d83b9024a06a401b8071814e02c41dc81252596143427084e31516105403190d6806f00041dc8125035202ac058808d25b6002c006803700060ab48034003868a0d1c36f81630a1640a4001403783fa401a006c0ab01620ee409287190aba157c97683470dbe087c3ae4003aa1e01e2000c00103e2049401b80010006037c807800c806f0034000800301be24ea006c00b00e2401c00081f1024a00dc9c4850d00e2000400180df008a023400584f11f620dbc0af81b9035a06ec0d983a1070657ec03c844b08164cf40d383a9077a0cdc3ba96112c32031403d8d41014a00343d48843022e38f46fa8e3b1c7239040a38548801b1e4c04f800d1fee3dec75694971fe1003625784bb001900de000800301be01140b080370aba01e201bc00103e200da052c0d51fe5025e1a78372806f00dc124800100e2000c046800b024a13c40d681bb037206cc0d380971c8a351c7fc900b1d66035414e4097877a092403b812517ee13c40828fcf0e321dd4011802100f6030c38593c5101210b4123827300720cc49ba8bed012e37d455e8e331c722fec71b4097812e1ea43c9809f01aa02767e58ead1f5e3e7a038c0010006037c0468125061a0c540fe83bd0186029202cce3f013a00ac04b87a900b20994238818300e23f2c0a581ea80e312e43d08eb080b336e46e0829d1b11000e000800300ab01340f89026809b03b449d403999ee351c6858d330e323ebc69b40038002000cb8780390016049402a81a7009a350471f800b035613c408b87a30f521e643c98dbd29ce06bc03894bf170231ec63b80651fad01360008125007201540d381ab00160004001970f024a023401c8055034e01640b084f103de06bc6608e3f009a1c64803409d819203546dc404d812e01343d18d891b6636d43d78034809b025c038804d1fee09747e5405989e235146a381ab009e097438c8d3680ab00040c780032e1e00e4046800b024a13c404e92cb0a1a138c26e81ed03de112c15180552bf604fa02ac125001638fc046800b09e23ec419b80551b7636e46c489331b6d0156064803d022e01343d4807100aa01647fb84fd1ef5045e9b58119029a3aba04ec18f011a002c09284f102c207bc66082a3013a045c2ae804700f102760c7800b024a13c44db8e4501ee36bc04e411799820234005812509e21c642ae807900923e7408b42a39a32339467b8d3f1a7a03dc0428daf29450996015803d29ce1e443d380971bea38ec7218e33028a1f72001c00103e24e1400141fb9b864d446a34003807200040468125001613c400181a702661b7c0d581fb0a1507f6133826d068d07ee0d3824900c205d462883e507060d1c133825f009e045e71f8097009a36a46c48faf1b6501363d4802b019201c40264097a6d604640a58eaa80e31e8c3d487990f2652fc25794e68007000c038409587061c8a027c04f19ed01c604683831f61000e00081f100050136756814103d5000e0058003200e01cc037806100ee049416c40038002063c1de8039011a002c09287750e3225b438580030a0e38fc398824900ee2fdc278804d01ee045c3d187a90f321e4c027807117da13fc9ba93dd2c7e0c7c1398dbd0192522c16182471c625862038d4e712be36e2027cce51a8a34fc68580cf053901366cb8ef51d0a3bc468c80c90539000e000824900c201dc01c808d024a13c4186826704c207ec16196110d4a0f74ad486df036e51ac718892d051231441f08003009a013c03880971ae202546fd409781f6025c04a8d79150e35d204ad48b0f36025204bce47150e38aa04ad4e7097612bc73d847716d901c60fb80c91af5013e67e8cdd19ea340c67d860d088e108a026ccef1bde38347048d731c1e382c702802b012a0514306901a8007013402780f7022e1e8c3d487990f5e1e4ca45800300e2533c25c87a11b1d01c66718ce71f5e337a027c071009e3a2c7438e831d12052c173404f82261e8c3cc8b811b2a3ebc6cc404d805a013c02681190f461ebc04b80f703ee000c04280c90eee34b40fe8d3483ef) (ReplayFast.packedGroup 6 0x2304a158b4d0aca10d40c894990e320ee42d483450552549c89781d3013e0b7c06a80ab0db20d2c24281f70f924d241ca43458ebe1d8c38a877116b643540ae8cc12c32064438587190b520aa40e98345220e43941f7cef7067d0aa60ae87710f221c6439880fd02aa2f6c6c892ff07de0aa21ecceb11c7e3f347d78fa0809f11dc25d8aff15e24ae458b40038e2a1c64130804f0e621a8400183b90be1013e38a87310002098402787610d72137c0c6860d0ee24354a4c8b5b0e161c641dc80870b6e1c3c01b818d03ea58441ed912f048a07b42058f9d02ae0f62027c26109be063430680a700021dc45ad870b0e320ee48ec86a5010e44bca8981ff0f0e013c0ed478780021dc430682610e16021c26f818d08aa15940ad81da89bf183413080010ee24354a4c876f0e161c6438a83b909be068a387c15b279a4eda35cd6170f0e4d6226fcb5b230a0584a159611010e44bc35c83db036a09141a3820b09be1b267828e6b1da640647dc8ff301ee3e1a35cc73123b2077432b8107261604fa306c0010ee21d8c38a87190e1e1ae436481c321aa52643b783b90c191e46031805f0ac91836a158b4d0b0616a430646c98772068a35cc76f0e2a00043b887630e321c3ca158b4d0b064354a4c83b90b5206dc306c3472616082c87286d909be0d2a2fec1d5276e07622f8c341068e1b7415442618ee20ee400087310e161b240ae88c10aca018c22c82610d0e123c32e95a508d6119c080821900510986130800121aa2d6c38585f12c220c4a2f8c3b904c2000486a8b5b0ae64764364815d1982159422c84350e2a5864460942b0ede1c2c38c85f1056e0a8c108820b066a08643c890e51f3a02ac35c827103da0dbc8cc87f90bfa137e24284df2912188c30646b981563e74151828f03721ae409984df0f4605143d3c6ab1d611ae67dc8ff30d720b246ee47a383ee444c0994797869e001a3a4c1f50f42023604687488d93000413083b90d9206a23a4c183064200fc3f646c9a1aa2d6c2b991d9035e069a2b9c6a5062608b2130c3b90002170c3b1875b0ebe43545ad87150e321dbc2b985eb0c9e1b7432f865d10c217c4a218a85068205745f0848f0f2e16a413045738002170c86a962b0002170c86a87a311821b242e180010f4605742b280630e2a2d6c86a8cc12c321cc43b1875b020223043b787190ebe0ee43cb826118de06940bfc17f0ae6456c3704261a5b6160c0d281c3038e441c3a4831304fa098417b4797ac324b6c3af875b0ec6160c0db91070b5206ec3a4831304fa51ac130d0e504c20cfa3a4cb4d051e0adc97e90e50e920d2c36c4749890a0a5c40b86890e9235047f48fe10c461e5a3d1c3b90f391e8638884bf09622b823cec1a90362069a3cdccd119765dcc2424423807e108a3c8d59f24dd12e617384b9171d1e1e22a95768eef021cb0e475d8d4a1d84b1142a3806200ac151473b88aa0fa4a9044398872111c7f6442ba4fa5864ad4842b004e08fa389c0d707b31c441ec84b920fd07fe0ff8be28e2307d48cd470fa5b6585a36cca6914ce29b45e68a768da758ac24746c9ac56125235ccd5d0f1e3772001d27d000507b60f68f628d6f23040d046b58c9a196c32b963f0575002e137800a825f145c09746899196205a330ca351472291c5298357149518460a791128c1b12ec569426184c23bda305c64f0cbe0afa2fec377203117c6327865f0579172eb10813e8b8b194c969422d8c9a595a01bc22d006d16de22784308423056c10845a584de55822aec27907561b22285c50b2c3115262a490428aaf1aac91e89551449152e35282f08a9340741a68ed48a171494404445788ae3ab215ac90d096624a2154c2b5055114261a58a7314da29ac1ab8a668a0f194caf444ff8cd619a459244fd94360bec4e444ddab3e0f6c18144d396422c04571835716190c46014831107e112e6221843d20a104660a4814f02310d960a4814f1c8d0d769128ae8809f20240ad80471d8a1c0484a83651932196436f922b009d016e20581831ece2e7c79f8f571b4212e41068f25005a052c21e860d00b5091e1ae8207048d12f6ac9910d26c512e67b28da109423d5a244c66b0cde279a242cb39162d11de56b84bb1639112e249848b015a1342205c043008200f46d542ab85560c321ecc3d908160b9a207c02d006200ac67c427184e2103a216d067086e415a211c0430909108670c8f491e7e3a4c77382a784b20a9a01bc0371be2051470a4419938a26ea20ac249048a3e721b7c36f0286053c75586ab1d750a8e1518d3a84e3035c138440f84e2036c0698d22881703642da8bb7233500be016802f005633ca1f5c3eb20fd1016071962a87d716d484543e197065d2c4e943d9887223da1a5c34b201a3b041a78fac86970f6475a834b1d490f661a683531f4d0e567648edf0be63a7a1b9c45927250dc632a912286df050c0a78eb486071c04480410f821e300206ec30305fe26aa043c0dd010e3cf21a2c0dd010e03141ee953086433a343558e9883db07b479a40a5807e0292173c0d903c61f143e3878712fa23da055c03f0155055e06b81568307060c70c420d841a055a116c14904590b660a191e503c10ab617c86ab0306045c74c8ee91e9a0a9e1a68e58841b036c106410380fa040cbb787c305f65102151cd590d56355214ec29d1fc6)) (q (ReplayFast.packedGroup 6 0x317419984ef28b61b82027c02f00022d6c3c890d5001a057403c927d11821c64385962b00060c54019961107b609140278ff301ba016e76990191f7237740a28796809f125408480399b7a35047f094c1200500be0008b5b0f224354006815d00f249f446087190e1658ac0018315006614ec3b6864d0cb61964352890125e209142459623033215f42fe83af02123bcc7ec83891fa5003602780030002435404581c1001a1c2c01980870e3206bc01b87152c562d6c18a961107b610ac12285b71f3a02ac0f68157005e07d438881e10f8e07ac42283eb087a418a017c157005d00360008719009e022c0d7800316b600e43b7870b0e2a1e44019961107b607141ea8173110605d42158245001a31ac1a2402f806e1e82006c5b7015643545ad83151f3a00dcb1582710f2214ec1d4849518d60fcc22a805b082e009c2338227092200bc333808d001a211426f83ea811b155c0f98439171d016e01b8f9d011a016a01cc04f01160704000871921aa013c04581af006e000c5ad83152c561dbc044870b0e2a00ccb0883db038a10ac2db8245021e07b40558f9d05461c4c01c8dbd1fc2400ca608ff2821f0fcc209954f03520ea42ea83d88117000c0008b5b0e2a00cc39891d90c9a022c0ad856508aa42f41214089811202ca045c00121aa013c01991d900061c5438c864d0eba2d6c8c2818f217a0d12027c08b009e000486a962b021e084408bc8610ab9043e001800100661c5438c870b009e09043bb800300021c5438c804f04820682052cf3d03a9025e24a802308d64b0a045c04f00021c2c01991d90cb2193486a962b270e122c043918503b1013e001800121aa2d6c18a876f0e161c6438a962b0f2200cc398804f0ec2025c99e80b30046008400f808b082652ec62e961909de516c22282110c0e58fc9ee81a3049624442a5843507b20374084907d1bba3b4c735800920c5025e86a8b5b062a58ac0d09185122206e40da840f086a113c93e96212c2209147ce80a5021e3fcc76980dd042a05143c187850f4a1fec08980971c55043e08483d8809f000c01996ef0006000438c803323b21c548d888090b6e1a9432690d516b60c54b1587310a76461485e824309ba077412280c50bfa0084242951b02123e541ca8e3f1fd2145cbc640338002170c86a962b0066013c08788c103221252087c7630066070c00085c3278a000c3af87150e321dbc02790d5038e2d6c18a962b0f22045c0ca810f092a4e6494282f32c3209141a58a6f14d629dc53487cd14cd045e1a293cd06821e74973831f08f9043e00180010b8643545ad8315006606c43b181c3278a1d6c38a8719009e58ac3988195092a2184942887b0dc20c7c0c1404f8002170c86a8033038e070c0018b5b062a1dbc38c962b0f221d7c3ad87630b061cc4027815d11821594660927d278a4994122810f02660aa41a5410f830a15d40bf404f8002170c01990d50386000c5ad83150e321c54b158763009e41fc7f9903f20323b4c735825b155d013e00085c321aa00cc0d8962b00062d6c18a87630eb61d7c38a87190ede308c0ca827103864f1401b81c70b064354b158b5b0a7607b4027811724ca50b40b440338002170c38c871521aa58ac3af875b0ec6000c3988033021e0574460856524fa157408082ad027e4dfc9b292ff033a1252156c15d0aca10349e288c121aa2d6c18a962b092a0dc40548197033a4a34177956d07dd090e0ad87190e2a430477687f4811b09c446f808c830700dcb0c82430305045e21582450b6e02ac7ce87a0821f000c00085c30ec61d7c38a87190ede00cc12081a1015243545ad83152c561e442c1873111060b04b0e810f28c64f1408b81330a92115c180825b006e108406b81e129ae03dc3ca8ef882671b643358a76822f0ba41b892e72ada00dc08b80d903c21f143fb809f06ee04ca08bd0ff055a045a174c0370e624a14241961905d2060e0558f9d0e92130425b8ae0822f060c190811709023cb2160c71502b6159422a840d0aba0b04860813e848343545ad962b230a24442068240813311ac04c4241892a066c1a240338b52000c00085c321aa2d6c019815d0aca49f412088c1062a1dbc38a962b0eb61d8c2c187310a76516c08083a10d72181c19e8335034a1b84ab180b28d73013c26f907e809f121423b804f0dc62b3cb7f8ac684830c5438c85c32c561d7c3b181b703764f14932824505523fcc81f90191f721a246e84033800600042e187190ebe1d6c3b180332b62000c00085c30ec61d6c3af87150e3200cc86a8b5b062a0684059808b05e643545ad81a10166008401194bb2c32090400f81d302b64692019d0d516b60c54b159185122206dc0dd844f24fa00cc059808b05e6240412286c905530aa40848fd880674f14306926500663b4c735834b264100ce15488fd00662b1a330caa905d603c2306d0e51dee0d0a2fecfb91fe640fc83e82c70cc117c601f8ecc87770eec6dc455d8c9e197424544df89a6188c55089d515ca2cac2ae8b0e868b0d141a0440b9806454c1884345a16e0d1a154c30d052e042440b826185a23e82001c2610162000a087c6dd0db6043a0fbcc510681035607e815480070984385800302ba06440cb80d5010e17f407e961c81ab1c54000877116b64354001815d198258640fa876f0ebe1d8c2c18261032e) (ReplayFast.packedGroup 6 0x1c00180e500024944a5781f116b60c4c190415581d2176a084c17302ea31aa055c4cd0bb5001e0068003249e001c0008217000e06a4006800300024944055800d0006493c003925102120e0c32680010cb60af42b993812e4a435407585da82130034001924f0cb24a842db800706821b7c37a871f068e117413586350bfe0fc400082252616445c971865702124944186805b033e05d40fb878d03f1016e0f88910800f055437a800d00064b8c92786570212016c9c384c70ac6000410684550e62079438f8aa9000d079638d83370e7607ca003c6f5001a000c971924f0cae042402d800108ae49441dc830d02aa06840e2820502ce4e1c26384ab0ac616bc1d8920d041a0fcc23883a925421a342db83c10e621c7c01b862102fe0d0c18b800703c61f043e187af23c21e940f290fd040248f4512866b12a9080610082db0226539c6c441e591f61c243c683912dce1ac20bfd63f07d211e20aac003001a1bd4971924f0cae042402d800121aa2e82084c73102b611f202dc00109020ee4001800d24a20c3495085b725c6016c38d81a1038a0c3c10285af1ee607943e087af049610e202dc00109020ee41de8003001a49441d883a925424b8c1e086f50a761c7c22e805b296a06840b381790bb612ac266806f048a1224186868d089e0f64a0b923d2b1a11fc00a89171395001e01b830d000d016e00186f50e3e1174310800109020ee40069251061a0ef41d883a9249e193497183c125422d6c86a84c90c6a09c4a5a824502aa0714803810900b50556a5a84c909124a840ea80a5016a008cacb820b02aa1a341d78297042605fc084932b06321f9c20c87e1053d12061dc8003001a4944055c30d015511f608393b688f34db438f421788ae06a2102c205042d115e32c864d08ae43548c286d288af173c9c3444f95422a5454c83571535112e9c093172e4a176c2b244459eb612846d144399c7e3fa48018eb10a2e2272216cf73200e092e1258ee0881705240a18e02872b110c21e9054861f000c15643038292053c726421189423772055d4af03e20c82006c00d0156064410880ab02ba0c0c2d188c10aca116424a4303842202ac281800d0dea000c10681c90ed1084600680ab032200340e480ab001a0c0c0c980030dea1da435283950b4602ac0ae800316b643542b284c9061e08421cac6f50ed2196c326822d057e099c19d822521350c0e09280aa855b13240fa4213875e09ec14b40ab8b4602ac22c93930156084c86a962a8427084c38d80ab08b21bd40068003039213249c291c30ed2426c87c82ac842702ac00186f50e3e003422c87310392132426891c30ed201749fe86570216084c18f81750815084e32b821304190ab632c8411089502ae181842d0e361bd400681c3000614ec0e481b10b5254140e391c30ed20ab401b85b7084600045ad90d5225e426c12281570a12001c05580892b0a17fc1ca40ab816202aa1a7cbed159d0ab68e197590559001e79d8da7069e3a6c0038f2886071bd4001800d03921da40d881c703d2470ca82842d0e36070c9c3800116b643541818245062602ac02d442d8dea000ca82800116b6435418981f4801b168c00642e785ce2e3c25c842c869f3d1c74d834f1e5110ae12081a4884319fc302841b86761c7a006c00121aa58ac006440f98b63e621bbd1b51bd1003600086f50006541486a8b5b062600340f5c71b03e9003600181eb00020ddc37a950528c60fbc2078765039e0f6c006815d0aca117438f400da1aa2d6c189815700061bd420d8421048a185c0064421a04a3dcc7708f1108f23f1a20dc6f500061c7a207c6f500061da40e9815b0aca1154ac243ef8dea4614ac2876686ef07ac000837687d72c745708b0b17962bc2006c00d0c3d0e563d08bf91f550dde00183770d6e12521bbc6f5230a4eb43b343718dba1b6c60e420581ae08121b7c68705790d1605681ef0349083632696a682af055c1064129828a0dd43f987af28ea04a407d8e0c842b3fcc02d80cd1bb907ae37a80010006168ca8284c916b6435418981eb02ba08520f5c0010b46000c2648b5b21aa1bd4a828313064207ac0d14321800608444884301a6a235aa179c0e7225e0ba6030806680b7016c7f942c181ce019a156c8a106050aa67228e810d5639c2130c27300f1092e0a18d6b020637a2121c41b25460ccc46e424186721c7a10ac565042311740fad081200e1aac847416da33a05b20f9c6e1065a1c7a0f5c0010dea000ca8285a316b6435418985a300061bd4a8280030992420480383b90211060e070806682ff0a5c1d796bf100621cc42a864902fd05560aa8f6882ff27144ef41559dae3c2c7de8479203d043e1d68ac709662b3a06ec62f00f102ae14b808d8d12205c1308fd881173ddc79d400da4ee0032019ca9715f2272ca0a8af2805f0ccc37040038ee2000a006d3d50685000e000803316b64354385800d02ba000c07e81550b964edcb08937f03fe2f8c97f80210332064cb6d400380022d6c3c890d5001a057403c927d086a330446087190e161c54b158003062a00cc017818b032209c415196110eba58841228f9d015607b41b78b8f009f1c4c0f9402f801a1c2c019802f010e065c0ea402f805e00045ad879121aa003438587152c56000c019804f062a1cc4b0881b9018a008c010801f034a))) (q (q (ReplayFast.packedGroup 6 0x2ac05282171f464232071c009099211c4b1580ed018e154c9c981930a1e07e408340898df21c7c004c009011e06fc0e281ad038e143c12586ff2c2220243b68087018a193432c806f018e038c49a8901048a1c540f6810f1da60d2c16c4009831e064c0bc854f0df20654044871501e204242aa8553040e3f3c0e080370392055c0ba81730dbe148495181ed00120da40248079046630ca004c2a30846092c1ee9619082a1c4c004404f809e0b9a0b9c1c10392258429c8f8500f21b840b984290636092cb1f83dd104e09ca084c1950aaa1c542a98089040e3f3c0e081c901e24e1c24a829f0dbe139c290873b2b021864300810907ae559c1b441098e2a07048728109056a085214fc9610a7201e41f28172840f081c293852d03b5081e2aa87150aa602240ca80f1040e011c0e185231f0a01e412596110a162fc4123833104e5081e0ed82038b56092a044c54f011105ce030817302ea3e1401486e1040e080c13940ab8e6a0e6c6f686e08113143c0448583295a16ac29281c901550a763db87fb06ea347c0508d9e81571c2c38a84c92c56031c22c9393270a12ac29d803708e20ea40bb829f020e0c0416d82bf06920c84bc180a5125628ea044c4c908e258ac063845927264e1428781770112070408380ab1c3a349c6d183471d2d02ae28784592726132423893852c56031c0bb805d1f0a02240e08107006e0f04385871502ce0ea4125873107ba1dbc084829d0a4250a45f8963f062e0c2451280ab1f290c263438507092502ae4229417001a161c055429d853a09643ca81e084433e8c18441079a823ac46de8e3f29ce260c44e40898e161c5423881db23f604f42918321020e02241104107861e1c2c38a8311020e0d94398850b0eda091435a808d108a2504a0b4365853e28344d382fb06ca163c2c48a3686cb29442c38a40820f373c08384a120710d1e050889c86430bb494592652232445c10680272a4102863d887b523c21e7c05082fb17010c468108d67209237940a78e2e861f35048018dbd0ef23fa2184d69715d505b673e8f731e2203dc042816d2b250a9e7108da71d363dd47b490111ebd0a7675c8dc71c92408c80a82a7204100266de8e3f1d62400c7f4829d00110c1e04289248603064c70e8e97238e3dc452c8f4285e7369c69589e31e9d0b6e6e381031a950afe12c8294854f10f4004429fa5761dd2125c3bd0ee908866d193511a4d086e73e9025200e3b8482682a71e21085e1808de8823304641b24213a27a45144734211a67a06920aac1551e090796184830700f1060e0a781431d71055677986ab1e1d04be85d94ca820f373c9a88d50820308849d140a5963e274454e968f14dd01ae3478a6100734f0c359400d8cd219bc4e940078422418a001c00d0006001c01c92510dea05549289381061a52d406a924f0cae196432d864d0dea4a842db815d0e6201ac052826f23ba002c080831303aa01740778193270e176c15f844b1182086c0ba8310814b4944186924f0cb6193437a80a50326106c15f40a5a4a2493c326865b00d64e04a5a80d50dea05740ea8045030501ae186819901d64e0a01cc00700060034a5a80d50dea00e404381970322075201cc00d0006493c3268747000e52d406a92e307aa196495092510d1a0f040ae853b020e00e425581e50c421c6c0528167032601ac10683f30a0623040bc844f042e319c1358633067e134c27f83170d5a223c44688110ffe17d41cb86e7143901ae0838731001a000c9278657000e1bd40ae864d0cb252d406a803903ca02940c9871b045a059c080845909561d1c97183d50782494495085b7022214ec26684c900de01745018559048a05d40bc92eb089e04bc91e9417120e563403583f109aa15bc4268853106646ec44489cb0dca13e2035c3f32b3a1b8418b9507103a206c41990cf00d60e5c50e412f9d623cd47f490031f9a3e840a1812e814b116437a81d516b2038c9c28633014a13342ac80232b3507960068003000e52d406a81070072079497181c50403081421641f984963dca0f2c459249e196432686f502ba07545ac80e3270a0294266855900461084acd4039820e0034001924f25c6195c92886f5000e057439885db1182079422e85650a021b84199822d034a07dc0e280391fe507962ed93870559041e026800702ba079422e800103e21592003c00702b6000c00687310dea4b8c92793b70cae041a0aad31727020bca044c4451edd00ce8ac8bb3172d001e0448003001a494400395f302aa00340019251000e518c0ea8167249e1964950868d25c60f541e08089040212ac22c9393090e03a42ac85632a76084c310871b155202c444181f9247a505c3c6866b186a1ab40198bc11119085e4868923126e0d5c48d421382aa00340019251000e518c0448201090e4a842db8e7d211e3dcc8038de91dc24234837839501ae0022100c00d00060554928800703ca1c6c04494b52542176c05881f700022d6c12281f883ef176c9f0884483cb000c0fa41558002000c003808902aa07c41f7415588b2173c9c940e5819e036c6e140ab95d22b6c54a86e525010226001800d24a2001ca318003001a001c00080e502aa07540ca8089001a000c928844b03ca158405541e5801a000c927951325422d6c26581f508ba4cfc962863482ab055486a40e5801a) (ReplayFast.packedGroup 6 0x4a7c15793a308ce56ea017c17f0a1e00bc8fd8089032a064c01b8529014500de9f0803315c100be0bf802f0ca200dc28f852703920684082842a805f0024073819501625bd4017909100ee0ba201bc17f27c211c4004850f03d24e1c24a803705ba1be40b981c1032604ccabe910f054e102c09541738df219440d081d50856148c0824037892a11549c3919103d24f8423880090a1e527c155830d02e6124409e870708ce0754099952103261a0438d910f006e0a9c095c12b03c5060e17182dd0c3d028e6f4906f2102126c051417fae2e00220bec66b29fe20f20b9d17907bd05b625d803482cb374c16382cb1b61055e2d592a082ab0f8c21b842482571f043e187af23c20554a73812b1b250556682889d1a29052e2c3940082571f043e187af23c24d7c09541498d1e2fa209cc1b9190104a61dc828082331cacb0741178cde1922084c66b2d91041e5bb8d4e820318cc080410384be07fa078c0451e3d038e2d48bba815b1a4c96b40a5876205f204fc3d718d1025e34b860e810b32fc632404f8e06328a01acb73095e2d2a004c0350672002201ac04f00121c6c0fa84050069013e38c8008806b002401a87190e36469c0fa4035806a002438c81ea806b11649c980090e32013c102904d1ad639f47b99007006a37a2027c1a100121c640e08200806b0524717402f8a4e14b40ea4009805e0674017819b012e00bc01a80090aa615540b28f7303ea39f4812804f060609ac20781e080a32c7c57085951615002601a81570012025c04f853b07523dcc0fa90811bd239f48038f11060618843548085097a263c1bb816d1796014204fc097005e154c90694390155025e017854f033a1be401780970406021c1254097806a080c1de802f0336002428781d502ae04f409a852d0a563f3c3ba87150aa65844b0c8415012e03c40f68119021e41fc8318ddd087a128487091b4812f14acb0c85230a5a011c08b8bf1048e02b4b1f8260809f035c06c8ff2806b0dcc017c54f006a06640278cd5005e002402780a51ee609c40fa80350df211740838183012e04249f081e30f8647846b58f1120ba533a04bc51f19ae0412027c035033200d438a802f077a02940f6827128b60ea47e787750aa61be42d58243067a0ccc3f2809f17e2148c2909619009e010c2f8404f8306013a017c0a5006a057400484952732194422a850329e2025c37c8199005e01140718241020a1b7c291851f18660cf41dc81d7041219840fb900681c7115428194f10e2a0cf4199824b0e762fc2017c49508aa140c32894f10df206641de80e303aa147c082802f0855029605284c881c714b41de802f020d02962a780350df2038c0818107080a0292083c5230666335c37040a5801200d437c80e30332040c0ea851f0e3e0294082c333276902961028c27192232140a280a4820700d400483bd0df20664202802e81cb1cfc3729654805f1dd4398961d008e03f42918c1b005d038e43083fc818f16ac8c840358a9e00d2046c6ff2bf100d60468035001206840dc81b30435023604680350156023401a800908e24204a9c8e7d204a401c6b58f11042e0394258895f005a09640a5910a811b002404640a18df21c7c3198fd5014102368d381a0806b040c38a8009234e00d40dd81b90366023437f876d270e031a046c103006a037c0d981b9008a469c38a80090eea1d142a98cdb011a031e0aa810f1da640fc83f901901f6570a046d399270e031c04b916905de031201ac103234e3f3c00480e3006a011c0db813d0a5a148c09c8c1b0dc2092cb0888090eda091c9c3808d052e40fc80c8dd11f7100d608180e3234e1c54004850f020a0eb408386ab0069041681f8ff31da641fc80c825b069a04a2071c103234e1c5428781b501c60414bc687a71dbd04ceac0942909ce14e2047d29f0202023a084d2a329aa14e2081c009034103c683e90030d56422a071ce6b2f1a3b4a063c405126a1254047c3e72b0102260e9852903b100260ca81930a9e022420280090156101404781bf038e01143288495022e1be40bf83430dbe4d5462840ab821e4202052cbd7189a040c5fa40898a9e065400480890ed607040d781930aa6155405284c9055a03c4554810f042902960ba85ab23221dac0e086ff25422e84106806f00ba443c38f85390c6a1b7c619821d068502260bc8088814350a429c40359ad23b7c6f38e7b2046412c0508034814735ac73e8de91dc21fc444e40898aaa154c00480890146011c0e181ab0a5606540788079014a11c482e81f50c664fa2052c033042d028e0c78089001206540ab842c8113154c0c980092c5613249c980c701da11c4052828f0112070c0e0852b01560bcc18181e101c61f0c8f080a319d60b2c6a940aba0124e540fd4089814a0a3c00484c9011211c4b1580ed018e01742a993930956064c28783a90156076c1cc803702120b0c1ef834902660bf40b98e211d360a7444e417385b20a5475e41339d660b6479d4109806e041c0718da70f1e34aa071c1e1060a1f0412c87991a9a2e046e540ab8df2154c2c1851f0a4a072401b920d0c4211c429d8175015604cc1b38c9908ce594433984ff17721a0c1f540ab81560bcc0f087c323c2028c6a98d15069a3532055cfdd1d660d347e840a58aa64e4c004962b099211c402e86f90752038c0e1813d1152)) (q (ReplayFast.packedGroup 6 0xcf4a1a83eb00ce03f42d0813e87d71b3c36e923087d30ce400241479852051a1f3c05700622e3c62243e5833a00161b585af00090f662f485ef07725d7a1b5c057087e110465b4005800a16bc0ca82ae854b51cca3b400580ae331c65d8c07000a2f3a06dc05707e62e1202ac05707e63334a248cc5190630340a680db041a015212acc31186e2ef414d8c4881f74e145e340678022015c2f585ed198e30bc62c8c8d1842110412a836b01f61ed403382a50a1e536c65742538ba61c7487b8720828f31040a38c128083010401f8c16849b31841be8ca8841b094c1268c4e840f10dc2208cac828b083410381451e8100260048002873f503c1cf42d58d3a0b520b2c1651fba3e941688dc287a72b6c5648afb15de458c57c42af80ae301c617945f198d0906157886504825bd2003c007093212746eb43bf8b623cca1d7c0f512b908360a8820c875b127424c8db681bb0374abd422194de2c7c585972f15c10146110805081bb18b406e439b8dda2d5a0f0c27f186500be01781e0848f091c0878b1a8733058c2b24397969212b45b243958b0e41f21c8c5850976225a1bbd1ab16510dd637787b886e744cc31d9150853f1b7c26a841f0dde20ec899829e86cf1884084436585f605f21b1d1ab229a2b921a6c4db0b0a2e421a3c7290d3a09dc43f4333a82e2c42198c3cd231d0c861059366862343349139192861f18c4206430988ba15920fbc4db03ed0c1e56f84af15990c164dc83c913550c0e17d8a1c86030c042ca859316bd0c065b28597170d0bce17985950b262b72179d69315bd0bbe315851885031644395869705010ba6351951885cf188408b42e585f6287a171c66f05f609dc15042e1878a299a16fc27905b50b76aa28b2882d31bdc31581688557196433183d7055655b41eb955705290aae1eb82ab05290b6e2f090d283f70a140fd42d995222e4c5d842c182b24eca140c41f0bc6136c8e78bd9053a213c05a827510e60a0417b42b1878a29b2156c4ab2d190aae10e9556854f59b44454225844a1a02050c5e101410a8e0f3884e853f57f4309429d88ca44b4b75429588de11b41188028822b1b9c08a41e78cda079a04bc41f012d01d63678074850308a430942738dee4f8a067c0cf2ae909c63798319113509be4228b1a84c3104461a425fa37622c441e42598b222dba125c5e10dce1822123c10f15ce12b456a4245987a15fa03ac6dd0db642a2036c07500da1342121d18d17aa0906137872283a7074c57c409985120262119c74d0ee9086e08e80ff286e2fbc5f38bce842f18ac635421593c227144ff420d828e054c7474207829e050c75b420382a2466a100d6bb299505fe23484c881071134b96402f805e05fa040c0830102219a035c00d00d507fe2798f12828b051474a41fb84720bc20fccb1715e20fe456741f78d1e598c2b841f586fa4bfc87d923083e7272c4e983f9138d07b625d89a883d70c6c1be92ff0df659720f0c02f1759074e4e583ab152d071e3ff877d223907161c285c083871b4438e41bfa91606f6a068306836705dc0d241ad8b5a42320d5c4ad0949060e1e88c8a82ff2d442568b7882e7015c1f980b107f905b609e83d706c504ce02b8443086e32ca080c7072c49039e57b8b2307f22b52005c3bd0015019e02b80310022308401f814501f61dea005c00b00ce19748d7406780122c6c00480e6801700240058b1a806b1dbc1e9400b80ce04043b7800b0df2154c1df830d0d4a49443b4851f0a4a491401a40e78752153c0738af680cf0ef4033412b878a29d2033d64700cd002e00580091635002e00583b70201002e005854f00122bda005c00b02021dbc8e2800b020200243b783a92af216aca5a8aa316222b9c5148a752c26201490c41018a9e002457b9647020104160bc8106820300241d480e7965e2c44a5980e1ac262b9a051c73f0d7a1cf2050d2210ce22f44456409d87ae023a048d15f0e7a22948c090a12125023e09e93c480ef18aca15400b8016153c004853b077a2cc457b8b2f16362b9c56a86e50b1e4a0a005c24b0a9e00241d4920d00164ef45978af716622c6ca7b9309114a460458886e509b229f4b0986ed1505002e906854f00120ea429d850f00ee2df49dd85830a52063c5978af716622a8c58d86e500165c6c7b990071dc2036c16c4077a41a019e2a7800907522cbc57b8b1109b2019c03b8ae681132a8c1e38a2880ef500c984406780ce16242ca8b6e80cf2eb42c38b788017483c98440098012002cbbb817f0cba193c02b83f3091617a42f5855323ba1e6a01bd481163d002e1de800a806b0efc186872f030647740f9400b8a9e002a017c16d006a12cc59f400b801605fc01795790eea02aa017c00907720c32005c17f001200bc0228091006e0b9416f82e12af21dd4033852728d6071c00580b12dea424403b82c0801712540d0845502ba002c21540678eea01140bf800900ce066c0d9849508aa5bdc0508cda80cf1dd40bf800900ce065443280b103ae1694296871e80cf0384022849508aa1be42aa8066806f038418680c506260ac4080802308d65604245402f82fe002401b802f01d605840cd8199174212549cc8455013a022454282f719b6265c047830c8113058422a86f901d6027428781b5037a04ccabe910f014500de00487750e2a55e42a982ab061a) (q (ReplayFast.packedGroup 6 0x1c4bc3938100aa08cc64b8cbb1f0a0f745098c2f0712326a038c05707e6157432786d500ea001432f8c9718fe036c0cb8bcf057a0a64089405b8026001466a871700b6325c7c28071034e0cec30580fa80e31b740e6405b8e2e015c1f9855d0daa01d4073405583e20012009c01300160014367865700b601c438f85d10336063c0cc8185027201543b689bd199d015636786d500a901c608e801280b7004c005800508ba00c60cc8bf700b5004e002805707e619743278013006248b42e9819b039100c6002801301da1b3c22d90f319621c82009c0050332004c018800500ae0fcc2ae86d500ea5ddc2f4819b198e334465d8bcf180e5dcc23984f3168101560dd81b706e100c607e8013800a066400986cf0e460cdc0028031031e197c32782bb0d9e1c8c02b8cc718fe32eca2d8c2f180e2f3ca4280d3049a23442798070802700140cc80130dba0f641a1403183360012009c36b0bd617bcbbe87171992490419c9303066e509402a400582c6001466a8715002601240b9804b026600ec02380110259004e0028cd50e2a058c00980ef00ae00c41f986dd0bd217bc0b5815d067e4c9c133960d17c20a3c64f81a501fe31146688c8d17de086c0f4814f04ba01ea0b9c17304ba09446314173991e093c638416b82c6004c36e89e90685058e002811d8e323352009c0ef0dba04740098341067e015c1f985e90bde05cc66c811b044e01846004013823a015c1f9855d07fa03a400284590cae197c2f485eb02c61c6c0098383038a24fc498893716b2430c311945d11ad047608e812517ed051e32f864f0572015c1f985e9192e31fc6688c592ee607f2096c0570062051a08ec00519aa1c6438a8057006217a40b58c4518fe3344646811d2346110c096416b81de001438c80da828f31143088c8c81cf015c2f480e6825b1844489892f07f2240a089c0570bd207ca07dc0570bd2334462c829b179d03de06a81cb26fd03c602b8437087e32aa077c5eb0bda0014005971300ae00c46228caf023a010c21b8cd50e321c546468cd104ba1842073d45b01cd002e2a8800a800b00140788c4b01f60014a2786d500ea03ba078c057006217ac2f780f1067603dc096819301fe0df4a129465032230fc008816b028e4754020819d022648448cd419d8e2e3352096c12d034a0ce4078412d81ee03c419d800500ae0fcc2f4819d19aa1c5c1028bd5025a30c45c1977b13a504b62f585ef01e2335438b837d284a046c09694650676484402b803107e604746688ca10406331a0caca9d13a20eac58e41138c16015c2f4825481ef31141b580f10676001402b80310bd2047466a8717289e331c62c8cd102a2095c2f9826481e3311407b80f1000a06540d482a501e203dc66a811d0e2e015c01885e90bd617bc649816b23aa490402081f906fa4c9ca128c61022508160b984c883f3001407880f72bae06560ca805707e6197432781c989261322089c7830f4a015c6638c07275e308207bc1a3022603dc62241138d9e09040d040f799aa1c5c19b811d2f16015c1f985e9198e301c6178cd1088213cc07b824d2ee6259cb6f40f1a89e0014bc580ef80ae0fcc2ae85e903f1019e07b84f30f11001636e800500ce03bc6258bc704d603c40c9833e81e303bc6258005178e1b7483b40ef80ce001436780ef03260cec07881910c16090a078c00501de019c1be8c3f02d64754020814701fe17ac2f7942528ca0cec0c985af00ae00c41f9865f0bd2193c15c8191040a03c438b9211171e0f82078c0ef00ce197c0c9833b0322001407f82050cae17ac2f7837d284a0bc461f816b23aa01040a394650b5e1b742ec85a3073e0722077c067000a195c32f811301de09b4189820703825e1407882f6840f0abc002811317aa019c36d805707e648142e3817302d64754288806f1f09044e00282af0e2e0a9402b83f300ce16bc2f485eb0bde044c0d4837d07720cdca1283e1242230fc02b8031002205ac8ea924102662e3a089c2af0e2e00142e382a500ce16bc02b80310bd617bc649801102d6475492081330a220df4a1293310f0653a43d28c050226307a0e4c1c907ce08d4106892b18e501be02b85e912a225941fc897280cf001402b83f30cba193c033820718962f1c22d806f04d60e940ce849309990e9636e833e840f019cbcb82af000a171c3b88067067606741d28bd50c86332c103811b18010e9632f86dd033a0e9432b85eb0bde0df408d9425025a0bc41ef81d8855f001436785e90bd61c748ed926a840f01140ea40678b5e0aba020c20700ad001602b83f30d9e197436e85e90c9e0014020872118961dcc310943d00ce0f94a1b848f067e082c2138cbb08e62f3a1f2c041000a036e36e834080cf0104625943d000a1b742f485ef067e5d7c5ed81a480830dac2d785eb0bde010419d80db07d203fc0f485d70bba1c5c1be942507ca4844a32806687d300140d280db80820dac2d785eb0bde175c2ee871706fa046ca12812d2662519406d83e58b42035206dc01100cf051c1f34041808200140d4404186d616bc2f585ef01b60f94649801106fa5094998804100cd0f9600281a281b71c5c2ee4067854a015c0189199171e210c62080db23d90016002819300cd03f61dc8c1880cf00141f48c4b287a0f940338ca5023630040618c1a80cf00141f48c4b0bae) (ReplayFast.packedGroup 6 0x24a43b7833f121a2254003805d00c21a444a6804d25760c54482866d08c2233413c82cd0f1a235cb588c77054d0b36024804506720bb449b83c1214901362c189052576017403083150d2201240228343118e0edc0f9955b119e1e34462804d1b720b347cf43438d2223ec1db81f32ab6248c3c688d704ee013219fc3110569025e18880070b0626844ca833f0dfa267c2d48989068616ac4b1897b08ca0d5c4a786ef012e14f44ab86210c4625ac923899a868712cc4b1433f8eea0c460038343069a1dcc49f89450b0646ac45b833f0c42188c49883110b3a248a188c31124b224149238914867f160c8d588b7117621cc1a8892324b2245429a891b206e0cfa1a8c599121a434448d405f80be0174030806312d22f344c0434d800e168c4a64343921a24dc37e804b0092011c4a6877306721bdc4a2893f0c3e187433586590c421c5c1a188e106360da21a1c8d70dda0f248b9821311761e3442a929f2b7224121a0c6fd126d001e486804b008a001a19fd62d0002256219cc6f709ed0c261848fea866f483c39f432f8d225aca196c587239d0c5e37a876f0e39001e003906c861336fc24d8ff485e30c34bc1900685cb03a405942cf8b62400a160c5b5077d03ee62880fa857f1a1c13f80fc822b188c08a41e18d0e03f414181e084bf09e41d5825f071d0af6379834c85630c3480342af80022a5a152c1790b3615f42bd86590da24faa14dc69108c212bc253426d8cee1a6c393858f249222b4452881f1052428486290b322fa1d443c782cf0d825962134cf4b031a3542133c5b727161c72132c4c91059057e40188bb0d8904ee2c4884f1176256c2b440a98016057a027c707236608f484c86a327ae0a24214804f193204ec98a40998152026212bd23d200d02f6a7680bc84870324121425581ce2c52129c2f3162a164458440ad84ee0bec056424f84b6466a11ac2351ea509362a886f90b4214ca125c6a50ed109168e5857a84870d4c94494a68483167c2ec42358aa2000a10dc8dd0c0e0474af842078ede4914103821b15e10836988820c84371bd43b7920d0b0616a45858acf0f662c5a106c9f903fe1ecc4f042078ede1f2c92742058b420814b2d85a70b06081c10d8ae116362c5c1068b1d17a608ce0008af0841b178423292bb13a25a8c45d820d22f9086e2d09664840f2c2cb418206841b0f04047947e840f2c6c0008ae1163a1f6c57842058b4216ac58f41ffa1b64c444e941fd83b2075409e83de83f7032c06c84a6832715440f88192824f2b2c09381fb1592000456a41fb94ca135c0fd8acf098623fc95d83a9076e2b444e3824b152507ee26b8a6515aa1bac394858d232622ec45c8873107645dc0c3841d077a5a0c56885e10dce226c18b831906a22a4c8aa81772ab657dc56993ab0cb61bdcbb0861e824f2b2c8ba8ad5024e07e60008ac8824f2a4c3758127078e28640fb8acf0b1a464c29e88b91076061c20e9099158e0dd45694127824e2b3c0fbc3bd0985049e375858d2e5a22e441d9177024e0ef495d94f503d507ce84f8655228107a63b885a325c5073618d930308120e04184414b8966052a0e4d04f072d06ee18f95cc836f1bac3fe859309b645b20d8ca9b0756273a0d5d74f154d06a620f8012833b0c645da419b85622a6a0c9c5a1116a1b7c383813d07ae5a2c0c94199878e28820cbc3c72d4a1b0489e4193986608dc1b641918b222f320b9c1732261063e3498364830b18ac44c417390a222f4b96416b8d1e5bea0b1c5e30d32192a0b0c6ef012d057e37c8721065a04ca002c0050581057600293da829f00149d9414d800a2fc20a3c0050a8904e6002976c826700143a0412d800a4622092c00521dd024e002809282170014085411d800a0cba089c00525f50406002930e81ff001445140fd800a199207dc0050dc103c62ca84cf243903be57c963115d103b689a972c81cf28841e48a6c81b7008c013846d17fd035e8688a4c80f70b944e64075a28e56e2038c451239501be2c981f680cf09145d1405b88c206aa02bc13d0201015635181fa80a71bcc435404d8cda3de2020c6fb106100c606b82be8027164488f40118cf222ca002c01100620174031801323d60012018c031000a01540268053031601042788011009603c40228057195e2fbc65d8bcf07c60fea020c0130022012c0228063000a010402b40538026004403180050d9e1b6c5fb81a7122206c44b0404d80ae004c008804b008a018c0028197031a2fdc020c911185e32bc5f78cbb0a1e151a018c0130016004403180310009004e008804b008e001402b80410026065c6638caf184207fc60340138db6015c1f9850500221974327849328ae012c023977900dd00460098005009a0042009c005002203b402d80131032312a009c05b0022004c1028bd4802700440028f8502be03b4493801300ae17ac2f78147067609a41be81a719b650945f9843518c251946638c2f180e014c0a6806680b7004400286cf0b92094a008c013000a015c1f986cf0cbe1b742f4864f0bd617bc02d816100ea03ac4cb8c9f00e201ec4f4932704ce58345ba8cc1051e0044a298f5502e632ec6468bcf184211cc522407b80e2004c1d240758026016c0388cd50e2a015c1f9855d0dba0d0409280e680e3047402dc01300ae0fcc367864f00b61c84625855d1b5a))))) (q (q (q (ReplayFast.packedGroup 6 0xc5a00fc3b9003d078636b81e083eb1bec0fa429f8da20a7a15cca6d14ce165453c400b8df2002c390427daf2e068212ec2f315d5054e0a9844904ba51142f185e104ba1124313421f8d1e1a4457541e58d1e1a445bd40af83ca09f4343836f057202bc10f804480bb0f3c02e93f085ef09ec3f540758cda01d493942698ede34c41348009210d06be351823d21320a4417b8429018606ba19fc6f9287d0ce62a885d6862f1c149be909905220fb4a6c430389da00a2117d2bb13b50776395822e81bf1dd417840c583ba075c06f80c4823b016408e429d8d1e118c14e813a85470c3480382818606272a13fc3b72169029e053876f04fd029e55280a70dea09fc55186770d4a0c5c2c18763101a2a6c54a82812dd60a8c55043178dea584213fc0a72dba49441ee91c3154216a454e8a9b129e2a52053d5791531017e3108316804709fcac8401f8046007c053805e862b049c5a543138cda19a456843118bc20fe4410864a8617584ca34832e82db1d3c02891ab161e08f49be871702d90bd60b3955885db0de410f842e82bb1c1c0ae42cd824e2b62160c21925fd0ad62d78975174a16145cc42a782f22f0a029c31d00a657da14ec46309764412148c13d2b91088e31982230c0909a63b7874a810b09f40424261951a5ac2128c69d2e79090e18c838e81f7011c0894007800e03ea0f0c00703c1013e003804e8327001c0c940db800e036a06ec00701b9085e00382168463001c1304067800e019a0c1c0070305071600381c483cb001c0f2412f800e04ba113c0072ac901a600380688437001cbaa4129800e04a20f1c007193906be0038c98831b001c975418b800e321a052c007014904b60038c7c8197001c63c40c9800e31d205ec00718dd02ee0038c6a813f001c04f40b9800e319a042c007010902b60038a8e812f001c62e4083800e315a03cc00718a9018e0038c5280c3001c623405f800e30ea02ec007187101660038c3280a7001c612404d800e224a025c007181501260038c08808f001c6014029800e00a2022c00700f100ee02c8ff0807301647fa40338cde02b200dcf3705823cc200cc68f0071005e7548fb70a2a3f02009c58d2e060dda003c0170032246c2d08045000e005c009804b008e14c42e781d48033005c0198019121a165c00d914d116e212c48a859d243a248a019c047002601140ea8019121a165c00b80070b9e174c025804721125dac838401d85ca068200dc001127d004e00e801b0b06059c00c80070956012c0bc81770b42243449188fb12361a6c2b684651122213c1e283c71052238446b84a32132004a00ec01b0b06059c00c817902ee23ec4918929003a214445e804b23561d548e08937078e238484c88d68037006c0ef818b006606bc0258045008e09a472990491d8640e46e7807d019203d40a0851709424d0405c40338036062c0c680190092011402381f102f224a449185891f863b746f28d671cf201f4121401b82ee23ec0bc8167003500762b6890c80374dc41e0800700ba018c49184d10b5e006c00c8045008e37a47b9908d1dc2032c2ca814303c61f043cc80bd05e9006e00c80070096011c2e6853112361bac95a4019929a00643b880168033005c02f894c802f001c02e806309a1001e0038019127e253400b96d3128a006c48295b7124655bc486401b8096011400d8923121a1674019401ba2c6243200bc019129a001c49f8017003649144a2401b8032253449f866b0076007400d892280771b9400089148037001c00c893f0cd624a44a6868f0e5201146f4805d00960124030801b062a2334803878d05da243415a83c10b1e330c834917d0292127c45d829110cd006e00c894d051e4af4482826d1219005e49489310cd2005c4a2801b003a248c95e882d120900768b0890c803724c4334892900ba012400d801d008a01840318315044e401c3c682ed0002243415a83c1082e163c82c8f930be6020a00bc05d002e006c0309535062a233411383bd112a02cc4844019921a001c02f8053009601146f4803b127e01140258033009a006449484b3009641a40228de900ba01842d583dd00060c4c80388d920f5017e49f805f0006437202fc04b008e167ca8b4053927e017c1e08097214e014c3c69006812f08c41fb812c80bf24fc02f88d7012e23ec13d86930cd60f043b586f529d6246c49183410bc62434393829c812f25141e086f511b5017e1e0873100ba0124022806105da08c41fb86a50bbe03f2029c05d00c2429c185404d808a37a402580472e163b3a01dd045093640ea00cc0451bd2012c0248fb709363ef2009c41f126d001e188804d0e6e1dd400385a9000e1d6c3b186fd0e62013418885830b56025c38c8717007624340298019132226744c2801312ed006600c801d00c619ac348800109de0474a90821b00be4ac445688550d5a188c49b403b800e1d8c023803b278a239201dc0070b060c4402687630b56011c01d93c511d500ee37e804700764f14478403b9236011c00993c511dd004e20f86ef0d2e119401d80bb2dd6004c42788510a8214fc4148873115e128c86892b1096612d412888c30c51025e55588e10dfa0124023834b121a014e04b82a700a625dc2598970854f25fc2598984812f2674259898c80a724a402580452dd6213441d805311f9013604b893f0622) (ReplayFast.packedGroup 6 0x12ec3968279077a027456f973108c201045868b1521b6441445d976502da29b201dc00b006a00dc093809d00762b3204ec1270d222b7a01dc1f70992049c0e4866f2576029418680a708c22a6c13c803b04d20272053c12715bd02960938adf024e029413c8a9a814b118409381c90cde010404ec12703ee2a6c58a80510e5a006419786c12ab90106230866f014e1cb41888268806f049c0fb8b0a806b002c01a8036807719ec2578c7b05b500d695d8035024e1dbc1d640378016049c0fb8b0b01ce2c52005c00b22ea00da01cc3d70a6e08dc02c81750186431a005c03b001600dc01c92bb00822a9c46483bd07824bfc9bf8aa3053a43ea020c03b001600dc01c867b09b2010c397827900822c244649699078e213c50f83cf05e62c0a020c0370076002c01c809d03ee118c093805109b215a48c08857027a0ef495d81f706fa01040f58273048e4c1a01dc00b006e07dc02192bb024e00ec54e837d1636015c102830d04de0144264810f1fe900ee0fb8afe801700dc02192bb0e5e1dbc01d815d06fa1d1c00588a90cfa07aa01dc76f11424aec186838e806f055c01c867b006e02942788463030a05a437c8b2d166212ec08a8b2700762a9c13c81dd15d506163b796d282d3010c5844157807200dc052804302ae2c240218039006e055c05284f1030a2cc40b48b26830b19f40c2416983ee049c028920882af1bdc3b78747254219f42c187b302ae2c02052c043014a062c26c969910a222f42c488c906ee1bdc0b4418b89b25a6442888bd0b1248248bd8a7082d32c141e0874f031604aa052c4d92d32214445e858909e219f414e91ab02d22ca201bc4f103ee010c57f820703ee136409381b7006e088201dc67d014900e60fb8acf00722b640f98a9304f22b54337868f01e22b1a01cc1f30ede2a4c563958d077a161c90e90db15aa21445688691242d006e00d80390b6600ea0f9c043159606de0bb812c80bf12fc31286ac8087049c0fb80431616225456784631636017cb838b1e80bf010c0fb8b1b0002081a021c04300be225428796d30ede0b349268851117a06dc57b970315f506de926918110ae214445e85850a7a47342dc84bb16622c8c37581b722ae004c315841d0d16546202fc895077a143c0938aef159a14f426b8b1103da2c5400181f321b62c3402f86f083e7049c0f6876f1629010e093838100860004b69876f1661010e0008260807f010c01f851c83cf20ec0c34127ac8e0f840fa868f024e079c3a7872915ba0ef444a800109664aec0f982cd29ea2bb44e68a990cda0b7c58041f5824e591c582415fa2ca2bca093c3e10a1e057c44a812682bf0f840f3858d0dd607d48c988bb10aa20a40af84b3257607b446a918b27b2269420e862100020a041748af483eb079c0af850f07c22254093817917ca2bdc1de820082bf22541f0817903e64aec0f381f5025e0804a6583a908be2a542c6815f13da0f64541415f8b1a0b840af86470d1e5a8c4e441f58a1e0f8409381e715b607b457341e7ac8e4aec1f0874f03ee596c1f18895073e54f40fa83150b061934329947f2d721d5c36888bb07ca27fc4fa89eb042a26940f389fc87cb0e7c2c181f72c8e0f8c1f0874f03ea51fcb2d87571176225418a96830e5209e45708b1b162e11848b243e383ee07cc54e43e183ee0f841f190af040d0f8e0fb83e1163d07d695d83bd073e5a0c18d81f487c30f8457583bd2c8e05e444a94f5059a2c241008b2724fe2bea1f0c5a9073d0b3e7f982cf1ff50ede0a38a6686df41f43b1903e842b08541b789dd096627921d9c15b029d0e8e26b86e704e10c9e54a8a1b0786299a09cc19b162904be09c8327064a04ba13bc2770fd219d424b94f883bb178c34b81dc84d31dbc90681f704d25a5213fc9c713960ecc4e44269899209a2130d70915cd039e95d81f3076e45d40bb83a304fe2c4453680e706662b3434786ed04c10f661e292792156217a1e7c5e30d2a17e21e4c72921424b3436643bf83322a6a1ddc9bf05f628421d7d2bb13990eb61868333200d0e963758597003108e630d93cf047231b204cc0c301310dd62ca8374873f5b5ca9e430986120eb41dd41a98dde06a21cbc66b0e7222bc3bf88ad10aa12cc2c5832f2d925bfc2de825b08921504b50438f80f6401a1c4c54d00050e060008b1085772bb456e8bcd15f9089e1dc82ed2b1e1a1c05880b90046089a081c65b0206523415d4379a59e082205dd3cd017500e601c8f36833f046c0cf4375823222ec8d540f181e21b040ee43719e023bfc3558eee86df12ec5b4402d805a0eba136cb5d04d90db694f80b10a0d0a46516829114161bb489d869b14350a46148836d0b1e286a1b6ca2305220db450f859714350db6148813d1436165499d8a20852345f450d4289819a4722090c38502424b220d7c1af052242641428289064e31b21b5c06315e50da63748a7c86cb22ac45c929886af20bc41990a111564a621a9cd0f1a1a16c4688435186a22d942c28b5e86a3162c2c38b8682032b2c59e8b5314fe28cc1158b4e80bb0174080434d8dd6136c94b88a50e7e18dc31d9274836f14f43758589030e06dc41c86412da10d2e23482310abe49721a1c6f50e39095e18682568683135c138412b954604ac59842718e5a09c218bc72d213901ee03d8b04835f0f5c0d742f38636)) (q (ReplayFast.packedGroup 6 0x53ac3b580030a76005c57381a91621005e8e1876b000a000c594400580ae4c0c37a8721009a012c3b5824b238607a43988beb000a028c0609007058e005a060c71d286603ac843405780961dac37a824b2386525421984312716009c392957127020592026c1e923862c64025876b0dea1da4345864d25c6160c12591c303d2015c13f81ff0006107c060903b06861884868886f10ea44cc425882b111e045c0ae80d7200e1abc05f863b0cd212dc254832505a2180c7db8721009a53ac9fc835b1ebe09a41a48ecf23e6504a06bc64d058e0b2c7db8dd928c6040a060c76b03d209fc00186f50ed2193412591c3292a10cc218938b004e0d3c3929571064a188c342405780961dac37a87690d16196c12591c303d24134060862100ae107c8379495086616dc6f480270e4a0b44ab88fc68183423c9c5906f083e2dbc001866b018246b49818a80818321bc899877d111e4ac439f86af022e2dac1d482f927a227aa02bc62116de000c1a1404b8ed61bd43b4864d25c6160c12591c303d2015c001804b14a628e420f81db21a221d441588d5146203049c5906e8183425c839404b80961bd4125876b00ae000c971858323861c743108a27096605841b990d080971bd4125804b0ed6015c00191c30e624c0c1338721064e0014051cec72075012e3b5805700061bd43b4868b0cb64b8c2c1824b0096030425981f3146e19ac0ed80a3111a1abcb0a84fc8147028c0f940c180961dac02b80030dea1da4345865b25c6160c12591c3018219ac06b8a3703b61ab444680a381460ea488441db8c420d0a06bd2930cd60424447888d22660c0c06b40c1859a07cc16d84652526058202bc6f5049628a201cc31b00ae04f438385370072098c1bd81db0a7214cc0608cc087d3453454143e795aa0bcc4a18ad883db04ec01b81ed014d0f861f0820087cb2c145738b1b16522c444a78ad487c70eac4eb43c3ab6e56c21d1c6632cfd0d462c38350848709e41214385895e118445688a5103e20a442a90a12a0211ec14d88d5231645f48d582cb17024ec40aa43838656420a1b7c7572df644fc564436d83e205dc1d881a286af48844e9435186de42020bdc17b2a8d0d3e3188403217903b60769718869b051c0e6431fae7e0fcc4a441e189d2011c0f0430390961df49c8832c856319b41fa427d8bc20e8a137c59306990966372835709f1090e1e296492251090635d92d484731dc40abc55102ad086e48c924883df1b1c361887e82d30f0c479824281871a8c09b83d12272030c11c40a390961df4051415783e20902097c179025d052e372858f0f7503ae075938e82671c8c03d871c81ff0d445cd82591715039e1c782b0819f1a4443488550bee1ab4ae9820b09560be41b6403d807a033a063c4492335021e0fa80a70a7a052a03dc0c706561c3403d837d0e6616a404b831f026600140bc808701cd031e03d8383070a1c642ce80790bae008405c80c705ca039e0bc827c818f01ec1be859d0e1a1ccc03c9647000a1dc4af2954b23720f7c17596c081671ccc181800680f7039cb6a870d06fa1ccc0738097063e04cc00280ff2a9e008400387190e2e194c234821b0aee560c0ab8771101a05fc03d8219018e4e041dc92aa80f7562c03d826f03de02cc1a7407b859e01ec1238ed320ea144c83e415783e20caa080c9b9035605a40ab822b02bd012e0bc804a8017002c08041e58016079219fc00b067d037e00580de85b3002c16c40ef801603ba0cac00b03290f4e00583d287c3002c8f4435d80160d721ecc00b09fd0f3e0058488877b002c23b43af8016268a1d3c00b2ea50e7e0058b42871f002c91e438180162eba1bcc00b20b50dde00592248667002c8f1432b80161dd2192c00b174d0c560058b248623002c4ec42f380162b5a16fc00b14ed0b6e0058a4e859b002c52d42c5801628aa152c00b15650a760058b6084ff002c5d5426980162e72130c00b1571095e0058aba845f002c521422180162caa10ac00b175108360058abe840f002c5c6420180162a920ffc00b16e107de0058a5683eb002c57441f3801628fa0f5c00b1589074e0058b328393002c59741ab801628220c5c00b16cd061600589b282db002c4fd4169801627da0afc00b13dd05760058a0082af002c502413b80162be2093c00b13e504560058ab481cf002c2d4859d0ee9019e19280968097012cbae8067074e11b4237832b0051031e04b857b048a15f48d886df2c32198c1ed8378810f021c0ea40a780162c72052c00b162502763b882a4808759e44568855105219ac2c384b3280a0b143638b468083002c0e9403b801606ac599403780162c1a01ac00b0eea095a005c03500164aec4eb4035806a1dbc01a8037001622541de80010e8e07fc32691910b0600ec95d812704fe273a01dc035006e1bfc005812703ee083457840378016010c1d740358016010c95d89cd001600d495d885d139500d601a800b2576049c0fb89d1139e162444a89c713ae4aec14e920913a500d6117800b806a002c021803700022bb457d876f0e8e193406340358016010c01a803795ee21745824035801600d4347866f0e52049c44a800115de2b24231829d097604ec40f88552bce5ac4149815e806b002c0fb82328017225400581271622002c01a803700864aec09381f700760ccc57e8acd1536) (ReplayFast.packedGroup 6 0xf74186888309920b3a071d2b70dea039c3b880a706220e3c33780e3054a095c185811481c70e3c07482c501c60b7a074c66f0082029418581f481c709e433782d302d2088200dc3c107ba0f6c95b801b000208d40718af115c22c2c34886e5108a19ac26c9405277222b43f488550d6612744e8972b1445038e03880e1152a299c4e4966b15b50386335832f111a1df41818083ae322bba038c66b09fa0a045e49416803700042d486f507ba0c3411a8179020a220c04180030b0204cc038862101c2006c5638adb0dca49cc456914910aa1a4c14b80be8037132433583092ba606e4446801b0efa2bc49398ace81c313f414080752d8903663729719106e4c8a042c6a50109035e0018f5281a3582c95b801307820a4445b877d058a19ac00093b91439030633584b30b0e229a048c587060645fa044c1f52e322b6a016c141005901763b88aea802f07c400b404d876205ea023c77103a500be1d8812080272b9c0178af700260174026969b0122168c5988089008d0246009805d2d36423406b85911609017602e804d011355244eb405d80260134048804701ae16543b8805d2e6a46ac0448b29035e04aa02ec0470b42035c34d859508ca00bc45d882903e20ce425584a3083a21c457b404781ae07248b1869b0b2a119401780c1116e1df402e89f1138227941f1804706ad030634d80d70ffa2c1202ec02f15aa01740238af680bb2c1406b81c90ffa22dc425941302ce55641d4922116450136009805d009a02463b88b30809b0174026801314525b74598405d809a035c2ca869b00ba02440e4867908ca004c017872715ee2c145148559263a4b2c0688aa309c209e4121878b14ea0f5c14f82dc81230a3c0e483a907c628a4aad8aa2809b024402e8b050026017406080d70ace036402681c90cf21194375834701a3035c0e485e10d762c8c023930081830364598405d805e2bdcb4e80138122217406b8567005e072458d801301fe03041ea8af7127a24e45828ae72dd6213c4289181103e22bc42b92b11646011c56a824707ca19dc8298b55218a16f435083a90a7e1504068919b2afa0174aad9423049208fa060cb051636072406b8567005e2bdc5738aa32dd6214445792b11646011c56a83e520a618ac96d83e280272c141958b1b01ae159c15a81c909b6030459d9227227e480c41c86e316462cc44bc80130d160bba060c1c9005e03843718af701822b52070c0d703925d6c59840d98ab23d4a06bcb11012242bcb7e91a106562c6c57384c923ea2b52060c047164502460178af680ef0f5c1a6406d8a7a4c8407c917729ae20ec06c885a80af0d9439383c911362294120402f80da2c4403b805703921b940178b3128162c12017c4d900ae16bc03b806d005e07243728b312c5e5af41b48a7524b22ca445b81af04a228a203bc09100ee023c58240778392015c372802f00da2c44573961310a222bc5e289d7109a20cc29e973303520fcc594807725622c8a047c3db011d0246036802f0392015c372872716222b9c53a84d92c260c64426885125b222bc5948bc513ae0894b9f8b2280db0244598806d0b4e00bc02b81c90dca56d4573826d15a90246082806d8392015c3728b050a7a01b45988ae70b164a0c4418ad480db015c0e4853d0b1a135c37582590dca0d9441d851b01ea16ec94d90bf01b2535a017c1c900ae1b9401783a91546024459880c1162257742d38ae7160a59cc03683e6818307240488b311546015c37284d914fa1bb4a7b8a748123072402b8aa301c62b9c5888587179a19e4b0a89d6805f024401780c103921b9440680e314221cf44568829103e038c558869f0b520e742b381c900ae16bc393816f11061efc54984c914261e4c33b90b308c211ec65e916b1aad00be0e486e50e7a2294017918100ae0384588402f8182059c1ce8aa30e66072402b86e50b5e1cf4457877f114a4284195903301ae0f2c143955f07a204dc0c186df06520a540748b99217e42e401740e98392015c372873d114a42848d58b290d4603f433380e90dda227c57340e987d22a2206bc0570b5e035c2d3914f277605fc12383828183015c2d7809101820cac55181891e21035e02b80d701d21a744748b0481d329248a68a3c81af015c2d783b501bd0306048839d0392015c2d786e501c61cf4457877f01822adc85f88831425030602b80e30b520e742d781792cce13245098f0681232c4426c81c900ae1b9439e88a523020cb4573406d8752072402b86e500c22a8c1f180632a9a0c7c59140579636015c598806d03922b9c0608b052c8e53dc5888aa30122458c93d83e315aa018c59140c196620724060962d162103065738b3103921b94adb80c080db01b4b2395b703921b945988ae7160a0306b398ad480db2c445988a750dda01b457384d9269a028e1e0960a80db29d459886ed16220724551812b0339015e04e877121ba14ec2d192a116222b9c594815703522c12026c301172a2de2023d0ad043a491c13584110cfe01349df850d09c611740239187092603a4022855b00d90136856821d023e048c023823080730f5c01c40178b3a005a025c9bf0622274c4d589cf2e46272200bc17903b10016002876b15ba005c0018b04802f00143b58b05000a1dac37a92e303d22bfc2d480370cd62bf4181888d06ce1c72002c0050dea))) (q (q (ReplayFast.packedGroup 6 0x2ee4189803d07c2039400c403d86e200f4508872d052222e445b95ff04f20e344d689b1030a56bc4d7403d807a1cb413d95ff05ad00f6549803d17d90136ae286d10e6600742eb83b300f205e42be86630dbe0d7c104821900a5007603c801d004200940ad810d027e019cada8179002e15f41ac835f0cc6013200ec0790bb200840868017038215f4331857b0dbe506403c802506b21dc4010801d06be0136104804d067a06ec029c00b002501360d081a305660b9200ec3df01aa025c01095e5030258a400e404b89661a44414885509464a44b6440478cd60c0c2c384b310b1011601b822103ea2e24179403387a60dac4e5402f84a6097200dc5a10671006600c8a9715f6272c8758a68803300640c9801b15de010454b8afb13962bb434785930dd61ff44c388bb0d765d44b51401b8b3a57140bc857d09da0aaa00cc2af0cd6000450e804110922bea005c01b0096002c017830d00a600641ef8a11008a00f41578aa70dca0df43498033008e18848a4404787522a9c1be95fb067e170c2e68561153258b40d8817901c6091454a81cb061100ce33583c12c4e597c37588ad10aa239c310833f15310066029804701a21a4c1e6831d0cd61c9c1e080550066032c00081f12bee0ec40bb836d0366272c5348afb15de013432d828b051a04b406a86ed28225d845768073042622ec2c985c70c421fa41b7801915b655ec44281e304ee2c82019c4f1008e034434983cd0cd60f040f895f7076205dc065836d0366196c09680d500e6160c15d806b00ba2c545368adf0eae08ac45d8b0f0dee00ca02ec66b032258b402e406b93b65bec4e74055879a034433583c1194e0bec4dc9411116e1df400093b90501011e1e680d1061a19ac1e082f1008e401a029c30d0cd60f0419580df200e011406883cd008f0bec4dc9411116e1df49dc80010545011618683bb200d00f617d89be805f002c025801b07820f441eb8001154e297c4768a9680532a7454b89431531003652f8aa715362a5454b86ed2529002e025800b07a20802005c01b0096011c34783c1006a0e3c073800100a607c402a80d1063a0f34afb83b1005e05dc065804d04ea195432d866305160a340d9813f2ec201cc2c185c70b861d5c45d88b70fd2215442582d5001a0f3c35988e7073e1884abd800b231644c40c5400d805204fc0f885af08e20d1424581e301ba1004006806b0702139408082d9008a07144738447068e09240a2803c80e705dc0f894b703a90156025820080a71be40298200808f07ac1e880470069012e00d83c1009602ec01a83d700aa01cc07c80a680e70cac803803503a61a3c03989b90dda504418c88bb10aa1acc05f863d0cce0f3c006934b0c423ecc30290bd04460ea40b39527043a101cb87819f013200a2039c68f0cde1acc44590a128220b7a02ac01b01760cac0258001078202cc074856702f213241de8f0b00aa4cf40e581b903a2358476b8f69070601fc0a187bd0a1e0de40e94055803602ec19580b3009600d400083c101d205e426483bd1e16159c1618055036a378476b80cd037d015605d80b30036012c01a832b00020f0407481790992159c1618055039e0ef47b48de11dae3c2c0de8bbe80ab02ec059801b009600041e080e902f205c400d80bb06560f040258001016603a40bc81d501b646a401a83d709921ccc17c80d501d61b442bc964f0746015409f802501e60d8404594d705510156039813102b2183402a802881d748a40a740e9814e074c09d80a511920bca059c01b0176012c17c803507ae000407496672b6a42e40bc858303a21b4427580990166015416c80a703a604ec0fa803706c60ddc0f388b881d3000407481ab02ba049c4dc815f073605b2074c1e50cde09e405381d3027607d407880a48177012c396801b078203a4337827901760e3c1eb81d305be1a3ca0896751f6622ec1d4829902ce07c407595b7013207d405281a306ea119408d822122ca085c18a40eb83a60b7ca0888bb103e19bc17981f508c212bc23d40bb8096006c05d81d2808f011c17840bb81d209e4337804b0e5a0f0434780eb014a07d423285952e6a1d4c0f788bb116e0ea442a9165109607c48c588e7062a15c417986210cfe059cb44860503460cec05d40eb8cde591cadb82f3006e07d425783a481d3012c18840e383e205e42ce95b704220752025c3c10036038c074868f0022012c4dc9411116e1df400097191395012e00083d7050203a41e0868f002219ac02540e98782329c1eb800113b62becb358a7881c7006c07189db0036038c1c3803b078203a417883d704be0c6453c40e9865607c41e081c7111a09e4000866b264a097c45688ab114a1b2c35f83190fc620cc86782a10726026c0b381a102222bec27c8a790a760f5cafd82e71459038e34783c1002219ac00d800101c6274407489b907ae03ac025c9ab0096593445b877d2771012e1be83870dd61ba44e689d5028e0cfc315804a81d70e1c0208849135903a634780111396504445b877d06321bb43478011070e1b945da92732cfa271cadb81b081c719ac1e085af0656401c18683d71372504445b877d2772272a01ec4970079006e1ee83db0036039c1c787710ec61d84053800101c603d407c80e901d503e625981f481eb041400140eb87ba0c347f895b5099103a61ee838f0a76) (ReplayFast.packedGroup 6 0x22e441d858d0dd6000409d803506ba061a01ac4692d7200ac0e98017006e1bac02180a72e0622e441d858d0276061c20e832b00c20f6445d885500be13ac19581c305d25604aa6803480c31bdc1a5830f0c56218c1cc871c8087010c03040558772586c1768068808700ac0e98017006e5c240fa40178056074c0218055014e005c03f80a480ab010c01581d30b1201c2021c02b03a6019402180a500aa019c053405580860294032806b062219bc37c802b03a61a3c2a881f10b42175cb9684ab117601e4414885500ae1ab431081f508ca015409a809501710196032807180860292032c02b03a61a3c032875123561bb411082df035e53dc1f04065916e212c015806503a501ae01581d30086029403583c1214e0f8419981af032607d411080a70dd22d5c039406b8086029401581d30d1e01ac053807100ae01e403fc59503e901e601581d302e601ce000813a80e307c400d84ab0b42154437c81f508ca16548be88bb116e20a442584a3083a14bc26a857100db059cb02406b8086029401581d300cf1d644288065800203ba021c02b03a6005cb3385a7014e07d42c78042805700ac01b8001027601940528235010d00ae000813b00ca029495b82010e5a1d3c0158239014e55e404782c503ea0b7c1d7869304f611942c396130966213c3f4882922ca128c18a841d00c64a3c18888850441017e310805e80cb1d3c95b88830055018600e80a480bf5b240fa403f8b5e0cac2b38051007e06b2021c4c9021e0e0a01fc0010ace16bc028821f0cd6017c0448adb15d622b437280ed255213641b4885507821bb45728a67009e010c50d83c7007d017e335916100bb2f3457d405995b658b4575402d907a22b442a866b114a4604b6480490d5a12fc26084ab0d5e433c4558833000211c40218567152a286c56d807105f6486417e86e509b202c43438a67005a0fcc9d6848f2c3e012e22f888715b900b6533890b2e6613d427d8add0a76150c01685ab027a44ac1a940498d26286a022c83d114a46044568855105219ac34880c108ca161c1979613008e07ec0a8825b121e244c0634043800216bc95b832b2a920c3406f82a3200e162407680d129ee0bec182403f9422010c54a403d8cd6017c95888ad10d2411c457877f0d660cdc2de82fd05fe080a007c5e70bca30b40078c428057074c03080a700ae0164030802b077a132401f85a9014a015c02c806100560ef4264803f03ea1c0401b85a900ba160c336894f249a213c024803c807f0f6c84a959f0d1607d44048003008a012c1308aa1007e253c12b404b800600dc4048bdd0b1614f465e9041009608bc16690af129e0b6a025c72d08c219b413d80650c9620ac14d404588c219b4106820703ee0854396827b0bc6107c0b195c1110220ac445886f094a462c16486128057018401580a6807f16a485782a5022a14f45ee402b8056016400185a9215e00fc01b805717ba07d201fc0370a7a04ea015c0a500c20164015803f0b2216140ff403f840e161c14e402b80b200dc02b802b08c6018402c86f5014e4934427882900ae19b416281f5008a1a94025402b80ae018416f86f3014e1a4c26d84630cda12ec9268391109e21348c0911b103e215441d8857005611d435686b3007e16e422182fd0a825ab2030c0d700b308e4abc82c50402029c13d805900ae19b41ed952b054e143c0fa896f074e02940ee813a80bb1184231818a80b301740468659235e55e410083af00b101761e0810500b3029c0fa84c9077a0d44052405785e6015c02e8acb020a16ac02c8013159a2b3c2648ac7021e0e5202ec01300022b2402c8acf0f9a2b1a02bc05715b1016602b805315b1015e0098057014607e402c858305e61b9402b805d159a0cc4aee83a92cfa299202ec2f30dca015c2ca966f29ee29ea02cc2f30dca015c0b5814907520184566405780ba015c0338a9305e61d3c0f8806b159604f42d080130672545c126868f254a083c1e081fd002205d402c89c707720b02035c057003a004c0fc82f32c5a2b3202ec05d00ae0074566405d958e119434d806700ae064c93a8aca80af01741e0806706920bcc0358ac906360df489b8acb0dd6135c567853d0b76163402b806d04b1015e37286eb09ae163402b406b80ce01741e0812f05e60c6c1be92ed226e2b341d4826f15950176035805d05e62b24076801280d701ac5658067159e16242c78147166901ae02e806b15920bcc0098943166d01ae0098acf0dd60bcc0a581f880cf299454983c506321bb4179805d15921b945da8acd0c72135cb238aca80bb000400940558bae0ab42984053846a004a026c7310d4a044a024c75f0eca001201ec04b0441009e2348687009100964418246802f166400b4021865640ca00ec59d002f07c4b23801d012e008400b8179018a0754a3181a500260ee4005401d812e0a1400b81792b8a075c0ea86df05d6082400e954b067a038a00ec1790342068c15983c2802f1ccc00b95b500f205e4ae286df0da2007401285d7004e0eca012c079004a009cb65813e804f01ec5a2401d8bb6176422c83b307ae027c11b837e802f007439996fd2b6a01e404e81792b8a009c01080250bb6175c2be84d50da214eca5d84130ca6117c32c83b30476032402680172ca602d4049946307520ee40c681a1022203dc00987150452)) (q (ReplayFast.packedGroup 6 0x422007cae115e22c5c5e580a10b0600aa003c017070e000400180070082018c5799721070e005c0008007000601040318af30bc20ea434380b100462b6c00686f50e6219ac5e88a1d0d4a03ec08d810b034d001e00b83ab001a000c33584d9277222948c080070d221194196801500a627440318b16800f22948c0800d002e1bd41d580030cd627240318ae30bc2001c22f83172146286c2c19610800f005c1d589c90752000c34380b100461b94006805315c2001c047930b15ba044406c4007800600340298ae1009a286c0318ae30d0e22b443986f50e62299c18c82bd2a862b7457286a122de03f40f084290506001a006c3870006005c335803f043e0034007801915c2006c000806315b62b8c9dc8015114a117c8508055006d006e00b800d051e0094372801a804b006400b800f0cd6212450d803f15c25c6cb2f8a67114a4284b30819315b9006e00b85670dc600040194019802e55bc007c00d002e00fc0018b1f15d6119400783a900022bec00c884f05ea55a200cc003001a003c0318b270bc2005c01f8b1f2b1e0ea457584650162087c335872710d245945e88275145a507c057820b098a56642fd40158e4e22b4452916523020e2cab4400f95d611940018017007e2c7c006866b00022bec0368014801b005c01f8019163e2bac1c3803b13b6252c4a3821f001a119433593b9002a22b40b381f1001e5a8a00cc0170cd600641d589c9000216545e689ca8033005c01f866b00360064372962d11c65c6c5708a6715ba07c410280388033005c01f8233002e0e1c00080188037005c33588491436238c0008a1c80070004001400587123d4a001c003004a2bbc00b801b16165c644568855103e229402b84bb000a4adc54d866b0e4e132456f8cb90d22038486281092cd259b404096c2804b006c00292b700ae005c33584630992043c65c802500625c6496088a50b06161c37a9611152a0c5c50d4031804a005c00d810f099232e402b8005256e19ac54e8ae10dea4ee496088ad0b062f44015d6111445009600d80050e621d3c02b805f15b5006e00280d704720012006c00115f50016002800300020f4a002c00d29ee00140f8800d00ae005c33593b9114a460400d958902ce118c9608025214222b442a8003005e087cadf86b307820f5c148802b22c6065c54a402b95d600ac653400d80ae005c33593b9114a460400d958902ce22b440f802525ea4b04aed90a110aa00142d784f10006087c15c86ad0d66096c0f88031001a5d944a58aeb001e010a018c01700ae006c33593b9114a4604ac48167074249a4005401b802e19ac9dc88a52142000c58a801b15fa00bcb80401b802e19ac9dc88ad004a000c58a8031114a428400286e5006a013c58791710782006c0f88193027a4a9200dc55107822c540cd825502ee5bcc0f881d92206083c00d404f90aa005c3358003162a5abc34786b304b60be4310881f00ae2b7c230847b00b644f4027819b01860952027c3c10d1e005c335804f29ee0efa02dc003162a2b7c3478057002e1b043768b7f00860ae413a8323153500d6287800300ae005c335838515bd00c600b866b00ae4ee445290a1000a000c2c192c1162a5c042d08afc804b000c1838057095e2bac02b80172582160c25784ab000a1b94bad81f106722b72002c01700ae000c0028b0b163e4b042ca9696800b015c1958264800700d402d8003256e2baa001c05b006a2bac02d800115b6016c00e8067002e2a541d589c915c2132433593b907520094001800519860f048e280648007007402d8ae10992005c33593b9004a015c03d806915ba000c018853d196901a603d93cd017a53ba033c05b152a0074264801d00b6015c00b866b004a1d0c456881f2bb6215403386450c7e330c64a847b02fa1ab403d800901a6322465a890b02a5019e00e805b00ae005c3a1802500ce0f04002807b15c24ffc018c8af0efe22ac41988ad10aa005c3728add0006135c92b90bf0a7a09c457185830b7e405c533803104e6567c34696b080cf007402d8057002e1d0c45290cf004a2b84032810702ce4b441db40659156005c3728add0006135c29e8271207a0f6c533405b806a000400e805709921ccc02f84af08c21a4400b866b22964ee403a88ad0c42207c42a899908f6462c1f9805b256e0cac5938cc316fe0a4ca1589da80b71ccc02f801700ea19ac9dc88ad10aa462c12d881f13320fcc257846108f618848a5805b163e2c5c54e86f52856010c09981950012325202dc01700ea19ac9dc88ad10aa462c12d881f13320fcc257846108f60ac4414862122961a443e6805b16fe010c1498a9f285626fa02dc0d304b612bc34885e30c4e21dc43c88130f3247840aa805b00fa2f9c144818f016d017e2308691002e19ac3938af115f64adc54b805f0436042435d86e311161e0418b8af304f2287404289ca80bf2a5c00b866b0c420194456885500be462a032c9930e7e2bcc96d804080bf096c2578461002e19ac40f899908f6110c02185e10bc617941ff8807101d010e23086910cd61c9cb518b7f01020bda01bca672eca2a5201ac01d0e9e0cac26480aa8057005c8a580752b562c9a00bc02b03a6005c021803500ae00040f64035806a00040528017006e00ac0e98043014e5c0c45b884b01dd00d600b80370056074c02180a72e06) (q (ReplayFast.packedGroup 5 0x7419540058012001c0028003002e19ac58a868f001a0cac56f800f033629b400886ed2eca0c6400089cf117622e45778063015a1fbc3728b0d019e09f4310862315fa2c3c19f83552af5003e002801700061a3c56f866b06fa003c0cc8a21002221244e783a9279a089a007c00f07ae064c45d937f15fa21cc114823d0c262c3a007d14d03262bf2006c009000a005c006800f002a22dc3be8001010500560028b152e5a44f43758afd0aa20142007c009000a2c543478007078204e40cc800f002a46acb808b0f035e2bf200ac8bb10e64f149bf8409027a08a411e862115fa4364587400f805e064c028400d801200140069303027100360028009162a005c0008aef0dca4c0cb378a6c80130004006800515de002456f8005002e014cabc8b0b0f9a2bf2004c017000a00340049417075a1dc458580e115bd0026002800d1442005c57786e5123a2484398800300a62c2c56f9719072e038437a88ad114a22bc57e82f910aa433c3bf81090c42002434380b10772007cb638023023a5c42004c5ab001a0014003805316162b7c259800301621cc429d80090b7e08b42e282b703be588415f81e114da053443e83352db100364418002800f00140018a9b1106001c00680051536005c553801d0051003600180052cce2a6a003c005153646840014005800e00340078a9d002a2a9c0028017000e003c54b800d153a00545538a950cd6064411c8a98802b001c00780172ade2a52007c1b7256e003c5758567005e005c335800100b9003e95b8567005e003400180170cd6000415d962d00b22bc4232812900de059c00583a0801b003400b92b7007d003600680071529003600b80070cd61a4423284b30b0e011c0488303007e0544412888d256e128c0fd8109065e23d447c843b049d001e006800f002a001c02989d0800f005c00680070002003c00a80190cd609e4005805315e220f45e588ad0b0604644048b188033014c5704015801e005c0068001000e000c41e88ad0fc6215400a89c9003600b450d80190c4218541908ae28037003c0038001002e20f44568855002a272413c8adb115e1dfc3f1800d0dea19acb0895790b062b742b5974301b25c748db40198bc2003c0038001002e20f44568855002a272445287e3001a000c335802d14361884311818f062e0b8c57284ab08be026c2469618801f003400b80010dea001c001866b01621a1c03183b9192a014c007883d115a229442a9181002a006450d8049062e117c0168007002e20f44568855002a2294867921914ce2b8c485800d000618843118ae52c3250a4411848f095600f200cc04d2af2012a00ac017008a) (ReplayFast.packedGroup 3 0x4c00080030016582a001d5490003000c002800123424af4aa684532172018c7304001800a003400381470002002c00e81cc800f005c00480010d1e001c00789cb117e29a2007c00f116e1df4b8c8016801f005c004868f000a001cbb289b90022591c535914d05c1002600680050012001c00b800f003629e400a80190076276c000802115f602a4372964b161222ac669834080370054007800d000a000403b4019801e001400192bd2a9a02c4092845328620ee411640158012003c0068003000a037c0bc80150d4e009a00ad2bd2a9a114c8d0964721720184730400f803a0012006c0050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31817 : (runProg 6 (evenMask 217) (s31817,get4 s31817 0) p31817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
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
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h96 h103 h110 h120 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7681 u64 64),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z5176,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,Z6142,Z1739,Z1739⟩,⟨Z2605,Z7051,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z181 1),Z3803,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u1 Z181 1)⟩,⟨(R u117 Z1058 117),(R Z5457 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,Z6486,Z1951,Z1951⟩,⟨(R u117 Z2786 117),(R Z7172 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4422 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1195,(R (R Z5619 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2166,(R (R Z6744 u46 46) u110 110),Z2166,Z2166⟩,⟨(R u121 Z3038 121),Z7368,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4626,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u124 Z1430 124),Z5767,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2347,Z6898,Z2347,Z2347⟩,⟨Z3341,(R Z7511 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R (R Z7727 u46 46) u110 110),(R u65 Z29 65)⟩,⟨Z903,(R (R Z5239 u32 32) u96 96),Z903,Z903⟩,⟨Z1787,(R (R Z6218 u46 46) u110 110),Z1787,Z1787⟩,⟨Z2666,(R Z7081 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z251,Z3866,Z251,Z251⟩,⟨Z1100,(R (R Z5516 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1995,Z6610,Z1995,Z1995⟩,⟨(R u117 Z2843 117),Z7213,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R (R Z4439 u32 32) u96 96),(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5638 u32 32) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2217,Z6786,Z2217,Z2217⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7409,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4716 u120 120),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1496,Z5823,Z1496,Z1496⟩,⟨(R u79 Z2434 79),Z6940,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3390,(R (R Z7574 u46 46) u110 110),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3727,Z7784,(R u4 (R u1 Z91 1) 4)⟩,⟨Z966,(R Z5267 u103 103),Z966,Z966⟩,⟨(R u4 Z1833 4),Z6330,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z7115,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z3922 u32 32) u96 96),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1128,Z5571,Z1128,Z1128⟩,⟨Z2050,Z6666,Z2050,Z2050⟩,⟨(R u57 Z2920 57),Z7259,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4461 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5666,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2249,(R (R Z6825 u46 46) u110 110),Z2249,Z2249⟩,⟨(R Z3183 u46 46),Z7439,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5111 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,Z5978,Z1553,Z1553⟩,⟨Z2485,Z6980,Z2485,Z2485⟩,⟨Z3469,(R Z7626 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,Z7818,(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),Z5424,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z6402,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),(R (R Z7154 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4320 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1163,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1163,Z1163⟩,⟨(R u121 Z2117 121),Z6716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R (R Z7289 u46 46) u64 64) u110 110),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4540 u103 103) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1387,(R Z5723 u103 103),Z1387,Z1387⟩,⟨(R u124 Z2285 124),(R Z6873 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3246,Z7474,Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5131,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1659,Z6050,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3528,(R (R Z7663 u46 46) u110 110),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R Z7686 u64 64),(R u1 Z14 1)⟩,⟨Z859,Z5192,Z859,Z859⟩,⟨Z1746,Z6158,Z1746,Z1746⟩,⟨(R Z2611 u122 122),Z7057,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R Z7847 u64 64),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),(R Z5477 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,Z6509,Z1969,Z1969⟩,⟨(R Z2805 u120 120),Z7181,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1211,(R (R Z5624 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2186 u122 122),Z6749,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u124 Z3083 124),Z7386,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 Z641 79),Z4644,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1450,Z5795,Z1450,Z1450⟩,⟨Z2404,Z6905,Z2404,Z2404⟩,⟨Z3355,(R Z7545 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R (R Z7744 u46 46) u110 110),(R u65 Z34 65)⟩,⟨Z917,(R (R (R Z5243 u32 32) u96 96) u120 120),Z917,Z917⟩,⟨Z1805,Z6238,Z1805,Z1805⟩,⟨(R Z2692 u60 60),(R Z7094 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u78 Z263 78),Z3875,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1108,(R Z5521 u103 103),Z1108,Z1108⟩,⟨Z2003,(R Z6626 u64 64),Z2003,Z2003⟩,⟨Z2875,(R Z7226 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4444 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1279 121),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6791,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7422 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5059,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1500,Z5845,Z1500,Z1500⟩,⟨(R u79 Z2443 79),Z6959,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3417,Z7586,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,(R (R Z7791 u46 46) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R Z5281 u120 120),Z970,Z970⟩,⟨(R u4 Z1838 4),Z6342,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R (R Z7124 u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4137 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,(R (R Z5588 u32 32) u96 96),Z1135,Z1135⟩,⟨(R (R Z2077 u103 103) u120 120),Z6678,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2927 57),(R (R Z7268 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4466 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1341,(R Z5683 u120 120),Z1341,Z1341⟩,⟨(R Z2267 u60 60),Z6833,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3206 u122 122),Z7455,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1571,Z6002,Z1571,Z1571⟩,⟨Z2489,Z6990,Z2489,Z2489⟩,⟨Z3475,(R Z7632 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3780,(R Z7822 u64 64),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R (R Z5433 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z6422,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),Z7158,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4338,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1167,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1167,Z1167⟩,⟨(R u121 Z2125 121),Z6725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),Z7305,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z618,Z4568,Z618,Z618⟩,⟨Z1391,(R Z5731 u103 103),Z1391,Z1391⟩,⟨(R Z2316 u46 46),(R (R Z6879 u46 46) u110 110),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3259,(R Z7478 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5137,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1694 65),Z6074,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3540,(R (R Z7669 u46 46) u110 110),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7706,(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R (R Z5222 u32 32) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1755,Z6170,Z1755,Z1755⟩,⟨Z2635,Z7068,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1078,Z5508,Z1078,Z1078⟩,⟨(R Z1974 u110 110),(R Z6532 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2809 53),Z7195,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,(R (R Z4430 u32 32) u96 96),Z440,Z440⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5628 u32 32) u96 96) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2194,Z6761,Z2194,Z2194⟩,⟨(R u124 Z3087 124),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4660 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1470,Z5802,Z1470,Z1470⟩,⟨Z2412,Z6915,Z2412,Z2412⟩,⟨Z3375,Z7555,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3708,Z7761,(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,Z5251,Z941,Z941⟩,⟨(R Z1816 u103 103),Z6294,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u124 Z2706 124),(R Z7106 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z274 78),Z3879,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1117,(R (R Z5538 u103 103) u120 120),Z1117,Z1117⟩,⟨Z2036,Z6642,Z2036,Z2036⟩,⟨Z2882,(R (R Z7234 u46 46) u110 110),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4448 u32 32) u96 96),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u90 Z1319 90),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2237,(R Z6805 u64 64),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7428,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z735 79),Z5068,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z5868,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨Z2459,(R Z6970 u64 64),Z2459,Z2459⟩,⟨Z3424,Z7603,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3739,Z7797,(R u4 Z153 4)⟩,⟨(R u4 Z980 4),Z5291,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z6366,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),Z7139,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4175 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1146,(R (R Z5592 u32 32) u96 96),Z1146,Z1146⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6694 u46 46) u110 110),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2937 121),Z7278,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4480,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1355,(R Z5704 u120 120),Z1355,Z1355⟩,⟨(R u124 Z2274 124),(R (R Z6852 u46 46) u110 110),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3232 u64 64),Z7462,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5120 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u79 Z1593 79),Z6018,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2499,Z7007,Z2499,Z2499⟩,⟨Z3493,(R Z7642 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3787,(R Z7831 u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),(R (R Z5437 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z6442,Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R Z7162 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z384,Z4352,Z384,Z384⟩,⟨Z1178,(R (R Z5610 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨(R u57 Z3014 57),Z7337,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4596,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5736 u103 103),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2321,Z6884,Z2321,Z2321⟩,⟨(R u124 Z3296 124),(R (R Z7484 u46 46) u110 110),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5153 u120 120),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1706,Z6094,Z1706,Z1706⟩,⟨Z2560,Z7038,Z2560,Z2560⟩,⟨Z3577,Z7673,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R (R Z7719 u46 46) u110 110),(R u65 Z25 65)⟩,⟨(R u90 Z895 90),(R (R Z5235 u32 32) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1763,Z6194,Z1763,Z1763⟩,⟨Z2660,Z7076,Z2660,Z2660⟩⟩,⟨⟨Z225,Z3835,Z225,Z225⟩,⟨Z1090,(R (R Z5512 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1982,Z6578,Z1982,Z1982⟩,⟨(R u53 Z2819 53),Z7200,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z4434 u32 32) u96 96),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R u57 Z1248 57),(R (R Z5633 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6767,Z2210,Z2210⟩,⟨(R u124 Z3097 124),Z7400,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4676,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1476,(R Z5813 u120 120),Z1476,Z1476⟩,⟨Z2428,Z6921,Z2428,Z2428⟩,⟨Z3382,(R (R (R Z7563 u46 46) u64 64) u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3718,(R (R Z7778 u46 46) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,(R Z5261 u103 103),Z956,Z956⟩,⟨(R u4 Z1825 4),Z6314,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z7111,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3883,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1124,Z5557,Z1124,Z1124⟩,⟨Z2042,(R (R Z6657 u46 46) u110 110),Z2042,Z2042⟩,⟨(R u57 Z2914 57),(R (R Z7244 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u90 Z1326 90),(R Z5657 u103 103),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2241,Z6820,Z2241,Z2241⟩,⟨(R (R Z3179 u46 46) u64 64),Z7432,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z5089 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u90 (R u78 Z1543 78) 90),Z5962,(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6976,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3430,(R (R Z7619 u46 46) u110 110),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3759,(R Z7807 u64 64),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),Z5297,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R (R Z6386 u46 46) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R (R Z7148 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4220,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1156,(R (R Z5597 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u57 Z2089 57),Z6702,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2941 121),Z7285,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4516 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1373,(R Z5716 u103 103),Z1373,Z1373⟩,⟨(R u124 Z2280 124),Z6861,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3237,Z7469,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5125 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1597,Z6030,Z1597,Z1597⟩,⟨(R Z2503 u110 110),(R Z7021 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3501,(R (R Z7656 u46 46) u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3794,Z7835,(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R (R Z5442 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1947,Z6470,Z1947,Z1947⟩,⟨(R u53 Z2762 53),(R (R Z7167 u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4371 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,(R (R Z5615 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2159 u46 46),Z6740,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7347,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4614,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u90 Z1422 90),(R (R Z5749 u103 103) u120 120),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2342 u110 110),Z6890,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3319,Z7503,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z799 78),Z5165,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1729,Z6110,Z1729,Z1729⟩,⟨Z2583,Z7046,Z2583,Z2583⟩,⟨Z3585,(R Z7677 u64 64),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,(R (R Z7682 u46 46) u110 110),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R Z5179 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z6146,Z1741,Z1741⟩,⟨(R Z2607 u122 122),(R Z7052 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u1 Z182 1),Z3805,(R Z7841 u64 64),(R u1 Z182 1)⟩,⟨(R u117 Z1059 117),(R (R Z5460 u103 103) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,(R Z6490 u64 64),Z1957,Z1957⟩,⟨(R u117 Z2787 117),Z7174,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4423 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1198,(R (R Z5620 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2177,Z6746,Z2177,Z2177⟩,⟨(R u121 Z3039 121),Z7383,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4628,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5778,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2401,Z6899,Z2401,Z2401⟩,⟨Z3351,(R (R Z7518 u46 46) u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R (R Z7728 u46 46) u110 110),(R u65 Z30 65)⟩,⟨(R u90 Z905 90),(R (R Z5240 u32 32) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1788,Z6222,Z1788,Z1788⟩,⟨Z2667,Z7083,Z2667,Z2667⟩⟩,⟨⟨(R Z254 u14 14),Z3868,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1101,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1101,Z1101⟩,⟨Z1998,(R (R Z6614 u46 46) u110 110),Z1998,Z1998⟩,⟨(R u117 Z2845 117),Z7220,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4440 u32 32) u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u121 Z1274 121),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z6787,Z2219,Z2219⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7410 u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4718 u120 120),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1497,Z5831,Z1497,Z1497⟩,⟨(R u79 Z2437 79),(R (R Z6942 u46 46) u110 110),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3412,Z7576,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3729,Z7785,(R u4 (R u1 Z92 1) 4)⟩,⟨Z967,Z5275,Z967,Z967⟩,⟨(R u4 Z1834 4),(R (R Z6333 u46 46) u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z7116,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z321 79),(R Z3958 u120 120),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1129,(R Z5583 u120 120),Z1129,Z1129⟩,⟨Z2052,(R Z6669 u64 64),Z2052,Z2052⟩,⟨(R u57 Z2921 57),(R (R Z7261 u46 46) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4462 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5670,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2255,Z6826,Z2255,Z2255⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7440 u46 46) u110 110),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z5113,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1564,Z5982,Z1564,Z1564⟩,⟨Z2486,(R Z6981 u64 64),Z2486,Z2486⟩,⟨Z3470,(R (R Z7627 u46 46) u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,(R (R Z7819 u46 46) u110 110),(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),Z5429,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z6406,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z7155,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4322,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1164,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1164,Z1164⟩,⟨(R u121 Z2119 121),Z6718,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2951 57),(R Z7291 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4548 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1388,(R Z5724 u103 103),Z1388,Z1388⟩,⟨(R u124 Z2287 124),(R (R Z6874 u46 46) u110 110),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3247,(R (R Z7475 u46 46) u110 110),Z3247,Z3247⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5133,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),Z6054,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7027 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,Z7665,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7687 u64 64),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5209 u32 32) u96 96),Z864,Z864⟩,⟨Z1749,Z6162,Z1749,Z1749⟩,⟨Z2613,Z7061,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R (R Z7849 u46 46) u110 110),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),Z5483,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u110 110),Z6510,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2806,Z7186,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1229 u96 96),(R (R Z5625 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6752,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u124 Z3084 124),(R Z7387 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4651,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1455,(R Z5798 u120 120),Z1455,Z1455⟩,⟨Z2406,Z6910,Z2406,Z2406⟩,⟨Z3357,Z7546,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3686,Z7754,(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R (R Z5245 u32 32) u96 96),Z935,Z935⟩,⟨(R Z1813 u103 103),Z6242,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2694 124),Z7101,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3876,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1113,Z5525,Z1113,Z1113⟩,⟨Z2030,Z6630,Z2030,Z2030⟩,⟨Z2878,Z7227,Z2878,Z2878⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4445 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1280 121),(R (R Z5645 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z6792 u64 64),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7423,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z5060 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1509,(R Z5848 u120 120),Z1509,Z1509⟩,⟨(R u79 Z2446 79),Z6964,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3418,(R Z7587 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3735,(R (R Z7792 u46 46) u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),Z5285,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R Z6346 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z7126,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4138 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1137,(R (R Z5589 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z2078 u103 103),Z6682,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2928 57),Z7272,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4467 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,Z5692,Z1346,Z1346⟩,⟨(R Z2268 u60 60),(R (R Z6835 u46 46) u110 110),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3207 u110 110) u122 122),(R (R Z7457 u46 46) u110 110),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5117 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1590,Z6006,Z1590,Z1590⟩,⟨Z2490,(R Z6991 u64 64),Z2490,Z2490⟩,⟨Z3488,Z7637,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3782,Z7825,(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),(R (R Z5434 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),Z6426,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),(R (R Z7159 u46 46) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4340,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1172,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1172,Z1172⟩,⟨(R u121 Z2126 121),(R Z6730 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),Z7318,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z619,Z4584,Z619,Z619⟩,⟨Z1392,(R Z5732 u103 103),Z1392,Z1392⟩,⟨(R Z2318 u46 46),(R (R (R Z6880 u46 46) u64 64) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3260,(R (R Z7479 u46 46) u110 110),Z3260,Z3260⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5141 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1698 65),Z6078,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3546,Z7670,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7712,(R u65 Z22 65)⟩,⟨(R Z889 u26 26),Z5228,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1760,Z6174,Z1760,Z1760⟩,⟨Z2639,Z7070,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1079,(R (R Z5509 u32 32) u96 96),Z1079,Z1079⟩,⟨(R Z1975 u110 110),Z6534,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2810 53),Z7196,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4431 u32 32) u96 96),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5630 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2196,Z6762,Z2196,Z2196⟩,⟨(R u124 Z3088 124),(R Z7397 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4666,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1471,Z5809,Z1471,Z1471⟩,⟨Z2413,(R Z6916 u64 64),Z2413,Z2413⟩,⟨Z3376,(R Z7556 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,(R (R (R Z7765 u46 46) u64 64) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z945,Z5256,Z945,Z945⟩,⟨(R Z1817 u103 103),Z6298,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2707 124),Z7107,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z277,Z3880,Z277,Z277⟩,⟨Z1119,(R Z5540 u103 103),Z1119,Z1119⟩,⟨Z2038,Z6646,Z2038,Z2038⟩,⟨(R Z2883 u64 64),(R Z7237 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4449 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u90 Z1320 90),(R (R Z5652 u32 32) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2238,Z6806,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7429,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),Z5071,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u90 Z1533 90),(R Z5871 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2461,Z6971,Z2461,Z2461⟩,⟨Z3425,(R Z7604 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3741,Z7801,(R u4 Z154 4)⟩,⟨(R u4 Z982 4),Z5293,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z6370,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R (R Z7141 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4184,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1151,(R (R Z5593 u32 32) u96 96),Z1151,Z1151⟩,⟨(R Z2082 u120 120),(R (R (R Z6697 u46 46) u64 64) u110 110),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2938 121),(R (R Z7279 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4484,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,Z5707,Z1358,Z1358⟩,⟨(R u124 Z2276 124),(R Z6855 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3233 u64 64),(R (R Z7464 u46 46) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5121 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1594,Z6022,Z1594,Z1594⟩,⟨Z2500,(R Z7008 u64 64),Z2500,Z2500⟩,⟨Z3495,(R (R Z7648 u46 46) u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3789,(R Z7832 u64 64),(R u68 Z171 68)⟩,⟨Z1018,(R (R Z5438 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1937,Z6458,Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R (R Z7163 u46 46) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,(R Z4354 u120 120),Z387,Z387⟩,⟨Z1179,(R (R Z5611 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2151,Z6734,Z2151,Z2151⟩,⟨(R u57 Z3015 57),(R (R Z7339 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4600,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5737 u103 103),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2334,Z6885,Z2334,Z2334⟩,⟨(R u124 Z3302 124),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z791 79),Z5155,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1712,(R Z6098 u64 64),Z1712,Z1712⟩,⟨Z2576,Z7039,Z2576,Z2576⟩,⟨Z3581,(R (R Z7674 u46 46) u110 110),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,Z7720,(R u65 Z26 65)⟩,⟨Z897,(R (R (R Z5236 u32 32) u96 96) u103 103),Z897,Z897⟩,⟨Z1764,Z6206,Z1764,Z1764⟩,⟨Z2661,Z7077,Z2661,Z2661⟩⟩,⟨⟨Z228,Z3837,Z228,Z228⟩,⟨Z1093,(R (R Z5513 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1984,(R (R Z6586 u46 46) u110 110),Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R Z7201 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R (R Z4436 u32 32) u96 96),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2212,Z6768,Z2212,Z2212⟩,⟨(R u124 Z3098 124),Z7404,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4688,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1479,(R Z5819 u120 120),Z1479,Z1479⟩,⟨Z2430,Z6926,Z2430,Z2430⟩,⟨Z3384,(R Z7566 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7781 u64 64),Z88⟩,⟨Z958,(R Z5263 u103 103),Z958,Z958⟩,⟨(R u4 Z1827 4),Z6318,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),Z7112,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z304,Z3884,Z304,Z304⟩,⟨Z1125,Z5564,Z1125,Z1125⟩,⟨Z2044,(R (R Z6658 u46 46) u110 110),Z2044,Z2044⟩,⟨(R u57 Z2916 57),Z7246,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z535,(R (R (R Z4454 u32 32) u96 96) u120 120),Z535,Z535⟩,⟨(R u90 Z1328 90),(R (R Z5659 u103 103) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2242,Z6821,Z2242,Z2242⟩,⟨(R Z3180 u64 64),(R Z7433 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z740 79),Z5090,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u90 Z1544 90),Z5966,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6977,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3441,Z7621,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3760,(R (R Z7812 u46 46) u110 110),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),Z5305,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z6390,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R Z7151 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4314,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1158,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1158,Z1158⟩,⟨(R u57 Z2095 57),(R Z6706 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),(R Z7286 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4518 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1375,(R Z5717 u103 103),Z1375,Z1375⟩,⟨Z2281,Z6869,Z2281,Z2281⟩,⟨Z3243,(R (R Z7470 u46 46) u110 110),Z3243,Z3243⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z5126 u32 32) u96 96),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u79 Z1598 79),Z6034,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2504 u110 110),Z7022,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3503,Z7658,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z175,Z3797,(R Z7836 u64 64),Z175⟩,⟨(R u53 Z1038 53),(R Z5443 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1948 u46 46),Z6471,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2763 53),(R (R Z7168 u46 46) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4372 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1186,(R (R Z5616 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2161 u46 46),Z6741,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7351,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4616,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u90 Z1423 90),(R Z5752 u103 103),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2344 u110 110),Z6895,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3323,Z7506,Z3323,Z3323⟩⟩,⟨⟨Z811,Z5170,Z811,Z811⟩,⟨Z1734,Z6114,Z1734,Z1734⟩,⟨Z2585,Z7047,Z2585,Z2585⟩,⟨Z3586,(R (R Z7678 u46 46) u110 110),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R (R Z7683 u46 46) u110 110),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5185,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z6150,Z1743,Z1743⟩,⟨(R Z2608 u122 122),Z7055,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3806,(R (R Z7844 u46 46) u110 110),(R u1 Z186 1)⟩,⟨(R u117 Z1062 117),Z5468,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,(R Z6492 u64 64),Z1962,Z1962⟩,⟨(R u117 Z2788 117),Z7176,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4424 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5621 u32 32) u96 96) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6747 u64 64),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3040 121),(R (R Z7384 u46 46) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4636 u120 120),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u124 (R u90 Z1436 90) 124),Z5788,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨Z2402,Z6902,Z2402,Z2402⟩,⟨Z3352,(R Z7530 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u65 Z31 65)⟩,⟨(R u90 Z908 90),(R (R Z5241 u32 32) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1789,Z6226,Z1789,Z1789⟩,⟨Z2678,Z7089,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z256 78),Z3873,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1102,(R (R Z5519 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2000,Z6618,Z2000,Z2000⟩,⟨(R u117 Z2847 117),Z7221,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u90 (R u78 Z485 78) 90),(R (R Z4441 u32 32) u96 96),(R u90 (R u78 Z485 78) 90),(R u90 (R u78 Z485 78) 90)⟩,⟨(R u121 Z1276 121),(R (R Z5641 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,Z6788,Z2220,Z2220⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7417,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4720 u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1498,(R Z5834 u120 120),Z1498,Z1498⟩,⟨Z2439,Z6944,Z2439,Z2439⟩,⟨Z3413,(R Z7577 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3730,(R Z7786 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z968,Z5277,Z968,Z968⟩,⟨(R u4 Z1836 4),(R (R Z6334 u46 46) u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R Z7117 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4124,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1132,Z5586,Z1132,Z1132⟩,⟨Z2067,(R Z6670 u64 64),Z2067,Z2067⟩,⟨(R u57 Z2922 57),Z7263,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4464 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5675,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2264,Z6827,Z2264,Z2264⟩,⟨Z3199,Z7442,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z745 79),Z5114,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1566,Z5990,Z1566,Z1566⟩,⟨Z2487,Z6986,Z2487,Z2487⟩,⟨Z3471,(R (R Z7628 u46 46) u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3776,Z7820,(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R (R Z5431 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z6410,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),Z7156,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4328 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1165,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1165,Z1165⟩,⟨(R u121 Z2121 121),Z6719,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2952 57),Z7295,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z595,Z4556,Z595,Z595⟩,⟨Z1389,(R (R Z5728 u103 103) u120 120),Z1389,Z1389⟩,⟨Z2290,Z6876,Z2290,Z2290⟩,⟨Z3257,Z7476,Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z5134 u120 120),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1689 65),Z6058,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7031 u46 46) u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3534,Z7667,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,Z7699,(R u1 Z16 1)⟩,⟨(R Z885 u26 26),Z5215,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1750,(R Z6166 u64 64),Z1750,Z1750⟩,⟨Z2623,Z7062,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R (R (R Z7850 u46 46) u64 64) u110 110),(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),Z5493,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1972 u110 110),(R (R Z6518 u46 46) u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2807 53),Z7190,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5626 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6758,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u124 Z3085 124),Z7390,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4656,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1464,Z5800,Z1464,Z1464⟩,⟨Z2407,Z6911,Z2407,Z2407⟩,⟨Z3359,Z7552,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3696,Z7757,(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R (R Z5246 u32 32) u96 96),Z938,Z938⟩,⟨(R Z1814 u103 103),(R (R Z6277 u46 46) u110 110),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2700 124),(R (R Z7103 u46 46) u110 110),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u78 Z269 78),Z3877,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1114,(R Z5528 u120 120),Z1114,Z1114⟩,⟨Z2032,Z6634,Z2032,Z2032⟩,⟨(R Z2880 u64 64),Z7232,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z517,(R (R Z4446 u32 32) u96 96),Z517,Z517⟩,⟨(R u90 Z1315 90),(R (R Z5646 u32 32) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2225,Z6800,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7425,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),Z5063,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z5849 u120 120),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R Z2448 u103 103),(R (R Z6967 u46 46) u110 110),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3420,Z7599,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3737,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u4 Z144 4)⟩,⟨(R u4 Z976 4),Z5287,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R Z6348 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R Z7127 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4140 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1141,(R (R Z5590 u32 32) u96 96),Z1141,Z1141⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6686 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2929 57),(R (R Z7274 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4468 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1347,Z5696,Z1347,Z1347⟩,⟨Z2269,(R Z6838 u64 64),Z2269,Z2269⟩,⟨(R (R Z3209 u110 110) u122 122),Z7459,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5118 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u79 Z1591 79),Z6010,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2497,Z7003,Z2497,Z2497⟩,⟨Z3489,(R (R Z7639 u46 46) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3783,(R (R Z7827 u46 46) u110 110),(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R (R Z5435 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),(R (R Z6434 u46 46) u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),Z7160,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4342,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1176,(R (R Z5608 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u121 Z2128 121),Z6731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3012 57),Z7330,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4590,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1393,(R Z5733 u103 103),Z1393,Z1393⟩,⟨(R Z2319 u46 46),(R Z6882 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3263,Z7481,Z3263,Z3263⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5144 u103 103) u120 120),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u65 Z1700 65),Z6082,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3548,Z7671,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R (R Z7714 u46 46) u110 110),(R u65 Z23 65)⟩,⟨(R Z890 u26 26),Z5229,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1761,Z6178,Z1761,Z1761⟩,⟨Z2648,Z7071,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z218 65),Z3832,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1087,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1087,Z1087⟩,⟨(R Z1976 u110 110),(R (R Z6553 u46 46) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2817 53),Z7197,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4432 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5631 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2198,(R Z6763 u64 64),Z2198,Z2198⟩,⟨(R u124 Z3095 124),Z7398,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4668,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1472,Z5810,Z1472,Z1472⟩,⟨Z2415,Z6919,Z2415,Z2415⟩,⟨Z3378,(R (R Z7561 u46 46) u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3712,(R Z7768 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z948,(R Z5259 u103 103),Z948,Z948⟩,⟨Z1818,Z6302,Z1818,Z1818⟩,⟨(R Z2715 u120 120),Z7109,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨Z1121,Z5549,Z1121,Z1121⟩,⟨Z2039,Z6653,Z2039,Z2039⟩,⟨(R Z2884 u64 64),Z7242,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4450 u32 32) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u90 Z1322 90),(R Z5655 u103 103),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2239,Z6812,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7430 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z737 79),Z5072,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u78 Z1534 78),Z5954,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2463,Z6973,Z2463,Z2463⟩,⟨Z3427,Z7616,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3756,(R Z7802 u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R Z5294 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z6374,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z7143,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4202 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1153,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1153,Z1153⟩,⟨Z2083,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z7281,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4486,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,(R (R Z5713 u103 103) u120 120),Z1363,Z1363⟩,⟨(R u124 Z2278 124),Z6857,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3234 u64 64),Z7466,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5122 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u79 Z1595 79),(R Z6026 u64 64),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2501 u110 110),Z7016,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3498,(R Z7651 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3791,(R (R Z7833 u46 46) u110 110),(R u68 Z172 68)⟩,⟨Z1023,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1023,Z1023⟩,⟨(R Z1945 u46 46),Z6466,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2760 53),Z7165,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4369 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1180,(R (R Z5612 u32 32) u96 96),Z1180,Z1180⟩,⟨(R Z2157 u46 46),Z6735,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7341,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4606 u120 120),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5746 u103 103),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2336,Z6888,Z2336,Z2336⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7487 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z793 79),Z5158,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1723,(R Z6100 u64 64),Z1723,Z1723⟩,⟨Z2581,Z7041,Z2581,Z2581⟩,⟨Z3582,Z7675,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,Z7721,(R u65 Z27 65)⟩,⟨(R u90 Z899 90),(R (R Z5237 u32 32) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1765,Z6210,Z1765,Z1765⟩,⟨Z2663,(R (R Z7078 u46 46) u110 110),Z2663,Z2663⟩⟩,⟨⟨(R Z249 u14 14),Z3854,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1097,(R (R Z5514 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1986,Z6594,Z1986,Z1986⟩,⟨(R u53 Z2821 53),Z7209,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4437 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5636 u32 32) u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2215,Z6781,Z2215,Z2215⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7405,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4696 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1487,Z5821,Z1487,Z1487⟩,⟨(R u79 Z2431 79),Z6934,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3385,Z7567,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3725,Z7782,(R u4 (R u1 Z89 1) 4)⟩,⟨Z961,(R (R Z5264 u103 103) u120 120),Z961,Z961⟩,⟨(R u4 Z1828 4),Z6322,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z7113,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3885,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1126,(R Z5568 u120 120),Z1126,Z1126⟩,⟨Z2046,Z6661,Z2046,Z2046⟩,⟨(R u57 Z2917 57),(R Z7247 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u90 Z1331 90),(R Z5661 u103 103),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2243,Z6822,Z2243,Z2243⟩,⟨(R (R Z3181 u46 46) u64 64),Z7436,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z741 79),Z5101,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z5970,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6978 u46 46) u110 110),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3445,(R Z7622 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3761,(R (R (R Z7814 u46 46) u64 64) u110 110),(R u68 Z160 68)⟩,⟨(R u4 Z990 4),Z5312,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z6394,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z7152,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4317 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1160,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1160,Z1160⟩,⟨(R u121 Z2112 121),Z6713,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2943 121),(R (R Z7287 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4526 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1381,(R Z5719 u103 103),Z1381,Z1381⟩,⟨(R u124 Z2282 124),(R (R Z6870 u46 46) u110 110),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3244,Z7472,Z3244,Z3244⟩⟩,⟨⟨(R u79 Z757 79),(R Z5127 u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u79 Z1599 79),Z6042,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2506 u110 110),(R (R Z7023 u46 46) u110 110),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3505,(R Z7659 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3799,(R (R Z7837 u46 46) u110 110),(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),Z5449,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),Z6474,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2784 117),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1189,(R (R Z5617 u32 32) u96 96),Z1189,Z1189⟩,⟨(R Z2162 u46 46),Z6742,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3036 121),(R Z7352 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4622,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u124 (R u90 Z1424 90) 124),(R Z5757 u120 120),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2345 u110 110),Z6896,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3331,Z7507,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),Z5173,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,Z6118,Z1735,Z1735⟩,⟨Z2598,Z7048,Z2598,Z2598⟩,⟨Z3589,Z7679,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3603,(R (R (R Z7684 u46 46) u64 64) u110 110),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z5186,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R (R Z6154 u46 46) u110 110),Z1744,Z1744⟩,⟨(R Z2610 u122 122),Z7056,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z202 65),Z3808,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),Z5476,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z6494,Z1963,Z1963⟩,⟨(R u117 Z2789 117),Z7177,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1209,(R (R Z5623 u32 32) u96 96),Z1209,Z1209⟩,⟨(R (R Z2185 u110 110) u122 122),Z6748,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z3041 121),Z7385,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4642,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1447,(R Z5792 u120 120),Z1447,Z1447⟩,⟨Z2403,Z6904,Z2403,Z2403⟩,⟨Z3353,Z7540,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3683,(R Z7732 u64 64),(R u65 Z33 65)⟩,⟨Z913,(R (R Z5242 u32 32) u96 96),Z913,Z913⟩,⟨Z1799,(R Z6232 u64 64),Z1799,Z1799⟩,⟨(R Z2690 u60 60),Z7093,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u78 Z262 78),Z3874,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1103,(R (R Z5520 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2001,Z6622,Z2001,Z2001⟩,⟨(R (R Z2857 u103 103) u120 120),Z7225,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z493,(R (R Z4442 u32 32) u96 96),Z493,Z493⟩,⟨(R u121 Z1277 121),(R (R Z5642 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,(R (R Z6789 u46 46) u110 110),Z2221,Z2221⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7421,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5058,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1499,Z5841,Z1499,Z1499⟩,⟨(R u79 Z2440 79),(R Z6945 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3415,Z7582,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3732,(R Z7790 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z969,Z5278,Z969,Z969⟩,⟨(R u4 Z1837 4),Z6338,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z7122,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z4136,Z334,Z334⟩,⟨Z1134,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1134,Z1134⟩,⟨Z2071,(R (R Z6674 u46 46) u110 110),Z2071,Z2071⟩,⟨(R u57 Z2926 57),(R Z7264 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4465 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z5676 u120 120),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R Z2266 u60 60),(R Z6828 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7443 u64 64),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5115 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1568,Z5994,Z1568,Z1568⟩,⟨Z2488,(R (R Z6988 u46 46) u110 110),Z2488,Z2488⟩,⟨Z3472,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3778,Z7821,(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z6414,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z7157 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),Z4334,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1166,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1166,Z1166⟩,⟨(R u121 Z2123 121),Z6720,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),Z7301,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z599,Z4567,Z599,Z599⟩,⟨Z1390,(R Z5730 u103 103),Z1390,Z1390⟩,⟨Z2295,(R (R Z6878 u46 46) u110 110),Z2295,Z2295⟩,⟨Z3258,Z7477,Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z5136,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1692 65),Z6062,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7032 u46 46) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3538,Z7668,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7703,(R u1 Z18 1)⟩,⟨Z887,Z5220,Z887,Z887⟩,⟨Z1752,(R Z6168 u64 64),Z1752,Z1752⟩,⟨Z2634,Z7066,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R (R (R Z7851 u46 46) u64 64) u110 110),(R u65 Z212 65)⟩,⟨Z1076,Z5494,Z1076,Z1076⟩,⟨Z1973,Z6526,Z1973,Z1973⟩,⟨(R u53 Z2808 53),Z7191,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z436,(R (R Z4429 u32 32) u96 96),Z436,Z436⟩,⟨(R Z1231 u120 120),(R (R Z5627 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2189,Z6759,Z2189,Z2189⟩,⟨(R u124 Z3086 124),(R (R Z7393 u46 46) u110 110),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4658 u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1469,Z5801,Z1469,Z1469⟩,⟨Z2409,(R (R Z6913 u46 46) u110 110),Z2409,Z2409⟩,⟨Z3373,(R (R Z7553 u46 46) u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3707,(R Z7758 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z5247 u103 103),Z940,Z940⟩,⟨Z1815,(R (R Z6278 u46 46) u110 110),Z1815,Z1815⟩,⟨(R u124 Z2701 124),Z7105,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨Z1116,(R Z5535 u103 103),Z1116,Z1116⟩,⟨Z2033,(R (R Z6638 u46 46) u110 110),Z2033,Z2033⟩,⟨(R Z2881 u64 64),Z7233,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4447 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u90 Z1316 90),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2236,Z6804,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7427,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z734 79),Z5064,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u90 Z1531 90),Z5855,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2454,Z6969,Z2454,Z2454⟩,⟨Z3422,(R (R Z7601 u46 46) u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3738,(R Z7796 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z978 4),Z5290,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z6350,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z7131,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4160,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1143,(R (R Z5591 u32 32) u96 96),Z1143,Z1143⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6690 u46 46) u110 110),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2936 121),(R Z7277 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4478,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1349,Z5700,Z1349,Z1349⟩,⟨(R u124 Z2271 124),(R Z6847 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3211,(R Z7460 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5119 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1592,(R (R Z6014 u46 46) u110 110),Z1592,Z1592⟩,⟨Z2498,(R (R Z7005 u46 46) u110 110),Z2498,Z2498⟩,⟨Z3491,Z7641,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3786,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),(R (R Z5436 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),Z6438,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),Z7161,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4344,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1177,(R (R Z5609 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2131,Z6732,Z2131,Z2131⟩,⟨(R u57 Z3013 57),Z7334,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4594,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1394,(R (R Z5734 u103 103) u120 120),Z1394,Z1394⟩,⟨(R Z2320 u46 46),(R Z6883 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3291 124),(R (R Z7483 u46 46) u110 110),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5146 u103 103),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u65 Z1703 65),(R (R Z6086 u46 46) u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7037,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,(R Z7672 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,Z7718,(R u65 Z24 65)⟩,⟨(R u90 Z892 90),Z5233,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1762,Z6182,Z1762,Z1762⟩,⟨Z2649,Z7075,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1088,(R (R Z5511 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1981,(R (R Z6554 u46 46) u110 110),Z1981,Z1981⟩,⟨(R u53 Z2818 53),(R (R Z7198 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R Z4433 u32 32) u96 96),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1235,(R (R Z5632 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2207,Z6766,Z2207,Z2207⟩,⟨(R u124 Z3096 124),Z7399,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4674,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1473,(R Z5812 u120 120),Z1473,Z1473⟩,⟨Z2418,Z6920,Z2418,Z2418⟩,⟨Z3380,(R (R Z7562 u46 46) u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3713,(R (R Z7772 u46 46) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z954,(R Z5260 u103 103),Z954,Z954⟩,⟨(R u4 Z1822 4),Z6310,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z7110,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3882,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1123,(R Z5555 u120 120),Z1123,Z1123⟩,⟨Z2040,Z6654,Z2040,Z2040⟩,⟨(R Z2885 u64 64),Z7243,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4452 u32 32) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u90 Z1325 90),(R Z5656 u103 103),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2240,Z6818,Z2240,Z2240⟩,⟨Z3158,Z7431,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z738 79),Z5088,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u78 Z1536 78),Z5958,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2472,Z6975,Z2472,Z2472⟩,⟨Z3428,(R Z7617 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3758,Z7806,(R u4 Z156 4)⟩,⟨(R u4 Z986 4),Z5296,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z6378,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),(R Z7144 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4204 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1155,(R (R Z5596 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u57 Z2086 57),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),(R Z7282 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4508,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1372,(R Z5715 u103 103),Z1372,Z1372⟩,⟨Z2279,(R (R Z6859 u46 46) u110 110),Z2279,Z2279⟩,⟨(R Z3235 u64 64),Z7468,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u79 Z1596 79),(R Z6028 u64 64),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2502 u110 110),(R (R Z7018 u46 46) u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3500,Z7654,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3793,Z7834,(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),(R (R Z5441 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1946 u46 46),Z6469,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2761 53),(R Z7166 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4370 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1181,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1181,Z1181⟩,⟨(R Z2158 u46 46),Z6736,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7342 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4608 u120 120),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R Z5748 u103 103) u120 120),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨Z2339,Z6889,Z2339,Z2339⟩,⟨Z3317,(R Z7488 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z797 78),Z5163,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1726,Z6106,Z1726,Z1726⟩,⟨Z2582,Z7042,Z2582,Z2582⟩,⟨Z3583,Z7676,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7722 u64 64),(R u65 Z28 65)⟩,⟨(R u90 Z901 90),(R (R Z5238 u32 32) u96 96),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1782,Z6214,Z1782,Z1782⟩,⟨Z2665,Z7080,Z2665,Z2665⟩⟩,⟨⟨(R Z250 u14 14),Z3861,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1098,(R (R Z5515 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1990,Z6606,Z1990,Z1990⟩,⟨(R u53 Z2822 53),(R (R Z7211 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4438 u32 32) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5637 u32 32) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2216,Z6782,Z2216,Z2216⟩,⟨(R u124 (R Z3100 u122 122) 124),(R (R Z7407 u46 46) u110 110),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4704,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1495,Z5822,Z1495,Z1495⟩,⟨Z2433,Z6935,Z2433,Z2433⟩,⟨Z3386,Z7572,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3726,(R (R Z7783 u46 46) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z964,(R Z5266 u103 103),Z964,Z964⟩,⟨(R u4 Z1831 4),Z6326,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R (R Z7114 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z310,Z3886,Z310,Z310⟩,⟨Z1127,Z5570,Z1127,Z1127⟩,⟨Z2047,Z6662,Z2047,Z2047⟩,⟨(R u57 Z2918 57),Z7251,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z543,(R (R (R Z4456 u32 32) u96 96) u120 120),Z543,Z543⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5662 u103 103),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2247,Z6823,Z2247,Z2247⟩,⟨(R (R Z3182 u46 46) u64 64),Z7438,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5102 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u78 Z1546 78),Z5974,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6979,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3446,Z7625,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3762,(R Z7816 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R (R Z5418 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z6398 u64 64),Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z7153,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4318 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1161,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1161,Z1161⟩,⟨(R u121 Z2115 121),Z6714,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2944 121),(R (R Z7288 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4538 u103 103) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1384,(R (R Z5721 u103 103) u120 120),Z1384,Z1384⟩,⟨(R u124 Z2284 124),Z6872,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3245,(R Z7473 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z758,Z5129,Z758,Z758⟩,⟨(R Z1601 u96 96),Z6046,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2507,Z7025,Z2507,Z2507⟩,⟨Z3527,Z7660,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3801,(R (R Z7838 u46 46) u110 110),(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),Z5452,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1950 u46 46),(R (R Z6478 u46 46) u110 110),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2785 117),(R Z7171 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4421 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1192,(R (R Z5618 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2164,Z6743,Z2164,Z2164⟩,⟨(R u121 Z3037 121),Z7364,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4624,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u124 Z1429 124),Z5760,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2346 u110 110),(R (R Z6897 u46 46) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3337,(R (R Z7508 u46 46) u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),(R Z5174 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,Z6126,Z1736,Z1736⟩,⟨Z2602,(R (R Z7049 u46 46) u110 110),Z2602,Z2602⟩,⟨Z3591,Z7680,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31817 ok31817)
