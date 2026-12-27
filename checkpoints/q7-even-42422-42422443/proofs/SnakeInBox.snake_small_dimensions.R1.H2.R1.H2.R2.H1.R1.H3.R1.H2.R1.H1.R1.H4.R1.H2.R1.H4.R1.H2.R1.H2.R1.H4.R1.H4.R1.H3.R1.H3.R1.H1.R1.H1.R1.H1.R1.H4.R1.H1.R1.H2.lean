import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34878 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440941) (lf 990882088310505508) (lf 90117)) (node (lf 11476983971) (lf 837756396002066460) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 9371972912422530613306) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136905372803273) (lf 5534689832924518449166) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1646737) (lf 3318163) (lf 7969840204539308245024) (lf 1646737)) (node (lf 33538124898317) (lf 1135043453861691420) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 9371927887421373104206) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 7010591488410552565774) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 125353251864604) (lf 7010591507102250238000) (lf 9731956877)) (node (lf 132503030849709) (lf 113261241024556) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106587159) (lf 103360737443900) (lf 48934106587159) (lf 48934106587159)) (node (lf 2040055) (lf 6936714443421567451156) (lf 2040055) (lf 2040055))) (node (node (lf 120407194820747) (lf 131950321729590) (lf 1153030368875036732) (lf 120407194820747)) (node (lf 105015911276699) (lf 16912449588) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909873183) (lf 990876589812842508) (lf 52232909873183) (lf 52232909873183)) (node (lf 1153061709118619886) (lf 7010483406417541988374) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1597573) (lf 3277113) (lf 855787293628678204) (lf 1597573)) (node (lf 1026915284114751620) (lf 119852807651356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 131955220676686) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 6051207674188580175886) (lf 2056429) (lf 2056429))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 990879885126402080) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 1144001175226859550) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071970524325265550) (lf 9298239996915272777818) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9445818464107210014896) (lf 1153030365788028942) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013756563) (lf 11543085063) (lf 1153025970023153712) (lf 12013756563)) (node (lf 12550824099) (lf 9298140892434703007788) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 6493893502061884063756) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456441) (lf 8117396136133673811988) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537050976269) (lf 16107217008) (lf 104459913527358) (lf 33537050976269)) (node (lf 68723570810909) (lf 13825065014) (lf 68723570810909) (lf 68723570810909)) (node (lf 827491) (lf 6936714439023520940044) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 1153012774138593302) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3342661) (lf 17181130832) (lf 1155205)) (node (lf 7046766629) (lf 14630469660) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 136354743648356) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 846761401870942222) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 3187075) (lf 828752496758816804) (lf 918828891648401540)) (node (lf 34637904994347) (lf 8412634118803669221406) (lf 34637904994347) (lf 34637904994347)) (node (lf 1761491) (lf 78071970119694) (lf 1761491) (lf 1761491)) (node (lf 2023669) (lf 675621313334919188) (lf 2023669) (lf 2023669))) (node (node (lf 118208171548823) (lf 11678031918) (lf 7969840217733447778360) (lf 118208171548823)) (node (lf 34638307581975) (lf 117659421818926) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711884953) (lf 7010429357724455305228) (lf 16711884953) (lf 16711884953)) (node (lf 1040507) (lf 1153025968144105492) (lf 1040507) (lf 1040507))) (node (node (lf 52231030431759) (lf 1080976069681348684) (lf 1153042464039993412) (lf 52231030431759)) (node (lf 69823216672799) (lf 1026938369496236086) (lf 69823216672799) (lf 69823216672799)) (node (lf 1099005867796758692) (lf 7010591487311040937996) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3244303) (lf 846759198686937110) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598023) (lf 3359063) (lf 6789194540624220913696) (lf 598023)) (node (lf 3959791659) (lf 1117005965339246620) (lf 3959791659) (lf 3959791659)) (node (lf 51132458639373) (lf 9150548943038434689100) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 720654012013346830) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 119855693643783) (lf 140748494979108) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 8855419026968287068190) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832836757) (lf 828752498033885220) (lf 14832836757) (lf 14832836757)) (node (lf 8389566517) (lf 1044919785878257684) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972959257) (lf 117656670355508) (lf 1044936275599687736) (lf 5972959257)) (node (lf 16644513944) (lf 9372080992216517935150) (lf 16644513944) (lf 16644513944)) (node (lf 51133398229021) (lf 675616915288408076) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224522429) (lf 140747421237268) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 855771900802187406) (lf 1117012563281772634) (lf 140753058463824) (lf 855771900802187406)) (node (lf 14161600707) (lf 136351925076026) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 855760901323079692) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522847) (lf 990874387702579222) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286727) (lf 3244337) (lf 140748629688358) (lf 286727)) (node (lf 1351717) (lf 963857187447488540) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 9372080998813587701818) (lf 13893181639) (lf 13893181639)) (node (lf 893027) (lf 6789068429939049660430) (lf 893027) (lf 893027))) (node (node (lf 7379454317793767374980) (lf 3424613) (lf 1153024869437767712) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 783713200205316126) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784527) (lf 9372081009808703979598) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129454063665) (lf 828740403070435342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 138547391594524) (lf 8560118009296671146032) (lf 11879456909)) (node (lf 132503030833297) (lf 131952938975276) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 103360737558588) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 1153011674492731412) (lf 2023639) (lf 2023639))) (node (node (lf 837756402512576650) (lf 139646432886791) (lf 8117540273311982485564) (lf 837756402512576650)) (node (lf 9224227824150619963546) (lf 981902372551442484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418591) (lf 6493974566855176880140) (lf 69825364418591) (lf 69825364418591)) (node (lf 1148555360443678910) (lf 8117288050842128351254) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1204363) (lf 3440955) (lf 103364428546108) (lf 1204363)) (node (lf 10846892702916925472774) (lf 442396) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047094345) (lf 119861129461846) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 6936651389728249266190) (lf 1958091) (lf 1958091))) (node (node (lf 42333143965709) (lf 3359091) (lf 990879885260718112) (lf 42333143965709)) (node (lf 130304007577741) (lf 8855274911780210950174) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434513) (lf 9372081016405773746266) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011597586608) (lf 972855591146553358) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 29139004465171) (lf 963864887183458348) (lf 1044931877553176624) (lf 29139004465171)) (node (lf 33538930286629) (lf 918829986595897390) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691900403601495359512) (lf 639588118269378572) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905641107641) (lf 7010609506107596963860) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478164998020239958028) (lf 16644087928) (lf 1153040264614051902) (lf 10478164998020239958028)) (node (lf 12685099180) (lf 16107044918) (lf 12685099180) (lf 12685099180)) (node (lf 57731139018789) (lf 1153011673955860492) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 8117360108436166410262) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3293511) (lf 120956614590556) (lf 1105927)) (node (lf 11342766245) (lf 16912449564) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 138554572243056) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 990876589947060238) (lf 7315497005) (lf 7315497005))) (node (node (lf 81604190059559036492267526) (lf 3416479) (lf 1153022670682914852) (lf 81604190059559036492267526)) (node (lf 34637904994319) (lf 9371864810638310735902) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 846759199962005526) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 8559964871516177481748) (lf 2056439) (lf 2056439))) (node (node (lf 963853893275631750) (lf 981880385204600878) (lf 7305766438277950718008) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 136351119769646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696389844770185298) (lf 7969660049559096819724) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2089211) (lf 8117459186528457113620) (lf 2089211) (lf 2089211))) (node (node (lf 88521357615247) (lf 963883578881130574) (lf 140750776565830) (lf 88521357615247)) (node (lf 140200551866527) (lf 1144031961552699446) (lf 140200551866527) (lf 140200551866527)) (node (lf 16577798343) (lf 828739303558807564) (lf 16577798343) (lf 16577798343)) (node (lf 3178773) (lf 8560136009401529499670) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598041) (lf 3227993) (lf 792721501656055840) (lf 598041)) (node (lf 11745468587) (lf 1026938369496236060) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 9298140910026889052236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 738668410522861582) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574514024582) (lf 95666437472284) (lf 8560081975002093977638) (lf 7600842271574514024582)) (node (lf 8781442908838841073806) (lf 9298239963929923944478) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443482309) (lf 828759095103651888) (lf 16443482309) (lf 16443482309)) (node (lf 2040053) (lf 6789122476433113088020) (lf 2040053) (lf 2040053))) (node (node (lf 12416393367) (lf 136348368306228) (lf 990893079400251448) (lf 12416393367)) (node (lf 1531963) (lf 12482723892) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 8559964867118130970636) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 828747003898298390) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10625473221738958618640) (lf 1080989262411497479) (lf 140753058463838) (lf 10625473221738958618640)) (node (lf 55530505183301) (lf 9371864826031473524794) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605859799080) (lf 1153029266142167052) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3277089) (lf 747685509408800800) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 140749300777008) (lf 548875)) (node (lf 88255274378863047984037892) (lf 1134993975837704220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036163) (lf 125358016593996) (lf 14430036163) (lf 14430036163)) (node (lf 909411) (lf 666610815545278478) (lf 909411) (lf 909411))) (node (node (lf 10403029131) (lf 3260777) (lf 1153025968949411872) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 918821190502875166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 9298140915524447191126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363561) (lf 846754801579950094) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1543675923) (lf 10603446279) (lf 846773492338098224) (lf 1543675923)) (node (lf 1080961229026328720) (lf 8043699245025388494892) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748119) (lf 140754334220348) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 792714903646765076) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 981886983751221386) (lf 1144016568389681159) (lf 8560280145480326545468) (lf 981886983751221386)) (node (lf 33539064504365) (lf 1135024762163740724) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832836769) (lf 7305631306099873546252) (lf 14832836769) (lf 14832836769)) (node (lf 17249067249) (lf 6789140491931134230550) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597587) (lf 3309885) (lf 104463940173886) (lf 1597587)) (node (lf 783718705347707014) (lf 136347495350300) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 138552827412566) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 7969669057857863204878) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 140748226543648) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 119857371365406) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396576851988690042896) (lf 138001326563388) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 1044913185855619086) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 1080958477495304236) (lf 990888681353740336) (lf 10182836929063844724740)) (node (lf 64325524299813) (lf 963865983540707374) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711885015) (lf 1152999579327774732) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 846758100114833428) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636831121431) (lf 17046741118) (lf 1153049060707205182) (lf 34636831121431)) (node (lf 1564735) (lf 927853678659469366) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 6936768482219049484300) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326217) (lf 7010591492808599076886) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3490125) (lf 17181130846) (lf 581639)) (node (lf 11879653541) (lf 981896874993221660) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 139654889193596) (lf 14698504331) (lf 14698504331)) (node (lf 16175177901) (lf 6493974567954688507918) (lf 16175177901) (lf 16175177901))) (node (node (lf 113809185431691) (lf 3539325) (lf 1153024869706203172) (lf 113809185431691)) (node (lf 105015240155307) (lf 9150512888952648220702) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698569875) (lf 137999447965728) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 792718206745051156) (lf 2056371) (lf 2056371))) (node (node (lf 1677910037) (lf 1144009971790233646) (lf 855785090578890808) (lf 1677910037)) (node (lf 66524279136297) (lf 8043708253324154880046) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 1153002877862707212) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 1044916484390387732) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 105014166282383) (lf 981902375437156438) (lf 1153049061244076102) (lf 105014166282383)) (node (lf 139650796044446) (lf 1135043453861691446) (lf 139650796044446) (lf 139650796044446)) (node (lf 16577519783) (lf 7969840193544191967244) (lf 16577519783) (lf 16577519783)) (node (lf 3293461) (lf 1153025968278323222) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253511) (lf 3359067) (lf 7010591498306157215776) (lf 1253511)) (node (lf 11745452195) (lf 1144031961552699420) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 9372026965513663807564) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 8117315068041846112270) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473615) (lf 3624108039) (lf 8560118003799113007142) (lf 3288473615)) (node (lf 1450033) (lf 95669054717996) (lf 1450033) (lf 1450033)) (node (lf 1098999269854691524) (lf 140754334122032) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023543) (lf 720657309608706068) (lf 2023543) (lf 2023543))) (node (node (lf 14563877013) (lf 442373) (lf 1153049060304551992) (lf 14563877013)) (node (lf 11585104750433446281258) (lf 1080966172666970164) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1810637) (lf 792718206208180236) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902529118) (lf 972862191974416406) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805829785) (lf 1144039658604183652) (lf 10805829785) (lf 10805829785)) (node (lf 13758931139) (lf 9298086856935755857978) (lf 13758931139) (lf 13758931139)) (node (lf 16712081641) (lf 76972122832908) (lf 16712081641) (lf 16712081641)) (node (lf 3227941) (lf 855771900465889312) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 972878684917268536) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 11677319196) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 139651667968076) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 8559955861018387841038) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3457387) (lf 891800692518862880) (lf 11476787339)) (node (lf 97318390292621) (lf 918821190502891550) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813011087502) (lf 9372062999808240975958) (lf 113813011087502) (lf 113813011087502)) (node (lf 132507057856689) (lf 1153025967741452302) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161191059) (lf 783720902088310828) (lf 8560136023695180660784) (lf 14161191059)) (node (lf 3691421747) (lf 8043708252224643252268) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068054) (lf 5460875833932270125068) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496542763149099064) (lf 6936804515414115024916) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 51129505521685) (lf 14362402902) (lf 1153049060572987452) (lf 51129505521685)) (node (lf 68723570860077) (lf 1135026961187029044) (lf 68723570860077) (lf 68723570860077)) (node (lf 14765719712) (lf 8560009903114404757516) (lf 14765719712) (lf 14765719712)) (node (lf 1157564759124410608) (lf 738672808569372694) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 106501) (lf 3195205) (lf 990900780008177734) (lf 106501)) (node (lf 3825541159) (lf 1026922976333217820) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 136354072559706) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 1153003977508569102) (lf 8389533805) (lf 8389533805))) (node (node (lf 112711552868493) (lf 3424633) (lf 792723700679311396) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 138549069316126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 1130506869958737932) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 5903633724897170210836) (lf 811091) (lf 811091))) (node (node (lf 47832447049751) (lf 95666437521454) (lf 1153049059767681072) (lf 47832447049751)) (node (lf 34638441930791) (lf 102266258800686) (lf 34638441930791) (lf 34638441930791)) (node (lf 2040025) (lf 6051198665889813790732) (lf 2040025) (lf 2040025)) (node (lf 9187586568371679461560) (lf 7969849205141493235732) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 52231030448159) (lf 963882479369502796) (lf 140750642348100) (lf 52231030448159)) (node (lf 69823216705583) (lf 981897974504865846) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307497435301) (lf 792710506539778060) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293453) (lf 1153022669743390742) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3211601) (lf 738678305187987488) (lf 1630343)) (node (lf 15637815465) (lf 1144026463994478620) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 9298086866831360507980) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 7305631307199385174030) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938911371) (lf 3441023) (lf 891802892481642532) (lf 96217938911371)) (node (lf 105015240155279) (lf 8855401012569777553438) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832787605) (lf 138003474497628) (lf 14832787605) (lf 14832787605)) (node (lf 8389599349) (lf 84672328106004) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797333) (lf 1089588) (lf 891813886658396216) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 8855401021365870575662) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224362949183415074970) (lf 6789077436038792790028) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050138345532) (lf 990873288190951444) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014031999119) (lf 1117010364258517078) (lf 1044956066809086032) (lf 105014031999119)) (node (lf 4765294659) (lf 117660227125306) (lf 4765294659) (lf 4765294659)) (node (lf 135255501095078) (lf 1153024868095590412) (lf 135255501095078) (lf 135255501095078)) (node (lf 3227927) (lf 82469680971798) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3490139) (lf 828750298675085344) (lf 1384581)) (node (lf 12550758539) (lf 1144034160575987740) (lf 12550758539) (lf 12550758539)) (node (lf 990904631520952460) (lf 9298122896727891165262) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958095) (lf 8117360104038119899150) (lf 1958095) (lf 1958095))) (node (node (lf 5435957261) (lf 112159112134684) (lf 1153024869840420902) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 11543167020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269451923604) (lf 101161714303032) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8523800663) (lf 8560009907512451268628) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 113258623778870) (lf 1153029269363392572) (lf 7969822190145161576596)) (node (lf 103916399648939) (lf 14630469684) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909938767) (lf 882790198755753996) (lf 52232909938767) (lf 52232909938767)) (node (lf 115457101795695841518534718) (lf 140747824349206) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 1135043454465704056) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 8855401027962940342330) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803301) (lf 8560280119092047478796) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227943) (lf 990879889287249952) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 90170289012772) (lf 155653)) (node (lf 12013854883) (lf 10603446300) (lf 12013854883) (lf 12013854883)) (node (lf 12027664485213765386246) (lf 9372026955618059157562) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803241) (lf 693635716005134350) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1384601) (lf 3514795) (lf 8117414157129253093408) (lf 1384601)) (node (lf 33538393350181) (lf 1144050653250650140) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523139655) (lf 9372026966613175435342) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 7305739393590442262542) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 131950321729564) (lf 828759093828583472) (lf 10805715087)) (node (lf 132503030849705) (lf 117659287601196) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775721031) (lf 138001326407740) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 7010501419716539875348) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073901723) (lf 131948911968263) (lf 990895278289190972) (lf 120409073901723)) (node (lf 105015911211163) (lf 17046683700) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451359) (lf 84671791349772) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106302) (lf 7231844335302459260950) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1138823) (lf 3309881) (lf 103364428431420) (lf 1138823)) (node (lf 1026915284316102788) (lf 125351036878876) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5973286981) (lf 136353267253326) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 6124994650483552600078) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 3441009) (lf 87967239110688) (lf 1155085)) (node (lf 97318390243469) (lf 102265185058846) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 9372026973210245202010) (lf 44535523156041) (lf 44535523156041)) (node (lf 1085498367919587504) (lf 990869989521752078) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161240211) (lf 918828890909671468) (lf 882802289357127728) (lf 14161240211)) (node (lf 12550824083) (lf 9298276000423524368428) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486510664) (lf 6789041407241773760524) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 136905775325369) (lf 828743701605318676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129237020685) (lf 16107044871) (lf 140750239694910) (lf 51129237020685)) (node (lf 68723570745373) (lf 14362001462) (lf 68723570745373) (lf 68723570745373)) (node (lf 811075) (lf 738667310071709708) (lf 811075) (lf 811075)) (node (lf 3514795) (lf 6789194535126662774806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3162439) (lf 990910675612827736) (lf 1220741)) (node (lf 3825606697) (lf 15301640220) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 138553766936676) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 855768601125699598) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 3219847) (lf 8117396144929766834212) (lf 1171471)) (node (lf 26941189349391) (lf 8855355976573503766558) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794259) (lf 140754333843470) (lf 1794259) (lf 1794259)) (node (lf 2056437) (lf 7969669061156398088212) (lf 2056437) (lf 2056437))) (node (node (lf 118208171532435) (lf 11677319175) (lf 8117414170323392626744) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 119858445107246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 882786896194338836) (lf 1007707) (lf 1007707))) (node (node (lf 10551960982613844549654) (lf 1080976068271767559) (lf 1153049061109858372) (lf 10551960982613844549654)) (node (lf 69823216607263) (lf 1080981565829988406) (lf 69823216607263) (lf 69823216607263)) (node (lf 1099008066820014244) (lf 828739302619283468) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260687) (lf 7969840199041750106134) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335889) (lf 3424599) (lf 6936768493214165762080) (lf 335889)) (node (lf 3959808043) (lf 1135020364117164060) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947140) (lf 9298122895628379537484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 8560009904213916385294) (lf 8523751535) (lf 8523751535))) (node (node (lf 7600770206283894702214) (lf 131950321729543) (lf 6789194543922755797030) (lf 7600770206283894702214)) (node (lf 131403384938639) (lf 9150566932148176764958) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449541) (lf 846766896543399972) (lf 16443449541) (lf 16443449541)) (node (lf 7852564533) (lf 140747824332820) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 119855827861556) (lf 140749837041720) (lf 5973155865)) (node (lf 136351858360472) (lf 442420) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725718605853) (lf 7969669056758351577100) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 720660612841209878) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 855771900802154638) (lf 1135026961791287386) (lf 990910671586295896) (lf 855771900802154638)) (node (lf 14161633475) (lf 138550948364346) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 8560145011103226118156) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178785) (lf 8560280124589605617686) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3260721) (lf 846773497304154160) (lf 548871)) (node (lf 55528894308389) (lf 981871586225405980) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430052551) (lf 113263388508236) (lf 14430052551) (lf 14430052551)) (node (lf 1007725) (lf 6936642382528994508814) (lf 1007725) (lf 1007725))) (node (node (lf 1138699) (lf 3457381) (lf 8117423164328507850784) (lf 1138699)) (node (lf 59927477723149) (lf 95668115193886) (lf 59927477723149) (lf 59927477723149)) (node (lf 52232104501263) (lf 8412697199984778100822) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992464) (lf 1153022669206519822) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879587985) (lf 139646432673799) (lf 1153022671488221232) (lf 11879587985)) (node (lf 797232803100295312) (lf 136350985551916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038939215151174) (lf 138001326522428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 6494001592850987663380) (lf 2039929) (lf 2039929))) (node (node (lf 981871590588432522) (lf 12483338298) (lf 972880879913992252) (lf 981871590588432522)) (node (lf 9224218816401005428890) (lf 1026938369496236084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364353055) (lf 6789122472035066576908) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304359002361) (lf 720658410059857942) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335435) (lf 3473723) (lf 1044938477978583100) (lf 1335435)) (node (lf 10846928731713944436742) (lf 117653515976732) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7047159881) (lf 125358687682646) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 7010438366023221690382) (lf 1958059) (lf 1958059))) (node (node (lf 42334217805837) (lf 3391859) (lf 8560280130087163756576) (lf 42334217805837)) (node (lf 103915460010125) (lf 112160789856286) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418185) (lf 9372026978707803340900) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 1153040261392826382) (lf 974965) (lf 974965))) (node (node (lf 29139004497941) (lf 981879285692973100) (lf 140749300170800) (lf 29139004497941)) (node (lf 33538930286613) (lf 981880382318608430) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495359512) (lf 7969633027961332547596) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185305) (lf 846758099175309332) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85837127663781805736230924) (lf 16912523388) (lf 990896377935134782) (lf 85837127663781805736230924)) (node (lf 16912982202) (lf 16643981366) (lf 16912982202) (lf 16912982202)) (node (lf 107598678076773038304280644) (lf 6494001588452941152268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 792716004097916950) (lf 3227913) (lf 3227913)))) (node (node (node (lf 122887) (lf 3342663) (lf 1044956070164627548) (lf 122887)) (node (lf 11879653543) (lf 17046683676) (lf 11879653543) (lf 11879653543)) (node (lf 14698537163) (lf 139654083887216) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 84671925567502) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370651179753903570950) (lf 3441021) (lf 7010609514903689986084) (lf 81605370651179753903570950)) (node (lf 25841409253391) (lf 7896134291938117009438) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134467) (lf 1130506870629826582) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 1153003977911222292) (lf 2023635) (lf 2023635))) (node (node (lf 963857191877664902) (lf 1026916381478387758) (lf 855785089639366712) (lf 963857191877664902)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770185290) (lf 8117234002149041668108) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2056411) (lf 891794096388620308) (lf 2056411) (lf 2056411))) (node (node (lf 105014166282395) (lf 1026933973664432206) (lf 972886377472131142) (lf 105014166282395)) (node (lf 140200551768223) (lf 1080983764853276726) (lf 140200551768223) (lf 140200551768223)) (node (lf 16577798311) (lf 1153022669072302092) (lf 16577798311) (lf 16577798311)) (node (lf 3195157) (lf 1153024868766679062) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598057) (lf 3277145) (lf 8560081971703559094304) (lf 598057)) (node (lf 11611234467) (lf 1080981565829988380) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 9371927886321861476428) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 8560027918612425900046) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 95666571690012) (lf 1153018272770555942) (lf 1187857)) (node (lf 8781505959783715651726) (lf 9372026940224896368670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832672917) (lf 846773493613166640) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 6936696429023057936404) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877015) (lf 136347495333895) (lf 8560280143281303289912) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 918836583665713204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353243) (lf 1153003977374351372) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 846761402407813142) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10625473221738958618640) (lf 1117018060839911524) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11953832472922519257092) (lf 7896134307331279798330) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175145189) (lf 8117459182130410602508) (lf 16175145189) (lf 16175145189)) (node (lf 3326241) (lf 792721505682587680) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 846777895350665272) (lf 286739)) (node (lf 88255274414891845003001860) (lf 1144001175226662940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430101703) (lf 131955086458956) (lf 14430101703) (lf 14430101703)) (node (lf 909387) (lf 7969660050658608447502) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 3309929) (lf 882793493264105504) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 1080950779504132126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 113813078204559) (lf 9371927891819419615318) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074417) (lf 1153024868229808142) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 10604306462) (lf 7969840213335401267248) (lf 10134659219)) (node (lf 1080961229026295952) (lf 8855355984270085161004) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441649815) (lf 104460249186366) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 7969786154746709934100) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8043618172539877081226) (lf 13691297868) (lf 1153042463503122492) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 1026940568519524404) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248788641) (lf 720652911562194956) (lf 17248788641) (lf 17248788641)) (node (lf 17249050873) (lf 6936714444521079078934) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597603) (lf 3350935) (lf 140750240301118) (lf 1597603)) (node (lf 1384489) (lf 138546787041308) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 139652339056726) (lf 14564270277) (lf 14564270277)) (node (lf 1126030764565676202) (lf 8117243010447808053262) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 6789194542823244169252) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 125354929586206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540220432) (lf 792710506875322380) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974947) (lf 140747018584078) (lf 974947) (lf 974947))) (node (node (lf 10182836931263069331460) (lf 1080958476085460999) (lf 8560280138883256778800) (lf 10182836931263069331460)) (node (lf 93091568025198314593337380) (lf 981880382318624814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711885015) (lf 5534689831825006821388) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 8560136008302017871892) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 52229017165847) (lf 17046683655) (lf 972885277557784644) (lf 52229017165847)) (node (lf 34638576148527) (lf 981896874993221686) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307766132901) (lf 792710505600253964) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 828744800177422358) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3440975) (lf 140753058873448) (lf 1171591)) (node (lf 12416524453) (lf 1080976068271767580) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 8043708269816829296716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484325) (lf 6789122473134578204686) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938927759) (lf 3359103) (lf 855774095462613028) (lf 96217938927759)) (node (lf 97318524510351) (lf 9298086841542593069086) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352197) (lf 103364428587068) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 828747003764080660) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 1144009971319816199) (lf 1153025970560024632) (lf 2214797335)) (node (lf 66524279136281) (lf 9150512897748741242926) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020867820241098) (lf 693636815382560780) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14020088513050675347548) (lf 140747421122580) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 87421577519247) (lf 981902372551442439) (lf 1044953867785797712) (lf 87421577519247)) (node (lf 1144019321196232862) (lf 1144052852273938486) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135255904026822) (lf 8117414146134136815628) (lf 135255904026822) (lf 135255904026822)) (node (lf 3326229) (lf 882787996645490710) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384583) (lf 3391835) (lf 828750297735561248) (lf 1384583)) (node (lf 12550791339) (lf 1080983764853276700) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 9372081008709192351820) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 1153012773601722382) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957263) (lf 1089564) (lf 1153022670817132582) (lf 5435957263)) (node (lf 62125695688749) (lf 11543150636) (lf 62125695688749) (lf 62125695688749)) (node (lf 990910679371776148) (lf 846777891659677752) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523817079) (lf 7969714097152671875092) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416458905) (lf 1089590) (lf 8117423179721670639676) (lf 12416458905)) (node (lf 11585104751532957909034) (lf 13690830900) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2072797) (lf 828747003227209740) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529086) (lf 990876590483931158) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805829777) (lf 1144039658738401380) (lf 10805829777) (lf 10805829777)) (node (lf 125907840311491) (lf 9371873833230728282170) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145161) (lf 140746884251660) (lf 16175145161) (lf 16175145161)) (node (lf 3260709) (lf 882793498230161440) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 990893083426783288) (lf 1138821)) (node (lf 774711505958748292) (lf 3624304668) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436416071) (lf 117661569302606) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 1153002877996924942) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3539307) (lf 8117459193125526880288) (lf 13624270987)) (node (lf 103915460059301) (lf 963857187447685150) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071970524325265550) (lf 9372081014206750490710) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419347121) (lf 1153029266276384782) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10403111059) (lf 94566925893676) (lf 1153024870511509552) (lf 10403111059)) (node (lf 3959857203) (lf 8043744281021662281772) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270018969750) (lf 5534662810227242549260) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956300009) (lf 7010591491709087449108) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 33537319477261) (lf 14630821978) (lf 1153029269497610302) (lf 33537319477261)) (node (lf 68723570860061) (lf 1144050653250650164) (lf 68723570860061) (lf 68723570860061)) (node (lf 140752254075040) (lf 1153009474932572172) (lf 140752254075040) (lf 140752254075040)) (node (lf 3162371) (lf 8560027923010472411158) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3227973) (lf 108861986684998) (lf 172037)) (node (lf 7046766631) (lf 13690830876) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 138553095848026) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 720660612304338958) (lf 7584194637) (lf 7584194637))) (node (node (lf 774698310208405636) (lf 3449251) (lf 8560081973902582349860) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 139648580960286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 137999045214222) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 6789077440436839301140) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 95661135872007) (lf 7010609525898806263864) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 7600896323561772761134) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777817) (lf 6493920523659648335884) (lf 1777817) (lf 1777817)) (node (lf 9445854497302006923448) (lf 8117423157731438084116) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 34636696838159) (lf 981896877879017548) (lf 972885277960503364) (lf 34636696838159)) (node (lf 69823216705567) (lf 1080977167783411766) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099008067021611204) (lf 8560081960708442816524) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326221) (lf 7010609507207108591638) (lf 3326221) (lf 3326221)))) (node (node (node (lf 139271) (lf 3244369) (lf 738678306127511584) (lf 139271)) (node (lf 15637881001) (lf 963883575726948380) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140421) (lf 9371873843126332932172) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484269) (lf 720654011073822734) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124955787) (lf 3473791) (lf 1044925280483409956) (lf 113810124955787)) (node (lf 131404458762415) (lf 9150548917749667250206) (lf 131404458762415) (lf 131404458762415)) (node (lf 14161584277) (lf 16845586526) (lf 14161584277) (lf 14161584277)) (node (lf 8121131109) (lf 972862191840198676) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410069) (lf 425991) (lf 891813887597920312) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 9150548926545760272430) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020317460381850) (lf 6936651388628737638412) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852565098911132447113276) (lf 8560280123490093989908) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7010483411371519295630) (lf 1135024762768031830) (lf 140752253059152) (lf 7010483411371519295630)) (node (lf 13356277955) (lf 119859250413626) (lf 13356277955) (lf 13356277955)) (node (lf 135255903748262) (lf 855760900383555596) (lf 135255903748262) (lf 135255903748262)) (node (lf 3277079) (lf 1044917583902015510) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3539291) (lf 8560118000500578123808) (lf 1646725)) (node (lf 1417261) (lf 1117018059967332380) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 9371909873022863589454) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958063) (lf 792711606051405838) (lf 1958063) (lf 1958063))) (node (node (lf 3288604689) (lf 113258623778844) (lf 8117423167627042734118) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 1135001672419295276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1098999269854576788) (lf 855787289937690684) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8523800631) (lf 1153009475469443092) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008776339) (lf 117656670355510) (lf 7969885255928744820796) (lf 102815008776339)) (node (lf 103916399648923) (lf 15301640244) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 891797398010511372) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358953199) (lf 6493974572352735019030) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11208532131) (lf 1144050653720461432) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 9150548933142830039098) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388489) (lf 1153042460281896972) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260711) (lf 87971265757216) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 990883187822133286) (lf 90119)) (node (lf 12013887651) (lf 918821190502694940) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512367419398) (lf 9298276008120105762874) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9150666052578913616040) (lf 5903624714399380570126) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1646745) (lf 3375461) (lf 846764697184600096) (lf 1646745)) (node (lf 26941055082509) (lf 1144052852273938460) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784583) (lf 9298276019115222040654) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129856716849) (lf 828740402130911246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456911) (lf 131948911755271) (lf 8117396151526836600880) (lf 11879456911)) (node (lf 132503030849681) (lf 119858310889516) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775720983) (lf 972880880249536572) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089207) (lf 738671708118220820) (lf 2089207) (lf 2089207))) (node (node (lf 120409073868947) (lf 136348368306230) (lf 103360401899580) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 981896874993221684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418639) (lf 140747824267276) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153061709118619838) (lf 720658409120333846) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1204359) (lf 3359035) (lf 972880883940524092) (lf 1204359)) (node (lf 1368103) (lf 131948911951900) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 138552290541646) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 6493929531958414721038) (lf 1941675) (lf 1941675))) (node (node (lf 42333143932939) (lf 3457393) (lf 1044923081460154400) (lf 42333143932939)) (node (lf 103915728511117) (lf 7527109338470707314718) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 9298276025712291807322) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011731837104) (lf 78071634460686) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7748434236364146507923) (lf 918828887084204039) (lf 1153029268558086192) (lf 7748434236364146507923)) (node (lf 102266595197074) (lf 95661135921198) (lf 102266595197074) (lf 102266595197074)) (node (lf 1549287205854838808) (lf 6936615359831718608908) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141303956283625) (lf 8560117993903508357140) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569877) (lf 16107233392) (lf 8117540274411494113342) (lf 51131384569877)) (node (lf 11658617006051033448476) (lf 14630469686) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 811043) (lf 738667311011233804) (lf 811043) (lf 811043)) (node (lf 3383707) (lf 6936768487716607623190) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3211591) (lf 118757591335000) (lf 1351813)) (node (lf 7046832169) (lf 16107044892) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 139653278580836) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 84671925452814) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789811215) (lf 3375485) (lf 828752497698340900) (lf 43432789811215)) (node (lf 34637904994343) (lf 9150503881753393463326) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728707) (lf 846758100450377748) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 8117243013746342936596) (lf 2007251) (lf 2007251))) (node (node (lf 711652314142883974) (lf 918829990421299246) (lf 846777891324133432) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 125356003328046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52233044189267) (lf 7305577262904345001996) (lf 52233044189267) (lf 52233044189267)) (node (lf 1007675) (lf 882786897133862932) (lf 1007675) (lf 1007675))) (node (node (lf 10551960982613777367054) (lf 1117004866700378188) (lf 990900775847329862) (lf 10551960982613777367054)) (node (lf 105015911243935) (lf 1117010363385823286) (lf 105015911243935) (lf 105015911243935)) (node (lf 16577847529) (lf 7969822179145682452492) (lf 16577847529) (lf 16577847529)) (node (lf 3293455) (lf 8117414151631694954518) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598033) (lf 3178841) (lf 792721500716531744) (lf 598033)) (node (lf 3959775267) (lf 1144027563506122780) (lf 3959775267) (lf 3959775267)) (node (lf 100344827885064449117683724) (lf 8855419052257054507084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 1153009475066789902) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 86870344319004) (lf 6936768496512700645414) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 9298140884738121613342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564237461) (lf 846767996055027750) (lf 14564237461) (lf 14564237461)) (node (lf 16980582645) (lf 6051252713483388846100) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893333) (lf 125353251864628) (lf 8117540271112959230008) (lf 10268893333)) (node (lf 136351858360472) (lf 117653515976756) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725718491165) (lf 8117243009348296425484) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513900345131196) (lf 738675011350724630) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 855771350710796430) (lf 1144034160575987719) (lf 140751984640088) (lf 855771350710796430)) (node (lf 945866985711370435) (lf 139650460008506) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 66528037642281) (lf 1153025967607234572) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211553) (lf 1044917583902130198) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 990888685380272176) (lf 155659)) (node (lf 55528894341157) (lf 1026907583170199580) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 117661435084876) (lf 118211393151171) (lf 118211393151171)) (node (lf 893003) (lf 7010429358823966933006) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 3178857) (lf 855771896439357472) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 7527055295275178770462) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465414) (lf 8855419057754612645974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992432) (lf 7010609502809062080526) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 792721505079378060) (lf 10603446277) (lf 7231970450385677025328) (lf 792721505079378060)) (node (lf 1080961229026328744) (lf 138550008840236) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038939215151126) (lf 1044938474623098940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 747678908312502292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 981886983952621714) (lf 12483354682) (lf 1153040264479834172) (lf 981886983952621714)) (node (lf 9224227823600260169882) (lf 1080981565829988404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357382309134366) (lf 6936696424625011425292) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 17249067261) (lf 8560009908611962896406) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597579) (lf 3506491) (lf 140750106083388) (lf 1597579)) (node (lf 11745435815) (lf 119852807667740) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 131955757547606) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 7305586271203111387150) (lf 2056395) (lf 2056395))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 1153042461624074272) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 113260301500446) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843418129) (lf 9372081028500401651824) (lf 62127843418129) (lf 62127843418129)) (node (lf 958563) (lf 990869989656068110) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 1026915281966759980) (lf 972874282844225584) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 1026916379263402030) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248486395928) (lf 8117206980551277395980) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141303956185273) (lf 7969840197942238478356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 16912449543) (lf 1153042463637340222) (lf 1302559)) (node (lf 138551150198956) (lf 16912449590) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280612) (lf 747674510265991180) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 1153018271696814102) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3375437) (lf 140752253567068) (lf 188423)) (node (lf 12416524455) (lf 927853678659469340) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 138555109113976) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 1044919785475604494) (lf 16980517101) (lf 16980517101))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 846766895268331556) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 8043708244528061857822) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 1130524462816133142) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 720660612706992148) (lf 2023603) (lf 2023603))) (node (node (lf 963857191810515078) (lf 1080959577006932014) (lf 7969849224932702535736) (lf 963857191810515078)) (node (lf 31339772813353) (lf 139649654702126) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388745191374922) (lf 666609716973174796) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2056379) (lf 990873288056635412) (lf 2056379) (lf 2056379))) (node (node (lf 88521357582479) (lf 1080977169192976462) (lf 990900775981645894) (lf 88521357582479)) (node (lf 105015844126878) (lf 1135026961187029046) (lf 105015844126878) (lf 105015844126878)) (node (lf 15637995687) (lf 7010609501709550452748) (lf 15637995687) (lf 15637995687)) (node (lf 3227925) (lf 8117423158830949711894) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605869320014184452) (lf 3293529) (lf 1153018272367902752) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 1117010363385823260) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849485) (lf 9298185946023162839116) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 1153011674090078222) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 8925904924) (lf 6936804525309719674918) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 9372062969021915398174) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482261) (lf 1130506872374657072) (lf 16443482261) (lf 16443482261)) (node (lf 2072821) (lf 7010483405318030360596) (lf 2072821) (lf 2072821))) (node (node (lf 10805780629) (lf 138547391594548) (lf 1153042463234687032) (lf 10805780629)) (node (lf 11585104751533025091634) (lf 963872580610506804) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853197) (lf 720660612170121228) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 855768601662570518) (lf 2089087) (lf 2089087))) (node (node (lf 1297054836638023696) (lf 1117018059967332359) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 11953940559313576148996) (lf 8043708259921224646714) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016101) (lf 891789698342109196) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 828750302701617184) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 855785094605422648) (lf 548883)) (node (lf 95119098552483) (lf 94561490010140) (lf 95119098552483) (lf 95119098552483)) (node (lf 7896134315035445444742) (lf 136353133035596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 8117234003248553295886) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 3342697) (lf 8117450185926272122912) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 1116979577059967006) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405532684431) (lf 9372026971011221946454) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363505) (lf 8117423154432903200782) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403094675) (lf 963857187447488517) (lf 8117414165925346115632) (lf 10403094675)) (node (lf 1080961228892078224) (lf 9150503889449974857772) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1108004270019068102) (lf 138001460740158) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 113643491687329514818043960) (lf 792714904586289172) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143888187405) (lf 13825515598) (lf 1044938474623057980) (lf 18143888187405)) (node (lf 68723570860085) (lf 1080983764853276724) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248755873) (lf 8117288045344570212364) (lf 17248755873) (lf 17248755873)) (node (lf 17249050865) (lf 738672807629848598) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 990899680496549956) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 12482723868) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 125358956118106) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 675618015739559950) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 3375481) (lf 6936768495413189017636) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 131951999451166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540187664) (lf 828739303894351884) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974931) (lf 1153049057485979662) (lf 974931) (lf 974931))) (node (node (lf 83572884127876) (lf 1116987274514333740) (lf 1153042462697816112) (lf 83572884127876)) (node (lf 93091568025198314593337364) (lf 1135002771930923054) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384921) (lf 693635715870916620) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360888) (lf 1153024868632461332) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 34636831121423) (lf 17046757502) (lf 107758448410692) (lf 34636831121423)) (node (lf 34638576148511) (lf 1135019264605519926) (lf 34638576148511) (lf 34638576148511)) (node (lf 134705812644005) (lf 7969786150348663422988) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244301) (lf 8117396137233185439766) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3457359) (lf 6789140497428692369440) (lf 1237127)) (node (lf 15637749925) (lf 1117004865827602460) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 8855365009061525962828) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 6936696425724523053070) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124972175) (lf 3383707) (lf 882795692287361060) (lf 113810124972175)) (node (lf 105015240155303) (lf 9371873817837565493278) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352149) (lf 138001327013948) (lf 14564352149) (lf 14564352149)) (node (lf 1126035163149123762) (lf 846761402273595412) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 3825410071) (lf 8925921332) (lf 882806687403638840) (lf 3825410071)) (node (lf 66524279119913) (lf 9371873826633658515502) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020867820241050) (lf 5903633720499123699724) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14020088513050675347516) (lf 8117540251321749930004) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014032031895) (lf 1026938371710943318) (lf 140751984590928) (lf 105014032031895)) (node (lf 139650795946142) (lf 112162668904506) (lf 139650795946142) (lf 139650795946142)) (node (lf 135255904026790) (lf 846753702068322316) (lf 135255904026790) (lf 135255904026790)) (node (lf 3162391) (lf 891795195900248086) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3440987) (lf 7969822190140798730272) (lf 1187973)) (node (lf 11745452171) (lf 1117012562409111580) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 8855401038958056620110) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194287) (lf 6936768483318561112078) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 229383) (lf 846767995719483430) (lf 2214731789)) (node (lf 62125695688745) (lf 963864884029063212) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269854691476) (lf 1130506872911527992) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147479) (lf 8117288049742616723476) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942553) (lf 442375) (lf 855787289602146364) (lf 14563942553)) (node (lf 105016045559987) (lf 13825065012) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353229) (lf 846761401736724492) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 84672462438422) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521290481808) (lf 1135039056419192944) (lf 88521290481808) (lf 88521290481808)) (node (lf 15369543875) (lf 8043744288718243676218) (lf 15369543875) (lf 15369543875)) (node (lf 16712016073) (lf 972854491634925580) (lf 16712016073) (lf 16712016073)) (node (lf 3309861) (lf 87971265642528) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 101165405290552) (lf 1204357)) (node (lf 8412490009117514285188) (lf 102258474123292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 119860592590926) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 693636815516778510) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3285391) (lf 891800693458386976) (lf 11476885643)) (node (lf 95119232770189) (lf 981871586225602590) (lf 95119232770189) (lf 95119232770189)) (node (lf 130855776895118) (lf 9298185953719744233562) (lf 130855776895118) (lf 130855776895118)) (node (lf 141303419314353) (lf 8117459183229922230286) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013723795) (lf 94566925910060) (lf 8117423173124600873008) (lf 12013723795)) (node (lf 3557187603) (lf 9298122878036193493036) (lf 3557187603) (lf 3557187603)) (node (lf 1108003719927611542) (lf 693632417335984140) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956299993) (lf 828743700665794580) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 51129505521677) (lf 14630469639) (lf 891817186132803646) (lf 51129505521677)) (node (lf 33538661785629) (lf 12482723894) (lf 33538661785629) (lf 33538661785629)) (node (lf 17181671584) (lf 6493992581253686394892) (lf 17181671584) (lf 17181671584)) (node (lf 3195139) (lf 8117315072439892623382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3260741) (lf 120956614574160) (lf 303109)) (node (lf 3288670245) (lf 13825064988) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 139652607492186) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 792718206342397966) (lf 7584194605) (lf 7584194605))) (node (node (lf 918813498284261508) (lf 3473785) (lf 1153018272636338212) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 7896125284738862252062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586627) (lf 846754801915494414) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 6936651393026784149524) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 837765192095219719) (lf 7231970454783723536440) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 112161863598126) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885001) (lf 6789068428839538032652) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 855765299369590804) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52228882882575) (lf 1026932874152804428) (lf 8560262135479863541828) (lf 52228882882575)) (node (lf 34638307647519) (lf 1135020364117164086) (lf 34638307647519) (lf 34638307647519)) (node (lf 1099008067021611172) (lf 1153018271025725452) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162383) (lf 7231970436092025864214) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204807) (lf 3260753) (lf 8560027928508030550048) (lf 204807)) (node (lf 1400875) (lf 981897974504865820) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8043744298613848326220) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 7969714093854136991758) (lf 15906480301) (lf 15906480301))) (node (node (lf 113811198697611) (lf 3506559) (lf 972867685774458916) (lf 113811198697611)) (node (lf 105015105904807) (lf 9298122870339612098590) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832836805) (lf 846764697520144416) (lf 14832836805) (lf 14832836805)) (node (lf 8121131061) (lf 990876590349713428) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893717) (lf 1105972) (lf 990893079265935416) (lf 5972893717)) (node (lf 12416516248) (lf 9298140893534214635566) (lf 12416516248) (lf 12416516248)) (node (lf 1810525) (lf 7010438364923710062604) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 1153042460818767892) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 720663361889681550) (lf 1026940570734198874) (lf 127550328914000) (lf 720663361889681550)) (node (lf 13624713411) (lf 125356808634426) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 7969849200743446724620) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 8117540252421261557782) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253521) (lf 3162463) (lf 1153022670414479392) (lf 1253521)) (node (lf 26941055131685) (lf 1135032458745249820) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 9150566958536455831630) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 1153018271159943182) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 117656670355484) (lf 1153025969352065062) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 102266124582956) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 882808887701962812) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 6493992585651732906004) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194820755) (lf 119855693643830) (lf 8117459208518689669180) (lf 120407194820755)) (node (lf 103916399583387) (lf 16107044916) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909938719) (lf 84671791235084) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358953151) (lf 6789122477532624715798) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11476967587) (lf 774706000279355420) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9371909862027747311674) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 140746884366348) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 1044923084815794208) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155655) (lf 3211569) (lf 91269800640550) (lf 155655)) (node (lf 801734203301724323) (lf 927828389891653660) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 118211393167559) (lf 9372062984415078187066) (lf 118211393167559) (lf 118211393167559)) (node (lf 909421) (lf 6493920524759159963662) (lf 909421) (lf 909421))) (node (node (lf 1646761) (lf 3391845) (lf 8560136014899087638560) (lf 1646761)) (node (lf 33538393350157) (lf 94568603549726) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 9372062995410194464846) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722499121) (lf 8117396132835138928654) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10805715085) (lf 136348368306204) (lf 828759094768107568) (lf 10805715085)) (node (lf 132503030833321) (lf 125355869110316) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 990895278759051324) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 8560027921910960783380) (lf 17114783959) (lf 17114783959))) (node (node (lf 120409073868939) (lf 138547391594550) (lf 140750105477180) (lf 120409073868939)) (node (lf 9224227824150620029082) (lf 1080977167783411764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232641437727) (lf 6051252709085342334988) (lf 52232641437727) (lf 52232641437727)) (node (lf 1153061709118554302) (lf 7969714098252183502870) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1335431) (lf 3391803) (lf 990895282450038844) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 139646432870428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 139651802185806) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 6789077437138304417806) (lf 2056431) (lf 2056431))) (node (node (lf 24740957921293) (lf 3482023) (lf 972865486751203360) (lf 24740957921293)) (node (lf 130304812916909) (lf 8043618172535514284062) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523155985) (lf 9372063002007264231514) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153054011731804336) (lf 140747018469390) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1220629) (lf 927836090164428844) (lf 1153030368069730352) (lf 1220629)) (node (lf 31339638579237) (lf 11677368366) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549304248486510616) (lf 7010402336126691033100) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141303956283577) (lf 1153022669609173012) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569869) (lf 16643981317) (lf 972881979425620030) (lf 51131384569869)) (node (lf 139100906021037) (lf 15301640246) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 8560027917512914272268) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 792716003158392854) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3260743) (lf 140751985131608) (lf 1613957)) (node (lf 7046897705) (lf 16643981340) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 136355548954736) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 972862191437545486) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 3391869) (lf 8560118002699601379364) (lf 43433863667727)) (node (lf 26941189316623) (lf 9298077834343338311710) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 137999045279766) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 675621314274443284) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 963865986695086126) (lf 1153024871048380472) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 131953073193006) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608357357961290) (lf 666609716033650700) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072827) (lf 8560172037099036901396) (lf 2072827) (lf 2072827))) (node (node (lf 88521357615255) (lf 1135019265209892940) (lf 1044943972181082182) (lf 88521357615255)) (node (lf 140200551866543) (lf 1135024762163740726) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040927431) (lf 8117396131735627300876) (lf 16040927431) (lf 16040927431)) (node (lf 3326223) (lf 846759199626461206) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335897) (lf 3211609) (lf 8117360113933724549152) (lf 335897)) (node (lf 3959775243) (lf 981902372551442460) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947084) (lf 9150566957436944203852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 6125057700878335901710) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842271574581174406) (lf 94566925828124) (lf 8117360117232259432486) (lf 7600842271574581174406)) (node (lf 8781505959783715651750) (lf 9371927861033094037534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443449493) (lf 91266109538342) (lf 16443449493) (lf 16443449493)) (node (lf 16712114405) (lf 6493974571253223391252) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780631) (lf 125351036878855) (lf 1153040264211398712) (lf 10805780631)) (node (lf 136351858360472) (lf 119852807667764) (lf 136351858360472) (lf 136351858360472)) (node (lf 1810651) (lf 675616916227932172) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345000124) (lf 792718206879268886) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 1080989263820882020) (lf 140752253075548) (lf 1318945)) (node (lf 1613893) (lf 7896125300132025040954) (lf 1613893) (lf 1613893)) (node (lf 13282196222757233557544) (lf 882782499087351820) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3244321) (lf 140747555454998) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3326257) (lf 96767358779440) (lf 286731)) (node (lf 88253503491431971867082756) (lf 1116979577059786780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165251) (lf 119860458373196) (lf 13893165251) (lf 13893165251)) (node (lf 892971) (lf 7231790287708884205582) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 3228009) (lf 8560145022098342395936) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 10603626526) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364581849158054887438) (lf 9150566962934502342742) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 8117414147233648443406) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 10604290078) (lf 7305757426680649449520) (lf 1204243)) (node (lf 8855234388183685070992) (lf 139649520484396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038389123694614) (lf 140750105632828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466164312) (lf 6936768486617095995412) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 981886983952621706) (lf 1080966172666970119) (lf 990895278423507004) (lf 981886983952621706)) (node (lf 1548349) (lf 1117010363385823284) (lf 1548349) (lf 1548349)) (node (lf 17248788697) (lf 7010483400919983849484) (lf 17248788697) (lf 17248788697)) (node (lf 17249067257) (lf 1153009475603660822) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1335443) (lf 3522875) (lf 990896381961666622) (lf 1335443)) (node (lf 11745419427) (lf 125351036895260) (lf 11745419427) (lf 11745419427)) (node (lf 14564270279) (lf 136353804124246) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 675618014800035854) (lf 2056363) (lf 2056363))) (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 1044923081460269088) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540220488) (lf 9372081032898448162936) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 958547) (lf 1153042460416114702) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 1026915279751708679) (lf 1153040263674527792) (lf 10182728842672787832836)) (node (lf 33538661720085) (lf 11677384750) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777879) (lf 639588119208902668) (lf 1777879) (lf 1777879)) (node (lf 141303956054201) (lf 8117414150532183326740) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18144022421519) (lf 17046683653) (lf 140750239809598) (lf 18144022421519)) (node (lf 16912982188) (lf 17046683702) (lf 16912982188) (lf 16912982188)) (node (lf 107598678076771388835266596) (lf 6789194529629104635916) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293449) (lf 6936804516513626652694) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3457357) (lf 127553684439134) (lf 319495)) (node (lf 15637749927) (lf 963882476215304220) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 139654620758136) (lf 14698504387) (lf 14698504387)) (node (lf 16175177933) (lf 140747824283662) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370723245044590043142) (lf 3506557) (lf 846766896207855652) (lf 81605370723245044590043142)) (node (lf 97318524510375) (lf 8855364983772758523934) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698569923) (lf 137998776385558) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 747682210471264276) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 1116988374025961518) (lf 8117423177522647384120) (lf 1253401)) (node (lf 66524279136309) (lf 7896134300734210031662) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844703002698) (lf 8559955859918876213260) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072701) (lf 81370169344020) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282391) (lf 1117005966212005966) (lf 140750776680518) (lf 105014166282391)) (node (lf 139650796044462) (lf 1144034160575987766) (lf 139650796044462) (lf 139650796044462)) (node (lf 16040648871) (lf 846753701128798220) (lf 16040648871) (lf 16040648871)) (node (lf 3277077) (lf 855766398881218582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187975) (lf 3342681) (lf 6936804522011184791584) (lf 1187975)) (node (lf 11611234443) (lf 1135024762163740700) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 9298239989218691383372) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974511) (lf 6936723447322287325198) (lf 1974511) (lf 1974511))) (node (node (lf 2214731791) (lf 9060122652) (lf 7010591501604692099110) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 9372080983420424912926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443285653) (lf 96763667791920) (lf 16443285653) (lf 16443285653)) (node (lf 2007269) (lf 7305631310497920057364) (lf 2007269) (lf 2007269))) (node (node (lf 12416393365) (lf 102258474139655) (lf 140749837156408) (lf 12416393365)) (node (lf 11585104751533025091626) (lf 981886979388424244) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16980353243) (lf 747682209934393356) (lf 16980353243) (lf 16980353243)) (node (lf 69826438225983) (lf 84672462323734) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1297054836503805968) (lf 1135032459349426276) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 11953940561512800755716) (lf 9150512904345811009594) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241449) (lf 990868890010124300) (lf 15638241449) (lf 15638241449)) (node (lf 3195173) (lf 846764701211131936) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 101165405175864) (lf 548899)) (node (lf 125905692565667) (lf 11543085084) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 138552156323916) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 666610816484802574) (lf 811083) (lf 811083))) (node (node (lf 10403045515) (lf 3359083) (lf 8560172043696106668064) (lf 10403045515)) (node (lf 103915728511147) (lf 10603642910) (lf 103915728511147) (lf 103915728511147)) (node (lf 130855776895174) (lf 9298276023513268551766) (lf 130855776895174) (lf 130855776895174)) (node (lf 141303419347177) (lf 855762000834707470) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 1080950779503951879) (lf 846773493277622320) (lf 12013707411)) (node (lf 1466419) (lf 9298077842039919706156) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 138003205570648) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543862660726840) (lf 1153018271562596372) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 33537319477269) (lf 14362386518) (lf 140750105591868) (lf 33537319477269)) (node (lf 33539064438813) (lf 1117012562409111604) (lf 33539064438813) (lf 33539064438813)) (node (lf 17181671640) (lf 720652912501719052) (lf 17181671640) (lf 17181671640)) (node (lf 17249018097) (lf 8117306065240637866006) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1089541) (lf 3178821) (lf 140750642954308) (lf 1089541)) (node (lf 3288670247) (lf 981886979388424220) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 131956025983066) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 8559964868217642598414) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552835723) (lf 3408249) (lf 7231916400593078714404) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 136350046027806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226405969936) (lf 846753702403866636) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974899) (lf 693636815919431700) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 1135001673023848492) (lf 140749300285488) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 1144009971319881774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777865) (lf 5903624713299868942348) (lf 1777865) (lf 1777865)) (node (lf 9445854497302812229816) (lf 855765298430066708) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52229017165839) (lf 927853682350473292) (lf 1044942872669454404) (lf 52229017165839)) (node (lf 69823216705591) (lf 963883575726948406) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 8117360102938608271372) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260685) (lf 828744801116946454) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3178833) (lf 6936714450018637217824) (lf 1368199)) (node (lf 12416589993) (lf 1135019264605519900) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921925) (lf 9150512914241415659596) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 7010483402019495477262) (lf 15906676909) (lf 15906676909))) (node (node (lf 113811198713999) (lf 3408255) (lf 8560172045895129923620) (lf 113811198713999)) (node (lf 97318524477583) (lf 8043744273325080887326) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832787653) (lf 138001461231678) (lf 14832787653) (lf 14832787653)) (node (lf 2007157) (lf 855768601528352788) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 425989) (lf 1153029269094957112) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 8043744282121173909550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020867820175514) (lf 6051207673089068548108) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14020088513050675216444) (lf 972858889681436692) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 105014032031887) (lf 1080981567239487574) (lf 120952588042320) (lf 105014032031887)) (node (lf 1597507) (lf 113262180548666) (lf 1597507) (lf 1597507)) (node (lf 130857454583974) (lf 8560136003903971360780) (lf 130857454583974) (lf 130857454583974)) (node (lf 3211543) (lf 990874387568263190) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3473755) (lf 8117396142730743578656) (lf 1253509)) (node (lf 12550758563) (lf 1135026961187029020) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472097464516) (lf 9150548944137946316878) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2089199) (lf 792711605111881742) (lf 2089199) (lf 2089199))) (node (node (lf 3288473613) (lf 1105948) (lf 8560136018197622521894) (lf 3288473613)) (node (lf 62125695688721) (lf 981879282806980652) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098997070428668052) (lf 990893079735795768) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121147447) (lf 720657310548230164) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139161) (lf 112159112134710) (lf 1153025970828460092) (lf 14564139161)) (node (lf 105016045559963) (lf 14362001460) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980353229) (lf 855768600991481868) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544365527102) (lf 1044919786012475414) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1335331) (lf 1144046255204073479) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 8412679170193105797178) (lf 15369576645) (lf 15369576645)) (node (lf 16712016041) (lf 990868890144440332) (lf 16712016041) (lf 16712016041)) (node (lf 3162407) (lf 972865490777735200) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 140749837647928) (lf 1335429)) (node (lf 1026913085091496068) (lf 426012) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028807) (lf 125358150811726) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 5903633721598635327502) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3375473) (lf 8560181050895361425440) (lf 13624369291)) (node (lf 103915460059277) (lf 1116979577059983390) (lf 103915460059277) (lf 103915460059277)) (node (lf 130855776862350) (lf 9371972930014716657754) (lf 130855776862350) (lf 130855776862350)) (node (lf 1153054011731837160) (lf 891790797853736974) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 11543814188) (lf 855780692532379696) (lf 14161207443)) (node (lf 3959873587) (lf 8855419034664868462636) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 5903597691702104670220) (lf 1777753) (lf 1777753)) (node (lf 141303956299961) (lf 7969822183543728963604) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 51131384602653) (lf 15301910628) (lf 990896377800818750) (lf 51131384602653)) (node (lf 68723570810925) (lf 13690830902) (lf 68723570810925) (lf 68723570810925)) (node (lf 17181638816) (lf 6789140486433576091660) (lf 17181638816) (lf 17181638816)) (node (lf 3260675) (lf 747680007824130070) (lf 3260675) (lf 3260675)))) (node (node (node (lf 565253) (lf 3293509) (lf 10335535184) (lf 565253)) (node (lf 3825541157) (lf 14362001436) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 131956697071716) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 828747003361427470) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891447050372) (lf 3539321) (lf 7010591500505180471332) (lf 918828891447050372)) (node (lf 1433647) (lf 8043699237328807100446) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 1130506870092955662) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 7010438369321756573716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546404981246148614) (lf 11677319173) (lf 846777890384609336) (lf 84023517546404981246148614)) (node (lf 34638307680279) (lf 113261375242286) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711884953) (lf 6936642381429482881036) (lf 16711884953) (lf 16711884953)) (node (lf 1024123) (lf 8560145015501272629268) (lf 1024123) (lf 1024123))) (node (node (lf 52231030431767) (lf 1026932871938015239) (lf 990899676470018116) (lf 52231030431767)) (node (lf 69823216672815) (lf 981902372551442486) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062977070777794724) (lf 6936804511016068513804) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3211535) (lf 7305757412386998288406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335879) (lf 3342673) (lf 747685505382268960) (lf 335879)) (node (lf 3154485291) (lf 1080977167783411740) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140365) (lf 8855401037858544992332) (lf 51132727140365) (lf 51132727140365)) (node (lf 9298240007367613317292) (lf 8117288046444081840142) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113811198828687) (lf 3539327) (lf 8560280132286187012132) (lf 113811198828687)) (node (lf 96218744414351) (lf 9371909846634584522782) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482329) (lf 1130506871300915232) (lf 16443482329) (lf 16443482329)) (node (lf 8389566565) (lf 84672328220692) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825475609) (lf 112159112134708) (lf 101161378644024) (lf 3825475609)) (node (lf 16644513960) (lf 9298276001523035996206) (lf 16644513960) (lf 16644513960)) (node (lf 68725718605901) (lf 7305586270103599759372) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653501) (lf 1044916484390502420) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771900802187414) (lf 1080983766262743130) (lf 17180639312) (lf 855771900802187414)) (node (lf 13624729795) (lf 131953878499386) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 8117423153333391573004) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 972859989193064470) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384593) (lf 3211615) (lf 7010609512704666730528) (lf 1384593)) (node (lf 33538124898341) (lf 1135039055815114780) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472097415308) (lf 9298140911126400680014) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718383) (lf 6936804512115580141582) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 119855693643804) (lf 6936804530807277813808) (lf 5436219409)) (node (lf 97318524526737) (lf 112161729380396) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775721043) (lf 891816086956720188) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114800375) (lf 6789140490831622602772) (lf 17114800375) (lf 17114800375))) (node (node (lf 102815008776331) (lf 125353251864630) (lf 891816086621175868) (lf 102815008776331)) (node (lf 105015911276715) (lf 16643981364) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451407) (lf 972862191303327756) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358887615) (lf 6936696430122569564182) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013838499) (lf 86864908501020) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 9371927876426256826426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 1153049057351761932) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375405) (lf 140748227035168) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p34878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cf61db8baca677180434f53398a7e1cda3f7c7ef0f5127ce2f889f2a66f10743d6526d80da49b44355333a6661eaa99ac869266722cc42d47ad80da1eb444e886b0a5927ce313869e8fe322cc3f849f193e227cc044487982ee02220c7c6f90af612ec2a48879110620b446e836f0c2a1de20c6c18f00520632998c5330a314cbe2bf8c78a65b09841cc836ea6570c04994c67505d520be1b7882f0a9d13ee26483e1082913ce27986c509f51e0e3a4867f0f0520be417883510f54c6e3a283b725cd4a8637e931aa4f31d2c2b79278a4f71d1c93d48639176218a8f6c4c323d9225e30e868b2542225a91cc7450ac248e2993c835105d4a1630e928510554a063a283b725014c963a2831f076a0daa991c4130ba5234e46988250ee71d043b986b706d54c8691288c4a63f0bc4173531d820a038a98dc13906914abe97292aea6331b1c19084f107e200d295ec25706cd47ce22084768adb10d40444559888a130c2b68558a3e31d348f8838b23e60c8419192bca62f1fa498ad26d00d947c63a6863104ee09e48f8531390da208e4408822a62312ec286530f8a5e4bca986c74d078e1e1a985c64f0d3d21c63318870a613198c3b8489991321872983c6710f014c1633a82e6a6071c1c3c052b98e9a1b4c19083232572156a980c4cf0069231e3a685550da60e323d0c7a1118d4a0e252868e8f4b158c3a188d311ae1e943d088c510e64a0c3068758a5ff194423d529d8e8610f4322929ca5fb1e944628754a5f709cc31952f98e9a09cc1e3867f0f121b341c652f781be127297ac3f908ed21c63a192e510e24aba96bd2d710c54bce2608518a5e31b1c36984f4a5df1d3413983c70cfe0e14366878890e321c43b887a50d5623143a952ed91aa21c2957c7430a96152430992ae8eef1d043bb52178e9a485a975c67324b14ba609c8fcea5cf1bec3ba52e58e7e234c46b87a50f422314439854b0a9218343578752a5c7046c0c552e18236053296fc6ed09e94b7626284c700690c463a683c90f110c36188807f0619146e3a6818306c1145e28d86cb0a2d4b6e33587410df60efc3b952d98ce618ca96bc8bb11b14b56226844900694b4e33c84130e12176a968c441253d1e0e1e38782a59f093c12485bca59b1e9444b861ca597187446288d5112d1e8e3d18878a59314ec04452c78ac64b0a962c6450abe4b0e2bf874125821d4c46287a510e2234c90952c18afe10fc33487410d561abc3b892210a8d4afe4648872a57b114495c52bb813e061495cc44f00694ade2238443006948869108872a56b00c40c543e3813e0f8c0918034a5670e9c32d82b4a5630b5418952af8d6a1dc2956c6f90b0a1dc2955c8cd109f229c42752a98aea19643b452a78c7a129421d80ab08cd4a9646388c911414a8e8fb889ea543235444f529f8cba496294ec8d70f4221cc46987a5118a157c3a986af0a8d4a6e33192998e821dca94bc623252b1bbc2de52938dd6194c2de5291a1223d040ca8de4a51f037c13983c505d54a3613982eaa517195c92c5289a4e2234a943c10906254a164538898a437486c3bc52838e86158c2a386af0ead4a0618f836aa4ff183c30d868f0586124293ec263063e0dca3b8c7410ee149ee2b992798dda1d8a93ac54708ce49d4438527791a649d646a884ca4e721c4938c8d5118949be02b867b04612086020926302690d661ac806d104249b644e87aca4d7011412481fb043d49a602b824b05aa08c205dc041054a02ea933c7cb11861f92932c4c90aa9498e08c81170da9498636686d30a2941869309061048e41aa930c243048a41ea92fc5cf0c6549760fd821ca12f01641ef84410829424e849909708424292849c429084a424a92dc42d08ed49663a6826d0c65495e0bb843724a5495633c84410c654936134924c8003004400083eaa4a7015c1268088a4a304540b78134a49f05cc0fa524d8cf60ba2925c05908620222924c1230986062a923c74d07a149163a487050da9490e08a8134a48348f405e865d056948fe08381f4a47b010405d47ef91861fba421c8c1108548ee39f8825105a1e943d188c510f215242a586af0c1a1d6a91cc3710d7a153291bc7470ca61bac3b252358e821bec1e08778a46748c43ad88c50f4a2094454836b0c321afa918c6090c1e1afc1b5922f915a22ec414522d8ace14e42cd522b8986159c907c74b241d48a634084a0a44f05f40c08034a44b235441252238e820c7c37d8373241a1dca910c7a111ad47be8f7855aa43f0eb48bb52078c92481a90ec741077219ac1318777243748341b745af8b421b8c32185aea433077c16c81dca42f0e1c1c486c70c4a1daa90ac7d911661f02909c7410cd210fc3b886b50a8d48463a083bb072e09841b741c38272070a907c44b0aa547f63a591fca4130fe42e152038dc2191c1cf8754904f1d0490487a5118a480c41387a111ae1dd43bb86ab0c0e1d52901c36d0d62480a906c8d72417232441352098e822094469836d0d6e1dd2903c0ab0525481618d836a8b5f08342d7520386de183c3aa52018e8221c443987a50f42231446b87530c0e1dc28ffc7bd1182215a8fec44b06c313242ad435f86c2020c1af51fb8db219143aa51f9863e0dc28fbc8d511a547d6376876aa3e71564369838aa3e315648f7c4cf09a200d28f6c56f0aa547ae03e80830629) (ReplayFast.packedGroup 6 0x5b441051ef8e9647ba847c0412481182e305923091ab15fc90948c9876e488a288c6cb0a21230e3a59398918306649d148bb8e9a4dca45cc19725f922ce3a29204916301349a648af8e82423a454c7452659229e0b4835c914b0ecc93e489d8e824b9a44dc25306b92246048924886df1d141b745ab8b4216aa096c03b0259084601e8210842700f4109420f807a083a1f5c03f07d50fb601f83ec816300e405840ad807202b2057c039015d02ce01c80b2827f013409f413d809a04f209dc04d027504c601d81308193012c06440cd80960332065c04b0195033e02580ce8453013c114422b809e08aa113c04f044d04ce01d813287df00fc1f7412f807604ba447c74523f1100602884008807014420143ff80a20ffa202c05108091dd63a08774910f232444347af91aa1eba430c8d510c1006644e8018907b227441e47fb913a1fea3f9c89d0fe51ede44e87b691072274448480b913a202a3e1c89d0f85217644e885c908f2274423483b9166223a41ac8b310751fe645987f88fb322cc3ec47cd91661f3240dc83510351f8641a87e090a3220c42847df91061f7a3eec8830fb922664538898912b229c4524889917622e240ac8bb1029210645d8888906720cc420489390662252437c83310dd217e419885e909720cc42548819102224a418c88110612036440880c8ffb22043fe47f591021fd23cec8c30f3920e646188388f3723043cd487d918221f23fbc8c10fed1afe45886be8f6322bc35f47af91521afa30ec89b0c3901b63d8806c8f531ebc03647a78f5201b23cfc7a700d900663cf80188f3b1e7400c521b877219ac3a0826324354f162c183bb06da1af43a0836f0c361adc30a87792787235c439c8c910e6153a1b5c74506d50dce3a2837286db1d141b643718e8a0dc23a9c73f0ea51d6e39f875a8eb31cfc3ac51fb8e7e47ea3bcc7410ef1152e3a1854a8a9f1d0c2a745478e86151a2a4c7430a9115363a1854c8b5b16842d653b580a64ed29d6c65127594d2e02a934aa63b014c98e52718c9e49c29c1c64f270513ee02c84faa65709a499553078e924c1a986c67f26194c0e3a49302a783092493740bb821202ea8fac74723e94ace13692b2a51f1a0494752e180aa4b82954c74725514ab633492ac86c31d2c1b052658e96499292ec24924b949460219250a487010c921423180ae08c220ac05908291e163a487848f0f1d243c347818e921e023c4c7490f110876022821c8aaf1d2c2ab45558e9615521c6c74d0719156e3a5855a8aa71d2c2a951ed8e9647b23b3c7470ecd02fe02080be817b010405e4135808604d2072c05301c903a602980e8828f01540a3414980aa05220a6c0550299052e02a814a81cf014c07340e180a60382071c05301c5030602080c0828b01540a2421b808a086a111c0450445087e022821e8443011411043fb808e0fea1c2c74d07090e1e3a6838687131d341c4438b8e9a0e2a901c73f24051dae3a3876a8ed31d1c3b447658e8e1d923b1c7470ec515663a58558804f011401353698c964da29bbc65126ed36a614382831b511e6e3cd8018a77f038404c93bd813618ca9ddcc4916960bcc58644cd84f209dc36a84cb8996133401a53b9a1ca43fc19e8fa4a76f00c40148452a76b026c07153b380a6015c1744c798b1231e29d8c6e70bf21cca9d7c643041a0a3a99cc6e926714eb61849270a7573a6416390fca7531c0c28c86c50e6d4e9e38186e90a621cda9b1c4c109ed1cf637493628e771cec360873ca74b377c79d81952115028622680db01414e8e0ca8d80a74315042cf539f8dd2135c36a539d8ce64e6e220849ca7331ba426186d4a72f4e5c0cc819d1a994e5e7ac81951bed4e5682d8ef7065a41e2013c073004e087a9c9cd8f1dda068c84553919e9e385c2438f4aa71f008c012818aa67719cc99d48258e7e20929c6d1f71109234e39f88d2a70b010c02393848a231b142888736a717168444288110b5a0ccc2ee834b0e694e2636f863f0eab1cfc3aa538784da0ada9bed37d1da9200e4538802a70b14e427953838082011c23f53818ce6127a3abc73f0ead48161319204a6ff17c4380936ca4e319cc352508f897615ec2a448d38eaa49c44694855914e215279fc57b0ee1378e79f8de3032a423a9becfef25fb06546ba4825a5fa20929bdc47d13254de63a2826307660daa445c333102f222c4538816a6ef0104022830104d20ada9bac62b0d4922b645d84b9115948be91786bea69f4d3c036537385a60b641c653718ce61a7a9b7c0430082011c6a785a91a854db633785d4a6d714cc39953698dce17e42dd53678a6214529b2c8a711154d8e29c84f6a6c31d243a682d907a54d7e551935d87822e723d5c8b30f5601b23f5c85f03d620cc3f55333896a4ccc03647ef80da1fbc107535b911222ec46547bd8f7a23043f181eca6b305a4044535790ca1f5646087d49157232445586bea6ab4d5457e839515e54d561cc839f16d14d4e03687ab1166202417d5341a6821f629a8c8670f97230c3e5534f8f661ea23e2c80d11021f129a6c1110279491e3a49246a69705ac0a2481f9176207a9a4c6e3268f22ec456c8ad0d7d4d1619988139192204a434c8b310d14d0e46087bca68322cc3f3532fa6824cbc64853418af6161463f533da67a2f8a3d9c8c30f654cfe0ba810b0111)) (q (ReplayFast.packedGroup 6 0x1a04aac4015802a003424380cb07fe1f1e42587c6aafb09c4117957b8cf60b9aabcc02f039a515aa47c111026111fea47860488f311fc3118478aaef11d423686328fd703f43f584b0aaeb0c8413b838a8fa3208c3e855738cae16f2ab8c169049a0d8aab7c03901f21e7aab6c0f50072013408887a70f96559aa98c25b02ee54c2ab5c6250c6211eaab4c173020615b2ab3c195025d55963968366aa9710d4327954aaac71954327954eaa930f641f5449f80fa02f224cc499093d254e028804d1fa924f633b87889277254c49e83b712751fb6aa487eca98f020ca6340138276004c11355618cfa4e6aaafc6c10d9613d2aaec67f07961e1aaadc61f0c5211eaaacc65d2941555e0b9889aa3d31a248f4555582364d2aaa9c6230c620ad2aa8c23f007a01340aa9314aa9f096c21b87310c09553626984e30da9552e2d883faaa931fdc114554782421b52aa2c111025d550e09794dd116155060ff821eaa7f095401792632a7b16d410f553b849208c2a9cc5b70c0954de034806500d6083c3fa87d10f7254d6096800d015954b60348065001e004ca9655338a260522a98c73106c554be2998148aa5b02b4a64d4c9025d54ae04880bcaa531054a93c7090a31549604e818aaa4701a40358213026654863fa87d0aa3f023406580af0f7f1ecc3df551d811a0332a8dc08f0202038a3b9d1f7244a1dcaa8cc7452a2e226441588db0ee5545e35986bb2a2b4a64a89d20d06d55446225855a8adb011c2b6550f884e03f4999550d89921462a85c8890e2151162bd9444aa134d6c2d5550781e203bc83244b381fa03cc72844af895e01942595505810a021c1b254ff80fe53faa81c4cb0a31540636686d30a3153fe03e8364a9fb222446c54fb83f2083aa7cc397143d53dea7b83910726285aa7bcafd073a28d2a7ac2d9020a0c2aa79c02d247953c61cf8a1ea9df0e8450b5449871651241c354ed8c8e1d62a75c26d29ce1d92a74c26d0711539e363838aa9cb4a243ac54e3820e0302a70c1670295537e08180e6a9bb1f2c3eb54db8cf218caa6cc0910315535e04b818aa9ab040406054d38cd61de2a68c38d06460532a67c32d1b1553361209314a9971b643ab54c98f6e1f3aa63c07d0625531621e8468a987237444e47658cb60e9c3b254c18c8a1d62a5fc11b028d52f618c8344a97704e41a254978de6525aa5cc54b0f46237444e8ba8a64719e43849322a96f10dc30254b5841a1b8c2d6489d87822272a59c319268d52c630d8372a95f0f0c3ba54ad878652a2a55c395116552a63358776a94f1b9439b54a584d20ae2a51c26905d552861348632a93f0834199549d8cfe0f1c3c4549b86f61b52a4cd2d50c65525e3a992890ee952561cd923a899b13341c554938e121b52a48c441286b19e4a1a547b918a10f4a3d54898dc2191ca44548f8e02176aa08c6e128214fc632293f0a91b1b8490092aea91705940a25489873e1d6aa43c3b5180552169728774a4eb19b493a548384f20e22a40c3a10dc21d5aa3fc6090ea551f63d788c4a8f74bb42a55317a62e07a2a3cc7ab0f8151de93993a2a8eb18c415c547382721bf49885471863e0db291dd23b06d951be0b5814aa8db17742de546b840a00d2a34c6110ee1519e27a84f30dde0feaa32c4c32715518e26084f4a8c349cc2a5545f82e60d92a2ec3f109e1516e1bb818c9fbf1c1c3c44ea99fbe06bc7545459855a18caa2bc1670289515632b85c2a8a70c6c1b8545184c20dbaa27c6810c6551361bb83d0a89709b41c2544984e60f52a23c7a311ba1dd2a22c6f30db24b5aa21c8d70f421d4aa20c63f0dbe1d4aa1fc09901d150f613b943b84f24b72a1cc093247950de0b98088a71711149c554358826125a9e9c5ed27a549e68f6862324f150ce38286770f014b5e90085470c1a184c3a992890ee1143696b850ca8631d4c3038770a85f47dc2a386130ee1142e39985d30a3e0ff4285542d80560c92a15c5dd07fa174aa14c51f0e1d509e26184f0a84b4a243aa54238cf6174aa10c1ff0435507e1ed8414a83b1d54990836ca83719dc38285db0ba6093c3025419898213c2a0bc3fb09e150561278230a8274afc2a3541187421d6aa07c3eb106601b2a06c6530dd61d8aa05c6db0b55502613982ee8f631e8c3d853e98ca64fa2a03c09701c150163d088b6a80715c42cb540182364ffe0b48144a7fb15cc27a480d901a1ea29fdc16f02694fe61398384a7ef4fc42a55239841a48e29fac09701d14f4e32a93d2a7e7498c09a5241a48247a29f8d2730eb54fbe1fc84f0a7db04fc9f5c7d50f3d4fa637585baa7cf15c49f2c3f9098214bc37784f0a5eb110432a857125e94f8e32a92f4a63b025c98e53e1812e038a9efc6230ec54f762208496a7b7130c2a953d98cfe4c0a9ebc6450ea54f5632a86ef27a70fe42dd53d1a4e61d5a9e7c65324f54f3636c93cb8c8a157c9d192730ea54f26225856b0aa54f1e990836ea77f19642bb8762a74712ec2af9399887a151a9c5c5690aa54dce73281b11c714d3621f8546a65b046c0a253198f52203417e52fd8992154a973c63f0eb549fe33e8780a4fb0414073527584be226224cc629093149068b7870d23c948e6371938aa4670c8c98c482f8e8a20ba918c66d24fd488e3a19274a4271cfc919520580a64efa8fcc43d2471063e3a2818e9043) (q (ReplayFast.packedGroup 6 0xd341b190fead4f1f2c3f281ecad47023cb5156a5884211740ca8a510fd615e452756a3820202f21ebd69320c60f5cb50c0fd22210f5eb50852f2d26418cb4c969d07ae07aab50d69320c614ecb5043d7ad26418c29d83d72d43066480592431e1d0f5e1eb9110ad13095492543d78fca1f2c3f193430a5e5a4c83196992d3a14dc29d83d7221a1394787812f021e0034088900b2cde3e9473a81d3028d0f5e3f4885d0fca20e4210845b0fd60facb44848107ae10548875699835a06ccb4c568f8f6620e4b47569f8962216c42b883526860fac00880caad3b5a4c831852f0a7605640a98f0f1f4a5a6e0898148ad333e94b33900aad2f130c2aa56958cfa1e1ab49c59522355a4612d8366ad1f11840ce83eb002202bab46c091211d5a2e00e802501110c960ff8324ad13106c24284b08fa31f44099568788c202bab42c3dd07f55a0e00680aead0304d43749262acff01441ec940eacfb47ac13494c6842301ac142952d04221fc43f987b50f9e02b4006812eac2f06ccb0b567b87b659e620a96778cf21752b3ac093012a18cab39c03b03de1f943f387cb0f56001c09753138a5a4c4c1ad56718b6e0feab37c489036e032ab06c2492c1958fe01d963e94fb00ec0ae84272c7d28e651c8a23072a29f2b36c1d7280d59ae2b996698dda1d9ab33c16b297d281e5038a0b0afe284ab32c1012479598e02081070111211641c8844acc319f43c4565f879608c2b2ec6d90ea9596e24984950c65596620b8081106e552422a80bc852b141c09e428d851a183c14a5539886a54e2411c5b524d50d5e3d4882306ad595e0ae812f26a21492b2ac02b01c1594e11a81f90425594626085310dd213da169c09905a60392b27c1992c9b07ac933812eac9700fc2119314917322e469a5649856a0aec08480bcac8f0f140c5564580a601bc1778312a6bf4d7c5f28baf076a2aea9afd35f076e0eec54b564382a25906088813aac7f4c54b1ec7cf025d58ee080808f01c158e60228041057558de1e587888fdf07e43f75635ac6a1e9aa9ac7ab0f4e1ed43e59534ac6b1f2c0995633820a0b641895631804601bc05e562f811e0392b16c7db0279562631b9588ac57059c0e781f4ac53055c2829627827a4d5c292561d82ca5872b12d3430191588e1a78a28ac43196c93d5619805202f2b0bc1530279035606a849c91df095415b48ed91da23bc04448eb91d223ac044560f91ae561e905836c8d43203417c425384a6087a18ec3010d4104a6094831d066949b612d835c9cdb0ec43c44cc38dd61daa4f6c6630de64a62441c04d110638e24b5d26d0a49259e30f862505d5220e6618051009e3a8473985cd0ba2259c44187330e6a144cac348839986013c73980511d4217444b39583110654cc755488392d6169c0278e732ae23a2c66180511d4217444b395830b9a3ad4030805f0e1a179c441886b2c2e58640a4496b809e39ccab88e8b1986014475085d112ce560c2e68eb524d639b44f68eab0e1a25acb07832d026a386a74dc203064927b60278e731986014475085d112ce560ca99496780a23a840278e730b9a3ad42e88cc30d8e1ba4377957124d63a2c73689ed1d5655342738e9b12ce386ab0fc6570b7527b637786e913da1c3474d896b09de0cb470d553382d654cab0ec1130269586e2b39264ac330174030816b0a5a3aaab0bc0511d42017403084fd0a2614a475549ed8e1a16a44f64967865a16a44b3561588961272b09c7e703d9584608981650291583e0b281691c360cb4745560d83f6086ab05c6ed277d5826084923c965b1b8436f8b2cac0f087c93582550ba9581619082770709580e2ed94150ba558062e182550b7557fe32e82baabfb05c4921559d8db65672afdcdd5219e0a1488b55f98e3e1c9c36a55f78206501aafac05500a60792af8c183257257c2af9d5ef071557c60c195ef07194ae636992b8abdf18c413b827923dd55960b99564abdb1bec94c5595ab2a22d2af5c6e50ec957a633785f10d3d579e27b847109e957962a795e38f46237495653f1a746157c9f846a9a84a1dc2353c6a90c3e1a9aaf0c167028d577e939854cabbb1d4c939934cabb719f418855d986321bf43d755b7ab6e1a2aaebd4050e25575646688950d15574e03e8144a573156c22892b8aba3132428a55cf88261c2428a4f3f8df23cfaae6c6570571572e2ef870eab930ca42d655c78aee47d2ae2c3e70b55570e99388df253157062228360a4131bbc90455bf81ee0be405688078f66201aaded59b0e1d56ee94c861506d556e638895b79112228a981c671260556d696687feab6753f494c55b183e6167aad7c3190f5d56b621a83faab5717b439c55a984c20daaad3c78d24f5562633186f30bbe562494c543b8da655d4a1d838aab4b111422783fa83870f040e15599ab32236aad1c4c303061552594c6392b46158c2b295a50eaa1b8459455a58aca158c1d08b299656519459455a3a9022c9a450c6cd0715221e44388a0aa17542c46c55a18bbe16b4acfd59b0e2156762ef85aaab37221c45b5599912a1a32acbc6cb0e7156568fb8770ab271b841ca8754ab23060c2ac558fa5461dc2ac6c44b27b5562e1fc84f8ab134a8c34554db865a083a84bc415212e536aac3c1690e521c8cac2c1492b07047c08e86d4ab03023c080923d017a546c070957f8882) (ReplayFast.packedGroup 6 0x16de1ed8059008e105c66596bf1f82109c2148fc31f9259c42db82550b92553426e81ff2d6a556cab5821d256e197431956bf9f820f6c02c8047082e332c21384291f863f24b3885b704aa1724b5a954d03fe087405b8034aa7707eca9d56ab8ce611043278632a3df47bc0c28034ad43191421e855f08c55a4e0829204a8fb10ec2314c938dca4efa640d411063251f263dc6c50d961cda288c5170e06144428a4ad598f62b7c56a857915cd31ee6408c7b0b02324a640c5870afa3202b48c16d03e90bb6326927a85cb0bb431582e49987194c66156598c4a1daab25c8d7241651c20e1c1c30fc2237c91a510fa21e11daaa3c5892a8d559637483db0daa0c8401a4a338df628caaa4c10327c1551e44e81c30fbe2372aa2c39306d954fe08394fb812248f29dccde103463cf2904c6392b25446636c86a8a223098c464510f8cba48f423c510d8d96154a87fc1512a89439698a886b0a5539d633c849c99db1b0427b4017ad96005cb64484b8246551a00bd6c1002d1f5e22f81a3093f023424f47238caa482224fc0ed015d005e888801702a205540ab8f0f21fe444c676872306bd005e00b884b1e1d0fbe24296aa802f00ec0268017093e043c88683ef21ca4c543eb84290f96446412a825b221d0fbe1f7906319da03e40798db11cea5b1c805510fa1fe42d41968130a21b1f6c872c8b1035a0fbc83180170e53020c03f81f487df013424f810f02a6402c0918121022a3c3c01d911101fa1ca498a87db07dd29f6240841490df10bc04447298852106c88c910f19da1084213910d2226138c2e486d48e471c8c3949262802f005c425c1152015005eb628016907b1c3429647f388aa12c23e9c84b00d90f5e0b9835c814f06b40fa40179f4a005c88c83d7222610ac0538f0f093e4444b60804d007633b4292896b10ca03e407987d51b6222c473a81ad2b01029eb498f0e802f3c3c01294fb002e05640ae9063057a444a00bd6c92a7e029c787849f021e007409787c90f9e1fdc41e87f310de11543e9910d0846592caa483eb221e005c92585cd21ca08acb6a816702e64ee2437cf0f014e54fca7d96190fe7127c08787f28fa7043c09787d310de54fc24f8025222229f421380eb01fa14942b6906302ce5b0a3f9c0eb0fe553ee6d896d1014e043c787953f093e5b243f9ca7d22211c860bb969087df585c88b42bd886e5b32053c3ef216a3c3cb628fa5014e418c1eb91132d420af40a8804d0076127c08793150f9e21ac098832d21fe14b41ecc70b06bd029e78783d92d8a3e941f790b50e4236c40d19115014e5a2c3f9859122251fce88880eb02a2013401d849f021e109c98a87cf02620cb487f95652235029e78783ef07b25b147d287211b62054402690b50076127c087817502e6444c87f832d02621f3c3f980a7041e53ec00b90e52cb217348875659883a5b3a053c49f014e4c5415ec42722210ace159862505791c860a890b5093e043c0148025005e598c083923d02e6423c13d90ff04d20cb409887cf0fe653ecb5f43d9ad9610dc889815d086a4434218910f07b2444420b8081021e00a4283872110861f54b5582950902121cb2c43ef87de5b2e7d296c58236402ab49c15d2d9154fe028804f221e173487243efad6a44341f78421222114a63f281ea87df0f5ca9f910f2d6a44342188f0f005e444cb6c85a704365b1487f96930b66169c2188151009a00ec24f810f005200c467696cb07de20dc41c88330faa219c3d387d3291e5b5c14e80bd212e13f409f834f0a515b5eb688db0ad9700a422a80bd2db95a4e0a8804d0076127c087802501d61e7c03693152c7e1f5443788330f9e0fbca4796df20c606546d8969302760d3c29656c58b6a169c0a8804d0076127cb6b806d10660fbc22a96db00fa5b2cb6256df80fa598cb6ecdb108ba4442b62cced2016048cb6286d4adb7054424f8029003a492c05e81731b6255b483156d9805e087ab6bc01d01d6492c0b996d5ad42418ab5ac02f2da554fe787802f2a7e0f5c88996b5221a5b4e2db821eada303e488856b58a0e0544026803b093e043c014802f07b2087c2d383ed106e20e442187d52d6a1e9ab67c507009a127c08780290f921f3c42187d5262a5ad61ff829501d612040629659835a5ad2a9fc41d2d911c860a8804d093e00a421a9111221a55bcb2c8db0893f127c87f8247223208fc85a823921ca33b439085cb2a7d5b360ba96628e43009400e802f00524b7424f90ff048e446411f90b50466087ca9e85b707ae13da24fc7212232090485a802f0466086c10f865704764394118826905724f54014849f06b91c86012801d005e00a496e8ced06be1ba439086d52d97048480556c987ae444ab63c1c92b015b163908362908b100c42283ecad873e94b60c505222d5afe11890e4ad7b4d040f656bb8436587c10f56b9820e02f2b5bc10724795ad60718e74ad6703e422e80aead63117c05756af82b206ccb2056ad8e0e5982b55c41b07fd5aa60e394bead4b023407680caad3b560c0a35699885e10521ebc3d7222d5a4e67681ad035e560473a56418222593a1ebd69d2d26418c29c852f0a765a641eb911509c213742b385711e1e444488680fd08425a946d896411f4a402cb53c11b02915906805952b0222013401d906300fe5a9c09881ed0fc61f9c3ea87ab2c82)))) (q (q (ReplayFast.packedGroup 6 0x11ea0c9c84b03255e7e35d8898a9671bdca59579d836e41c2bcdc70926d95e6606385811d110a46055864905215e5e041807d0615420e7978dd3032a420abcac64911315e4e12b830aaf2338140de8eb89cbb3e1c0de8e5caf1f39547bf81bd210912de22f84b6af1b06840d19082af170f7422957899cbe3e240de90a8af0f5e147e381b71c515e160d981af1d215e0eb7690791efa06f472956edadda3edc0db8e26af033ae477b81bd1c095dfe6cb8d1f037a3552bbec43f0a9d4a0e3329282aef70f1cbbcc27307115ddeaf792b907155dd62aa85570da618c41c55773871a18ac31887890d96156abb8c46b08e618cabb7c7030a315db6a63973eab4318dcad0576b832e066c6a75769887a1532bb3c7bf2a395d96b3a80bcaec7065c0cd8d3caec35bf40c5575fac92024415d575d8c6e177cace88870d195d6e22092f6aeb3042406057578c3e18a423b51f38cb247cab2cd65907155d568068ed103323faaba9c5ed2ea31c042ea574f9d1e420c0d78fc4a56b00b495a574d884e5d2e036885f09614e96040808503e94e4e9d29393033206746a057498bba5d1e10485bc882301642088034ae8b18a42ad574382d6051aba0d1eb2e7f042c0fa573d85725a8ca51573b80aa014c0f148c78306231c3188556990f329c643857919315ce605595b4ae6f18a42a9534ba4c24d2c28e573586425bec1c65733820a0c52b98d5ef25720e32b97c0df03c158062e1960104355cb6180928ea5ef1a0497b572b84e60f141c651f98882193c9ce962f08f5187621e861d11324c9c43b91f8a8273cfc25d857b2826235ab94c091017d13be2ba84eeae4f10c430255f3830657cab92d3f501d202641c557238226051ab90c63f0dbe16b2b8fc5550aae1344b8ec4510069133e267844f0aa55c6e222929ea8c310f42af946128815c6601a80592ddd5c5e32784450c655c5631b85df26ca2254ace845b0d154c963aa932126495c4e2c18563255d5c46328970f84da0ad2b86d6fb2ae95c2e2ef9709aa1627b2accc6630c6e27b42ef9598ae0f097c9d752078c821684106825f073a4b343ff9206ae0b19d413483010ca20b9c93582b4ae0709a43288632905f160c3bb87750c2a184c35a882eae0310c420a56ff8dc6177cb7a52eb8ca2112c97556fd89924e2ab7dc02b005e062a9fbc43d0abe4fdaadac2f304be56d414855b9ab721a32b7cc02b04d65922acdc6430dc6177cb7a959b29693686055839d1b415bde1df96f52b5353f44f65425a84a4a62a55d593264252aaaa2c31b2a890e4618d83912b515bd61a786f70e2159ce0ac9672a627058c98944cd8e9a1332919c6d32465510e31c9442add718e4b75564d82b25932b20c1532c8159fe20c967eac8b01ccb22564f82b2593aa87c1612a1d488e21e9222ab871becae156bf884e5afaa96c42b2a595ad607a96b4a2331bcc88c568f81ea5a3a0e1c589038500560798014aadb054cab6548b8226522aa8bc6112a2d52562b19494ade30c7cb7856ef8cee5bbab79c6632bd95b3e20e96ce907b10ac41e45b782b616dab37c0f32cdd59ee216967a852b055c14a556782b2559aa8fc0ed2a3d55a612d9568adaf055ca4754db847e536aa7cc39129f153be1cf94eeada70954b69553d84aa54f2a9cc2552a7159c621a9670ab3b18dcace54eb874e53aaa8ec0ed2a39541e0799506896703fc25953d38dce4f4a458c151116122963a288a4ac4b03c417d96251009599608096d699271e4c64942ed8f2a0bb2b17c08f2cc9220e0258882ab8f0404b17493d8e0a24f2a0fc6592b8d27ce216941e8c4318844f953c183f64f0292ec04524b9570e1db95c325015bc613083b706d55bbe3829602addb06bc0d98e88a887510caf656eba84a57b2b74c1951e315b9e18094a4adcb4c9c4688756adc748843bc56e18c0e183ca8a56df888a4bf243cc25710f15b7633d85d6adb7094410d452784b21812291c52300d2149ab6cc42701fe1e7a2e0c6ef0b8113be32c876a89b7136c27786d4adaf023ca8d868101c15b563409406ada3074c9f056cf8a0612141ff56cb805e0522b64c6e70b794ef6339831285a7041407282d3277909d613a82e327795b1624481bd019d5b0e33986a32d83188c24e56bf891212c2a96c24702c61eaaa91c6510d4520f60b1883ca8d700fc41a87ab00160faa7e4c10929f53f0608294069f7b18ac31884a083ef07dc7de84211f81332ea9695368b6f0cb4099453f8c3e18ac15a41f783ee3efc20d8fc08423202c3f44205813e027431941f78b6e0f6c02c8047082e332c7e0842708523f0c7e485c90a7e0fecaa685b11ed604840fb8d5b012200d41029649017d07de6658fc1084e3f0c1ed841708523f242e4853f2a9a3dac09084dd1f8a139475e83fb0b4e16dc7c98059008e01a403281a308be07dc10880351f4a025c12c933f1c523dfcb5a8fc683ef07dca989523065a3eba29fc3db1f82109c7e184291f92138c2e48047199614fc23584732a9a51ac4258f6aa8d70164b5f809328d55afe2e386328a7f3f042138fc309ba14fab5ac489036e547a29fc5b72ad63f146ad8fc1084e3f0c7c983db008e105c66584e507f23af40d1853f2ac714bc84b453f88aa10a47e484271f8601a403284170c9e558c7d7832d02661f3c3db849f016638a41428fa5020a0964925853f0c09) (ReplayFast.packedGroup 6 0x11441b0588781be48a2c41d321263561de18f83b506d961d61f385dd27d14c0e3c89302a6f30d3c593531b863e4de2941cc450bbe312a3f6c63b25051846c3a98830c221fb498d83b713da0bb4c3b58758c220edc37b87ed253219a44f69874a3db47b431191f4b10718443f683b70dee4a6433489ed30e261d2464c1fb05d11846c4388c93106159c3085517a6b61d4a464c3b70fda621c37b92990c2a620c4648611b1360edc37b87ed25321844303861526360c7c3a295169193112c4645883876e1bdc3f692990cd23094c418a3cb1372904c418c3ab10f1b6436e8b80b0f70c04a91551786e620a4993934711a215143a9987a8ed319343ca87688fdb1fb446b920b310e285ca8b8af2b10f53e4b785517876e621a3f6c7ed2a2e624e32d857323e9545ec49951731330e541cd8a1eb12f12ec615589584d608c2c49c3b71702621c524589187b60feaa58d20b257e52c2b0fc6ef2c3d0c7632886750639623e331868a962f18ec58b4807900e0be2bf9c66f2fe5623635184772b8b1774ae2588b842207a2a14c6ef27aa0fe42ee942909e152663399498a593055cb134349809e01341a445bb8d1616ec23243f78dde13e427a83f7259162260cb8ec4b10f235c9059544b10b13d427c853707f552c6a58854eada707ecb6958838736545a456c88911596206314847c915b168436d88ad21155bd636e96f491930edc18f874506e623242a988290c2222b2845d59d2b960f9c28f84f09bbf377c0d3819f1b1d377e845819b1bbd572e36d95caa9431d1ca50587f886613e2c3ec52f0b2d4f1634094a2905f4f14906882eb0f74c6c2bd986f186161e62c48c908fdb1fb41b483aa91bf09a433a830105cd184e99388df105a1e8c25d857b0ef2184c2a7560f898214bca9355178dee1b6494047ed85da545c36e83b7063e583a109c1f90fda084ac3bcc370af630b4c37c4c130dd61d61768c20b0e715bcb4b58718ade5632a8bd517076e0c7c176960f871e2df4b0789ecb0df14bcae75801a7923082a8bc38f0dee0edc18f95173002222440f88152a2a0d3cb7a833506661c4c1a2834304760544215850103f2149443687fd045161b6a0687630c9a30fac35c5612ed161a62c28c28970f19a45c358678cd215fc3bc53df8aaa155c36293deb0af19a42c28778a5030c7c1db96e10eaa4a04c2b586584d20ba2c31d6a305d1618633785d6881717cc384866f0816174ac2fc51f0b3d44463359110ab9b09b4ae6585d818e162c74b585b873a097c1798290a97b0d3ca5e585984da0c2ac2bd6e128494a064628615244a4a02a50c68129416126c248762b0ab04740a6585386d64c843ad585180565bbabdac5df2f695bae33196eaaf4b19dc38297a4b09f18e43a9584d8746420ac25c047008211f2c24c6c50aa5611e0178188a85710ec345942b09196116ac1814cb0874f5cc20d289255960fe3319442b07b098cc1755bd8bbe56f4ace57958e8a098421d9794a45f186c30b922f06e55eb61da831f2f5960ee3799308b07322bc910d2211e7d60de3318f3eaf3f0e5c130863d2f3d60d690689ecb0670244b5c5831841a52d440b8336aa2b0ee433582632a290c9e2d683270e214bf691288849fbf3f7c31492fcb05f19b421d92ccaf9710fcbe5582d81be078a253c4a7263160ae31582b887e7194415b43e587e60f92b8ec4cf2e3a154ac14c6690b161dc2c13c651057160964679480a78f4f1c3ab48b3872a22cac11c6371131608608180e2b03f092c187581da4d60ba2c0dc217056d6066318844f08a258e401a581783064992c0ac7070da9604e1048332b0230984992572382ca5c8ac07c38d301b1b343c4580b919e4f5ab9ec2690ca20c04b9e580983065caaa8bc7412a2d601e2bd9447115d60163359298b007198c31c9424b00320a4c005517aa2e1afc9a3932730032364add55178c32545ab72c1e303be025c07248b3adca22ca97dc67525f502c604680ed01615c0e33a9702afff10c428b57fd84960c2abfdc3ab228d5fe63838784afef42b47ae81951bf55fd68cb8e93037a3f2abedd7db07195dce1e481832ee55fce2f586a2afe31c1c18857ef8c9e5e82bf6c2090dd651b29f5d3eb02795ee610297b8afd706846b655af8dee56babf4c6770ba5528632d94a0afcf1c1cb1b57e5808e01142e157e38e0e1452b1bc67f2c6d5f863278569088a11eabefc67507a91f363e6885aafbb59d405f57d9a44a5f62872c42b21c95f6e13683aeaf3f5e7c1b857d98c321aec1b557d78a661c0ca8657d5875e0e22a97c5412a5d565e3629596afa710a43d557d18d021272a5dc6fd297516ee2ee83e70b755f3e13983c507115cbe1e2972eaf9b1b1c3668738af9719b444c448389062262be4c05700b2176a3fdc631056d089e11387fb0fb55f1e8eb859321455f16332868cac3301f4b0c57c38896155aa3ec4a528f95f06337952290a31994bdb481990a22062bdfc09103215ef60e581f4af771a0424b57b99096064235bc63d041a177cad085ad0d6e222abdbc4a50d155ed6ace8887910e1a2abd9d2ed0a995ec62a68617268d4c062ac938b030205f498057af8cee1c142ea57ad8e8a21d443d9347264e18641b957aba15e398c0de8f8caf53188c31882baaf4f011402082b2af4b08942ea57a3805a00c40c44c6d8c7618dc63657a18882)) (q (ReplayFast.packedGroup 6 0x30642529697074e2c3c5258c1901565ca46e14351a3ea330c3268351188912fe25f8b828c3302fcb948279071512fe25f8c450152314437b8319069e1b7430c941f27aa1c8c1c785dd04124d1438846198e160d7c1a783190152314425f8c450ca61d0c3768a4b04ca2f9437b8c190ac215cc6618cf7071e0e9c35f8b0f097212ec0558c331b8e14bc05f80c109ea182e014855980fa04d225fca4b015231441328be5315a2e0c18c82ed06a1129e34a967486a31b6c2d3928306a22c3c234c3a731250d461ce888a8597157c36c88cd27ad02a60548a4a857715f49e5428d8ce64c2a054c0a904cf0e845c141ab84e6513a054c0a9189618e436c8755119622240d582cb0bba4f5494141ab983202a462586d90aca4f5c46688951006213c31c89b3135e12fc1338c27245630f415d8b0f074602ac234846707ce12b425581ab0bba4a0c34485c104120a320d5c6d90aca4f5c46787dd118a4bb446588890dee1c3c38881ab06a225ac1a3c4bb30d50aee36c856527ae232c444881505760b2eb7a8b82857702a436c85dd2506195c37798ad170616f418c83a13025099e62592a70cca1294a3e8b0f0d160f9c2ee961f2505082e3d1980a83571bdc1a9871502c205740d541a9897615e49a6412bae424d6ca204129817e58bc04a849c81531d3c13383af315a1c2c1af826517ca02a42ae85630aca30f460c96fd088a5644915855918664bfc55d951b06ee4b84152813926563e8c7d88e2705922d32054c26517ca1d3c13383af17060e8418c98ad0e160d7c36c86f704163064322875b119a232c467884f102a1f7419a83330256082415d8c3d087a0b2c09480a908ce03f40d442cb8ca21b6439f826517ca12ec45994b3184e16843398c450bd64a5c92c41298dee62b41328be50db21c2c1af8b8304ce1d3c1d7820b18320e84322875b119a213c46588890632205419a833302560aec61e82cb0252207c4d989af094e25ac11a8343068e4b240df93f6894f1bdcc56826517ca1b64385835f1706099c3a783af041630641d086452bae1d6a165c6d905961c5421484252d410b2e21184272d410aee13686510d0626cc4d785672456309c15d8301169a406c0c1837715760ef48a742bb8876082413d9105056e08f4051846908ce1084253420b8e9a082c61e8569088a564497f97032b020f541528b4d1d0e453c164910484170e8418c873f136626bc2b88cf722ba0aec19a8333025608243918c450c7e082c64084bb186614bc8b2842712d603e407f8dc7054a441215dc5710e7e204440a87af119612eca088c330c7e4f94622426797060e8418c98ad0e160d7c36c826517ca099c3059143161e0aec2b88c18857709b432883a1228633cc39f874d136a26c422a86450eb623344658815066608242b397112c920aecb7c8c3d06020c1c014808f2cea49bc5a694991cfe43b416597cb184d182e32383a10632099ca449143119a232c42788150666082410685710ace311460c8c3d0dde192c2e180ab07ce12f2133c9b5136215742b18565187a30648f896fd2b2230cc55d92e102723eba132c2650e16099c3cc861884cf1844525826518a21b641338b0f07360c7c1b486f70e160d7cc568b830756182c67a8b4d2e060c04aa982090666205440d88cb117e4e248fd8711317a31123cec5672d2d099e1cd86470eaa231491282668c3318446288a4b07360da4c5697fa897f10f421d8c3d2456309a132c61105da312c2b986ed14960c7c3a283690dee09945878267105620a49b288ad188a0ea466144bd8ac25312133c261072e223a132c61105da312c2b986ed063e1d1437b865b23ea62b45c1838f0dba0994415882926ca205444488ad06665bd462282090bba4a4a132c6110ae62e0c36e865b23ea0e3cc56870b06be0bb462586ed136a26c418f87450dee61dc55d8265187a130c91584cf2d2e309c913938b0cca223c60c860f0c3212944098c45042e4a4c2ee95b70e2109963088a4b30ee1b744d989af063e1d1437b888f0c1e186430d826504ce204c62286bf27de12e425f84bb097a3064619879d0ac214bc43f916909e213d42c683e7024e129423188190669204e36e86f72dfe22f445b9365102622acace8335097263061f398bf824e13e29f7c6bf27de12ec61957fb86be5feac31c67504d20c04c3182b8b17b17749ea8c18916715e49f8460b8766184436c831f0dee62d45c1931b116652ac414855d0c7e182c3228889188a12e4a148c18b17713cc26283fab1730444b1f58b7a52658342ea46bf8dba1afc455881b116e0cccba48710b16b0e545c1482f877620ba109c23504254bee3a692faaf1b0654bc6573584ee5cd2b5fc0f32d7d5b1607996c4802b106c00a57f38c965fcac2bc6f930ad31b631c8c6ca96b190ca5a556980a655a2886c78d2219094e0ff825299031b84640556580b25592c59c07f0c09222e32194b5041a222ac58c65b23e961262f593d4a68b4d1445b53ef898214bc9f757ed902a222419997ed0e294e5e9cb90a91dee068c6cb510d8ad644343b198490d8218a43c0510d8c3e188c8868780b15f0e4c5c1528584c64a1498d58ad869e2e0abf4c7052fd162ae43a887b268e4c9c30c8370b15304e47e858a7872a287ac52c7911489628e3c687911891628616a97fcb13f1e44616589d8ca65f92c4dd729017e) (q (ReplayFast.packedGroup 6 0x59b2059c45f0165652608397bd82e65ef2ca3c103249d65160b9973eb287095c1eb594184ae229ac9fc04f04761e9ac9ec3b7167164ee61a820d1609622e07d988b05f164e64cf94b5123d4a9634692a531cd64de45d83acb26b020c0fa593382065a42c98c377075532ae31c863f195564be3cb8c4ab0a70c7c1309852b25b0214043835cb2436484625592b8f2e02a2397c72f06bd02a60548c4eb16b2f94c5a8c50a5fb2f941d98bae872352d497e8390acbb597438859299082232c901592780f201d418558cb887e632a17ec24301f60bf2c92c16703e9545ea8b85aab24708e498a5921969a0bcc5875567801a559ac8fc31906855a2633a9688b23b130429793fd8dda4ff2c8dc43d240d64667ff819d1b09645e7a08f170592386ac87d90f1df606746a8590f8332643ac8ac43d087e302ac89c10b2f2543868709137050a37f2c88c6392585643e0d18d9ab21b2d0c1798b04afb75f6c1c356c18c3e5b02c85c39f074623b2c84c4c125bd641e3c9927aa88b12eca2259058c02180c0445903831a0624261802b2e3947368eb8ead090e4732c80cea709164722c7fd1df239e121c75948b38cd222cac62c6770e0a5f22b8fc43f2825489e26792272e3d60061d098e6ad13194418086a4ac370114b4449a5885e54cc289803108291e1e3c38bdf134a60046258c490ad663140c1961ab18b5f0c610858518596006c008c4a8e2b26bc297856709921c52c00d8c50b16600462456f98cae085cb7c580189926002c62cc490ad6605c55a49a58f0e312c4d289af0b16112c61049a5934a2ad2bb9d48b0a312b3ebb985890b0a2b3abb9cad90b1631d2b0dcc2d0b122ad29a5c6cd26951c5638a84f509e61bbcb0d49a58f0e312c5ef89a5030657d44d095f0934b2f7c1e28183134a2ea44d08b472eee4b6c1c788d70f42564460986450eb21574ad147158a5e1c52b0dc52f24ca5bf42649685010a10b492198c509e91e1e3c3961b07922f7aba2d7530cae17b4a9d96c8ac372f7c915961b221a3122b0dcab50f0e30845d483c70b0e30b45a380c7148a586c1bb93f51fbe311c5be835f07420d3c73f4fdf8f1e50ca3c3d7450f0e159c7ef4787aee62ad42c3989f0f0e63f631489aeaee748ac610574597be060cbb986cd0da65d12a8fc45f0912547a437c05910dd612e3188625309563ee3638384b1f3196c3b55451872e5142469c39904c20ee43b7c66b11a5184e37c86128c0f63943d18563072e10f4c7c986b0a961dbc30358f984c20e5c3a1986b0c921ae430e58f786be454aa73c65b074e09b4a73876ab1eb157c9eb58f3873e1aa28f3c56523cd52c60ca8dcca7971b849e5461581c2501ca4143738af612ec30994b106e6235c30a8778b1e312ecbbe58ef88825f42c76c77d109563ae37c85890ef14c9632393248943113406d84a0b19716042a558238b42608abecc10506255f2e3a28755119a2314bec97caa597168431f92cb2711484e35c86ad0d661aec9095513b1962312469c8d331d61ac4a8958eba5321aac46958e9876e5bcac73c6390ea956ee37d95bab1cb0e643238261105a233c2b1875b0d620dc2b80c5db0baa0f7cb8058e3864209dc1c658e19f9606bc74954c387ea13e2a36c75f28da1a32a23c4bb0af61be496b48258f46530a35ed4470a95181e35e86af0c2a181c412836ab1bf49743f8c5db2a161752107c23d05f220243f887ab0012083a11ac04f04695d16ba28788b1bb12ec2a747e18fc2153a454c39911524c849c4489f8b4260f444f97b68fc321ec3f081c4b1b70e6ca0e57b78cca5eda93ac5a124e95b9e32896e6b07b1d14c1e57fd820a0b5cbfe554983925522054c0a9175d5976a02965c978f18445e358d987822eb2ad4c6f32b51635e3088b9eb1ab18445d058cd87726332c69c0f9096963461e08ba497732ee43088becab5356a4ae558cfa5b62e92c66c3bf1739632e8fb92daaf6f177cbdb58c98c222f32a17d2ed285d2fc63088bac977b2fc43088bbcae2b5c54a0952758c8649d2c63c40d092d2cee334866b1675631636286c10a29630e08a8188b17b4a7444e54fd8de660eca7e95cab15b46ac0da8eacb0271be4536580b831a54ac13682b8aff70424a9557cb84c65f2a736c6711cd94c1e3c89306adc7236ca5655d78df62eaa992c26107324c92adbc57d27454a0637d9280aa1710c412a8604a98b1a64319544f8c9e4bea9fbc6690afe1dc29f7c57b2dc622ba876c43f21d91e161e48784a7cb1bcca85983a96ab19943338b54a79330e42ef8c34a77f14e49dec6e90e6d4ec62fc86a6a6b719f424b53458cc6162437c8770832708140c9533182160c52985c6450aca1d6297fc3f908f14a0e75981af1fcd33de2b08cf6a4471584a0950ed8cd2504a7d1c663282533de32480ab244533d637c9308936b158c0d449af8986159c2a948bf8af64f2a45bc797276122ce3798770915b1e843ac488f8f1a4efa445c4c126611fe6015802f03210b3e1258201059e08c23f7d4fd1e7d08d611a87ee80271f643fc801290ff0234064482b854a3f2240dc2a12c1920660829693277a039a409c14b028a1c0cac147dd874e62c238ac5672d2e166435fc16d248512fe191838c86a3362c0d18ee8815302a4628826517ca1c2c25f8c3d06be62b45c1831905da292c2b783510986312c9e49465184e) (ReplayFast.packedGroup 6 0x5114c3789289373011402386ef0b86195c48f49b7808a011c4db86ef0b86263c32b892a936f22fc010833f0f061db403c807b123e4ddc3cc8605136e266c9158994936f1bcc6ff92cd0ace0c3c4db890313aa177c4eb49b793de177c4fa4903a55a235c3d088db112a16144c786d70cd2191435493d7071e1594bd382f10fda240a4c7c043008e130c2b384f88ab7130c2ad48bf8086011c2b984f30a3e1bb427c84b9055e0bb4c8e89f70042266c4cf89a10db616843c186f30e8253f4ae5857b116a2584ad7897a8c8315ec9f84021867e1e0c010855d0ace15cc4f089f9258a273c320986f13b1190637c84bb0af6218496b86630dbe311c7e989ea80430cfc3c18043008e0c3c4ec802113d60abc3778fd313f213e462384c30cc621844f04021861e276419f8783004227e417689f7188e2784331843d282615844834021867e19042d3830f13b21e0c36f802126ee24d44c788bf13c1263e18789d90df248ac4e786690b0a63cc4b44021861e27644df833f0f06008403c807b188e1814331886113c248ac20a942290c310f42af9412867f0104023833f10c2271219fc783008a011c19f895f137a0abc2e086ef1fa6271c2ee898f13821b6433187ef0aba159c4dd944527d91fbe3798043008e13cc18784f90a3e26e4261870f0fde26ea4afc041008e218219fc041008e0cfc430c57108f10cfe36d85a10f061bcca50851f0a5e0cfc45a88c52b9627049bb82ed1246271c901895e867f26e43c1874123ee218495689b7245626ec34c84bb26221dd43d7833f12ed5286021804709e615742b385731376271ca22863f27db26e4961986f136d4ebe1a783190665470e02693ec9bff01040238dff238611748f0496d8dda25b29a4c9cd26ee249a966c9df0bbe277292ec6d9065e0cb4b2e4fd3808a011c377864b0b8527de2618043008e1bb44fb4f9f8b424d22667c20d1b411e0e3c189b0930f0a1c85c48ad8c8a22b23c1c783121e010c023955d2c6e1b043658987137d27de2b784f8931f18d431f86392fca279a3c1c7830e9e06b403b8075003a006c0fa88f3131e262c0c4839b0756010c020937c93e318e43ac4783935615cc3c695a7137e59a43c189e98cb60ea24e4d055065e41ba4e1c6d309f1263e4c7949d137f010c02389a38d821b2c27c498f8086011c986949d0d821b2c4c3c58f09ed260e12084252ad9254e37394549267057c78f492f8e0e5432492c97f055e261a48bc98712da0d3c4fc490580ee01d4021804100f201ecc26990b2e9e2392471c43929411efe04680ed0f7e21fa3ffc9d50af6277234cc9b90af626ea2e7c5a1259a1ffc9d745b393e216144e545a98b12162c4e48567061f010c023852f09e50abe375989c84eb015c02986310c520bba024c04f0096254c7cf8e35009209d41578d67122e0c3c327865524ba17347cc8fe50b523eac142893311c63f622d4c105303d0c3e0248953061e192c2e78fd9009e3e7c48b8049061e192c92e8f99055e359c22e8925137e0a142d48fab0d323f92187cfd9061e3f944718904861f24bc48b82af1ace09d4024804b1c6a013c7cf824f0b6216cc7e98f9908ba24941428fab020a0c3a482c917055e359c49989c301562412497c917055e359c0278f9f12a649742e68f991fca238c4f489c30b5224bcc488fd2922f0abc6b38049009e3e7c4a9865d0ca217347f28917125e3f6447189c2922f012432b865d12a662447e98fd912a6013c7cf80490ca217347f2865d055e359c471845d13850abe024804f1f3e254c7ec89830cba0abc32886571f3217347f288e3122e27a24c1c04b2c5e38d2497c42d1fb211747e94275809e3e7c0258e3505ae3eac024862312a6333c2e68fe504ea5c0c327864b24ba53547cc8d67050a24bc48bc5a90b9f3f4c16fc42d312109d64a9804f1f3e17347f2804b1c6a0b5c7d59967134501260258e35009e3e7c4a98049020a3f6413a82e105c6034c7e785cd1fca1a8c49e88e3175227dc1e0891684eb012c71a80491fb204046b381051f5601fc0278f9f12a608c4a9d82010b9e17347cc82b71fca1a8c14288e3126501260258e35009e3e7c4a98ccf009209d4b2d820105be08c2471d7d90d123eaa16fc953009e3e7c2e68fe5199e012c71a804904ea12547ec824b1f561a8c34489a284eb039404c809b24bd01260258e35009e3e7c4a98ccf05be0b5c17082e304ea596c7d58fcf0c66038c2e68fe532ce1a8c4a983df0092238c117893d130600d44fb83b7131e65a60bd83232e55659e3448fd8afb31a0c0278f9f009638d416b824b2fb1659616382f8ae6f49bca518230aca71d1c3a683aaab93135427386d48ffb0a64a1c47f58d8a1b042b397370f0108ae2ef86630c7e1bcc98488db22324f949b295c883f30a941d7406383f2019403187fd0fea22041159653069e179acb1c6fb063e0dca113c2270275559e3d987cb2ace02bacb0c0fb03dd657e20d9314b2970414ca558318dc660c2caec42709624cd4292595b83de084417c449f88be127acacc59309e95ed631b97b4b2af08dc14382c72b7d58960469624b2ab1edc05659538f2e1a7ac5cc15131716546083969098b3055c283896a98a7654462c856318a565462b0856518fd545e36f863f2a2d5aa60b396a88f7f1efc056594f833a054c0f5594d8fca1f2c2db594b85b2))))) (q (q (q (ReplayFast.packedGroup 6 0x42f417a90b5073a23ca17ac38f0ebe0bd222bc917006e0b0400d807500f20c4c3358041008a196cbd392b3056e0e3c4c5825d2b8625ca01bc03705da26aa1b1c043008a0ca41958f08861f010c02290c9065e3c9a17bc31b2a290bd6157827b003601040228047324e25644cf8643041a173c85a90bd1b3a42dc21c876108b24dea160c03713550a4e00d80750082011403c865d04da0c4c15b422b87721dba01bc041008e0b0423c8043008e0b04279851f006e08ac4c789b705ea4e141498663008a271436c87ef29fa17742e089bc858300dc2b88992845700dc37486ef045615c426f89c5294226f2115c22b0dde1ba436b80370526010c0208045008e13cc187851f0582639c1c782f505ee27144b4984b240657fc49a42f78dde53f44af89bc85eb010402384790d310b0614988cb118a22248fb82c10de6572c3ff983a85830a4c33189d91e7e2782115c6ef0dd200dc1498043008e159c91584f3061e147c11588c505ea47dc17b422b80f21a0c03d86e90dde181436b804300820114c73984f045660040d381a512462592115d46511f100de149807700ea01e403d803705821b5c37486ef309e63d42ae8565061e23fc91588ed11f623f448089070b0a08aa160c037052618e4331898f058221841b1984f0aca23fa1b1c6d90dbe27844ee93850c0e23fc2ae892b07461d62160c98f136e2744c7a86e112c100de46291f7006e1b5c2554037918a47dc4668895052618e43318045008e00dc2e086ef2fca17744db898f0cae1a341b182f308ae24a201bc037118a47dc16084ab936e263c1b192db12f6115e14992db0cc61aa21b1c2930cc6006c4a3886112910b0646291f7119a22549b282930c72198c3a0801b0dd224e44b289690bbe56744f6868d0d16115c1609822806f23148fb8043008e240c1b186ef123600dc2b3922b09e60c3c28f82f505ef276495689ce85eb23148fb88cb11120a4c3b6807700ea01e403d86f33076572c2d94037919622244668895052618e43318683003600dc4a489e111c223a496686f309fa1a34345870f0e220bd417b84ab123b058c4b5491b92060d8c377891b118a47dc46588890526006c96d894b2dfe253a48dc2930cc62184962897b30de25e21b1c8c523ee0a4c331801b136e0d8a474c8c523ee0a4c331801b11d1240e46291f70526198c00d8043008e1ba4b288363931e0d8c474c94913a24b6c3544363918a47dc1498663003621844a392db12f50a4e149801b129a0d8c4eb89b7061e1bbc2ae89e7288223148fb92db13010d8e00d8293129a19ac49387410df221844ef898f24561bbc4e689e7120610ec956893124ea236a149cfd312a6249c00d8293127224644a5820d0036246449c874f0082011447483af1b410a4e4a98293125a246c1b19389118a47dc96d891c85270a4c4929203118a47dc96d897e852701dc03a807900f6642c12f866b124e1d0403b807500f201ec9c492cb119a4d9414980ab08b216bc4764293a71223148fb92db119a200c493825f0c8a0a4c106895492a7249c3228953122e25b4a55895892db19444b6838f2c7209b44c5496d92da245c3358953124e1914a1286f30df21bec4bd89850086011cb28496d8dbe1b844924953803625041df8972926f3f4c4cf476f84c61dba493c9a1132615c49c149259fa62592491d36f1a71245e00d8940921f0c647cf49098cc60f04a2147838cc61a32303c045008e254a010c3b70732614a00dc6070036007401045a98ae64e1200dc01b0dd2011c02196510f0601144bf892512f61c8c9b489771302198c43085a88043181c010899f0036011c9b489a08043006c3748045008e008448489ef28aa24da484c909133d008634187830df6011c00d80432ca201d403c827b062a26ac48b929b31d20f04010898b251e243a48bc8d70f42480c4ac49098f06198c00d86e9008e010cb2880450e46170c32b8929124621844c7892a91cb0134c5c45b38b662752303c60711c9241638085f10e65239600d87830086011cb2886e9270a1cf44c7855d0ae215cc365944113c6276c4e3843d2826198c47289f48c0f006c02180472ca21ba430393850e7a263c2ae857109721e0c37d88c5120a50bc4cd49058f06231434c89050af6266a482d2ed2ed22742303c01b0dd2011c0219651118a47dc3c1897b0c0e2604473c70111cb17c445fc6e90a721e5c39946a9a55a25e479f922b12f9181e3318f3f0b53263c4be43638742239a19fc6630c721aa200ec2af133d006e49389b9003625b437788bf13de083419f8909015601dc020804500f20d8c48b8d9e8037006c3c189b90dae0cfc493864904f64d543aa88c523ee00744cd922b0ace0c3c010c995255a265a00ec78311e6181c4c5401b8f0600844dc86d70d8e249c45f86f3067e26ec4cd8077003a48ac2b39809061e051c03a801b3012038c324827b0f0601dc03c807b32160ebc0fa875527f2241446283b10aca47dc3ba85a911c926ee4dc86c7124e09ec45f8543075e26ea4dfc2eb24de0b924ddc273003a006c9fc9647071526e64db898f133622fc3c18021067e265c2bd93cd135526de0218047098214bc27b492780f201ec3c18021117e26e419f89b7124e4ddc302876d0f3226ac3c192c50abe51146ff89bb0bbe275c99193489377272cc3789d4924f24dc962855f124e) (ReplayFast.packedGroup 6 0x2562495c0511255263e07a95668043191c010498b81ea653a1b9c6f906e52616369934a846b00f411a49818c6e5eda4bfc6f927dd25f632898628c87190cc18466d894a19b20d5c74d035525ee314970092f31b84c0040d5888203524bbc57d28e5250636d8940815f0544057401d8dfe00724b9c57523e525b63318b5492d3159cad1487f81da21fa024c04d009125960e495f692c3193cc46495f8e8a5e7a4acc63d2b69255639f8c808d6f1b7435b49538dba5bda4a8c3c330b9253e36d95bc929b188cc0c494b8dba52ca4a4c6db2b41251e3799708928b1d2cb8b49418de65c2a49cc03f2cfd24de02b9644926b18eca3e4931803610dc12c933e825b071ca4540af822204b201bc45d28d61ed40578005002200da496c2a31f9124ae07e995e87ff06f40a881110a120ffcb164847908e0e8c1d08af292530e6c9e349278f42482c18d95930c1e0daa492d51327ad248e1cd9876923f195c37783f90e46082410b8337123262fa48dc3a71985246600d83f9098e4b7495b80b708f9245e22e8d94920f60ec9c6959c92071304298882c901b08dc4069964920315949eb48ff9faa121c7ec48fd836a06c471a48fba1463984243909c91f34f7424c96652ab523ce180962e8617099455b428d851a49c412c864f0ce61104bf7810925a24bec18548ed8236574ca0342ad855a0a6cb2d48eb8036016420a92d5008d010602085650abe29d2423d4ef143d0ffe3e18847019600441ff429582220a523d4c03901f21ea20f5c1b703d51e7e01c80ed0f3d23a60ab896a91c3130438193668a3b006c365873318f6096ca1b44cb89861e7435f84f48943037c34083c52811104e00d86810e12104c2ed9887094208bc96a84cb0286147244fc5850b162b5a416c6e909e91ffe01d80391a6d1e162c294fc8edf12ec2bc85632bb916fe5578ab50cca2aac21d84a50c7616fc55d87410b0a4ab446d8855112a1ffc38086a90cf62a2c3c2923130461dbc55947ff956a2aac31d84a50cca2aec95688db112a1a2c2ee884f08762adc3cc97b71566194c37593e90b760f9c231855d19861ffc1d38a870156280a3ffcaa304ca2a5a2dfcab50c761ffc44a878d0f1e2ae455b86d92f6e2acc2df87050cee52743c48a9715460ec418f98db14051ffe55a863b119a1e343c78ab9156e1b643a987ef8aca280a3c2ca8b1546098c3a28ab5155618ec21d866515760f4c2c292ad0772236c68988988edf18ec252843b0dce19943c78abb0e82161495688db11ae1c04354884f10aa22543d0861f0c561fb491885bb05e20bcc44c80a3150e1ab415c83a7071e639c55c45bf95162abc55a86390e9e1994240870b0db21e643b78ab128ca2aac25287ed0d160bcc2ee8a870cae5ebcbf489f32a7616fa3b7c639097615e4aee870f8ac6280a354c665112a2154252942a8d33222440f86f7069e5bd41a185dd2f4919b621d8665091917069158aac8b670b2416390fa891f39e473882c51d290a3e38186e926d5097e31e825f05e60a3a1b1cf35032a3762161c02d00620642149c03d299901ee04897612a5501e60ab813c80ef20b499387a311a21534306875880eb196c15982b903fa087a023c4152cf2171c24e4045803601549ac40438676590a020ca550ac6319a01bc03f08ba1084a07401fa6364c848fd401d8f1e1e1200dc01b003e01e403d801d0bba116200ec0771342245c01b8959003a199c4d589930dc218e4020891f073e0bcc9524041803601d403c8077062600741498362806f00dc4ca89170b8216cc252863b12b2010c02280470e7e1b8416187550ea6010423090d5065e3d0a020c043008201146a3832f1b450b0e252863b0cda10ec03d88cd118a215444a868f0d161774161848f07fa5fa2161c4a50c76006c00f807905860b1cc17823119cd173e17997068b531b84c274037806e26c42d48367135116a62d9801b1282170434c85a905e20bcc31c89590dba0104022891f0566173c1c786570eaa267c46585df11125bd44b946998b82256400e801b135625044c589730c7218761d994aa8c0f3a0416390ee8b8301dc4d045a980ee26841b385b312b2006c4d489410c721b8400d801f00f2199c1188973069e1bdcadc85dd2f5d0d9e37f878f24fd0d8e1d597a680ef256401b807713610c3e25d854c80ef01e403b836306ce16cc49b89a90b5217742d385c113160c3c34e86970b9e247cc9499388b9f01040229386861f16a42ee830f12e64e24a0296f48b831c142e045a98e0a006c00f80790b51170631f801b128239b4a5545b3803a26aa2d4c23126d90d8e03c801b003e08c49bf430f86c60c3a26fd11b1b7a0a2485e44ab832a35c222cc2312f5d115e4f48762858318dc44f42af8dc6527a03dc037136100762d4801d05820abc00d807700ea01e403d8457129e23ac176860508b2582c4a2445980360bb44a685df006e254488689490082158493d85730cb637e4055891888af0bb422b85a1188e18dc333803713f644344f08743120e0b04b05927b2cd6271432d838f087a5ce449a4457858200dc479960b1362443403c807b055e0bb430282c1003601d44cd899313420c4c2b085df24f615cc899865b05e6247a17ac7430c390b0601b878d136100de48b803705822684335874108ae247c12f82f3055e267c00d807500f20c4c0228959041a)) (q (ReplayFast.packedGroup 6 0x3f92a02c1b7035e3b1a9f8c1af1acd3e1e0ae81511f0d3b0e0a981611d85499e0ac813324ce65829f7c42511c94fb60b58148a7d354bc39c53e593562d329e8cef911ca3e32878d3870f6943a645894dd21fd438e1db83b9166508ee874823b048a08dc878423ba1d2438c11d9108a1d308e4123824321d14f1e879823722154e860fd9268a71b0cac19790bea70f091cbe95385849608c29c1d4830069143637c850c930b0c8c4c248b9a6fa066c45c43918bbe0e429bdd4f7143d4dde7b68ff1035e390a9b9c3bd16710036163800ca69338ec7b181bd1ff546e620e91b8a3830744a6f43ff883612141ff51b989164d226f4d1b9238237ec22d8de8a383117422f91c0a37346e46f9846123b536a6c7f8489090a3a824e0c23f048642f226fc4df1b5227021f8c3f100694dc685681a71b351a2e299859e88c718ec44a884f08c661d4345536f97c622945d649d593aa4a7a9b5c3a725514da625d857d0a914d9e13493598cae18ca9abca3b0abe48ac5205355a44a47dc18f83b72b75234e32388d2a6970454a6c534981da0ffa9a0c15502220cac098431584a20a8418a400188b6108407c84b110b6216441a87b300025a1a0fec1fd04354cfe0ae816102c63ba2990caaf157615ec5585311852e0a9cb2d409d812e02741755301807654d2973c4712a55262e07e81b308be262c0ce87e30fca1f543d996832c2d3b5e33d97529c7b38f47f581af1ecd33de2528cf69aef3b5c7f881951aed48e63d79238a007407476f832d20052476042813512394b76213852ca5af04140444b87970e351c07b8f10970f03e407f8d3a92bf198c5c346859b0641240d18ede88cf57d40f281df02060222148c87710f6213c401932708ce0a44342895ea5ab015c1278088a54b05a440952078cd6481a0ffc1ff0441492e42586d5285a06426d2c1a103363bda4c3c3850646062a144c2df11c10a0eafd898705060a246dc4987930e3692503ca070b06162c52e4eed8af615fc52d4d8fa496363c83f81a11dd9492e952819724954b3e1df8a18946f375479881952109205e51b83b714590abe15788170b5d222e381888a895b14142565053a0224104344905285eb0e5c17a52cd837e3de2399c7032ffe1cca965d65504610d0e37d8342a5771c042f698b6a573056c0b18f568c933dd40d78e4a85eb098432482f4a56f243c43a52b38dc20e5494042f787260bda865d0cb22760cb4794487391ae15ec25d843f10e54a96a588f28a4eb158ca235273a9c23f42074c0e901ce00ac03f8230a4e3098c1dc836ea4af01f41ae5253864605ec1c350cf9e620cb4867524b9dda066c6a05235869e1bdc38949738342362a49fd2cf0461249e06b82ff30c92476c3f84f4914709a4c4a488587f61bbc27a452b867607b49a0813a895b055c295935700f112a61c595750646339a13ec395124d04ae2ef86370db616844a1893f095a19940958b4d0e821bcc4428b43087e4fdc2bf88db29fa4f949b288951132058c2d585ad311e1e0c211823d04fa12a4350488582562d3437984ad0ad61bb42619465167a260445188411112422a095c78d221a04ac5a144ad895a2d342d3c78d286512b659f85df0db61bcc331922b168612b459e897307ce253cbda959d2eba03fc442936523ee22f479f871102c66572256d23330de2d021f4d1f7307504ae2d3812b2c162cf2095c12b0ac22862095cb450bbe18dc36d8943127e48d45a598f50256545c46688cb07d222544449433169a1bcc919988f0f061c44ae584ad047a247291acb45246a14bc5a0923328662d3291ac5730b2d48ce21e86631e7e5c5446d49abb19a64f4597446d8c4618a423696752d71089e3c9940c81931aac35a85631355004e32b96c8801b08dc00987c1019200340078226a45b122406752278772534a8ffc43d0ac2151a8f9c7010bda1b9c39a450b8e02142a1abc16306ad24a62b18928a3e310f4c7a855f2bbd47be3c68ab8a26704d4017821aa1f710f4a0948b78e0614cc45b50ef842e246427850b78dd214e43c786ff0e6d42d604881888997159c3c786e90a72132c9164fd58ca21e5c9d6801b26e13f4e39d97930d4d3c2601c803f087618ec25284649cf307c40f980889ce318ec25285ba8a1b162409c850d1ce101ee03e807a901f224c40746418dc21902738c589246939b62b1875924e606a2001c00d000603cca3c80ca8037006cc82486f803621ba6ffc01b2e61368600d99029b3f006c91343f780360fda673c01b2931320600d977698cf006cb8e4411803610425aac01b260127ee00d95f093f3006cb8c49f7803657ca4fac01b23dd21e600d887893df006cab249eb803657ba4f4c01b2879279e00d943a93c7006c95c44cd803613324f0c01b2a050f8e00d83e293bf006c99f49dd803648ca4edc01b23e1276600d92d493af006c95d49d580364ada4e8c01b25b9273e00d9252939b006c92b49cb8036492a01ac01b0069022600d8088938f1d343a5818c92ff19ac4bf49c58abe29024e0cdd9050a43424dec6712fbd26ee04f845293731b7c97349b78e9260524d8c01b0da20c8c190826d293126ae9e8854893530ec4a4249a18b421b8c18c88aa933f1b2c36786c53089266e0f893a0932f4dcc0dd81b51f1d04ee0aa813a932b055c283848732b9264e24481bd096247fcb5249598cce) (q (ReplayFast.packedGroup 6 0xa9c12a953b24ce50da153c5950e921a0c3fd93590c0a01fc073853d22b250f44608f64852f14dc29d87491e8e0a8415382970a4e499c17f86330dde1c8ca2a85cd30a25e2a7a1c93d1e4a165429b853b0d063d0cbd797e913e6105423c8031075605241e483c701d214f486f85be8a7b165429e4f938d125d527c8cf771ff93d0e49e877f0a6e1d24153829720aa18ca792d93112793c46b5381e2825704ac5a24f0587764d72772c5cb04061b52760d46b1615398e37794c30069396e37795729c5b5dec1184e0f876a4dca3fdc6230ff536ce31c86371885355e37684f8896712cc6ab86891ffa59347704d5789663b44b268fea939327247728ee906523baa4c7cd57131e3cac19690cc9b4705acb534d8ba146396c24590989aaf263c19583291e092c5e31c863d162d350e31c95d519971b84c73498fa1823c74197913e93070a8418648e58ca658023ffc03b007e00e46a145e38dde085c27c98c513a114a62f185288b6f014471641f79e223ae40aa8ee8806f108401b8d8b1cc607dc792453da6924562126cfab049a260c7ed8da303de1f943f487cb0b6e3b0429e8f428bc703ec6d945299b6603fc07b8d9286b73944830905719961a246c990731f0a03dc1ad85e311c900267d584290012501470780371a310a4e7d58429270e1eac1498d570a5259047c847a7809a012c00294828013263c3d3800922051e9e3d385b72a42536a3dbd4d50ffe1edc8529073048e3e4a3ffc7ff1de141ae5a483b317c134e601d803d007234e282ec1b11e79332e82e907b20d63be41968ccaa8771a247b3542b87021b528e8ca8b05e62a1a74dd7af1d3649127bbcf770366413a86fce3d2856419634491609ef7025c24e4e51a0c2415c8328f7b1b1138967128e508a5314a411f824721bd44a68e8912893871b1c4e14e2fa88650b473b8e2f035e06dc7ec542da9a6396aa15cfe51c994f46080808f2856546a9a7c9d90c6507de02681551fe600fc22d974a826707bc3f287cb21fe07dc099526780fe181438286770bb61bbc1f04e21a1fe38828b5c3e128aa506a7d9cfb320ad388e0268e229ecb5e0c71e943d21ae3d949335093836e38727d9d09320c23ecc7c95161a07e06cc7b751598d0616fa8aac48b22b139de07d8e76a2533fc471d81bb1ec5415e82b8ef0a13f427c73b41f7865607dcb3950f1836206cc81850db81f6656a86bc1b32006403c9338ede9ecb0cb47b24e219c4204ca7d5c159296138967128e7b036e3eaa86ac2ab05620a7c2de96850c65430e3a4877d21770dd436a5095a12a42647c28ef1285a429284ac6892129427e07f943a9e8f0964a1b4f439e861a247a35095a7a2106c84f4f7b81f23dea0ffc1ff0da9416611f82472175415e77386891df13ece9e886891ef50d6e8308ef120b20cb41ad49839f663c748b091552182260c6e15055afd23e561ef84149b47057c7ca8f051b46435486d804d022203d421282472c7d3e6e3cf93432a393e4e84988e51f0939ae16f83db212d388e027804b1c45369e12090548a53430c120916a80cf01ac03380fd047e091c86f8f9b21ae369c735968f035e14a2792cd55006e3e0a783c23f048e417277fc04d2251398e6ca80372129015e02b824b011138867c98f91065e3eba6c3d4cf1b0d27264e4832b065a415a6abcd571e4a090477f4d57847e091c78347ff9aae3bd43ff8e051d7234dc77494cd1df1355e07980fd1c09263e01d88e50f4e0cb47da8e271ab2127c025934e8f4f239401d8d571c423e5c22f804b131e1e9a3dbd4d521e243fc3e787b71cc6537483b8d8b093e394a731d0ab1cc6127c6cc50f1a9aa43c470f4f9386560cb47c953ef809638ca8f0c6cb2cc1389673d8e24932f265c74c9091035e3f4223fc43505be11fa894c04b1c3d448e0ad815d22cd440e01d963492674cfc4994fa7811a59ba788c15b02b205447be453d884a55421f6c42107d9093678891292246440c8f08fa682ef05dc12689cf0a7a0d9296bc05325ad4dde07594d500a602228f0c24727dd47469bb81b5036238728e4d1d123c2107c8e451d18852106c8e854dd8852091c4724db3a9ba03d407e8db2a9bb362407c9064a453276491454d5a9aa537407c80f31a3d53766c980ed1cb5535607a80fd01de34a21f8c9d109f204941f84f7ba0ca41ac7bd842911c9534e7c281bd214543c6025803b1aaa3e347c48f7d0fae056c87854cd893e10a40268155048e4d3a73dc1af036639eaa59c45f2d6938be7178ea32d5e3a92a58c15f02a63aeaa50c3cb03c5527e0298101011139dea8384b31ced526655183b71575520e68d8e2f2d6238ca955c1dd23b20782728ce511ef606f483451efa3de2aac55b8ab123f64aacb5045bf8b7e2ab2a3ecab70bbe2acaa3cc5ed05bd51ce9c486df2a1151ae1798b48a8873bc476081af1c21035e06b810c9f0f0554765465f8b62197a3e8c1591f0d0d6e0ad87d106b550f67018ecd035e3adaa1dc0f11cb550dec628088a3bb01642168088a3b31d240a4877d2b053f6e7a891d923ba5abc7ed4e2d809638b2665cd9901ee332a09fc111027d332e82e8f8d1b3208f41428ccb11c950be10389d0a85b107c47243e193e610541f084f8a85758dc0724c59809a3162a07cb0705e62d12a04c04b28121f049a187ab0f3e00fc6a15409ad4a34d27f2c1b7035e) (ReplayFast.packedGroup 6 0x7b43f4880b05f2093437185ab10824d9446588bd12f22eb4b7f8c4c849b2f745d3861d188504c65bd8b7916d22e0436f892881a30d7c0fb8067143e263c4e480fd2c9a1fac2148ee080cf36341f0898f16fe177c5bd4037801207bc91585390b2a19f434196312d46126424e8705127a113405e807f01d6042401b955300ce59dc0fd89d92c0e1bbc82b810f2cbe1d24377961f10960f9c71680d11c32437cb2684b31db103461f08e2f23de2a3c1c98aa2806f00240f7867d2d46127422680bd021201fc3118537127a1e3429c85950d060aac01b81310c0900de29b893d0e0a19f424e878d252e5a141d5852701d61e3429c993129fe07743d38dea801307bc004865d2f4100260f78009006e1c14341853b0a6e14e4126935b055a14f4159950b2a72586c06885e28a7b096496b42ad849a4d6c33e8749055a14f496b824b2f5d14f6159926b2f5d0ab637786572c3e5be49ac967b04d224fa126c4931b0e426201bc00903de00dc382966103b251ba01bc70500121e3429c85370a7607bc2ca87490d060934156935b26220eac29487490cfa0a6c69c85dd2cc20e3c91585390a6e120434195db293a0ddc1ba928b0e42553430281f7046614f4501803721ae3da43dbca472c46287a01bc1f71fea00dc7f9453d8a52147c9cb853d1182245c3db8ab109762aba48bc1b31d6d1ede5458ab9151e1edc3338d428f6f31b455b8ab315562ae45478a97155e1bd42d0894f08b6255229ecf631fe63fd4026842100da217c258845b122d0ab62268493283617bc96b90730ff509360f780090f1a16543a497e926220ab424983ab0a52598429c867d0e92576c1bb837525161cbcaa6853d06b609345018f7721ae50ea29ed7550a7a1a247fa916128f900260f785390a6e14ec33e86830932127438298c5089a002484c97a904a2019c044967705fe54ea004c53703de1c143c685390b2a00241d58527abb651ba004c67d093a11343118499127a1a0c00480670ff6149c098c6ef0b86134c86183aa80cf54e42f1950a801309ec3829677127a19f424e94d509021d24c9883ab03ba52741ba953b06be553494b81310f6e280cbc191611eee019c004413186be077429e8131118250f4a3e4131a69204c277ac4412d4538865248a35143e52ac50c42c3858638669a48a029bd70b0c7d94da7833636026cacd65032a3b126c9cd93034642826c3d35b09325ea412892d6826314f40988f071b4d04c63ff81f71dfe38ec7b18ff3084a502498a87ab02221f3c3e081312d4a361a2d9c5b3091d353e6a3819d1e99228e1c983a117c51dee0ca81991bd50f867c98d8c86b30cec1ac42c3a1be280a0f7c53903dd0a5e14c82a90c6507be7ed81ee8527008c0c441ef852e1d24341853b0a6e0b0c3ce81ef0dde195c1f082930e0a631433b97e90bde176ca1b877b05720acc13790728ef7195cb3a80b92df236549db88a326b10a4e29b81ef0dde0f8429d82970e0a631433b893d2fd217bc2ed808902124bfcb7c926883df0b0c2ca85370a761a0c0f782930ef61c1433b941b13e61054016803100660f7cb03814903ba261c03f80eb29fe18143d38fb31eca280a4c3d10f01791e9ebaa81dd1f561a24717947c8ef71d24b5193d12b8e1dec4d1846b2ab10a4e0f785370d060a6415485271e8507be16185950a6e14ec14b86831a6e1c1433b941b13e610543ff80310066581c0a482b30a4e4af4bd781f704964b5c9bb87b703de1f943f387e90f661f2c3d38e21287a261c1498ed8930f353c7af8f5b1c3252cc7a842c38a6e14ec14b8749058602444c386ef07c21c14c6297e90bde212c0448d9501725be24c3c5370d06261c26784152835261e29d82970b2a0b0c4c396a71df2024429b8ef501723d1caa9846b1346420c124897a9b1b36348438197033e3d6a843d19103323cca7a3c5950e924a7caac910f031a064427198ed2dc93bd614b853b0b2a0b0c4c385370d0654ac77a807f0c0a24f4a0d97af1a9610524c3c0910c5618a43bd877f135e4f44b5381e3130e063277cc2c30a6e14ec084829905523d1c7a14d8da10e3be40d290aa858714dc14b86831b1a0acc7319099135e1c1449e82c307024bbc94583c92a76506c95a9725008d42663119474a1070224b45938f0622064277ac033005600bcb7d83fb0322268c1884e638c3e60aa6c6c537052e1d243418705318a19dc6c686ef0cae212c1028d9525fe5be26cac9d11cc5363649e852728365ebc20a824b0066133c6a5d65f256934de6a58d8d1b2a34dc0d38ef49a97420c0cd8197033e352a841d0830332067469f4d95834a5e346ca4d8d9b1a5e34775507b8792078a6ccd0871df206846cc4fab9ffa412c0cc8ee083ef3eac0fb453d8a7a3ff2839d5390bc50b0e3a482c3082a506c37786572f710a6e14d9458852f1e3414b505782d6476282ac17127e50a5e14b8fdb89aa139c29d8135022e491214bcfdb052e0aac14f82b10a6e1d2434183ab0e0a19dc49e863306ea25ecaa6824f22d61bbc3024fdb8a6e0a5c158829f1e853e5614f977121a93d0e3a497af2fd23e5492f4d2d9fea1a247fe42978e5e0a5a38cc65d08f514f6460853d1eb51c5e38b86ab0e3114f60cc819d1a9d0a9e0ca81991a590a5e3418f250f3a24f43bf877d1e860a5c29b853b0e920eac1e4826d078e0dd40a5954d08f2)))) (q (q (ReplayFast.packedGroup 6 0x4222636c2e127e928560ca8dbc941f0c8401a4a0d81220dec0c44a01834a09347f749f993f23b8a4ffc197205927f60a8815b1f7109ae1358fea9183230414e819d1a6927e67ff81992099270e0d181a51ae90ae632e82b8922f1a248d8480b8c3e62023f5ce77213d1e9e1a0833d22a51dbe7e88fa106723ee23b3c23921ed16ce372876689c736cc2b28db30ac22b92269c2d924f912ae2739054891f0a94bac43f185c24b2a14ec29d1ff10e462fb808886ff16cc24787a722390d6ebea83ac849b06640cf8ed4824b50e4abb40098012139c3a4893d0efa4152019c1890246483a004c24d024a00cc341858f0a7248ac0c696fb001224f43be83c706b6501c377807f046252dcbd74009806604941268683001248ac0c6858f0f1a253c2ca9667127a1fac1e38d37061a2864501876f1c490d6e33e87492b1a212c161d6fb271e09e60c589d91ef504963c6812482ef0de413c827707e10496126803300121a0c09291eb061a052c97c83ad0b2a253c14c893d05b238649bd8c6d14050496126946f001200cc4a785390a76163c12685950cfa1a0c09283ad053205dc22093e3127a1c14c6f83b106b6553c16183ad26f60dfc86b8f6a86ff272450f42c3858628021adcdb707990b0e50789fd13fe0e44506417780120494019894f0b1e16541d6829926f629249ab9026824b0024019894f0b1e14e412685950cfa1a0c97c812508824f8cbd084792ad618d41f384e309a6603c38298df21860d7c14c8a191406352c2ee8177055a4eeca07884728e505de7f589c91429049697c80330a7214dc2ca80090d0605dc49e82c30d8a1b1c3778125075e506caba838b081e09e44fc42c38efa19f44a7858f0e920b0c02983af2aea279c27c86d50cbe0dfc191934e858714ec29b867d0e92043424c849d10de4b54b0d80590c4618c4224844d0bde39acc4289c3285d05de0198009129e09342ca85290b1e14e448b81770586138c2554177a9fe05dcbd742c3a5f20024019894f049a16542c78917127a1df416180531c2a279c50184f907c24184405835b2a7659ea255c4ab1f6536261d7838a9a970f841ad4b1788824f8a405c529212a39421c3c387162e067c4054b179b12069c8334387a22a418c0ce8db080cf0e1c0338d3b03363c3a1c3d0631b120684773424d870e57f42c78033070e2c5c3c6824c962f19f458b849c849b00cc1c3922b001219f42ca894f1b461d243118d4b0926078c83d94a10e0a0ec43f597b91a6e1bbc1264d4b89322c5e0eb893c870f0e1c0198009129f58bc33e849d2ac2113405f43878b2a00cc004858f0a761e341c38da72d362c5c0ee81df01be0f241d680371b190e1e29d858f129e052408f811d070e11e42719244870f165400480330f1a0ebc14c867d162e0e1c3609637062236321c3c0090f1a2c5c2ca80330a76253c0a4811d075e0a6495591d901be0e1c6c6494f8b1e1e342ca8033001207740ef80df07620f241d68299129e110423d86351c41253e004878d162e165401981df07920eb414c81dd01be0ec471045bf8882196423d44b39fca12cc71b4133899e4ad2006c1550019019e0ca81971b6100ce7ed85bf0d0614e4004858f0a6e04cca32806729f601fc382893d0e4252dca0d97af2d3200cc6a54067826614dc2c785bf0d0614e4004870500ce1c84a5b941b00fe53ccb4c47218e4636649f140678d0614e4716858f0cee1c1439081330b2a00242df962f27aa5fa4c6f9699005a00c491e96092e8653fc03382c28e43165400485bf2c5e37ac0f08031005e0f2cb4c96ee826738b42ca858f001216fcb1785392e52030405f975901d600b401496991bd65d0cbf4872103ee4564bc1943d1c7a4d24121894f026538b63c68e1580120eba6f5d3ed03b9369e2728478806f37ac6d38037204d37ae7f78ff9034e35b26dbd7e92f5e08b4170810d10dd369e0cf8da69b672b1c2b18abe922f245c6c345bf9fb616fa6ccd60d12f503460688d988b7f14e42df86830b1e14dc23c89f307f2506a2dfc93d0b1e1654004878d075e34dc58b85390d0636cc18692ef079616fa6d9c58f0b2a00243c683af1a6e36cc6db8b170d0614e42dfd37b149216fc5238a1f142e28a451a86dd302136de1d792ef143236dc5014dd7a22e418c0d98fa49b6f0ebc5248a3d147e285c423858705e6445a6d9c93d0b1e1654004878d075e34dc58b83c9079636365248a1f1452286430e8a34942b0bcc50a4d879fea3b640ca8d7c854f0a9c70a4c6daf0a3daa4a7c199032e409a48bd7550d123eaa45cd60524a64e0a405c19b1b6d1fae1bb83ac8fd3285c1798a188f4f0b34873476f85e6285a343c74910965ee41e4818a8c0b1b643b745e3ad4644a22dbd553093916aeb028034801b0cf40064527809a16da259c1b31d6112ae50183e19eee4194156cf670366403a14ec8c11db900262c78008853322e49be97eb1d9909ae2558ed084bb35cc0ca8ed283df280c098caa307362ae2068d76b1bae065479940099fb6002201bc19d1ae900260f7922b0f1a14e429b853b0b2a19f4240827b0e92002401b845525ea02dcab084410cba4f7405c92d12afe443c029949f2b0218cc1f383db046606b449e81d904ba0a7c14e829904d60ec4b368035021e0d7c0fb80d10bba04c4126cdb31c4104c61af97550262263c4e480fd0d0e) (ReplayFast.packedGroup 6 0x5194a9580bd012a156a8f6c6d325d13e6e0258f9a801b03c400651099b72068c898469f8c4618a434f50c78ac660e2761c56f23d908ee761823b218e08f488453578c72539248bc91722414d3e3a586230c521114bb24f639fe206fc7b15349811a655a97ec46d0fa23bca977c239048643aa11dc24504754b7e4e892dea5d327a41c652d9b1764b7a69fc03b007234fa965c2df04324772958c08701064ac2960cab9155e2ac455593cb151d1856bbc86148bfb1bbc42545fb8bfa17ec04452b1939e59e2955c6230c521a8a951c5f12d85499e9338ffaa53f125cb6a8498a52f10d496a528382ae057475f5269a06206d47255267a1e23dd492fc1b91ed91c9e312862b0d451c7e38f872702d25a7209dc33b0275494e8d781b11fcd48b6a028e16a3df365c9f88d2e9d2f3a5c7e781af211947a61e092e8a10b463c842819d1ba9476628291c582224b228dfc4bb23fd46d62fa87010812508a2e1c6570b85416e0ce90889f3310fcaf24e699cd23e640d7905aa3631b2c27845d38bba174a8cad3710336067c6fd48c19182065c7ac50ad9a9642b40cb8f5ca323025cc618d36a2b31be437d8a2a8e4b0eec8ac471b8e4a1c6c36a5185898620b28b5c081316545665d4948715d544a611782ee894f129cb04510f87862862881c22f05d1439e36e90e6a1ef1b64a4b50e78de6565438850df8db61c4286bd5ad0d453e8e21e85611f45435633192210a9d433609c95471ab6067c6b250c1a2e641fe0ce907e93b7060c4ed50bb960e0e7452150b3a9ee53e457943bb97be0eec55a50abae463e82586c84714922c341ce8b80a15342a46cc8afd07462f8a854ca35142e0e645244293822a0a4a852c43f2786619a7c5d33d32c62eb2730ce6103763e2a850c65125b1427e31186290d4942569cb94fb1b252f3e5e7826517fd424e7b08dfd032a42c26cacd951f11397e6238ba9069e2df2153c2a71cbd0c2e54b830b15450bf60548bdb174a184461c421185fa03ec10843379ff63b7c0ca8d82841b236440a88db26ca08342d798c1066d423ebf982dea0bb3f640d891a09d8f41747634c0997be09945d44c0597420d3c5ba4bd1995e30241328bd296472c8c60296f117a1421e02980590931420e18383aea0f70c8c1bc8ce6a0e7276424e4305878a0c32181c303060a0222183c30706120222833c3c92ff141961dd8be2915b22b446b41e383c60ddc0ee50638cea034ca5148d5a5821d5c46292ed23ee2352830cbdf07722d1a82cc2c92c49415e01598469ad735ac7c74ff3881a00d27a4d65321760eaa16ac2db05aa176a72cc489090a3962438c63910e10b4616882db0c6539cebc48f491fc206bc75642c5a7560b141648e729c7306fc0e08e389fcb26ac97e93e4942b285478b4649a69219240d990929fb711049da4fb399b606dc65d4f53ac5e53ec0f2423b8482091c11d926b21653d367a68cd09c4337cc0d18f529b5338846d492829f57046ca6c41eb81de07aa7d0d7872f1d02ce07c80b29f27092c958493382b224ca7bdc64d2bd13dde079922c8f3f012c3cf489f8afe227a7b2c151291d31b60eb8c6c941b0484506413f82a204fa761c24320b111b60ac8ec2888718b423643e588860f92476c67327b917fe0e988ec802717fc00945bb8c7616ea7afc6532fd923a602688e89eb71baca36480d809e2032107c03d041d27be3a689ee9e9b336c0dc8cd69e8f3d1cbc481b903663f327a4c1b3036e38ca7a3d8ad2151245e48b91a29e873be40c64f3383c65cec08d80349e0f40f42448e488f8b0b2407880cf0f8a0be277fcd5503463ae277cc74d29353bc668f81a31c093bb6be193b50aad3b9e3ce922b2a913b36220910e9d97477c8f49136910f221c2d64eb78dde562a460d0852152069477b446188c2475c6fb845d237d1dee3bd88c0990f321c7768a5d0b0a299a643ca7114f215e45324c7d990e31f42bf857b18ed31f663e8585191d379e94d92a30f0517be2f782de842308440f64d459a8a40f2230c4611bce116c6f8446188be11848da4e5ba15e41a434490a29a5b34b47f542198432396a758d0491ff606746c14ea3949623be520857b147d043608688ee9cef42a4851845f1b2d28068148ffb033e4122126ca011dba09347664a019cee28040cb8ff89cef39dc775824d1e5d39de50090269ccb3c547af86891e9d37be88b91950d1246126c9d0491ff6066476f4d45a01a1a2482548c19a8a06747a4429d853a23046b681a31d99353e6a78d931de1353e6a78195033237ba009c21900251a3eac7868e9ca318dc31e8b06840300ac100908e9c7b3fe482481b31ee5369e6d38ffe9b43646482642938526368271bc4e10b39122e24591c480130024a194da9836e06cc71c4d759b526404c7f4d4b9a9635d477d4d4b8332352a2e1c2170b8538be07980ff1cf938b6c8797f6896712ccbd54e219f1e42c40de8e64979b15942b08bcc9c3303dc07c912a86c70d8c844445788ae0eaa6b5cd6b032a3b2a70ac19b032e35426f5d3971bd65e240d98d949bd737ac0db81b3033238026f5d77f03465e02245c48b1d4536de51d8db3894a28f26d3cf79036641426b0d443285a06546b042ad855a3faa477c8ef011136661cb839b16193636c70908889370b7cb42849a9ac335840d78d2883271bbc32b81929aeb067c79a4d4b834a)) (q (ReplayFast.packedGroup 6 0x1ae635c8be30d72080c0c086bb16c2326c6448ca9294221ec99388a517a51aee35d932f18621be461294a10f4623749138b4a8d774cbc6488b5d0df2257c91346b98406060447386b90d762ffc5fe8bf3180e62d464246bb97b6158c35d8beb17f615fc5ad83a116d91aee2b18b3b288a5c7c5f746b98ee622d44a28c328d671ae435986bb27e215324a2c39b184e313c469c6f5291e2e0a45ac77303022f3a3b9c39b0ee6329c45a8c77169e1b6413183b9125122d62b1839b0df215eca22921b16a51dce1cd8181183a19a44a28b57191e098c1dc822b11a61b6437987730c8a18fc17b88b518ba322c2b88b8512c62e5c57b8b558e4650a410b8f9e96472d6c61c48e791ce080a4a2c94516852bee1cd85631356063a4a2c5850df20e6c90d43938afe0c7c1db923a83032e4c5f18b9318a22e4c4bd8bc717260e4c4bd8bbd267a615c46b920b267a25143ce8567135e51440c08afb1b32184459141818c62188c0c0867506024ecc6cf8b5503ae0ba40fd83ab2c910e4e5c98be3172631444bd8bc712f62d7c6128393104d2d7e59a861116bd2e4e5d88945172636945f28bd917aa1594a398bd697632e4c4bd8da501522f645d8946517a936961d08b689763191459d8be128ea2f5a5c9cbb112f62e4c62bcba30c2230ba5d8cbb112f602a25aac22f11bd251633a874b0c9e11142b489452e0611ec138943900de2d525d8c97b0736159ca328bb10b0a315c2b283ab231d315ec6b8c1497630e6c5d88565298223149aa8ba09763315c3088bb096b722cc94494ca96632d6c3088b3092f71e5c63a482787723692101c827040625ea5b5c87b264e4dba4bdcbe307963f7c49e83b1189a2d2c5d68b81114a181634c88288407209c302820317b23f7c4bd8c8d188e2dac5ac989f2ab92dae36c826317860ecc494497b879618e41cd893d18360ec46148c2f16821b64be5420397b250ccc4f839b0c72080c5d14605904e25ec5b58fdf17be18e45ed8be10c0a2f5a5b5cbdf09962f845ce86d90a8632644658b6a993324f41d8869916d125ee413897b1fbe32646238c21186e0e6c6424c99993239b41e5c3cb127939b61cd86d931ce231491286f51cda0c7c98d9497168539b631c839b174239b45d24c998c720e6c6118e6d187125ee4138fdf12f60e6c3829637188e2d1c5d49465003e304a4bdc63907363264101c31f127a0ec4c6287050ace26bc2618d9f12f6507410186d72489326649e83b10e0a58dc31c8b2f29562d8a456c565115932162b189b50f46233ca654c758ace2fd629c8596979345fc8bd85051f7d2dbe91094a087270e4c5c04827904e2dba5c9cc9904ca2f225b7cb6f18662e4c6184bc7978e325a5c9cb93191a2fe463a8563073623525c9c63917262fd49638bea97272e4c1cd8c85194e323c894c611177d2e4e1cd8c85194e2efc37d8b92994f158c46a4c8587362edc1db86fb28852dbe6198c3116de2fe45e186112962311a5f8c8c526aa2e8a5b7cbd917460edc37d93d2904f209c6288b6f01512f3e5e78ca696df62d46258c270c7252c47368c3c904f209c5f18b6f17e12ef65de8c8497e32fc46264b6f989252c499786f90cc61dc44afc8d7257e3094a508c3a904f209c5b7879912be159ca328bd717aa16148f34b6fa962257e5ef866312be235c95f8bd7136a2f6a4afcf3f255a2fb2413c95f0f32209c5b78c47186e2eee36c927496df0e6c31c8663218e3074a3a8c38904f0e6c3ce89af02fa18c43148827076226ac5b7942f039244a2413c6f9104e1614a218c470c222eeaa21c6390cc64a6ca1288d70d62561a9e9c39b2c964a6a940c6f90ac615eca42495f8df252c44af831f076e510c5c9c3b7063e0e6c9aa92812dc2231437086df0eb22e4c2b293d31709257ea58895f174952c629c86e90f3a159c4d7946502fa461448e925127a152862bc98f0a93f1594492549b873618e494d822b11ae1e845945497918a4bb4465873f0976158cbd8548f897615e4a0498f0a90f06742dd4b6f8ace16725b5c979309e2dbc2b2946516d53e7e32e8918864f222436e86370bbe0c9c7cf54758b0a44624afc6f90ac6431c2bd948d12bd247622784c30ace2474c4295a52bfa509aa21c57b29291a6618c8698a69b12ec2bc94752699195632a9442a15b0ee485654838d9a1cdaa3ac7a33049255637083a10eb6255446286172f6551763d188cf29811316262945ca8e76104a60546d9bfa37dc3b08dd4a8d71bb42b79426a8b350b494c54558dc22492a21c3f9287b1bbcb00543b8bbe52d2a17c451089e50baa1bc18330e550be13a8034a85b0ec44fdc1832bea27eaa11d18d1f9614148cb46a98c761aa2a04c31b0dba4fc63a298aa9ce302ac21d8e70a7db115c2d953e5877260d493853d18e021b9cad5425d84ba3fb284dc77b21354f2ecb48134a78709ccc2c4ffd8db212ec8f84ee19dc2065c7fe53b5845e27629d5c74d20a94e0e1d5824ca6fb0a743b08298a6f70e9ca7453778ac243ea9b9c3a731f1481e21e92069b4b3694c2b45bf8aee16fa9b8c7a113e1416e6ec905b2325234699388d113e14d764158109283e54aa867d0cf22894d661209332a41b37c47a781952145365e9cb8761146f365c51b50adb00a369690692709a97352c85691929b2f36946cb81971a993c4678881e084ef09dc1908206a5d3) (q (ReplayFast.packedGroup 6 0x1fb431192f68fdb1a0cc86830d226a36f40ce901120da0724b6047739c5a57f46d044638ae62fd20c0c79330e20bf20bec01f0b4e060400f82ed17be007c0c08bd702fa183c2318be503022f640c088ad0afe19943b888d911b64d9400f941f0e8615cc25d8be10752196439cc889131a2da436e832717ba1c8ca1482171231118e21f86650e72301c5f48bfd094a15840d48877112a118c4c08c008e7319942bf88ad0ee2236c39c8895087e19945f38bfb094a15844c0846317ed1ce6456857f0cca1dc446b92bf09761ace8ff8bd482fb2f6c5eb86b3135e18a4318843930e605f4a3284c30ae62f945ec8665255a161446d8855112a2f5425287ed09220bc406193b306e6319a359cbd717b22ce45f29465135e10e43328741255a161446d8855112a0f3cc668d1317aa18ec25292311131060600f85a70301186e32687950ec50b06c1d8c2e8303007c160818086e350241a3418185da06046048c468583007c16083708c1f15cc22bc79317e90dc62b986ed06e210263c980a88583007c2b986ed05820dc622b966a8583007c3c982c10ae610241d4941f21660dc460d8c290afe463c2b08c0c86e3183c331837088131bb4c58838f0812306c61786f3225210fc2bf93f711b6236446b8b7713324d9440a8889257e0c6c36e854f0a9612e42b0908b181a247c6154409b1620e3c204860f8b0a4ab446b92bf31e20bf2204c66318462ee425d857b1e7e235c95f920b0a9e2dd430d945286e33074c1c856118150b06160837124f21e4c5bf861116c50dc693c8793135e18a43188ec3071e61cc0be94650986198c376874706360ea448e840918ae4ab446d88d7112a482c1b683710762183ca17821725263d6c772931e8c5b1bcc37d8bc48813635461142c18ae60bb41608c4b168e1bb420485f7871e0e5cc7c8b08881330844138c2c85830b0464994650812507c1c78c930d6510264b6840916862cfc5b78b408813507c1c785f6858315cc376818108120b0431686b3989e309c61988d318790b061c78397198663e457f8b0116162bc41608b068c5b25b42fb8b3d167e10ec5a19223168117de9f28c7d243910260c080a91d860e3c4b689af087210245a093e5079618ec63044098df226ac94c88d7241651c4938836d06362c921e5c263077254620c0c5730dda1e4c9f640778ac24032020c6ad0d65007e00f8be300ee0f2c00f818100ee48ac020840888cf3e4c12c97ae881330c45a58c3b182e2dac1a3437384e2440a1b7c6810e025f2434091b506de39e218ecdfb232606847ae42039bca46b40d18f4080ef060400f922b00ee2f441018f8b186101de37480770d0248ac8da87012f920dbc73c868101be4bdcb60862d2f720c721b7c22d0bee5d4218ec62d0d025d6c06f81dd2c22561403e83ab2eca0a6203bc07717a22d7c8888bac8407080c652407780ee15c429c86e90b3207c40f986790e024e6c9ee83cf039a0724204840f08ce17dc9588738840763246544077a45631446188b4b1876305c1dc856112fd007e0c08077031e007a06ac6d923f61d5c2b18c0e803f010400f8367173a2f845ea86d90aca4f5c64c88ca803f0d9c91580410796007a020c67d2ac215c406a80db1d9a24f40e881d70b3213949c1401f873601046178ba31682007c606404180821b641cd82030c8a15943ad88c525da48941a38b4326362e92101c6f50db20e6c6098b9f181e639c18f94968083311c020863907361cfc60a8b49175630e41a382630cce0ecc21e88772426226203bc203030201dc11580a88407060403b8203045648ac4528bd884571e5c18e822a8407060403b922b04060c7462b82fd0ac6511494083b717550c7606f96c1210e1e5c4cd92a326760c0a115d087133614e47ea95b100363f4a101c9ab079e0e6c1b7831d04064bd459882630cd608acae1863f17810c76915831c86df421c3cb899b1faa487a18ec3cf07360c7457d82fc863b421c3cb899b1faa0eb48cb91770af6438a101c39b168208ac3228c0c80ef01dc5f28077316a0604619922b04065d6c60c831d1879080e5a6922b04c62ebc37e83b3040501de0c0807717be48ac5d4831f076e30dc1b98c2c80ef060403b8bd92456198c1b788d70f422f6c2b1886128822f5497a8bdc86df198c43d4077a456198c03b839b17e218e41cd822b0eb22ca42b185652eb6317203bc6f906de431cbad877300ed22b637986f917f522965ed8bbb17c121ee79f8bda8d771b6449446b98db21bd42b1831b292e5202309c6f305ed0e4e29c940286df0e6c1b78b47186e4184309927086df0e6c31c86630456431c5a1431d8ac612eca2e986a80ef0e6c18e8c3d1832158c25d91f100ee1ac41b6431d87364a0461b8c0f115a4a6a101c2030736158c25d807706dd080e61b949b187906061018181031f1e44a1941818406060435c818f18a230ec618932f184a578cc78418f8cea06040c7831d17fe2ff45f98563136a1e8c46798b5137232146008c070c9617e4ca9431d97b62f642b190ed17ad063e0c78393186664ac05485630736309c4da87a3119e63944dc8b0f063a31121c9c18f030230f20c7c39b0d76158c0c78c1b07262e8a0c7c39b0ac6063ca2288af076e1e8cc728bab15f21e5cb44431d8bf20c7235dc181183a30a42c2839b07561aec8cb4773876e2e9235dc79705f9) (ReplayFast.packedGroup 6 0xcc49a3406796961d0496d85f711b1005e0338017072e007c09280d5137208ae843846281ab209c115908705ee0d7c1b7914701aa0eba1b7cb79174a0d3c61c40d5ae5a035217bd2eb075e1fb2115c82704562df417b83478df218b217bc8ad16f250b4c01422b913226d437c86e1104e25e4c0188c5076247dc4fd98cf168609cccb4928f09421a0449b82f6824b02a4033c3970456257c0338397003e08bc092840e845f19e438097c9045d04961cb895d1332258c5b2406792be0e5c00f86790e025f240928347172a2e340c1806713c65caa1a3c6e1068e019c6468b592b22234a1a3c3c513f630da092c01f072e005c33c87012f92257c1a38125078a27ec5bc4125904e04945b388b516550496413874d0306112cac889fb13d61fb431983b1075e195c0928b62868f209c3708979118a47dc44c86630c720d1c1d889fb319e2d0c06f836f13363c424afc397003e19e438097c9045e0e5c00b895f0be357a49bf85f10ca25b04bfe86a692bf0e5c133801712be27dc5c1898d186527de1d7830d3242446a4c6c4bb0ac6520446586790e7e5d144c6495f97062d346258979118a47dc915895e9373158c4cc8b7f288a2dda4ccc5630dc2520493a8998881f103c61649b5a45630da4b1c96311ae1e844bc8b7692bb26d493a86e10dbe4bd45bd48b5877e5bac456c6e124562de200bc397003e421c00b8463b2d2128417bd3b525ed005e00f8397002e22d43cc82f7015222b423188e312d230a42b189990ead118e33c92eb25a230a42b18463174522b636c86e1171d118e5a08b7728aa303217bc79901520bdc2b19447288a251217bc82701aa25a417b88c523ee257496d8b4285ef0bdc456855d23f1035633c92eb25a2118c06a895db19e2cca06acb431872544c06a48b58cf21c04be4822f0f2e30b43cb8679325e019e033840f8ac6511c3708b7c80cf209c20788d700ce1e849689591116a2e52207cba925b62d1a00bc3970cf2007c34187990e025f2400b822fb2d20f1406f84a106de08bc4ae81e0802f007c1cb86830f3218e400b8c33081e238c4b48c290ac61d644ccc8c523ee25b65d18963a5b62d02207cc330cf24b44ba2840f1682158c31c89630ea623148fb92db1745258e37086df1715103e4138c33081e04941df8b40824b5bac0928b2c881f48ac5df4125a5b6019e9158462802f007c1cb86830f3218e433c874d12da0ebc186884712d2103c2b18759118a47dcc1b9921222e005c88a85930b1e444c2828fa52c3a0524033807d024a04a2207c683061a19e438097c9321a258c00b939b27ba036c20780352aea075cb02496d8cf24b444b69745136a26624c6cbaf0dfa26324dac5630cc62184a2386e116e526662b1826709762ebc37e86390e7e1d64465898d9706243c622496d8cf24b44413922b12c7118c5a1895fb19e30f24aec17f1e66103c9144955923e007a1cbc01f123e0e5a4a2c6e116fd247e1e4893c8bef243c62143978bee31442fb8c31072e17dc25d8543265e3e64612491d96960efc5d649198dfa2552473c6d9309d238e1d083a315e917de1cb85f718662e0c2b1934d184d17de1cb85f71836329c359c3a116ed17de2b190ed24ea1b845ba4397803e1ce41cb801f12d230f21cbc01f12d230a42fb839712d2209c5bc92ad11ae1e849c48ccb0d6630da2fbc8270bed234e62f949f178522d69018ccb163d22b617b8565170a480c58842f785ee5204a768af6914b53b4a6594c1162922664b48c2890f71ba429c85710e460fe48774827871e0e844ae8b790fdb060c4f189f68e7325a461d46b3b09230d2326d4cb29022e5a052c0a50f3517de1cb896918524ab4231c8d70f424c2c607439792d230721b8c8c523ee5bcc5d143478df2509217bc3a307422bda17acb91073a2c720c0c67b05d505f636c8b9b0dc232ba095c07d1e21007e00f85a702562f940958bd905ee007c0be812b03020dc45ea8afd015661c42b9927b17b6187c2bd856105e90bde0958bd902562f9400f817d0256060400f8795025605f4c38839717be2f6c7d18bd4852303e4ba5418197b2588441381810f2a2f9425d857b115a196c2b9874317be2f84c1d88db11b2235c9b292bf0e721aca0c0d87117b504ae00f85a7003e04ac0c087950c9a57a40544181825630cc095801f02fa0bdcc5781812c420dc46258b0f0522306217bc01f02561022148c63d04c20d1c2b0843d01560a42095c01f05da007c0be812b05ed0dc61d492a885eb04a46fb412b83020dc409582f5072f19642ba97a12c5e19e49cd42f5985a303458186630ac210f417a8397008104ae1b881810af61bcc385812b0ae61bb40c0857b04ca118c60985f71612158405590492e5251b2231c663307215845cf437183020dc43858c5686e31bcc385857b06e204aebad85750dda4bd43f6921b02562d1a1b8c57b09761bcc2b998b1071e486c2318b7d06e2304a231c57b0976198cc1d983911ae158495f8b3d11c6153a17bc01f02fa060417b887b003e05f40c082f708c61e4c43dcc470cc630bc37c98390ac23054585975b072e42b45a442f78302196c93d8793188e198c43d975b185e1be45bf82f7169121ee61798390ac230520c0d22b03020bb43078c4704ca2f2a413c65b320d04ae0958b488fdb0e3cc7c90b2830361c42b981812c1649ec30f865b0252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff4abb44ff82da4fca277c07f24ad12860b6968088f719d4b9e44698e0a1aa2106c6e30419111e4aa8072881f2474628402785ee009a204c2090bba4a521f4c6dd24690bde00f82f707921e34b4a4397a9ee42cc5b443878ce64b421a3d4e3058227e2198c3bf17490bd64518b6907362e02179c8e305e909d630f85bc84cf140c2848fc2842b18dc44341ff84ce3142072c4bb21a901ce17b82ed05ee01cc10a940d004e007c198846901ca08ac376960b24f618d45fa81ff072e503413a82f30ac2304c5b98c151822566c5cf42f3868e50343a0838707d22df4616986d05e62ea21f4ccf7254e12ec42683e9185d0e5e6108c1b1f46302a0ffcc1d16f230dc61c93c903fe30d4c9d86690dba221a1c3c74116e630346088b9f0df20bce25d92b7035109d62f68af8842b15cc17b41ff983a1294607412b89422cf2072cc2718662c3c61e85790976582c60c8cf705da312a039c01f05ee009c03980e508d225a43c98795015208ac1cb8573198607fc46d88d726ca4afc095953f0396085423d8b0516f230e4a1d8c34842b13bcab598fa83ff60ec13a8c388257330c1cb8663045611a41a3877111b2235c44492bf02560f149fc86c709de11ec5bc8c39174a4f24b7a412b861a04ac1c3941f2e5104aea0f81fe81cb25a43c9879501ca164cbe78469015208aca0f94e303fe0852072c4692f9e25a43ca830d0f2602a411580e503fe403a072c575140101ce17b87930f2a007c0138469286e0bcc09581f303e21654072817f06ee0dec1be953f0392490c0394315a77246aa06acf231b92068c8b440738ec21d7c11580d5060a4cc418a80730496081c96f4305a2123c5206ac2f103020e5c11580d481cb07c40f994370ec21d7c3ae879508d2039420496b7005205247a983050456403a204c22b042b1a142d5900e81cb07c40f987930f2a11a43a680e529c65adc0148447068e052423b8f5307ce0ec41e296750cc24a6446d936506be08ac80e8e5f27c61022072c5950f261e5423481f103e61d3411586852c3a04d40149969098e498c07284f10de207941f383b10eea0d7c46d9365203a397c331821525fe1022160c0bf0c16030213ad837058108ae13a822a872f30b461b8c2110e64ab213ac57f0af6306a095c01f072e0ddc17b846904ea58bc09594fa84eb0bcc17b801f072e009ca1b876104ea57f4207447bb22a152c2a7856109763032207c7610b310356c86866301aa3b0446d88d726ca4afc10a847b08f210e41f383f90a9e5674c4b4215842a103a13ac79306be09d46cb822f18f91026760959d281d07fe0ff840e872f0bcc00f82f7004e50dc3b087930f2a11a41af83972c3a13fc204850b0ad516ae18691eb279515aeb0e81de8a17397c1e283050a163fac806819d1ae1142e760822f1d6113feb0e8469073a1026b1781dc83ff19ac0ff439da0363fb40ce8d72872f0bdc9be962f03c20bdc3c9876106be0d443ca8e5f003e0f1418297551d8208bc6c943519fda406c0cc8ed285e7102417b427584ea3c8483b81951b8d09d61a88199033a34f2117cc050afe0dba115d869183907fe0ff8215b21a0bcc1cb41ff985a13fc61b402785ee009c00f41299b7e5ba48374067853a0ddc9c9402785da09d40ff8679045e1d34013822b00ce103c1868129073a02a2013c6790e9a0e9c136865b0eca53ac9b592370c661b040bd817f2ebe009c9358449042909d63ca81ff0cf208bc3a680a904ea019c186822b081e04a41ce422b8cf219642ba939b24aa58bcab54129815219ac0948397045630b427fd377182508ae1af822b05e62e7c5b98c0d182a0d3c2bd9106873b0c341a3874106be0dbc5bc8c37160a30a45d28c39319e254c18c86dd073a643446c88d727923d7c674910709fe22aa13ac1ff0f2a19e411783a704da196c968925908921134b24850b081e65a41e282750b55142e3ca82bf2a7615cc33c865b24b2113422483a729ce63e4661817b0d82009c10ac0352cee176c10a9726845f15ac0c197c283ff19e43a687930dca324caf58f7b25761c041178129066207fc5a68af1164e2d1c5a08b43165e2d143a086fb0c7a17c20ffc30d03fe1d0c2858c4b16fa2c246099207187d142e333850b0bee2be41158b9e8bef39443a186fb0bda08ac5b98c0d182217c618c839d09761684371923884570bcc3a180ab196636e4115857b073a2dda2f6c6fb0e862bcc5818aff160e0c642bd84bb0b421b8c3d891fe8a171d0c5c18c19161e646c62241ff861a2de461e8c37160a2e946078c35063264ecc2d87410df6643405585a10dc636744009347097207fa250cc19077e2e7a207cb4d168e2d045a18fa316790e5e5878b0326ee2bfa198c56b03064f7a17bc955002d08ae055843d12b10496339962f273a04a2033c3c501be4a3c03384a081ab60dc4b64067a3d6092c9988f10802f005c1cb801f00ce03544b4822b06be1d046188b81189a2eb461d8b4b069e12ec2bd92db19f2252c46c40d5802e3142033c017072e019c06a85f11891035600f8397002e019c628866318622e045d686f90e8219e4117891d245630ec25d857b0ef22364431890f18861b9c2f6850a80cf1e5c00b8c49002e30c400f8397002e31445c0822f0cf21be43cb8739306e12ec2bd88d9175a1d0418c80672e8a5d4c1d7830d277654ec67790b9222e) (ReplayFast.packedGroup 6 0x3c6c0d18dc08d471304a49419188d65e2a086c10d088e0644932981707561c9c36186a31a6d1c9eb6f98330ff11b266e681a31e51113e78c8dbf0346450a0c8c191088e113c361c1c72c1d1a8eafe85988d233d640d08df68bf7090c82c45d58d8a518a28dc19d033234621b0d4152f81064608684470322113c1b08447021a113c266c5950d8a2574a3144c991a6240a1b0d61d039e1634bed422f8a321b1436984cc801b003480d4191888e0bd41d5836103222574103c9c31da906461b083ab089e0bd40098325020e1e5c1af84c9040e0734809819106de02a42b085631356305c6269175273a08ba103c3ab089e111c08384c92bea004c0f88f5303ca5a8c10394912b8d132622381cf2c1d113e08688b486c304341d582f5204d081e33a97050bf6548a0c8d32b28724ca2086c207021a15444d7410d80261e54223986f0562111c19280130ae2081c0c887970b26583c02a814103a6075414f83af07560df432882b7104e1c24205866f021a175214fc35f146e22b40944211884e149499a84b48323163cb94986f2a5601f492196310322194404884c12c1e050cbdf826d04221a4431989bb07be5e2c6768514842319bc351412982525d8c3f14207853e15bc14f844706c2114422791fd040e004c34181ad099201540a1961d006a1e5c2c9858f1b0e0d7c14c833704d609740af83af0756119c13d98e3091207641088e3a899313242c79526853f0a7cc378446853f081c2c98013064a111c22983370f2e0d7c14f4453ac3a1384208c70925e50ac64ae8446853f22b412e42078ae2004c22396312d4610443b083af05560a7c1d585930b1e078c0f0814306ea0ac428d844f08a24aac01a82070b9a1c24ae842b188221d841d58447064a004c2b896532d46164c0f081e32c3a163c1d782b10d861a44b3a895f30de1304364845307be1452361c4110ec2004cbe083ae882315c4b519631064a111c2c981dd03c2050c20887ed08da0d844a683cf0c6218a446495528823164c22385712d460774b0e80130f2e050c0f0858f0f2a157419287270d221a5cc3784c10d92145484786c3017e17344be897308211b2636086c909ee5f74b3a978b24b25c0c1e7472786be057c39c87eb0d065b0c393898f07160bd41e79013204a0afc33a82e906de02a44568467084e1a8ca91960d222e2354325823b0f6226b49a9498f89821b1c930908f09ed263676981971fd918b63168f228fc71f8c83741918e9a1b240c845f7898217da4b9d575079d25b681488ad20251b0e27b86c32ce9258e0b1815b1e5911b6ae0989a884b11b42124013888e1c54009487d90fa3fa24afc29f056218ca009c44700262576b0e960e92b33b046234955abea22e41c4840d1f79254e8438ff3093124de28b805913c11b1636086c50a31004e2238013120624da006cf731c9240340069004926f111c192991d0f3124ce59793791691247680d8d7303463b4a487c2690b6e0ada471c6f32bad22b6456836e91a7587444548c18cb61964b9448b5888e1fe6297859889171fe424548ad88ce15fc05448ab9156067c0cc8ebc915762247e247f9890a122474e47d19cb2362a212c7d125fa055c75c44238ff2108c8e984252365228e2608ced261d22666b481951d91221e76d81951afd21f676781951add1ce639c90228ff3109c43e45b7a9464f04172415f92664cfc0af453f8a7e16da3d8c03b007a3c02291c7b11efd004e19280130a450d7608482db2ec902d63fc8dee80271e4c2b884470e061304374835d0b265a8c443857106ba111c4708703098217dcb2882df111605040a185310026030427793d080270f6c16f963100265be48ee80b500690646048819086bb0c941ae85238ae61e621aec5930ae2111c38187930a664c3c47086e902860504b0e965105be148c009835d28f24fa2443c3ab1e923be40f04523961a0ebcb0e84472ca2050c37484c10e061c2c27e8765146e0a6429186e703a6219492593431972337c6818fa7197d057e83a815b02be3bca43ec421085246f2439c3912ea1209ea9d93c12519108e211842b236d203601d803f1e891fe673281971cb51d963b2908083231fe44f08143032117d6026804b1c510e462fa83908ffb1ff4775815d21012006027804b1cdd1ff60b081591e591f8e4b98ee88f633af40ca8d5a8ef34e3478183291e3508060fd82008ecb3cb40ca8dd08e733fd40cb8ed88dcf14c426087030a2a05fc4f74325888e4c0c19246e3a28641bc0cc8f188d773b848154661ad5a47f40ea85ec8c1723048c743258f1a111c3058715064918b683c81951b910c9619284472fce24f41d883c9164e2e045bf8b6916f2098c35d45f7ac3a138428c43258f1a0c922f8cc15069e2e7a2dac42712d5163629792f0864b17c419281d512790c962f8961d088e050c3c785f7127a0f240ec83ab049a163c1924467980a308a192c3c907560a64451835f088e5f9c38387490eda13f40d684c12fc6119c3f5858d2a760c94bd786d50b6a542a2c6d0cf1392263c49981ed0fc621f42c684891c81119e943810908cd182e2fb84470e0e1304987853111c21ba40a1961d09ea594433b893d2fe207547a48e9b053211c4a3c45f7927a073c2f8c4470bdb1c1c98745bd81e220322d5c26d0cb6398c84c86328aeb130c27a456ba316141c7e3450b8212)) (q (ReplayFast.packedGroup 6 0x27f69568aae93a3198cb7989d1253102d651b97fb01691ec6c6c87b093f3162c63c49f7a51216a22f1c5e31aed27be7f781b31ed527ae3cc859e93c7532c56249e1a4ce3d8c878925e93a31be454d48f38372070447949c98de6604a479c8f31ca9270e74b95810f6127067638ef69373162c2c48bb6936b1bcc37c8ada93631bcc38849ab935626c40dc81c11c7526c69348ffa935726ac7f881b71c8526ae934908c86bb5d64154835c93330d7c4509145227a450478c913f1f5e10848ec45118a22259c45049958b120f045d1499394060f04514498f8b16162452d47b18f6237824c6c6630cd2297a4bec6c7290525ce55c83a1151d25b6154975892cf5a8c324814b2c3205320f6c15303d90d869c28360914714bc45140e58af6039243dc65d10f50f2e33583ca8a57054c29548e988be259a355c57125fd10c61a584308cf70c0483145478ca226c20c8c09503210de63c9837886e719ec1b9420b8abe4a7498486ab087a1ad410585468e432c5c390417786fa05da003c50511d1000e003800289531d34254452b836214aa4b3c0f913252576079899492ab107462c4001834600024a9c00914892536087814883db06bc0f64937802607d23b5c8c10ed5243e08d90b491e738140d08d1e91db3d1c6ef907f1b99238ebf990d68edf10f435e46938d2653120fcc76f067607e246ad54b0d4d13d64e884f491934bbc9e348b99ffe06d472748ada3a22ad232fce6305664264945821e88df11bc32f48a1951e2adc1a78a969133226437b86fb15d9226654f86f31541221e955953d056d146e8ca905a854f0a9c9c981b503763bfc7a342a7854e146c778426f8056008c014826f19cd1e9e87e87a71fa11cceb0587328817102c77146c98d9245ca400c4c328cd083e196820e8ef7426c3bd8eef034636423fcd467086a13ca3f6d00b1fd6065c76847338dda5034a0b4559805600bc2ac80bc8dcf045485a438793a20e1a35ccc4700262b645748a9315521ae45704201840208c2362cc4717522bac3088aa88a3b1c0c28b86c50a320164399851c8d871bccad98712814322647c64013888e004c05086c311161b9c14747ebaca251e447047b19e7a065484646e7828249b2273c4e7275505ee0bd86e72ca11b0e1af80a080eb48dc03a468b91c602a2288c98d202510c64fe8f868143028400984470ae661f21bcc7030a66529a0fcc34121e5050e2f88b7282530f1413993288143004c22381290fd6015405085330a221cec12c84311cf21a2a050c44700261b0c83387eb028604a422981c7039a073c4fd97db31c61ec40fc837901411ec636187eb08a6073c4fd81cd038e111c009906712aa104c4b646c380261fac36181c705ea0eac81646c3888e004c09487eb028658741d582f5205a0d8cbdf96fd2ff515468c184891d1d0b9680d9013034a3b4a094c013088e114c2a887030a6604a4288873b0e6e071c0e681cf0b9a1b1cbfc82e52fb60eac17a8fe522ed18968b68f270346372a2a8c4470aa2111c22986c30f62114c31283ab075e09b4223801320ce1fac0a181cd039e27ecc7180a1a0a2407c45680a112a51ec622987b10ae260ca3d8c45303e21ec431283af0556164422383ab002607cc3f581cd039e5f6c80f92610da61b1c4e084fd0ae213dc96585cd05ca1fb401d815b0ff20b1449947f9910639f4895912f01e616d23f6d9171265189622987eb038e073c2098624863b0c743f681a7034a35423f6cdd903463cd23f5d60f088d1ec609a857100525ae23b3c36f0ac61d966268b81069e2eb2117c22f039605fcb0283850d9a24da117c51700b208ba312c01320591546009987c899b15c4b51446d85ca3f92229c44700260a7a209c2f529d22c32205c9ff1ffd101e1b18e151b36068477d438787f21bbc27b432592ce243a169c8871fed0b3e162912121d60b3473e42b1832a37d214fc52f0b3d04a629893a8821b02ac6c040d18c4a4dd2009c01301a21e5c1af40d1888e0ac40688595038e1afc2ea859301a322d41588013021a1a6c34e8695088e13f41c387950b1e0b4cb0e81d302be535414f874b0306154417a83ab0c6634fc3b2812901a20b3c38683cf1002439214fc44705a6050402a80130f2a0434205829e85a7163c223851700261e54086869b0d2a104c0bc82d30ace0a7a169c0592ca60eac84183af03c6101c18082d2853f104c22380130f2e0e1c086869d064a4c8c14f441388a6111a1e7c2470ecd0e1e158810d021215c4a9542b1821a0e1c22382b124ca004c192846d079e01540a0961d039a073c342891d0f2e1e544568499080e10342099083060e22e43f18b0d204111b60868387088e0ac493280130d360c941e781cf0f2e1e540fc846d024a2c343f5901288db0c04a7482f50fc640821e7c447056213341c3c4470ff20ac62c982b0845f228411742b18562004c086869b0d2a111c1c3829926fa594c1d783010b1e0f3c02a81410817102c84143cf83ba145c98882d2870f04340098325088e0e1c02a8141079e07843d8962f2d460c1c20388ec879f004c086869b0d2a1e5c3ca83cf0e9a142a1e7c013021a1a6c1928447079e0eac17a8301202611b409287eb894e22b4685450b8212142a1c3d21903be07743d8962f2d460e1c1e747e3935602a23d8c8f32b8d142e2859764821b004c3ca810c8e4f) (q (ReplayFast.packedGroup 6 0x2f823f6c7ed15dd25fe45787a311ba2d2c1e1897f295e1bcc64b47ed8fda2b9a457c54b115e10f46314919a5c2265a35acc69193a2e646678b208cdb022c187c7970b3d022e187808b0cda167c00998a48117022c35a8a488117022c2ae86b50cda291c36c984f119624f41d88a29117b1a6450f487594b2511452747e18af629b235ac013061f159c18786b5194231bc21e87e1195a628c2cf47e195d215742c194b88d6b0c3c2b38c3701160c3c3368ab5188e1f84383930f29164d8c37788751232304c62386d931ea47c446586b5103e22f248cc581184122f6383930f026e5ab41d88c4716fa52f45d448759826518461f47e18fc215f461647e1985a4f34609466d811627aa187c08b061e29242b38a4113d6291c5018a3b0aba1f842608707261e522c9b186ef0cda1604428d5cf147919b636c984f119a5f8c1fe88cb1112215433689d28fc31b64c2788c525da56dc51f430f8116159c1878c3b061e2ae44f58851061e157460b87e109821c1c987948b09ee1bbc6218bad17025bfc45e88951302573c61247e1975a30c49b4887510c621dc37a84bb0afa10f409c850f07fa1c1433b893d0d520ec461287e101861262428cc4d061f0c3c4f585671872159c5d2855d0db2613c465893d07621a645bc430f8aba246436c984f119a232c44a88890b3e1e644d4830f09821c1c987948b26c61bbc4288a9115825bfc54c48518c7251f4ae7885115590c3e4d48aab135210f436c984f118a4bb41878aae935326a42608707261e522c9b186ef0db2613c46292ed3196232c44489d393a6573c5d049d3ab9e2dd4b7f8c1e93531b64c2788c525da4da44658ba3127a0ec434c8b76923315742cf8799156e24642608707261e522c9b186d7309e231497698cb2b9e308a48ccc15123215f46174919887a152c3d188cf12f22dfa451c1150236228a2fbc6c70d9a17dc9b148d38b0621c243ecaef0cc62b423f6caed15924f3456f477789762462045c08b148a004c374877726c6159c3f68c49186e234c5d447778eee21f42b3855d1307260c5d440c9a4ce03244d4498398961bec61b88d315d231bc1b883c10edd234e2a4857b0b062b622a4cab5317a304a045c08b0a92234c2b3855d01ae21f452548bba586082c5264549811621f400985488d9f31443678c1890fb1ba43a486ff02de42da2a4c08b0a921dde381948b261d15262b3855d0a92159c2ae87770f634c843d88663155e2ac49bb8aaa8f632b7c5738aef159251dc3d847778eee274461e857d10fa326a3bbc8bb130630ec33198d10eee235c3d0948116f1260e331983910e230c245dcc5110fb1acc3d8c63928222e0a0b7c16f27e51c7e6aa8f8508ba3e0a367d47b13e11ace46292ed157630cc61e95b71831022e04586678f1e167a045c6e926c6022c00e85670aba15222f1ca2d0af628aa2a4ca4b01af198c05aca41147643ec51f401d802e007400f408b8e7a12e437493630ace1574045859f0f1e035c1698a4b0cc6264c05a43e1a45a5e02169c26b14e215f453c426b8b061624533425d94ee295c87d8a6e81af282c5028a111412284c2bd820a816b1ddc46b92bf0a922902045c0d70b3e1e3c62885670e7a035c2cf878f1576131c36986cf09721ba49b1855d0116565c38f825d031a5494b7d924911220f8c04b84b31ac21a2471280b5070a0e3c4f888c525da199c73a8ad4816b51341ea80b505b6127456a425d9f221924ac08d8713c21a241f0825704d5022e3c7873d09721ba49b1825d2df6492444883e30116025c3ff899f29aa5bec396815f0c721c2c6b0896d2f06109c169838f13e22334462889525da178c33397d115a9199e2a48c3c8bc714b443293430bba505471187ad048608e411f8e250d1a5f144c18667019a399a169c1ff1f410976396878f0e7a1ba49b1825d133e0f444f0425d8e7a1b4c36786e926c647b44cf815f0e161924ac087ff05a6361c12e84270a5a21ac1ea82e1117621f4294804f32450e4634096a3091e12642e682e881af1cf42b3859f01ae1cf43749363133d035e331876d0dd24d8c06b8ad106e228044488a37289a1ec21b8c58330f1035e3b686e926c615741c880d72b2e178c3598371016a27462c189b98b1230a2359c423084a2a6c50089670466095c2c185890ffe0b4c29489d312d5178e4f4876d0da615742f18af10eda513499080b48bc747b44f383b1071e4d5c4e840d787221cb40bc80d687231db40c683d107223c142f143918eda07bc4dc40d78cc61b4c4f480d72492224404b83910d660e3c4ff89f1132a160c2c488c5177e47dcaf643918eda0e44578c385071e26e699089fe87230ec44e888d712e64dc206bc5dd0c721db48f689e707620f541c789ff13e22334462889523ee1e0c4e896f305e2259c4dc80d707212a6e1f091ec8d6728dc7d085890d6527fe4f889ff118a47dc9848cf50df62a6a568cae515ba4ddc563496d92da2aa672e81b7036638c24b6cea9214d23ce56d92ad15a11fb62cf878f18951aee4798a368143378c05081bf036242ba285c6bb0e720a64285868912da1fb2550c2450d412a7ec748a34952728fc2c28a3c87c31924b1983e11a59142e14c87390d76142c34487ec9403259c19b4371a5c20e3ca26837118622eb42c491e886e327fc4f889950b120dc24ffc9f1118a47dc9a2889d1745) (ReplayFast.packedGroup 6 0x6b495a8391035a4ad4b7d859f0f2e19cc13c811b06c20d7c0bc808730c217acad64087885a0c1c8474085835a4ad43a69729010e081433a82730422583c4dd932d25f6021410ec64b07f5084627e8683035a120413c811b0a2e109416f864b2cb653541084205810e5ca40d6859f0f2e0f5410e93f505e60e3c10280a90b06162c60e420581520814254421d89fa5ca43a68683035a120433982790236145c21284b505be14a4325821d06fa596c108c96d0422358210eca371b1e2c340df8522810f5ca40d692b52df6167c3cb82ef137627cc1d192fb0d36192c34b852907f602040428087082e4f84996821d084a149c4b684b31c4a34e4a8282450f5a1c34bc143a3835a5ca49fa81ad07aa0ebc179c6bb1b1d0bbe0d6874d0b3e19cc13c884b0236108c13984970c4619ccb9481ad256a238c34e82f305de124c16b986085df19cc9c085d105dd0bce0d6945b329628dc7d0826f07460bcc2c48b0e892f19cc24b86330d36423a211c1ad0ce609e408d84812e524ad42cf87970846188c47184b58d0606b434e97971f8212cc95e94d512da35842159783096a4cd441e44238ce6125c24e8fc1211d0dc621185670aba305c61d8c51087a160c2a58825175909be1b8826e8cdb328c2be8c94891f112cbdd44238116159c2ae84d708462e9461b8c3d12121b845bc4423891e234c2118c18891f06b45d48c4b0b061522211c64511a62ebc0ff8b830d9e1ddc2c08c332b9e309a04ec2992d463902045c09d01161e442cf409d8ace02720a3d729028d027604e8a49091e027433684228d6b291c359ca3504ca28a2336c4c10c9b28ecae78a41258a28f2276c6d927ae23148fb88b310a1123e04e8a490116167c3cb809d0aba123c5258ea3148e178432290f7102e511451f448f8b3e1e5c2fb8a4b08c7118c643848f09d9118e75184628c6b1f8453a44639392291c36c85e127ae23148fb87710cd6118c50c45f79496291c2f085f704d709ac504857b141517de322899321ed123e36c848f1166235c3d093d70bc321d452844ed94aa29d49628a60891f297452d93cd1499104e4c987748743295453a93a314d902760098567091e25cc04e848f0cda022c1d0838f0aba314461d8c4d182e1bcc2c1843d0a961e8c46e94af16961af41d890650bee4fe21d0c55d07360e84054841303de2f6a209c55d07460e3c2fb84130e9a512495a88a3137654941c283d525f65c0c31a8b0525862c02209c38f0ce6104ca2443a187422dfa247c567091e027427684c115722ac465395cf155913b655d848f8ace108c336809d0aba123c254cc3b189a305c2c1843d0de6636435e448f891e303c60a81ef8b0607ba247c4c12982231497691f72e2630e437998292b9e3072211c66d0151104e4518278840b08145918c1c840b07bc6538c2283df1bcc36c92012e2505f62c58c1a828f5a8c05f80c10c9200a403e814681432a1c1d18ab8813b159c050822b011619b42b3859f013a0284102855d02fa0e3c211841303dd108e328826d0951104ec5a899706e105f63368567014215740be932087a72a9c5718265153905f64e8817d04df326c2be8ca8840b08ac0c6826d138e5bec328826f19ce492408a811b09ee1bbc990818d04da271c850867309025bec10296a32a5653fcbc1836f0b0602a2102c4250ca21a0c44387ff06021a74b498423155253542598d61096a216c43485250a5a16242be8505193e31ac4f2871f0bc2543a050c09d0116159c33680a109da0324247838f03de259c1e940c981920e3c4b9841307aa259cb7340c98ace157406487ed0d6a26d432688f30db22d6c9008205159903264b3874d0ace157419b90292e46499c1ba80c90d6513b6328818d256a0e464dd866f24b10286045809d0b3e159c33680a107220bd424743d3866e5b9cb9183d324cd123e1d59028872315743a6854704da0e341c5838f0d66032419b96a3091e5b0c1c883d481930ec42ae84ed09b25c8c36a86f10eea235c95f80c90c9a2b1c56e91bf15c9193646b87a10f4a1932064c3b10eea235c3d092bf019222bc61d40c981921932359cc5102fb05f43598756814319cc13c84c7022a046c27b89c701520284b5197fb2a561264b6194ff0b9a49341ea92c12f06270c1e1893281434b040248425101a19cc328818d24b209b44e396fb09021a0c51b920d110e516c15083010d3a5a4c050842329aa4d64734409d8116159c336855d013a06341d690a92052254456a8c7d265e227c36c88a5118a4bb4912820517da2c649088acc92a342a41d6818d024a0a64b9189ef264102762b3866d0aba0274586897f12a1266656e857b15c925fe4e8932092a3274c64d8ca90afa2bba35acad30cd22b4204ec08b0cda159c2cf809d161a0ebc814409d8e9a1574b9486b5013a08ae1158ad4840b511cb898aca813b5ca42ae89eb03162c344f4866f040a1a6c4d4809d15a62b748768ae4813b025c4cc945b013a25fc63f895116b926a645288c525da47dc95789a9159a4ab456b49a9812e52b44cc945b013a2d449568b56933342ac51b46b5adf619cc4d48279022a046c4f583af04422c344f489990d6a0dc42bd8adc9333229446292ed13325c4c2c48c5d19162c6c6678b8884f35bec13c49eb822a0ebc51b49e998a2274e35988a493535bec325943c932f0e6c5ec8bdb288a)))) (q (q (ReplayFast.packedGroup 6 0x150c29d808707b9109600982750a5e2aba13ac5430f1a165417685730a7614e42978221835a021c0a3c1ad0dda1d1c1ee958104ea06349ae96fb11224d2ca5f876b06ee1f746ab90951ce627040a383f929fe45ac0cc82211cb64e545be4275835a09d46c94423834e067cbbf43dd9d62490c9cb43bb8e8e14bc2df95810775005e17b801687774bd42b8844111f21274b60925b0c4e18ac73597568723004c50c420582ae0444aa14087810e4c820f7c6792c2905e6042839b0ace15c4270817903de0f742ae85f70e9e1ec44c141efa8de1574a1985f71b4e0e446d44179a86605e42b8856707361d3c2ae85f712e608120bcd433010a13842b8856728de0e6c2ae81ef07aa17dc6d496a302f107be1dd808509c215c42b3946f07361574b44814703de17da1ddc3bb01090f760048ab4877751bc6d343a3903e0bca05aca4b016a29021d0ca9314950dc61b8866c86eb0dc41ba8ad8873714e40424391ad4607ba1bac5890af62b821b8c5830b1232320bed1af212206cc7e8417b82fa05ea1b0cad5113e15ec2c18aca86bb194492c4331872a2e72183c9d9318e00d2179c6f7297902162b9808485df06ac1ea42dd80fe0944c0542679792099c2b542798afa414213ad7230c9105f62c4817c84bb161455741ef82f25134203417b9866161c6134179a12635ac0df9290828318e4c47412587362f8206bc74d0dd24e9c952888a81933ecc66840bfad12285a05aca45322228f204ad2cf145102162b880848117160c0f792e5113a2eaa042c095010a022c1f3855d09ae02fc2cf8a490f1e291c98180b50db21d4c466884f314a28ec49a8850817f159c04280bf149228fc5208a471ffa28ea05fc667012902d631c864514a5025604280950d6a02542b38085149629242cf87970aba28ec51a8a45148228a421e83b7153e60fc46b86af257e153204ac08b09ae159c042855d012a02d413c8a4b139202fc52b8a7714de09742bd84bb21da19ac9cc8a6314321e8cb9788dd082502fe52589c9017e05e446b8463082502fe643826b0c6a5cbc2f086d9143224942f140b5812a022c27484eb0ace02141f3855d017e167c05a88e1111610b416f81410fd64f4427789cf113609d443940b58f2e292c16e8a4b1d461e5c064972f143219ac05a40c981ae29445398a6714ba032467a40d7931a035c3068639282629aa06bd2c31176297a05fc08b09d21d342b380850aba167c3cb81251496035c52240958116135c2758567010a15742cf8095017e05ec13cca4b0c9a29220bdc17b08c629220bdca71150a296453c8ffd150502fe3cb817b04f202fc16eca7f0cc6097205fcea305ba299c37c80be85bb21c4522427994e22a1452c8a79097647c43708a26817f02fc5398a2113ee4c2205fc871291a289204ac08b09ae159c042855d017e025452582d504f2573c50342d58de61bec5184279932609e452b876f14ed09e64c98a47290a13b45284095813a02544e4827911ae104a13cc095257e05e44578a7682f31e8495f83a10bc21b649eb40bf8ace1d3427480bf11c21c0c44582df10964ffc9e840bf8e1613ac04e92e1084a02fc525899323423cf48d38fcf02bf109c296935121fd02fe3a683810e024e7a04ec2d304d6284a04aca71150a296453c93cd15050216009808b09d2135c2758567010a0274383859f261e24f40af877f136e0474bf182df07b61d240a2807d012a0f34ae780bf018206449b3409586420dd401a8299012a4a2c060415f82be0632098c67d20e502762b38179010a167c3c78791011613ac04e81311279038e0a6814b005201f4071413193e606343a4877d0efe0f342ed97e905aa0b7421a9539283616c4319819105321fec1d6409d8ace06343c7879109d609e449e81310cfa06343a483cd013a02fcb51894f06ba49342e683ab0a161ae204ec49901860eac04e427992ce02fa0bcc0850b3e1e3c04584e909ae13ac0bc4211837e3df20bcc179127a430c14c835f0a2105e649e815f8e921df4a1540c9a4ee24d2042c08b09d6159c06480850aba004c4b98ab90b3e1e6434183e702f22334465884f1112081427e889906be22840af8abb156e1b64388871308561494435885d15562ac465386452d42634c25e420595760844102421d8cea61ea108caaf288a2ac2102cac5152a2b8c3208ada82f353044f140cf86622d0a064c013011613ac2b3859f0f2e1c2c04280c9031a04c455d83ab0e72027481287fd25ba21949a180f307a24084c6683bb1556129406740c9811613a42b3859f0f2e02142ae874d12e62aec064812591c2222c16f881302d24f42064d32101922ba45708549175103264ff887c810b06b4045856709d602140c680bf2d460f444d540bf87560a62042c08b09d6159c1b8874d010a02fc328826d024a032433a83012e06548c1ee81912ce20ada064c26d0b3e06b406483d513560e3493e908f24c103262b38797035a15740648c7d15aa09bc0f789b8824b09b4328874d035a19cc2a390a12fb611241ea830111c502fe3a681250cea05e405f80c12fba00b4040821c824b06b409283d5135650fcbea4125824a05e61d78298810f06b44bf8c3d0afa30ca042c08b09d213ac2b38371035a157495a80850ca209b404386750602548cb3882b7056a5a8ca2d82ea810f0dc42ae808b0ace13ac27480850ca2) (ReplayFast.packedGroup 6 0x152e4e28a3a86db50cc3c7854717022f8c6268bad063624f41d8860506d9151e17a8395872a2922295c66b31d514a6aa0871a872b0bd41ca851686eb162c33480c706e9148e328830130ca07ec15a451785ea287a148c45d0521142e6208b7b069e2e9a283c243048e1a3227cca4b148220bc51a44eb812e3e820cbcffb2052065c0cd8edf1b06522c266d5810c9112c636091b088eb106c98b446f884e55ba0f7c239067a470a0f1c2e103f65052067c013025d01660678c3c802300442ce8059225e14bc0f140598a3e165c008c059225e14bc02c912f00223eb40b596a72021078e0088fad2d5240420e3c15d0a4901660088fad00aa147c0429011002b046c0e39456802344ac0f1912f084e07bc73e801120da142c2ce808500b2449c28380152591078e0f180111c6d07be02981e300221674270808483c7004483680fd0a163c5c08881e3142a59320f1cf1708de44bc008859d099a0044808811120da03f4285964d0022167489b84b10a12449c21784fd022241b407e813719e2065c88d81ef03c60df41bb91210a5611d4a95910b0a7253fa23ac56908ea4ad484b41ef803e0634bd181ef2d3112c6008906d01fa054c28596bd116111bec2f8011802240421efc02d07be261a04ec4552d4500468958011224a027473e8e2f08de12c42758f17226e165c1ff91270a5e27ca275c46f002213ac89244b188de004489284b11e2e13ae2728596896311bc89a912b013a39f4008912519e2054408885491b7a60cc2358473093a12642cb862b085a0f6cab1446f813a39f40089125225616442759137225e3c5c0de80cb8a0a109c8e2409da25633c408181c92d8e2594aa48dbd09025a4470c8f1702a204440659127083606ac89a848f013906ae22f81a309621f34097409da256032c893841b0392259408196911e2e044467896c71b7a04dc2c8818d226e44bc28b930d0a12027496481a1037e446c1bb9120819707244b281032d223c5c088815119e25b1c6de8e192a921a042918011224a44ac02683db092644dc77380cb05be4f3c9b384f90b22063489781ab0a0a16d446a846f0b7244e412090bc89f3386489591350b2e068c0ba886f025e08cc2f787cf262a10a489c40cb9b7a15c489a987d034650cc04e40118a8e3c5c0a8912b0a5233c42a580112d8e36f470c8001226a164489b84f9225d0046895854b0a52108473e8e2f0962216c42b883526860fac00880cb037a44da2a5c4812a9239f424491368a93068ca6487d68a8f44dc89585290842149c73e8e2f037a1224b4f452988aa1174c198dbc8a4f04540e480971dce062a102c50504090e561ca8a348a17142c7d681b3226d148e67880392b0236f2285c1ad226e06dc0dc8e7d20224484a45850b02364ffc04b8f17221606241bb911b0a230cac50f450b99e2522cac08a1489f31414cae44ed8026493a274c25b1395135e26b8e8922be121c8ad44d789ae3a0c2428e8489af12248aa44bd91fe38d225ac8a122dd12ce0098a1e860719d418186a485130f544de82e882df22dc38183930f2e18849df82890dd21c0c299816f26c50e4e3cb839289530cdca2d8a36892f629c5244477a9320f041da8be488c70a1c0d095be889359d491e443d82720bca218c53300111096042859a87bb130437689b686eb124442a96e286e31d1494243478f1a5572149c0850b31097638186e909821b5211dc5a10bbe225a111c79d0fea159c149857484430dd41b88aea828f08843768573028e004c3b1865b2c164f3c17685370a7614e429783470ee65cfc0fa825d00fe03aca7f810322d637a41118883047613941fd82df0c4a34e401881331aea4724af0904120a610c499943478cb623041a3425d84421bb42b9814700261d8c32d960b279e0bb429d85390a5e1dccb9f81f524f201fc081916b04465b0412e822b00123194561858118a9097676590e116250886176852f12a615cc37681470ec6188c9e782ed0a7214bc28f89af14963a8c5228a4729fa290a0a3c1470f1a0bb42b985390a5e147c12e8220877710fc07243a1939229c437a8a8284bb09740a3878d0b2a0bb42b9853b0a7214bca3284c30aaa3b0c91594bf0d6a1f74b948377148a280c51d8db70742417473b425d828e1e3429c825d12d21ad212ec14704ba290213ac2091eb509760a3878d05da14e4297851f148a291c5258a3f306e23644448a1f07d228a2110ca41148a291c5258a3f1d460394a7e8439087a290c9f18a3a828f004c3c6853901521e342ca82ed0ae614ec29c852f04ba088412e81470f1a165437685730e8e14dc29d85390a5e130c2aa93db1d8648ac1b094bf0c6218a427c817b1b2e4d74ac08a0d2e523e54aa687dd0b960f44abd87e31d2d0976297827504ba14bc13a878d0b82021a1b0c4c32bfa155213ac539156e051c13a85950dda0bb42b9851f156a2aac558866329fa60ec9ed922b1566236c3118439155a213c44a84a523ae521c851414784ea1e342ca82ed0ae614ec29c852f077651941158147156109d63c6827500262aec297857305da16543c68275084a0f7400984490cb2150c1dd83611b26139423b843901ca2ad2224cabb155615ec2b0904887bb109413a85430f1a0bb42b985390a3e004c0c696fb0fba0f74b9483bb0caa2ab455d8ab3156e1e1455a43dd8a5e15cc2ca878d0026)) (q (ReplayFast.packedGroup 6 0x163c22a80c70b0e28fc35d8a40818f031c49e83b1087619942488a47145222f4429409f8876115451a823b143219fc38294332c6e163c35e8a03147e161c3548877119a05dc524849731ce47ec36b809f14e908ee31d893d07622924a558a1e815f0c5c05780c38f1a59aa057c60f148e0c5c3078a3d1b6615cc057874119861bb4c7c843b0cca18ec52180c3142e1b6c2ef823b04fe0852057c0af2cd50c5e3768573071e183c51e8db30b4e030e5238a4b018615fc2c2858b148228fc50198170d65030e5238a4b0de610ec332863b116616e446d82f1062e213c42a8895057e12442468981311e030c1fe8a430bba179432992930b760234b6e83732b7e08b413d821a862f1fa450c9373079628d213ac7a1199502be3c68a4a801f013411f832d260202bca9b87cf001e6552134c29332a211e2113c4c10822587428a41db860209a41f941c3ae1a087a00cc0192c7905de2be98dc821b076cc224077828e03643ee86ed0e8e070c15793a5044e507c32c8c93098a223c1c794e104ea4bc40bb8077212e23e408642758fba03640e182af044e507c376838f111e324c3a384ff32a21b342df8077021b08ac08688a12039089e06c93a50fba0abc376861b028e1d1c11384ff02da04d436686cb096207d4018802f2cb201fc39983fb04360e3c3af87930f1a4a4c18b80770b8a4edc3198273021a09d2113c7dd29c603649d281c3028e1a6497892d9054e194c113838f2b4e01dc0868a031142247218bc7dd01b2051c376874709fe05b409a84b103ea00c4017808100fe040c10d83fb0932172494942af828e6474b0e8410838713bc927410d8dda186c05482af021a264c5228a17143e28a44f686dd069e0c64acd88d9128e070c52142af986e63441b78b79160a2e944f686b70dba0c6446c8c35128e070e40a86530bba5d1c199410d81521a2c1af86ed0c365d040a385830386538c08683c1055e2dcc2f8901c855f15843b7410d973e2be42b0810c8387160c1af81e708aa40fc807901d208a03fc72f824302c6109c0e1897512e225ac1dd974a8387058c1a7954712b6255c4b540778dda1f7430d974103ce1d1c6238ab71756291c61c80770152198c0e186a3185d01de30d888f25f230544ac807684eb22b41869321201d097e1af8a0311420d44160839c83b751bca45955e81b30bb406c801304be076c2b9921683b7076c1b5425f8792292a0edc01303b60d1c52541db80260e9c3f4830d00221e4c3c680a881b3004c36783a7142e004c12f9969078a196cb9586cd062e638c1c786ed0e8e287c51482750ec2051c3c9869909e20e64b0e84ff07ce0abc0ed8a4301b20fd213ac0130d9a0c5cb058a1f0dda051c93d8573279e1a64278861f1486049c16f85d30c85097e1b583a70026286418687e9142e287c514863d0cc60e3c00892db11b6200c44a85cf04be09d452146cf80262914be780131432004c36783bf14511b3ebe78013054e507c376966b3126051c3c985730fd228ec27882d523ea330cb2c863b05be187c36685d31bcd1b06bcb973e85bb09b4baf970d05ba087a348c691231d11a67b081a11bf90aee360867f08aa1e343c787910d7a2f845ef8be317b228d436c801f12022a8c46682bb17b648ac5eb858708d11af62c786bc8d8319fc38287808d7b5f9c260852f0e0e5dcc28a46bb898614bc28a948b125d04863c781208adb061c2b6460b8c160f8435cc1a51f41184e502861315911a9634089268d33051c9fe461380262a445628aa50c262a3234bc3b10d31096e61b85831569011612d80448b671e2c2d9468f884e10ac8e3468d87aa4dea2c7c5930b1e0a4a04fc74b099e5a5c9ed84c30daa027c01143f587ea00d2090c5670b2d008e01181208cdb008c5aa429380460a4a181c023060510960118424860f008c1834179804605e2042c02301090e6e011839a8263008c098438780460e1a27ac02309e9199e011887a8cc3008c73c465b804647b232ac02313b51936011907a82ef008c0bb464b80462752320c0231fa918d60118f9e8c4f008cb66460d804624c200dc023003518160118dfe8bef008c6cf43f780460fda2f0c023190117460118c668adb008c4fa43e3804621e21b0c0232cc50af601182bc854f008c4f340a7804615b2044c02307c501c601189de80df008c4ee40558046275a01ac0230069014e04480238ba2008c4894025853a34dc1bb82a68047008c0d6805300aa029c32485990ace4e3a011c36128ca06b4038806f004a008c0298055031607d4324436186c2029e038806f014d0d860d6805500a619249c785e109c20d822f0c8f700460154029806f017a17846f545ef8aca122a2f1c1bb1ee917862c78da88563429c1588f568bb706cc72b45d1802623da2e0c427266516e6331868e8b630b441ea459f8df2601a0f7c15503dd1456aaf946309e6145437782de8243048450781888917122c8e6456b9fda3da40d9901c824b291c0928c4c8733291c1a78a1e86d7004c52242f7802628a2131d8830ead005ec378263002e2912131c36704c50986130839911a20daa131c56b04c61c14b1b859f0c720bdc50c861d0965167e52482f7b0de005a131c56b175a2eac36c82f72fce5ab43308b2f07622e94131892914510bde17b8a288ad7247cc3782f7146915a60098a348a9b2ddc5d1834f185d) (q (ReplayFast.packedGroup 6 0x29e07d80a71b4640b2053c0a7053d03ee0538424819714bca3740a7802a40b2052c8a700fe493a047c23f228d01c607e918680d310a421391990c1a4632031c1d32915015e2608514803334040348cdd01fa00646648057196e018c0478cc502220654b26406380323324034806319b9015e0348cdd003233240318d0100d23374669805719fa029c08092e71a0e01c468284e5198a006466481110149029e0478cc50196029c68340cb80e2341402b84dd19f9029e00c8cc9022201a466e8cbd035e3404052c0fd2c9d023e0388d0500ae0cca034ccd300e234140348cb70a5e023a034c0711a0a015c67e84dd1a0e006466484e5198a04440ba84331a02013403485a501f2068c2a4812f197a1f2408189650fee014c15f8233045258fc6728429252e3432047c0711a0a015c67e84e5198a00ec2198d010032332402680691962189cb63983308d608cc65e80f3011e33fc20d87d30275023e73a89f280e30064664807119ba023c08880fa811f023c00c8cc9014a32f40de8d08814b34040388cdd014e334c03480cb198a32c4b638cb72a9212040a480191992013407c84270b4a168c292965732ba02944324149807603ea047c07119ba340404780fb998a032e35f8cd2814f00640538cc8811f342400c80cb199101c600c8cc900c6340407e8427003233240348d090a0a01c202bcd0100ae168c2d083ec80c706cc68440578292018c66e8375007e20cc0478d0500323324026806900da015c0f18cea80af0064664804d00d220cc01f806d0466023c68280fb198a05c441c8d0100ae32f496b84371a1a64fc1208ce519c60b5ca9d4057811e341407d8cc502e2018c66e88350f6a20dc421803f027633fc02b8109196e0234b5984e1033a341a09dc5a3065903ee01f883300c6337407d808f1a0a20dc3ea88430032332402680690b4a168c088879b042601b409d81e3197a33ac0468cb702120b3467983e31a0210bc67f832d890e1002166c019199208fc11c804319c633949d08cfa8427018c1ba8cdc8277006466480fb009a01a403681e319d604ec67d994b19a504ee08280191992590c088813b068233cc67282d7139a54ec686824119c5078e121824519e654c468640fb803233240268069035e06c46698cbd19f6652c67580fb00da08dc122823d19ca34340f18ce2814f141468440638292029a02bc833107e0064664804d00d21684217886f046601b407980ff197a33ac29e805707c609446868ce519e6018c671414988423402053c347011f342441c88670032332403485050a49006600c801519a50066149816b00325a9c6694019803233f42d185a109fa144c67f84191089006666980a72916331401d801919d6340407f8069002a5004aaa92e119ba33cc68284fd0486109c047886d10d62204495931507d233fc0278d0d0b9a3392053c01919d6340407f8069035a334c00a81d303aa337465e8cfb1a120b243de8f76811f01a429240718a4a21a4b09401980e20a4c0388cdd328233cc68080690b4a168c0b58433011e343412c853d014e32f4084804b196e00e404682131b460524b08810f198a0a6400c42138b4613f42898d0919fe3e9c3e383ee811f05ac07e80690b4a168c1238429011e338c128805325ae042465e8cb7009600e4ab7808d077625343cd408f848e00f41dd8da319a501c6ca08cf30b42023c68284330c1a01c41e58d0d079e09446728ce306e651bcb0881cf039a331467d8cbd065a0b341094373807a16841b983bb00c62122047c10b02ce65046798d0100d2169421383f500ae014c672823304b209440278d0d19c60fa401e888d1126220403687f70f5203cc1148cb7197a0afc04781cd01c10fd62d18435085a343467f83e9111a210cb678d0887d3168438682470856179a1e5c24b00e10eee2898cff00a201a41b9841f0fa50dd607e8d0086e7168c27e851319fe107c201406986e633740a98cc902b2331408981611a0a01a42d185a12c2254cc27e84e519fe211467e437399a6005466481510d7e33121a3cd050b2a343a199c4e519f90c5e0d183119e7a3afc0de8e0c85e345d47dd81bd1d190b9e0518ddf21810b2e8a881bd1d0109fe8188e43037a3db211dd61d120507f6bb380b082831fa452240d981b21a32063d3d504aa15dc1fc8653043658340fe83a9005600bc063813500fa47ac91e880b08fa0b9c17483c51fb5031e0a384f2815f28f4057809f018e292413f8a4a818f02bc52480c7148e1c5411d81410596235c3d0884723f50b2e51e8a931165050611d8a3d0cca18ec38a8141152644620a0c38f04f608ec37980af147a10ec3328db30c761c5454988b30b72236c46c82f1109e215444a88891e1212342488981028201441fe841f01e21774165831114d228e4517896907d2280c290837515410c4622a86ef0cae5be42dd80a3294a398c49f85d68597115450d8a230c221bbc32b82192df228742dd80a30cbd08ee04f8a4a844f162c2c38a70818f027c52580c708aa36cc51e843b015e08ec113827fa58a2902113c5390ace089a11dc23b0afe1c5453b423b8cca08ec46d8855091a0ff4470423b94661dc2063c0af1526292451e8701147e4ab446d92c50d5218a44d78a40813f3f7c6d98a3d015e027c3828677293a0c4450c8a03148e031c2c086a905962922063ca032866) (ReplayFast.packedGroup 6 0x2bc53f42cd8d5645aa14acd7908b635f212cc1470b2d095e18681410021039e07386732409094633a852280cf019c69b424b8d36129a120c6d10c9908de0068e48846b1b749d7423380aa15b2114c01312e5084e3a685aa8083185c0204207883a1a3a0fcc841064d07ce0068f0683db07e43d341e392fa1b1c366860d0e69054e306859682a31de4865413d840e409a07ec2f10622068407acde11a4e06f46ae40ed8cba1d243c8956101da005cac040ed8b1e5e82006c00d00263364ac040cf87b60f7a034d5c905250036009800d326601a2047c2d724f901a66c08ff901ea00dc006948b1ee600e4047802927f604d480d8171208601a411c823f04864014800881b2019023e6c08ff901ea0034a458f730072023c9fd8135203601f40b880e1208601a411c8243200a0b5c8064069a07a054c026842700d225aa047c00d0232043c6c08ff901ea522c8248e3d0aaa033c826800d09ca522c7b98ff902a6013404790351b0200e4297903d08f2108422e8291157e15e455e408f801a3364255871d09ca40d40b8811702323604119903d08f211745628a910a6e0d54029808f0739033e71e90491ee63fe40a990430a0a5af403c40a38faa11ba047d5f929fd01c6299851c80d710dc96a400d853a040c49b829d1dba36040478173123a0684813807100d60032047c29d02ea410c0b380691ee501ae0418243047208fc123900d200a4004825882300d501c607c903c801b053c14e81671ee63b746c0800d022205d482180392386109c81e406b85425084b9997970c3664da006c12701460a74047800d020601ac81780712086033c7b9811106760d0448e900502e6273c20b95050d0a1c2c25640cf824e028c006829d014b040c0e6992480e30a742ca904c80d70a740e880ce801b023c09380a3053a392407e800d00e23dcc03581e280e3073c052406b82a2003472480ed0096023c3e087d9116201ac034904280d7049c051829d007640f4276810b29fe4034398806b2fa6412a006c0130146049c48e829d01fa0034b158f731c92023c0fa8175208601c43e081ec80e30cf480280ed0096023c01d87d92a5a0a54038400d8146049c48e815b053a3924076804b011e00ec085900d207a07cc035813d200a003416394e110fe13f43e080a70f56410c20d8513207104f609380a300d640f40ad8e4901da012c047803b03da04f43e041ed9c92078eb528f07209104f63d59387083601c6038904a81fb03f40518127053a04be0b9811d89de24da07ec0a3024e40bc0478e4919b20a7448e833b06723dcc802816701fa01fc08581f3201a05142fd82c9005e047408f8d4515164134937871b0b964a343c4830a81fb049c051829d123a0cec7b98167126d023e07e8e4901da023a07ec1ad024e028c067c29d02061ca40fa924f02ce24747b9833d067640141f8902e811f06b409380a3053a392404790430d0a06f47838f73014a5384289891d0a621264233408f824e028c724804b053a023c0d680a700cb01947b940a7824e028c14e815d0076059c052973f123a40f480682430b69023e27e81ad027253847b9406580ca3922038c5cd207101ae14e8243047a2474aab900080d314148244065837a4122007c2511f2e09ec1258f9d04ae3ed41528fc5065209647f1808324863b140ad8fd7085208d407980fd1c663e240e4963a8003003c000807121110006007806900ca00048c680a71f9604bc79a811102a2508cbfa962680d3344403496c7205901a60078dd901f2461a007c001014e508c0078001231a029c7e5812f1e6a0444034806b019e08cc964808f07ae3632047c1ad0426029c0478fca819f01a4000918d014e3f2c0978f3502a200ec026896a811f465cbfa81bf020640b4bde917680d701a4000918d014e3f2c0978f3502a200ec026896b228e00048c680a71f9604bc79a81510a4a219443387d50f9604fc1a696d680d30004034918c801f003c000918d014e3f2c0978f350222595c034c427230d003e00080a7284500060538fcb025e3cd40888001211201c4007964d00d2023c8c04069800204bc8cb918706c601a4035800f211201c40538fcb1e6a04440a884850a120ffc09e8e930fb65a8c42e87f2811f04bc000840b06c601a421780cf125a04241f1808f21a1033e0348011046e091487c85cd233101a6000908900e2029c7e5812f1e6a054401d804d00d23a4c8c380cf0f561f9c0f6406980d2461c067c00f0002422403880a71f9604bc79a8111084245e4b268001025e13746a54069801e00048448071014e3f2c0978f3502a200ec02693170026084a007c1e30003029c7e5812f1e6a054401d804d1a2205d42c89187232e464c03497f5037e040c816917712ca5b1caa4994b05c2376418e8481002243e407c845f000208dcba59179083610a48c091992ad2586c8a390d109be003a034d197230e029c7e5812f1e6a033c3e487d5116214248c0842f0452280c8cb8661046640b43e493430f9e029c7e5812f1e6a054401d804d0392072c749917701e65b1498a82c900d2446a114c0130451033e0538fcb025e3cd40888151019e280c114c59102ea04bc91f831c842704bc688958106c5078e84480a71f9606cc8cb4149a8ca303209dca0315ba158c2b28c0d28ca2b5a097c0fb2059040608392e9269503ee35f8e370849))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac9d2872906c20474b9f80bd01fa164c0c381070dca06120c3c0fd0297164c00040fd802603f41ea82bf0b2e1e4c083844f1a7e04f408080b512c6005412185f50296070c0c38f2d034637420c3c427030d070e6e781a31e55061e38587ac829746247478dd3230604ae21384891f3503f600985970f26041c09e81010266005436480fd2c0a08cc0c340b5816a445207ec013031a5f5c07e830e820f2c3407d82f4817b14e4385801303ea040c07593a50e520d8408e973f03ce041c0a583ab075e070c2c98685060a0354c98801504864ae41928049062a103c05e91e32f8e3d647f0842700760d6205ec5650ac604ac05e8058838704741a041858e021cda0a5c79318f61a62083c013023a041c103814b06f2021a0a5c11d0a72004c2c9873b0aba07d4081973f07560ebc1b48219029608ac07893ad093206142e686a500220f5416281ed03862cdc4698b328433164c9d34207820e164c63a41c3859e07b45444107aca614e400981f502064e9439483612e7e165c3c983ab075e041cc98837b064a461409996fb0462240c11584990e0259e447581230e35041e08381879206021a083c26d0aae133c2aa84d10c0a18a422887fb07aa0ba40fd803482031a4479881a31ba903f607e8995038206fc0ff8e2881b3058c0ad8f54819f55ac38c8d88817b556cb8d40b7a35606f474a40b59b62068c7874033831a552404b8032805b03ec080957504da0e2c3668323016a02dc363874d10421b4c08380bd0b2200b4067970f0cae6212067c107017a00b42c88187310a08641fb40b7820e09b432e80b70c960ad401a93c10b22061c06785d8816b09bc0e183c502020f2406c826d02020e2c36380fb0e9a1b3441080b50d8e1b4caf340b584da070c13781cf045e07441e2810100260f241c586c701f61d3436688210da6178497884f70aba5ae40168593040e321c1299711016a0c32129d5572ce225f43538252840f14fc24c953b2ce259ea0e1c26d02020e2c19186d30d8e1784aba80fb0e520ae4103865d016e192c23882b5006a5aec0e185c707c9081e07d810704de493c136810107161b1c36681f502ea0ae42c9873708861b4c19194570a32053c9d2874d2b0220842f0957504f602f401684f707f6195c94582b5137a4f04b3888eb04a612641598f2722ce081c01d801121e616f474542b984da04041c586cd01f6041c0fa81750e9a1b1c41092f0820303ec08392e904de03ec08381cb03ea05d4c19826d2d1a040404896fb070e070a159c8a108ce16041b7426f81f6041c136874d29d2512c04898332d8e5a3436983230b6e209c137801314320b3ca2586d30d8e03eca7498330d7e1654af3426fa716062a129d2411d96311a0c3c255057903ee0c3853901f5061e149818704da57341598253070a0e2c27797bc830f0a4c1369827068e163c07d82b30572398cae6818683871ca40e14187a4d60d3412a826f030e1afc153434dab2e5f3441686bf07150d1e07d83418e024efa195ca0304520002137c2550e9a14a212dc4e10109084e625878704b506163c3822081f7573413698270656084c0c282b301f61b341c583850412426413781cb0e52197c4d7970c81f70614136982704261e6419586cd01f60e2a195c2b32b9a398c136982724d61fc2189d1451f5e06f473f42d18002372c0d08f2684df1e642038a29148e2914521868b073225220c2c705030902be0578a3a830b398c0c282b32b9a42641e4826e852f39cc2118fa084df26bcb86960684035e04a028e0103660f820c3c72b08fe13ca0c2d80d28950426b029056819306b4064819681e309bc4cc8aee801f5dd400780f132960d52007c00f01e35dd40c381852c0a133c01a400faeea19547e280f102123b140078fc91aca0684501834d328a39ca007c0f102125dd432a8fc5199a08047c4973f021605cc1a68363001e3592100c39d021303c4bba8fc5199a08041b18d651f920424007c2a9269e0b4414b8109001e0c4a14bcfc9199a19bc14b4201aeea1afc32a834681e30dcc1008fa9065603c2100c3751d8a3ea4bba83831c6619547e2839d1f1208046b282b32b9a398c0d0981d06810e7632a81e711560d1a1bad7750caa1afc1a383739f8a1954bba83631aca0dcc7c488ab28ca54ac03e924286e71afca9f82011d890d56bba86551f8a3334ac08d6506aa0d8e0d0819b1d8a1afc7c443559f8a3ea432a8ccd2b0235941438a1721324f6a1a6cfb51f8a1444762432b9f8a0a1c1958d6486832864a9d834086575dd4a9f8655140658bc73940f19f8a38cc7d483692eea061c0788f890656285c92888aa81e303c435f96b71d8a35940d0808d269202b47ce87b910620e94197960d1f2d0caebba81871f8a3ed41a686bf2d6e3b146b2832b0342287a1a6cf89142e5dd47e2819b1aca5ca422293da868f39cc5014341858e3e72100cfa91c6603c419c803b04f6041cca48fb502b6090cc9a83410d4216f415f82011f390d0620b86271fba109c7eb40f781ee0b2440380b0867730342c38c5a85970b2c7d8430f88ee2a5a00dc30f06761e5c0b9801b32861a9a19dc30f0f2e042c353817324d90ce602693ee86671e5c2ae8bf482c3058499b432d8a962922060c0c108e61122194c1790b390c9e7a78f151e4635347ab8b87084e090c01c974a86235194520430d94ae) (ReplayFast.packedGroup 6 0xcb0e86bf0f3a043cb6093a50e520d84bd0811700f201d4b9f84e300ee47d41d493c50c2615841e94003806201e4009804700ea07d408193a50e520d8408e8003000e351c6e18d29034a35f40e1944d02aa376a003c013034e068c7958ed91c223c74a2681551e6d000e01880790026164c2ca804703ea040c07593a50e520d8408e973f0086122400181a70346117c003891d1e3e113cb5f944d10ae1c9c9a181c12d49001e24480071db63cb4789944d1e720b240e08aad151663bc5554007807212240258163084e5afcba58859048608e411f87b31e163bf4058827b2c19000e01880132e7e04749d2872906c207d40758103008e01e402185930b2a001c69e8d351a92058c69d82430096004c099800309fa16d43ff890d03823504a268d3f020e330c0534003884e122402594bf1a6606f42828003122a4faa003c0132e7e04749d2872906c207d40758103008e01e401880430b2616540d28007123a113c6d78dc5289a109c39382c903823ddc3e08869038e13f428294bf1ab1001e03c803b0062004cb9f811d274a1ca41b081f501d6040c02380430912012c2c9859502b602d46b88d7f0486109c4b580072e9613f42818d5308aa0a546bd95e107b6047c44240b580265cfc9d2872906c2164c2ca80b5048e090c11c823f1b5636ec6ce96d309e502d600985930266271c0ad8079034a00ec018973f023a4e94394836103ea03ac0818075008e010c244804b0b2a02d4a5f80d9084e25ac00387ad2666140c6af870d0d0610546b4916b0cf217242fe9615058503662ca82071ac502d6244804b09fa16d46e88db5289a04ec6ee40438026164c2ca93a50086348c68c8d2b1a4200ec0ad84270486347400381331a365aa427e85b5136624442c181311339010e00985950072068c22f8e031c26382470381630486109c0038e012d5213f42da995d1366162c488403180f2004c2c98595008e07d408180eb274a1ca41b0811d2e7e00c405a80431a5e068c70b40b59e9e068c6f8404380960354182824325721a1400980b51a9a37d401d81a5084e5b64080896b0faa513427e8315297e359c0dd8042816b012c06a83050486004c3428133257200e40d1845f1eae0c9c2409391082a13f42da403180f2004c2ca81f5020603ac9d2872906c20474b9f86bf2c3a04d481f8e4b203a00c46c180490072403c822824302c6109c4b584fd009200e422f90451eea25740b18427030d01e60098593008e07d49d2872906c20474b9f807922d202d435f9048816b079c00997c70b2616548f1842702c637dc898824302063ab43cf93430d0a1a44a268315059221fc0dd80151fc101e600985930b2a011c03a81f5020603ac08e973f016a046435f8079002a061203cc0132e7e04749d2872906c207d4075810300ea011c2ca8593016a046435f8079002a13f40f680d911423c848ae8dc7220a22c43ed87c31d0e1224164951c81b33ed47d48d651c663f5c7ee80d904860b240954079802652fc0c2807903db07040df8e3280f307b4790915d1d0e371c8b28fb509125a940888505242a01e20f6c0131141061619c8f3b1f9a46948a78e95233e4a0c88e803b022206f4282842704864faa08cc01303e604640c297c3010d06160099697045504660098119046e4034817813b8592070402b8aad31de2a2a05ac0130b26011c03a81f502064e943948361023a5cfc05a81f3022e247423380130b261654be196c12f42015c043411780261654023807503ea040c9d2872906c25cfcb0e8135022e00bc3ce810f0f3a164c3948679093a18c41e8807707161e641d797f3043e0fca087c411045502d600985930b2a040c9d286bf0266513405a8481091610540878769020e1542087d9090f3102d605a8f211b8e068422740b5802604cc07580d9021e1a0c3b481071a7e02d48c18e8f2312090c02585c0821f1e6466184f3014f507c1fd404780ea004c0fa8103274a1ca41b0811d2e7e50cc2ca85930f1a029c35f8047027624f4c98810f0d2105560e088a082773c940aa4047802650cc2c980a702661afc3c6859500ea07d408193a50e520d8408e973f027604c435f815532620ebc00981330e524e94b7d97372abe00543c485ed008d0556083844e808f18a433e955b008e135c629413b802604cc3b38131a8ca2002087c6bf00264e9408784c302465bec09882b2821f004c09994672ac24e2c15940a7802650cc3c8878d0b26165403a81f5020603ac9d2872906c20474b9f80a72c3a04d42f68031023206140f6810f2c3a04ec6be8d1d1afe354c21381bd2c5104eeb0e80eb007204ec7b38e1d1ee23dbc121804b0912058c22f974c8277004c10c850502aa04ec0de8e448433004c7238207837a22820aac45f02aa013401c80eb0a0a109c2da8c0d11d2091c1668e4c83db01248228d83207e403c7ba81630072117c213824312aa061eba58a7d2075061680e90190206405c2138e3f1ae623a47b44119a036587400980651141029e009891d0eca228405e9043046e019402594e11dba360427e80a6817b158c3ce836e80eb047485b801303ea040c9d2872906c25cfc05e86bf026a045c08c86e900ea594c38084a081fb15cc12c4075805e004ca2483d100ea03f4118926f05d61c0431786d481fb11b4810407585ea0e5c3c98074817b14e400981f50206)) (q (ReplayFast.packedGroup 6 0x1df43bf858f0f1a1e3c3a485950e52517c04c91c1019e5a5c05e80c11406286451e979914810306001807d02da13cc48e82e5018206444af40bd8eca1edc15980bd2091033e1e383c9274a04cc00a86bf0bda04c420a96fb2c0502661e383c9021e1ca49d285950efe1e442c7878d0e924bc4279811900fa531c08b963b01c2501c902809b01320e2c9ad80cf075e195c16f411789e64e6cb60849d09365d94318844d07ee1bbc27a9249022e55d208cc3c70792043c2ca858f09e648ac39493a50efa1dfc3c681f52e7e0d84081939b09325b0424e849b07b618c422686ef28ce13d434382a7022f606c1d7410f8e521df43c8878f0e9205b49f9813503ea1bbc017916b08b1041e07d8287142d03de8b08fd920ba06bcca58ea481d712e410640d98366354a06bc5390849031eabc8292816b4d2c14b40ab94320cb41bf4095875a0002041c095149501de45c903280eb01dc03a8ab501061ba44828075156a1e5c041c0ab0eda036455880b50afe020a05ac0b506be2284063858f22d1031e1af84b4816b280c03a8ab501b22ac42b180b48187567ca0540ab9576029e03a818f156901de03a8ab500ee063c55d407780ea2ad41768ab90a722adc36c852f155e036403b8ab080eb01d40a38ab901b22ac43878ab900ea0364558852f0a722abc0048ab7288a2aea03bd275140501d605388c500ee2ae431c80ab00ea1d62055c0770155029e03b80a701570364558870f1571029e8fb92ed014e2adc06c8ab101562abcc1b81a915760d9c55640ab814e2adc03b8ab90c720364558986f155a4b0c55d878f27b25fe406b83cc814f01dc06188c501562a3c06180a71195030e55c86d90c720364558870f0ea502ae55d86f301b22ac48fb983b27ee020e043986f155901de2b9845700ee15cc12c878d061501de04180d9015615cc376937300ee097a055cab70dda1a0c2bb941f26e60e3c5438a8f152e228431e86dd0dee1adc55992f50e464f5455680c70bba19948e895b88107020c2d38aba8107280c0418699323a224407b8aae8107036495a8a030dda2ac49a580eb0106507c555856101862aec07b8aaf0ae6624ca0c8cc3150e51f4ad680ab1bf1020e0758ab701b24d2c09396fb031a1a0c5588743071e0dec92883a7151e490c54386dd010647ac10d810715760f745578a97114212ec18c8335102257646708ce9050a32d2083c0d92696280c37680f7155e13043848f4281ef198c06c8ab126ee0394555843f0b7e2ab2075c0eb0e021d1c12e8aaf01b20454a92818d14061bb455886d509b203dca0f83850b662aac1d88abb0ac2167a07bc0d9031a1bb43a386d509b24dcc54384db024e5bec1c792512b2e2a3c4728a970bba2acc18c864281d71bb436692510f261cda06cc05701d6036455a8431024103ae38a8ab700ae443455c86d901b22ad42b3958d155a130c9c58aab094a18ec2678aaf0dea00243ce866505263b9c07586ef151e1afc559947d0ff2085492e8f5081d7509c4f985ef140503660c78056819b1e44311830280eb08a450140578ace015c06c84c30a7220b403a80cd157248ac5568ab51576280ca4597d7155e4ab446b87a112f22a3a06cc075019a1e6419540578f3a0e3c03a8ab5019a2ae431c922b155a2aec33184c301b22adc3cc91190b0a4e2c557852f0822015c096859a81b30e3c03a8ab5019a2ae49158aad1576130c29c882d1406522cbeb8aaf255a235c3d089f128ca159455540cd819a0c2c376856f24562ab455d8075156a4dcc5018a870c7a519455580ab094a10ec0a3946b07ce119442691f70e2a27f2066c56f08ad01d603a80b585da2ae203ac075245611544bd8ab70db22aec55680b1155e1fbcc2140b18ace14bcb07948b00ad029e49e8697152d01d6a328aaa808f232c46c943080631e5c00d873a800f4d84a7a963305b2194440c4003800603f40038003008e01d400981f5274a1ca41b0811d2e7e00c203ccc4d0aca3052018c103002201e401886251e4e0b448b18e8b1b96164489183af326245bc8b3827b22a6122421382c903fa3e6c22e88c9048a08f48ab91712da64322018c0790022040c44180eb048602d401c80311d6602c42c891e501b2477c95c8427075e64c413d80a7235d02c6046803904860c741d7993104f6080c16482f901ee20149a180cd0162117c71040b184863d748ed815b09461a82018c0eb020602d401c80110486220c06c83ab075e64c41be827b0062386c753815b03463abc2c88eab084e5b64350931910860b143448eb50b9a3a846ba8503080900c606c83af071e004400980311c42468c8ed81c10bf6164455d8ab7151e2ae433191d50e1a350a018c27b0022090c0818883091202c47a0815b0062080c2138591235100c601c80eb26660a4434189170062466a058c243016102d60088df31a6237f424480b501b3041c00040b584860ebcc98827b1bca02c60e087c4814f0b243504079a03e004412190410206220c0758ee31c9e361401d81a102b6068c000904d07560ebc2c8826d20a2411c244842726660a443419053206e00c68b595390cae0ada003c00300ea004c08e86bf000e228480f40078026000cb0e86bf03ea040c7bc8e4f037a4142001c01303ea040c01880030d7e587408b8007008709fc0df81c11c39001e00981f50206011c2ca85930062) (q (ReplayFast.packedGroup 6 0x3ae3a091f728d21eba007c00f01f90396259807481874ef439d95c5096100fe2ce909f02a61a7a007c795002e1e4c054803f055e04840078c47185a0da45be836b00ea084c1e0889d02720e8c46c400f82420abc3c980170d1602a42c78663001e194c3758cc3071e03ac043877111b2237440f88630fbe047c03a83c101da039418c80c30692269c6178c3902724a8425d8977068a08e42879547038a03bc0b040e58cc62de45bb937716e6039497a843f16e903b60768a1e823f12cc00980ed8186291a043c08700263a8a075c0170f2602a43318121007e1a2c075929b28b20f0403a40eb8b1e003c661838f007e246c3758653002e1e4c05486630242236c427889501d62c2c5239465245630547388c2281d7236c44a884f11b2198c0618af3143e51949158b731ce22dd2061c889102a5bd4ba48234801f1e4c1af8121055e00fc00b868b0152163c06188db11b2003c9b28815111231042858b7b185603b4389851f0dda1f740758c3528d615d41f38127023d03ae3a0857b097633e44a540c3802e1e4c05481210d164a6c1e080c300e9003e09082af007e005c3c980a90e821a2c2c788d911ae2224095800f025a0e3c1d3875d002601d41e0812516fe2c2c18c80eb134104ae46c888910c6236c44a936511ae18dc3a0812b0db6177cace96ff0b5a1e0cc4790df09662de45bb823d01fe0d4c03a8087097648cc09c89390a1d04ae5bf8c2f187212ec4d0400f81521954bba807525c20f040928c2f0272551ca0f812b001d049646d93652b520494ace412d943e5bfc523412b8272291c455819d033e1f741608d5a8243005c3c980a90f2a2ea433182af17462eac3a0868b16c604845d3812b174a3cfc25d81f911b104ae514801300ea162448394fd024b0f9c28f946a8243005c3c980a90f2a2ea433182af17462eac01f858f0ca61bac48d8a2915f2004c03a85893076236c427889502422ea49159465174239c45cf41219452198c5d29377173e039497a843f1741047e08f8b7b2b3a2dfa08fc11f188216bc585411f863203b41a7959d21760cd2061c013096600fc3c987950b1e290c5228a472b361f7450b403f8f26005c3ca858f007e047c6048cc3071e194c05480c30d6a01d478289ed11b2235c40a8889241604845b1954517390486054861116d25bd42048234823f047c054403f802e1e4c0548795007e047e5f08bab188e0edcc7488d724162dfcaa286b4807f005c3c980a90e821a2c3ca858f1812047c09080751e0a25044f695992b1256a446d88d90486109c07f851f26ca56741f3803f0dda509ca0c84f309e20bf425c81f9024a04ac3088bd924662f52095c97506ad04962c7826882431e4c00b80c2823f2f741328ba6823b0f541c486150c5618c424e4119802e1e62076c6db0dba2dea04ad0a90129030e00986b4814f029c92990b0814f06fc0dc8f8e813f3ec483881b322a101e600a9555084901a6299976e802f01a43c6836d0f2201e41b5809f00f2005c03484b30ad2482446586971279027e17b8079802e01a43c8807917522d8c31c8b9d0db20cc418d809f283901e603a801700d21e442c780a7076a030c0768a3f0bda04dc03c8791018604642c7801700ea1e3403480a7063e0ed436c85172839046632286390c7e046461640ed8db24c9418f83b50dee248cc6d88290c8a18e431f88891612304c3368c3e8187163c3c88069002e029c18f8075076a1bdc36c873f018651940208c37148218e4c6d4041863e0ed402040c3802e163c3c88069014e01d41da831f0db2030c609863931b628ea061c017076a0c7c36c80690f1a19142a3941c814f01d40538bdb0f3a519491586bb25c22f545eb8bd90576161c09c83cd1c1e3f3a053cbdf0c7201d436c893d079a0aec5ea80a700122f642be813901da13cca4580c31fc103b61f383f917ba177ca8b80c38ac628d2053c6f70bda14bc9f3948b17ba13cc2ef83e716d20d3c061409f876224f203cc27d103a0bca020c4bb245e05dc25d97ac802f1e3c0348be10f1a31345d58791188e163c00b8c23008230540768075014e30e43ce86bb25c230bc2c381391fc201e404f40ed9846305421d8c470cca313431c8be101da2d248358a47024a01e4909837081db311cbf3801f013d01063c7879117561e34626806917c2005c61194651872029c03a843f188e19945f08c4d188e18e45238125003e158c02083712fce2d22053c31f0b020ed408e40178f1e01a45f0878d189a2eac3c88017014e0ed408f92f501da31044548b0a823f1e3c3c68c4d0f22005c053806917c248ac61c8bab076a19f418f8c470b1e30542af82611616047c2be8c2f2d5a1af41e6411f9872157c3a4946123564124620877d03250476a4a8a468233304c9f38c3e822f278403a410f80120a4a060c0130f6d02f613f85e31c950266297829280d324f42c783c9013202f43c7878d0f221df403a838106ee0f241e383b10e9201a4060963b1f8217fc07d8141161a375a060c3c90182033eaaa829281830d7c3db978280d3033c03d8e73018201a4305407ba5c2522c08d932d00f6019a060c0c1033e06640db97872916382a067d63b00d2019a060c2932aaa572435c9790817b026414983c900ea02f404c83c90efa163c3a484e70a5e0a74a3784cc817b0264149852f0012629204cc3c9078e) (ReplayFast.packedGroup 6 0x96c7c4400bb29603ea002c027005e002c074802f05c20b8c15f8061009e147c013800b011e546c024800500be522c0148d1522a2447c6f08f3d08c6016c8ba90d3049200ac02e402980160124a45802f05c2009ca8d802928ae051403e96d1066e24f413440298016013c28f802700510186027851f004e002c02493ff005300a402ed8210525016e02d805d00c20a14107404f805e009c005808f2a360124002805f00a2522c07482bf009e26948968df500c6437414295bf0562552482240638092009c028805f000a00bc005951b011e03a415f804f134a522c7ab912d1bea118c8c58d1705c60924b06802b04f6608415895be809f472caaa903a8017038403f802f0092013c03182bf03a606b4013805b00ba017c00981e9311609ecb06800b013a2694822409d80a2472c7a590d9329a456c39791ce801701240e98051207601240b2802f009e0afc0d6805d00c601fc02f8013311609ecb06805b03d21f9441c80e101a6009c0058061134a031c86e91bb050a0fac04e8df481c3147c02481cd0525031e11691dc80ff00bc024804f05ae074c807406380920734028909d005e013c16b906901a60afc031816909d242bc72d807f0e1655c203fc05b00be0bec404883b00c217a2031c049039a009c028909d134a429c017804f05ae41a415f805b00c2017c83c85cd215e1c3407e8049039a014484e802f009e173416b8e5a809f0124027804903b2074c818404f83b2250c4ba893d077e26ca017c04f009200bc0e99006805f013c013951b1b5a00bc82f804f0092522c786819511e900be0138049032e6082013c04f00fe012401382e1005d009e49e80c701be009c0318278818f014406380632075031e02480c701bb538406dd46f0525031e2499434804f018c024802701be037413980c705c2638c1c6832330aa00d4206898480ff018c80340278092009c063802f83b200bc070802930de0532017c07f00fa08c40178214818f018c0279006804f0124063806301da638c0e1874d009223d42498495004e257cb174027892a0cdc089948b01b60c1c01341c380c6014481d40c78206073406341978052515a076c0630092070c076819703b2037c48f94e9128625d44d9895b12420efc1cf9174832f1d34488819711e903b603180490206073430a8041023a0b8496994e08083005c02040c7a8ae00a4070406380c601240e980ec80c71d2c024825923fa074c13795810896018cb568051018e3d2c94f848f233a37b4081827d032a4272063c04904b247f404b811b092a144c063830684fb280c887890a84d3280c48583c111e10966137804904d2074c06f89fb04b209e6818893b04f225bc1dc898884f324ec1df83b3132109be02481d90e2a09a6970899f2a21018e031855a84c34534213914a844746bc75981bb1fcd0886110920f0199086e091938a840705d400140cd959e03320c3c589067505f60fc8186824314e41af40f5862e03d206bc1210c0618042fc83930c4214e406b8c7b02164f0cb4886932d0a1cf2090c731003502de05b8fcc814f029c0be40ed812e4b8a066caeb192a161c641409b8e2a01ca04ac12700010106382927e803f007c004c009147d00ae015809b0536086a010c6ad28fd00260048a4b033a28d40208a4100422914c1b88d70f42482450f4041804248ac0768a4480430084380809480431ad4004c121001229141118021040626bc29d8537019900865208009148a06740908a03146a1d1400b80211452291c37e8040844704841304009802e13f400481211406080c0c682791481080e00b822281db03b405740418db20102090c017024102fe00b8a4a80431bfc01040958f2e00860ce8021072628f405f8a3a8043025413483331486008432081732671008636f8367149628d450b80211451025610184250a82190404a4203872628ec0ce8a3d017f0ccc51a82691486168436f82030c8a1d6c46688c5260e60f45258a190cd25e5405f42698bf222fa05cc4fd027249ca029c0b900a5099637783f90b8618d427842278b1e36a2064c0c900f6089a130c3cd1279097e01f93da84b34784a8842538ac62eca123c64906ee0a5a03bc91900ed091609381df000108fe28f86c2847319bcbcd936d0bae27cc258423783fe056c00042359ef206f4727422f8a7222444164229837a176a113c0c9035a04cc14b860b012204549a58891006a154c222855884330a84093421583b20512109c9ef205103c60bd8460801f003c07840ab801e02aa106c00f0659081e007830c8407003c24b41ff801e151a0fec00f0ec907e600789f88143003c05041f3801e07fa00ec00f0039079e00782f483bf003c58641c7801e2f320e2c00f3261046600781188387003c4d641a9801e2a020cec00f149106660078b348327003c5e94191801e2d820c7c00f1935061e0078c88830b003c6394177801e31220b0c00f176903666b680d91b05056e00783aa82ab0c8c01a415389d606220a3c98f044e29920a0c00f092e2c34a748a34817714bc0424093801e02ec152809306b504ee00b9432826f04cc04b8115031600d4915931d2afa4fd2096c243047a4312095d0510b1e4122093c00f075d04962b18c3c8117158c0454095801e0252090c00f00260eac1ca8000822f077c08b411f85de0f4207ec2fb101e17a2076c5430621)))) (q (q (ReplayFast.packedGroup 6 0x9dc01e82bf251e04a40cd81d303920a4cafe806b03ee14d46439079220e04b486d403d849e004c0d6808301fa17348a59101217e19848a480ff007a08f48388051029e05649218f1a8167638c136827b055607ec0f483910106453c6e0914b220202cc22f86070f76074c0e4885f22a23ec483884af0b0a262a055c35f0152004c10a826d02a60884055812932d2192cb5140aba82a0e4404191010c0e3bd4ae34055842a163c069826d0e9a070c0a89675028a0954060944b07120284b0281cd046202b402a96a3256a004c05540c184da070c0a8874d028a1774104815b042e07ec01682930a3e0304ac0824881830ec400983c50722030452582d5300a236c46c936511121c5c0d4972114f5056e0a8814502a709540b4821e8297101cac08da881cf034c3a681d901cd04f608680a931ed017e8c8800880b723f47304033827a054c0a5803303fa080c12f86bf00b65e8c0c6815b03ce4e94001816700be60cc10d90b480bf040403a81a300be483ca94405f8d9613ec02f83d0834707b413181bd1d7a068c6ad42639c16068c69241eda312374c8be8f2f1d1e46e47e2414b83fa054c0f3815b029502de05b81ed1d5a06ec7f0425f827a016c0c6922b02b607f40a9805b03ce000c0b3813d127a01d4aa4935f05e1054e0ad805b027a271c0fe807503ce054c48795811f4109662c7807882a707f40a9815b1a6e163c203415383fa079c0ad805b027a01d4b0e811502a5093677f8d9483ff023c0dc81c11c3d04f60ad8259049a016c03a813d03fe5874109424d827a07f42c7824c827b07fc0ad902903fe07f402d8075027a096c11bc167000504f611b81ff03fa016c66a8e412b02097c0b685930279097e0ff8e410206016c0fa425b837a3daa12cc1ff000107f609d8143146a016c03a819d313213e202dc013096607fc51a800903fa1d24bf387071432016c51441fd8026067451a84b314964acc514405b833a1b8430e82630c7e19142ae8a4300b628ea0a4c0750e2a05f40a481470aca519462d41498e2a01d42c4814902fa15940a341438e2a002206bc2430f5502a609d808b83fa02a406088a10f6e022c1b780b124561c54233854d255a235c3d0890128ca050a00fc0d7003d08e611c801e84af097c00f421d843a007a128c6832ed900fe01f801e84970ccc00f42498512007a00dc01b003d00c6018801e81cf039c00f4241afc2007a116c68304ad081e341820684531a0cba0422187e6007a0edc1db003d08561ae801e80ff01fc00f420f8726007a0b7c16f003d07a6982801e83b35a2400f41298252007a068c0d1003d073623d801e8387609c00f41aba556007a0cfc24b003d01de03b801e833719ec00f41978d063e4a0cac6832661063e9d8801e8313190400f417b851a007a0bcc9bd003d05dea27801e82e3258400f4169afe6007a0b2d79b003d055646f801e82a35c4400f414dad56007a0a2d523003d0506341967c826757a400f4131a6fe007a08cd32b003d044e2f5801e821b1a0c08c40fd8be6007a07dc797003d03b634e801e81d71a5400f40e98cea007a072c673003d038e338801e81c319bc00f40d38ca2007a066c64f003d031e184801e81730c0400f40b18db22512056c32102a90286b02944b0646192a04ac847012902762bf90a48127133c0984033839200ca047c1bf04510236415809280ff09c4128407786420902031c3c30a55018600b878080bf005c93f405381f206aa028c05108e9007e00f813b1895007e522805317521bec1e0801f0b0605dc2b1948480bb1cfc46c88d7268e1e84304875480af1cfc90195d91189014e1b58074808f0e7c072401f986e007c4b48075003e011c1b4878700ae311c02f8ba918960f0444e88d9103e30b421e8b7c803f017c00f804700be159c26182210e4a014c02b8ba90d8a018409c8725188e184444e88d9103e0bcc5b84053975205dc02b8c470db2017c601831f00120174c6d80531955018602b8c4700be2ea45fc86111929011e382804680af30dc3ce805f186e159c29c91850e961ba45d48061035a0434265805724861afc03e80772a56018c38086e90986230c77c8381189629141e082e7219901dea328c3680c7017c616406180ea015c4b48c3680af015c37f8047186d015e0308c3700ae017c616806117520f443928c3700be04e4031807725c248ac0668fce80ef163c03083d10e4a30dc02f97c3019a3f3c2c7806100be267cb08946f1059018e09c80b91fa201dc1cd92e12f86038a030c01f00bf1c5461b405d82ee31c4601864531b5011e00b98fd0f010086023873f01d64d1c462802080a7014c02e85710e46085c31a8eb680bb014c9f383f90ae2268c3904053a7aa017402984370ae20992029c72300ba085c9ea825507f21bbc2b8863509e205c402986aa80bb4f9c2b8872327aa09541fc805d096205c4899405d8ae21c8202dc4c107f21bbc75b90552831013e0bc800e809302b480f808d32963a2a01bc151143d00be1c781408057161c0c74029ab02084c14c8027b266096cc998027071e560401b81330a36025c08a8023006a06240c58109329603ec2cc84e52b924f6ca32877d08960284058802908c2303409c8b9e805305ec0504027a916560401385271aa6069c00685931ef1009ea459581004e35540cf825b1ac9009ea45819b034e) (ReplayFast.packedGroup 6 0x3b7ca458f748023001c213903e801b00a40038039000a1c2c006859501f6411481f84270022403c07f8689209e1cb480e816304861eb201cc03b00723b7cca88d82800b012c0028e4a8023001c014800d207e1654822812b01f6163c38582292e7e053c0b3816d1eea3b7c0af8685034a0a94814400da0a2001e09d8007001a01d40088043046900ae0be81f90055010e014872929c2229c9d34011801a00a4394945f0116407a003c00d00521ca402e958102060294c99994703ea053c0ba943300ea01dc02180070021010e03a8f7900ee407c19e83d505c24022006c0290b2a163c00b8043014a64cc2ea802902063bb403a808d001e0032021c0170b1e01d4026806500860f4403d8021099202343ce800e809b00a403a8237018202fa008d04700223de46c2901f20823b8c282804d027e090c051400f80ea003c4e88124811b0b4cbe1814680f7049c0ef825b1c8101de966903280bb491c66d802900ea335c0df81c1198e029465d402980ea00a43a6874907a23d32014c29300ea00a4065864880b7008412240418a720082014c0992b0201d401980db022e036402d82130052010408382ac8083134c16c81050082047202dc03300ea049c010805b0a72166202dc58f1b4d014e0ff808f1c5606dc7c04043808602f2024c0fb004100f602d8e96804309b4054835f0092014c009891f00ba01dc04191530b1e00840f281e1071a58742ca92f0804300f402980130042247c03b808300920d7c05491530b1e453c09e805d1d0206b403d914b2a3e370201ec053123e012400980a906be01dc0419153027a038401e407b811a031c07580a12a5501de02e802100a6247c009804913f606b41af80a90e9a09ec15f99690232043474587bf1b9601dc03d93c52afe0bfca95407b802606b464384fd053e07c409a8f27002a43a47dc40778152012402e8119021a0d7c0298013035a0afc13d8e8b0f7e372c13694e9054a060202ec02100a6247c02489fb0026017405280770106037c03d4077809209b4029805d03a60e34a74961d0042247c00989fb06be02a409e915301a601dc2c7858d190d0176029891f002601241af80a900ba027c1c880830166454a04fc02100a6247c02489fb002660b403dcc87053e043405c80e9007901760108053123e004c02489fb04da0724a74838d0d9a017404180df261e321a02ec02100a6247c009804913f60d7c054813d22a6034c03b85952a02321a029c04906be02a4010826d0e9a01d403d809f2b0202ac02e810303ea053c0ba80b11f623c6c09e8dc10222039c80a858f2a92452c130914f0902014a058c0a906be01d402e9581037e3da44b28fb9021a076c0aa821d022649aa055c26d004202a41af8049013e01d405280ab03723fb404b92e102361c540c540ab84da0084054835f0092027c05280cf2029027e03a809f015602c4bce8e80816307040dc8e528157005425f9456813f0b2c0e081bf1c4d01ee03a961d00ba1afcc99804280bb027c0dc821080930d7c05480492c3a017403a807b3266002c2b5407b80ba01d4024961d06be02a401097830d7e05b400180c1017e407a02ec04907620d7c054802104da0f141c8807b039605b409a832307160e3c80f8013096625a405f82d5300a235c514819d148e29043d083190162532c2a2805c80f701ec1e2839100260124b0e83b103ba57f4059842480f7008448f81d1052625a42978086809303241e2839100f600840248a1f07620d7c05480d50156407a06ac1ad039e3da4769901f0b2a081480c40c980ea01ec010813b149603062c18589147e01fe38a8a40809301240eb800a809307141af807f039607540fb83c5072201ec0108a1f07620d7c054827b016641f47938e8b00020cbc07781eb21921f94a9d87b321e60b1c00882a30092372a059ca1f015202ae05f866b148e0a4c36e823e80ff071409d83d50156043405c807f02f2056a03dc01306be02a403d858f203e02ae03a835f0152008400580791d1606f47dc407b802601d41d8835f0152008406080b3037a02ac11b807b06a10306009835f01521d34ac0800b123902ce7438e09034a38fc0e28e7e81573ed475d81a51ed207147d740218192008400980750e9a02a41af80ab000605b40b38f231f6e030474481bb016645448a281a5034245a46e48443055204ec2d840c98042004c03a874d01520d7c055800302da059c0168fb701663a24060d58101aa163c8b740b3837640740e2915081570d7c0548021002601d43a69079015606d40d88e891f6e5604b0e862c81570084054835f203a41e4009807522a20ddc00596ed04b20322010c0a906be45bc055813b0152287c136810d004203a405c83c50079008605f82d50722020ca5488d9103e02cc0108225323e28a2059c66b21ce291a010c0bf01060e442c7810d148e177451494a911b2222436e82d50e26147c40f874d06320bcc0ce8165147e140401089690472053410640ab8152287c055810d017e0b544c9877511b2207c4448a470dba26c42ee80b314520c641a1822502c902ce50f8075015602fc523899305aa1dd446c881f147e10f451440ab86be02a48b740938d7e60cc234406b8d7239ca02ad3a50b2a024a028cc3d0ac615840c2400b86ee1d34ac0800a807b004c525858f118e015413d80a906be051405598e30166)) (q (ReplayFast.packedGroup 6 0xb6cabb402d805a0912022c59d0406165a021c00d00cd01061238038807b1a4408081a5034e3532017c06b0401009e01e800480334b84a68400da72e06e40df824c801301340c883bd032500060ce8001004e0024006802101f6034c099400d8032009c006800704d6002400080450082272420988d7257e00bc94e8a3f147612ec0bb84390a9d01060038a410002092c1078027142e0064006800704d6010c0204045804e000450c8045041e00bc51f801900ea003403188d7257e56dc51d4045801a006403a83c3142e191c013800704d600244e494af11b64d9452386d921ee290451f855d041a12ec022809d1479011600080cd0e9a039497a97a1088205ec521819f02e101060138a3e80330034000800700320104107824b142e287c370804700a60114528984314b9014e013800d14ce30349628a5a808f03ec4cd8188808b000400c8041143e1b8412594470019010601380090042285a00cca29000e000400c820f049601040138a3f1482010e51d93a30f46233ca448a1e8083009c477800c8033291c01781ad004e28fc25d86d904f6287c02381270032015a017c0071481009e03f800d004e15fcc378a3c804f00340fe800102de00843b6812706be077c0459144801b04ec52540018276292c0008045001200341d883c514324564c0288d70f42067450f85a9199615741c78655008500360ce8001008a002409d8a3f1496198c37c8a1f001a51640c188d7005e09d2006c0450012003450f86e1004228fc09d8a4b0df2198c0008a411d462184a23833f147615741c7802f0a7201040bf806e801b009c1224001833a04ec525805300ea162467a88d70f42000402a8041071e003202ac075008a009cc2a8a29132662a2020c0450012009ca2593f90459000602980750b1233d446b87a1001a0e3c000400d9996287a000c07500a60ec402a802700021d4451480410aba162467a88d9103e236c9b28639143e003404a83190a72199ca5d8a430696030a02ac58919ea235c3d088d910c6207c46d88950df2198c31c85a90ea6239c35786b1145204e428694bb0a1e1074283931280a728fc022c053004e13049d3828f325a13bc022806880a70034013c0bf143e014c0ce8ccb118a47dc37080330276198c013858f14525bac37d899326125164264808680a7015405f805303390156013858f0991014e0038043947e1be401981df04da198c09d874d010e29043b8820b0976235c51d92bf0cba4954bbe8a3c808302bc915820c807f001ca6b4023804600dc36986c70d7e00042ca9958806f00ccb0286bf27f2512cc8986c12db604ec0098083006d00f6003818c807702a42274023839601d4085962b2f7a652c18980a903961ca40858023032a628409840238396042cca5803d04a2065c011803a807b04ec05c83d48077072c00392b502165ef4ca5962b00ea0c4c01983812e7e05d44e39691274a04ec0cb825d04561054748917f21ea462c7988fc704ce107401d811103de0cf40628bb680475b044e3957f000e00cc76b82dc800f00f400380230ace4f6c3ce8053007e1afc02a403d807a001401380230ace14e435f9184807b52c4013402b844638e474c81bd1fa1008e38a8022804f00cc010810d0489008e09d803d006648ac0118005263a00ac2b3859d27b606ac267951b048201d43a582330092049c0848c6d04ee59c40208d37004e03c402e90848083008c015922b000a4c742b3859d0092049ca8d8075028e09042c784cf27b628ec50b81ab08c259c4141402ba45651940578023007a48ac14980412a3601d4021858f09c20ca40158a3680870014afe8d36808300cc9159465015e00f42b3800506ee48ac01193e10102546c03a805b099e1054020877b272e019c6a78485037e06e40a48f88808304dc002403d80a61e72011c023021e00f403a805b044e016c01c8649035a5134149805b0c9257f4020805b1f42008c915820100d6519450b94f1040d010602d80410c9206b4004806100d61b9c100402380b6001c01e8075004600e201ec05b00a60772011c05b0c9206b4003922b052601942c780fb099e5a640368fa10046010c03082970092051c1d080bf147a285cc1487410cd200f425e828705020a2c46d8e7b035e03dc66084831d3d008e003809100460f4402494650c3101b632481ad000e5132032c05b1b51018632481ad20ae00246f584d5022a174202ec1871819016e2b3829302d60374b6585f680a7026c0c18142809b0f0c1e0819880530634014404b838e094c0b04043aefe47bc0d981b71a3500f63e888fa8073014c01e4007800e24f43be856704ad00468a2913b037e3eba006c05b0065001e0718060800b00a40038005208a16548284005800e01740088005207e03cc07c8e4b2b02360a002c043001a00a40038039000a012c0b69951009a360c81f806d10be414408684b70255012e0218029000e00e40028edf00961eb429688670f9601340b381731eea40747b282432682400c807821920510136006800700521ca4b9f900f04860d9480e404b800e010c006802900721ca49d2804b2e7e07d41b0900f207e040c72590511b0600142c7868502560f6424f901d01ae1ed2025c51f000a059c0b98f75203a4144386858f021a413c2ea84f3207e03b480782432666255424089f32075010e003815d02ae) (q (ReplayFast.packedGroup 5 0xc09d83d500920762005c0050d7e001c0e5803300160ddc001953f03be09142c980fb0075001e019800d0042001c002812703be008a006c007001a00cc00180132e7e05d400f8030800f0014001800f041e60cc006818f00261ca4068812f0066080c4be8385024e034c15b80072e6a087a007c01300ea001400a80330042003a006c013000a0054019800300ea012407d800e8017048400187290036517a004c13b000a00242c7800b00ea01e400680a6801f049c1af80a903be0042006c009000e002c00289c7010a13842c7945b001a560425480bb009d00360048007001600a42c7839b0042001403c807503be3e82005c0090b1e0a7c2234009916a01d400580050012522c08a8039007e0012005c0050012045401f83d100120014a45807506ee001c05a4009800a000c0198009002603ec107824b02de01d4970800b004a3d1cb9481d907a9002e0028003002605bc97080750e9a56040214009806600841af80a9024e077c371400580260012001c009001605b4001400b8016114c002400b80121afc0058017001a01cc004800f000e4d2a007c00b002e00340398009022a00fc005858f002e00340398075001e4b84020400f801e002c00b800d00e601d4970858f07a24d7c02f88ec801f002c00b800d00e65134004811500ea4b84003818b012e00e2006c52f001a0054149400d8016222c08640098016002408684470b1e240a004c00b001204342c7822f00090026005800d000e16542c78017021a0064445882d003a0014b7d92490112025c004944d007a08acb60811e8013002c006810d0032222c00e80050b2a163c4169249012e001cb7d8089098e5494394802700ea4bc400b8385016e00240078229062a1c6402883c100950066005810d001a163c00a80051206111a006c00b0b1e005c0158075005a001c0148035005e34dc033944d06fa003411d8018805f002c01580070b1e00b44e380752b023eac01781c5007100d6086800a805b0014015c4470016163c481810c8013001400396fb00ea009c005858f002e51341be80b7137e03d4004856300b1002e009802b0016001c03a8005256a5bec08a8035012e1afc6d4402b8016004ca45400b8016004c013400b8e9a002c0098075000a01e40158377029500ae009800500f201d4053800b8026001c00292b50056259404b80ad005a4fe40058244805b0014003802b12ca552434082c3024604bc95a80450b221d3409380212afe1cec39e91f32b5900ae002801500ea001c016945b005500b6001807d025e001c002801500ea04ec3a68045005a08a4011802103e601c44e8825103c6050401b809308d2) (ReplayFast.packedGroup 0 0x8009001600cc00280070396)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34878 : (runProg 6 (evenMask 217) (s34878,get4 s34878 0) p34878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h90 h91 h96 h104 h106 h111 h112 h115
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s34878 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,(R Z7316 u13 13),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4737 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u51 51),Z5576,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2709,Z6884,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z170 68),Z3756,Z7448,(R u68 Z170 68)⟩,⟨Z1084,(R Z4901 u78 78),Z1084,Z1084⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨(R u117 Z2848 117),Z6983,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4026 u78 78),Z7634,(R u68 Z361 68)⟩,⟨Z1212,(R (R Z5116 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2193,(R Z6545 u104 104),Z2193,Z2193⟩,⟨(R u121 (R u115 Z3027 115) 121),Z7085,(R u121 (R u115 Z3027 115) 121),(R u121 (R u115 Z3027 115) 121)⟩⟩,⟨⟨Z640,(R Z4354 u91 91),(R Z7753 u64 64),Z640⟩,⟨Z1485,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1485,Z1485⟩,⟨Z2416,(R Z6775 u13 13),Z2416,Z2416⟩,⟨(R Z3258 u111 111),Z7193,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7353 u13 13),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R (R Z4791 u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1831 4),(R (R Z5604 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z6903,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z225,Z3827,(R Z7475 u104 104),Z225⟩,⟨Z1113,(R Z4965 u91 91),Z1113,Z1113⟩,⟨(R Z2029 u111 111),Z5833,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2907,(R Z7021 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4139 u32 32) u96 96),(R Z7659 u64 64),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5170,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,Z6719,Z2252,Z2252⟩,⟨Z3087,Z7124,Z3087,Z3087⟩⟩,⟨⟨Z669,(R (R Z4454 u32 32) u96 96),(R (R Z7784 u104 104) u111 111),Z669⟩,⟨Z1519,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6796,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,(R Z7226 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R (R (R Z7387 u13 13) u64 64) u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),(R (R Z5640 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R Z6922 u13 13),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3866,(R Z7516 u104 104),(R Z280 u78 78)⟩,⟨Z1131,Z4996,Z1131,Z1131⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6089 u111 111),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2930 121),(R Z7047 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z526,(R (R Z4202 u32 32) u96 96),Z7692,Z526⟩,⟨Z1358,(R (R Z5238 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u112 Z2287 112),Z6739,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z725,Z4498,(R Z7814 u64 64),Z725⟩,⟨Z1572,(R Z5475 u91 91),Z1572,Z1572⟩,⟨(R Z2610 u113 113),Z6830,(R Z2610 u113 113),(R Z2610 u113 113)⟩,⟨Z3385,(R Z7251 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3716,Z7423,(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R Z4856 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1942,Z5677,Z1942,Z1942⟩,⟨Z2806,(R Z6943 u111 111),Z2806,Z2806⟩⟩,⟨⟨Z328,Z3943,(R (R Z7565 u64 64) u111 111),Z328⟩,⟨Z1172,Z5032,Z1172,Z1172⟩,⟨(R u106 Z2175 106),Z6357,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2953 57),(R Z7066 u13 13),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4278 u90 90),(R Z7721 u104 104),(R u4 Z564 4)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),Z5312,(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2357,(R Z6758 u104 104),Z2357,Z2357⟩,⟨Z3200,(R (R Z7171 u64 64) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R Z755 u111 111),Z4638,(R (R Z7842 u64 64) u104 104),(R Z755 u111 111)⟩,⟨(R u65 Z1700 65),(R (R Z5518 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R Z6853 u111 111),Z2681,Z2681⟩,⟨Z3467,(R Z7287 u111 111),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R (R Z7331 u13 13) u64 64),(R u1 Z10 1)⟩,⟨Z864,(R Z4742 u78 78),Z864,Z864⟩,⟨(R u115 Z1797 115),Z5586,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u53 Z2722 53),Z6890,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3778,(R Z7452 u64 64),(R u68 Z174 68)⟩,⟨Z1093,(R Z4922 u91 91),Z1093,Z1093⟩,⟨Z1986,Z5752,Z1986,Z1986⟩,⟨Z2878,(R Z6989 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z372 68),(R Z4042 u78 78),Z7641,(R u68 Z372 68)⟩,⟨Z1224,(R (R Z5123 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2207,(R Z6557 u111 111),Z2207,Z2207⟩,⟨(R u121 (R u115 Z3039 115) 121),(R Z7094 u64 64),(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4367 u91 91),Z7759,(R Z646 u78 78)⟩,⟨Z1497,(R Z5382 u90 90),Z1497,Z1497⟩,⟨Z2420,Z6781,Z2420,Z2420⟩,⟨(R Z3263 u111 111),Z7198,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R (R Z7359 u13 13) u111 111),(R u65 Z28 65)⟩,⟨(R Z940 u51 51),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u4 Z1837 4),(R (R Z5617 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z6907,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z243,Z3833,(R Z7483 u111 111),Z243⟩,⟨Z1118,Z4975,Z1118,Z1118⟩,⟨Z2040,Z5837,Z2040,Z2040⟩,⟨(R Z2911 u104 104),(R Z7028 u111 111),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z446,Z4154,(R Z7676 u104 104),Z446⟩,⟨Z1299,(R Z5196 u90 90),Z1299,Z1299⟩,⟨(R Z2266 u42 42),(R Z6725 u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3094,Z7128,Z3094,Z3094⟩⟩,⟨⟨(R Z676 u13 13),(R (R Z4458 u32 32) u96 96),(R Z7790 u64 64),(R Z676 u13 13)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5439 u32 32) u91 91) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2576,(R Z6805 u64 64),Z2576,Z2576⟩,⟨Z3352,Z7234,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R (R Z7392 u13 13) u111 111),Z88⟩,⟨(R u68 Z999 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),(R (R Z5648 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),(R Z6928 u13 13),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z302,Z3875,(R Z7521 u64 64),Z302⟩,⟨Z1137,Z5001,Z1137,Z1137⟩,⟨(R u121 Z2121 121),Z6193,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),Z7051,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4222,Z7698,(R Z543 u91 91)⟩,⟨Z1367,(R (R Z5244 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2318 u13 13),Z6743,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7154,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z733,Z4518,(R (R Z7822 u64 64) u104 104),Z733⟩,⟨Z1595,(R Z5480 u91 91),Z1595,Z1595⟩,⟨(R u115 Z2647 115),(R Z6836 u111 111),(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3412,Z7255,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3727,(R Z7431 u111 111),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R Z4870 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1949,Z5685,Z1949,Z1949⟩,⟨(R u53 Z2820 53),(R Z6956 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z333,(R Z3982 u78 78),Z7576,Z333⟩,⟨Z1178,Z5052,Z1178,Z1178⟩,⟨(R u106 Z2179 106),Z6449,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7071,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4302 u90 90),(R Z7727 u111 111),(R u68 Z580 68)⟩,⟨Z1447,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1447,Z1447⟩,⟨(R u112 Z2376 112),Z6762,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3208,(R Z7177 u13 13),Z3208,Z3208⟩⟩,⟨⟨(R Z779 u32 32),Z4679,(R (R Z7852 u64 64) u111 111),(R Z779 u32 32)⟩,⟨Z1724,Z5531,Z1724,Z1724⟩,⟨(R Z2691 u51 51),(R Z6862 u64 64),(R Z2691 u51 51),(R Z2691 u51 51)⟩,⟨Z3472,(R Z7294 u13 13),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R (R Z7342 u13 13) u64 64),(R u1 Z14 1)⟩,⟨Z887,(R Z4749 u78 78),Z887,Z887⟩,⟨(R u115 Z1805 115),(R (R Z5592 u32 32) u96 96),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u53 Z2726 53),(R Z6895 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3797,(R Z7460 u64 64),(R u65 Z206 65)⟩,⟨Z1100,(R Z4940 u90 90),Z1100,Z1100⟩,⟨Z2001,Z5794,Z2001,Z2001⟩,⟨Z2890,(R Z6998 u111 111),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4071 u32 32) u96 96),(R Z7646 u104 104),(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),Z5130,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2219,(R Z6568 u64 64),Z2219,Z2219⟩,⟨(R Z3074 u64 64),(R Z7112 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4419,Z7764,(R Z650 u78 78)⟩,⟨Z1505,(R Z5388 u90 90),Z1505,Z1505⟩,⟨(R u112 Z2493 112),Z6786,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u112 Z3298 112),Z7204,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,(R (R Z7367 u13 13) u111 111),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),(R (R Z4810 u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z5623 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z6912,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z251,Z3841,(R (R Z7487 u64 64) u111 111),Z251⟩,⟨Z1122,(R (R Z4983 u32 32) u96 96),Z1122,Z1122⟩,⟨(R Z2052 u48 48),Z5914,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2918 57),(R Z7034 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4174,(R Z7682 u111 111),(R Z464 u42 42)⟩,⟨Z1306,(R Z5213 u91 91),Z1306,Z1306⟩,⟨(R u106 Z2271 106),(R Z6730 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3098,(R Z7134 u111 111),Z3098,Z3098⟩⟩,⟨⟨Z711,(R (R Z4466 u32 32) u96 96),(R Z7796 u64 64),Z711⟩,⟨Z1553,(R Z5443 u91 91),Z1553,Z1553⟩,⟨Z2598,Z6819,Z2598,Z2598⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3677,(R (R (R Z7396 u13 13) u64 64) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4841 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),(R (R Z5652 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2783 117),Z6934,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z311,Z3879,(R Z7530 u64 64),Z311⟩,⟨Z1157,Z5009,Z1157,Z1157⟩,⟨(R u121 Z2128 121),(R Z6236 u13 13),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),(R Z7056 u13 13),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4250,(R Z7702 u111 111),(R u4 Z548 4)⟩,⟨Z1403,Z5260,Z1403,Z1403⟩,⟨Z2330,(R Z6747 u64 64),Z2330,Z2330⟩,⟨Z3177,(R Z7161 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z739,Z4590,(R Z7832 u64 64),Z739⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5506 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u115 Z2659 115),Z6843,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3418,(R Z7264 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,Z7435,(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R Z4875 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,Z5704,Z1968,Z1968⟩,⟨(R u117 Z2834 117),Z6967,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3991 u78 78) u91 91),Z7586,(R u4 Z340 4)⟩,⟨Z1182,(R (R Z5060 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u106 Z2183 106),(R Z6492 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2999,(R Z7076 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z7732 u64 64),(R u68 Z587 68)⟩,⟨(R Z1472 u13 13),(R Z5336 u90 90),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z6767 u13 13),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R Z3232 u64 64),(R Z7183 u13 13),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u112 Z791 112),Z4690,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u106 Z1743 106),Z5540,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u115 Z2697 115),(R (R Z6871 u104 104) u111 111),(R u115 Z2697 115),(R u115 Z2697 115)⟩,⟨Z3491,(R Z7298 u13 13),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R Z7348 u13 13),(R u1 Z18 1)⟩,⟨Z903,(R (R (R Z4771 u32 32) u78 78) u96 96),Z903,Z903⟩,⟨(R u4 Z1822 4),(R (R Z5597 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),Z6899,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R Z7468 u104 104),(R u65 Z213 65)⟩,⟨Z1105,(R Z4954 u91 91),Z1105,Z1105⟩,⟨(R (R Z2025 u104 104) u111 111),Z5815,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2898,(R Z7008 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z422 65),Z4122,Z7650,(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5140,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u111 111),Z6713,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3078 u64 64),Z7118,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z665,(R (R Z4436 u32 32) u96 96),(R Z7768 u64 64),Z665⟩,⟨Z1509,(R Z5395 u90 90),Z1509,Z1509⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6791,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R Z3312 u96 96),(R Z7212 u111 111),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R Z7379 u13 13),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z4820 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R (R Z5629 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R Z6916 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z270,Z3860,(R Z7509 u111 111),Z270⟩,⟨Z1126,(R (R Z4989 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z7038,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z512,(R Z4190 u90 90),(R Z7687 u64 64),Z512⟩,⟨Z1346,(R (R Z5222 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6734,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3102,Z7140,Z3102,Z3102⟩⟩,⟨⟨Z715,Z4478,(R (R Z7807 u64 64) u104 104),Z715⟩,⟨Z1568,(R Z5456 u91 91),Z1568,Z1568⟩,⟨Z2605,(R Z6826 u111 111),Z2605,Z2605⟩,⟨Z3378,(R Z7247 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,(R Z7405 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4848 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,Z5661,Z1931,Z1931⟩,⟨(R u117 Z2787 117),Z6939,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z321,Z3883,(R Z7549 u111 111),Z321⟩,⟨Z1163,Z5025,Z1163,Z1163⟩,⟨(R u106 Z2169 106),(R Z6280 u13 13),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2947 57),(R (R Z7062 u13 13) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4262 u32 32) u90 90) u96 96),(R Z7712 u104 104),(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),Z5281,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2346,Z6753,Z2346,Z2346⟩,⟨(R Z3182 u64 64),(R Z7167 u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z748,Z4610,(R Z7838 u104 104),Z748⟩,⟨(R u1 Z1663 1),(R (R Z5512 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 (R Z2663 u113 113) 115),(R Z6847 u64 64),(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩,⟨Z3425,(R (R Z7280 u104 104) u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R Z7441 u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R Z4882 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1972 u104 104),Z5723,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 (R u115 Z2844 115) 117),Z6978,(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4002 u78 78),(R Z7596 u64 64),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2187 106),(R Z6521 u111 111),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3011 57),Z7080,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,(R Z4326 u91 91),(R Z7747 u64 64),Z595⟩,⟨Z1478,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1478,Z1478⟩,⟨Z2412,(R Z6771 u13 13),Z2412,Z2412⟩,⟨Z3237,(R (R Z7187 u13 13) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z814 1),Z4722,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1755 106),Z5555,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2703,Z6879,Z2703,Z2703⟩,⟨Z3501,(R Z7303 u13 13),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R (R Z7317 u13 13) u111 111),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u51 51),Z5583,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2710,(R Z6885 u13 13),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z171 68),Z3763,Z7449,(R u68 Z171 68)⟩,⟨Z1087,(R Z4902 u78 78),Z1087,Z1087⟩,⟨Z1978,Z5749,Z1978,Z1978⟩,⟨Z2859,Z6985,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),(R Z4034 u78 78),(R Z7637 u104 104),(R u68 Z365 68)⟩,⟨Z1215,(R (R Z5118 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2194,(R Z6548 u104 104),Z2194,Z2194⟩,⟨(R u121 Z3028 121),Z7086,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z641,(R Z4355 u91 91),(R Z7755 u104 104),Z641⟩,⟨Z1487,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1487,Z1487⟩,⟨Z2417,(R (R Z6776 u13 13) u111 111),Z2417,Z2417⟩,⟨Z3259,Z7194,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3586,(R (R Z7356 u13 13) u104 104),(R u65 Z24 65)⟩,⟨(R Z916 u90 90),(R (R Z4793 u78 78) u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1833 4),(R (R Z5605 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6904,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z3828,(R (R Z7476 u104 104) u111 111),Z228⟩,⟨Z1114,(R (R Z4966 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2031,Z5834,Z2031,Z2031⟩,⟨(R Z2908 u104 104),(R Z7023 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4142,(R Z7661 u104 104),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5190,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6720,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3088,(R Z7125 u111 111),Z3088,Z3088⟩⟩,⟨⟨Z670,(R (R Z4455 u32 32) u96 96),(R (R Z7786 u64 64) u104 104),Z670⟩,⟨Z1520,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6800 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3337,Z7227,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R Z7388 u13 13),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),(R (R Z5641 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R Z6923 u13 13),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,Z3868,Z7518,Z281⟩,⟨Z1132,Z4998,Z1132,Z1132⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6100 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2931 121),Z7048,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z532,(R (R Z4203 u32 32) u96 96),Z7693,Z532⟩,⟨Z1363,(R (R Z5239 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2295,Z6740,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7146 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z728 u13 13),Z4499,(R Z7817 u64 64),(R Z728 u13 13)⟩,⟨Z1573,(R Z5477 u91 91),Z1573,Z1573⟩,⟨(R Z2611 u113 113),(R Z6833 u104 104),(R Z2611 u113 113),(R Z2611 u113 113)⟩,⟨Z3386,Z7252,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3719,Z7424,(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R Z4857 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1945,Z5678,Z1945,Z1945⟩,⟨(R u53 Z2808 53),Z6944,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z329,Z3959,Z7567,Z329⟩,⟨Z1174,Z5033,Z1174,Z1174⟩,⟨(R u106 Z2176 106),Z6361,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2955 57),(R (R Z7067 u13 13) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4284 u90 90),(R (R Z7722 u64 64) u104 104),(R u4 Z566 4)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2358,Z6759,Z2358,Z2358⟩,⟨Z3205,(R Z7173 u13 13),Z3205,Z3205⟩⟩,⟨⟨(R Z756 u111 111),Z4642,(R Z7843 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1703 65),(R (R Z5519 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,Z6854,Z2683,Z2683⟩,⟨Z3469,Z7288,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3548,(R Z7333 u13 13),(R u1 Z11 1)⟩,⟨Z879,(R Z4743 u78 78),Z879,Z879⟩,⟨(R u115 Z1799 115),(R (R Z5587 u32 32) u96 96),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u53 Z2723 53),Z6891,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z175,Z3780,Z7457,Z175⟩,⟨Z1096,(R (R Z4924 u32 32) u96 96),Z1096,Z1096⟩,⟨Z1995,Z5790,Z1995,Z1995⟩,⟨(R Z2880 u64 64),(R Z6991 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4047 u78 78),(R Z7642 u64 64),(R u68 Z377 68)⟩,⟨(R Z1229 u96 96),(R (R Z5124 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2210,(R Z6560 u111 111),Z2210,Z2210⟩,⟨Z3052,Z7095,Z3052,Z3052⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4370 u32 32) u96 96),(R Z7760 u111 111),(R Z647 u78 78)⟩,⟨Z1498,(R Z5384 u90 90),Z1498,Z1498⟩,⟨Z2421,Z6782,Z2421,Z2421⟩,⟨Z3291,(R Z7199 u111 111),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R Z7360 u13 13),(R u65 Z29 65)⟩,⟨(R Z941 u51 51),(R (R Z4804 u78 78) u91 91),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u4 Z1838 4),(R (R Z5619 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z6908,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z248,Z3835,Z7484,Z248⟩,⟨Z1119,(R (R Z4979 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2042,Z5859,Z2042,Z2042⟩,⟨(R u57 Z2914 57),(R Z7030 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z452,Z4158,(R (R Z7677 u64 64) u104 104),Z452⟩,⟨Z1300,(R Z5200 u90 90),Z1300,Z1300⟩,⟨(R Z2267 u48 48),Z6726,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3095,(R Z7131 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z678,(R (R Z4462 u32 32) u96 96),(R Z7791 u111 111),Z678⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z5440 u32 32) u91 91) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2581,Z6806,Z2581,Z2581⟩,⟨Z3353,(R Z7235 u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R Z7393 u13 13),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1911 117),(R (R Z5649 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2780 117),(R (R Z6929 u13 13) u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z303,Z3876,Z7522,Z303⟩,⟨Z1141,Z5003,Z1141,Z1141⟩,⟨(R u121 Z2123 121),Z6196,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R Z7052 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4230,(R Z7699 u104 104),(R Z544 u91 91)⟩,⟨Z1394,(R (R Z5245 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2319 u13 13),Z6744,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7155 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z734,Z4530,(R Z7824 u111 111),Z734⟩,⟨Z1599,(R Z5484 u91 91),Z1599,Z1599⟩,⟨(R u115 Z2648 115),(R Z6838 u64 64),(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3413,(R Z7256 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,Z7432,(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R Z4872 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,Z5686,Z1957,Z1957⟩,⟨(R u53 Z2821 53),Z6957,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,(R Z3984 u78 78),(R Z7577 u64 64),Z334⟩,⟨Z1179,Z5053,Z1179,Z1179⟩,⟨(R u106 Z2180 106),Z6453,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2977 121),Z7072,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4303 u90 90),Z7728,(R u68 Z581 68)⟩,⟨Z1469,(R Z5328 u90 90),Z1469,Z1469⟩,⟨(R u112 Z2377 112),(R Z6763 u64 64),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3209,(R Z7178 u13 13),Z3209,Z3209⟩⟩,⟨⟨(R Z780 u48 48),Z4682,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1734 u42 42),Z5533,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u115 Z2693 115),Z6865,(R u115 Z2693 115),(R u115 Z2693 115)⟩,⟨Z3475,(R Z7295 u13 13),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R Z7343 u13 13),(R u1 Z15 1)⟩,⟨Z888,(R Z4750 u78 78),Z888,Z888⟩,⟨(R u115 Z1808 115),(R (R Z5594 u32 32) u96 96),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u53 Z2728 53),Z6896,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R Z7462 u104 104),(R u65 Z207 65)⟩,⟨Z1101,(R Z4948 u90 90),Z1101,Z1101⟩,⟨Z2016,Z5795,Z2016,Z2016⟩,⟨Z2892,(R Z7000 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4072 u32 32) u96 96),Z7647,(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),Z5134,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2224,(R Z6589 u111 111),Z2224,Z2224⟩,⟨(R Z3075 u64 64),Z7113,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z651,(R (R Z4422 u32 32) u96 96),(R Z7765 u64 64),Z651⟩,⟨Z1506,(R Z5391 u90 90),Z1506,Z1506⟩,⟨(R u112 Z2496 112),(R Z6787 u104 104),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u112 Z3302 112),Z7205,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R (R Z7369 u13 13) u64 64),(R u65 Z33 65)⟩,⟨Z970,(R (R Z4811 u78 78) u91 91),Z970,Z970⟩,⟨(R u68 Z1859 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6913,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z254,Z3854,Z7501,Z254⟩,⟨Z1123,(R (R Z4985 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z2054 u48 48),Z5981,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2920 57),(R (R Z7035 u64 64) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4175,Z7683,(R Z466 u42 42)⟩,⟨Z1310,(R Z5214 u91 91),Z1310,Z1310⟩,⟨(R u112 Z2274 112),Z6731,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3099,Z7135,Z3099,Z3099⟩⟩,⟨⟨Z712,(R (R Z4467 u32 32) u96 96),(R Z7803 u104 104),Z712⟩,⟨Z1564,(R Z5446 u91 91),Z1564,Z1564⟩,⟨Z2599,(R Z6823 u104 104),Z2599,Z2599⟩,⟨Z3373,(R Z7242 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3683,(R (R Z7397 u13 13) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4845 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1919,Z5655,Z1919,Z1919⟩,⟨(R u117 Z2784 117),Z6935,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z315,Z3880,(R Z7536 u111 111),Z315⟩,⟨Z1158,Z5010,Z1158,Z1158⟩,⟨(R u106 Z2164 106),(R Z6253 u13 13),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),(R Z7057 u13 13),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4251,(R Z7704 u64 64),(R u4 Z551 4)⟩,⟨Z1404,Z5265,Z1404,Z1404⟩,⟨(R Z2342 u111 111),(R Z6748 u13 13),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3179 u64 64),(R (R Z7162 u64 64) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z742,Z4591,(R Z7835 u104 104),Z742⟩,⟨(R Z1603 u96 96),(R Z5508 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u115 (R Z2660 u113 113) 115),Z6844,(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,⟨Z3420,(R Z7269 u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R Z7438 u104 104),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R Z4879 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,Z5707,Z1969,Z1969⟩,⟨(R u117 Z2835 117),(R Z6970 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7587 u64 64),(R u4 Z341 4)⟩,⟨Z1186,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1186,Z1186⟩,⟨(R u106 Z2184 106),Z6493,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3000 57),Z7077,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4318 u32 32) u91 91) u96 96),Z7737,(R u68 Z589 68)⟩,⟨(R Z1473 u13 13),(R (R (R Z5340 u32 32) u90 90) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6768 u13 13),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R Z3233 u64 64),(R Z7184 u13 13),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u112 Z793 112),Z4692,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1744,Z5541,Z1744,Z1744⟩,⟨(R u115 Z2698 115),(R (R Z6873 u64 64) u104 104),(R u115 Z2698 115),(R u115 Z2698 115)⟩,⟨Z3493,(R Z7299 u13 13),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R Z7349 u13 13),(R u65 Z20 65)⟩,⟨(R Z911 u90 90),(R (R (R Z4784 u78 78) u90 90) u91 91),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1825 4),(R (R Z5599 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),(R Z6900 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3809,Z7470,(R u65 Z214 65)⟩,⟨Z1107,(R Z4957 u91 91),Z1107,Z1107⟩,⟨(R Z2026 u104 104),Z5816,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2900,(R Z7015 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z424 65),(R Z4126 u90 90),(R Z7651 u64 64),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5157,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2240 u111 111),Z6714,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3083,Z7119,Z3083,Z3083⟩⟩,⟨⟨Z666,(R (R Z4438 u32 32) u96 96),(R Z7775 u64 64),Z666⟩,⟨Z1510,(R Z5416 u90 90),Z1510,Z1510⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6792 u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3317,Z7213,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R (R Z7380 u13 13) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R (R Z5630 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R Z6917 u13 13),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3861,Z7510,(R Z275 u78 78)⟩,⟨Z1127,(R (R Z4990 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u57 Z2095 57),(R Z6040 u13 13),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z7042,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z514,(R Z4195 u91 91),Z7688,Z514⟩,⟨Z1347,Z5224,Z1347,Z1347⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6736,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3103,Z7141,Z3103,Z3103⟩⟩,⟨⟨Z722,Z4482,(R Z7809 u111 111),Z722⟩,⟨Z1569,(R Z5460 u91 91),Z1569,Z1569⟩,⟨(R Z2607 u113 113),Z6827,(R Z2607 u113 113),(R Z2607 u113 113)⟩,⟨Z3380,Z7248,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3691,(R Z7408 u111 111),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R Z4850 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1935,Z5662,Z1935,Z1935⟩,⟨(R u117 Z2788 117),(R Z6940 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z322,Z3884,(R Z7555 u104 104),Z322⟩,⟨Z1164,Z5026,Z1164,Z1164⟩,⟨(R u106 Z2171 106),(R (R Z6284 u13 13) u111 111),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2948 57),(R Z7063 u13 13),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z7715 u111 111),(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),Z5282,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2347 u111 111),Z6754,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3183,Z7168,Z3183,Z3183⟩⟩,⟨⟨Z752,Z4614,(R (R Z7839 u64 64) u104 104),Z752⟩,⟨(R u65 Z1689 65),(R (R Z5513 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z6850 u104 104),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,⟨Z3427,(R Z7281 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,Z7442,(R u68 Z167 68)⟩,⟨Z1076,(R Z4891 u78 78),Z1076,Z1076⟩,⟨(R Z1974 u104 104),Z5724,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 (R u115 Z2845 115) 117),(R Z6979 u111 111),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4006 u78 78),Z7601,(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),(R Z5100 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2188 106),Z6533,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3012 57),(R Z7081 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z637,(R Z4334 u91 91),Z7749,Z637⟩,⟨Z1479,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1479,Z1479⟩,⟨Z2413,(R Z6772 u13 13),Z2413,Z2413⟩,⟨Z3242,Z7190,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z840 65),Z4726,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5556,Z1761,Z1761⟩,⟨Z2704,(R Z6880 u64 64),Z2704,Z2704⟩,⟨Z3503,(R (R Z7304 u13 13) u111 111),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R Z7328 u13 13),(R u1 Z8 1)⟩,⟨(R u65 Z854 65),(R Z4739 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u51 51),Z5584,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2718,Z6886,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z172 68),Z3775,(R Z7450 u111 111),(R u68 Z172 68)⟩,⟨Z1088,(R Z4903 u78 78),Z1088,Z1088⟩,⟨Z1982,Z5750,Z1982,Z1982⟩,⟨Z2869,(R Z6986 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z366 68),(R Z4035 u78 78),Z7639,(R u68 Z366 68)⟩,⟨Z1218,(R (R Z5119 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2196,Z6549,Z2196,Z2196⟩,⟨(R u121 (R u115 Z3036 115) 121),(R Z7089 u104 104),(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨Z644,(R Z4358 u91 91),(R (R Z7756 u104 104) u111 111),Z644⟩,⟨Z1495,(R Z5355 u90 90),Z1495,Z1495⟩,⟨Z2418,(R (R Z6778 u13 13) u64 64),Z2418,Z2418⟩,⟨(R Z3260 u111 111),(R Z7196 u104 104),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7357 u13 13),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4795 u78 78) u90 90),Z917,Z917⟩,⟨(R u4 Z1834 4),(R (R Z5606 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6905,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z237,Z3829,(R Z7477 u104 104),Z237⟩,⟨Z1116,Z4967,Z1116,Z1116⟩,⟨Z2033,Z5835,Z2033,Z2033⟩,⟨(R Z2909 u104 104),(R (R Z7024 u104 104) u111 111),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z436,Z4143,(R Z7666 u64 64),Z436⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5193 u90 90) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6721,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3089,Z7126,Z3089,Z3089⟩⟩,⟨⟨Z671,(R (R Z4456 u32 32) u96 96),Z7787,Z671⟩,⟨(R Z1521 u32 32),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6803 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3341,Z7228,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,(R (R Z7389 u13 13) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),(R (R Z6926 u13 13) u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z290,Z3873,(R Z7519 u111 111),Z290⟩,⟨Z1134,Z4999,Z1134,Z1134⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6129,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2933 121),Z7049,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4206,(R Z7694 u111 111),(R Z540 u91 91)⟩,⟨Z1364,(R (R Z5241 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2296,Z6741,Z2296,Z2296⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7149 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z731 u13 13),Z4502,(R Z7819 u104 104),(R Z731 u13 13)⟩,⟨Z1593,(R Z5478 u91 91),Z1593,Z1593⟩,⟨(R u115 Z2644 115),Z6834,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3388,Z7253,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3725,(R Z7428 u104 104),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),(R Z4858 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1947,Z5683,Z1947,Z1947⟩,⟨(R u53 Z2809 53),(R Z6945 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,(R Z3974 u78 78),Z7568,Z330⟩,⟨Z1176,Z5034,Z1176,Z1176⟩,⟨(R u106 Z2177 106),Z6409,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2973 121),Z7068,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4290 u90 90),Z7723,(R u68 Z574 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5318 u90 90) u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2368,Z6760,Z2368,Z2368⟩,⟨Z3206,(R Z7174 u13 13),Z3206,Z3206⟩⟩,⟨⟨(R Z757 u111 111),Z4647,(R (R Z7847 u64 64) u111 111),(R Z757 u111 111)⟩,⟨(R Z1706 u113 113),(R (R Z5520 u32 32) u96 96),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2684,(R Z6855 u64 64),Z2684,Z2684⟩,⟨Z3470,(R Z7290 u111 111),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R Z7339 u13 13),(R u1 Z12 1)⟩,⟨Z882,(R Z4745 u78 78),Z882,Z882⟩,⟨Z1802,(R (R Z5589 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u53 Z2724 53),Z6892,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3793,(R Z7458 u111 111),(R u1 Z176 1)⟩,⟨Z1097,Z4925,Z1097,Z1097⟩,⟨Z1998,Z5792,Z1998,Z1998⟩,⟨(R Z2881 u64 64),Z6992,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4069 u32 32) u96 96),Z7644,(R Z384 u104 104)⟩,⟨(R Z1230 u96 96),(R (R Z5125 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2212,Z6561,Z2212,Z2212⟩,⟨Z3072,(R Z7104 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4372 u32 32) u96 96),(R Z7762 u64 64),(R Z648 u78 78)⟩,⟨Z1499,(R Z5386 u90 90),Z1499,Z1499⟩,⟨(R Z2426 u48 48),Z6783,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨(R u112 Z3293 112),Z7200,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R (R Z7361 u13 13) u64 64),(R u65 Z30 65)⟩,⟨(R u115 Z950 115),(R (R Z4805 u78 78) u91 91),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u68 Z1848 68),(R (R Z5621 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z6910,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z249,Z3837,(R Z7485 u64 64),Z249⟩,⟨Z1120,(R (R Z4980 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2046,Z5871,Z2046,Z2046⟩,⟨(R u57 Z2916 57),(R Z7031 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z461,Z4166,(R Z7679 u111 111),Z461⟩,⟨Z1302,(R Z5202 u90 90),Z1302,Z1302⟩,⟨(R (R Z2268 u42 42) u48 48),Z6727,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3096,Z7132,Z3096,Z3096⟩⟩,⟨⟨Z705,(R (R Z4463 u32 32) u96 96),(R Z7793 u64 64),Z705⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2582,(R Z6815 u111 111),Z2582,Z2582⟩,⟨Z3355,(R Z7237 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,(R (R Z7394 u13 13) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4838 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),(R (R Z5650 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2781 117),(R Z6930 u13 13),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z304,Z3877,(R Z7525 u104 104),Z304⟩,⟨Z1146,Z5004,Z1146,Z1146⟩,⟨(R u121 Z2125 121),Z6220,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R Z7053 u13 13),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4238,Z7700,(R Z545 u91 91)⟩,⟨Z1396,(R (R Z5246 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2320 u13 13),(R Z6745 u111 111),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7159 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z736,Z4538,(R Z7827 u111 111),Z736⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5486 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u115 Z2649 115),Z6839,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3415,Z7261,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3730,(R Z7433 u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z4873 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1959,Z5696,Z1959,Z1959⟩,⟨(R u53 Z2822 53),(R Z6958 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3986 u78 78) u90 90),Z7578,(R u4 Z335 4)⟩,⟨Z1180,Z5055,Z1180,Z1180⟩,⟨(R u106 Z2181 106),Z6456,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7073,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4306 u90 90),(R Z7729 u64 64),(R u68 Z583 68)⟩,⟨(R Z1470 u13 13),(R Z5331 u90 90),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u106 Z2379 106),(R Z6764 u13 13),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3211,(R Z7179 u13 13),Z3211,Z3211⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4683,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1736 u42 42),Z5534,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u115 Z2694 115),(R Z6866 u111 111),(R u115 Z2694 115),(R u115 Z2694 115)⟩,⟨Z3488,(R Z7296 u13 13),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7344 u13 13),(R u1 Z16 1)⟩,⟨Z891,(R (R Z4752 u78 78) u90 90),Z891,Z891⟩,⟨Z1813,(R (R Z5595 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u53 Z2729 53),Z6897,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3800,Z7464,(R u65 Z208 65)⟩,⟨Z1102,(R Z4949 u90 90),Z1102,Z1102⟩,⟨Z2022,Z5813,Z2022,Z2022⟩,⟨Z2894,Z7005,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z418 65),Z4085,Z7648,(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),Z5135,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2236 u111 111),(R Z6592 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3076,(R Z7115 u111 111),Z3076,Z3076⟩⟩,⟨⟨Z663,(R (R Z4426 u32 32) u96 96),(R Z7766 u111 111),Z663⟩,⟨Z1507,(R Z5393 u90 90),Z1507,Z1507⟩,⟨(R u112 Z2499 112),Z6789,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u112 Z3304 112),(R Z7209 u104 104),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7373 u13 13),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R (R Z5626 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R Z6914 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z257,Z3858,Z7502,Z257⟩,⟨Z1124,(R (R Z4987 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z2055 u48 48),Z5985,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7036 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4178,(R Z7684 u64 64),(R (R Z487 u78 78) u90 90)⟩,⟨Z1311,(R Z5220 u91 91),Z1311,Z1311⟩,⟨(R u112 Z2275 112),(R Z6732 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3100,(R Z7136 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z713,(R (R Z4468 u32 32) u96 96),(R (R Z7805 u104 104) u111 111),Z713⟩,⟨Z1565,(R Z5452 u91 91),Z1565,Z1565⟩,⟨Z2601,Z6824,Z2601,Z2601⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3684,Z7400,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4846 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z5659,Z1924,Z1924⟩,⟨(R u117 Z2785 117),Z6936,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z316,Z3881,(R Z7540 u104 104),Z316⟩,⟨Z1160,Z5011,Z1160,Z1160⟩,⟨(R u106 Z2166 106),(R Z6256 u13 13),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7058 u13 13),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4254 u90 90) u91 91),(R Z7706 u104 104),(R u4 Z554 4)⟩,⟨Z1409,Z5267,Z1409,Z1409⟩,⟨(R Z2344 u111 111),Z6749,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3180 u64 64),Z7163,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z743,Z4598,(R (R Z7836 u64 64) u104 104),Z743⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5509 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u115 (R Z2661 u113 113) 115),(R Z6845 u111 111),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,⟨Z3422,(R Z7275 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,Z7439,(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R Z4880 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1970,Z5721,Z1970,Z1970⟩,⟨(R u117 Z2836 117),Z6972,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7594 u111 111),(R u4 Z345 4)⟩,⟨Z1189,(R Z5079 u90 90),Z1189,Z1189⟩,⟨(R u106 Z2185 106),Z6496,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3002 57),Z7078,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4319 u32 32) u91 91) u96 96),(R Z7738 u111 111),(R u68 Z590 68)⟩,⟨Z1474,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1474,Z1474⟩,⟨(R u112 Z2388 112),(R Z6769 u13 13),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3234 u64 64),(R (R Z7185 u13 13) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4714,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u106 Z1746 106),Z5551,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u115 Z2700 115),(R Z6875 u111 111),(R u115 Z2700 115),(R u115 Z2700 115)⟩,⟨Z3495,(R (R Z7301 u13 13) u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R (R Z7350 u13 13) u111 111),(R u65 Z21 65)⟩,⟨Z913,(R (R Z4785 u78 78) u90 90),Z913,Z913⟩,⟨(R u4 Z1827 4),(R (R Z5600 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),(R Z6901 u13 13),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R Z7471 u111 111),(R u65 Z218 65)⟩,⟨Z1108,(R Z4958 u91 91),Z1108,Z1108⟩,⟨(R (R Z2027 u104 104) u111 111),Z5826,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2903,Z7018,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z427 65),(R Z4130 u91 91),Z7656,(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z5163,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2241 u111 111),(R Z6715 u13 13),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3084,(R Z7122 u104 104),Z3084,Z3084⟩⟩,⟨⟨Z667,(R (R Z4439 u32 32) u96 96),(R Z7779 u111 111),Z667⟩,⟨Z1517,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1517,Z1517⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6794,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,(R (R Z7384 u13 13) u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),(R (R Z5631 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),(R Z6920 u13 13),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3862,(R Z7511 u64 64),(R Z276 u78 78)⟩,⟨Z1128,Z4993,Z1128,Z1128⟩,⟨(R u57 Z2100 57),Z6061,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),Z7043,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z515,Z4199,Z7689,Z515⟩,⟨Z1349,(R (R Z5235 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u106 Z2282 106),Z6737,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3104,(R Z7142 u111 111),Z3104,Z3104⟩⟩,⟨⟨Z723,Z4490,Z7810,Z723⟩,⟨Z1570,(R Z5462 u91 91),Z1570,Z1570⟩,⟨(R Z2608 u113 113),(R Z6828 u64 64),(R Z2608 u113 113),(R Z2608 u113 113)⟩,⟨Z3382,Z7249,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3692,Z7409,(R u4 Z145 4)⟩,⟨Z1023,(R Z4851 u78 78),Z1023,Z1023⟩,⟨Z1937,Z5672,Z1937,Z1937⟩,⟨(R u117 Z2789 117),Z6941,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z323,Z3885,(R Z7558 u111 111),Z323⟩,⟨Z1166,Z5027,Z1166,Z1166⟩,⟨(R u106 Z2173 106),Z6309,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2950 57),(R Z7064 u13 13),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4264 u32 32) u90 90) u96 96),(R Z7719 u104 104),(R u4 Z561 4)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z5290,(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2348,Z6755,Z2348,Z2348⟩,⟨Z3197,(R Z7169 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z753 u111 111),Z4626,(R (R Z7840 u104 104) u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1692 65),(R (R Z5515 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6851,Z2666,Z2666⟩,⟨Z3456,Z7283,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3750,(R Z7443 u64 64),(R u68 Z168 68)⟩,⟨Z1077,(R Z4892 u78 78),Z1077,Z1077⟩,⟨Z1975,Z5729,Z1975,Z1975⟩,⟨(R u117 Z2846 117),(R Z6981 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4014 u78 78),(R Z7604 u64 64),(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),(R (R Z5102 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,Z6537,Z2189,Z2189⟩,⟨(R u57 Z3015 57),Z7083,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z638,(R Z4338 u91 91),Z7750,Z638⟩,⟨Z1481,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1481,Z1481⟩,⟨Z2414,(R (R Z6773 u13 13) u104 104),Z2414,Z2414⟩,⟨Z3244,Z7191,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z843 65),(R Z4733 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5558,Z1765,Z1765⟩,⟨Z2705,(R (R Z6882 u64 64) u111 111),Z2705,Z2705⟩,⟨Z3505,(R Z7305 u13 13),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R (R Z7329 u13 13) u111 111),(R u1 Z9 1)⟩,⟨(R Z859 u113 113),(R Z4740 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1796,Z5585,Z1796,Z1796⟩,⟨(R u53 Z2721 53),Z6889,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3776,Z7451,(R u68 Z173 68)⟩,⟨Z1090,(R (R Z4908 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1984,Z5751,Z1984,Z1984⟩,⟨Z2875,Z6988,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z371 68),(R Z4038 u78 78),(R Z7640 u111 111),(R u68 Z371 68)⟩,⟨Z1221,(R (R Z5121 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2198,Z6553,Z2198,Z2198⟩,⟨(R u121 Z3037 121),Z7093,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z645,(R Z4362 u91 91),(R (R Z7758 u64 64) u104 104),Z645⟩,⟨Z1496,(R Z5369 u90 90),Z1496,Z1496⟩,⟨Z2419,Z6779,Z2419,Z2419⟩,⟨(R Z3261 u111 111),Z7197,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7358 u13 13),(R u65 Z26 65)⟩,⟨Z938,(R (R Z4798 u78 78) u90 90),Z938,Z938⟩,⟨(R u4 Z1836 4),(R (R Z5607 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),Z6906,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z242,Z3830,(R Z7480 u111 111),Z242⟩,⟨Z1117,Z4971,Z1117,Z1117⟩,⟨Z2034,Z5836,Z2034,Z2034⟩,⟨(R Z2910 u104 104),(R (R Z7026 u64 64) u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z440,Z4146,(R Z7672 u64 64),Z440⟩,⟨Z1290,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1290,Z1290⟩,⟨(R (R Z2265 u42 42) u48 48),Z6722,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3091,(R Z7127 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z672,(R (R Z4457 u32 32) u96 96),(R Z7788 u111 111),Z672⟩,⟨Z1535,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1535,Z1535⟩,⟨Z2560,Z6804,Z2560,Z2560⟩,⟨Z3351,(R Z7232 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,(R (R Z7391 u13 13) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),(R (R Z5647 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z6927 u13 13),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z301,Z3874,Z7520,Z301⟩,⟨Z1135,Z5000,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6172 u13 13),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2934 121),(R Z7050 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z541,Z4218,(R Z7696 u64 64),Z541⟩,⟨Z1365,(R (R Z5243 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2316,(R Z6742 u104 104),Z2316,Z2316⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7150,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z732,Z4506,(R Z7821 u104 104),Z732⟩,⟨Z1594,(R Z5479 u91 91),Z1594,Z1594⟩,⟨(R u115 Z2645 115),Z6835,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3390,(R Z7254 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3726,Z7430,(R u4 Z155 4)⟩,⟨(R u53 Z1043 53),(R Z4868 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1948,Z5684,Z1948,Z1948⟩,⟨(R u53 Z2810 53),Z6946,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z332,(R Z3978 u78 78),Z7574,Z332⟩,⟨Z1177,Z5035,Z1177,Z1177⟩,⟨(R u106 Z2178 106),(R Z6425 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2974 121),Z7070,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4291 u90 90),(R Z7726 u64 64),(R u68 Z577 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5319 u90 90) u91 91),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z6761 u111 111),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3207,(R Z7176 u13 13),Z3207,Z3207⟩⟩,⟨⟨Z758,Z4678,(R (R Z7850 u64 64) u111 111),Z758⟩,⟨Z1712,Z5523,Z1712,Z1712⟩,⟨(R Z2690 u51 51),(R Z6860 u111 111),(R Z2690 u51 51),(R Z2690 u51 51)⟩,⟨Z3471,(R (R Z7291 u64 64) u111 111),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3551,(R (R Z7340 u13 13) u111 111),(R u1 Z13 1)⟩,⟨Z885,(R Z4748 u78 78),Z885,Z885⟩,⟨(R u115 Z1803 115),(R (R Z5590 u32 32) u96 96),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u53 Z2725 53),Z6893,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3795,Z7459,(R u65 Z202 65)⟩,⟨Z1098,(R (R (R Z4939 u32 32) u90 90) u96 96),Z1098,Z1098⟩,⟨Z2000,Z5793,Z2000,Z2000⟩,⟨(R Z2883 u64 64),Z6997,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4070 u32 32) u96 96),Z7645,Z387⟩,⟨Z1231,(R (R Z5126 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2215,(R Z6565 u64 64),Z2215,Z2215⟩,⟨(R Z3073 u64 64),Z7108,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z649 u78 78),Z4407,(R Z7763 u111 111),(R Z649 u78 78)⟩,⟨Z1500,(R Z5387 u90 90),Z1500,Z1500⟩,⟨(R u112 Z2492 112),Z6784,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u112 Z3296 112),(R Z7201 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7366 u13 13),(R u65 Z31 65)⟩,⟨(R u115 Z956 115),(R (R Z4807 u78 78) u91 91),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u68 Z1853 68),(R (R Z5622 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z6911 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z250,Z3840,(R Z7486 u111 111),Z250⟩,⟨Z1121,(R (R Z4982 u32 32) u96 96),Z1121,Z1121⟩,⟨(R Z2051 u48 48),Z5872,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2917 57),(R Z7033 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4167,(R Z7681 u64 64),(R Z462 u42 42)⟩,⟨Z1305,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1305,Z1305⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6728 u111 111),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3097,Z7133,Z3097,Z3097⟩⟩,⟨⟨Z710,(R (R Z4465 u32 32) u96 96),(R (R Z7795 u64 64) u111 111),Z710⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2585,Z6818,Z2585,Z2585⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,(R (R Z7395 u13 13) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4840 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),(R (R Z5651 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2782 117),(R (R Z6931 u13 13) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z306,Z3878,(R Z7528 u111 111),Z306⟩,⟨Z1156,Z5008,Z1156,Z1156⟩,⟨(R u121 Z2126 121),(R Z6224 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),(R Z7055 u13 13),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z546,Z4242,Z7701,Z546⟩,⟨Z1398,Z5259,Z1398,Z1398⟩,⟨(R Z2321 u13 13),Z6746,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3158,(R (R Z7160 u104 104) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z737,Z4542,(R (R Z7831 u64 64) u111 111),Z737⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5487 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u115 Z2658 115),(R Z6842 u104 104),(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3417,(R Z7262 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,Z7434,(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z4874 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1967,Z5703,Z1967,Z1967⟩,⟨(R u117 (R u115 Z2833 115) 117),Z6961,(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3988 u78 78) u90 90),Z7579,(R u4 Z339 4)⟩,⟨Z1181,Z5056,Z1181,Z1181⟩,⟨(R u106 Z2182 106),(R Z6481 u111 111),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7075,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4315 u91 91),(R (R Z7731 u64 64) u111 111),(R u68 Z586 68)⟩,⟨(R Z1471 u13 13),(R Z5332 u90 90),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u106 Z2380 106),(R Z6766 u13 13),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3231,(R (R Z7182 u13 13) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4686,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R Z1738 u42 42),Z5539,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u115 Z2696 115),(R Z6870 u104 104),(R u115 Z2696 115),(R u115 Z2696 115)⟩,⟨Z3489,(R Z7297 u13 13),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R (R Z7347 u13 13) u104 104),(R u1 Z17 1)⟩,⟨Z897,(R (R (R Z4755 u32 32) u78 78) u96 96),Z897,Z897⟩,⟨Z1818,(R (R Z5596 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2731 53),(R Z6898 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3801,Z7466,(R u65 Z212 65)⟩,⟨Z1104,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1104,Z1104⟩,⟨(R (R Z2024 u104 104) u111 111),Z5814,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2896,(R Z7006 u111 111),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z421 65),Z4107,(R Z7649 u111 111),(R u65 Z421 65)⟩,⟨Z1235,Z5136,Z1235,Z1235⟩,⟨(R Z2237 u111 111),(R Z6680 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3077 u64 64),(R Z7117 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z664,(R (R Z4434 u32 32) u96 96),(R (R Z7767 u64 64) u111 111),Z664⟩,⟨Z1508,(R Z5394 u90 90),Z1508,Z1508⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6790 u111 111),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u112 Z3307 112),Z7211,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R Z7376 u13 13) u64 64),Z35⟩,⟨(R u4 Z976 4),(R Z4818 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R (R Z5628 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z6915,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z264,Z3859,Z7504,Z264⟩,⟨Z1125,(R (R Z4988 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z2056 u48 48),Z5989,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2922 57),(R Z7037 u13 13),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z493,Z4182,(R (R Z7686 u64 64) u111 111),Z493⟩,⟨Z1313,(R Z5221 u91 91),Z1313,Z1313⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6733,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3101,(R Z7139 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z714,Z4470,(R Z7806 u104 104),Z714⟩,⟨Z1566,(R Z5455 u91 91),Z1566,Z1566⟩,⟨Z2602,Z6825,Z2602,Z2602⟩,⟨Z3376,(R Z7245 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3689,Z7401,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4847 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1925,Z5660,Z1925,Z1925⟩,⟨(R u117 Z2786 117),Z6937,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z317,Z3882,Z7544,Z317⟩,⟨Z1161,Z5021,Z1161,Z1161⟩,⟨(R u106 Z2167 106),(R Z6260 u13 13),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2946,(R Z7059 u13 13),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z7711 u64 64),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),Z5277,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2345 u111 111),Z6750,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3181 u64 64),(R Z7164 u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z745,Z4606,(R (R Z7837 u104 104) u111 111),Z745⟩,⟨Z1659,(R (R Z5510 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u115 (R Z2662 u113 113) 115),Z6846,(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩,⟨Z3424,(R Z7279 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,Z7440,(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R Z4881 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u104 104),Z5722,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 (R u115 Z2843 115) 117),(R Z6976 u104 104),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7595,(R u4 Z346 4)⟩,⟨Z1192,(R Z5080 u90 90),Z1192,Z1192⟩,⟨(R u106 Z2186 106),Z6517,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3003 57),(R Z7079 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4322 u91 91),(R Z7740 u64 64),(R u68 Z592 68)⟩,⟨Z1476,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1476,Z1476⟩,⟨(R u106 Z2391 106),(R Z6770 u13 13),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3235 u64 64),(R Z7186 u13 13),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z811,Z4719,Z811,Z811⟩,⟨(R u106 Z1752 106),Z5553,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u115 Z2701 115),(R Z6878 u111 111),(R u115 Z2701 115),(R u115 Z2701 115)⟩,⟨Z3498,(R Z7302 u13 13),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7352 u13 13) u64 64),(R u65 Z22 65)⟩,⟨(R Z914 u90 90),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1828 4),(R (R Z5602 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z6902,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3826,Z7472,(R u65 Z219 65)⟩,⟨Z1110,(R Z4963 u91 91),Z1110,Z1110⟩,⟨(R (R Z2028 u104 104) u111 111),Z5827,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2906 u104 104),(R Z7019 u111 111),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4138 u32 32) u96 96),(R Z7657 u111 111),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5168,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨Z3085,Z7123,Z3085,Z3085⟩⟩,⟨⟨Z668,(R (R Z4446 u32 32) u96 96),(R Z7783 u104 104),Z668⟩,⟨Z1518,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1518,Z1518⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6795,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3323,(R Z7224 u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,(R (R (R Z7385 u13 13) u104 104) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),(R (R Z5639 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),(R Z6921 u13 13),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3864,Z7513,(R Z279 u78 78)⟩,⟨Z1129,Z4994,Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z6064,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),Z7044,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z517,(R (R Z4201 u32 32) u96 96),(R Z7691 u104 104),Z517⟩,⟨Z1353,(R (R Z5236 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u106 Z2284 106),Z6738,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7143,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z724,Z4491,(R Z7812 u111 111),Z724⟩,⟨Z1571,(R Z5473 u91 91),Z1571,Z1571⟩,⟨(R Z2609 u113 113),Z6829,(R Z2609 u113 113),(R Z2609 u113 113)⟩,⟨Z3384,Z7250,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3696,(R Z7420 u111 111),(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),(R Z4855 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1939,Z5676,Z1939,Z1939⟩,⟨Z2805,Z6942,Z2805,Z2805⟩⟩,⟨⟨Z327,Z3886,Z7562,Z327⟩,⟨Z1167,Z5028,Z1167,Z1167⟩,⟨(R u106 Z2174 106),Z6312,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2951 57),(R (R Z7065 u13 13) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4266 u90 90),(R (R Z7720 u104 104) u111 111),(R u4 Z563 4)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),Z5310,(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2356,Z6757,Z2356,Z2356⟩,⟨Z3199,(R Z7170 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R Z754 u111 111),Z4634,(R (R (R Z7841 u64 64) u104 104) u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1698 65),(R (R Z5517 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,Z6852,Z2677,Z2677⟩,⟨Z3465,(R Z7284 u111 111),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3752,Z7444,(R u68 Z169 68)⟩,⟨Z1081,(R Z4899 u78 78),Z1081,Z1081⟩,⟨(R Z1976 u104 104),Z5730,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2847 117),Z6982,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4018 u78 78),Z7633,(R u4 Z353 4)⟩,⟨Z1211,(R (R Z5115 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2190,Z6541,Z2190,Z2190⟩,⟨(R u121 Z3026 121),Z7084,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z639,(R Z4346 u91 91),(R Z7751 u111 111),Z639⟩,⟨Z1484,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1484,Z1484⟩,⟨Z2415,(R Z6774 u13 13),Z2415,Z2415⟩,⟨Z3246,Z7192,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4735 u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5565,Z1787,Z1787⟩,⟨Z2707,(R Z6883 u64 64),Z2707,Z2707⟩,⟨Z3527,(R (R Z7306 u13 13) u64 64),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34878 ok34878)
