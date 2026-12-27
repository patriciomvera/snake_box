import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s34191 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440941) (lf 140749837140024) (lf 90117)) (node (lf 11879653543) (lf 1144039658604183652) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 9150611993433217990732) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052578913616040) (lf 738667310877016076) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1646725) (lf 3277151) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 1117005965339246620) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 1022407285298987028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 999877188910809102) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 125351036682247) (lf 10805715085) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 14362001472) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108007568621101254) (lf 1022435873675477028) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 17114800375) (lf 1153018271696814102) (lf 17114800375) (lf 17114800375))) (node (node (lf 51129237069845) (lf 1144009971790233646) (lf 51129237069845) (lf 51129237069845)) (node (lf 105016045559963) (lf 9372026947921477763116) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 1022425980218163268) (lf 1859779) (lf 1859779)) (node (lf 17249067257) (lf 936836689597956128) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1138823) (lf 3227961) (lf 140751448539216) (lf 1138823)) (node (lf 11611234443) (lf 1144052852877934716) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 9298276031209849946212) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 855760901188861964) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 3391851) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 95669054717996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297806) (lf 1022405086409916438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419117745) (lf 846764700808249364) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 801725406134829203) (lf 13825064965) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 9002839869819446395028) (lf 125358150811726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777865) (lf 140752723427366) (lf 1777865) (lf 1777865)) (node (lf 13872496542763149099064) (lf 1153012774407028762) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1335331) (lf 1026922978548154426) (lf 1335331) (lf 1335331)) (node (lf 35738356244527) (lf 9371981913024715604014) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074083391570215076) (lf 1022439175700070488) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227913) (lf 1153022670682914852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3178821) (lf 1153049061109858372) (lf 1220741)) (node (lf 97318390292645) (lf 963864884028997660) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458688525) (lf 103363489062924) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315497005) (lf 5903624714399380570126) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524526737) (lf 112161863598126) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178595473) (lf 103364428587034) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395718072385586) (lf 7010591491709087449108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 16912449541) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577257623) (lf 139653278580836) (lf 16577257623) (lf 16577257623)) (node (lf 69825364418639) (lf 1022421581366280248) (lf 69825364418639) (lf 69825364418639)) (node (lf 9187586568371679461560) (lf 972862188082102298) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 99517413531813) (lf 139647037456448) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187618644951072) (lf 9150666023434607001652) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 9076870067985174806694) (lf 846758103201513484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178773) (lf 1153022671488221232) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335877) (lf 3440975) (lf 1153043564893814872) (lf 335877)) (node (lf 8707655931444491223180) (lf 963872580610506780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1022408384407977998) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 1153018271159943182) (lf 8523735143) (lf 8523735143))) (node (node (lf 927837190347636870) (lf 3441023) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959840787) (lf 131953475846196) (lf 3959840787) (lf 3959840787)) (node (lf 16376332436) (lf 1022424878290599968) (lf 16376332436) (lf 16376332436)) (node (lf 16712114405) (lf 1153035863748902932) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780629) (lf 1116987274514333740) (lf 10805780629) (lf 10805780629)) (node (lf 94300641436780481642561560) (lf 8486313016404165951532) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 17248805025) (lf 114361826566224) (lf 17248805025) (lf 17248805025)) (node (lf 139104597409980) (lf 828750298540867616) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 11745419427) (lf 1135020364721520718) (lf 11745419427) (lf 11745419427)) (node (lf 47834058006599) (lf 1135032458745249856) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 846761401736445964) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277089) (lf 1044931877553274928) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 104466221858878) (lf 155655)) (node (lf 12416524453) (lf 1117019160351539302) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 9150621000632472748108) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 846773496364531724) (lf 893003) (lf 893003))) (node (node (lf 1384601) (lf 3391845) (lf 1384601) (lf 1384601)) (node (lf 105015240155279) (lf 1144031961552699420) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945543) (lf 103364025933844) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488510795824) (lf 5903633724897170210836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027071633) (lf 136347495137287) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995749) (lf 16643981376) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108007568553853078) (lf 140752723410980) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783975) (lf 8560226081394077073430) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129505521677) (lf 963869285229969460) (lf 51129505521677) (lf 51129505521677)) (node (lf 846779546229620890) (lf 9297996778346138517550) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304280644) (lf 140752723673156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249050865) (lf 972865486616985632) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3359035) (lf 140752388063326) (lf 1335435)) (node (lf 12550758539) (lf 12482723868) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 9372063008604333998182) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 891789698207891468) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 112161729380396) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523156041) (lf 124807187447830) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445818464107209818288) (lf 720657310414012436) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10182728842672787832836) (lf 14362402902) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416606359) (lf 138552290541646) (lf 12416606359) (lf 12416606359)) (node (lf 16711884953) (lf 1022421580829409328) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456441) (lf 828747000005984282) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013838499) (lf 112159112134720) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 127558583386204) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178765) (lf 140748494962724) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122887) (lf 3293509) (lf 1153035867104346182) (lf 122887)) (node (lf 103915460059277) (lf 1026916379263352860) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140365) (lf 1022425976460066828) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177901) (lf 1153003977508569102) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828891447050372) (lf 3539321) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833321) (lf 126455514972206) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432081) (lf 1022431474957811738) (lf 14027432081) (lf 14027432081)) (node (lf 2023651) (lf 936852086518841364) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 17046741118) (lf 3825410071) (lf 3825410071)) (node (lf 1107986675349635222) (lf 139653412798566) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2089183) (lf 1022431476971077688) (lf 2089183) (lf 2089183)) (node (lf 1040507) (lf 140747823874074) (lf 1040507) (lf 1040507))) (node (node (lf 8412490009117514285188) (lf 1026932874152804428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 8412634134196832010298) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 7674512144379207122956) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 999902483181191216) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598033) (lf 3211601) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 117653516058652) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 124807187382286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 140750105985038) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 125353386082309) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 12482773050) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 124805307924512) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072821) (lf 140747421220884) (lf 2072821) (lf 2072821))) (node (node (lf 14563942553) (lf 810743599364210734) (lf 14563942553) (lf 14563942553)) (node (lf 16711622825) (lf 9371783753541599313964) (lf 16711622825) (lf 16711622825)) (node (lf 17248690337) (lf 12617277532) (lf 17248690337) (lf 17248690337)) (node (lf 14093884496544902398014) (lf 936852087324147744) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1384489) (lf 1035945570965700694) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1144040757645852736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659625) (lf 1153006176397639692) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227941) (lf 855787295641944120) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 936856487249707076) (lf 548875)) (node (lf 15637881001) (lf 1144040757645852679) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 9372062995410194464846) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 7231952416195958210572) (lf 811051) (lf 811051))) (node (node (lf 1138699) (lf 3359079) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 1144039658134208540) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967695) (lf 1022425976996937748) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419363537) (lf 6493947549655459119124) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812111379) (lf 11543830572) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 117661435084876) (lf 103916265447573) (lf 103916265447573)) (node (lf 1549287205854838808) (lf 124807187578918) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2023655) (lf 6789122479731647971354) (lf 2023655) (lf 2023655))) (node (node (lf 35736342732817) (lf 1080962875541815348) (lf 35736342732817) (lf 35736342732817)) (node (lf 139100906021037) (lf 8412634127599762243630) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132933) (lf 1022439174492110918) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195139) (lf 8560289137286418513952) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3522875) (lf 7674737355146901635140) (lf 1597603)) (node (lf 24741897609229) (lf 14362001436) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679563) (lf 1022398488668962828) (lf 1679563) (lf 1679563)) (node (lf 8389533805) (lf 1153035863212032012) (lf 8389533805) (lf 8389533805))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672337) (lf 126455380754476) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396576851988690042896) (lf 124804636835862) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 738671708923527188) (lf 958563) (lf 958563))) (node (node (lf 12147925139) (lf 15301927012) (lf 12147925139) (lf 12147925139)) (node (lf 12416508055) (lf 131955757547606) (lf 12416508055) (lf 12416508055)) (node (lf 14899822746) (lf 1022435874480783408) (lf 14899822746) (lf 14899822746)) (node (lf 136905641238713) (lf 855768597770256410) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894308389) (lf 131950321729600) (lf 55528894308389) (lf 55528894308389)) (node (lf 139650796044462) (lf 8486430114392524308532) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777063) (lf 5903597691702104670220) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293453) (lf 1153022670817132582) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3227975) (lf 1153043563685855302) (lf 1171591)) (node (lf 103915728511117) (lf 918833285130780700) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 1022439170599796748) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484301) (lf 7674566188674247294990) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593089371192508422) (lf 3391869) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8855234388183685070992) (lf 139649654702126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855378520966094717072) (lf 1044959918455324698) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 855765299235373076) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 94566925991980) (lf 5972893717) (lf 5972893717)) (node (lf 66524816023605) (lf 138555109113976) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967038159) (lf 1044959920468590648) (lf 14967038159) (lf 14967038159)) (node (lf 1711436586065756252) (lf 747685505248051232) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1368103) (lf 1117004866700378188) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 9371972912422530613306) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500754985) (lf 1153002877862707212) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227927) (lf 855780692398161968) (lf 3227927) (lf 3227927)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 136347495432220) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1022431474152505358) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 7674728318260832927758) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957261) (lf 229383) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 1153006177068728342) (lf 2007221) (lf 2007221))) (node (node (lf 1270046982567772170) (lf 927837189676056622) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1116994424494424216) (lf 9298077842039919706156) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 140752388227232) (lf 127555966140515) (lf 140752388227232) (lf 140752388227232)) (node (lf 141304358953183) (lf 140750106132512) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 7046766631) (lf 1035953267547095140) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 1144050653250650176) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803301) (lf 7010483400919983849484) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 7674701319752812838968) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 140750777450566) (lf 1138821)) (node (lf 3959808043) (lf 1135043454465704056) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 8855473108646722584676) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 936852085981970444) (lf 1941731) (lf 1941731))) (node (node (lf 5033385995) (lf 3211625) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959783715651750) (lf 1117024657037197340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131406606491791) (lf 124804502618132) (lf 131406606491791) (lf 131406606491791)) (node (lf 141303419347153) (lf 8191048004439824875540) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013707411) (lf 12483354682) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 136353133035596) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777879) (lf 1022431475763118118) (lf 1777879) (lf 1777879)) (node (lf 13872496543863466164312) (lf 8560009910810986151962) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1297071879269613584) (lf 1144013270325116980) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 138551150198964) (lf 9150611976940543574062) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074085041039229124) (lf 124808529150032) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 846773497975144484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3440961) (lf 8560226106682844512324) (lf 172037)) (node (lf 11068532859376786292772) (lf 16643981340) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1663115) (lf 1022407284762116108) (lf 1663115) (lf 1663115)) (node (lf 7315693645) (lf 1044912086343974924) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017453136196747268) (lf 3424627) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 91882494649641645491191848) (lf 139649520484396) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12396716465226405969936) (lf 1022407285701640218) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974931) (lf 792714904452071444) (lf 974931) (lf 974931))) (node (node (lf 10256777027746147745798) (lf 16107217008) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 126459138850916) (lf 12013854871) (lf 12013854871)) (node (lf 191321264979996) (lf 140749300326448) (lf 191321264979996) (lf 191321264979996)) (node (lf 136904835801273) (lf 891797394789285914) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274414891845003001860) (lf 138547525812288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35737953509409) (lf 9371972909123995729972) (lf 35737953509409) (lf 35737953509409)) (node (lf 9076870068535266394310) (lf 5903624713299868942348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244303) (lf 7231952435987167510576) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204807) (lf 3375437) (lf 140751447752784) (lf 204807)) (node (lf 130304812884133) (lf 1035926877187244060) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 1022399588314824718) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 747675609643401230) (lf 7584211047) (lf 7584211047))) (node (node (lf 783705509597364358) (lf 3539325) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 113261777895476) (lf 1466419) (lf 1466419)) (node (lf 16443449493) (lf 1022418281220735008) (lf 16443449493) (lf 16443449493)) (node (lf 8389566565) (lf 891794096254402580) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 1026915281966759980) (lf 10268893333) (lf 10268893333)) (node (lf 11511056563710483300376) (lf 8855220876281263800364) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 17248805081) (lf 107764756799556) (lf 17248805081) (lf 17248805081)) (node (lf 141304224653501) (lf 1153018272367902752) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10847144907794660253702) (lf 1026933973664432206) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758963909) (lf 1135020364117164096) (lf 13758963909) (lf 13758963909)) (node (lf 66527500738633) (lf 1153003977374351372) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195163) (lf 1153029268558086192) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646727) (lf 3293529) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 1080976068271767580) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 140752723230734) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 1153030365788028942) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 98964972404764) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 138550948364346) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 124807187562532) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 720658409925640214) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236565) (lf 1035923580867362862) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751532957843482) (lf 9371972904725949218860) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811075) (lf 17181409403) (lf 811075) (lf 811075)) (node (lf 1153061708850118846) (lf 7674728328156437577760) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 3825606697) (lf 1117018060839911524) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 9150512914241415659596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 8191075021639542636556) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309863) (lf 7674728341350577111096) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 1153043562746331192) (lf 155653)) (node (lf 12416524455) (lf 1144039658134208519) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 9298185946023162839116) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 1153011673955860492) (lf 909421) (lf 909421))) (node (node (lf 1253521) (lf 3318163) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 1026938369496236060) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644899552838074382) (lf 1022408384810631188) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 140747018567694) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 126450682527751) (lf 11879456909) (lf 11879456909)) (node (lf 11363716797751741415444) (lf 15301640256) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 999917878962077846) (lf 124805576359972) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16712130791) (lf 936852086653059094) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237069837) (lf 1144009971924451374) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399648923) (lf 9372062976718496792620) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 1022431477776384068) (lf 1859747) (lf 1859747)) (node (lf 17249067249) (lf 8191291205416773091360) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1204359) (lf 3277113) (lf 140751985410136) (lf 1204359)) (node (lf 11745452195) (lf 11543085084) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 9372063007504822370404) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 1153025967607234572) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 3457387) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 98967589650476) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 1022407285433204758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 7010483405318030360596) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220629) (lf 13825515598) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 126457662455886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2040025) (lf 1022418282294476848) (lf 2040025) (lf 2040025)) (node (lf 141303956300009) (lf 792718202986954778) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2617548835) (lf 1080966174076698682) (lf 2617548835) (lf 2617548835)) (node (lf 69823350956091) (lf 9298239972726016966702) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 1044959922616074328) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 855787294299766820) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3195205) (lf 7969930297422576746566) (lf 1351813)) (node (lf 97318390292621) (lf 1035922479140667420) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140421) (lf 124807187365900) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177957) (lf 8559955861018387841038) (lf 16175177957) (lf 16175177957))) (node (node (lf 774698310208405636) (lf 3424633) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849709) (lf 113261375242286) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432137) (lf 124807187480602) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 828743701471100948) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 16912523388) (lf 1253401) (lf 1253401)) (node (lf 855785096216887446) (lf 131956831289446) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 192422991355982) (lf 1022424879901212728) (lf 192422991355982) (lf 192422991355982)) (node (lf 9445854497302006923448) (lf 1153040262198132762) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 125905692598437) (lf 927853682350473292) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 9372062981116543303732) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 891816092124102704) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598021) (lf 3457359) (lf 140753058463836) (lf 598021)) (node (lf 8707709976289488486540) (lf 1080966172666970140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1022413881966198798) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1153022669206519822) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 1482931) (lf 136351522422836) (lf 1482931) (lf 1482931)) (node (lf 134154915709076) (lf 1022425977802244128) (lf 134154915709076) (lf 134154915709076)) (node (lf 2040053) (lf 972858889547218964) (lf 2040053) (lf 2040053))) (node (node (lf 12416393365) (lf 1135001673023848492) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 8855247897879028072492) (lf 12416622761) (lf 12416622761)) (node (lf 17248755921) (lf 124808529936464) (lf 17248755921) (lf 17248755921)) (node (lf 2089087) (lf 1153022670414479392) (lf 2089087) (lf 2089087))) (node (node (lf 127005338427555) (lf 1144027563976278094) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687899719) (lf 1144039658134208576) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751456828358694338600) (lf 693631314603229196) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326241) (lf 140749300269104) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 999903583498125374) (lf 548871)) (node (lf 15637749925) (lf 1135033558861054054) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 8855464089352839921742) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 792710506405560332) (lf 892971) (lf 892971))) (node (node (lf 1646745) (lf 3424613) (lf 1646745) (lf 1646745)) (node (lf 131404458762415) (lf 1035953265466703900) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967751) (lf 124807187431444) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312604388730732592) (lf 6789077440436839301140) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027202705) (lf 138547391594524) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995733) (lf 16912449600) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 1022413883576811558) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 1044917583902113814) (lf 17114783959) (lf 17114783959))) (node (node (lf 51129237020685) (lf 1026919680013271092) (lf 51129237020685) (lf 51129237020685)) (node (lf 855786745484361882) (lf 1116988373153087534) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076773038304280612) (lf 1022431477910601798) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249018097) (lf 999887084515459104) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597579) (lf 3391803) (lf 140753059151976) (lf 1597579)) (node (lf 6862972516324592599178) (lf 524316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 9372081023002843512934) (lf 5302231115) (lf 5302231115)) (node (lf 1071986468854513834) (lf 936825694481678348) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 13624369291) (lf 3408241) (lf 13624369291) (lf 13624369291)) (node (lf 35737416622097) (lf 113261241024556) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843434573) (lf 1022425977131155478) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464106941382832) (lf 8191075026037589147668) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182836929063844724740) (lf 15301640197) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308711) (lf 139651802185806) (lf 12819308711) (lf 12819308711)) (node (lf 14966939803) (lf 1022424879364341808) (lf 14966939803) (lf 14966939803)) (node (lf 141303956283625) (lf 1153022670011826202) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8338730055520019054755) (lf 113258623778880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 9297996781644673400884) (lf 17114325179) (lf 17114325179)) (node (lf 108202919607636519910162470) (lf 17181728860) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3195149) (lf 1153049058962374692) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3342661) (lf 8560262136579375169606) (lf 188423)) (node (lf 103915728511141) (lf 1035923578652311580) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458639373) (lf 1022431474018287628) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 1153006176531857422) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833297) (lf 131953073193006) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 1022435873004388378) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 972880883537870868) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 17046683655) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287171734) (lf 136355548954736) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14967038159) (lf 1022435875017654328) (lf 14967038159) (lf 14967038159)) (node (lf 1007675) (lf 1153049058291286042) (lf 1007675) (lf 1007675))) (node (node (lf 8412526037914533249156) (lf 1026932871938015239) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 9298077849736501100602) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 666609716838957068) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326229) (lf 1044938479454978096) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335897) (lf 3244369) (lf 335897) (lf 335897)) (node (lf 26941189349415) (lf 125351036977180) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027697804) (lf 1022424877082640398) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449731119) (lf 855762000700489742) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 126452897726469) (lf 5435957263) (lf 5435957263)) (node (lf 1532083) (lf 112162668904506) (lf 1532083) (lf 1532083)) (node (lf 52232775720983) (lf 1022439171941974048) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549813) (lf 8560289130689348747284) (lf 16980549813) (lf 16980549813))) (node (node (lf 14564139161) (lf 837765197128482862) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 1116987273641459756) (lf 16711622809) (lf 16711622809)) (node (lf 140752388292816) (lf 15235252316) (lf 140752388292816) (lf 140752388292816)) (node (lf 14093884496544365527102) (lf 103364831182880) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2751782949) (lf 1080981567239487574) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 1117024657037197376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 6493974566855176880140) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 936852088934760504) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 140750643232836) (lf 286739)) (node (lf 1400875) (lf 1144040758250029158) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 8486529212276024311894) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 7674674273965792755724) (lf 614443) (lf 614443))) (node (node (lf 1006739467) (lf 3408231) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 1080990361923141660) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439695047) (lf 936830092997951508) (lf 122609439695047) (lf 122609439695047)) (node (lf 141303419363505) (lf 6789095454835348815892) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812127763) (lf 11678031918) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 125358016593996) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 1022424878693253158) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023639) (lf 846764701210902554) (lf 2023639) (lf 2023639))) (node (node (lf 10625612834976674545680) (lf 1116991672560844852) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 139100905971885) (lf 8486430111093989425198) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644037) (lf 1044959921408114758) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260675) (lf 1153043561135718432) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 8191246189211708604484) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 15301640220) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 1022399588180606988) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 972854491500707852) (lf 7584194637) (lf 7584194637))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446953) (lf 131952938975276) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901283135817486237712) (lf 1044959918186889238) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958547) (lf 1153011674492731412) (lf 958547) (lf 958547))) (node (node (lf 12147957909) (lf 15435874309) (lf 12147957909) (lf 12147957909)) (node (lf 16577405095) (lf 136353804124246) (lf 16577405095) (lf 16577405095)) (node (lf 1654938) (lf 124806381666352) (lf 1654938) (lf 1654938)) (node (lf 141303956185305) (lf 1153025968546758682) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 55528894341157) (lf 131948912050183) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356228145) (lf 8486529193584326639668) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108608413863) (lf 7674485122781442850828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326221) (lf 140750106181670) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3260743) (lf 8560262142076933308496) (lf 1237127)) (node (lf 130304812916909) (lf 927840484519739420) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 1044959917515800588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484269) (lf 8560009904213916385294) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1080961229026328720) (lf 102266661453876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839151171) (lf 1022407286104293408) (lf 5839151171) (lf 5839151171)) (node (lf 8389599349) (lf 1153025968144105492) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825475609) (lf 918828890909671468) (lf 3825475609) (lf 3825475609)) (node (lf 66524279119913) (lf 139654620758136) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114587351) (lf 140752723574840) (lf 17114587351) (lf 17114587351)) (node (lf 1711436586065690716) (lf 7674638256163890004000) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10846892702916925472774) (lf 1135019265209892940) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953940561512800755716) (lf 9298239979323086733370) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642341) (lf 5903633720499123699724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277079) (lf 8560145030894435418160) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187975) (lf 3211609) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 139646432968732) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523139599) (lf 1022435872199081998) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194287) (lf 8191237152325639897102) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 1105948) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 1022413883442593828) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 6789122477532624715798) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 963865986695086126) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 9371864818334892130348) (lf 1531963) (lf 1531963)) (node (lf 140751985574048) (lf 127558584074344) (lf 140751985574048) (lf 140751985574048)) (node (lf 141304358953151) (lf 7674701306558673305632) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3288670245) (lf 1035953267681312868) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 1144052852273938496) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803273) (lf 7305631306099873546252) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211559) (lf 855785090444673080) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 114361826508880) (lf 1204357)) (node (lf 11745468587) (lf 1144050653720461432) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 9150621013826612281444) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 103363489005580) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1144046255204073500) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 1044959918052671508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419314385) (lf 1153006176934510612) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403111059) (lf 1089600) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 138552156323916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885015) (lf 1022435873809694758) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164280) (lf 1153009475872096282) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297071879269580816) (lf 1144013270459334708) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 138551150198956) (lf 9371972905825460846638) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003074085041039229092) (lf 1044959922079203408) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3473729) (lf 1153035866970128452) (lf 303109)) (node (lf 11068532859376786292748) (lf 16912449564) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1679437) (lf 1022408384273760268) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 140746884349964) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136398098436) (lf 3539315) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91882494582086001678942224) (lf 98967723868206) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448525) (lf 1022408385213284378) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 8560081965106489327636) (lf 974899) (lf 974899))) (node (node (lf 1252047977019793414) (lf 16107233392) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12819161239) (lf 131956697071716) (lf 12819161239) (lf 12819161239)) (node (lf 191323345494044) (lf 140752723509296) (lf 191323345494044) (lf 191323345494044)) (node (lf 9445854497302812360920) (lf 8560181047596826542106) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 99517413499043) (lf 139646432968709) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441187619047669808) (lf 8855473082258443518004) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9076870068535266394278) (lf 6051198665889813790732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260687) (lf 7674674293757002055728) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335879) (lf 3391821) (lf 1153043564356943952) (lf 335879)) (node (lf 130304812884109) (lf 1080962874132037660) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 1022401787338113038) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 1153012773601722382) (lf 8523751535) (lf 8523751535))) (node (node (lf 927820697673220230) (lf 3359103) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959857203) (lf 117659824472116) (lf 3959857203) (lf 3959857203)) (node (lf 16443285653) (lf 103364831240224) (lf 16443285653) (lf 16443285653)) (node (lf 8389566517) (lf 936830092528189460) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780631) (lf 1035922481221517356) (lf 10805780631) (lf 10805780631)) (node (lf 11511308769138242388008) (lf 9150368781461153497132) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14967054497) (lf 124807724630084) (lf 14967054497) (lf 14967054497)) (node (lf 140754468897004) (lf 846777895753285664) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 10847144907794593103878) (lf 1080977169192976462) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369609413) (lf 1144027563506122816) (lf 15369609413) (lf 15369609413)) (node (lf 66527500738601) (lf 5903651734897633214476) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178785) (lf 1153030368069730352) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187973) (lf 3342681) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 1117004865827602460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 1022399588717477908) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 936826793993306126) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715087) (lf 98965106622492) (lf 10805715087) (lf 10805715087)) (node (lf 64325255864341) (lf 139650460008506) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 1022425978070679588) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 8560009908611962896406) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236557) (lf 1080959577006932014) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104749883086422042) (lf 8855473077860397006892) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811043) (lf 936853182742134846) (lf 811043) (lf 811043)) (node (lf 1153061708849987774) (lf 882793494069411872) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7046832169) (lf 1117018059967332359) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 9371873843126332932172) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8855486620552901755048) (lf 8560009903114404757516) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326247) (lf 882806688208945208) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3522861) (lf 1153049060304551992) (lf 548869)) (node (lf 15637749927) (lf 1144039658738401380) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9371972922318135263308) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 747674510131773452) (lf 893027) (lf 893027))) (node (node (lf 1384593) (lf 3514795) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 1035945568885194780) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 1022413882368851988) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992464) (lf 1153043559927758862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940557) (lf 131948911755271) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447603) (lf 15435874368) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108007568621101206) (lf 1022439172210409508) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16712130775) (lf 140750106050582) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888187405) (lf 918833288956182580) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221098) (lf 9372080991117006307372) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1876069) (lf 124807723843652) (lf 1876069) (lf 1876069)) (node (lf 141304224751857) (lf 8560226086891635212320) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1597575) (lf 3309881) (lf 127555966140508) (lf 1597575)) (node (lf 12550791339) (lf 11677319196) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 9372081021903331885156) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 882782498953134092) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 3506539) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365801) (lf 102266124582956) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092016033906830) (lf 1022413882503069718) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107210014896) (lf 7305631310497920057364) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 29139004465171) (lf 13825531982) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 131955220676686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777817) (lf 103365904982064) (lf 1777817) (lf 1777817)) (node (lf 141303956299993) (lf 8560081968405024210970) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11208532131) (lf 1116994971095728186) (lf 11208532131) (lf 11208532131)) (node (lf 69823350956079) (lf 9372026949020989390894) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731273252903) (lf 140752723837016) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293449) (lf 936852087592583204) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3227973) (lf 936857580318883910) (lf 1613957)) (node (lf 103915460059301) (lf 1080958476085461020) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 1022421578413490188) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 1153002877996924942) (lf 16980517101) (lf 16980517101))) (node (node (lf 918813498284261508) (lf 3449251) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030849705) (lf 117659421818926) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178579145) (lf 1022424877887946778) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 1153022669609173012) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 16912449543) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270054) (lf 136354877866086) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1827031) (lf 1022425979412856888) (lf 1827031) (lf 1827031)) (node (lf 9445854496202495295672) (lf 999883785980575770) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125906229502117) (lf 927853682484691020) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 9372080995515052818484) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 7231790286609372577804) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227925) (lf 936852088397889584) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204817) (lf 3490127) (lf 1153049062854688862) (lf 204817)) (node (lf 8707709974640019669132) (lf 112155286831132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 1022418280012775438) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927727) (lf 891816089842401294) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 3539327) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 138550545711156) (lf 12550840499) (lf 12550840499)) (node (lf 16376168596) (lf 1022431475360464928) (lf 16376168596) (lf 16376168596)) (node (lf 16712114357) (lf 999880487445692436) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563877013) (lf 1144008872278605868) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 9371756731943835041836) (lf 12416622745) (lf 12416622745)) (node (lf 14564335777) (lf 118759873077336) (lf 14564335777) (lf 14564335777)) (node (lf 14093884496544902529118) (lf 855787294031331360) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15503581351) (lf 1144027564110495822) (lf 15503581351) (lf 15503581351)) (node (lf 47834057990211) (lf 1117019159478976576) (lf 47834057990211) (lf 47834057990211)) (node (lf 132506789404901) (lf 8191048000041778364428) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178789) (lf 1153043562209460272) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 1044939579771912254) (lf 155659)) (node (lf 12416589993) (lf 1144040757645852677) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 9371972923417646891086) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 8560081960708442816524) (lf 909411) (lf 909411))) (node (node (lf 1646761) (lf 3457381) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 1080989262411497500) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 1022421578950361108) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419363561) (lf 675621314140225556) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 139646903238684) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 17046683712) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882121) (lf 1022418281623388198) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089207) (lf 140747555438614) (lf 2089207) (lf 2089207))) (node (node (lf 1318945) (lf 1026919677798285319) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 1135002771931004974) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598382910851810972958756) (lf 1022435875957178438) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 1157564759124410608) (lf 1044923081460252704) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1335443) (lf 3440955) (lf 1153030369009254462) (lf 1335443)) (node (lf 1417261) (lf 13690830876) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 9372081032898448162936) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 8191291194421656813580) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446959) (lf 117659287601196) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434513) (lf 1022431474689376278) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818463007429755056) (lf 8560009907512451268628) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182836931263069331460) (lf 15301910628) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819308695) (lf 125358687682646) (lf 12819308695) (lf 12819308695)) (node (lf 1818826) (lf 1022425978875985968) (lf 1818826) (lf 1818826)) (node (lf 141303956283609) (lf 103364428529690) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1351717) (lf 117656670355520) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 1080962874132135988) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 1044959923018727518) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244301) (lf 792724800056721446) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3162439) (lf 999907975236386886) (lf 319495)) (node (lf 97318390243469) (lf 1080959575597105180) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625468941) (lf 1022435872064864268) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906676941) (lf 6493974567954688507918) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 797232803100295312) (lf 136351119769646) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16174948553) (lf 124804905271322) (lf 16174948553) (lf 16174948553)) (node (lf 1859763) (lf 103364025876500) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 17046757502) (lf 2214797333) (lf 2214797333)) (node (lf 1107989973884518550) (lf 138554572243056) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17114587351) (lf 124806918537272) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 738678305993293856) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 1035940073541779532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9298086856935755857978) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 8191020978444014092300) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162391) (lf 140750106263600) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598041) (lf 3260753) (lf 598041) (lf 598041)) (node (lf 26941189349391) (lf 126450682822684) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062962225558880396) (lf 1022425976594284558) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 1153025967741452302) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 131950455947269) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 113262180548666) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 1044959918857977888) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 1153043560330412052) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 95666437619758) (lf 1269787) (lf 1269787)) (node (lf 136901614280873) (lf 1135001672419377196) (lf 136901614280873) (lf 136901614280873)) (node (lf 122060287901856) (lf 122058407960670) (lf 122060287901856) (lf 122060287901856)) (node (lf 115457101795695841518534718) (lf 999902482107449376) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3288670247) (lf 1117010364258517078) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 1135039055815114816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 6789122472035066576908) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 103366441795640) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 936857586761334854) (lf 548883)) (node (lf 3154485291) (lf 1135039056419192944) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 8855473100950141190230) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 828739303424589836) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812045835) (lf 3424615) (lf 1812045835) (lf 1812045835)) (node (lf 131404458745999) (lf 1117019159478976540) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439694991) (lf 1022431474555158548) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303419347177) (lf 846761402273316884) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 11678048302) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 126457528238156) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691900403601495359512) (lf 1022425978204897318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2039929) (lf 720660608948895770) (lf 2039929) (lf 2039929))) (node (node (lf 1297054836503805968) (lf 1116991671687872519) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 103916332548268) (lf 8486529190285791756334) (lf 103916332548268) (lf 103916332548268)) (node (lf 134705812644005) (lf 140752723689542) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293443) (lf 1153049058693939232) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3375425) (lf 8560181070686570725444) (lf 1089541)) (node (lf 59926403915789) (lf 15435874332) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695947) (lf 1022401787203895308) (lf 1695947) (lf 1695947)) (node (lf 7584194605) (lf 1153040261258608652) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446929) (lf 136350985551916) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716465226540220432) (lf 140752723296278) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 958515) (lf 747678908178284564) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 15436128358) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405079) (lf 138552827412566) (lf 16577405079) (lf 16577405079)) (node (lf 14899822746) (lf 1022439173015715888) (lf 14899822746) (lf 14899822746)) (node (lf 141303956185273) (lf 882790195534528538) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88253503491431971867082756) (lf 136348368306240) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356228129) (lf 8855464075059188760628) (lf 35738356228129) (lf 35738356228129)) (node (lf 131407143297191) (lf 1152999579327774732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162383) (lf 855775194840023078) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3293511) (lf 999913472794525776) (lf 1368199)) (node (lf 130304007577741) (lf 963869282075574300) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 140752723214348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 1153011674090078222) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961593105863934074886) (lf 3441021) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1080961229026295952) (lf 12080119860) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16443449541) (lf 1022408385615937568) (lf 16443449541) (lf 16443449541)) (node (lf 8121131109) (lf 882786896999645204) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 927836090164428844) (lf 5972959257) (lf 5972959257)) (node (lf 66524816023593) (lf 139654889193596) (lf 66524816023593) (lf 66524816023593)) (node (lf 17114587343) (lf 104466221916222) (lf 17114587343) (lf 17114587343)) (node (lf 14020088513050675347548) (lf 792721501521838112) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811084653856798556166) (lf 1144026464464650316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931139) (lf 9372026955618059157562) (lf 13758931139) (lf 13758931139)) (node (lf 62129454227529) (lf 675616916093714444) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293463) (lf 1153025970023153712) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253511) (lf 3227993) (lf 1253511) (lf 1253511)) (node (lf 34637770743847) (lf 1026932871938015260) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232238784583) (lf 124804099964942) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 1153029266276384782) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 95666437472284) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 131953878499386) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1022418281489170468) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 846764700942467094) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627467) (lf 1026916381478387758) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909034) (lf 9371873825534146887724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 827491) (lf 17181409379) (lf 827491) (lf 827491)) (node (lf 141304358887615) (lf 855771896305139744) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825541157) (lf 1080989263820882020) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 8412643151291691417676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803241) (lf 7674566187574735667212) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227943) (lf 8560145035292481929272) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 999913479102775376) (lf 1335429)) (node (lf 11611234467) (lf 1144050653854679160) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 9298194966416557129828) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 1044938477039058956) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 1144050653250650140) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191291231262545068174) (lf 140752723279892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419314353) (lf 6493974571253223391252) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013723795) (lf 1105984) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 139651667968076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885015) (lf 124805710577702) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466033208) (lf 738675007458410522) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10625612834976674545680) (lf 102263507386426) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 138551150149804) (lf 8855473078959908634670) (lf 138551150149804) (lf 138551150149804)) (node (lf 8707908163813707907236) (lf 140752723771472) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178761) (lf 1153018272636338212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3522881) (lf 140750642446404) (lf 565253)) (node (lf 11068532857727317475340) (lf 17046683676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921869) (lf 1022413881831981068) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 1153043559793541132) (lf 8389501005) (lf 8389501005))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 91882494649641645356941328) (lf 102266258800686) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132505178595533) (lf 1022413882771505178) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 1153018271562596372) (lf 811059) (lf 811059))) (node (node (lf 14429659287) (lf 16644087928) (lf 14429659287) (lf 14429659287)) (node (lf 16577454247) (lf 136354743648356) (lf 16577454247) (lf 16577454247)) (node (lf 1567320846287601692) (lf 103366441852984) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 9445854497302812360888) (lf 936833391063072794) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125905692565667) (lf 139646903238720) (lf 125905692565667) (lf 125905692565667)) (node (lf 1441187619047669792) (lf 9150620987438333214772) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8781695141208057757862) (lf 6493920523659648335884) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293455) (lf 828759094633889840) (lf 3293455) (lf 3293455)))) (node (node (node (lf 139269) (lf 3457357) (lf 1153049061915164752) (lf 139269)) (node (lf 6936768500368374268044) (lf 1144013269854748700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1022405085873045518) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211023) (lf 7674638246268285353998) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (node (lf 16376332484) (lf 124807187529760) (lf 16376332484) (lf 16376332484)) (node (lf 7852564533) (lf 8191291198819703324692) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393367) (lf 1080958477495304236) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 9297942734051098345516) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17248805073) (lf 108864268427334) (lf 17248805073) (lf 17248805073)) (node (lf 1153060609204256956) (lf 7010591498306157215776) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 11745435815) (lf 1080977169327194190) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 1144031961552699456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 6493947545257412608012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211553) (lf 1153035865627951152) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253509) (lf 3195229) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 1144026463994478620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 1022401787740766228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718383) (lf 1153035863346249742) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456911) (lf 112159112134684) (lf 11879456911) (lf 11879456911)) (node (lf 11363716797751741530148) (lf 13690830912) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976533143) (lf 936838889090973732) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 7305658333195195957270) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129505521691) (lf 1116988374025961518) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559987) (lf 9371981911925203976236) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876195) (lf 999903577525436478) (lf 1876195) (lf 1876195)) (node (lf 1148553160883421374) (lf 8560172043696106668064) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7046897705) (lf 1135032459349426276) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 8486529206778466173004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 1153009474932572172) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375405) (lf 1153029269094957112) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 891817192441036862) (lf 90119)) (node (lf 11879653541) (lf 1117019159478976517) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 8855473095452583051340) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 6789194529629104635916) (lf 1007725) (lf 1007725))) (node (node (lf 1646737) (lf 3375461) (lf 1646737) (lf 1646737)) (node (lf 131403519221927) (lf 1117010363385823260) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 1022418280415428628) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 1153049057485979662) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879587985) (lf 136348368306204) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 16107044928) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270018969750) (lf 1044959919126413348) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2040055) (lf 8191291199919214952470) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521685) (lf 927840488210939956) (lf 51129505521685) (lf 51129505521685)) (node (lf 855787295844221082) (lf 9371756733043346669614) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 57731139018789) (lf 1044959921273897028) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249050873) (lf 1153035864554209312) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204363) (lf 3326265) (lf 17181409372) (lf 1204363)) (node (lf 11745452171) (lf 12080021532) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 9298276032309361573990) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 1153029266142167052) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 11543248940) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 103364160151574) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 7674566191972782178324) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83417800140907063963435012) (lf 14362386518) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819308723) (lf 136353267253326) (lf 12819308723) (lf 12819308723)) (node (lf 16711885001) (lf 124807187660848) (lf 16711885001) (lf 16711885001)) (node (lf 141303956299961) (lf 1153018271965249562) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11476967587) (lf 1135009369605242938) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 9372062977818008420398) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 124809468690524) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326217) (lf 140750106165284) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3260741) (lf 8560226107782356140102) (lf 1105927)) (node (lf 95119232770189) (lf 1144008871808172060) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625501773) (lf 1022424876948422668) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175177933) (lf 5903633721598635327502) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849681) (lf 125356003328046) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948557) (lf 1022425977399590938) (lf 16174948557) (lf 16174948557)) (node (lf 2007219) (lf 855787293226024980) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 16912539772) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270038) (lf 138553901154406) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1827023) (lf 936849884207251512) (lf 1827023) (lf 1827023)) (node (lf 1024123) (lf 1044919782925369370) (lf 1024123) (lf 1024123))) (node (node (lf 6641602578041397330052) (lf 963882479369502796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5033730115) (lf 1135009369000771642) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 7305577262904345001996) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277077) (lf 103365904924720) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335889) (lf 3178833) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 113254932676636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 103363623280654) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735119) (lf 936852086116188174) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 113258757996549) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 139650057355316) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1022435873407041568) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1044916484390486036) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458905) (lf 1144008872412823596) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 8855274919476792344620) (lf 16711622837) (lf 16711622837)) (node (lf 17248755873) (lf 124809066807384) (lf 17248755873) (lf 17248755873)) (node (lf 14093884496544902529086) (lf 891816091050360864) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486285992611741450374) (lf 1026938371710943318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1135033558256894016) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 8559982881516640485388) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195173) (lf 1153049059767681072) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 140750240579646) (lf 286731)) (node (lf 15637815465) (lf 1144040758115811430) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 9371981930616901648462) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 1153018271025725452) (lf 909355) (lf 909355))) (node (node (lf 7379454317793767374980) (lf 3539301) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 1117018059967332380) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609573945487) (lf 1022424877485293588) (lf 122609573945487) (lf 122609573945487)) (node (lf 132507192074417) (lf 5903651739295679725588) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 11543814188) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 113263388508236) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882073) (lf 103365233893414) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 6493974574551758274586) (lf 16577781975) (lf 16577781975))) (node (node (lf 35736342732825) (lf 1035926879268028468) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021045) (lf 1144009971319963694) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076771388835266596) (lf 124807858061382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162371) (lf 140748226527264) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3473723) (lf 140750239793214) (lf 1597587)) (node (lf 26941055131685) (lf 13825064988) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 1022395190134030348) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 8560226075896518934540) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 125355869110316) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540220488) (lf 1022435872735952918) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 974965) (lf 1153009475469443092) (lf 974965) (lf 974965))) (node (node (lf 10268876947) (lf 15301640199) (lf 10268876947) (lf 10268876947)) (node (lf 16577454265) (lf 126458199326806) (lf 16577454265) (lf 16577454265)) (node (lf 1818778) (lf 1022431476434206768) (lf 1818778) (lf 1818778)) (node (lf 141303956283577) (lf 140750106083354) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 55528357404707) (lf 125353251864640) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325167) (lf 1144013269854847028) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 140753059471464) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260685) (lf 1153018272770555942) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3211591) (lf 140750776664134) (lf 581639)) (node (lf 130304007577765) (lf 98960341893148) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 124803965747212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 6789122473134578204686) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961448974183116652550) (lf 3375485) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1080961229026328744) (lf 138550143057966) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16174948497) (lf 1022439171539320858) (lf 16174948497) (lf 16174948497)) (node (lf 135256306630834) (lf 140750106034196) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 3825410069) (lf 783720902088310828) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (node (lf 17114587343) (lf 1022439173552586808) (lf 17114587343) (lf 17114587343)) (node (lf 1711436586065756268) (lf 1153011675298037792) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8412526040113757855876) (lf 1080976069681348684) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953832472922519257092) (lf 9150611983537613340730) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755017) (lf 8559955859918876213260) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211543) (lf 7674701315354766327856) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598057) (lf 3342673) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 131948912050204) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027648652) (lf 936826794463068174) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114734831) (lf 7305793436785970806798) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473613) (lf 229381) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 117660227125306) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 140752723378208) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 693636812161368086) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270030489893355530) (lf 918829990421299246) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 136901614280857) (lf 1144008871808335916) (lf 136901614280857) (lf 136901614280857)) (node (lf 140752388292768) (lf 124809469460574) (lf 140752388292768) (lf 140752388292768)) (node (lf 141304358953199) (lf 1044938478381236256) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3825541159) (lf 1135024762768031830) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 1135043453861691456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404841) (lf 846764700271378444) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326245) (lf 140750106329144) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 108864268369990) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 1144046255673950320) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 9150621006130030886998) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1153022669072302092) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 3457383) (lf 1812062219) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 1144040757645852700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 1022435872601735188) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057856689) (lf 693635712649740308) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094675) (lf 12080685108) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 131955086458956) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549304248486395928) (lf 936839988602601510) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 66527500640313) (lf 8191075029336124031002) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1297071879269613592) (lf 1135006071070359604) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 1135011022429913260) (lf 8855464071760653877294) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108474179749) (lf 1022435876628267088) (lf 128108474179749) (lf 128108474179749)) (node (lf 3416479) (lf 6789194542823244169252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 3408193) (lf 8191291225207982391364) (lf 106501)) (node (lf 11068262641749675245580) (lf 16107044892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1663171) (lf 1022405085738827788) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 999876089399181324) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 138550008840236) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396716465226540187664) (lf 1022405086678351898) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 6789194534027151147028) (lf 974947) (lf 974947))) (node (node (lf 1252013892092182534) (lf 15436144742) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819259543) (lf 139652339056726) (lf 12819259543) (lf 12819259543)) (node (lf 68725718491165) (lf 1044959919931719728) (lf 68725718491165) (lf 68725718491165)) (node (lf 141303956054201) (lf 1153029267081691162) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88255274378863047984037892) (lf 138547391594560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356162593) (lf 9150611980239078457396) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805189808295) (lf 5682263784414951669772) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211535) (lf 1153025969352065062) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3342663) (lf 1044949469739319376) (lf 1630343)) (node (lf 103915460010125) (lf 1026919677798285340) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 1022398488803180558) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 7674593210272011567118) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113811198697611) (lf 3473789) (lf 113811198697611) (lf 113811198697611)) (node (lf 1080961228892078224) (lf 112162266251316) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564237461) (lf 1022413883174158368) (lf 14564237461) (lf 14564237461)) (node (lf 8121131061) (lf 8560172037099036901396) (lf 8121131061) (lf 8121131061))) (node (node (lf 5973155865) (lf 963864887183458348) (lf 5973155865) (lf 5973155865)) (node (lf 66524816023577) (lf 6641611587432091074604) (lf 66524816023577) (lf 66524816023577)) (node (lf 14967054545) (lf 124807321976894) (lf 14967054545) (lf 14967054545)) (node (lf 141304224719037) (lf 8560081971703559094304) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10847144904496058220550) (lf 963883579015348302) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369543875) (lf 1135019264605519936) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227497) (lf 8559964867118130970636) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162395) (lf 882802290162434096) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384583) (lf 3277145) (lf 1384583) (lf 1384583)) (node (lf 25841409253391) (lf 1035940071326973980) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 1044959917650018318) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 891790797719519246) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 95666571690012) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579237) (lf 136351925076026) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 103365099675684) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7674566193072293806102) (lf 8121147495) (lf 8121147495))) (node (node (lf 102264984453258) (lf 1035923580733145134) (lf 102264984453258) (lf 102264984453258)) (node (lf 11585104751532957909018) (lf 8855464070661142249516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843875) (lf 17181728956) (lf 843875) (lf 843875)) (node (lf 1153061708850118878) (lf 1153025968949411872) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 7046766629) (lf 1117018059967332357) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 8486430127586663841868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 720652912367501324) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260711) (lf 1153025970560024632) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 1044949475376562256) (lf 1597573)) (node (lf 12550774955) (lf 1144052852743716988) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 9371981942711529554020) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 140750105968652) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 3359083) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 1144052852273938460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 1022401787874983958) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132506789224625) (lf 6789122476433113088020) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 13691314252) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 117661569302606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 1044959919260631078) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543862660726840) (lf 747682206713167898) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805772432) (lf 963872583764852794) (lf 10805772432) (lf 10805772432)) (node (lf 1564735) (lf 9150620984139798331438) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 124809066020952) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211529) (lf 846777896021721124) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3547567) (lf 1153043563551637572) (lf 1155205)) (node (lf 11068532859376786243596) (lf 927836086473162780) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 42336231399437) (lf 1022418279878557708) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 1153049057351761932) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552835723) (lf 3375481) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524526761) (lf 11677466670) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948559) (lf 1022418280818081818) (lf 16174948559) (lf 16174948559)) (node (lf 679987) (lf 846777894947979284) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 16644104312) (lf 14429642899) (lf 14429642899)) (node (lf 16577454231) (lf 138553766936676) (lf 16577454231) (lf 16577454231)) (node (lf 1826911) (lf 124807187726392) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812229816) (lf 1153035864151556122) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125906229436579) (lf 139646432968711) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441187619047604256) (lf 9371981916323250487348) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076843046387410583718) (lf 6789068428839538032652) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326223) (lf 8560118009296671146032) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204805) (lf 3490125) (lf 140751984623704) (lf 204805)) (node (lf 8707709976289488486564) (lf 927843783054671900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1022407284896333838) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 792711605917188110) (lf 7584210991) (lf 7584210991))) (node (node (lf 927837190414786694) (lf 3408255) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3959840803) (lf 126455917625396) (lf 3959840803) (lf 3959840803)) (node (lf 14497120404) (lf 1022421579755667488) (lf 14497120404) (lf 14497120404)) (node (lf 16980582645) (lf 8560226080294565445652) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877015) (lf 1080958476085460999) (lf 14563877015) (lf 14563877015)) (node (lf 11511308769138242289688) (lf 9371729710346070769708) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14966988961) (lf 124807858847814) (lf 14966988961) (lf 14966988961)) (node (lf 140754468896956) (lf 7674674284960909033504) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 15503532199) (lf 1117005966212005966) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 1117018059967332416) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 6789095450437302304780) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244321) (lf 1153040263674527792) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384581) (lf 3342685) (lf 1384581) (lf 1384581)) (node (lf 97318524510375) (lf 1080977167783411740) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364581849158054887438) (lf 1022405086275698708) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040714415) (lf 1153040261392826382) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940559) (lf 125353251864604) (lf 14026940559) (lf 14026940559)) (node (lf 11363716797751741530132) (lf 13825065024) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804116066455) (lf 1022431475628900388) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 846773497035620374) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 1135002772535476270) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 9298239971626505338924) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892579) (lf 1044959920871243838) (lf 1892579) (lf 1892579)) (node (lf 17249067261) (lf 891800693324169248) (lf 17249067261) (lf 17249067261))) (node (node (lf 11342766245) (lf 1144039658134208517) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 8855464088253328293964) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 846766899294666764) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391789) (lf 936849883737489464) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p34191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482e0f58d1ea3b34764038520985020a241c5520780e2476405d52058ce608941d482a0a40701ec03f82cca40300fc02186a50c460982802c041007e01146e785871b893ff633685ba9f4340147d085871ff947fe8598834a3fb085413d48958a3a1cea2ccc57d0b31218644a88c510c147ee17583448b331b842f88598a3f3146c28051f7916222328fac52309c51ed602488cb0f6a03428f9c6610b4d1e8645e87a100e147c6437819510661f8a8f7c4b7235f46bc03851ed957e0e9c57451b980e246e40da51eb864a0d228f4c6d90c6e15d419081ad0b161d3c8f3c88b118a235243ac8bd10ea145a8f2c15d011d0a0e14181e6a3c721c43e6c8cb0f99478623b84ed13ad477e1b5808ea38f06548e387d0a3bb21cc3e1c8cd0f85476e2058516a3b347143cf51d78fbe0672880c81311061ef287cc10f0271203e410880e8f5743e43d543e387c644028eac4cf011d474e02980550699474636e88b9918a22e436051cf917a21d28e6c7db2397232c3da51c990ea471e45e87dea38b23343d551c382d2041c04751c1873e0d128dfc05300aa0d228dec4230e7546ee084808ea3731f9c3cf51b78a2e1e8e03887a310ed46d61888398a36701c425c91afa35e1e828d8c875235f22f443551ad8596023a3f4c8bd0fd146ae5008a05011d46a607f808ea0e741cc1dd51a782d6023a8d2c2c30ce60a728d1c34d068a046c0ae8140a3430f2426e519f8c7e1d4a2a8c5510a5921964428864a33b042c047519b907e20c244bc8b1112d46662a4852ca32f0a9c13e51958a8a14b28c9c8db10521d9e3a487670d760dd28c8c5490c3614b28c7d0b3119d463634382a3053116b62bb85aca317186c29951898df619843b2518783ca0a6a8c2c0fd01b5460e3128532a3030a8c1df517f87ce169a8bec6c705e213741ea8032a2f719148bcc789221517e62fc9177841a0dc28bac4bd093d45ce15383bea2e31084047516f8fb61f5e46587d6a2db1e8c038516b8fbe208645e8820904b220c41251698a3214128b3c70d0eed1e6e3cd87fca2cb196c3b248a3914618528b1c66f0eed4516324843522894586385877691a318a429647978f2e23428afc4ab0d1145763cd88cf0e9d456e112862a875b0f6c2324385844a0eb433e83850d961df28acc65320dd1dae3a4876aa2af08a40ba8388a2ab0fcc83551538cce1daa8a8c4310a59453e46888d3106d453633890dea2971ba427051498e261422169d107100d0b3e1698085059d451e1d59066a28b19c43155143a23245063a486fb0cc21d9a89fc3af0ef144f610281ff0b3544ee2bf858303cd227e3cd889f0c2944e630a88cf11ba227a89bc0ab02e610dc0194433886610bc01951358b8a16a2899d11711c144c62c08583006544be37e85410ec944b689588d710bb22c442e512b8c6a12ac21580b108a544a6343912791a2234c4555125a0e222a2891c65521bd448632d911f8e921d9a88ec2af0d11446e2be86e70c96166a88cd10711b5445e4628894a22b086413d48a1914218522d6c3e70b59444e08182d4a223182c309868904da1202887c5530a594436310852c8ecb1d243b2510b8dd21d6a884c16b06e1441e46e88ce901322c44045105901222c4471510387660d62880c35f21ff01c441187a3914e1e8a87ec2ef0d9d16c61e483f6850f01542d8828703cd0c9602181ff034a072a18dc31b0d8e0c92061c03f04a2030a87dc7c321f323343ee50f782321b3a87ac2e5070943ce3898140a1e30b8c1a350ef80820b8c1778134a0d71c44835448b882e122c26850ed8082058c04745b58afe16d431550eb834a0722874c6f1063d3de67bc8f7d08123e12873c64d0c8e17ea872cce308063392249c49307960fd27bcc411081a3de2871d06921c20fec1fc848907921192870c415082e1192834c49320d1437e10f862aa1bb19dc86dc42d0c5500060088001079d436602a8203011d435e08b8134a1ab045c0b18134a1a7086c32a90d1886218aa27dc4fb0d9d433e0b3819ea19b015c20d808e9f2b3e543418f86a197094416b50c98afe1c2436750c784ae42f2862c117062604d2861c38102ed4306080819ea17f109439a869b0bfd42f601f80c28fcf23343f3484d91962132261c4c3011d42ee212808e916f233c3cd8829116e0dd430886c08c0b181430586c106ea22e4462882ca173148c2b750b78a8e426a252c67f094942d621b83f6a167237441450b18856114a857c53f0a5942162ba86dd0c764212856c2e5064542ae2be8598a1531f4445e87b8a14f1c4c36750a5886214ca41ec21706f11e663cc883ca1470bac36750a18ea6182c1ba509f8382023a84ec551213710d42965099838a425e2be83db0b41425636d863f0e9d424e1758384a11b1d24849482b8e9242343cd88cf210220ac3cb88df21271da43b586af0c061d3a840c3770d6a4202848c8df211f234c415508d8e9220a446d83770d761da2845c2db06e942261759087844a0e12842c1b30b1d420e1a883bca1030de4305874ea0ff10842ff507d8f6a232c433507b8e9219a410a87670c2a237c450c8d3114141e6369863d0e9d41de36b83510e3941d61538669074a0eec3b39073906a41c646e88daa0df1ba43b0506d82da14ca835c57f0cf207942e0506987960ff2833c70d0ef917e6041808905ad17de2fb808d0bf1) (ReplayFast.packedGroup 6 0x43ca942c3df09354a0e1e7884b00e14a0643688bea4ff0d3c18e525f8c96497a93ec0a301b149ee37185270e7d49e63cb88c0a4ef08442fd52758daa171c38d527390261e7a938c163026949be16d8376a2fb19348be526da1ee04d2801d00320c949ae3ec83cea4d30f6c26e52678f221eda932c13924c71f343c952618dda42aa92fc6e7215549661ed851924af1bb426e52478976481e21683ad8c9a0eb28f9c0a301b547a608d8176a34712ec216849aa33f18f43aa517f8c9a1bb48bec3db21554446325910aa20703fc06f50f98ca21d6a871c67b0a9e1dda865c20f0bf543163cf88130579430e10785fea14303f406f5061842a226a24ec6210939400e801871720c1422e1e483f885e70bcc8be4ba3809e2e8a840c037240d41d63a391e89f6f19ac8884b7f8e8e428246ec05116fd234e2be8fb68c0f474c8d146058c0e1812466c7472101232e3a49074918b1bfc8bf48c383f2440a45ec05721c522ee2bb92589163061c92348af8e96422a453c04b21f122962bb91f285070154141483d8e9620f2451c747233d22760b190c49123027486148898206432a2d5c5770b550de63a583788b1315d42c441278072049a2d3c5770b4d06de01d81b6837300ec0dc41b5807606d21e7c03d079d0f4601e83d0816f00dc05b40b9806e02e2059c037016502d601b80b4817700dc05d4139809604e209dc04b027504de0258136825700e409540cf8092033a069c04901a5034602480d081ab012406a41d5809a07520ebc04d03ad074e02681d283b701340ed412d807204b21e9c03d07a5076602681d8825300e409443eb809e0faa1f6c04f07d90fa602783e887df013c1f747698e921da22d4c5770b511ffe46987fe90b7234c42d488591a62222436c8dd1121005e4538016908f229c42347f7914e1fda3f5c8a70fd51ebe45387ae9023229c40847bb914e1eea429c8a710d921464538852908b22f442247f5917a1fd23e8c8bd0fa11f1645e87c4907f22f4428481b907e206a402c83f1009217e442885e913722c4451488b916222ba441c8c51185205e462881690ff23144454833906621fa425c833109521f6419889c90f720cc43d486f906621ba42bc83310ad210e441889a9027220c40947f991061fe23f6c8830fd91e4646687908fe3233443e47d9919a210a3d3c8cd0fb11e3e465878e8f4b232c3f846c191761b0230ac8a50c2901c63d380708f3f1e94038479d8f3e01c23c9c79d00e1005e3c980168f2b1e5400b47918f22005a89ac6590aee44d28a9c74922a50dd63a5837486ef1d2c1bb437b8e960dea3aac7470ea91d4e3a38752a0f31d1c83c476d8e921db22c5c5750b1516362ba858c8b1f15d42c750b580ae42d292ac05724ad461602891849ffb15fc7fe52398c8e48e28d2c21b234915562aa909aa1e7014c879428784020a1a061c103018544f62be913c8b63015c2d8512f8cce44ba834c05720d1124e02b8492a1d707fc87550d58082435286bc04121ad42fe10890be83cf01540f343f980ae0fe21fec05707f90fde02b83f687eb015c1fa43fb80ae0fea0e4c0430391032601f80c8818b00fc06241ab8b0606aa09ac0410269037602880dc81c3014407045c18afe17020a0c0530281037e02880de81b3014406c40db80a2036a063c03f018d032e01f80ca8b3715f42cd459f8afa167a2dfc57f0b7d16f62bf85bc8b7715fc2dd45b98afe16e20e3c043038d073e02181ce8397010c0e541cd808607321eec04507b942563a390948b3b15f42ce45a18afa168290dc05124a916663218598a3df192490d513b80aa44ea3c7c78f002d2e8e20191ee96ff036405280a70c552db67f38fdf0e2e3f025aecb7f16ba2e341548b6c96bb0ab41578b5c96ff2fb45d182a716fd49761fc85810d9d02b63138625015a44c292dcf711fde0ee47e652598cc216a292ac0ff090e495292bc4852169495605380daa4a708941d4829ca4a3014402a829aa46315fc0f29230a49f2ca42a08b34a49b1b842f8873aa49718ec0d982389f6f160c31381cb04c139b673682711f6d490e1b59242a4931c14371851b0e7d1d1638285048e871d0c36187449da3388476881851ee9491e0bc81851bc549160af815d0e7d490e1b4808e9dab3b540c381891b993b5677281851c6d3a8e38385f506d21cf26f8cdf11d46062c7ba488d9daa3cd40bf8e24906320c441f888ca2bb1d1c8ae5241a0e2221a883c6d904320e9c33488298e8e441a3cdc79b1051236e46e88db228148fe36c86370e9f1d1c3a7523d8afe48c2401c8b1100548ee7d38ecf05f23fba91cc03f008a131c237523780820114272523582fe32da919c671097e128a3a8c7470ea1422e10c908aa46317ac3818ffca45f19c425f86a8a32717ac33686a4a20f1d3c883919290c722c4431522d874a0e8c4b5522b8a92458a914d2291bde05fc789522982f206146f05227808201148fac6e323e945768ae8828a44b23643cc83baa2871d1c8a1874ea4471c1c17592218dc61b3a90cc1b32431487e16d82fc911b23948a0481985fa22344588818a43b0e6c191521b807e010c161821b04c1486636e85750c760a9c10a858b242f08e444588c5100148564cb920f8dca483a8fec2a723f9484e1cc8264a4230c9c367520f8082010c171920e900f2374403520f86ce0c82906c1b319f1)) (q (ReplayFast.packedGroup 6 0x4eeaa18c7270e5e1b3aa17c0fb24f950b62188530a85719bc8a353b3a76622faa14c209039d4fe617292e0a32748f48c9942904024fe2a14c66d0bd61a8aa13c6370b8e49faa12c57f0e1e4b82356c707068d1aae35686170d55508e3c18778a843191c26386a2918b15dc46247798cde1de2a0fc15b0281507644593ec9ee74a8c89393ec9ea73d4c7b983b31ebd506e2a49419a0ce1524886486d90da233aa0bc8d711161a12a0ac3f30e1e14028ebc7a123ad504e38390a2a82315fc38890a2a81f4a643b2540d8ba61c62a05c65120dd43762bf90dca12f1bb484b54098a8a14baa03c43509355016378831ca77b18ec1a881b32779500e460858aa803171432c93eca7ff081c16653fd8a8a4542406d1c510194fee38c92810b4d4fe608582cca7ef447c3078374a7eb1c6c9f9c88311594fc61578238a7df0d4490f53ed8c6a0abc34353eb8bca19b435153e98e1a458a8b0c66f22c14f9e982911e8eef15243bb53e58416073a9f1c78921f14f8632d83a326594f7e2f38740a7bb0f9c897854111c6218c23e53db8f16190c2f8859b06261d0a8ffd1ff07754f663869354a7af217c45953d5855e0eea9e9c21706e94f462e182a30d0d4f3e38886cea75b196c37a85d3275a447a84cc65521314f3621b83dca4ff238c47091f71106162c38d81ad24fd4ede9db88e2a797151428053c987b619342d0831709c94f1e18b84dea4d31bbc93453c58dda49a69349150a78718c43a953c1910a22aa990d32111c14efe2e993bd8b16230438d53bb8ba61622460c88511814ee6838911e8443099c13181bb044200ca9dbc88b0d0d4ed62be9220a1e31c1c1b390f0a76741c43b253b1a24a1d929d7c57d25f94b2e32792caa75b449434253ab8bea489c04753a983064cf29d3c27903a54e9617c81b4823b047436753a3813603e485e80c5266603649d0c42d0cfe4b4a9cfc8570f7d4e760ac81350de243cc87786cea73719e414c5399a71a1e4a9cbc15f09ee0502237c10f0255119e237861b08cd47c607a91f109614e561ac88250f914e4e2d281d4a723193c2cd538f81ea21ac258847126650fbe2d281d507de215c3fd538d8f4a074c13480d8a71700dc07887928b23164422e83dca7131874314846aa70f061405d5385830a04a29c1d1c50fb202dc1e9822d0b0a073a873c11102f204a286dc41b0b66439c86d83f689470f141e7449d893a128a9c0c6750ef90aee3cf881305754dfe1e787b390961eca975c08925d54df609b801303a51dee386877aa6f71b0c27053798c2e188423552d38caa4b4a9bbc84b0f954dd639c85fe8f6b025c3da51298c6244a29b9c4070f414dc6318936f8db61d3a992c2e326494db6388867903ca16ea9b5c3c10d0e4da6445883aa6cf186c314825ea6cb194c375876088c31164230862a869707d401d804b029245b21a1c34b0d960d0a9b1c1a300ca019c3fc88250fda075c1ae85c703714d8626a86cea6bf1f4409c535d823e1b3a9adc51925254d660878128a6af04a497a88a6a6ab0b8c36741a98352072a9a9c30d02690c66105802d21ee0c649a8c59503954d3e2cb8600a69b0cd419486cea6970ce43675349a5da04a29a3c7130a094d16088817f025122063dd8880a687122427e83f4a683027406245938792164c37183dd098e180299fc7a50fc94cf604980d1016a1ede8e287b6a677049c97a8138a6730bbc01953378126034a25ac4b50f714cd60b787d70f514cce04d80f901b51d9e83890b30ecd4cc641b8835211e41c43b3532f8d9a1b241a4532d8e961adc44d882f11c61d9a35bc6b70d7a4cae88f9329a1220dd2993c207039544a68948754a64b1c1c1a25171808a45c2991d16d00e21f4c42b8139002a0fa2990c8830e354c7e301911ea3cf479c2c4531d8d760dd298dd31509c14c660898136a62f03a40738f52a62b058c1888370a627025c0684e4d81ea03ac72644b58fa204da257c4af00d212d2988c7110b814c3e334821910514c362078d9aa617068c0eb5309843209f2845c41521154c1e93a930591062382981c1a303694c0612681c8a5ff0a2407e82cca14f0bac85352e985d64ba297ec70724414bee88c8750a5f3040406552f7824e4bd63e187cea5e703e406552f183ee45b2977c6d30ea14bb63d787c6a5d7020c16a52e9875208941c54513a3c6144a973c6f50ed14b960f2834ca5c7046c0a047798e1a0eac3bc52e18de21b3a96fc6770e1e0fcc2dc52dd884e180296dc1b30dba162a96cc6690ed51d76375875ca27f1c3433e913ea5af086c13152d584360a72969c21b0c554b4631b863f16ed4b3e1c186cea59b1d5488c8768a59707142cd50618cd64182964c5c30b7542663769098a58f1e843dc52c58c52098a961c5c30b354b0604383dca57f138426f86ed07b94af61c68262a577203c15e52b9838a4ade32785a0a56b0e3c3b052b38cfe18aa179d0a502ea0bca958c2e50d9d4abe31b86d90ea94ab610f90f4a557027c85e52a9897615c28bec5e722f94a9e296861b22154a9638486750eed4a8e31f874ea54320fc435529f8c061d9294ec5c307be16e2934c4310c9a0f6c934855708c94a6e2858718a53344643a752978352071a94ac0ff05394a4e1e483f4a5231d3c947d18f06ed4a3633a87090b8216e41028600a5170f7426e5289a1ee0c1c09a52878236) (ReplayFast.packedGroup 6 0x51346668cb102f2512c64c544d830e05f463e944b193d4c6e6c7817d198d305e202804f02aa4b2c0c4818702fa30d49d68c7d1972515c01d81f701e61e8a60ac2032635304e2be857f1826305c2e98c14a75b51840208c9aa3c718bc9d64a4f8afa15fc52751798afa15fc6738d9f1b46513c5274c97828e0534657944b192d392654c949485f7194c17d910a999f056c0cf4bad80f6392217dc2fb15331584545c6250a59236e09c91e30a210bee329917905f633641c98d530afa15fc3c38d4d0bee354446d8a4f953251cc4d9c5c90ba62a2a46dc189030e05f461f8c87199e32fa17dc3930ca608b417d81fd149e51340a988db0e2e514ca429495291e095c1288bad1902321464b803b0772158c64a84110d0626cc8624bad830e5234a2a8d031a66158c17c8d990d062eb2a29c6c517bf1e243ad48db91b61e24a4848dba89a293c17d94970726194c5ef83b928a61e1c46d945d04a232140c39454a8a71b24362873d193a34ec46d8251030a31525efd10b0f0e2f7aa26ca4f05f60e4c2be857f19de31fc3c3878919d2236c0c58c3704ae094493d8cd7289a2ef45db8bc18b8a2f02a26c57d0afe1c5c673856319ca1a0c5da85c71775293e17d8393149e460ca258ca10292012c02081fd21ae045c667807502ca44c461b8ce7014600dc20987170a2e317443b8ba381ca45b2527c39328960bec0fe865302a652543c3878911b6293c5d18bdf07720644a2b9453289a00dc0c48cb11b3e012c20991b6a89b515ca258c4d186630f4209824b18720d2ca26545784a2333c65e4ba382a607f4a47871704ae09446678ba31995333e86b807517d52e8e09186250afe16042ac856302ca148428c90d72912515c1fc8cb9199e33240718cc7007611d43418ba2949f512c0be817b1962313c025825704a2340c6999455007603cc5ef819b291a1f7c26b87a1081a361246dd4851531221e0bd88da85f7525c6d7949719da054c1c986530f121dfc17d804128c2221c527825128b228aa527c627045a09845278c52a8970564a254a4f81da010446d8cd121ae045c03a92eb226209a404880a3016631dc3d491cb019d236e076809501661eae3d58194910f15f42c1832503960224a25932e85f736a467686c90d9a15f42bf85831936061c52782fb17ca0be419281cb040e51645358a6d14e629bc317858b068a221c1cf88da949f15f42bf8a4f14b6296452b8a5d07720ed432c91410c5e4edaa4bc57d0afe52543c387890bed5256329910aa92715f42bf82110bfa022c1b852cb8afa160c96554918d8a194c3ad548f831a514ca468189189a1c5c61f548d9a9a1c5c6cf4815a16620526a1cd491a86111461f548b8d8a1372a44c4d7026a119401380c4a90f32fc65c82f918f952162bf947328ca17241a88a6ca907171c5195481828e04e2862c0f3218951fe027804b195551f6062947b804e04d2a3cc15d28ef1b242bf85810a0e141424483f6a8eb369438b8d52a8e715f42bf94719526171c546546f8afa160c10581caa8db123c999546b85961aa2469c07b010a041408588d2a8d315f42bf9277219634ea278c57f0b0213c41fc48fb820a1aa247cc8f911f6023aa33c41d07b946fe36486cd237d39d62998beb808239d25f2cd0719360be46a84a998afa15fc547ca8f1532171454a4bdf8afe15f42fb8be514e226d45ef8beb0b8a5182a32c57d0afe296c52c85c514ad0dde46f908f06ed518e2be857f00f201dc2fd54619b5233b40be81871cfe334464d807521ad517e2fd842109b95176a2d8c4f030a3262a2dc187031230c2836c62520d951666a883b91a6d515e64290d7197951566748d4d077234caa29d45319d2313c0c2817b193250cc6665453a8a630dc0be8187186a50cc61854538312060c0c58cb7286631faa27c17d030e332c86a8c969cff36a40be8e7ea89b21dc28b54418f425102939d273056d511e0c28c9aa69705ac047820d269550fe1928298a697082413051bd8d921b1421291bca59708240e5527b99b2334c17c8c7e9a7733bc6a983b91a750b7616186a4824b049416e82fe9d0f1b142704e7f99a236a40c381891936314c73ac1171cc702748984e558afa15fc04580890bf5392604281070202234a4fdc6e70ec1265632d86f5223d263637792ca8a270dc438a8513027113fe02584ff1c911e8e3d185108b6f4a8425844ff809a396c63c804f1cf213fc2db934b009e39e40268e5b09fe16cc74385b7287e31e436386ed06620c947318e55132a39fc9b084d91cea511c72244ffa87e013472d804f1cf2014c63c834106720cc4731898d09ee13fc9248e7f0dda0c9493d8e55132a3a1a4c6ce63009a396c0278e79211639d44fd86e30dda0c9472a927b1d0e26542c38e7f131a1364a26527b840a513a4fdc04f1cf2422c731804d1cb649740468419083649ec73f89fb064a50f4a28c64f215527ee7438e751caa167c4fd544f883617f24cac6ed0dc627ec38b8e75132a136ca26c2f91c89512e08a8134a87f1bc40268e5b18f250fa4fdc7170b0e27eaa24c84710ed511e17c85871319511621a84a089ff13fc36754438fba1f0c09354418fbe066aa1fc341269550f60d281c6a8771ba487c543985d61c441a3543783960c9410585baa86b168410590aa85e7429400f82e50d8e0bcc1ea84e52867059486b53bb8daa))) (q (q (ReplayFast.packedGroup 6 0x2a0aadfc04b02961e82adec1f10b0e56ee0d181b6ab731b842cd55b78ce20b52adac5b307ed56ce07f848f23e556c62cb81caab5f04440a895ad830204a2ad5c6490d4d55460ab9550801700f442287a100160f3aad4c1032ae5569e17c812cab4b112c99e55a38f8e04aaad0d28d0bed567e022810508be023c01283dc902320443f05561820a558285dc20f217502a605580a90c5556763769562aa930414aa4559b85ce00caaccc671085a191c31551bb82b646eaa24d449079d565e1a8923f24f249d2acac2812b2703f446e55918856113aac7c2ad0d0d563636f90f8ab1716042bf86c90a02562620b83f6ab0f05840cf558589be137425ac6f121ad0a7e989811309690a5e14f8623052d560e32f827cab0315dc32c889eaaff179c9b649fb8c9627eaabed0f50dd618743b0557b91ca1daaab6d56d08c955e607d91f2aaef00ac01781770a6555d60809573813a42f2ab8c647041e1a7c8b88464aadf1b4ca07556d8caa42f4233556b8cda16e2ab4c1b31f312ede0878bb6aacf05149ac556589fa050241fd50d08ea20fa28ad16d10ee1452ab1c6430b35558622f80c687df036c06c847104d20fbaaafc35d296a04daa80c3f52a020fe2aaec4490316556e049955aa12f193484b555b81ca02d2aacc1a303a5118623080c4aaaf108c04755558f5602d2aa9c419011d53c604b94f0aaa31c5c28b554f882e12341fa554d892e4ccaaa5c85700e1552622f80c4aa8f45b43f08194aa8b123c07f80da8e5b1cb4392811ca6ff11149bf95348997132c1ee5543891a036a133d16d0fa604da12ec25d0c3a099aaa0c7110bf954fe0b494e4a79f00b40f382ef279d54f62cb85fca89351242885443a8860652a9dc41709120fd2a9cc16b2a3154de0bf952691030404062454381d611e406888810a8554d607884450169549e04a80b4aa2b0534a93483f90d621a441f91c52a2a100c1f45533828e471c09c55318422023aa97c14903fa04dc1af94b5904a1f525dbc145296a2edaa96c09301ca034219fc16b21b10cde19b833f0d9d54ae20c83f4aa531f740ce5527821e52caa92c09b01f20312908c11502810cbe1979210aa4745449a0552184164332a8bd1c50fb2545aa8fc4b110d6219c42291cb079e0044068551d89b24d32a8dc94d1292023aa8cc21106e1545e2258189079e545600880b4aa27013c9b955118036008c047550f80320084047550d880611d4258550b889602d2a84c00d0169541e09a86e321ed541602783c52505540e10885fcaa0319dc2dd54ff862249c2873c14d21cd53f618890d4813f027c050862aa9f713cca7454f9807206743ee87df0f8653de3d08009025153d62cb83dca9e711e4068543d83fe50f2a78c47701a1525e01c9496a9df00e40a8840f292d53b60498445016d51ae324946aa9d71ba43af54e982be4b8aa73c0f92179539601f8101011d121e24384910c55213e3ec884ea9c719ec3be54e1874222baa6fc6d30e9d4d961d182170ecd0a361c9936485030a04146862aa9bb13b409c54db846602da11fc089011616cc2ff4237846e182c11f534f88424d3aa6cc187239306548e48510a9af165419254d582be13cc0a054d183461fe441287ed29a1534e0d1804d0f3a1e7c3f387f9104a53460da81d3054e0d62a67c04d080e1694a66c79f29971fe40eb52f18076052c025841325e153260a38113238e04daa63c111030247760a8812923ba1442a62c1f5076a0d62a61c49707e953060f3802901b152fe0f581a3037152f610882090b3552ee24b91f2a973146c37184e2a96f0514087818126ad52d697a8128800b21448b6800507d151060799440a967061ca58c19521f604a2a57c415092e4a4a18ac3150e5e0dc285dc10b217552b601e840b22d952ae04b80ce9aaf0ed46ab54a984be099408180c4912713b46594885910a224aa53cd27077234fa9c3c0ed270d529605191309cc75134731549f8c4e527aa51c65b09564f72a46d48d1a7d52860738c70a93f09945e08262a93b1a0c672548986ce4b2a5d8c5a5176130260a28bb7821e04da5dac5c518112ece2be857f17662edc2e48bb4a41752246c384091b3533c6678920b1a0d526e00981b4a9331a742fb5497a2da52463e38128a91f03e404d80d8a64f010c01f8264978315f42c19326977b2f045de548d99160be467c4cf183ee07c46785489882210346c151b9834646e2a42c0ed01ea312aa39ca770b8e29d217dc6530d8a0bec3b0545398860614645544d804201cc06253ad86264b2a98dc6c509c54c1e026917980923182724c09b01b9305e999829a982b4fcc3434c13982634dc0f68d1e982707ec0f88d0a89e3106427842fb85f652542ac8a8a95071f4c09c42fb8ca60bec8854551810a020c1b842fb85f60e4c312857f0b021e1c5418a8507f215441fb4a85811602341b84a8387260bec72487870f121dfc545853f0a8a524c8bc86c5150633b46718a8519aa169460984ed28a63282542c6c518292a0ea499179069e15f42bf944d263613b460b8a87150a2a0c54486f7260e462260bd49322f251342768e8702464c5486a93ad0406305c60985a51a39515e3418d32a637363c6c98a4f2636061c86a8c90a89b524c362944d149e32cca29d44b09c15136a2690d528ba00fc04e945300a6046c898545398f6513e0c38cb0a89b) (ReplayFast.packedGroup 6 0x5ecaaa569787660ee47ba52f7a5ee04daa21c111029a510ab4ac5c90dee1c6ab49c64d0b39593e175964ea1270eac84955df843e577a298c4350a8e14c2b48d35d02ed5a3e1da8f54ad1b0e8410c8378ad1718ec2c456898aee198c44d56878cc6227ab0dd61b27d95a1632e9678ad0719fc21a862aad031be438d488f8ba6223ab3fc32b053959f61dc8f6e9c2710c423684650aba0414ab9942c9c23384c2218e10911f18d42c5888f10fe201445682390c1e1a1a9dfc8030475206631a81b30ba64efc2c586bb103159ee7e396451c3559e62558684a7834eec964d3c10d094a06101829684f72024445827b0d0e0744964518d8cb2174c31792752502231c0e8888b23191e563f68794acef170c4c656758cea1c242dd56738f424e3ab38c70929c7153ca71566f8c3618a4132566d8a92419ab35c043007e0972833c67d075e419a21ec43d0d1159a6015802f02ed300e319862f1805599e25d9665885a11aa7ffcaf907422b3a70acfff088a3852868c64721a1598e2a890ceacc302c4320823aacbf022404182ccacbb3b3470d81851ed5596e320889aacb30834166565783163daab2ac20306e1594e10f82e5071a0e22956c38d2559457e32e915eaca317243434c278ba6309ab27c3ab0716188c8a3564d9d723c8c0bf8e0a88c7116c231862aac973ca47b0817b1c294efe31793beac93027c06254a9a952027413256478c5e174c9dd93c10d0d591608180caac87185c3108464ac8342241674e9da1122e025d2cba51d233a440c38e9cac7f197c343508987524222b1ec4290c555896038886f09613b46043808b033d3a7674881811e1d37c65a9835115cd370e7688df1030e06246e14e919d2205f474e4ba59eaa3ae40bc8f2297032e94b128b809d873b0c794817f1c2958ee02b83f1006558e631785c528024f0496d56378a8a14b431290a6ac6b0a6414b867f23e558ce083819ea73707949cd5631841e0b5a5d2c2af054e2e92972c71125c958be05090bcac5b172460f562b81560274235562984c6549496a562782160b5ab12c2ad16bd588e14c91850541588601580daac3f50d42ff90aaa127424c3119066a5031bdc32c85c90b524a0438d561d8c6a08ea89ed13d20ff166c83f85a0ac374fcc38c561981fa0b5ab0bc09d01911a2e2e9862f23ee200c44593bb0476111434556158422106c30056098c921aa20ddc2e303765822b09c1e50e224db41a296118b860d3c38d53d18cf20a649e885baac1f170c343560d855a4edab05c5d32a65582611181e10355581e9b6906b0836124c2995291a47e233c85990710db218dc94883790d76183c88f56058c6e1b642c556038c760a9c11d960182f60efa98fc6f50da620dc41a879720e24c7c3a755338cbe54caaffc439006557f621b852ca24710c489144c38992130aafdc6710a8e1282afcc5d32bef4c844ca55f5842218029dbc65b0c5e26542e993b6902b20549f755f3854e085492555f18cf24db40f285c323191d76467860f0eb957be10f9092abdb086c324862aabd741ac9b695e988360fd28a6c649086a45329fad3f50d0d0876014821d295137fe0588dfeabcf4c144ca55a5842a0aa484a924b100a236294cd299223d475626691d4ab1f4dbc8c788aea7a70b6c9e954f9829a53e29d5c5f32755436e10290da800b012c0025323880a4c8aa24c40b289153460fa94d0a9630534a5854d982aa536241fc0f1107d54162009504aabf0524aaf54cf83e2533aa59c14d29654ef636e93bca4bb015c92e47b388121ecaab7c0e52b4954ce318958eaa2f044ca9954c5828e53122a1c0970a854f3e89d93cea7bb1bd4ab753db81da545a9d4c0e527514f2637293daa73b04549ce535b8cce4f72377c6ef2791164e20b85928d6f10749ad460d8c1a1adaaf2c65108d5570e0a595c2aaa3104caa855a7829e569aacfc41d2b3d46ee02991baa9e303aca7854db81de536aa79c0eb29e553760a594dca9db03aca765577886e55da18ac1630629325e0aa8c96910f051c4434e63807e398a9c2c14d27094cf6072933ca72707c49c953a583ea4e929bac21126e94aa62a392a8a4eb1bdc93a55d582065752a9ec20b2a79578e2479102ab6b106cada55b1841656c22c8c4250b2155f61c7957ca6a3082c9a8521182b248429a7c20b269d53d621094f4a60707ac9814bad8c322eb2469c61911a54eee31793baa93f1864a4f532586ce4c92462c66311894fae32193eaa687105c9a1533781ca4cda980c20726014c5e07593169c9b03dc726517d8dc245f2968c63125a122ee37d88ba914f051445348a58df62292141c20105052276020889c9113083444455c181f25702ac6c7872b19539e04d94e689ff012427f4e4981f239229c0c70927014ae637792b8a52710549495255882e49522d8c4150b6143ae02190eaabc30ab48ff55df8756424aacdc2e92b354fbe36b93eea3ff0e848ff94e0abbb0b0c96b475da1660dd21c9c3930eb9576e386935cabb3180c305932aa34f08348d355d787ba00ac06355d5840e093416b55d3841e1802ae8c40f01ee1e4aae7c10501955736376859eab9719443b055c98fb22262ae3c41709120feaa9ec4212a791ece078844507a61ecc05d55c589b61b3aae1c4ed022604e2ae0c09b266619fc06c45bf8e1e16fa991c04f09da001699180050006)) (q (ReplayFast.packedGroup 6 0x1e0c91548238fd6208a169c5c5168909f610c82ad247e0b4c13e52c78b8a231288ac2ad0cbe1d1c31785750742086491f88d7119e2364404888b113642cc3cc911526125b34b68968d07760efc0f880eb08e617549898153258d5a8eb518684af375a348c794deaf33106c10586008d2f1a5c3155797a2da208c1ac53218dea4c84b86579591ae222ca9957938d865e462a4978f8a5a18843be4c218b92171461044558a461b8c39f4231846211528f4c0a323d15e3620c83f8af170ab48af5255879a137284ec3510775154e2a4852d216e14642a9909d0b62495404384df2b0e15b2bbfc63d2efd5e2637683db08ce50d42615787898e119aa98c4252a615e161a886d70e355e0e157915ea2cb1bf48b257818e0e1d02bbfc5370ea55df63c5924caef71bd43b2577982460c0abbbc6ed0b354df61119682a37307ac8dc47d18fa21fd49be57758126033abb9c2512b5156de125943cab2703f4ac995b701bd5dc636f875aaedf107c022805101fa469abb6c39122b15dae297856d2ed3058486b4ff7876e3fda5d2c0c90196585cb2292f9004e020c09a8ba4aecf191c26386a684530324b0b822907115d96013808302694ace11292b2aec706b411b53c7a12e0f6c9e357118ce6086c1619710ae4319cc10d82c32e42098a001d74300061e8ab88d71105355d663239758aec3043ca4b575fa4f248fab85c57d2e15595e0c29656abf712fcafd560d874a5832179c02505e55b5632196d4ae4f1bf4b93574d8a8a1d12601c63118054b6e31d92daa6eb109c9ba51918efe46429ccc04d2731509e36c94268a27052c289527f8daa49fa1f7c1f107dd534e01d94d29dab171cba692749183230493a4df99daa3e2c755818b1bf146462a491910eb614b436186210eed5b4e38496d2aeb3131c354510f894e11aa87cc54922a142d604597588dd71bac87c4bed8efe1e0c5f6509da21e427485a575d8c965b2abadc5e50b3950562a29414aeb3020c268525f879a170c92f57578f064582baacb470b922d328b0c54d22c14cee087933aaea708641ba515f8c66457a947d28f0ea15d46296861b20dd5d3e20987a2ae9b2304b98574b858656aaba4c3c907b95146376945085bb192433982dcae8f196c3424b718c662dc2406c80d056d5d162bf867921a55b5633696d4a5371bb48bf83db0b864a6c26e57438296236ab54c6852d521142099c6f109ba13841ec8132ae831384272852107b95cfe0d295b0ae7b0f342c7573b897e15c2b9cc74b0cd2086444d57378dd61d7ab8bd71710595cd69dd940d079a142c26e540d8daa5032b99c8830c211e563ca81b6826704cc04757318daa18e42c543938ca60e4a96ac67f25a942c6058864121615cbe282870f0b615cb610d8394ae57172446254158a325052b94c16d0a5d5c9e33385410ed95c9610d829aae47186c31086a4ae43549414d424f8e1e19e42dd42418482093c315571f8cda16f2b8ec65b0cce2c92b8dd5d925315c661ba918f0ea94f062e993c0ae2f205c17e563bac761702b8ac6310ea94a7610690ec8333011401f846c832f10ac342929d08f901960cb806503315c4e8cf9119225d078e11181e2ae235494130569b84325c0a2a9c5532d35596e3a582170856596ab87c5c90b4d5c3637a9164ae1715fc2fb8daeae130274440570782820d0ab82c2db0dea4cae1d3866904324caa17bc58b05ee1c6ab81c66b0856227ab80c7112ad542ae32190aaadff18fc9ee55ffabfa57fc29656fda0e242cc9fb56fb83c2588ab7cc5c711755bde3248262ad0f15dcb4356f58c5e226a99cc2ed267120ae1d1882aade7408c81587171fdd5bc6314843708724c9c01940a18192585c0508532addf4d943fe56ed86a21bd446556e38c825b8ab75c3090d9d5ba684786bd11415b9e83887fcadcb010c0208322adc7199c215932c85c308ac31542df874a5b820dac2e105be1e3c3f281b4ac53086c32482c32c511b063a486c0a23b18d488e56e18cd2447ab6fc7111ff95b7632d8631253122e633990d28c2320b430846c18c1a1b0445c919b0c2323849fb460d8c22183297dc669074a4bec88f515b8ce6456ab6dc09301ca02daaf6c6732bd90b3610082ccadb305d40b99130adaf3e3c77481851c755aceb59838aadab179435356658c8e12f4b3252f7a52642aa5bdc10f028a4bda5bbcb770b8e2dea40cc35110315b4e33a85b8ada30ab4b1f561b8cb2172437b961aad9b0ab4b6656cf86a25782b66c65f0d115b2e02280430b415b2607a944382f2510ab63c3a115a15b16b1181e1226d5b0e1128673058649448f783a925d20a640ba817303c244c489b95ecad83131c32396bf886211aa9dfc63f25460a9c10a93bf11ad5af62f2936c9037206c46c56bb8f8a21aab5cc15d22ed5ade10a82a72cc15ad631286ce8a2b104c28a56b3843e0e72b58d59b0d9d581eaf596072bf91af630886bd06e94f462e186e48e8b14743a241e383c64f42372c7070dca0d9c3a04fbdad1e3ef2b57d1d92ab55ab620887a0ad5705fc6fb56a98b860f3485556a796f217145be56a58e0616e2b51c4750b4d580610b82af107a5804b0e56a180aa015c2e0569f8c5209823fbc1d30fee1f4ab28c6592ca15a3eb478fd0ad3b19642e486f70b515a6e3858500ad330eac95653d5a546453c9ea51cda39a0652aaac09501da) (q (ReplayFast.packedGroup 6 0x303c2b48561094130465ee8b4f300260243628c0d17722f4632c92552c8d2ee636486cd0afa18642bf86c516f2308c60f8be32c5a19646a893ed06a222b445588b51772445c84787ff0f321d841c7969d15222f440e891c12c0130365ee980103fe46fc5a7861f0c4a15f428585670ac61564c0a981109422f6cb168c0d1b3636b423c8c7697b7187c31284a10afe60346cd8dad18ee11e46078bdb16ea304436a961ab02b15fca4e9815301a35446838d9b1a6e51640fc80f5137a2dbc73f81b32f3d60562be8be32c5a5162b53c57d0afe5a9a5eecb4f0f0e60221f1cd37009e35442bf945902a603cc5f483e317b9604ea2c8cecb02360141675809b0121b242bf86c50e7a36bcc07d62d301b174c2e28c28ac5b15f42bf962d1845600636486c5300215fc17d878d2fda36bac05c1012b0d44a636686c5064215f42bf8daf1a12354c64e82f92fe107fe5a7857d0b0607fc5e081cb039a021404482fb22521e34c05819f1a75602e3c6857d0afe2f8c5f485c52e156026894878cb00b1b243668289050a0d120ffc6c503fe18646bb91293009601ea538cdc83ff07fcbf5c57d0b06092c748c207039107fe36486c52fd61cf418b8e91169e15f42bf858303fe072412b8daf193a3154bf7818b1b55511e07d819e83ff1b24362873d0d9a15f4042808903fe07041a2819f076234ec0ee8be317e229cca7385d319da511c62957eb862e3a4436486250d9a15f42c191290f1a0bec0e490eb040e0d14296878d05f62d3c2bf85610aba52741d881dd29ce5174bf5945914e55276676949d19ad44a636486c530013a465a786c90d9a15f42c186c5300e0e341c78317039243ac0428089040e0d140cf83a907023a44c00878c9d231b242be86c50e7a34ec5f18bf117e62e3c5b78a730daa44a41548e90b00f35dc36286c93002186436298058ec21e325d6cbad219d600e86a84e0b003148c3a057ff99da5ff62b0852caff71b643a797f991ae47dcbfbd2550b11529620f84e0a70b00349c24d4182365292694c6c90afa15fc36285f7040a1cfc21385fa99bf350469483b919bd5fd663b8d7f04f2347a0eec61f0c4e077414d50a78afa429abf9c4252fa55fc65e18bb90b8e2efabf7ca9d1522171c54b57ed96a62d3c2e48b48afd72a5c54e85c91535064e076814d030a064a929c67324a537f6bf58f1b030637f2bf5c17d031237a2b59d6b31d5e06246e856b3830e5aca853c6ed214d5fa60839658a353108c8d452fb8da64beabf3cf4d1eaa08cc6fb56b3831637f27a7c63f29bd0e1eb5983869d670e748444e03808200fc0218eb31c0606147a757a5854e0abc4bd51758f0e442a82dc5f30bea023a826c177005257fa740d0551d0211dc826504987ce413a73ece7d08f64122742d05b20a211dc74245098e261422216c67100ae01442169174aef710ac9ad576b8cce5dea13bc27711415a8633a87092d415b6631886d32f4a537ab52c5eb2d4954860219520a32f04ac00981b8a2e708548cb421d8c7e0e94b7082a7042a45cc47188df10061e5c11d81890ea506f632781bd0439142602980570a1127764ee89db00654a9649c893b254a2bd429f82eb0e265dac85396d90a695dae29f92a50de21212952d2a5169e234685b8b310a822c92242c52f0a5a1464468861b0c4a121427084df0dda4f2a933d26701a1121628c93fd2896435cbb58503010612129e5c51928124ff49e6808b082a435c9e584e0a54b5f9c57a4553a54a154abf3c3ab0a7e5062bf2c0c50196192404f57e388f24cf2245c3b7201d121620b848b09a21214315555380ae554a0ccc6290c3a0662bf0c10302164e22befc6530ec15f760ae92e28f3753843cd95f2afb7085c1d397d98cd220a2bebc381068d5f563868776909f213c1f65719882e0fe2b5ac2db0db65c6237fc6b50e9d16b637f85acad631bc431284392d6114d6b5a8534adeb15d4b7a51398aea18dc89c923ea2bb45741bd57d38afe15f42fe57d1a3ee4b6a994c3a3105320a4be886b526515f4688f86af10515f3e318874ea7ef0b6c9fb57b987464c22af4c5c10b760f2caf4571785b622bc36d9716a773082c0e451738cd245ccbdc88350d5e4ee2be6c6e9214d5f2e1eb84e4af9305d4898571b846630da2d6c6630b594b0e3ac92c30d0d4f6637893d88edb027401946b98cd20e943b646b38d7e1ae435995d987461d76aec971b0eba1d3abe3c8cf0e9d5f16378804300820c82bccd0eb0b825e642dd57c3a31e5d4a8b1c70d0f06458abe0c04d23715efe2e388c4af7b15d4b4d88a92cf14fee37c83e70cc64feabddc07305a95ee6951914f22e559e632e9678a0c315d483055dd8c925772b4dc74b2d355ede04280d8af6b191c26391158862119213ec65f222a012413e57b39fb2161c7ce57b181fa0a1416657afa4f2537abcdc16d2f3544a62e9865f055244a2bd6d36d15e55eae0ad8504abcf1bd4af357a98b8e2292bd3c3a32531579eaf3940ca7f7171c9fd57a58cb61bd446b88d5119e222c44190710d0e1c6c1d98994acf3174cb3c57a3847a03bc11c4f93af46158c2b28f92af47416c2b38f82af4302c471d50618c7641829e5c6c327955e7e0a9819d22d745ac1ac55fb886a57ea982c6f52e1a4c14a0652d9874a4b62bcec6fd150d4c7688c876a8463184c11853098ed61da4307931ca457) (ReplayFast.packedGroup 6 0x3d4a664c118d9a15f42bf86c5063a5fc41a88d3e97b715fc61482210d9a15f42c186c517825fac103831f03920564165808f1a7e1c5c2908d66977f171c5a94a0f8d921b3416182c904a244ec5df83449407280c06b4221941e171c50d40bda26218642c08221017a427a501c5c30c32187c5014a139706171c5be4a05808a132e2be8581083a132c92149ff8b86186406b861f13fe280e35286a70afa16043629767099a158c94549ff97b630444ff857f1426035c2e186190c3e1a8c6bb810b041a1b14bf593151a12161c6c48045083a469c27049ff81ae170c30c861f18221a8c5ed820d05462f442be857f0b0627fc5018c1f17c6308c2e785d10da628146ca85a51a420cc40f38285196a0b7463c8b79254623643cc834f1aee4c5464e810f028a04dc3e9916d01ce0f02502c57d140a2804085820d0d921b342bf86c5082e46ac8d3947924b930465ed8bd101ae209c2bf8a13182228765f485c717e1284e50985c714393046350820d054618942be86190b021b146088e870a425d0491c846b0206469a608c34f0afa15fc98a97ef247e23643cc83c11ad605f40c48cc317d6310a5edc2a3069e2f44606922717b5303e39b84e2981b1b24366857d138228145fdd1d3073e2f76912923e97b7035c2e1878b0c3e186435191bd0216490a5e8c5c301ae1b2430f857d0c3215fc3628c251442287c61585c7185a2f4435186a51d461cf48de810b23bd2f4606b857d184a15fc61585c70f1630b25e2c6c90d9a15fc2c1834705064cba5dfc6270c32098416183b09703189c30c826105860b2489d45ab948e06cc54841ff9b52187c312857f0b021b1426e8d870a3214842b1855907f2366c6d6849b1b26110c23a8bfa81af15f42bf80d703fe17dc72a92770e72084439a836707fe106c21086c509c6512c09a810d1b4a365465a84ed0a2507fe06b85ab161a2d3c2bf882703fe17145a441ff8d8a1b2441381ff0e761e1c31783670afe2e045df8c2b0dba4dc45e88d7311ae54cc8fb8ba10b120f3427190d525d246d25c0c6590d8a1b2441381ff0e761e1c317836717021a1c456887f17a22f1436e97f697a322b443f86c50db25fda5c0d4890d8a1b2441381ff0e761e1c1b386270c320a8c15682af17b62f445b28b81170d2f6ea4483670c4e18645c28ba917032e0412f4bd18dba18bc36297f926e12f0e07c808e83ff1cdc0ff8dae97031b141cc980325d1209e2be8b408b572c3406b834f169e15f42bf85ab104e1e3417d8b811402281460f8b790cb218d4157936b1cfe2a425c0cbc30daa2d3c58688270f1a0bec2d580d7069e187c31386190afe41bc5e885f91a6e0abc5c08b7d231a0ea41ca4bd18c3241bc17d86250afa1604362831109c25d0428585630ab211aca738bda97872d3c58688270f1a0bec2d580d7069e15f430c857f184630a45c1862f2c72196483782af178634dc1b18311153a4dac16b810328b926fe4128bae91a7515c6d448258366341a0ffc5ab291234241b386250afa18642bf85810b8a161c5098a0f177e36240d9841f07ba5a9c92188d3018211aa06bc1ff01ae209243ccd091aa60be464e48258afe15f42fb86c908a91636102913a81af07fc06b857f0afa1e1c2fb435d8afa15fc04380850bf5035e2bf857d03fe17dc39989bf0b8616345aa92d101ae2f745f140d78afe15f42fb87330d8a035c26e41dd8db219647b940d78afa4b442c193b90afe17dc39987150b8646fc5a786c90c4a1b3430c85810d8a011421083dd09c217ec0f4820506920454898835d1702077404d80d7242211ac2ae958a86bb34c46918cf31a16055c0d18bd10a2e21e43fc882503a60d74b68912726e12f462bf840f080a34bc6968bb9897616c22c6c57f0afa07fc2fb8733137e46fc5a786c90c4e1b3430c85830b021b145e8858d1772287c5f982ad181e2ea25dccb4f03fe26fc5e8858d0afe15f42fb87330d8a18c46068be309ba1b642e18bb8981b15fc2be81ff0bee1ccc4df91bf169e1b2431386cd0c32160c2c086c5055a30345008b9b181f138426e84210bf6082c10281dd04c20d2404d81150065303631885c317bb1b14bfd4bd18afe15f42fb87330b861b1460f8c2b0c5e5fea5dcc3cd0b1216a643f88d5247d1636691857f0afa17dc3998d3102ae08b438a85c30d8a19645dc8c250c5e1a1c45684dd10fe445c1e685890b1a1abc36e81f50b520d74411930297731964691857f0afa17dc3998d310b8618c434388ad1156445c3cb97cf0d5e169c20281570afe15f42fb87330e2a1b149b8851710f220941ae81e928bd26fe2bf857d03fe1b148658421084e13720ffcb4f0d921b140ff873d104f5c2c2d5c57f301d07fe5a781ff30026024312857f0d8a2f746068bb9301a35446838da30b5634dc26e83cd104e5164bff482782ae07d401d862f17d226fc5b78bf10cb20ac40d993c106b2103c87f45ab854615fc5a78bdd300260246068bb90d8a16ac5f48bd117e116ae1518b4f300260245ee8c0d177215fc36285ab16fa2f445c145ab97ba600416782690afe2d3c0ff9809181a2ee4c068d511b46055c68381f5036606bc6078c2906ba1964a00881d104e22b43d2887b222e074c28b84050b55303e2bf8b4f17ba6004c048c0d17726034c0882a3237e187c31286c51822283c26e83cd152e591c73f865d19da))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec5d48ba10b522e9a412c0ad045a59640d780d70afa52241b3836b12ca26044c18b9b170e416c4124965815a0dac1b481af01ae15f415389651a6e17cc8d54965815a0d9c0d780d724320a9c4cd89ff1a6d230611686270d9a15f41ce838921aa514c5488a2524322972443c0ad0c4e1864443804300fa25941328261071a489c8bb488795720ae4056834f035e189c2be86190afe221c1b3838d04ca06b41899453153e2a4454b8a9d11825812443c0ad0572209c5e8832d035e035c31386192596527c1308381041a221ca4985f306d6546a443cc531966221c6684bd1815a06bc06b86c90c4e1b3430c91d307164ab493e92cb04c22e04106834d02ba023c8bb85f32fea2b42413c0ad01ae189c30c9089104e2ae4161838d259609825c1d1ef12c9209e1169089015a0d3c2bf839d06ce209c31d8b5516922d4c2d4d4df24f249d215cc0ad035e035c36486cd05720ea4974908923a653f42d490cf015a06bc06b857d0afe1b14676821113fe2df65ed85fc93ff0dac9d545a98c3e15f430c857f010e0b1c92980fb01fe33b435487352a050ae605681af01ae15f42bf82b9045a16a404389ff2a060d9c39a839d19ba187c30c97e902121aa24ffc61f0c3233b4bf481090d4d16a611696590b520e7418790cf0bb330dc66b823319a516a68678cdc857302b4313857d0c32160c15c85d90b524b2c10481c9061e098a2ecc1672c6516a6313861904c22ae215cc0ad035e189c2be86190b0633b466e821105720e34a4985a9039609822d4c0ad06d606bc67680d70596489c4a6905a857302b41a781af0afa15fc1ce8b7916fa2e141b386370db22e0c37b825faf5e1c6a056c6270c320ae42ec80ad161a2f44130825f19b2335c4ff8ab88a6b14fc29a425f85721764056825f0c4e18645e8826107362c3455c85a913fe0ed461e8cdf07022efc0bd8a3c97a3176405682b904be2f448c14bdb8842203a5e8c03f237e1b2436685830b021b145f5809d064200cc1cc811b2fad2efe65e8cbf077232da507c6f72b2d27fe1dc971b19a50c7610281e684bf1b342be86c5063a601c12f8be2815b06bc06b873f178a176415c81af01ae02b412882c913fe0e34a258a0f15cd287691a8c7e941f189430c927b17ca1a7c34e8a0f14e628742358a7c943b1b2422a97d3153a10841a88d42941f18942be861928b62d545868b410db618dc3aa88d723ee16241e68469163a350c1a891f516a527fe06b80ad0572283a056c39b178a176415c91bf035e035c36486cd0d8a27fc1ce8321015a0e041a28a13840244ea056c1152406597c31386cd0afa16041c58a13015a4bfc850808d041e59946768c531b520f7473f8d87089629f2509c62502065914ab88ced1cfe28f24ffd2e9178a046c8df86cd073a5f14be4473f9ae61a746bb45d98bb22f140ad96328beb021c0cf45d98c4a5ff48df80d70d92187c36686190d5204242ec8ccf0691176630c861f0d4a1aa421286c90afa15fc36285d9040a05a439f85fc8bb3187c2be86190afe1aa43528425021208149d585fc8b53348c67a8233187d149e0fa81f919e50ae60d780d70afa160c15c8bc103960734192946f011a07a468f804d1a6e187c30c86a70d4a354411686810afa16046b9976704ae0f742ec856318a6361c6768da3006e102ca2c815321890ae602191bf01ae1b24366857d0b061b14293831f05722f141038115039244c4161913b068a455c1d842b98a4e0ae40d681af01ae35cc10585a90bea601a2d4c57d0b51149e0d780d70afa160cbf5831713fe4ee429394590bb233b24ffc3172fd60ae40d780d7038217d44ff8ced28b2149a4ffc1c1062e15fc4ddc6c52fa654f4407c42709c517d62ec8ed12fa5176630f86190d4a15a435342b981ae1b2436282b90f161cfa293c6cd0afa1b145f1907517e50ae615c91bf01ae187c30c85f50d4e2f140af85270bb117d602191bf0d92187c2be86190b061b142f985f527721ccca3586a9011e49145e242b981ae0f8c2b282b887c71b2436287410d361cfa15cc0d7035e0ae421187150d921b342bf86c5101e354439e86a128b234dc4dd81f90a360f8c92e8d92901f06b42be869f0d3634ec2d4cbe317e616a4b02435b83f203cc15e42b98e2a010c8df86810afa160c6768cd928de1a7c34d85f527720bd466b8d3b045a07e415c8a1304d244ec99741af81ae1b2436285c313fe06bc3c5873c8573336466b835b101e0ae2509c42302be46ec0478cd919ae038c95d835a84bf189c30c825f300e2ebc508d20d16dd283622f83dc94071b1427245d98afa160c0218207235a0722110c57f0b0213dc1fc41af904e27fc8df8bd101ae1b24366857d0afe1b1431b86d914060a8c5e28bbf141a284461485d90bb62f6c50e94df11ae2364401879904420b24162820114262e841a293bf2be608541cf97f104722f741df83210b0e06bc38b835701da1e7c3fc81d71a26135c68d42218afe2efc61480d70b8627fc1108a03237e2f145ed861f0c323044351912928ea042c0ac9556982318946088c1f8ab214b2608c57f01ae27fc1108a03177e30a450e86a117a246fc5e28bdb1822284450686c90c4e1b342c18e87022a44c460f834503ce0b0c1cd81750715307e31b94df11b21e642ed85d9054615fc2c1839f05062f7438b83571a02346c6cb83bf0346) (ReplayFast.packedGroup 6 0x360c0d78d8108ee4cf2407c0511442323c407918290e3144443887cd02752e863648b9b80a6015c2834b8f9442323c0c48d5b188e53f48df8bea970b0ee4a204b81968a2ccc1f38b2696fb15f42bf947296f30bd4a254b73844213725b7c189028e06525b4c051101d2d962bf85812e312d7e8b5819a8edb160c2c0803f0ed92a7e100828522752a5e04b816e950b1f7c4108a5d829e07d417c83589443048c5014a1d83f6544a508c093016527fe144927c93cb112405d49c184221ce4bf949bf81ea06524ddc04d03e21e7218fc6cd0d8a5fac18f8bc09337083c34e85fa9307039c0798c6292cf355c69f4965840a5fca47dc6c90d8a34a439e48c98b8e17145a548c18d0e449cbe74887a4120e6a413c089033d209607d9586901f01042c185810146045c01946a586ba58c2265c4cb1b1513162628ce28be711c42d845a98b52104c2088d968b534c346d1458d880e10146d144cb9b36169468c44c599aa1694676430f861e4b2a234c20d2c4d10b630c86c50eb50da6a8790bc86cb109c1324363943a06140bd8c7c84cb083cbe941ff8afa160c74841af988e11246c140d786a247fa056c0ad22f6035a056c57d0afe1b14056826504220d8c0d785fd0b564c5440741af83fe2fcc2be8be30c6e26f44e08265015a06bc06b861f0c320d9c1b5905b0e6a2ebc1b284cf0d510d9615182cb058e2dbc5c781b325b6085490b436383fe26f44e0857d17c6099405680d706c652241b3836b20b62ebc1b282cb14210d960ff80ad06c6099439a8739137a270406b861f0c321aa4265948a86c715f42bf80ad110e09960ff8bf304ca07fc05681af0afa2f8c5b78363259626fa1b1c1ff0afe2fa42be8be3015a0d3c1b14265835e09941b2838d1ae50d960ff80ad14e626f40d78bad28c109960ff80ad069e15f42bf8be317d209941b1c36717e25d7c93a42b98f2e48fa132c1af073235ca0ffc0ad035e035c30f826506d210b40ff8d73062253fc2a88469004e5d9c06241ff815a0d3c2bf82b918560da4616857d184a131493a88c90f32035c2168a2104ca06bc30f8581193616341b18a8508d25d9c1ee81fe86c700fc1a7861f0c320bd41b1836523aa366c35382a32ee60f04b648cd08b1b10b441244c5885a06bc6d7442d86d202b4108857f0afa209a1b4c2b91442099405680d70c3e18641b4873513fe040c47d4369815a0d9c1b5836904ca06bc06b861f0afa1864362842d1ae611a435386a52b3e303a216c0ad06ce0dac1b48265035e035c30f86191ae653fc23480270d4e10b40829510885b021c26280c48573099405681af01ae0ae42d48367085a17cc460858d08d235ca460c41d0846522a2f9c36902c6035c30f857d0c321b142f986a70d4a567c39b84dc8be700fc1a782a302063034921442d815a035c0d78265057216a41b3836902c600fc2be85810d8a17cc39c84dd2b3e0f742c6810308d2416c8668051085a27946b18d5f08ee31a22d4c57d0afe16a4443c211104f17f42d58427291516a630f86190d8a16a4413820d0d4e1a942b184dc8b5316a4413d3151ae516a630f857d0b020234106976707b90ae613280ad01ae187c2be8581057216a42d58825110e0f74413820d2ecd221e30f8619083a1a9c12883d92c89209e05682b90b5216ac132803f069e035c364861f0d9a15f42c086c507ba1384bb3816b0546040c8d38bfb235516ae2be857f042216aa2d4c2b904ca02b406b857d0d8a0da41b3836b2b3e163423488250e7213822c6c61f0c321a9c39a86a888d3040c128977308d20e5a15cc2b9104a099405680d70b1a040c12897732cb24ba41cd458d8c3e186436286a50d4e158c27142b9815a0ae439c931a88d34ba4b2c42b9815a08442344265815a15fc15c858d0b520d8c1328313137602b415c858d0b5209941878825835e35ca234c57d0afe1b1440785fc84cb02b415c858d0b520d8c0d7857d0afe099441293151ae617f4bf984210c4a1864234857d0afe33e46218d5b1ac611145b982331a4e52646bb482584ca0ae42c685a90d9a1b1490e45ab884217f2132c0ad057216342d483630c4e15f430c857f0d8a09941888b7d01ae189c30c826105860ae42c685a9015a2e0411682f5035e341c68f8cf12606068c3f287a503a616ac1968d7f07422bea2d5c6c90d9a0ec41a645a9815a06bc31386192596524c90983971ae5163615c80ad035e035c2be948906d20d9c1b5858d0b5208b41cb8d7319f217cc4ff91ab0366266a2d4c2b9015a0d9c30c86272912035c0d7858d242602b41b381af01ae259c1cb89ff1ae516361a786270c3216a42d582610b1916ae2be8107058e0b2c1cb8b5f16f22e145b28b690742086431b96b52e2e310c66e81890b5516a6116858d872e35cc39a8d76857302b40d780d70572209c2c685a906ce230405680d7035e0ae4413858d0b5220941658ab8904b187c30c84cf0f161aa22d4c0870c4e15f430c857f0aa2540c62985a915720b2c95e45a9810a44ec68f834f0afa160c11681c91a0e08cc69b8d7301fa0c4463b8c9b030a2a7c5488a2504f22f722c6c827057202b41a781af0afa15fc443822d2cb220942c682a70b522e6a2c6c57d0afe160c69b8c3d042216349dc85fd08361084213803701da342c67983ff084a34b46958d31009a07ac69783c502aa1e74222926a8b53)) (q (ReplayFast.packedGroup 6 0x103c07c809b006604540978131194245c4a37814b03d208141078cd319aa335c01d81a301ee4e620e6c5810afa02e46748b69196e135c673842107ba10ec2bf880f0d362fcc85f8baf186e17ec6718cd919ae30340c181e9009e10140ab8c28817301441a6841d01fe02e40e6929d101e30dc6748b69196e060c26b8ce70afe2fcc05c8a9f098a33b436486c519b21d0438b8a94839b07341a680b90d4233b436686c518fe13842fa976f24f60c84a3240b9883a03fc40781cd19a61b142ec836318fe13842fa80b886c718945b48532869b33b40e68cd303ee00ec028804519ca10441a684d719ce0d8c66b949d185603dc1cb87e92b7e328408a9131013617641988cd516f24c0a1cbc0f710d633a425c843b0892549461b4363869a339402880450b0616041b180f1186e026c0198115178a0d3402885810b060114672836301e230dc04d8033022a328426b8ce7039a334c54f8cd5034603f46768411041a43b420a8ce309da0fba1b1c1cd19a62a7c66a81a301fa0d3426b8ce716d233b4672841103ee00ec02880450b0616041b18c37013600cc08a8ca102964e621b1ccd5009a135c6738ced19ca104466981f700760d8c8b68877072e554466c439799da334c66a803b06c6068c10690ed082a533c671436389ae339c0ab8cd9041a43b420a84c507b232dc2bf8ce90892060c53b434d99da33942088c7f069a30dc0788363072e053c0a88cd92ede339a1cbc1cd19a62a7c66a81a3009a33b40fb803b0f3a1f0c1cb9345196d0e5e54f8cd501fa028c9cc436399ca0d3461b80f118fe33b420881cd19a607dc02880450c3e189c30c949d0d4e1764130895f06c635046508bdb031633a21b1cc3706c629121a6cc7f00a2011430f857d0c32160c2c080f9013600cc086834d029e05140a88cd91942339c6a0841f2ede32dc1ee8cd7293a1a9c6238bfa869b01442c08583008a026c019810d18fe339467681cd19a61b343628c2d01ee335c54f8cd50346523c1348289069a350465b9209188e0e5c09387c10f4a4e4c6128ce2872f0bd493d8cdd041a22240ae825106e21e141cb4c47830233a21a6ca9f0d921b341a64c2daa4a33b40e68cd303ee00ec6728411185a1e84435879d0f8601442c08583008a026c019810d18fe10ec743812b24f65dbca4e84b8985b1b14027804b19c63284612c415044213820e6cced0c4a18640e68c25175a11aca73825719b930ae66c8ced0d921b1428587170e8230aa612cc2519b233b40e686c90d8a135c67387410e2e30acbf58cdc9857187c30c949d0d4e2d2a612cced039a08249d68e871787014402286250afa18642c0841f02d60f745e1846a839b0144022857d0b02107407f83dd039a0824965808f02d604ca0e6c57f17e6338c203880f186e00dc2be858319b2309411681ff039a43ac66b82f519aa03bc66e831718fe17d40a7812d0f8626ea612ccd903fa15fc5f98ce3080e013c2be8581083a0f7421d880f186e309426b8c7f063e17d40a78cd7185303bc8404c258afa160420e83dd0d8a13845b490a4941b12cc5068cee8173135c63f857d0b020f7421d8c37008a30943e387af0fd602ec05c80ef001e335c9d2976f19b1309663f80510c4e18642bf95672b4e328466c822102be4d2c86c84c51485308e10890ec98230c5ca374c0f901e10745d78c0d186e335c077857d0b020f7421d84d7138231fc66c85f5029e02ec3d687c5025a0bd4a37927a981b15f42c1822d277217625fdc43b19ca33b4208857f01ee12e443587c50252559c0a1814f1942023c66c8221040613145494a0d835e31e4506944697e712342d84bbd8afe2ef45d942658c3e15f430c857f0bee09943544bf18c5e4f025f4cd9b08ee364a5f2c14526752ee62bf8bb897c704240cf4bdb828a5d823dec7f90f792f4634d8c54975f15f42bf869f21952eb62be85810d8a52941ee4ba98c6e1b648a14ba781d615fc2d884710f6b12c43da8866941b01142be85810116022403a808302d228341ee44b38966460a5c7c661281d283609986c507b213840b095110269203e2be8581083a28323b6c15b25c512ce2598a8a8d4b014c08d876c8beb15f42c0841d07ba33a422f86a4896717d436284b30aae1382352c18b186d12ce2fa84b30d8a156c27044b38bea01240d786250afa18642bf858118fe339407586a5083e13c4a7d83dd21ca338c650843b08d658ac23b8145021e33740618cd7101e21ac2598681293a33bc510c7330bed203e01c857d0b061f143d0812b03d207cc17a81cb19a51a9674385f5819a06bc02286c90c3e18942be86190b021b1426b8117101e1a942fa8ce719d23394510913117d658ac61b83dd0892108420a8cdd19da127c67194fd08ee33643a0871717f128866728ce7019a187c312805300ae2e84650849f23c2338a2fac6250afa18642c081610bea0f74860846a8beb05842fa46a589ae01242be857f0b0210741ee843b08be28842d88b8f1b4231446758d91006e024c0728161080a35bc86b94fd062e353c682815703ea1e8403887ad10f6536c05b8d35045a131c2b485170d4a400a5c7c55f0aba33ba510c57d0b02107425d83dc901f14fc54541af8c4a06bc29647b78f6e02ca0d7ca21191e41b466281172916361431286190ab6155c6708465171e398c623880f18d6522c6c2855709e2) (q (ReplayFast.packedGroup 6 0x292452585c5098e29321a6c0b9017a1b140d7808d083a1384265861f0c4e2ebc5d9835f06c60a6c1a68c3b185e1ec461e434d835e10745d780b902aa15f42c083dd08760d3463187ab2ab514f63ee819486c71b141b184e086bf015429e434d817205542be8581035e10741ee843b0e6a3184aad834d238a0d7c3ee8d0d0fe30ee40ce47358c4e187c0d7841d175e0a6c0f687350f6309c451247358afa16040d7841d07ba02e436486cd069a0d7c63283490772512c17a979e869b131ca3140bd8afa16040d7808d083a0f7421d86c509c2132c05c861f0c4e313407688770f5a1ec44108813069a2ebc698873518e602f402a925111ee09c468d4735811a06bc20e834d0d8a13842be858107ba10ec2658c4d017203b443b87b110261eb4410805101790d6e1089170817b02340d7841d175e34c429e8d1b03da02e42658c4d0d8a138402286c90d9a15f42c1835f0e6a0d241ad944b022a05649dc8c11017914f620e857d0afe2594102835f07c70f8c2fd434d8d8a06bc046841d09c215f42c083dd0876132c62680b901da21dc8e2834d006e368c29e858d1a361fc44dd4877816a556c04a8c7316d2332a3f8cc970e6a0c446b3453d811a132c626834d0b1a368c6c6804f017203b401b857d0b0206bc20e83dd08761b14270804500aa1fc463980ff16d22a7c6658d31012a07ec05a8b790f5a512c29e81328fe303b401b857f0b06556c3d687a9239614f40f382692ee914f60f482030e6a544a1a6c57d0b0206bc20e83dd087615fc2d88bf308e24cf463941dd8c3e189c2bf85830406079c86c832b02164a52046c4cb017206340d786250afa18642bf858108d60f7421088e9011a368c6cf8c4d0892062453b8a7516fa15cc2e28a7b0f1629e2046c0b911d203d40d7857d0b021864265862508d60f7420a842107fe02340458bad02aa0d34288887310ee473c8e287f110a61f7c0ee853d111206240be8c49186a310c02790d7062e2eea444cc4f1b1e00dc0bd804f199a35ac8b694fd03fa353229ec85301ea14f444480370892363c027916d03fa07dc6a693ad1a0522262be85831892013c4af8bba8a7b15f42bf8a7714ea171425c41dd817203d40d7857d0b021864312846b07ba10841ff8079008a15fc73f8da918a606744448a7714ea02ec29e81dd09710d3605c88e9035e15f42c086190996189423583dd082a10841ff808d01162eb427388eb24220d32475c6190c4a11ac36486c511d607f40fb88ed13ae1d046a6818908922df453d49d7a75a33c467d84ed0662328a476cc39275a30fa475c6190c4a11ac476857d0b0623ac01b85f512bf072c18b8c4291db013ca3f8d8f189223b4a2581890dca2422475c15501ea18943ce91c511d614ca476cd8f189206242248b7c91d72da44768d8f189223ac63648ed89ce13b49718c3319623164475c1890fd123a60d7857d0b021864265862508d60f7420a842107fe2eb405c8d971896366c6c58155006e03b402788eb11d21e8a475c1fd03ee35249d68cfe91d3139c27692111959132e05c81af101e132c07a80f3096634bc061c09b0186358a265c6c509961382473c8e7199a05e464c48e782fa061c63e45a99b32061c64a44cb940a06bc40780b90c3e18948c18b690d4a2fac02b8ba1289a127c21d84cb18ee0d345f489d68997015c3528a990b52132c47388e910de21ec25c8d971b1632b4276851091d3011c2be88eb0b8e1744474807091d7011c2be857f13e623ac2ed807091cf15f42bf85d30b9227ca265c0570d4a2a642d484cb10de21ec28b8d9718e6363423b84b08997189430f8057093e015402386a5153216a430c857f181a1a9c609807111ce23b4475895f099530363528a990afa160c980977319e201c401d8cf897f7103c25891b10a2128160d784211d0e02e4407818d0c4a39d403b94632fa61e2c2b9435f884215f42bf9277140a16aa1adc57d0afe34041198bfb1a960ee41ad835f0d021c542fb4bfb8afe42fc6d2481190220ada5dec3b923ad2eee2fa8c53189a30e40aa8bba8bb302e4073857f035e1074a3b908b0b1a2a64a3f880f0bea17646298c4d1866312461c84ed177707dc3d145d9835e203c2fa80b901ce15f42c0841d07ba10ec049955b0f5a1ea43d091cb0bb209a40674a0d8afe06bc20e947721161634a3f86c509c2203c05c93ad0bea283402880ff21da07a41068b79176703cc0768c3c96f32a64aa3458d8b1a36342098d92953305540a38cae941b17d4a3f8c7718e6317c6178c5918da104c0aa81f701da266e27687a292bf1a0c63184771a59224e027804d1a2922266cd844918a51fa6224955a8e6b05540a98d4a8beb00ec01b8c388bb307a489d8cf0898b4734a5544b381ea52821f7c7dd0afe160c3ce819d19e2259c14194a687b311dc8f84397807200ec640434d9b46224c6c9412f9966101c655412b8afe2ecc5de88c90ba62eea05cca0d153202e207cc1132e8502e650684b3035e1b1462e80b9084203e409781cd0256303c27041cd8e6a16aa097c57d0afe266a095c1af141a12cc62e80f901721084362812b2fa61ccc270412b99b2335c63f814f0b0215f421083dd00a2011431286190b0608141058cd519a649ec235809b0066043409594d10f9103e62be8581017210841ee8051008a189430c858309ae339c0e68ce508d6) (ReplayFast.packedGroup 6 0x18640d7808d09ae2eb4312812108d6042c20f804503fa07dc0f881ff187e0cfc61d41ff835e023420f861909ae2eb4312812108d62ebc25e843b0172556c9c3822d03fe33c454f8c5e86d706bc046841f0c32135c5d68625024211ac5d784bd087602e464c8c4f1b520fbc0a680ed1b1e013c203836b2ab602d49c38c75001a08b454f949703fe33c21b5c1af011a107c30c84d7175a1894090846b175e36a41f78d8f080e02e462780ed1932053401c84bd0f5a47143e295131376559c0fe8cb106d635321f7c1af011a0484627861909ae2eb4312846b097a10ec2bf85b117e611c499e8c7487b303b487392ed06bd04861f797730206160c2be9301035e203c04684d7083e02e402286cd07b203d42598c9519fe3324028809b153e5dbc87391311a3235243e4812105f2057c047820f26c6366a1ecc3ef2ee606bc40784bd011a135c5d6843b01720f6464a8c7d093e315c26587bf239621bc3ed819500da12c45d384771921132e0d7808d09ae15fca7893130be6324224fc5830afa4c040d7808d09ae0f64640880f192a0fbcbb98397175a10ec20f80b9008a1b34028809b153e5dbc8988c83190e048402681eb02a6088464884032ce50f6608181af011a0f6404d976f300a03621ecc3ef2ee6040c2c1857d260206bc40784bd011a107c05c804507b2469c2ec84cb0a4e327c2c1857d260206bc04684d70206011420f91a707de5dcca43880f19921b3436283210c3e18942bf815f0442023c24f820f040232ec6638cd108ee2ec2293c1112961132e05c814d035e023420f8c6518b631c462f8c5903ea0884636804f080604ca1ecc0b9029a014c02b85270b1a06bc04684d7175a10ec05c8cab18b2100c1ec43ef820606bc40784bd011a107c05c804509960fbcbb791a70966014c65485d98172163608794b08a4f02e42598d992a2a32b21f7c1af0172203c1f780f51ac50fbe0d7808d099612f405c814d0b0615f498084d7291a04b43e187dd0f8a203c20f857f033a259c1418d6307de170c39f90ca87df02e46b981af011a135c1cb8bad087610444dd83ef271e45e2265c1af011a135c64544bd835e023426b80b928ba0f8cbb98c8b0172061c6b543e3835e023426b88e701710dae1988cf12fd634421b1c79d238a0d7a1b0d38501690d7e0bd9526869b224c198947e826705e405ec111292d023605e86c509c202e4099803701da06240bd8d9f199a35ac0aa8b6929fa31d46a68049011a36a4209871703fa46da046c0b9017a062436281af011a1074270817b199a2da463a80931ad653f46a680ed0afa16041ee843b031a2ebc1af8c111a66515468e85271a0609c4119880d29b504ce05e86c5035e023420e84e10afa16041ee84cb017201142bf8583189a313c0aa817d186a310c5b4811729fa30bc61f804901ce0d345d7835f182204cc61e8c3b0bea149c03b808904e20ee401990d701220bd41b18715236e0d84202881d1892472c2d8847101a50d8e2be857f17a217da1a6cc3f189a1b242be857f0d8a314c3a084130e2e07f48db84c7140e23244fb41338afa15fc1f197d2817b1b140d7808d083a13842be858107ba132c05c80450d921b342bf8583069a0d8c2ec84c906d621dc07680bd02660a0c10090ed011e05641a34133904234da05ec1af008a023420e857d0b020f741a681330bb202e405e8155099615fc1b58877006e16345f984bd0f561cd48ec458d8172132c046857d0b0206bc20e83dd017a0d3402285d906d621dc01b813302aa163444987a90f421eb43d545d9869a1b1404684e100a646fc50693ad0bb11eae1a680b9017a05542be8581035e023420e83dd0876132c022857f06d621dc3d580b521160244a3b813f226104ce36284e10afa160c0f48cf118264eb40e58bc500a6042c09947ab806e02d4aad800f18ee3184a678c6c8f530d3405c80bd02aa15f42c081af011a10741ee843b0d8a138426580450b06014407f836b10ee03b43d581e919e204cc0e5436b8d921b144444363869a02e405e81550afa16040d7808d083a0f7421d86c509c2132c02286c90afe03cc3d4836300a203fc5f9858d06d6224c3d588771113490c3a047ab96d200dc3d087930f5a02d4048800f012a4e3465d436b869a15fc0d7808d06c62fcc2c686c5083a13845b487a9017203cc05e81550afa16041ee843b099601141b588770f56013c48089031212171c6c947ab806e15f484087a1045a08cc3d690eb2a4e32e21b1c6c5035e023420e84e1069a1ea405c80f3017a05542be858107ba10ec265804506c612f41b588770e6a1eaa43bcc531043131c527436b8d921b143a0836b03b91ec630c9666897b15f42c0841d07ba15fc02780491202240c6368c770b8a16c425e89048e6b104c39a8c768f5700dc2be87a121021eb411682332ab643ac62f47a983f607cc0fc8d07275a354239ac57d0b0206bc20e83dd087615fc2c685b108e24cf21b1c0b901e60a8c1a680bd02aa15f42c081af011a10741ee843b0996304c9838363006e1cd468f8c6108265aba39ac0b9099602342be8581035e10741ee80bd069a0d8c01b93070546304c079815508761cd463b8413137642043c991d7238a0a9c3d280b5001e074a39ac0370afe556c13887ad0f521e848e5858d0be64cda1b1c6270c3e0a8c14d857d0afe314c6178c3b04e2)))) (q (q (ReplayFast.packedGroup 6 0x30f41dc8c3e825702e40d7808d09ae026c407945d008e2ecc066814d031a15f42bf812b025e04cc3ee819d1a761a6c5104133817206bc04684d728ba011c5d980cd029a2eb421d87c3024204b461f82f505f251bc61c412f825602e40d7808d09ae026c407945d008e2ecc066814d175a10ec0c68c5330260484a94412b811a026c4e085631b5d04868e287c306c1026e02381af011a135c5d686250c3211ac0958121039a026c6cd8d37044207e46a8409b839a011c04d813303fa07ec691409b839a06bc2bf8411080e04bc6c587df00ae026c2d8413383fe073430f8619008e04ac0d7808d09ae2eb4312846b019a02e40c6857f29f234ec099804f009214642ac908b09364ccc636413383fe03340d7808d025602e4a7c81cd0c32135c5d6862508d60534023843b031a07dc0998bdb05360c3c5df41ff824204ac30c81af011a135c5d6862508d602e4066814d0072011c21d83e30b52061c35284111a66234c65881fb0972012c8d741cd8c32011c090812b035e023426b8bad0c4a11ac05c80cd029a00e421d857f03fe0cfc1108411039a14640c3908b11a60d348d94221819a02e46d48221030e013c201831e867f011c04681af0c3e189c2bf858303d2304c5e1967f03cd0c7e05c80cd029a04cc5ed8cd10d4a32ca0e6c1cd0c3e186402381210d4e293a187c6a51949088606681af011a107c05c8da91b2608841f7429b8072104434184b910d61f14a7b41ff839a023430f8619008e048435381af09ae02e42d48a4f1b3507de05c81af011a135c2d4812b0c322eb4312846b019a05340998bdb19921a9465641cd8a460232090c08d035e048439c85aa824304ac30c81af011a135c5d6862508d602e4066814d0072107c0c6857d0afe04842fb835d0bf61ccc28d88fb03d2082ca34908b112607340fb83e3030e55cc6a68d031a3a363c11682f9080646e20fbc0b9019a05340ce94f90fba100c3e181f6839b03346a48cff150a04ba090c12b017203340a68039008e06bc046841f09ae187c2be86190afe1a0435487332a7a17f403b81e9040a04842d88893039a1f143d081f7080616a46a495a719fd07de06680b91b1e33ec6a281872b4d073609580b9019a053402381af011a135c5d6843b0fbe21ac09784b9080634b46c78d450772061c0ce412f825602e4066814d008e06bc04684d70b5234bc3f88d488257011c05c80f501e634ba090c0b9019a053402381af011a135c5d6843b08e204843ef886b095e16a46a48d2f077203cc0ce4121811a189430f809b0ab2126a04dc7c50c3206bc04684d7175a189423580b9019a053420f80450c3e15fc84584f10442139c250809b22620434094944f017203340a6935e819b06bc046857f019a146484540cd8172011c0d7808d09ae32140798bad0876189430c8c91019a11ac64a8403024212e4435812b07c61a946458c7b028e04bc1dc8c87193a073464d81fb2a260c3c1cb412f817206bc04684d70c322eb43128c91019a11ac09583e30d4a31ec0a3843b008e32140798c950806048425c886f0fc6066a095c1af011a135c5d6843b0172011c64280f31922033464a8403024212e443787e300ca06bc04684d7017232440668047190a186430f83b9190e32740e687370d4e293c64d4121808e06bc04684d7190a15f42bf86810d0632745108c9a819b02e402381af011a135c64280f3175a10ec2be8583101e517461880cd193627046438153077206743ee91c5017608b411993b9190103360d7808d09ae2eb40908c8709920332090c407008e06bc04684d7190a07ec4078c31006e02e4a2e804f01e6054c5de40cd808e06bc04684d7190a203c61880b928ba107c02286270c3215fc0b590d9190616940668c5700a246a49a58209190208cc52140cd835e023426b841f02d6011486c8c830b4a30c405c945d008e32145d6843b0c3e189c2bf80cd2ab609c414d87ad12f21fd404793930412068c6404047835e023426b8bad083e01143128619024211ac0858baf0256326c0fb8c91008e07f40f88c87067e320a023c0b9025606bc04684d7008e321c0a98121186203b401b841f0c322eb4312846b175e326c08584bd0876013c203951323ae1eb41da955b06be323462b89ff18f9011e05c8121035e023426b812b186203b401b841f0c322eb4312846b175e326c08584bd08760114bb791a718ae014c02380572ab631ec64887ad028e4dca095c1af011a107c30c84d7175a1894090846b175e02e436686c5025e03b40738c53185e5dbc18f8321187e30e417c84c70a4604aa097c4bd025e1eb43e280b9029a04b417a8bc10c3206bc04684d7175a1894090846b0ac61494291917710f107de0d7808d0c32135c5d6862502422ee4235412f835e023426b8bad024215fc24f81ff025e31243d885b0825f127c0ff81f7017205341b581af011a107c30c84d7175a1894090846b175e12f421d804507b2556c05a8091000e0034a4b9515025e014c11091310236331a097c57f025e2fcc62c449f86d606bc046841f0c32135c5d68625024211ac5d784bd087602e40228c5307b2556c6688c7700a235041f7d515196507fe02780b9029a00e430c81af011a135c5d68625024211ac08584bd0876107c022840703ee2f6c3ce94970f86003409680b505ea30cc5e080531872469cad38c3e83ef) (ReplayFast.packedGroup 6 0x1bf44be94b912e51f2600d8913074a246a3dbc01b0b521f2491c896f130a1edc1d289a88f6f17d44e486370db6006c4b78669247e4a6446786f50dfa41c43db87a9138d1f8e33696a48f9316a40208043008a273c4c8909713ea18dc3f187c90dea1bf45a594b913d51f8e00d897b074a26c23e4c6db003625ec33492988f7f0864bec47b7a47227423d8c5f513151cfe321873e8f57170c8028dba8f531ea437d82df12351ea649a923d0bd61e2cba6851d06621d0a3bbc3a7115d1cfe02180452eb5193602180450c9a1682364c65b0d0d0f6632283d88d8b08941d4939a8c8301147eb45f39fb21114707459d8cb64fb2265c043008a132a2ccc04513fa166450a449f80962f6a1d7c3af13cd006e913801a815b1b8c291878b0e7500d6321859c8037006c91b80ad0d8a1bb42d589fd03661bc41168035007e010c4858133873a37fa056c0ad0be648dc37886d1006a006c32086f5008201143a788d5119e220c83890b709be0d84285813320ee26248978986826726ac89789ac803f0e8c9e9401b8eee16ac2f98035015a1d8c00d8019003a007c03f8081093e47bc3c686010d9242dc4d589d913ba04cc4f046c98dea10ec03d808108e2134436483610e7e1a6c4f385d313d51cfe4fe85d314291a6e2a092370da2199c31e940e893f1bd44b1849f0da642dc4aa83610cce1a6c4ab45f38082011439f85f313f11cfe39f85ab14311cfe01a8639015a1b641b089ed0dfa42dc4ef86670d371504a074035808200fc02280350d36274201ac0ad0e7e00d44e487778dda48da01ac76300fa01ec020803f006a007c021804500fe020484b84df08ce48e41b084a70ac6155c25d860113ea279c1fa83af1c7a3e4c8328eed207e41440a680ed0bbe541239fc041007e011434d80ad0dea1cfc28585190eee22fc467940d139e47bc8bd895313a642542d489848eef271c0569071225e42dc4e1473f8082011426f44af869e12ba39ac04b24c91b2601f80451c7e4104222905c8d8b1bc437489968c0f4ba4175915503ca1c4430346a58a7e454212fc6d305f2097a056d66d015a2754020803f008a1a6e26f84670aae45422fdc6e909c906661a893f4815b16acb3680ad244e010402281990be71bb427241999436287c3698a1703325c5446b888b0c662804b3c90b713c5066621d8a17143601ec020803f008a01fc04084e50dda42dc500860113c613442e984ab2072112c71740adacda19cc05685f3033227522f9d66d0bea17cc50045f58086011437686430b4106660cc90d08be759b42d58a1f1706010402284e50de226640d9890d007e010c29b80b11c0117662ba91d08b6326dc2d5c6e9246d16a602080450b071bc427245278d861392278cea92d563c52265c6e1256d13266e08ea102f63a5225ec39b06b912ce4d0835f134d12be17197c4893f18dc31f895888d3024c07287b72ee90fbe2ba889f0ffa492a1f1d2790e410f663c29770875f46ac2a089d8863f0c7c047853f20ce546c1d78435215d0ebe491854106c2249a1cbc71306d71bc49aa43618082011428c84de86bf1b9cbae435d8de20b8cb72431f8a7e419c18f951a867f015402886290c420a8218fc31f067e0d36494854112490cfe02b80530a7e452218fc05700a214fc21a84a4844303fc110430f9022066a14dc4152e91088620b848d09a107fe01b8049174507de042808928f642f20eec4d90d9d06be3618549221a1dda099c5d32db104be097903708ee40ca097c47b08f240c2095c047079a280a090c047079a522a061c4eb01f1026e023857d0afe010c06189f0811b0234076809b1885030e2c38c3881370234076809b01ce30bc54f8c3b290a0484629812f18921694023857d0afe5fac61c85871671023604d80f5011a030c259408d8b06026c2be930101ce011c36486c50242023463b8c5f0b0e04ac0998c73035e0774198874118ca1c5c59e41dd98e631b4364857d18b2141c2768b2c835f039c0468133025631b4023809b024231dc2c1857d2602317c2c3806900ce038c364857f0d8a31842d281af03ba306c2f1873b11321a843f38469045a56f20eec20d0c3e189c38a8c790d4211a416a82fb05420ebc3c641af98e631dc364857d0afe1b143a08c650e2e306a099c0e7011a04ac63680470136048463b85830afa4c0462f8587007e038c2bf842303ba06bc63085a513e604ca0eec423008e039c046812b18da0f1404d812118ee160c2be930118be161c01f806901c6014c0af808f040231842d281cd10920f420e6c1a300ce532a0d7c055026504ae04d80e316ca105c095848900ae011c1e686c516e600fc36485050267469c5e2412f891a04ae2bf85812b1104862128bae819b0f141f440b98fee04da04dcbb3130602360288047079a18943628e7509c9011e05c80cd029a00e402381af011a135c5d6843b0136203c5d9945d0256073409787dd0fbe048461e8a1d189104be05c81af011a135c04d880f28ba011c5d980cd029a2eb421d819d02661f0c0909567187a04bc61983b7065a3112099c0b9019a05340d7808d0136203c0238bb3039a04ac2e18039083e0114099816b03ba304c1a6879d080e158c6ca41cd813606bc04684d717722eb2099c0b9019a05340d7808d09ae026c407945d008e2ecc0ce809b011a02e40c680470ac634ea097c0470172)) (q (ReplayFast.packedGroup 6 0xd741af83ef003a006c0f3897d13f218dc21f89a50742563a21fc70d075647ea1f7c01b12fa19bc040857f0e7e1c242dc89f9247e235c4678803216657cca708961134a192486f83ab228e0bac24984fd068d0d7e913801b00fe01f41b882d106ba25f401f80430b8617d44fc9219247e25844678649216653844d2821f0ef21a74130435d8db60d441ae923f11aa220c1af85c30e361be4bab892686bf0d741a88043008a1e0c7d0435d8bea24b2168c5ab05a217d44fe42d1a44e16ac50c89b706a2006c4bf807f00fa0dc416889630c92508c4d3878306ba480415191fe86bb489c2d58a19136e006c4bf9423134e538441687830b860d748b089ee86bb220c36b83512d010b4600d8043045a0a9c0d992031f2d0aae3ad8653072908d631797bc825f04bc7388e7308ea39ba06bc671097e151ca03409b8b560aac06b801b00f6010c03f809b05aa08d47ce409b8136035c50a82d10d350aae04d80d7142a1a6c15582d1855a26da155c2350136035c50a869b003601ec0208043008a01fc15589b705aa0e9475e920f132e0b4417c89630776132c41d89fd111618bcbd986c885a30aac11a809b01ae285434d86690e92006c03d803f008a01fc11682150c6a06cc16889fd1fb2383c69c86e106ba193445589d3087e2282155c235013628641af82ab12c626dc37a809b01ae285434d86692c1a5bb416f89fd132e238c378888b06b90aae04d8a1900fa01fcb3582ab134e0e344db899706e20d447e0435f81ae006c03d807f05a90d7602180452d96167c316960e846b035c3b192270f1908ae16d932a81af16ac06b809b136d035e06b869b01360fbc11586f5046a265c25788ca846b1a6c1d2866901ae08ac37a82df11c620248b988e50f32237c84783ef045a006c90182a70136010401f835f0882262c1ae838f11fe12cc1df8235107a039ca218dbc88831a6c1d280d704561bd416f88e30aea18ec83d8645042a0a9c4728799100608b400d9203077e08ec0208235085200fc022846d11fa110421f8640846b06140c48eb884570fbc34d80d7074a085404d822b05be238c46f88e51006423c3cc859906be08d44fc899306ba0e3c48389a52c0620f211ac09b0d360fbc1d280d70cd20a9c11582df11c620242cc917311ca1e64116801b2406010401f8043008a1e147ce8ebd1fb2383c69c88cb077e08d40728093029e061483d843f016a1eb43e2812c84570fbc04d822b0b33485450c422b8df60fbc06b822d0036191411587852326483c4c7422b8c8a0d7c1f7869b074a035c10a822d0cd2006c00c801d13f228244c9863b0afe19b41ae838f134a08acb1e932c87df035c116801b24061a6c15383a5042a19a404d874900865bb436086fb0b320d7c322876713f2282431d879b036615fc33683ef134a3e647cd842906fe18aa3b3c64506be08b400d920300861e148c98f9d036627c22ccc6811432282c2cc923d2be607443fe880723f91b0634d80d72dda08b400d9203054e0e94340809b11960b7c47188e510061e64af983bf0d82166450c46c186be27e43c286c111fd035e04d869b0ece489c2d58963143259ac32482a3264e26dc1ae821f132e035c4d34767813616ac4b18767244e28623b3c6490d36026c01f80430dea0aac4d3821f071a26dc1308997074a0b7c151835120e50aae37a869b0cd2026c020803f008601141d3821926561d9c99896e10d6a0b6416d88bf11be265c84792b92f8a0de44fe890b136e0d3c1dd83bd0e360aac0bd94430f551b06020818d0772380c17c8ebc8d37006c04d85ab12fd14d602180452d2512f632a803f00860114b37846c875f006c03d803f008601fc32a821f05aa09821b0c3a70f7d026e04d9236826757344e4409b8dda1b8c04d8041008a42dc26f83610a1612f4467813320e20eba25ec6d12f9d0ebe4f6912f13bd04ce467907111aa220c04d876300fa01ec03f80810dea5c34a0683ae8137026c099836113d504ce04d87b70dfa42dc34d89da813717d404d85350f6e006c25e8969129e25d40d9801b129e1d3401f8043026623d225ec535121e026c49682150cd21edc3a4807d00f601fc040923f2272235c8fb84bd016210fc84288f8897b48fc46b88030f6e08543348749227210ac31e823d036642dc4c3409b8a6a17d404d874d0979026e17297c5069e1bc40208045013626bc36c923f11aa220c90784e3136a142c37a871c81370b94be2834f0de21edc00d803f0d82253c4ba88f50fe21b6491f80b111aa220c907897d24ea1c6c4bb809b0e224ac2360c2e52f8a0d3c3db86c112b223fc46580b10d5e4efa360c3a50cd20b94be2834f0f6e18f436c8ba917ba4a6415386fd12b650944ab45358082010c3d486f10a6a0e3485645358f52011495c87b70c7a006c29a896b1342267433483a50db24a6437a920f134914d602292b90f6e18f400d8535135e441c4b64535808a4ae437887b70c7a006c91686b30f7e25d447a87f10db24a445d485370d8205b44bb92cd05b21c4429a47a98f6e18f43e487f70f624c3c3d887f70cd21f243db863d0e9e4a6446786f50dfa1bec3d4899f13da27a4175857f25f91ea683887a912791ec636c86db0f611fde3e487b70c7a006c4b486db0bea25d491f9143119e25dc83890b30afe1fc488f866712e24fdc8a6896a8fe3006c02080450dea) (q (ReplayFast.packedGroup 6 0x4fea447c6492e212226324972086f712ac1bd48798db6487a43bc6212bd11ede36a87b680170514005486181fe550a066c4010199181e1d4860690a307acaac483b81ca5dd2191c6f106452086378935090331bc4a1348118de249fa0dac2db0369203e0f994d2900f1b5444747fd8c365bc23fbc6d710311fc631a93f08f935a5cb4747bf8dea57da3dbc6f52bf11ec60a593228f5700f4a8247a98032109c10791c2824f0c5cadb403583f22e12005c10f024d001e222800b0f5a02d4003801100691e6e37894d68f0b0934ad443e9828a043c27783e915051d9e7b883b51fdd1d563cb908f05b64dbc30583748e7f1bf4aec46c18dbe0e3c3af469d871e422234dc01902ea188421a96c48cf743bc0ee464dae1a49049dd46418a360fba2fec537233d17d61c789fa8be705540a9871c8b6310841ed85fc8b5712ec8d1849d2b824de224cc2e325f9125624c84950c550c8637883208b530064a984363806e0d8a262c0e709890fa63dd885101a200441f4459f878a10041e84599806e03c43cf4535834652fc2e381d6899700dc0728792897b422c1fd841909b912ce38291f8895f0b94a12447f810e02142ff446d8df219741f385c90b4e218423e4441a7124de423382610b2e56aa1f7c6e309c10f06204841120690ebe01c80371b71065e5808b070cba2bf421584ab0c660ebc58687490a824d6c8978b0511c6218c44584410e06065c33c8abf07de3edcb7a83c1160511065838afd0c6612ac32e8b0d225e238c445885d08562c243c696791606192c37396a913f611041c88aa7016228aa220cb0715fa18cc255865d161a44bc471888b0d0a170c215935b160a4db41f743af960e18cc220888b0efe1e045858b092cf22c0cb3683ae88832c1c31988d70efe1e045858b090da61d5429b8a2a87df2afc57482190e962c1c57e8633095610ac32e8b0d0762150489783a711c6226c6bd855d1af90f0631984ab08561b8432e8781161a1d242a0935b225e2c1447188df0e06065c42e886311161e5c30b862322be3edcb5482a30552226c0578aa70d62098c1c897cf16150ebe55f8b070c621d3432e87150f1a15249e28afd0956457c34282a90b861724553898d160a2b549c0839f2b1e0eac57441978cba222c43184ab032d0dee215865d08f90d7685b8afe85a315ac141c1092b0d08f613982711f69079e72f8e5904de39aa099c7050dc6225206ec635042a0aa411c40bd842e0b6c0d986dd0c76235c46a88cf23ee200c40b90b3210a08e4bd1823d243e0c041bd840d03f205fc0a780bc81373b3c0c28e1e810302047bb83b31ec502061dc8ff680ff1c1c98a407da1f6067203dc14b02710116112829880870d1c14183488083006402991e4807f17b43514035807a11142049282803316a400c401da6d20eea00dc70d245500662d58943003a170c00c8043008a00fc0998019007e00d44e789a9003625bc156801d00f601fc16a809b008601142e997b30f02274201fc01d0b86006c03d807f006a0b5404d8043008a14d4020803f12ba253c4a88959055a174cbd9878112c100fe00e85c30a6a006c03d807f006a0b5404d8043008a00fc4bd896d12ea5e942e997b30f0225f201fc01d0b8614d448b803f2b4a24b201fc041003a170c29a801b00f601fc01a82d5122e16ac02189b113ea5e941ce9568803b00d400c89170086007401f89cf136201044ae9219212e27d201fc01d0032245c2d5865f007e26dc4d486db0c6201044a882a9118100fe00e8019122e16ac021803f13a601044b19219212e27f2020c01b00f601fc01a82d50b560ebc168403faf2a4dc200ec01b006a006403e89170b5625fc4bd897112de25b436d865d1ee6253c1d783990979006603e80191356007403e801b003225c401a89db0cbe16ac4f0863d0136245c021804526e20ab446b888b0d0e170c3c089df2c1657344ec401d806a006c03d803f008a01fc00e804105aa17ca020c07d003200d44ed801b008225c200ec07d003200d44ed801b12e20074020c2ad1355007603d8035003601fc16a807d006a01ec040843b09a23f7200cc01b12260d742d589430c66245c3a386db0e9e12ac319866b085601ec040803500fa10ec268809b0032006c06e8917003a01fc46b88cf10c6222c34486850b86010423f8c6f07be5c0cb69826b03ce395a020c4ab0c660104021827304da09c4b818d171af6324c67e832b05f2351a1afc6db2e2901f603e809b813626f401a8a170b56287c00d8981122e4dc446b888b2a66170c021804506be5734500435f8136006c4c085ab143e4dc446b888b2a66010402285d323ea286a03ec91b06ba01f4156801b12250d7601a893880fb00d403e89b106ba0d7c48b807d003625b4318839f2b1e0eac4ce435f8e1a538a1aec5b100fb16ac4a1807d0e021e04871407d922e006c01a867b00fa2d2c4bd835123fe268c2a7914680fb245c36d801b26e2235446c88830f3201f44be83512d2a0eec4bb839f2ce101f648b937111b21e6446790b311ae222c318807f00fa0dc400d807b006a0b542388041007e0114a9996cd29c210441ae8eb71f72381c1e08185088a05348f8435d922e0d444d2870d0756538a168c3992cd500d601a809b13321c3401a809b2456266201ac0350136252201ac91b008601141af8035244e01fc03e837105a2) (ReplayFast.packedGroup 6 0x1fa61db83b91fe902ee22580ba875f1fa41d745dd89de20fa2e6c5cd0b961e822eaca1f0baa1fa47c28f5f03fa28822eac3af1d4d0b4e1698b3d0b922ce21e0c4030781172e2ea85dd0b96306a169c5d305a52e1636384e4970750f4a28832496ff1a040cb82ad158612ac5604b7d93ee4adcad04b5b96b63faa50dc04b14352de65948b23164e2b645078b2096e724dc494893f124a224c4984b6f8cba591a506c0f314192da603b89169407280c5064a15829a28525b2c3cd008e095c12d82490b364f343154a798ede4d82501c0f7140528061078a00817710342c38a7901752d6e1dc8fc4953359f47e54a8587960fd2265c4cb23964cda510cf79093e3bda50dc04f009a3bf24efc0550402023a1d7c9df1d520ebc7208e891b723a7c50d8eac93bf03ac07a8e408fd3129c50f89df2ace1f1c3d78a8514423d846f687e91c9d2a167c68e530fd237ea4efc4a7143e277c7234a7994f21eb2541d2e31e4d29e642283d294ef10249bf4a4f829e05340a28ef2949b10241e845d78f8e1ebca9b45cd8bbe175c2e68c1a933701444cd4a4981c6287c028808e944310440fe849e943f287c51080f101d636c2510cdf501ca394250fc0ed01ea039c6d94a1d9f760ed47e7473d8e0e1cf24efc0490072374c77d8ef91de655740a789de94371fa4208804b029207f48ec4a199f7e0ed47e94a17828e259250ac153028e3a2a506d3171c9a397203ec14d00fa04b24f9c41d13e5065e0cb8afe94172c242e98b02918318c436988c093e704144f945e788420f2414d85e707ed282691f86d923cd281e1568b5a92f31bc44bc90c90bfd28161548b8a940703a47284a018bfe5a8404749ff88be53d24fec4032095105602b8415011d27966eb89e51e1527e676f90572a2a3c2205dc233017527de94984e491f7012c47d49f59c86024c6e749f3aa1e5582396c72d028124e6089893893e3053c9ca812c93bf277c3d649ef914e4bd4ab349ed807a4a0a4f5c7cd181127a620483c526fd279e23b94f1273e03324f1cfb103da3f024f0d3770b3d277e0fe96ac93bb07d4a62881d103e1f343f3949b026d276ea5a835893b328e40588ab487c71b4c1a883e329bd132691484c8801f09c4007429f82960a7a1f4c47b07d1275e4eb89d91c76110c71349d9888a112481e49d7a07638c4225905893ab398423b8fda93a73a1423c84751cf127460fa81f91f39001e204800691f323e47e646ff9f1e06047574375842e18fc37f8374939f18cc445885d089e497c34249c98de215fc3889354938f059c08485a89387086c2be864f0c55270637896ea937b18fcbed49b78c5246621f4c0e507d10b5e103824b05ad0006221840901e212c44358869108a4714000950a936b009c06c49b1829e0be48cb49af81f6530c24b9620935b117c082841d02c25524ae7944d011e00ac0e19466935705548e449a981fe01440b585a88867069414380550842165c875824108664f324d3c0f5089222fc0c487db0fba1f348e2950929011cfe16d86db0e7d269637892b493474d6c3418942934305f40bc8ee4933f462c885499d8dbe148c26e499b81fa023a4ccc59727c9265e4cb8e371b9a06046f24997932e3d140c58e98932f05fc0c18ee49327014c02a834293230154102808e806b054c01a498f8cbe197432c8b9293173c9c79f86831e950a3e147921b0c5526262638572930f1bd4bc249859f463fa417c8ec6930710dc21c803283930b9c0e4473d8de20d9c39e498184320e9c1bc497f85b60dd200cc437003125f617183670641181e2e292da887b1b5443f88830b161c6c0d6834f28090a8632d8217055e0e8c9b28963265a22a421e40a38cf208941d481e525d2181cb1180a3054125ee10b932892f3082c108832092ef102c1e849758746447c848926e88c3027c23049738096570c202926292e303eca5d496f8c66222c21e889a92db03c4a9b496b822605ba34dc22525d20ea419f869a91eb1bec37e88f5165d25a609184e08fa3193cadc40b985c65012007c1ed0fa21ee4067800d001e02e24b3c9092501259607291cd1075258e10b865b055e5bbcb0e49618432197c156863104f620bc46b975312bf1ad4be745ef83be17bcb6f495d855258fa1ebc3d7026200ca4adcf6702fa405a4acce291c0a169471c49578e0a1474bbe458f807600f431b858e92ab0db48764953813a05da4a8c41d09a11d461d1911f11be423c3cb87510d6a2dfa380c7012455253e3259174929310ac31984ab08a1250e4629133225d24f6327821f071a594c0e290992951163e36c858e9273052447394b5118524d60a581511d19006600c96b0925b0064aa9492780324132491c0192f11246e00c963a922f006499c4913803257fa261c0190985243e00c91d4921b00648dd490b8032566a484c019234d241e00c90ba920b006473f49038032490a480c019226d10ce00c843291ff006486c48fd80324332019c0190065023e00c808e91f7052c4cd48f99c3e08cc7d348f787020e6247ac5450a5e146429686250e26429c1cb9169279604f4ac248ed8b5a44ccb9348eba63a5f3a474c01908464672473c149026d234e0a584ed08ee2fea465c479096241f4a96427d874209f20dac03b036922fe0768b6e915f1d1c89c44858a8a121244fc03b2f81225631796788463182c11848938daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c02186810ac6159c3bf812b073a0fa42178773025e54e488483270bf208249b083af017504be02185590d020c6c2ac812f29d214ba097c55920ce159c021877f073a0fa42ac842f08ce1dd451086810a46158c28582e1032e04bc1c28a0516ba2d5c34183e2832f1a040cb4467873a424a1c2c3851f8e3f247048fc31dfe13bc4d342e1825627dca9586ed005600c41e5865705c110be2ac9418875f28bc2558a2c870b3db47b58def1ece177477a437d8c32189423241c9839243a218dd067059d07260e4831a85f709e47d642e785c643a2160c90b21d10afe1db8ff284bb22c474b817b1b9508f60c4817d1bc1083e0ee830b06090706107899a835737d40c58f80808715540214191847a079a0c7cdc903123b6a021c523008504be5ad8f68818306140c38e288153435c1c3839880871564021409f8486095431540438d02010c26c84d7013e15f43279451286a168421385ff0e1202fa04fc6810a420e1404f82fb00861364054933304ba030438680be818318643138262817f059487b935303b902a634085f70ace158c04f804302ca0bec3b1850b031e150c1698b730152241405f87730cf502fe3b185670ac6010c0b286810bee0bec26c809f0a42063c2a182d3203e135c0c8850b16e60fecbef89050b9a2e04060808f025e02fc601819706fa2a644b3871f131e2dfc60a412f83d20b4c06281bd087618849b3877d035a0704379812f16d62c0a060c1ab0182160a0c8c2d30d0217dc12e8467075e06b40cb8a2d146a28cc51c8a991da9063e86b811705820274390821f21ea1dcc293409f8086059426c809f21de432204fc5b52666142c05487630ace158c021816524221a0429095d305f616d408189df0b96150c12a83fb0efe0a8c28582d31ae62dcc0478909057e263c2e68b81031e027c05f87751806065c34388ad11061c7c1da900c831f05942b184d709b203140de842f06861dcc87b81dd026a0b9c019412f96f206440c787ab025d17364ad8f3a8b97040ca9145b58d021484ae9856705f6142c1d780a88a4f05dc296862527f10f060108176875f0b4c7b78e1d03124092021c0430a5d06f6ab680c4815328d45198a31145e224c51c40438a42149409582fb0152027402186ed13ee0ebc38496a12da617a49ae808f172603040de43af8c9e1bb404e852102561a04b0f83db289a06f4aed8b9280870bec05494e9008604ac2969151140e4d9c9a086c30d8e1bc48f581aba7b21542021c0a90a42149409582fb0d02040caea824304aa277c50093410b6a0ebca748463170a149c19181ab22ee010a1d7c103268202742b186210ede19f4ab6911326c20f545b440a985f602a4160c52d0c364b12054c5210a4a04ac17d868105821c24b508675070a1bb4327935d01522e4c49181bc870b4a34afe83f48583159c17d83e90a42158c292812b045a1a0486183c1131a1bb4327917f0b3645dc0de82071336292488694e9048202a441f83af032a1f6c3ee91cb238a1f0c1c282c113f22794ab38eeb13ea53cc72142c182ee544416085cd14710e161c297bb12010ebe1f483af1ed10fa62e583e88b9b17245798a4b14da5b3c52c45cbacba061c0c48dc087d337bcb2b8ea0878345442b185670a4214944e082071492266c1fd868121861dfc09582fb045a0fa43f4910d29d209049e683c1140e1bc48bb883f0baa06544fc87dd238a1f0c4f295671b823b9c9ed8ed687d3148429282071492266c34090c32bfa281c1ee86f10b960f045c194e922ee286c41f83e913662e8a1f4cdf9143e1734435965d07d214dc258950d08f239924e0c2fb2cde14b24d9cbad204925e62e985c917f90bee2ac82fa8fd31a043f4483f942a20fa3f4c9b3151d0fee20c83fa8a870b4c78c8f851ca6150c7c8430582ca49b217dc52f060a506432982fb2eda1ba43ba877301525a42390c13112a5160e34085f705a60df60cb87e914310c16182837d087f2a2c9ec437d8a4a435c29743058a421a04095872104b60df421f830512f20c14378812b0a42160c53c8b64887f158c1cc85510e1a451cb2782eb0c424d049b0846486fb1c8412b832113821c8412b824904b604ac2908681073210fc3848675270218ac1be887726c208145be86ed0c0110fe34085f70dda44f421f49c18e42095c19085210e4204ac1cc89c109aa2d943b790a296cb09242318b648b6b59d4b698a850b6927061cc964f0a4e2e1409589c12f1d2e861dc83b71fe11c8609585210d022e84390953926ea57d4182870926c24ae2390cba10a4a1c845d386f1131a281a5d3c39906e2087c8a38209174d1c865d0812b0a4a4f648bb471f8e3e1abc3904bad830e06246e7432185c60c825d3c61704c12e8609593d91742593c1cc4ba182562e845c28527174e270647b89c106412e9e5d085272f1d2e8e7be8f8d1bf63e447298ead1f0a110c0c597e2974304ac5d083830e1a4d825d0c12b27b20e625b5c62f0daa500ca064a07a2a257f4ba04a05940e0abc5024a07940e2daa5c9c6ed2f9600ca5c5c6ed27212d5e15782ad16ad2dc630d969e87d33b2480a901f1e0640747338e19080e0fa205dce19203e3e94808901b1f8a03bc05d4a4f85f227c2510c6310c6a2dc250fcc21184e30722eec4490bb9172e01c803d006e37121e0c5cb0782411c2009038907f293c74481491d3d) (ReplayFast.packedGroup 6 0x27061d389c12ea5309697c80c909e1079e31781e681971b741a88a1a81930324bb280ca98433084612818902fa3772612cf2302f6382a610cf0f1eaa060c6f54c1bac96306c0c4817d1bbd306e60d8f10983b3b040c38f5c9837060c6f64c1583560e046e142b9874a5b8488291fc843b0b7c10e88df05722aba609c03107f1304632e85c92d4511ae263864708d5303e16186732eb123b633383e711da09c4241429d8cf20a72606c5ff28661c825efc6350552085411d46df8c8a2f7a193c6df064d300e3748787064d30069f08689015e10a48874bfd84320e9c9964bf39c4640bc0c58ed297d74bac483425d84320e8412e4be983a24c925eec561201205f47b24bdbaed644649774bd18dea5b8237fc3a70dfd21b643697ce8b4f233c838918911ae222c44b86fb0b4e11d4ba346bda1660e8435e969a8bb30e8c445880904320ab4b66973908e6560a17bc8830dae18bc2e982f70bb125861d0896083331b5c0cc4bc58dda42aa5e1c96905fd2f06bc193d72255226e37484dc8d631ac444d47b581d61ed25dfd0231e0a13ac8144bbd89565dea193c2ab064d2ed637e923f0c6e235c46a940f112e220c5da45ed8cda1c442f695ab082e55aa5dac5c7176a5ea25ddc2ad118317244604bb98c621b4c32d97cf281e235c46a8897110617244528bb589d21c62370c7030dc24f7a5d9c0c11efd2ec67c08f3d02f638aa5d7c673058658223b5c3912fbd0dde1d183770ed51ae635c96e72d6d1bfe37f9726951f387c547902693035dcc081940b26811bfe84889808caf195c81344cba2a21bfa024c04909952eb630d86210d452e9e30d8621086259225d1c1ef03f23eba5d0c1a7104108fe20d823f13212e4e14d81c308292e1610481c69387270c10d943e9707025404b8db491ff23fca804b818c3618843534b7f89be107495f4b7d884226425b9c8610056553a5b5c7310e521b3a245c48b1f992da6087974296cb045c1e04b5b8ba6204254ccdef03063c4a547c1891ee1206e180881b0e9d29e6960934094cb1b6c16d915c839309340e44a4ba14a0282524c1310a851cae32896be8e471cac39186ce944304149a048778e0621da4acc407208524ce01b89591265287e4f587da943b1b5c50dc6f527661c6a50cc6d50e35285677c8f7f09da3e22506c3a315e925ee318865b12f5282636d86c6940f1b8c26e4a058cc20dd631f897a86df423c3cb837486db0dbc1b6473ba7561cea4aac95524e1280e9a6978094031b64a074699946628e42e38a348d231a4434c4815902a49ba4fcc61b0c421aa215fc7c9057e3d82132c61f0c32099435149f78dea0e8c16d973320ed27d60b591768d331a6431542bf8f920afc7de49e593ca3d540778df693cb03cc0768e0a93a71984bd349c1a33655ea4d9c05100ae1272165c2c5058e023a164c2c90596023a4d3c3a3074a2af24d0c3a12ea50db61b6808e817b235c05e97d0933718bc9fa498f8cb619645a4426f9cda09bc1398e5a931742a441d4983878a10041f64979aeaa2d424b5c7db0fba1f348e29509027123ae718818b1dc1001e07880068d8f196c475420f8d8e083a4b3c6371411257631a895c854318cc150495b83d64c2a237c14508dd149e08f8526924f1ce4a9c491b83d656ea13dc65f04f5206637392c28007052c001464f8dee206229ac1f10a691106327844086c703b41b1470f8e1e246a491ced91e7205fc714458384e603a406a9101056d020604085831fa9242604b896a920b14bc458d0b72af1175e07885d68d9b0c5c5b8420f8d9a083a0f3d2c90b15030606081e691271c4483f471f92f21c7a41fd121224a1b222f4c29b0bd2422a341c6831e791eae708844908963fe23bec6170c3a0a623bac14d0251070e0e18b8a8ee71dcc3ba8f1703023aaa3bac9a1030e3a623b9cf451dca05e47c54197a036065c7b446839e461a0c7a341c9840e07222a1c9830a65079e6e381891db106ae0f385430356376c0c58e8e8357060c0c08db8831f063c0d58ea6831f063c0c281871c551dbe9d88688839f18bc31a8aae839307240e747219bfa3e3c71d817b1e911c7e5da8c008dff4d0429743c18782249a2e5c5cb208919f64e98e7d1d09195e76781871ee1189e07580f71cc117feb5996d68087010c2fcc5490a5a18848b345dd81de03c47ee409b81363dc22eac2ab0dd20e622e6c02f07b90aae15583988b9711ec73d45b594ca12ac53345a19e923ba40bf8e3a85e30bc40194527813a0e0c0bb44f18a4e13c4774817d1d3510fe21f8fe68b073d641da8fc08a8722c40f3817d031236da293c4f102f2061c7a444f18dfe3c6a233c17f1c3d098e32a8262887f3ebc2d28fda885f2834501400f81d2003a193c6df0ebd0a2614490a086130c244c5817d064d0f8e11e8f6a875f0ebc6f381891e8d0ebe0bd817d1c710e1626c820e864f41647f1868320c50bee128964482df45bc0b7425d855a560a0f3c25d09e106460c881e705f63f4218dcedb1c5605fc79e43099f2a3d62182c309252d010e2aa804285c3288cb1c8a34801f0524007412f9ea62e8450e40bba12e04bc1d640438256156402180bb2c2e14ba114c2e5045102ee05d8559087d08f611e8e1b02f63cb20cbc1891c3102ee05d84d902ca435c297816521ae1dc48c18304825f50f443b40bb817604ae2ac91508177)) (q (ReplayFast.packedGroup 6 0x224e4fb86d706a22bb462c83a50d362b0a097c6e9031e260463b85272c2e4d04367828d2eda15444f1812e8ee714b430d8cbf0a5d1d8685b8b268bf7148c09585670ab245ec2fd86e909ae37e43b98c370ec2149cb0b93412bfa1b3c12b8085112629e22fdc52f0a5a17ec30d8cbfa866045c4d283c098874c145894bb98c4e03c4a478e0e973f05840ad8c42972b2e544648b9d0ba62e7a5ccc6f717712e565cc8b95172d32f60a5810f26ad32eea22849d0cee5e32347c4cf099a1a3a5fbc64917ed32e607689aa996f2ebc646921b23492f9e3198b8d17ce2f645e382190b9256044549684996b170cb424beba0e62652282d6411c1104f625f84cd0e26140428283f7027a2faa481d103052b0a54147468f92061d0a023c0470d1d118602384609877011c61d4c2d808e30b2617c047185d32ce023926c8cf7011c33d4cb1808e4df2391c0470e45027e023809e8d23011c3484caf808e45121b5c04706d532b60239430870b011c1c240bf808e02fa396c0470e590a3e023828e8867011c2194463808e118a655c0472739125602384949953011c9594241808e0902652c0472699077602381dc872f011c1cb4ca3808e5f92650c0472a39327e02392fc993b011caca4c9b808e5f3264cc0472b25325e023915a9173011c45c4c95808e434a649c047274132460239682991f011c8684c8d808e57b2645c0472245321e02395c4990b011cacc4c83808e4fe2243c047090d0a0602382809903011ca834c7f808e4d72197c047065d31f602392e0823b011c08e4c7b808e428a63bc047274531d602392d298e3011c9ec4c63808e436a18cc0470631237602388dc9817011c9104bfd808e43da5fcc04721f913ee02384fa97ef011c86f462b808e18aa367c0470d9d2fd6318974697d717bc4874be99692028c5684bbd814628925dad2ef27862d2a45dc8cf20e2235c44b93d1228222ec1cf8be896d7187431186a2953f0b8cb094a958ce65d2a2c0c6d31769126602384988a0f16045a74133808e152c382924902664d342f38506951728c453fd12f145d284eb618eb29407028c57643558dee0d542e8871a93bb03c45fd49c185c60d22469c6f711a526c6023922292e7011c0b1928916d523eeb428a2e91a71964b8748cb966644bc593486794f62a745438a81177a2a5238fc04714051aa68978b008d4f2b14bc58b008c4b250c51a461f963212ac59346198dea5e722d2c6f50dfa2cca2c0cb1d09562caa2bfca2b074628a219bc047066d15f60239412896f011c96744a38cb6199c53f449b8cd22ff223ac66913810ae633482b8885b051c4ee4265889209921bec69f17d502ee90380ba86cb052c4b9426581e2232a090c0eb11a5035620288fa8003062c000408d83ea26c2023c0d5011a011c1e6837d0aca048206ac365011a011c30f86190242159c2b282650d4631dc06a4365824202342b38daa84cb31c42bf857d0bee02342b38565084e0992046c08d085a189460f812081ab31c4251970a811b0234090855715150236090857f0b0212dc1b280d5008e0f341be812118e2187c312857d0c3215fc0468ced19ca338c22184a30d46156424d8ceb08ea2fdc5fa85c717f1128e638857f0afa1c7c5ff88c9180d0236312852d011a0d9406a80470242156463b861f0c321a8c02383cd24160df4638857d0afe36bc6ce871f18e2011c2be857f088631e45ff8c0710d6232442284a31b250d960908c710c3e18942be86190afe0d942fb8c1f0d510356090857f0b0233a40468c7b18fa15c406a84b78a325e3206acda70c4a36a40238d990812187c30c8d8f09360f1423a8c0b0d021a9c25b8c6310ce16948e58d1d14262a7c13480d518e9302e6cc84751b52302c638851900861e32605c047078a31c42be8b4b18c6171c6054c7d8ab236aa63dc0471b321024638803d0afa15fc1b284271a66540cbe98d4d040a3474026803498f3110c25c420d841a4c5263bc4431b3931ce1d28a2a98e3148c0904c6fa5d20e623b0cc370ec131b612693fe8d2f4bd4237468f8d1e1a5a635c17b1c0930a67198c291e812e8e82c8f87031238c24f1c3b1067a5c92365cba313c5083e365820e98d31bd497d4c6388060fac95084b6988b50ec63140e181c25d9406f4bb3988a3e220e3c029038d03065d980c11d4a062c6f94c65a57e108426f49fd8822103c4fe4c638dd244449454c6183f207cc7cf4c5f810a0224a3e4c5d822e254a4ecc9d91631316e87083f69387270ca1e4c598dea4f9c38e4c57a972179c2594c5583ea07f47d54c53a7fa5c22628d0011d8a062c70b4c4d989a409a627c21f2555313670f818b1d9d312e7978ecf0302409a624c1ef02921cd2623cebd1eb2061c7f14c4582f638ca064d43b019127d639b89f482d705acb2a431d8b660c72621cc3109c111860828460861f03cc1874c3f8e2e54ba61ec157029e3b2a5d3c625174d30ee124825b0c5530c636185049533386c6188f2c87c73b0c1f18183030236fa1f1cddf03163a4a001c04b000508f61f1823d153130e67ba817b1c4130de32986512c2d172e2e5847508f239da28ac7170a2908fe11f85b308fd30d67f68f5b030e3afa5cac5c90ba62e52619c40f0f4530c60bf8ecc985f05849364c2d82c2541a615c6732c5130a60bf8ee2932701dc03a83711325309e10b874b2d0d) (q (ReplayFast.packedGroup 6 0x13e62af8fe50aca3f7c2758fe305063af4a5b8f2709f2383c0c58cbc89f3117cb84416f82de561c75e416f89d62da2040cf5902de16a42ab80811fbe3f6429384f8810305bc7ac83470aae3f7c20580811cc2039c00594c91e4d02060b785571fbe3d64ad9848f1e4e020407c8e0f09ce13b47248fdb2b8e105c33c84932a4a31d4a73416f9eb215bc2b8800b02dd16a67ac83931eb20d1c7ee80f5299105be79381131eb20d1c7f185a91c1e22fc04a816e8b53155ca168f59068e3c9ca648f5901ce549473040b58bba060c04a8449266a02d2293c54b09ce157c7ac83470a4e01a43988f012a2e0e4a293c55f1eb216a42938e0e8b53157c7ac83471971149e1a393330a4d13e60058f2709163f6c20284ed01f10e4e0058f2681033f8c0aa834701da06543ee80811fb21f0c3ed87cd2b5e3af41c98f010226545ca6e84e71fb6122e244929287271cc490884e71355020620593da801702040058393068e289c378832f144e122ca7e8ebd09f253a45bd8f008917122c51544f98de2139c5f28f0109f20b8c367400b8b623c047ef8155072602041a3818d11e615bc2b995b31cc2039c0ca87dd0fc247143e1800b1d7a058ca7e889d1f3a4bc47f385a9020a383c47c8a108b630e4c0408347144e1bc465245279cc2039c4d5439385ea02041a383931e02149ca74892709ee0cc421f85bf1469149e04083931e02057486a8ebd029a00e40c68fdf2fba139c320833106e254647d781e91fce0134ba787390add0e4e04090d51d7a0d1c5db4081831a02041c982f50a4e496c1c085d4872702041cf816d068e0634293925b0702289c5148c71147a0e5c51886fd0726237c3b49121151614fcb9d8a368727423c3cb883d119a288c1c98a3a8a4f0d1c5154081868e06340408a2a868f3f8c0c68c4702fa06247e68f271c1e53f408b809d18ee39840738cab1122149c4a98081068e1ab4a1c86c316121d0c17a90d72866022404184dd16da16c40624743831a53f408b889101023f0456a831713a23f040a9818d01022d7a39cc0f501da039c7ee8e0f28da3982398c40b080a3f647ed83c926851a3e6508ebc8bb731dc73041c782ce3f040ad8f0102d23f7c0b08ebd011204042ed8fdd0abe3f942758697114e0be43e78f9d0f86071a2edc08902b605a40b08167028604047ef8ebd081e189c7e08f0106963e740e389eb0f81071e23782f51f9a431c12b81c68697043c1a582f92b45127e0a2810f093e04a40f487c70f9623f420a884710f63f9c7ec83d30bb6476a271c21111f909ee10a82a904f51156267946a826714743c581330e86138c0b384552c661aaa271c51d0f1615cc22ac51d0e0a1e2c0998b9b0d1d04ce4ab87050a3a02b43c586e308aa138c14d81330965138e37187050a3a25cc27140ad815a26044d087390e620d9c3838c2d09c12686383878b08a926063c58523131125364a68ba91261257e2918572815b1c1c05648d1820631b2350c4492aa90b5635082d48be7147402145b78b9217145e743578be60d5c1de40cd880611142db80cc8d2f1a5c45343458e260d1238fc5190dc61c7c6558c56914b4624452853f25090d8e1508362918f1b64be7468b8c6a0abc401888b0d15224e319968490cf17947fe943d2ac51ef64fd97df155d1a2632c88c086c7196c31a821712c60abc41e87f107761a241df81f50822054c1b1461193ee142c16d8611102e1b5c1a88bc28ee71b4c37a96dc8ec30b8c605475fa29e48fa30cd08f0f2e257c4d045b58e0a302a251cb6509c10f063de883a86bb0d74374812f0ebe0f041c7875b2876128c3298c371849128e1ae86e9025e1d7c1e0838f181a156c95343c186ba1ba4097875b0ca6186ca1d911122f61484291850b0a5a42dc8c880a12aee14fc2ad855707ba275c5d18b170a0e310c58c435da322148c51c87730a32148c1e086e9025e1d6c329861b0ebe50ec888917b0a42142c29690b70a66028429f8557094605b430c835d0eca0e3c47088df0afe55dc441908f07ba23444eb930514e90d7630c85b511c2220c83b8a230ec2295c1ae8a5a8ee7146429183c10dd204bc3ad8653287644448bd850b153a2a6c5238a7d152229cc1aec5d3055e50341ae88c70c1e507230cca6f14e24c14535412f8ab25ca409745b5ae1a28da25bc35118b10f0630c8a890df22a72097c12f0efe159c2ac85630dd245ec29285230a32142c8a8852f0a5a5d4485b877325c610a41e0976d071e585c25b86f3147a28ac5178a31225e150447088830b6a1d842558b4b20ee296a3b0ca5120ee29ea2dacedd1e0e41547c18e2d01da54521e0c6e9078231fc2da8a3d0de615fc251911f11c6238446f88971106423c468889310ce2a1c5309077107a1d82449ca8114be41dc41e889291a32d2c5319077107a296c1468a4490cf15fc379871110ce41dcb958af314b220f41468a428b6b29bc5398a690b6a299c388935b14d9224e529828d147d1d8652a828d14811a2e3f885fb835a20621aed40d0d16231a097c77f0ace15642b1917b0a4604ac1ae90b7161a1dcc29686212ea214bc283812e86bb04ac3bf85670ab2158c8bd85230a3217ec468835d0a8214bc29697510ee62c045888621095604ba1aec51922f617ec468835d0a461d8409585590a16196c29690b70c362c3c4498ad9051a269455582a115d9) (ReplayFast.packedGroup 6 0xd9c4e047438de215f239cc05700aa19b498843758cce0dd2398d37b09c2137c280872d8dda0a6a38fc56b0ade5da45bf42f1823e0bc40bb470f944a28cc51b8a392c1a28aa2e5c5cb1d011ab61dd914f20f108d6378890b0d9d00762a4910d2faa1e045a885492bfa14b42148439046a454485b87830d5a2eac5e98bcd17960d4431984ab20ce2e247ff96cd055a0072356c5492bfa14b42148439046a14bc0b6878320ce3ffc5728351102a49bc0d690b3106a0eec1518b5d07324d9a11ac54922a242dc3c08bed17de2f5c5e3874b17b226e48338917171a2f9c86482350dda2f82350c6332f0a4fccb4246978cde323a347c65d085612ac240468b8e3e1d12338c79b0d9d189e21a95fb0ce23274917460f905e238c98443038cb618d4157821726ca258c4548c008477140c618972f09b906ce55c86810476253c0d98b4084772d4c5a78ab903662d04157863515ce0d4436b823b24b2491c8bf8b371656170c37c865d27e908ee5a78a3d15722c740588ae70dae0d440d98b410c961b9c157863506ba41bc1ca8303035a446c2e186270476183c9fa86f919362cda313c6d706a220044028883116a5a544ae8be8860728f405886d706a20abc11b8801102e25a418141b3855e18d45738a3d0dba1fdc0d98b532b1a2c7405882371002267443f973c8bbb07e40fe868685c328cc51382e11455176e51c8351144d16fe65583428b530b3c000453b8e261b3a294c2150d15149e294872c89f31bd430844a3af861d3a24fc6e9092b128c29743f188c256aa1b1c69b192d089e32d83a306c64fb20f1c7132be20794835867903c6089c1f8870f122e04fc972443f81e652ca186c30d190d10960be951687271b0c26e435393c204a21a3c18b1d0507ae03a8073033d0766207938a837b13ac09d412d828e4c62005c41b063a16cc609400985ea1a5a000c00900023f7c0a8812d1d790006004800b1eb2054c7e080011e020534347400b8ab614bc00480011e0232ac75e81511fbe14640008f010eda002c7ac4009837a3d641c980091fbe07642ab972883b306f47ac80091fbe3f8c0008f011fba15c435084f31c1e0764238815f02824ccc017952b13a907660de8f59068e3f8c7ee89bf0fb6472c3508e0f01ea4c4c2ed41bd80123f7c28c80091fbe156c0008f0103631db4297412d800232ac780400980023c040048cab1d79039621289908013142c7f180011e02048c004815d01ca3d642b78573188e1ce439894b129b204440d840e58012142c072856b0212433a072c0011e0200247f180390abe32947ee840f01ca3c9c0c095af0222531c3e087c3037a139c3d28e0f065a507c01683311f5e01340969497137607ac7f388211f3904b67d780671772189c134877d2666553442881d9092a3e745d0843e81cb157c7ee80011e020024bee812d0a96127a004cfe30a16000478080e52b5e3c9c004876d06a6157c2a5812d1fba127eabc862686a715ac0848001199e3c02096c0011e021db4273815b02363f8c2af95650a963f74abc89d517f610ec2248526801303947e081230072142c0008f011eb215bc2b98c470eea1ce4398812d00120654aa381c78fbe0d4c43a40e58246142c3e187dd01ca3d642b78c470e720652072cfc101ca383c3e5887b2aa23f9c3e387eb00023c040ad8101038e127c212890d132207a41058faf1f3a013417c94bf295a4c0c2c28fd9045a117caeb449f838e00047808fc101ca383c3e5887b2aa23f9c3e380391fba103c28884e7283e31dc27f916d0d9627443cd834117f1071e7e080e51c1e00047808fe30f9621ec41987c10fae01a428884e70eda3c9c0c081111fc614e421d9525152e3982072c7cb10f655443e187dd10661f1c3f581bd038e01a407680e50a223d6473084e70abe2dcc7f284e91fb5071e7f384251fc6062c0008f01032a3d640ad8109121a26441058faf1f3a14e429d82f9297e112c4b341bd8f9621ec3e387af0a163f8c0008f011fba15cc207844902b614444b681b189ce2a0a0b7c0fb0a62036a05aca1f03290206b348cbb2a5500060008080802300ac1e581bc8003004475e81611fc60004793811302de3f7405a90c11c1d00460008f271fc606040a2811302de3f7409487c10f8e472c3d780111fbe15ac20791dd09ce13b47ed81b11fb2110c4b68e0f0202553431381c7093d06c6a5792931cc2189c2389312802305140008f270226060409487cb10661f043eb816f1fba05a42ad8fe5296e14e405a890909ce13bc21d84431c1e39847ed92f31fb2040420a85e9172500060b78fdd002239847f180011d7a051408786ac800342dc7f180111cc200047ec816f1fba135c7ef856b3016383c22481211fb61514949401182de3f7407d8c772af2383c23895870bba3af40a2810f00223f6c2018fe30892062c25896bb02510046abc8497120900062d48ebd021e05140b78fdd0e86004463b8e0f00023f8a008c16f1fba16a475e8145021e1d0c27c8409007a012c31384b12c4a21ac43481e90f8a211423783d3079e0bd40d880111f3a4e0c2df474388e255e47308fe30d5b16c42dfce0f038e43022d8c18b269255722d4c3cd02c216a47f2855b2b0916a60b78fdd09f2102429f89051cc2189c23c951e89f310ec222852682df157c08485651fca3f7c27c8fd9081605ba293d7091c1d)))) (q (q (ReplayFast.packedGroup 6 0x28b431e936f144d02ae05d8a3d077a28b431e80ab145215fc91f90790e9e28cc51c86af0d6a26342f896fd216e170c51b88a911f502ae85b8a2f0156272451a40ab817628f433392ad073e1bc417286cf0de6447c49e8a33071a193c05543bd877a48fc51943d7947216d451843bd817628f41de8a232546491c8bf925907ae28bc2e1862514610ef61ee80bb147a28ac10f893d144e1b6c9b8874f146e180c05684c7190a28e42ed83bd073e31cc51282c3234a4ccc22043bd817628f437a86db11de23c425b931f077a447c1dd815501e6238415188832daa1c6c51a85cf0ba2551a1eec0bb147a28ac514857f0d660f745119099144e1b6c9b7937105b628dc30280ad0dea28e21eec0bb147a28ac1ba9247145d02ae2be8a38804357f4297852d0d9e02ac01042f3a14a05d4179802087af1b643698a3322fa28e2168d3ed145502ee8c88a3b07ae288c31f82d10f061e045158a371472537c15786d311ae222cb288a350e1231c451385db0fee4f54519839f29c64e04517854d0aba457c05d8a2c87af0f5cb4c83d707ba26c451c43dd87ae087c8c88a3b144e1b6c515846b11aa220c46b91f706a20b443a384630d7e1aecbc285c30e1a0eacaef878329c628dcb4a83dd05ee28d412c8a332da61bb485392f688d7464451d90792f9e28b434b8a3688c7289c5158351232228ec36d83d705a2235c46a888b102e220c17e81ad08c61e0c51b4463a32228ecb4a8a3507ba54cc5de43dd8b86174c5c58a3287af28ac1eb966d14490f5e51482d1232228ec3c185490f0228dc2978a390c625e6a168c54905a2154c51842d185a24fa451b42d189ce010c0d7c1af0ade0b4427042f184322992010c02105e108d6010823483c700840f1413d804204f21c5c021138d0e060108a4886fb00841be437f80424a721b6c02112a90da6010873a86b700841b642cb80420b2a164c02105910d36010854285830084160433f80420f5a18fc02106b509be01088e883d70084a9f419780421ea20c8c021184500660108018831f00843fe408f8042244a03cc021098501de010890e80eb0084a7240738042241a02bc02122e10156010890080a700848764033804200ca028c021011d00963bc942b0ee2320a011d0b720ce2ca456180251646008c3c08b26804b419c561870d270219d41d58aff12c22bb2011c65f17762bfa010c021032201d4039819f0ada0d7402880570322008424e8925128e0e042e540218a7e014c01288f300ea01cc03b8079127624a42a4951b0042251c8b288df0f2e4f0c46385370f5d008602a8023004205dc03a8073033e06444008925004a24ec479807500460da4395891f0956063c0cb838f0269015603a807300ee01e402a85492a3501560c880551002249202ac0531252009449d853f03d624fcb8688e3112e222cb958937004a24ec02b80550a664294310891f0b7a18cc65a41eb80a611c449480251276015429990a5085221dc48f94a3126d014e02b80530a321514281419180ea01cc0cf819103d6008c010837f02ee55f413788150f0e264a137c31f032306442a481910a8a0cfc48a855d03d60154028826f06990cfe0f5805500a20a5c15181910a9215141a6419183d60094039805700a201e40c88915067e118c25293fd09a106460398079004a0e2c4a3838107ba07ac02a805127fa0644151834c870323cc29b87d6869b01d403b807300f2546c49486fd0702251c31884a70ede42dc1a6446380ea01dc039807907ba546c49486fd0702251c31881eb094e015c02a8051067e0a5c25282a3069a1dba1eec9470702129c1ee96a1126e19643188781127e1724a0b94de87bb07ac3bd4381804a24ea0f5c1eb06fe23cc03a8023004205dc1c083dd0aba155c54795492b090f76012807300f245441c5d0b709a10dfe012807300f2429429884d086d301d4039807700f25db41b4431f804a01cc03c855d0a8e50ec26840c18a6e172a012c1eb004a14b4012837f063e10c4060437f80ae0144919431f87160dfc43a8925063e00943c590b887170dfc1a68509004b0144afd8545004a0e2c3c580570fc624944949049126d0e2e29f837f10ea249418fcbdb127d009602895fb124a15144948023063e00840bb80730a560094060846b189e5ed4231866d06fe24dc49f93c51262171c4a140c191e621d429b891e804b23cc43a8537004600842a280512bf601d40398057004a01e43f180ad018a273458889c507ce148c37180c109ba04d49e483dc86ff006c03a807300ee01e4a8d431f863e0bac264837f07160e7c0288055240a1ce400d887511e601d4039807700f2546c49b8915127e24744a68c690a6e4f1448f437f9042132418f82eb0e72006c43a807500e6015c028807700f2087c1bf91d32a3624dc49f89110e26198431f93dd0a7e48cc1a64821863e0bac47980730712313c11e44c993620c7e43a874d0992224418f44c989920c7e39c801b10ea01d4039807700f2546c49b8919127e1984453891510420c7cb7f8910914f0d8431e86370f5f247c9e28930899323cc03a80230f5e04d426480ad289922463d7839890eb45ec4a3476f8cb61dba308c6e90c21211e1ed94509043086c161867324a120561ae856e9003151c4d947eba97e4cfc42847e1a6ca22a42ce47df8b8654ca3ebd151123d1ebe02a80530e0e) (ReplayFast.packedGroup 6 0x1efa1e3c3a3042e5b8a1d0c62f16b506d62a283dd2811026691f88cf21665a3446a888311ae47dc36c83a10c6e128c10c86650b8e0d5445789672c0a02641e381b488830ecc11c4017802e52420e9c1d30ff216621f9c38f05ca10f21f8c101219d0f76afe871e87b31a0415785a8835f1e040d743d7aeda0e9a1decb0907462bda1d3c6e928760d742709151214a157462e872a85a30dccb6382d08713269c16842fd86ba452a170c32b01710b468f68b0c807f19b4266803e8553196c3f04261828e471c09d4255881e104c82340bb8c46187407f88dc815702ec51e82e1147602ac467907104c228dc1548a2504aa28e4639899484ab078c17e8a3505c228ec05580bb147a098451b82a9144a1c4412a8a23137a28a417581dd042a235c40182d1144e25f451581ad0fe10b461708a3b017628f41308a370552289412a8a23137a28a417582fd146a1c44ad283dc85530b442e182a885a302ec51e82e1147602ac46b888b04c228dc12a8a230cb60b420f1c0bb147a098451b865b05c228ec12a8a230156235c44581e30b860b420f1c1e305fa28d41708a3b017628f41308a3704aa288c1548a250dca289c36d95a514661b841a78a2b18e64f52154c2fd0779078e1708a3b017628f41308a370156233c8388a392e1a14fc0f18a31213629fa0f1c0bb147a098451b82e1147602ac4679071147226541cf970d05fa28d432d8255144618fc46b888b0552078c51242a985fa28d429f82e11476098451b8255144602ac46b888b055225742e192df145e457c8a88a2c85fb02ec51e82e11476098451b80ab119e41c48a0839f0cb6095451188d7111628ac639857f055e167451290891182170c1ce8a39117643c439e851b0a4d09861708a3b0156233c83880bb147a0984512866905fa28d437d8c73223d0bf61308a2505c228ec05588cf20e202ec51e82fd0bd628e46398bd085fb02ec51e8261144a19a412a8a2305c228ec05588d710125b7c0e88a2b18e647f2130c261146a4db417e8261146a095451182e1147602ac467907111aa220c46b91f7017628f42e185eb0bca28e451986d30dea4b9c96d839f153e289a17ec261146a095451182e1147602ac46b91f7017628f485b8a2f0cce150451893fd145a4db42e185e5146615d496d965b144e12bc514426184aa0b8451d80ab119e41c405d8a3d0df6198488f857f21120e741308397097e2a2a130c2e104aa02ec51e8661147602ac46790710df6447c2bf9089073a19cc46b88970d360e5c24c8c97151628e43219483114909561708a3b0156233c83880bb147a098451a86fb0cc2095488f426184c2289417e8a3705c228ec05588d723ee07949b696bd0b8628ccb0288b9035a223a17ec261144a0b8451d80ab119e41c446b888b017628f4318865b04aa450488f8a350dfa41ac9b68a3107e6170c517868509565d145164255817628f412a857e84c3095451482e1147602ac46790b320e202ec51e8777074e289cb7086fd088109561c48255043e0f5c51b86492dee09841c682fd2d86289217ec2e11476289c36d81ad145602ac467907111aa205c05d8a3d18e60b7c5e886bb0dfa23d451c82fd146248f41a7851b0dc20c921ebc2eb071228ac1708a3b0156233c83880bb147a0f643628a2518e60b7c5e886fd07ad0f661c482551456087c1708a3b0156233c83888d51106235c44b91f7017628f451a88f522820b7c1cf8a25255a289c36d83d914660fc451c85db2d290fc617593ae87b3171489a960503a206b43be8260871328ac1708a3b0156233c83888d7111602ec51e82a3071228d437d866122820b7c1cf8a252bde0b0c1258a370c621a1c46085c30b8a28e43e88a3287132ef451582e1147602ac4679071017628f463982df17a21bf417583d684ab28ac10f82e1147602ac4679071017628f42318a2505be1bf41758a3107b20954128824d07124ff4a5443d9817628f41708a3b08c6289405588cf20e231cc5e88a3914560b7c47a821f07b211ac324866d0bd60fc2235c0bb147a0b8451d80ab119e41c451582df0dfa28c46398bd1147214fc46b888b146e18c4b6684a70a3a15b49fe97092811118e63b83d905c228ec05588cf20e2235c4458897017628f417580a30752422451a88f5234a094451b829725aa18c40e88a2f1516304489a871314720f769da8a3287b30b8451d80ab119e42cc83880bb147a0f6451497b914550f661708a3b017628f405588cf20e20f6451292d914550f661708a3b017628f405588cf20e2462423543bda6da28d2193c2ed06990b861ee8a23077a118c3c383d9129e28ac1938a37055e0b8400080a3059d118e1ee83bd08c628dc3c491111446289c51980bb147a28e437a8a2b2dda4ef451285c326da1a62231c0bb147a28e437a83bd144e1b5c1ee8a230cb618d42318a3313f628ac1ca96ed0bb60abc51293f50b9211ae0518a3488c70ef451383dd14461fdc51543dd8ca645d451c9159017628f437a83bd144e0e445158a290afe18421dec3bd051a288a1ded17b045a0ef45168a2b05c602ec51e8a37055e0a84514838f0bea0f7451c87870d810f7638a8a37017628f4519870f07ba4eda220c39714610ef65118a2b0ca21bc49f183bd146d0f761cf9086877b02ec51e89a514520c0c1508a2c81570ef40558a231e9e126451c43bd877a)) (q (ReplayFast.packedGroup 6 0x5484687895b19ed010602080651ac901060208d6d0ac235d2020c7d910e600a4653805909d61442016c1871ad100a602c806d1a1e00a40ae832d1aaa00b46ac806b191201040f481f103da35c46928057020e03f40818cdb18ce31040c2827912c901060358c89007200b46ac802902ba01b4687804d00be359402c857b0af215dc0eb87fb0f4a1fe442b808d041204fc69280411ac2103c9c5879f1882038c075841518ce3574999847107d5010620e810b008104fe014808d041215ec2bb806d1a1e075c3d287db00d6322401c802d1ab20cb46aa804d00be359402c95d11ac21074486804119b604141db8193188102362bd857700da343c0eb87f30fce00b46ac802902ba017c6b2857519ee246c116808d081e104c6b08d7100e6084469289f304663102046c57b0aee01b468781d70fe61f9c2ba8cf7123600a4194806b06461fec43e87f9191200e40168d5902ba013402c879f01c60c7c6b885e30bc21c5415896b91a4901ae0168d5900520cd41948c86805b00a41968d5502ba01b4687805f1aca15ec2bc85770aea102c0168c89022a04fc0f881ed1ae234941e8884910821fe442681db04f2319c0e0841b1aba0fb42738140805b017c6b2840b00520cb46aa815d00da343c02c857b0af215dc03588491082212c3fc884d0f96075c0ed81f103da09a413c8d711a4a319c0e080fd083649f46ae8cc107d64d142388e49188100a60368d0f00be35942bd85771a7a07bc0eb87f30fb200a40468d58805334f40368d0f03de15ec2bb81d70fe6017c6b287fb10fa046c6b8815919120b9c3f381a719ee56c401894f50b2e00b4014820b035226648528177193e322ca9e866d269d069e2bd857505f206e20acc05f1aca34f42bd857700da343c0f781d70ff621f408d8d71022a056409f8d59026a108405c830d0416165c3839540827f15ec2bb806d1a1e075c3f987d900be3594046c5790aea25da036c05f1aca15e42ba833106720d0469e806d190e356420583d11092210c08d8d710ce20cc40368159022a02e409a406d867635541988d3d06820ce402f8d6500b23224173808d103e22640368d59023635c410284212e7e33dc17c8a5d11860ed46928cdb02b6041c028411b8aee15d438b81fd0826178a036c05f06620ce41a082e7191234f46b285790aea102c1e8884910961fb43e5806c811b322469e85750f861f9c036c08d19ee0c9437686ce80d715e42ba83d080cb159c6ba405f80be32242bd857700d6336c03684d5194a0cdc6b48d3d05ce35540c3813f076a27c417c8cf700ca075c1898d0f2e7e35c2032c1870f4a1f6c032406d80d6336c02f8c890af615dc2ba8d5900da069c1988d0f1ad2061c08d81d70fe61f0c3ec87750b3e04349cb8d5c834f3564036806b19b6017c644857b0aee15d469e813f034e1bb46b4818706b2343c0eb87f30f861f64873859f1982357427b94e886b30cec1928d5519ee0ed452741a780be139209fc1ef03fa07d46878d7119ee0ce41a08670823707b469289f51ae901b602f806c80d7017c035806d8de23294173406b80be322402c857b0aea04fc6b881971a4a046c425806b1ab213540368ca5066e33dc6308d3d1aaa0be40dc88231185046e09f8d7100be32242ba87cb0fde0d64660811b1ab213540368ca519ee023469e411b82364e5c6ae876d09ce15e42bb806b0802213a09fc1a700be32241898d5900d6210442587cb06b22134660813f0ed90d6602c8111025206046b443138af615dc26a8ca51a7a07f40eb8d0f0672098e1a086ce834f017c64480590aea1fcc3fd87c30fce1f6442b806b1ab213546b48ca51a7a023467b806d1ae204fc3b68cc1022256b209fc5790aee139c27b8d5d080e0fb2036c41f032e56c44cc820b0062069c0f5826329e901ae2bc8575149a15946b0405f80d6017c66d857b0af215dc2ba806d1a1e075c3f987d909ae15946ac8a4d1ac101ae6508d3d02be07bc035405f80be512a036c3390682077202fc15f0af615dc02f87a503ae01ae68783410cf5017e65086f105ea34f402c881d06b20ed419b8d5480b3016466d814d02aa054c0a38c891aca34f46508ca680b301ac2bd85770aea01646b281510296055c6448ca71a7a0cc468781d70fe61f9ca2582f5062604fa02cc05f00b201ac2bd85790aee01b465381450292322469e85031a1e075c3f987e709a233040898791012e02546338c77188113462bd85752ed22274268450380da329c0a48d3d028a32240a183330cf5134617a813f837233da036c05f00b201ac2bd85790aee04fc633806d021a046c08a8cc11912025c0a787911a7a1fcc19884c983ae343a036c06d00d6050c2bd85790aee507c9cb90f309ce35741f688550ff2075c268413f80da01ac0a185790aee03ec09f941f272e43cc2738d5d07da21543fc84c909a3343c19883391a7a07740a78c88827f01b403581430af615e42bb802f004e04fc4da811501b609a46448471029e34f419883351a1e07543fd885707d6357420c84e311fd13262bd857703ad130e76381871ec90cfe37890ab037e0cfa25fc88310fe1bc4b9a44b78a46281a257c5c30e82302c1f78163060e32ca252cbfd24e106be2f98549035d128e2b5856f216a2f8a02ac52d00aa14ba24ec4850e160daa235c40f09d621c2231c18b2acd0f7636b83a306a2) (q (ReplayFast.packedGroup 6 0x31348ee405781ea03cc07390211f9a39a4a9294e70caa1164121848705023922014cfef03de07e40fe8fb31f9a00a4815404d809e13fca579018808311c423b95791cd100b61988fb280535cfc21982e9026243a200bc405081640641e49012801304343cd8207020e065c811840b00523b3c00b8fef02ce138c80c8333023a3c1427680090a2500a60cb9023020e1e6c1038161022a045ca9080731e0a3cbc9e7901920420a1427689e71cd1005e0cb9023069e102c013802f034a0a1c10382c1287a072c116824d0482161470f8017204200a4225902680530f4c42287ad2db6486c73440179c3e06940e58585287a08b462687b2801b175c9a24003805a35940208029194e0134644810f0006005c0068d59009615ec2bc807b0f9e1e4402b80912a92310202bc029194e013464487c308c635a2016c02d001a35646b48017009a32240148ca70aca155c66d8d6d09de54546ae80e70d6e1234633402d809a322400b8029194e159466d802d13dd01360068d5909ae35940208029194e35a40268c4100ae336c076818904c1015e0068d59009a310402b8cc10082005c20e80590af615dc2ba810902c25da402882f503d2017467b81b90fca1fbc3d2887b0a22104c6b88b7d12b6343a02ec1e90082000c0148ca7009601641058209040e35c469e8d2501de145202bc041000600a4653804b0af615e408980950f221f3c03d404d801a35646b480410006005c20e8029194e012c2bd85790aea117c5108cc10226013466d8161135a01d4aa492f919ee07a4048822d0f2901062738040809b109403480f88083005c0068d59005201046534003802e00346ac8029194e00e4030806300ba322426b8d650006139c020c4eb09da35b42458d5c802f01046448d690052329c087801719b6358407a94b2808301046b2800d09ae356200bc00d1ab201046b2841f1ac200a4653804b00b215ec2bc816900be33040898017188200dc04a878f0f82013463380fb00a2015c9a28c88809b00a465381130099015e2bc857b0052329c02f8cc10226005c6208037009602543c887f31ac203c40068d590082359420f8059010a07a43ce8057082235c200bc0411aca00346ac801709ae322200bc00d1ab201046b28d69083e07ac0808029194e017c6608113009601642bd85790072060409480170f960244419806509ce156c6b684ef0a72357421d829b018e17a40e14065805252dc653405f808235940328c410a32017a032c0411aca00346ac8d690052329c26b8c89021e05a420f8d61009601642bd857701e2062c2d8812918ce1f0407d942f0f4a014413481e903aa525c687841116fa35c202fc0411aca00346ac84d7191200e420f8d610052329c025805903d631dcb84845b03d2319c07580651aba100caa5805e80cb4a4c84586770ab61282026c0eb001a35640148ca7009601642bd85790f2201343e7847108ee04e46ae84e7252501362bd857924cd01066b0840f001a35640148ca70082139c2768d5d216e4a4a020c029194e0164438400d8af215d4006804112ee3592020c00d0af215d41e880651ac2108c0338cdb02d2042402881e9008232242068401009a35c46ae87f3071654843f38d3d034e33da033c041191200b40148bb7194d019600685790aea2932020c00d0af215d40208d71081a0f42020c00d0af215d41e8842702ca15ec2ba806f00d210242008d611aba01cc692804119b6013408487f300a254843f38cf7037206dc17a822d046607dc620404182ca01cc692842700b2010463389a901fe34f402b83b90f4a1f6c0cd404182ca01cc69284270052329c0208191132234f40078d0e808315ec2bb810518820104687827107820752020c105188200a465380590b660104260847f0e6635d2020c5b32b6a0fec01884e7063a09a44c5813a801b212442087f9239600341ff806f0816102420684011aca35846b88d5d008234940328c8900ae03fc0828c67188220eca96826904e211c468795b500620c7202bc57b0aee05944c884c8808300342068d71081235842058d650082336c42587cb0052329c02c807302ca32240169358801b010466d88410f9a21243f68029194e0034071806700d900360358c89007a212c0068d650052329c025805900e2015c69281f903da07ec0f98d3d1a1e35c467b879b066602fa02bc029194e012c02c884b007a01c40f4800d1aca01ac64481650082336c42087cd109a15e42bb826f1ac2015c63380fd125a35741f5847123e601b60968cc080af00346b2806b191205940208cdb108a1eb4420884d007a017c6ae8057020631040499535031235a202fc5790aee017a035c84100cb1f340148c09194d017e23b83ea801b010466d884b0f9600a4653800d1912043c0168774801b15dc0148ca7108221340358d5d007a212c0208cdb00be33043e691cb1092210c3f6804b00b2019404181631a7a046c6b8806700e207d40f781f919ee343c69281a5063a09a41428c6711ce0034067406b89da260a033c57b0aea019c07980ed1a4a3104ab98785045a06dc67b40659082017c660850b079a561202fc7cd0052329c02c9318808321243fc804d0081015e42588490052329c02580590aee106449681e900e203dc69289df040e343c0e68cf6809b15dc2058409081a10046b28d611ae235740b4810901ca) (ReplayFast.packedGroup 6 0x404c8108c79204d00c60b380071e0a000c767810f028a0e2c20d9021135e01d47348e1f0b62409a014c0071e0a000c2c68ece801b001c78280031d9e05140068f71001202d400680138006195a006c0ab02d2000c8608c4c8007000c00690210abe004c003856529d62efc81381e3166a14dc8a88b10801b004c00180071e0a0034797802901c6041c07d8101000239a470f80312046052c207804108e211dc80c9293202601243e787d3238a1eec0ff94ed054a52aa024c00d1e5e00c481180071e0a052c98c4041800e0a7c7824031801a3cbc001802901f604045c18e1f1cd2129c00984d72026275c81393a9030611c423b8a7720320f0ca95400d801a00a6ac38002801b000c01490272ed21bc4009808701c6041c07d8101000239a470f80370892156c0038f050096408c0a5840f024240648d083f907ea11c400696248053129c2b580030052387c814902709ae404c2048265120a39a2014c1010995004e00180130a3200a402097688053004c80985192046102c0038f051e5e151406190288027135c0038545268d00360fd81ed205616cc7d94003801a001c7828f71028e002481380131c3e2a3c00184d70aae404c810840927b614f2001d0271ee2002429f80071e0a051c8118573094e000cad98f2f084a555427384ed0896406400ac48b2025000e0038f051ee2051c6bc80031cd2285c04981950fb61f748e591c501a2556c059842b0cd6113410a861510ca11f420284ed1355004e0099021204e15cc26b90130886146429081651ee2002400680071e0a051c025801507860f1480c854707e9005620483cf13da1f640f487dd10d201440cd84b902060acc0004013a04e3dc4004800d000e3c140a385572046004c2128f2f013a2884aa4843b2026512420580152e85004e00685572046409c7b88009000e3c140a3804b09ce13b480c848b0912105c80983f5081600c41e191a10de21b8c37680131e5e288486a90d70876131c7f7808913da18040e58c5480273dc400480071e0a05f4a64400d8ade14642b780130ae2135c80995fd2a9e54ac7348471001a409c70f8a8f2add004e2b784d720263dc40049029000e3c1480c84ef001a409c0038f051ee2051c70f8a8f117e112c4b5400d8ae20414265400981da015c70f40079956001c32b80aa800f32ac0049021000e40a40098e6908f20032009c0291d9e31dc009802d88ce3cba006c00d20463b3c0a880092042103c0ad819f2c6603ec08080011cd2387c026900f04e601240fc81ed005a3fba026c001065a0cec7d986cb04e20122014c00d03c5004ea17908923d10026004800d02b6001c0148f2f19564a1c6298e1f189a408c767815109be1cc422e845707aa10ec03c84bb0a02316c0f495790b46077c7348fb32ab61eb43e287f50252004c0eb402982da019c0038009204e0034811802900d9010637884dc8053048cad787cb0e6220cc0144009801a408c3b68f2f283e48440178ecf0012409c62595af0f9620cc5bf8029887614e2004c00d2046484476781510072507c013876d1e5e001c8149021081e00a427f8e69012e03ac23c80d10f6a1ee421d87a11102002470f8467065a3294198900f00ca3eca014d41f004e1db40b7400d800e14640d84007800e156c00640099fde07bc0fc81fd03ea00a47d98fcd20563e9c0049012801b001c00680411c3e03c42af9020808300340038c770abe39a40759020801b408c0068e1f195601047978ecf0222018c7f7815700ce013480c804f080a525c0fc81f500523f347d39013039216141a9404d80823cbc08880070202018c7f7815700ce056caa6805f09fe525c0f481fd11fa40aa006c0631fde408c0ab804100ce3cbc003815b00b6406427e805f2aca4844017810d1d9e4d0c810800d088a404c0268029292d016e0318fef2046055c2028037009e016c8b687c700823cbc9a2806d99563b3a02dc0411e5e025403380631fde001c0ad81f903fa00a47e6902b00b601cc8104041800e1db46298e1f195613f480c80631fde53ec61e902309ce409c2af9021089201044ee4063800e018c65580670eda314c62640679956312a032c2790de211a441d822d0f721fd44288fa728522e142ca81a1205607c49d3406380c639a4003815b065a403c1988fb304f22894b19829680c7001c030c15b288d016e4f49012800f01947b8806100da406400397dd065a3cbc807805b00f639a4031814d19423b3a031c4c504f200b202dc06103c5001e036901900ca3dc403180611fde054c03e902300be023424b94af16e64ccc90890132042387c033805b000d0236036901900fa408c02f8f7100ca018c03084ff2422019a03ecf711fde054c036901900ca018c030815f29f63cbc0ca87db239601ec734931308e254ac017814080f71064a61802f29a901b603694fb1e5e01ec76781111ee2018c03094b080f70194908406d80ca484481184051ee20554027806500c6018476780672fba3cbc0ca87dd0f8656bc81340679d9e019c811406b845a0f62014cfef03ea00a2033cf7100720554aa38fef1ee205540f78fb30676403c3b3819d038e01f2014c0291f4d01966558ecf09e6408c27e9019080a3dc4273806329b2409a031c0f501da039c8108e1f28da39a2030ccab0cad017e20780172686408202ec113009603d413340599d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b47778147009600dc23887b11e72123424b8f3d1e8a01240de40178026378c78a80ed047a00446558eef006e005c0158027014e029493881351e52022c0b28f410082011c0168cab1dde051c02580e1009a3cf461980d509ce0fd479c404d8096035479c954f07ee139c12785af0f4618ac20585911e69011e0088013047a005c01392711e52010409a81651e82020c0538de31e2a03b46558eef028e00dc0238c2107720134070826905220a4c4e18f1d04660c3a026cde301da00dc0164047850a037c016c471005a1ec479e848d1e7101060f781f503f23c7c78e81271e45005e0098de31e2a03b40088cab1dde00dc00b9271026a3ca4041816501b603647a0804103de07e478f82851e4501060168f3d10c2035479c402d828e012c20780d50f463ce427584971e89005e2979545002e15cc009852f2a8a3cf400b8f41081e00440868cab1dde00b424b8f3909da5d0a016c01300823cd42978f15002e3d040088119005e378c0768cab1dde00dc06d8047010e136c06a802d1e710106009852f2a8a3cf478a80171e82103c00881191bc603b46558eef006e0f34222804d0ae6010402395bf10d5013623884971e7213b4066404780220464009918501b6308402681f91e51010679e8f41081e12e4258868108e2461406d8683010e021439192570c01005e020852e802700440098047047a005c1889271004e04640278cad0dc615f4155404f8aa20cbc06c86e918dd005e8c58016805b13eca614029a9a2308200bc52f0026005c14a95e2802f011c60d853100260a2461081f913ca00446558bb1009e005c014834905220dac070402982320c9a00bcbb3081e005c19e87070e221c4c016853320d2015c01e803b006e24cc014953d1c49015e0a481131892017450a404f808e01062ac87208063124414780bb090d004e00880410062512c185801328961bc413140318082004c0188011008e005c0898c39009e2ecc0a580591836015c4738df70f9a0ed43ed8c3f075e066c4f280f5050a0df45d8405982c60c44101807f062a32ca027c031002601040238011041e0774392805b1836013c02c405b862205aa02cc031002601040238011002e30e402c89e51842083c0ee86c302ca044c60d82bf11ce24e43ea82f5102604d402d8269056e08b4097839c80b7009cbdb93ce80b3080414297b104a6326202bc0110026010401880471836013c00b811311ce1f340a4804b03b22ec407f805704020a1416a40578062004c02080470022005c0258c1b0292044c47387d30f9e4714027809502f61f340ec8bb100ae00a401b87d5102630844f282bf2fce536c1b282bd08763dfc340822080af03fc18b8127287a2794116824504b2486ca5680b70d22121c7bd843b12a1013e0fa81f90052049c6104049881e1f4c3e6916d03b203d46fb40418022209411e4013802220940088049047a0c4460d8317005207d401682f5006232ac00b81130082239caaf8013076a1f5438a87c90ff21fb44ad94bf0a6a168c2c294991f190126008944b0092058c1a140498022512c0188135023201241a1804d995a1542024c0110232009c023823d289600c406d80d90cfe0d0c656820d25d25cb414c4047904a0042020c0111c4205ec4128f74806300444128720805b31ac7a840299e9a05ec70040179baa05ec77c4015884e2642009c1130292276c47340118356018400980fb0b4200546e58e8d006e044c54c8567185224d40cf90cf001a0f8c2b08569132e0c6c27580f1081e1cd462481f503fa07e475a8eb11dce0044b264015802605fc0d580611baa16842b38c2902a215842b4899708d60c6a009c1ab01f6067c0d58de30052059c1f18a99002a005c0094029835605a4614815b1dde022c27384eb09da3d144d78922802f02240fc81ef03ea07f47918f1f1e3a3d1c008c79b002100560788f3d0ad23d22009c1430356056c7778e971bc6043c09c87d3009605a4614816707c6022401b87350a2a52b420784051e8e223479e89230b261382008c24b060a5864b2f86df110d003604288268013598c3838c2c800f004400380091ee1001e00880131cd203ac810855f002201a40069023000e3c140018ecf021e05145df88da802731dc0088e1f00d203c4810800d2046000c0038f051d9e043c2af8bbf00b1004600690230006001c7828029002e2efc27690190026004400a8c77013500560018ecf2a9a25c40164013801a408c0038f0509da40645df84e7081e102c00a401180063b3c0038f05028a005c734802909ce00345df801300623fbc1a58fa7204613b480c80390096157c6258c4d02025c24aba87850caa091c00088bd21ba07e40079293236e3ecc008964318c65bca018c02900060fc462640178052005c0069023000e3c140018b691d9d005e0069023000e3c140018ecf021e0514207840b0826005c81090132056195c1c581390f9e1f0c018923b08dd00c64ff8c4c805300a40038f05000627bc7674029801a408c0038f0500063b3c08781450096139c5df84ed203204a43e3802929de52b400ac015204100a60038f0500063b3c087814502521f2c43d87c710a6003481184ed20322efc273806f0a2e1c540148f7100623fbcb7981f903de106c7e68fb30926002c11f827f008d00c603781e902ce00c481581fb0bbe3f3408384150abe) (ReplayFast.packedGroup 6 0x2bb42a78022811b02243c18af481170e5c24240898e1a0eacbc8407f84a2596203dc5c30b6e5eb203ac9410b1e24aa037c68d0d2a18aa034c5d31335015e1cd80068073015ca1d8b18806f0b24b0440198016006401b81af160d00660058037093a00e401b8b0700161554021854921f257f4296861b00d242d45bf8117011e01bc26e895128ce021486b8019037e1c2483f406f801600dc583804321f21524afe806916fe155485a84b5007101a6584800b23222c2c3698037160e155457f90f915fa12ac31985492bfa2c0437c8043007219742b6890500d21bc43768ad52ed22c0c5058c6503ce097c76f406989ba4a4c06080aa8073002c2a4852e806f002c2a49163001700dc5838039161618c485b8aff161a196c0348b0927ba14fc2a09151160214640054069806e2c1c01c8b0b0c6242dc57f8b0d0cb6148c1f780ab19565d3458085410dfa44bca0788df0db21e5c58193c3278a14dc57e4039807201a43c394eb009a1752034c03900d20e9c57e4069a16e2bfc2158037160e12ac3198b0d16121bd401c8ae92aee0d7424f853f0a8a1dbc58089a3160a57ac24d8abe80731ba485b8aff161a00dc583865b0ed602ac553863500722c240348afd016212ac215835d11360f345f88451160621642fa9071090a1aa2034cb0d006e2c1c32d9151214a10c49e2853f02ea01a458140398072563457e403981561e1c02b4037806e45ec5854037961a014c58486f50da600dc57e91510a7e42dc57f976b11c623848fb889711064a6c581863727fa5ed4b608b01079a4a4cbdf8589160a170c336971f2ece323c0f282432fc20b3201bd0b70876014c58486d3161a2bfc0078b01005f5c4c29b80aa801f14642a2800b801632ac398400982ce0022001c00305fa003a016cdf11619003e001807b033e3b440068075001258cc628800f000203ec27f810901c600b40178093006e07e4626839d11ee08b45f9827307660adc037880b2396034c01c844911d500e60fc8ee920b2053c2549272805f0d1c722402d800213fc7188db5005a38f423c800703f20e7447b822d1c460ecc2c1402d9ba2053c01c81f90ab6313471a839d11ee103c1168e2304e60ecc939400f801e16840c181811ba1003e74d8de903161682001c07b033e03ec0718ed1001a01d400496332ed2512c09a8119021a00bc00180010152003c03f802d1c2e060c800402d9706000c1cc8373021a052409b87cf0f4e05c2007c4ff28963bc47958e4b001e05240fc8f21067a04dc0168c870fa63d0ca568f3680ff3c340c18dd8805f0d74017407b8ac201ec297407da30e0ec203dc5612ed2159c76895fd22a24afa03cc2d115f5002600480790a5d002600683710012156c1f7407980f200341b8807b0706327a03dcc03073101e600683710dc61c1c0038561004101ce14b95c1053101c63f49471169501be0778273101a5b6a029c78b00a601bc4af405380a6268429184cf099a0dfc1f7406f9342014c29186e30f16041c0b3870706d1014e4d085230dc601bc029872909c230bc1838c0a80a72684291878b015a014c355406f9342148c3c580ad0ae6014e26784cd00de1b8c321924d297a014c9bd406f86b61b8c270816319020db42e6839280db5c244eb40698c5e5c3432685d3260a238c1e6850b111656143428083094e55b2033c63b140100961cd8025073901969bd84e109be1cb42dc4063894e11f41ef970080c31c0c1798c0a80bf1754003405d8f065d6202bd49500ad016659e8b0306a22b7202bc057031a10ec02680592c2e0324278405980ae06342ff8057031a016402dc35d0ae5016602b843b031a01341ae856f0a8e45ec4cf90b521ad015e4cf8057133e10ec026805921ae50cc04186e90eb6191485b889b12a215ca02cc43b133e585cb59899f1f1e015e026804faed20bf2017c04d026a00bc622404dae6e0e3cabb86eb0de244441ae84dd188a519c7688572803b464400e404b89864022024cc1507d1011e3b18388808305a45cf402d82ca19ea014c40504a9005e2a088ec802b21fc17b40138cce169a008c19700e615aa002cc770009002e28c823a800b00444128013002232ac7778de31e2a08f400b82f5062e0c4478e8f290052001400a8c21046610b4798829122063cf41dc81f501da051c02580372f2e103c7a0800b0709005614290a0800b00a40098011047a005c1888f29062e3c740fa82f51e2a32ac7778de3000a3cf40168f41070a002c79180fd04020a1438894c0801707d40768147009600dc1dc82332f2e10b420184111e623ce47a3829109ea002a002c0290026004411e801706223ca418b8f1d03ea32ac777848f1e8a123479c84ef01fe11c46f18f1501da051c01680051e82101c0b280151e8d00a60098011047a005c1888f29062e3c7417a8de31e2a03b46558eef028e012c01b8f1f0346011c7a08165070a010423880491e7a123c2468f451e7213bca67813b1e8e1f5403980288093012420484d71e6901260fa80ed006e01c444f886f016212c2020c1a31dde07d478a80ed028e012c0248f3d0082100c2048f391e6a13d494940498ac63d22023ceef1e3e07d46f18f1501da051c0258037005a011c79e80ff220609a442887a50f260ffc06d91030056029c052804c808f068c0fa840f0083074c407826921423c8a016cde31e2a)) (q (ReplayFast.packedGroup 6 0x7a034c05900321e243c3806900e2028c5a14071959601c4b768ae080e30bac1b9822d0dea17d44d2838f2afa185c3168651073e01c404a88e31022200c2e18097180e2e74b5b8a92812f1c442dd979905c1025695292e680e308b45cb8c1905721c440e897990b8216ecb0a940480d30bac02c822d0dea00643c487870b46198403482cf012a17d44d2838f2afa18b4328839f223e238403888e31006168c2fb809711922e54b5b8bfe812f3f2c40882a7172d01c6546807107e5025657096ed159501a602c822d00321e243c3869d00d2170c4648b3b21121d5c34e87890f0e446c041d43d25d208941d490892c6e05cc04182d72c69020e04185512e0d01a6330837315c24a941a88a1c80b31bd400c82af0c6a01644fd8069071e02541d280970b92594445688a9110641c4bc2970d1576027629f809b8d3614b204bc6e7012e5044564409793f60e3c325865b0dea08940518adf0d3632441a886d70a5a2c8c9fa853f0b861dbc255917f1629025637a838f0c6a0abc32d8995107e2fac47185c906a214a456f80a3157501a602c89fb0c6a0064157865b0dea01a44ca883f11c6170c2e480950a52085c03dd7ad157901a631a8019055e196c37a83a3074a2af4034807b15e64db456985c3033101ee37a85c92ca222b4441978515a501a600c83a5074601642c28635055e02ac4e48af30b92594445688ab1152445c3ff90712e1a14fc17a88d32d3a0f7c3f5823701622bac2d58aed12860e5c577405980320abc32d86f500b20b8c04b807b2c1a1b542e993b700d21674154839f069e22b455e8807222e220cb0981ad15e60c84b7c81d10b7d01ee04b863500320abc32d86f50e92026c04e8995107e238c46f88e50b92200c445908f0f324474253807b12c6085cb748227015e10a4af289ca80f7200c31a8787179201ec5798abd0e2209ec5ef80af26f1027600c83a315e1026e1508af0812f016400c82af2afa0e7c5f580190cb61e2402c957d073e2654471888b223a200c15793b7045a1a7416786f1071e572c1a780b9035a3f1c06e823708922e4202cc019055e196c37a8787012e0bac02c87f72c1a1b542e993b700d22aec2ce839f069e028c45688a915be445c838961b23125ea4b7c84e903a20d1456d40598c6a0abc32d86f501362b7402c80a30dae0b4c9fa4097855e025c02c8af107462faa04dcadd2dda2b1a04bc7f70ba60aa456940958c6a200c44585fb047102061e6835d113501f6839876880cf008c3c64043817a2d0201cc04300ce2d4401c8651134a4ff459983d7156a2b8c37490b7278a31ec5938b3d0e2202545a240438072019c5a88019163218cc1ae86e92eda42dc26e8ab513b22c9c30f83cd08565e0c9eb8450807302ac01c806716a200640218b530cb62bdc1de807d163218cc1508ab506ba1ba485b828d092a1374593861f15c614fc1e6842b05b6183c1bb885d0306114203ec06716a200640218b530ca20f5c1818ab48073019c5a8807d1632194400c868100862d4c1eb8ab5055e0c0c57b80392c823f1a01cc06716a201f458c86510072010c1eb8b5300322ad41818af7134a384c1e693fd0b4a2ccc57182af0c6a196c85b8b2711961504471876f23ee200c44584a7210a1cac59e80af2ec6206203ec03900ce2d4400c868100862d4c21d80ab00fa2ad44ec82af17820a84b3d8b2715ee1d641c78ba51c1610d465482ce80fb019c5a8804316a601f4340865b051a5db41de911f090a169203ec0ab0876019c5a8801900862d4c32d88e311be222c8478081051a194cbb68ae315ee0ef4a70897f24de2b34109861302da32440028b270c3e224c8af89cf05a60a8c33c807d0539020644588030c6610ec01c806716a200640218b530cb62ad44ec8081055e2cf411b85fb2cf5020644588030156020421d801900862d4c32d8ab513b20abc9f682372cc2161c118408180862d4c42c9071012e00640218b5310b2217c45990b3216e2c9cbc58acd072e4654a048ae30d3605b457b83bd24dd019e340803900861d343c64039810200e4571804316a6196c0268b510156001c1c68ab500ce4f0c4679071072e025a033c53716324ff48a893c50b4a14fc0338b3c81032bdc0218b530cb600e4571804d16a202ac00c809b0a6e55dc0408b1881371d441cb85a48103010c5a9865b00722b8c0268b510c622bdc04d83bd1052184c1b08acd27fa020464a974516662c9c1fe8b4507ce268c816828b0001026e01c8ae3009a015a01cc09b007202aa04dcb5105ea1a042429371119e41c40218b53012f42dc4654043804615243409151008642dc251408189764ff429892a90a8e22c42d580810ad5025696388850c0d023e176811f011d024e07482ba8123008c38a878d0dd20dcc5a783a309f22b841468ab3074e42dc58b83c716490236369874b0c0a22dca6f40438a32010a011c0190a920074055808d0e1a1e04833809100465ca4b464023811a1e0438680ab003a419c3bf8783012208643a5882f2336202444588d9176a14dc04986310cbe008c12e96cd2f9e11cc3584093a1f22c5a048cacd0a5e43e401086d302da2b0437897930a6e2aec1cf82db251d0076044801c811b0224046801d8e1a152401086f100390236044877f0f0202343188af729be235c445966d157a54ccb66960b0b862bc48bf8aeb0956) (q (ReplayFast.packedGroup 6 0x41c4859918925b25ee45918a031585000e1cb80ab0a8a1c4c001813301d602545668abb0a160242054c3a32db20e9405440e9958a028c59740a7804203a455c402580460094003407fa12e0f6c04e88d12f0d0086055802100fe03bc550407f80422ad437a86d3014e019c0788aa52aee0e8c3ae82db15460e5c03f8ab1216e57aa03fc3a3156a1bd4369875d05b62a8c1cb8aad0cc216048a18aaf0c7a01fa078c69b0146026c64b8ab10a7e18b45c740a780422ad4055800700ae029c1cb8aad01de2a8434d80a3156219845cc858115662abc3218c9681df2ad437a8c69043a14dc03fd3c515510086077870700420e8c1d28aa500fe2a82010c78b15661c1c371802106d614fc5048aa281df1c1c371836b18f60162074c08901d101fe8448c83014d012e025807f1b8503a601180568077425446b88d5119e200c40b90b300764f4a06ac6730586086caee88891926305a062c6490ce630ac16192d72a4a278a022c89711165a74b2881d10546011205ac75511be4c248c7908c81671bb4433402993fa02cc0149052810b4ff4007405185ba015a018c6730c9232341618baf196e10dc21c80310469010637a88d511c24a7ca6f403d8de20c84b0895628077085c31f844110f100de3378036804f3ccc0c18e22801b0034013402b88f6413a013c52f004e001c17d980b149614cc12b825b049218845d3846108aa02142b9895f09ae136495b92dd06122c5c29b80c2804f484478690273016549474182fb000203a401381050aae573c062905f04ae00ac7d4953b007607cc06a904e804f3e3c17d80012a4a13fc82c857312be135c81e803d081200d4800831118be4422006c5190a8a02d42b781090082031401381350de2137420e800d00a102d62a2856a809b0d9c05a4025809a0092076c04d249d01d6026807481d7013450940e7809a25e2072c04d16f1038e026838681c3013447b40df809a251206ec04d1281019e026806681b701341cd40d9809a2cd2069c04d165103460268ace819f01345a840cd809a2d52064c04d15f1031e0268b46818701345a640c1809a2b9205fc04d163502ee0268ab68173013459f40b7809a0e6205ac7270e5e1cdc25284e0816710442098958806300c44f140ad936e1a5a053c04d07390016abc8004814b1b6c1d286c6813b19cc3238c0f098e5d64bc38465058e58ba001c0030a3e5eaa04bd3fd216e003a04ac56d2bfa04f2048c6f520ed015e026805680f30e8c57540318062240a023c04700f1020601185f880b732c411196fa80b30e5400340118ae215ac4fc8bad02d20042027c7ab1c2a3fea026c059009a0d748bd86e92876267c85b84e1009e435c85a805a80b3008c3c4801900b2025404b808101222f52040c059012e008c57d80230f0e016400c8095012e020404e8ab907ae1e24374802d15ce2c74af08ad101062cdc37c90b72aee2cacaf597ed0d410276040805900460a3455c40818156027404089fb0032025c02c802306ba4f1c57d82af042e2c74b308805116a42dc8af8b2a8103027400c82af045a01640558097012a1e2401187871682174c05280a7059e02b49b6898f0102591a053c2af014e02b64e485f6814f3f847ab8187031205f475d8e0d18ba3c92052c35d012e158424f409d803208b402c80a4812f016404e838f0722006401181b3012d029601181b2813b016404a80190f12008c04b809d0de20a341ae80a50f7a3a7485b84dd16ea0f345b740a58046006402c809501561e244fd809728160274146957d073e073c11482af014a30140588504814b0abc17285d3100e06b4a02834f077620e41f986f318f9027602c80230032025cbb681b2812f1e2402c8023169d02563c48787011d01663c4878700b2023e01c8b4a810750242a2808f0a7501a637e85410edd0166034915901061e2403489fb00b21bd400c8787155e02545b3809d16b20b7c47080a516c62694abe82e50c2e18b421e85c3012e2dda052c6f500320164041878900d2025404e8b5905be23844418b6713f65e145bb87110dd231ea04ed08916cd02563c4808301220062041c06913f6016400c8095013a0e8c4ca8aaf11c20dcc37a84bf010502760349158812b01a48ac801900d227ec02c8aaf2c1a2a848448aa480d301643ac8069051a269455287890032024404a8069051a01641cb89c9155a01a400c83a3132a238c44b828d00b2027446290b715550276034828d00b22ac204ac069051a1d5c02c85c30ba60294557406980d2025400c878901222bd204ac0690eb21d5c37a8019012a0f5c04e80a707460e944d38aeb043602a43508c9115d902a62e185c900f5029e36b835117d61efc15685c30b9213e403d409d80d2006404e83a315a5027604a83d700d200644ca88e315a62b5c306809d216e2b6204ec633111617644498abb0b8617249b68ade812b01a41ca4083955e174c55183dd154901a63ab805900321e243c3876b156601a41d28aa315420d4436b80a31562172404e932080d31d5c55986f5132a23844418069155e2a8c1a8978517d6170c156911b01062a82034c99511ca1e64470888311c6225c8fb86f50daa18bc2e993b723c6579c3db83572f0a162c15182b5081e203c5ab86c52d3a2d8202cc06900b21e2404a8af4814b446c18b835d09c1025602c80190f120242038c3a31062) (ReplayFast.packedGroup 6 0x1e5c1d680191e9e537c0108007247e18246078c3b04a22cb4563866d00020e9400b8b38806f033c01b8b190c8e02b4263843127fa189c5a988cb11be1e5c91f83ad167900de067843b00362d4c055977f119e41c485b800f119500d628c80830de21b8c03381b4802b005437187050a321d0426e85e70a8a12ca00ac54b0e8a146465583ee80270094340801301be037406680d901da1bf400a80bf0c6610ac25580370182017404786d72ed611b403488e311c2031c42e88631116220c1bd8893112a0f842e180b9015601ac285871d006a3e4c2ac85570ab63e1a035c6ed102e1b5c26e84e1079a048c4a480b101764e440d683010e220b64643405d804a004c00a80bf019a0364371805c806f0334378803700bb148c255912f2ef6238c063888b0e0612bc4494037895610ac340808f08da272406340158026033406c86fd01da037406f80250cba1a0400a82f500ba023cbb588e311c2225c44588832e56031c035917f017218bc2e9803680d7004c340805d011e036401280cd01da5dac47188972e56031c47088831116005417a86fd01ba037c32e85c300d602e43178037a60a2864ba3850f0a1a177425680372f2d01ae84c80bb0b3a006202ec0150026033406c802500ba02e48bf917d0b86250c063405da25e238c44b85230c5e4b1c063801927a200de89788e3111619749f696d101765d1406840158026033406c80ed004a030400a912f11c6225c01b80c712864b1c2e1917f017100de89788e323ee148c371870322fa02e425786dd0c5e5fda00ac0c10876036437e874901be1a0404786d72ed6238c47091f71116220c01b80b90c5e174c3269305002a5d1c364858b0816143c26984ad03e627b201bc0c10dae4a6a009c0250cba1a0401b8061002601ac352805d22ca237c3cb808d011e18c49ee408da2fa4dc491f8adc80bb168c56d805d15de03a4052801880d72724009c061006e18c4012806b165e4f1459685c5002648fa035c037278a0184012912f11be1e5c91f8b391286170c169852326e21b9456e406180d62cdc01b802500c201fe9e28b4080c31b640308b4910da4b1a030c68100c2023c37c89c9014600642e988c711ae235444588832c165e145c3406b966e00dc0128afb278a01ac5a08ae7247e235c44b92c700ef27245a4406b8c624dbc46b889712964f148528b4102da4b1c05e82f116922ae4ba28ad0806f00dc58e80ab0d02141c01285370c62197434093c311ae217444590b12b221a1455c83cd0b8651445a085d3096e023a01bc037004a02ac89788df0f2e4dc40358ad70a8218c432e868127ba1264047406ba25e237c3cb88e31116218c42e85410c6212acbbd837b22be224c29b85fd07c20f940fd9591255e1b4c1e895c90bc500de3188025166e2c4401b853f015614dc9e184ab0856235c467885d10c6222c838959108a61a3c1bd915f22a64624139883b273e260a02ec0b500a30e8c00c4037804a1a042978037216a02ac588853700a22ab489688a280a312ac318868100a222ac5fa85c30ea6235c42e9591079a5614a288523165a174c0474051895618c442d87972b220d7c95783cd00a100de0128b11095618c40558537006e22ac42d87972b2242c41af92af079a2ab4028cadb25722cb201bcb11004a14b421c852f09562fd48af85c305461a9c0558025162212ac318803715b61bc429b842b0ea6406c46b885d2b22114c85883cd015e2ab436684e4806f009425580ab0a6e1884314861b085618c417a93712036235c42e959108a642c41e680af155a49845b8832501c2588a012c037003202245958051074a2b0c05182eb004a0e5c2da90a701c9009601b80891656006402883a51586028c591802505d6034c5928b1f1732327c5934051804a00dc0448b2b05d6034c5928773164e1c1c2da8b1f0dfa5b743688c7a806f00640698025164a18c44908aed006e2cac011941b227e01ac1cf8ac3014e09f4ac7861916422b6445587df131900de5768019004a034c1d1803715b21cfc2428b1e806f009459280d30ee61264593402581a6014c59386d300a2142c28c8b1f0df20094587907911aa220c38c85c3006e01743558b81183d017602880d300a62c9c00c8025161e41e446b88030a42149416582c91586029cb5b80aa806f014428580d300a62c9c3698019004a2c3c83c88d51106146458f86f90e32170c46790710a4a155c2b18077003614b4595972305be0b1456140258032014c59380510a322c7c37c80251656024416f8ac302560272012c4c700a214842928023006e0092028c0d300a22c3c0468023283619bc02e8989073e0a8c03f8019031a2c843af83be811b01445878053164e2cac37a808d012a026c5618673044a323a04ec0d30ce60274a1083cd07b6170c4b38b2081370b7c00c4095965601445878053164e024646f879711c2220c37a80d30da648fc94d8b20811b2cac5768053164e1bd40288b0f01a600641d186b3011a0b6416d8ad90122237c3cb836f247e008484c8b2081234504591871118f9014621d8051001e2c7a028c0d30c7a014c59386d309ce1be4028802300322cac3a788cf20e20b7c56180910a7e57f404d95eb15da274c591405180362cac0298b270df2034c31e843b0da600643a788cf20e20b7c56180910a7e15bc04d95fd0ad601441418c648123)))) (q (q (ReplayFast.packedGroup 6 0x31c039806c814f00dcba680d90dfa1c1c60582ef05da029424c80c1003219844ba816d0699009e3838761014a034401b80c105b608ac23a86fd0df614fc06c8027018d02964d880c881430e8405c4073a16e004a005c21b0efa01cc96b4005800a002a01ac6810069000e001800a801f003c00540018002002a015c02b0015027e059800a813b0354005409bab3a002a04ac0c5001500f601e800a8037006c0054093952a002a029c0530015016e02d800a81232f14005408f9856002a045ccaf0015021e34080e6810b035c00540839946002a03fc681011501e6aee800a80ef5d9c00540759172002a037cc8d001501b6918800a80d719cc00540698cda002a033c64900150196321800a80c70b0c005405d8a82003202dc33f2b390086010808e80ab19842c0400b812e002a013d151282a1a2a005cb310102009c0058b4f0156283437e80c315ea1cfc57089c916862ea43308b3b0ea24f1429b8b16804f030c1b982eb254a327c5a58b4f216e5c7401293dd004e18dc58b93c51675013e31f8123212e06b436d82db1035008601080ce807f2a9457b96ff019100de00e80cc8063029c05d402f8cf250da016c68100cd003e31e86ed0c86003c46a881711ae225c46780190046009421588c50b86000c2cd8afb035a309c9f780a7131a2b9a007c023001e537a015c7150e02008601580970156014c85b88cb11be1e5cbbf923f16322cf432380208057014c5a9400f8c6e18f403f8b1c80071c540028023001e033485b80030c5a18f431b8b1d00422d02014cf4f014d008626383db2229003e85b80850e2a001400780d9000618f431b8b11278a2cb2007c025225e238c46f88970f2e003c010836301a2009c91f8ac1278a2b1a010c0250e2a00143168643000602e406897bf0146031a007c715000a0084001862d001d00860558019074a009489788e50f32238c43185410dea008405c93c50dda02fc63d842b0d721c4405d80c7127a005c84e80c080430e94012912f11ca1e6447188971006150433397bf018e19b44e487110182032caf9909d0b8602ec151956b17ee17b4542400f8e2a001400c83a5004a44bc472879911be1e5c470888311c647dc37a86810da6000c0138f4f247e0d5c30480a7043e003c03a8b13125e131c21896bf222a322c8a8806f26664a4c33686930ab215840148b39085e0d548d9935a801f23844418817278a0172001c0190da61d3c46b80250046003c0428b3700064f143768b1d0856190c44b80190e8e31ec3888b492d1216b41b18ad1042a09d413580a70d5a24f40164003804a000c01188d7112e009459b97bf169219b437c88d51106200c369801905d6272405185ef0e221b3c0168ae715a2286438e95f30b86142c053956b19162fdc94983cb163a01941fa8315010e105c5d3804e801f1b4c3a788cf20e2009437a8667225e0b7cbb592990a7e0e7c8a8852d00aa003c30d86210872016c5624003919e41c446a88830032008c5a086f5225e0b7c0018b2c800b0014006d0b700490016010800d0002001401b40118c7a1af4be3400588e21b4c00280ab0a6e17f446790712ed614fc29695fd0022486c2668e8307ea00aa013c6d3005d0016002801b166d001600d80270df210ac31e86d30032001c3a788d711aa21744418005094e02ac29b90b108a6113c05380af079a0e34016871d2002142c00484df29fa1c82002c0270df218f436980190e9e23544418007087602ac29b80050a1641dc573838d15720284bd04005a0b211c421d85730ad600147688e8308ee413c249929300da14ca013c01b15f610ac31e86d300321d3c46b88cf10c6225c85986bd15a200c40b68027073e32dc55c8059184e01da018c4710a5e14ccb03853f16920f9c33188c508fa170c2538bac804f006457d883d24de029c0188ae6804342dc006843b001d0006006843b006e42dc00780d9003a03343a480250856199c89788e3004200043248643017602e4830857501a2596c05180c88003008433680d9003a0334012912f11c2220c471886311be199c21580ed0dea1d2421d803f004e02e42ba86390daa2284109862b086e4f341fa80010d46170c38c850b18ca15ccc0589d68003007406686670e9215d489788df085618e445088e11106238c43191f701ba037c253847d09020f84b8086d50dea1a042e1869f14361c64b98800103f2143c117826d0125009e00e80cd0cce4fac2f280628043036400e80cd004a44bc471889710c6237c333842b01da1d24063857712865dec1f385c70b5a170c253848301722dac5d686430c561bb425e8673209e03442238276801b00dc00680bf0c8e131c21893fd2d7e445431380d9079a009401093c50171008600e80cd225e238c44b91f70daa5efc063866d28425d6404f85c32d1602ea006c037001a008432380ad098e10c4b5f9115079a001c01397730a65009e26386ab0b86259c1d68b408043003400d8b1c801b42dc0108025001a233c838912f001e2c42006c0210da64a8c554923f16264bbc00380250dea003c588912f0a82238440b888300ba2bac05586f50ec61b4c00c8079016e20ac01881c5007a05b41d8800d004d0176376893d00322b5c1a8978520ee170c2858b8b09c206b4bbc4021804a199c37a8647098e10c49fe96bf222a4ccc949867d0a7e1d9447188df10c6) (ReplayFast.packedGroup 5 0x2dc00382db0156008c02383b120121d5429b8837001a53849378ac117ba4542006c0010db620b48cd881711b25f3c015802106a242748418125087e0bfa005c02300bd002600480230015002685b800d00320004004897b1692252c1168373004a1974030851900ae00b40098641006a2b9c046804f0085002600c8009216e1c44000802506ea252c01580211e9e08b44e48ae7013e010a004c001005608b4004400d845a00042d1801b00560026004800c8037000400c8a050aee168c10b8747131e0abc34480390a46004c5739371007658e446b81ad1682200c84b961d12de2c72009c019055e08b41b980010156036c00986d9168249a458e80b10a6e59ea009c00127a23dca005c22d06e6015a004c0010032002c0188f4f11ae225c004837500262b9c5a485770cc6596c58e8397278a2cdcbdf8b408027008c002400b800200640188b450012002c57b8a0516a631c4571400b81120082004c00900360082004c009000600640008031212a233c85982f500b22bcc00f80231691002600c80010062425446a888305ea1bdc50797850b86000c02c8023012e000484a88cf216641c4004801f15e22bbc048912f21160214012400980022bec5a080090075000604b8000801306b404d40018002031c85b800902da002c067801d006e004c4e480032c0e0304064970501a1000601b80d9216e009489788e1102e238c44b800902da002c067972b2f7e250c00080030172170c0648065003214cc29786ed2eee10e42ac84e1035a016c9f780c080130024064802711be423c01b802f00a249ba017c02711c6225c06c80c11392031c02280270012272406380c911be423c00580cf006e170c2e380b9131a02ec028883c8013009c004802f0092006417588e1110600dc00580cf0dea021cbc280c1127a0e3405040498016000c067402f804e002447180d90016033c05d802f00050116462800c805f031c44588970016033cb9580870c6a00944ae80d1075219fc0224009806e002485b80ec8013272405180d1004e23943cc800b019e0304004839f003242741568002801300bc01b80a301a219a400580cf01821b5c1a78a1b0b8602ac00482eb0dea00640718551074a01f486a804b00920ab49a0806900ed00be055800b019e00dc05180d105d61bd4a1c8cab005e006407183a500fa1db41518c1d057d00be060800b019e0d4400c4027806e0364897800c801701b465580a506e6126405b8007009a030416d8027006e00641d180ab0e0e1b8c605833705da0ce47638985005e031c33086fb00e225d4b7e803102f220d48c0800a805f1c1cabf802e80db0074013974d014e)) (q (ReplayFast.packedGroup 4 0x42dc4e4802515e615043338055128600fcb3b8af0800f0e5c0448743004201cc0014005801a02ac0048373003200040038081008e0ec4007802b00421b4cabb80050de61c4438990b707fa00940098ae712962b4459b8b49002202641f38b1d16821bbc803401380021b4c333931f0ea2447cbd3853711c6237c305860910c6423c1bc816d02fa42941df8ac11622005c58a4005801e0004015800506e6001c04083b1008e003405590b7012e0dac01280b715ce2b6c55d85410dfe2f74805400f810201fc0394007acda0064004803104360034000801b000e00ac037808b0042001421b843900262b9c58e86f1072e06ec4e48b3700662d24098800f2e81004e00086d30436022c01280ab0746199c37a8751223e5e9c29b88e111be182c31b8ad71626220c8478379037607140b683810079001e00d80190002007c0098039002a0dcc003801d016d007e0068ae7003b0e5c039401b8032002400d803080270e8c3b9400d80320024018837305ea02dc003800d0046004c00dc07527fa01ca009c37305ea02dc0038023002600b400ac04d002a01ca009c00100320dcc17a80b7000e008c0048031001a086c055806700f200ac04e806b00c601bc047809501061184010832b03c24d9c0c7810101260d4418c8c34801b000400c837305ea) (q (ReplayFast.packedGroup 2 0x2a000c0050002025c577400180ba000400c8007000a2b4c0048af70dea010444189870b86003446f8797005248fc83c8af1108e2baa006c2df231201ea004c00f00a5001e0028007001231c457d40098002002400380050032126457b80a90ee500261cb8005000e2bbc002800700a62bdc6388afb0002) (ReplayFast.packedGroup 0 0x4080010012003c0018020800300140008afb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34191 : (runProg 6 (evenMask 217) (s34191,get4 s34191 0) p34191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h64 h78 h79 h91 h96 h106 h109 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u112 (R u109 (R u106 Z2375 106) 109) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s34191 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,(R (R Z7729 u64 64) u110 110),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),Z4690,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z5695,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2718,(R Z6802 u110 110),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z167 68),Z3754,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,(R Z4856 u78 78),Z1158,Z1158⟩,⟨Z2001,Z6114,Z2001,Z2001⟩,⟨Z2859,(R Z7031 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z371 68),(R Z4027 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1313 u30 30),(R (R (R Z4982 u15 15) u79 79) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2236 u105 105),Z6382,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u121 Z3026 121),(R Z7237 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z659,Z4250,Z659,Z659⟩,⟨Z1476,Z5189,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u112 Z3296 112),(R Z7475 u110 110),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3583,(R (R Z7758 u30 30) u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z4732,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),Z5860,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R Z6852 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3803,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1181,(R (R Z4904 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2027,Z6174,Z2027,Z2027⟩,⟨Z2905,(R Z7072 u30 30),Z2905,Z2905⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4077 u15 15) u79 79),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1338,(R (R Z5006 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6446 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3078 u64 64),(R Z7331 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z811,Z4398,Z811,Z811⟩,⟨Z1555,Z5306,Z1555,Z1555⟩,⟨Z2611,Z6678,Z2611,Z2611⟩,⟨Z3353,(R Z7521 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3632,(R Z7817 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,(R Z4759 u78 78),Z1103,Z1103⟩,⟨Z1933,(R Z5989 u30 30),Z1933,Z1933⟩,⟨(R u53 Z2763 53),Z6886,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨Z1211,(R (R Z4925 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2066,(R Z6253 u30 30),Z2066,Z2066⟩,⟨(R u57 Z2929 57),Z7119,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4113 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1387 91),(R (R Z5046 u15 15) u79 79),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z6498,Z2418,Z2418⟩,⟨Z3102,(R Z7388 u110 110),Z3102,Z3102⟩⟩,⟨⟨Z901,(R Z4468 u96 96),Z901,Z901⟩,⟨(R (R Z1632 u30 30) u64 64),Z5412,(R (R Z1632 u30 30) u64 64),(R (R Z1632 u30 30) u64 64)⟩,⟨Z2665,(R Z6738 u30 30),Z2665,Z2665⟩,⟨Z3412,(R Z7642 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3683,(R Z7847 u64 64),(R u4 Z150 4)⟩,⟨Z1125,(R Z4817 u78 78),Z1125,Z1125⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R Z6981 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3883,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1254 57),(R (R Z4948 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z6318,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R u121 Z2974 121),(R Z7162 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4178,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1420,Z5083,Z1420,Z1420⟩,⟨(R u112 Z2490 112),(R Z6545 u30 30),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R (R Z3209 u110 110) u125 125),(R Z7440 u110 110),(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨(R u91 Z954 91),Z4546,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1770,(R Z5641 u96 96),Z1770,Z1770⟩,⟨Z2689,(R Z6769 u30 30),Z2689,Z2689⟩,⟨Z3472,(R Z7683 u110 110),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R (R Z7737 u30 30) u110 110),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),Z4698,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5699,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z6819 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3776,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1163,(R Z4875 u78 78),Z1163,Z1163⟩,⟨Z2008,(R Z6129 u30 30),Z2008,Z2008⟩,⟨(R Z2883 u64 64),Z7038,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4039 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1319,(R (R (R Z4988 u15 15) u79 79) u96 96),Z1319,Z1319⟩,⟨(R Z2241 u105 105),(R Z6398 u64 64),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u121 Z3036 121),Z7281,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z667,Z4278,Z667,Z667⟩,⟨(R Z1498 u125 125),Z5233,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2581,(R Z6626 u64 64),Z2581,Z2581⟩,⟨(R u112 Z3304 112),(R Z7479 u110 110),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z7767 u30 30) u64 64),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,Z5867,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z6865 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3826,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1186,(R (R Z4909 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2031,(R Z6194 u30 30),Z2031,Z2031⟩,⟨Z2909,(R Z7078 u110 110),Z2909,Z2909⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4088 u15 15) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1370 91),(R (R Z5010 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2284 106),Z6458,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3087,(R Z7349 u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z845 65),(R Z4422 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1590 91),Z5312,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2635,(R Z6694 u110 110),Z2635,Z2635⟩,⟨Z3372,(R (R Z7563 u64 64) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3639,(R Z7822 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,(R Z4778 u78 78),Z1110,Z1110⟩,⟨Z1939,Z6002,Z1939,Z1939⟩,⟨(R u117 Z2783 117),(R Z6916 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3864,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1221,(R (R Z4932 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u112 Z2071 112),Z6270,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2936 121),(R Z7131 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4118 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1391 91),(R (R Z5050 u15 15) u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 (R u109 Z2430 109) 112),Z6510,(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7394 u64 64) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z913,Z4490,Z913,Z913⟩,⟨(R u65 Z1689 65),Z5526,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z6742,Z2671,Z2671⟩,⟨Z3418,(R Z7649 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3690,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R (R Z4829 u78 78) u96 96),Z1129,Z1129⟩,⟨Z1973,(R Z6062 u30 30),Z1973,Z1973⟩,⟨(R u53 Z2821 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3950,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z4966 u15 15) u79 79) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z6334 u110 110),Z2194,Z2194⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7169 u64 64) u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4190,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1429 91),Z5114,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2500 112),(R (R Z6553 u30 30) u110 110),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R Z3234 u64 64),(R Z7447 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,Z4602,Z970,Z970⟩,⟨Z1787,(R Z5646 u96 96),Z1787,Z1787⟩,⟨Z2696,(R Z6778 u64 64),Z2696,Z2696⟩,⟨Z3491,(R Z7688 u30 30),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,(R Z7742 u30 30),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),Z4707,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z5751,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z6831,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z175,Z3784,Z175,Z175⟩,⟨Z1172,(R Z4893 u78 78),Z1172,Z1172⟩,⟨Z2013,Z6142,Z2013,Z2013⟩,⟨Z2893,Z7056,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4052 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R (R Z4993 u15 15) u79 79),Z1326,Z1326⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6410 u30 30),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7296,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z772,Z4298,Z772,Z772⟩,⟨Z1535,Z5252,Z1535,Z1535⟩,⟨Z2598,Z6642,Z2598,Z2598⟩,⟨Z3319,Z7486,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7797,(R u65 Z33 65)⟩,⟨Z1082,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1082,Z1082⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5958,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2755 53),(R Z6873 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z248,Z3830,Z248,Z248⟩,⟨Z1198,(R (R Z4916 u15 15) u79 79),Z1198,Z1198⟩,⟨(R Z2052 u48 48),(R Z6218 u110 110),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2916 57),(R Z7091 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4100 u15 15) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1375 91),(R (R Z5025 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6474,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3093,(R Z7366 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z879,(R Z4454 u96 96),Z879,Z879⟩,⟨(R (R Z1603 u79 79) u96 96),Z5368,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2646,Z6716,Z2646,Z2646⟩,⟨Z3378,(R Z7587 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3645,(R Z7831 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R Z4787 u78 78),Z1116,Z1116⟩,⟨Z1947,Z6018,Z1947,Z1947⟩,⟨(R u117 Z2787 117),Z6940,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3874,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1231,(R (R Z4936 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2079,Z6286,Z2079,Z2079⟩,⟨Z2946,(R Z7141 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),(R Z4138 u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1407,(R (R Z5054 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u109 Z2438 109),Z6526,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7419 u110 110),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z917,Z4502,Z917,Z917⟩,⟨(R Z1736 u42 42),Z5576,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2675,(R Z6747 u64 64),Z2675,Z2675⟩,⟨Z3425,(R Z7656 u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R (R Z4835 u78 78) u96 96),Z1135,Z1135⟩,⟨Z1977,Z6078,Z1977,Z1977⟩,⟨(R u117 Z2835 117),Z7010,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R Z4973 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7187 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4210,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R Z1446 u96 96),Z5136,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6561 u30 30),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3243,(R (R Z7452 u30 30) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z980 4),Z4674,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,(R Z5651 u96 96),Z1805,Z1805⟩,⟨Z2703,Z6784,Z2703,Z2703⟩,⟨Z3498,Z7699,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,(R (R Z7753 u30 30) u64 64),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),Z4722,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z5853,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R Z6842 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3794,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1177,(R Z4898 u78 78),Z1177,Z1177⟩,⟨Z2023,(R Z6154 u110 110),Z2023,Z2023⟩,⟨Z2899,Z7065,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4068 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,(R (R Z4999 u15 15) u79 79),Z1334,Z1334⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6426,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3073 u64 64),Z7305,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z782 u15 15) u48 48),Z4310,(R (R Z782 u15 15) u48 48),(R (R Z782 u15 15) u48 48)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5300,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2607,(R Z6658 u110 110),Z2607,Z2607⟩,⟨Z3339,(R Z7502 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3616,Z7806,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1098 u30 30),(R (R (R Z4748 u15 15) u78 78) u79 79),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5974,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2759 53),(R Z6879 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z253,Z3837,Z253,Z253⟩,⟨Z1204,(R (R Z4920 u15 15) u79 79),Z1204,Z1204⟩,⟨(R Z2056 u48 48),Z6238,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7114 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4106 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1381 91),(R (R Z5042 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2370 u42 42) u45 45) u48 48),(R Z6489 u64 64),(R (R (R Z2370 u42 42) u45 45) u48 48),(R (R (R Z2370 u42 42) u45 45) u48 48)⟩,⟨Z3098,(R Z7379 u110 110),Z3098,Z3098⟩⟩,⟨⟨Z888,(R Z4464 u96 96),Z888,Z888⟩,⟨Z1623,Z5407,Z1623,Z1623⟩,⟨Z2660,Z6733,Z2660,Z2660⟩,⟨Z3385,Z7635,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3671,(R (R Z7839 u64 64) u110 110),(R u4 Z145 4)⟩,⟨Z1120,(R Z4794 u78 78),Z1120,Z1120⟩,⟨Z1954,Z6034,Z1954,Z1954⟩,⟨(R u53 Z2807 53),(R Z6967 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3879,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1235,(R (R Z4941 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u106 Z2178 106),Z6306,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2951 57),(R Z7154 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4166,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1415 u27 27),Z5069,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u112 Z2486 112),(R Z6537 u30 30),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3199,(R Z7433 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z942 u27 27),Z4530,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u106 Z1749 106),(R Z5606 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2680,(R Z6763 u64 64),Z2680,Z2680⟩,⟨Z3443,(R Z7666 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3730,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,(R Z4845 u78 78),Z1146,Z1146⟩,⟨Z1986,(R Z6098 u64 64),Z1986,Z1986⟩,⟨(R u117 Z2845 117),(R Z7021 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3986 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R (R Z4977 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2225,(R Z6362 u30 30),Z2225,Z2225⟩,⟨(R u57 Z3002 57),(R Z7198 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z653,Z4236,Z653,Z653⟩,⟨(R Z1471 u30 30),Z5182,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6567 u30 30) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3259 u125 125),Z7462,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u4 Z987 4),Z4682,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,Z5660,Z1815,Z1815⟩,⟨Z2714,Z6790,Z2714,Z2714⟩,⟨Z3505,Z7706,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R Z7731 u64 64),(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),Z4691,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z5696,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z6805 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3756,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,(R Z4870 u78 78),Z1160,Z1160⟩,⟨Z2003,Z6118,Z2003,Z2003⟩,⟨Z2878,(R (R Z7033 u64 64) u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z372 68),(R Z4031 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1314 u30 30),(R (R (R Z4985 u15 15) u79 79) u96 96),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2237 u105 105),(R Z6386 u110 110),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u121 Z3027 121),(R Z7251 u30 30),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z661,Z4252,Z661,Z661⟩,⟨Z1479,Z5191,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6606,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u112 Z3298 112),Z7476,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3585,(R (R Z7762 u30 30) u64 64),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),Z5861,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R Z6855 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3806,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R (R Z4905 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2028,Z6178,Z2028,Z2028⟩,⟨Z2906,Z7073,Z2906,Z2906⟩⟩,⟨⟨Z440,(R (R Z4078 u15 15) u79 79),Z440,Z440⟩,⟨Z1339,(R (R Z5007 u15 15) u79 79),Z1339,Z1339⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6450,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3083,(R Z7339 u110 110),Z3083,Z3083⟩⟩,⟨⟨(R u1 Z814 1),Z4406,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1557,Z5308,Z1557,Z1557⟩,⟨Z2613,Z6682,Z2613,Z2613⟩,⟨Z3355,(R Z7522 u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,Z7818,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R Z4763 u78 78),Z1105,Z1105⟩,⟨Z1935,(R Z5990 u30 30),Z1935,Z1935⟩,⟨(R u117 Z2780 117),Z6899,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3860,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1212,(R (R Z4926 u15 15) u79 79),Z1212,Z1212⟩,⟨(R u112 Z2067 112),(R Z6254 u30 30),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2930 121),(R Z7124 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,(R (R Z4114 u15 15) u79 79),Z546,Z546⟩,⟨(R u91 Z1388 91),(R (R Z5047 u15 15) u79 79),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2425 u15 15) u45 45) u48 48),Z6502,(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R (R Z2425 u15 15) u45 45) u48 48)⟩,⟨Z3103,(R Z7391 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z903,Z4470,Z903,Z903⟩,⟨Z1659,Z5416,Z1659,Z1659⟩,⟨Z2666,Z6739,Z2666,Z2666⟩,⟨Z3413,(R Z7645 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3684,(R (R Z7851 u64 64) u110 110),(R u4 Z151 4)⟩,⟨Z1126,(R Z4822 u78 78),Z1126,Z1126⟩,⟨Z1969,Z6054,Z1969,Z1969⟩,⟨(R u53 Z2818 53),(R Z6991 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4949 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6322,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7163 u110 110),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4182,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1422 91),Z5084,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2497 112),(R Z6546 u30 30),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3211,(R Z7443 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z956,Z4550,Z956,Z956⟩,⟨Z1773,(R Z5642 u96 96),Z1773,Z1773⟩,⟨Z2690,(R Z6775 u110 110),Z2690,Z2690⟩,⟨Z3475,(R (R Z7684 u64 64) u110 110),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R Z7738 u30 30),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),Z4702,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5739,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R Z6825 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3778,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1164,(R Z4889 u78 78),Z1164,Z1164⟩,⟨Z2009,(R Z6130 u30 30),Z2009,Z2009⟩,⟨(R Z2885 u64 64),Z7042,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4042 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1320,(R (R (R Z4989 u15 15) u79 79) u96 96),Z1320,Z1320⟩,⟨Z2242,Z6402,Z2242,Z2242⟩,⟨(R u121 Z3037 121),(R Z7288 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z670,Z4290,Z670,Z670⟩,⟨(R Z1499 u125 125),(R Z5244 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2582,Z6630,Z2582,Z2582⟩,⟨(R u112 Z3307 112),(R Z7483 u110 110),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R (R Z7768 u30 30) u64 64),(R u65 Z30 65)⟩,⟨Z1070,(R (R (R (R Z4738 u15 15) u78 78) u79 79) u96 96),Z1070,Z1070⟩,⟨(R u53 Z1874 53),Z5868,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6870 u110 110),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z219 65),Z3827,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1190,(R (R Z4910 u15 15) u79 79),Z1190,Z1190⟩,⟨Z2033,Z6206,Z2033,Z2033⟩,⟨Z2910,Z7079,Z2910,Z2910⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4097 u15 15) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1372 91),(R (R Z5011 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u109 Z2336 109),Z6462,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3089,(R Z7352 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z859,(R Z4426 u96 96),Z859,Z859⟩,⟨(R u91 Z1592 91),Z5338,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2636,(R (R Z6698 u64 64) u110 110),Z2636,Z2636⟩,⟨Z3373,(R Z7566 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3641,Z7825,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,(R Z4779 u78 78),Z1113,Z1113⟩,⟨Z1942,Z6006,Z1942,Z1942⟩,⟨(R u117 Z2784 117),(R Z6931 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3866,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1224,(R (R Z4933 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2072,Z6274,Z2072,Z2072⟩,⟨(R u121 Z2938 121),(R Z7132 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4119 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1392 91),(R (R Z5051 u15 15) u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2432 112),Z6514,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7397 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z914,Z4491,Z914,Z914⟩,⟨(R u65 Z1698 65),Z5530,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,(R Z6744 u110 110),Z2672,Z2672⟩,⟨Z3420,(R Z7650 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3691,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1130,(R (R Z4832 u78 78) u96 96),Z1130,Z1130⟩,⟨(R Z1974 u110 110),Z6070,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2822 53),(R Z7005 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3954,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4967 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2196,Z6338,Z2196,Z2196⟩,⟨(R u121 Z2979 121),Z7170,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4198,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1430 91),(R Z5124 u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 (R Z2501 u110 110) 112),(R (R Z6554 u30 30) u110 110),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨(R Z3235 u64 64),(R (R Z7449 u30 30) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),Z4606,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R Z5647 u96 96),Z1788,Z1788⟩,⟨Z2697,Z6781,Z2697,Z2697⟩,⟨Z3493,(R Z7691 u30 30),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R (R Z7747 u30 30) u64 64),(R u1 Z15 1)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z5802,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z6833,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3786,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1174,(R Z4894 u78 78),Z1174,Z1174⟩,⟨Z2014,Z6145,Z2014,Z2014⟩,⟨Z2894,Z7057,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4054 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R (R Z4996 u15 15) u79 79),Z1328,Z1328⟩,⟨(R Z2266 u42 42),Z6418,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7297 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z779 u15 15),Z4302,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1544,Z5263,Z1544,Z1544⟩,⟨Z2600,Z6646,Z2600,Z2600⟩,⟨Z3323,(R Z7487 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7800,(R u65 Z34 65)⟩,⟨Z1088,(R (R (R Z4745 u15 15) u78 78) u79 79),Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z5962,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2756 53),(R Z6874 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z249,Z3831,Z249,Z249⟩,⟨Z1200,(R (R Z4917 u15 15) u79 79),Z1200,Z1200⟩,⟨Z2053,Z6226,Z2053,Z2053⟩,⟨(R u57 Z2917 57),(R Z7094 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4101 u15 15) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1376 91),(R (R Z5026 u15 15) u79 79),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6478 u110 110),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3095,(R Z7369 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z882,(R Z4455 u96 96),Z882,Z882⟩,⟨Z1611,Z5403,Z1611,Z1611⟩,⟨Z2649,Z6725,Z2649,Z2649⟩,⟨Z3380,(R (R Z7596 u30 30) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3647,Z7835,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1117,(R Z4788 u78 78),Z1117,Z1117⟩,⟨Z1948,Z6022,Z1948,Z1948⟩,⟨(R u117 Z2788 117),Z6944,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z304,Z3875,Z304,Z304⟩,⟨(R Z1232 u96 96),(R (R Z4938 u15 15) u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2097 57),Z6294,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),(R Z7144 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4142,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1409,(R (R Z5055 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u109 Z2439 109),(R Z6530 u64 64),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7428,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z938 u27 27),Z4506,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1738 u42 42),Z5582,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2677,Z6749,Z2677,Z2677⟩,⟨Z3427,Z7658,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3726,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R (R Z4837 u78 78) u96 96),Z1137,Z1137⟩,⟨Z1981,Z6082,Z1981,Z1981⟩,⟨(R u117 Z2836 117),Z7013,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R (R Z4974 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,Z6354,Z2222,Z2222⟩,⟨Z2999,Z7191,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z644 109),Z4218,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6562 u30 30),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3244,Z7455,Z3244,Z3244⟩⟩,⟨⟨(R u4 Z982 4),Z4676,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,(R Z5652 u96 96),Z1808,Z1808⟩,⟨Z2709,Z6786,Z2709,Z2709⟩,⟨Z3500,(R Z7701 u110 110),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R (R Z7755 u30 30) u110 110),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),Z4726,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),Z5854,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R (R Z6844 u30 30) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3799,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1178,(R Z4900 u78 78),Z1178,Z1178⟩,⟨Z2024,Z6162,Z2024,Z2024⟩,⟨Z2902,(R Z7067 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4070 u15 15) u79 79) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,(R (R Z5000 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u106 Z2271 106),Z6430,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3074 u64 64),(R Z7306 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z4312,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5302,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2608,Z6666,Z2608,Z2608⟩,⟨Z3341,Z7503,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3617,(R Z7807 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1100 u30 30),(R (R (R Z4749 u15 15) u78 78) u79 79),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨(R u53 Z2760 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z254,Z3841,Z254,Z254⟩,⟨Z1205,(R (R Z4921 u15 15) u79 79),Z1205,Z1205⟩,⟨(R u112 Z2058 112),Z6242,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2922 57),Z7116,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4108 u15 15) u79 79),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1384 91),(R (R Z5043 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2371 u42 42) u45 45) u48 48),(R Z6490 u64 64),(R (R (R Z2371 u42 42) u45 45) u48 48),(R (R (R Z2371 u42 42) u45 45) u48 48)⟩,⟨Z3099,Z7381,Z3099,Z3099⟩⟩,⟨⟨Z895,(R Z4465 u96 96),Z895,Z895⟩,⟨(R (R Z1628 u30 30) u64 64),Z5408,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨Z2661,Z6734,Z2661,Z2661⟩,⟨Z3386,Z7637,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3672,(R Z7841 u64 64),(R u4 Z146 4)⟩,⟨Z1122,(R Z4795 u78 78),Z1122,Z1122⟩,⟨Z1957,Z6038,Z1957,Z1957⟩,⟨(R u53 Z2808 53),(R Z6970 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3880,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z4943 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2182 106),(R Z6309 u30 30),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2953 57),(R Z7159 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4170,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1416 u27 27),Z5070,(R Z1416 u27 27),(R Z1416 u27 27)⟩,⟨(R u112 Z2487 112),(R Z6538 u30 30),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R (R Z3205 u110 110) u125 125),(R Z7434 u30 30),(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨(R Z943 u27 27),Z4538,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u106 Z1755 106),(R Z5607 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2681,Z6764,Z2681,Z2681⟩,⟨Z3469,(R Z7672 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3732,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,(R Z4846 u78 78),Z1151,Z1151⟩,⟨Z1995,Z6102,Z1995,Z1995⟩,⟨(R u117 Z2846 117),(R Z7023 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3988 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1304,(R (R Z4978 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2232,Z6374,Z2232,Z2232⟩,⟨(R u57 Z3010 57),Z7200,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z654,Z4238,Z654,Z654⟩,⟨(R Z1472 u30 30),Z5183,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6577,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3260 u125 125),(R Z7464 u110 110),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u4 Z989 4),Z4683,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,Z5662,Z1816,Z1816⟩,⟨Z2715,Z6791,Z2715,Z2715⟩,⟨Z3506,(R Z7708 u110 110),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3534,(R Z7732 u64 64),(R u1 Z7 1)⟩,⟨(R u68 Z1006 68),Z4692,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5697,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R Z6814 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3763,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R Z4871 u78 78),Z1161,Z1161⟩,⟨Z2004,Z6122,Z2004,Z2004⟩,⟨(R Z2880 u64 64),(R Z7035 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4035 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1315,(R (R (R Z4986 u15 15) u79 79) u96 96),Z1315,Z1315⟩,⟨(R Z2238 u105 105),Z6390,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u121 Z3028 121),(R (R Z7256 u30 30) u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z663,Z4266,Z663,Z663⟩,⟨(R Z1495 u125 125),Z5192,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2560,(R Z6614 u110 110),Z2560,Z2560⟩,⟨Z3301,Z7477,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3586,(R (R Z7764 u30 30) u110 110),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),Z5862,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R Z6859 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3808,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1183,(R (R Z4907 u15 15) u79 79),Z1183,Z1183⟩,⟨Z2029,Z6186,Z2029,Z2029⟩,⟨Z2907,Z7075,Z2907,Z2907⟩⟩,⟨⟨Z446,(R (R Z4080 u15 15) u79 79),Z446,Z446⟩,⟨Z1340,(R (R Z5008 u15 15) u79 79),Z1340,Z1340⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6453 u30 30),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3084,Z7341,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z840 65),Z4410,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1562,Z5309,Z1562,Z1562⟩,⟨Z2623,(R Z6686 u64 64),Z2623,Z2623⟩,⟨Z3357,(R Z7525 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3635,(R Z7819 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1107,(R Z4764 u78 78),Z1107,Z1107⟩,⟨Z1937,Z5994,Z1937,Z1937⟩,⟨(R u117 Z2781 117),(R Z6900 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3861,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1215,(R (R Z4928 u15 15) u79 79),Z1215,Z1215⟩,⟨Z2068,Z6262,Z2068,Z2068⟩,⟨(R u121 Z2932 121),(R Z7127 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4115 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1389 91),(R (R Z5048 u15 15) u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 (R u109 Z2428 109) 112),Z6506,(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩,⟨Z3104,(R Z7392 u110 110),Z3104,Z3104⟩⟩,⟨⟨Z908,Z4472,Z908,Z908⟩,⟨(R u1 Z1663 1),Z5417,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z6740,Z2667,Z2667⟩,⟨Z3415,(R Z7646 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3686,(R Z7852 u64 64),(R u4 Z152 4)⟩,⟨Z1127,(R (R Z4826 u78 78) u96 96),Z1127,Z1127⟩,⟨(R Z1971 u110 110),Z6058,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2819 53),(R Z6994 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R (R Z4950 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z6326,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u121 Z2976 121),(R Z7167 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4186,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1423 91),Z5087,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2498 112),(R Z6549 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R Z3232 u64 64),(R Z7444 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u91 Z961 91),Z4552,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1776,(R Z5644 u96 96),Z1776,Z1776⟩,⟨Z2693,Z6776,Z2693,Z2693⟩,⟨Z3488,(R Z7686 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R Z7739 u30 30),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z4705,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5742,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z6827,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3780,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,(R Z4890 u78 78),Z1165,Z1165⟩,⟨Z2010,Z6134,Z2010,Z2010⟩,⟨Z2890,(R Z7049 u110 110),Z2890,Z2890⟩⟩,⟨⟨Z387,(R Z4046 u78 78),Z387,Z387⟩,⟨Z1322,(R (R (R Z4990 u15 15) u79 79) u96 96),Z1322,Z1322⟩,⟨Z2250,Z6406,Z2250,Z2250⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7289 u64 64) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z758,Z4291,Z758,Z758⟩,⟨Z1531,(R Z5245 u96 96),Z1531,Z1531⟩,⟨Z2583,Z6634,Z2583,Z2583⟩,⟨(R Z3312 u96 96),(R Z7484 u110 110),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R Z7781 u64 64),(R u65 Z31 65)⟩,⟨Z1076,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1076,Z1076⟩,⟨(R u117 Z1900 117),Z5872,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,Z6871,Z2753,Z2753⟩⟩,⟨⟨Z225,Z3828,Z225,Z225⟩,⟨Z1191,(R (R Z4912 u15 15) u79 79),Z1191,Z1191⟩,⟨Z2040,Z6210,Z2040,Z2040⟩,⟨Z2911,Z7080,Z2911,Z2911⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4098 u15 15) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1373 91),(R (R Z5023 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6466,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3090,(R (R Z7358 u30 30) u110 110),Z3090,Z3090⟩⟩,⟨⟨Z864,(R Z4434 u96 96),Z864,Z864⟩,⟨Z1594,(R Z5348 u96 96),Z1594,Z1594⟩,⟨Z2639,Z6702,Z2639,Z2639⟩,⟨Z3375,(R Z7574 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3642,(R Z7827 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R Z4780 u78 78),Z1114,Z1114⟩,⟨Z1944,Z6010,Z1944,Z1944⟩,⟨(R u117 Z2785 117),Z6934,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z281,Z3868,Z281,Z281⟩,⟨(R Z1229 u96 96),(R (R Z4934 u15 15) u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2073 112),(R Z6278 u110 110),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2943 121),(R (R Z7133 u30 30) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4120 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1393 91),(R (R Z5052 u15 15) u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2433 112),(R Z6518 u110 110),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3158,(R Z7407 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z915,Z4496,Z915,Z915⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨Z2673,Z6745,Z2673,Z2673⟩,⟨Z3422,(R (R Z7651 u30 30) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3692,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1132,(R (R Z4833 u78 78) u96 96),Z1132,Z1132⟩,⟨(R Z1975 u110 110),Z6074,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2833 117),(R Z7008 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3958,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4968 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2198,Z6342,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7171 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z599,(R Z4202 u96 96),Z599,Z599⟩,⟨Z1435,(R Z5125 u96 96),Z1435,Z1435⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6557 u30 30),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3237,(R Z7450 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z976 4),Z4610,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R Z5648 u96 96),Z1789,Z1789⟩,⟨Z2698,Z6782,Z2698,Z2698⟩,⟨Z3495,(R (R Z7693 u30 30) u110 110),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R Z7748 u30 30),(R u1 Z16 1)⟩,⟨(R u53 Z1027 53),Z4714,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z5807,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R Z6835 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3787,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1175,(R Z4895 u78 78),Z1175,Z1175⟩,⟨Z2018,Z6146,Z2018,Z2018⟩,⟨Z2896,(R Z7058 u30 30),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4056 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,(R (R Z4997 u15 15) u79 79),Z1330,Z1330⟩,⟨(R Z2267 u48 48),Z6422,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3052,(R Z7303 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4303,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5298,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2601,(R Z6650 u64 64),Z2601,Z2601⟩,⟨Z3325,(R Z7488 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7801,Z35⟩,⟨Z1095,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1095,Z1095⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5966,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2757 53),(R Z6877 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z250,Z3832,Z250,Z250⟩,⟨Z1202,(R (R Z4918 u15 15) u79 79),Z1202,Z1202⟩,⟨(R Z2054 u48 48),(R Z6230 u64 64),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2918 57),(R Z7103 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4102 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1377 91),(R (R Z5027 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6482,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3096,(R Z7373 u110 110),Z3096,Z3096⟩⟩,⟨⟨Z885,(R Z4458 u96 96),Z885,Z885⟩,⟨Z1612,Z5404,Z1612,Z1612⟩,⟨Z2658,(R Z6730 u64 64),Z2658,Z2658⟩,⟨Z3382,(R Z7601 u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3649,(R Z7837 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R Z4790 u78 78),Z1118,Z1118⟩,⟨Z1949,(R Z6026 u64 64),Z1949,Z1949⟩,⟨(R u117 Z2789 117),(R Z6958 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3876,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1233 u96 96),(R (R (R Z4939 u15 15) u79 79) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2176 106),Z6298,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2948 57),(R Z7148 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4146,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1412,(R (R Z5056 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u109 Z2441 109),(R Z6533 u30 30),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R Z3183 u30 30),(R Z7430 u110 110),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z940,Z4510,Z940,Z940⟩,⟨(R u106 Z1743 106),Z5583,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2678,(R Z6760 u110 110),Z2678,Z2678⟩,⟨Z3428,(R Z7659 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1140,(R Z4843 u78 78),Z1140,Z1140⟩,⟨Z1982,(R Z6086 u110 110),Z1982,Z1982⟩,⟨(R u117 Z2843 117),(R Z7015 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3982 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,(R (R Z4975 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2223,Z6358,Z2223,Z2223⟩,⟨(R u57 Z3000 57),(R Z7192 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4230,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1469 u30 30),Z5147,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6565 u30 30) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3246,(R Z7457 u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z984 4),Z4678,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,Z5657,Z1813,Z1813⟩,⟨Z2710,Z6787,Z2710,Z2710⟩,⟨Z3501,Z7703,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R Z7756 u30 30),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),Z4728,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),Z5855,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R Z6846 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3800,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1179,(R Z4902 u78 78),Z1179,Z1179⟩,⟨Z2025,(R Z6166 u64 64),Z2025,Z2025⟩,⟨Z2903,Z7070,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4072 u15 15) u79 79) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,(R (R Z5001 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u112 Z2274 112),(R Z6434 u110 110),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3075 u64 64),(R Z7316 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z784 u48 48),(R Z4370 u96 96),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5303,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2609,(R Z6670 u64 64),Z2609,Z2609⟩,⟨Z3351,(R Z7511 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3619,(R (R Z7814 u64 64) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1101 u30 30),(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1928,Z5982,Z1928,Z1928⟩,⟨(R u53 Z2761 53),(R Z6882 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z257,Z3854,Z257,Z257⟩,⟨Z1208,(R (R Z4923 u15 15) u79 79),Z1208,Z1208⟩,⟨Z2059,Z6246,Z2059,Z2059⟩,⟨(R u57 Z2927 57),(R Z7117 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4110 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1385 91),(R (R Z5044 u15 15) u79 79),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z6493 u30 30),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3100,(R Z7384 u110 110),Z3100,Z3100⟩⟩,⟨⟨Z897,(R Z4466 u96 96),Z897,Z897⟩,⟨(R (R Z1629 u30 30) u64 64),Z5409,(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩,⟨Z2662,Z6736,Z2662,Z2662⟩,⟨Z3388,(R Z7639 u110 110),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3675,(R Z7842 u64 64),(R u4 Z148 4)⟩,⟨Z1123,(R Z4798 u78 78),Z1123,Z1123⟩,⟨Z1962,Z6042,Z1962,Z1962⟩,⟨(R u53 Z2809 53),Z6976,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,Z3881,Z330,Z330⟩,⟨(R u57 Z1245 57),(R (R Z4946 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),(R Z6310 u30 30),(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R u57 Z2955 57),Z7160,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4174,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u27 27),Z5071,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2488 112),(R Z6541 u30 30),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R Z3206 u125 125),Z7435,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u91 Z948 91),Z4540,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1761,(R Z5624 u96 96),Z1761,Z1761⟩,⟨Z2683,Z6767,Z2683,Z2683⟩,⟨Z3470,(R Z7677 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3743,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R Z4848 u78 78),Z1153,Z1153⟩,⟨Z1998,Z6106,Z1998,Z1998⟩,⟨(R u117 Z2847 117),(R Z7026 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4002 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1310 u30 30),(R (R (R Z4979 u15 15) u79 79) u96 96),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2233,Z6377,Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z7220,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z656,Z4242,Z656,Z656⟩,⟨Z1474,Z5186,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6589,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3263 u125 125),Z7466,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u4 Z990 4),Z4686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,Z5693,Z1817,Z1817⟩,⟨Z2716,(R Z6792 u64 64),Z2716,Z2716⟩,⟨Z3527,(R Z7711 u64 64),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R Z7734 u30 30),(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),Z4697,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5698,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),Z6818,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3775,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1162,(R Z4873 u78 78),Z1162,Z1162⟩,⟨Z2007,Z6126,Z2007,Z2007⟩,⟨(R Z2881 u64 64),(R Z7036 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4038 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R (R (R Z4987 u15 15) u79 79) u96 96),Z1317,Z1317⟩,⟨(R Z2239 u105 105),Z6394,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7280,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z4270,Z665,Z665⟩,⟨(R Z1496 u125 125),Z5207,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2576,Z6622,Z2576,Z2576⟩,⟨(R u112 Z3302 112),(R Z7478 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3587,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),Z5866,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R Z6862 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1184,(R (R (R Z4908 u15 15) u79 79) u96 96),Z1184,Z1184⟩,⟨Z2030,(R Z6193 u30 30),Z2030,Z2030⟩,⟨Z2908,Z7076,Z2908,Z2908⟩⟩,⟨⟨Z461,(R (R Z4086 u15 15) u79 79),Z461,Z461⟩,⟨(R u91 Z1368 91),(R (R Z5009 u15 15) u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2282 106),(R Z6454 u30 30),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3085,(R Z7342 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z843 65),Z4414,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,Z5311,Z1568,Z1568⟩,⟨Z2634,(R Z6690 u110 110),Z2634,Z2634⟩,⟨Z3359,(R (R Z7530 u30 30) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7821,Z88⟩,⟨Z1108,(R Z4767 u78 78),Z1108,Z1108⟩,⟨Z1938,Z5998,Z1938,Z1938⟩,⟨(R u117 Z2782 117),Z6902,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z277,Z3862,Z277,Z277⟩,⟨Z1218,(R (R Z4931 u15 15) u79 79),Z1218,Z1218⟩,⟨(R u112 Z2070 112),Z6266,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2934 121),(R Z7128 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4116 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1390 91),(R (R Z5049 u15 15) u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R u109 Z2429 109) 112),Z6509,(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7393 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z911,Z4478,Z911,Z911⟩,⟨(R u1 Z1666 1),(R Z5519 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,Z6741,Z2668,Z2668⟩,⟨Z3417,(R (R Z7648 u30 30) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3689,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,(R (R Z4827 u78 78) u96 96),Z1128,Z1128⟩,⟨(R Z1972 u110 110),(R Z6061 u30 30),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2820 53),(R Z6995 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3930,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R (R Z4951 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6330,Z2189,Z2189⟩,⟨(R u121 Z2977 121),(R Z7168 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4188,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1424 91),Z5111,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2499 112),(R Z6550 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R Z3233 u64 64),(R Z7446 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z966,Z4598,Z966,Z966⟩,⟨Z1782,(R Z5645 u96 96),Z1782,Z1782⟩,⟨Z2694,Z6777,Z2694,Z2694⟩,⟨Z3489,(R Z7687 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,(R (R Z7740 u30 30) u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),Z4706,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),Z5746,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z6828 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3783,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,(R Z4891 u78 78),Z1169,Z1169⟩,⟨Z2012,Z6138,Z2012,Z2012⟩,⟨Z2892,Z7053,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4050 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R (R Z4991 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2252,(R Z6409 u30 30),Z2252,Z2252⟩,⟨(R u121 Z3039 121),Z7295,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z770,Z4294,Z770,Z770⟩,⟨Z1533,(R Z5246 u96 96),Z1533,Z1533⟩,⟨Z2585,(R Z6638 u110 110),Z2585,Z2585⟩,⟨Z3317,(R (R Z7485 u64 64) u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R (R Z7793 u64 64) u110 110),(R u65 Z32 65)⟩,⟨Z1077,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1077,Z1077⟩,⟨(R u117 Z1903 117),Z5954,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),Z6872,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,Z3829,Z228,Z228⟩,⟨Z1197,(R (R Z4915 u15 15) u79 79),Z1197,Z1197⟩,⟨(R Z2051 u48 48),Z6214,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2914 57),(R Z7081 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4099 u15 15) u79 79),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1374 91),(R (R Z5024 u15 15) u79 79),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6470,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3091,(R (R Z7361 u30 30) u64 64),Z3091,Z3091⟩⟩,⟨⟨Z871,(R Z4446 u96 96),Z871,Z871⟩,⟨(R u91 Z1597 91),(R Z5351 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2645,(R Z6710 u64 64),Z2645,Z2645⟩,⟨Z3376,(R Z7577 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3644,(R (R Z7829 u64 64) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,(R (R Z4786 u78 78) u96 96),Z1115,Z1115⟩,⟨Z1945,(R Z6014 u110 110),Z1945,Z1945⟩,⟨(R u117 Z2786 117),Z6935,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3873,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1230 u96 96),(R (R Z4935 u15 15) u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2076 112),Z6282,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z7136 u30 30) u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u4 Z560 4),Z4122,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,(R (R Z5053 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u112 Z2435 112),Z6522,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7410 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z916,Z4498,Z916,Z916⟩,⟨(R Z1734 u42 42),Z5574,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2674,Z6746,Z2674,Z2674⟩,⟨Z3424,Z7654,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,(R (R Z4834 u78 78) u96 96),Z1134,Z1134⟩,⟨(R Z1976 u110 110),Z6077,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2834 117),Z7009,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4970 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,(R Z6346 u64 64),Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R Z7184 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4206,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1436,(R Z5126 u96 96),Z1436,Z1436⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6558 u30 30),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3242,(R Z7451 u30 30),Z3242,Z3242⟩⟩,⟨⟨(R u4 Z978 4),Z4614,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,(R Z5650 u96 96),Z1790,Z1790⟩,⟨Z2699,(R Z6783 u30 30),Z2699,Z2699⟩,⟨Z3496,(R (R Z7696 u30 30) u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R Z7750 u30 30) u110 110),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),Z4718,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),Z5808,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R Z6838 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1176,(R Z4897 u78 78),Z1176,Z1176⟩,⟨Z2021,Z6150,Z2021,Z2021⟩,⟨Z2898,(R Z7064 u110 110),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4058 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R (R Z4998 u15 15) u79 79),Z1331,Z1331⟩,⟨(R (R Z2268 u42 42) u48 48),Z6425,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3072,Z7304,Z3072,Z3072⟩⟩,⟨⟨(R (R Z781 u15 15) u48 48),Z4306,(R (R Z781 u15 15) u48 48),(R (R Z781 u15 15) u48 48)⟩,⟨(R Z1548 u96 96),Z5299,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2602,Z6654,Z2602,Z2602⟩,⟨Z3331,Z7501,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3615,Z7805,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1097 u30 30),(R (R (R Z4747 u15 15) u78 78) u79 79),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5970,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2758 53),(R Z6878 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z251,Z3833,Z251,Z251⟩,⟨Z1203,(R (R Z4919 u15 15) u79 79),Z1203,Z1203⟩,⟨(R Z2055 u48 48),Z6234,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2920 57),Z7107,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4104 u15 15) u79 79),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1379 91),(R (R Z5028 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,Z6486,Z2368,Z2368⟩,⟨Z3097,(R Z7376 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z887,(R Z4462 u96 96),Z887,Z887⟩,⟨Z1614,Z5405,Z1614,Z1614⟩,⟨Z2659,Z6732,Z2659,Z2659⟩,⟨Z3384,(R Z7604 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3651,(R Z7838 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1119,(R Z4793 u78 78),Z1119,Z1119⟩,⟨Z1951,Z6030,Z1951,Z1951⟩,⟨Z2805,Z6965,Z2805,Z2805⟩⟩,⟨⟨Z323,Z3877,Z323,Z323⟩,⟨(R Z1234 u96 96),(R (R Z4940 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2177 106),Z6302,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2950 57),Z7150,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4154,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1413,Z5057,Z1413,Z1413⟩,⟨(R u112 Z2485 112),(R Z6534 u30 30),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3197,Z7432,Z3197,Z3197⟩⟩,⟨⟨(R Z941 u27 27),Z4520,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1746 106),(R Z5596 u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2679,Z6762,Z2679,Z2679⟩,⟨Z3441,(R Z7663 u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1141,(R Z4844 u78 78),Z1141,Z1141⟩,⟨Z1984,Z6094,Z1984,Z1984⟩,⟨(R u117 Z2844 117),(R Z7018 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3984 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1290,(R (R Z4976 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2224,(R Z6361 u30 30),Z2224,Z2224⟩,⟨(R u57 Z3001 57),Z7196,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4234,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1470 u30 30),Z5179,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6566 u30 30) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3258 u125 125),(R Z7460 u64 64),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u4 Z986 4),Z4681,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,Z5658,Z1814,Z1814⟩,⟨Z2713,(R Z6789 u110 110),Z2713,Z2713⟩,⟨Z3503,(R Z7704 u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R Z7757 u30 30),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),Z4730,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z5856,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3801,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1180,(R Z4903 u78 78),Z1180,Z1180⟩,⟨Z2026,Z6170,Z2026,Z2026⟩,⟨Z2904,Z7071,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4076 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,(R (R Z5003 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u112 Z2275 112),Z6442,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3077 u64 64),(R Z7328 u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4386,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1553,Z5304,Z1553,Z1553⟩,⟨Z2610,(R Z6674 u110 110),Z2610,Z2610⟩,⟨Z3352,(R Z7512 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,(R Z7816 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1102 u30 30),(R Z4757 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1931,Z5986,Z1931,Z1931⟩,⟨(R u53 Z2762 53),(R Z6883 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z264,Z3858,Z264,Z264⟩,⟨Z1209,(R (R (R Z4924 u15 15) u79 79) u96 96),Z1209,Z1209⟩,⟨(R u112 Z2064 112),Z6250,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2928 57),(R Z7118 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4112 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1386 91),(R (R Z5045 u15 15) u79 79),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2401,(R Z6494 u30 30),Z2401,Z2401⟩,⟨Z3101,(R Z7387 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z899,(R Z4467 u96 96),Z899,Z899⟩,⟨(R (R Z1630 u30 30) u64 64),Z5411,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2663,Z6737,Z2663,Z2663⟩,⟨Z3390,Z7641,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3677,(R (R Z7845 u64 64) u110 110),(R u4 Z149 4)⟩,⟨Z1124,(R Z4815 u78 78),Z1124,Z1124⟩,⟨Z1963,Z6046,Z1963,Z1963⟩,⟨(R u53 Z2810 53),(R Z6978 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3882,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1253 57),(R (R Z4947 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z6314,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R u121 Z2973 121),Z7161,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4175,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1419 u27 27),Z5072,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R u112 Z2489 112),(R Z6542 u30 30),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R (R Z3207 u110 110) u125 125),Z7438,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨(R u91 Z952 91),Z4542,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1765,(R Z5640 u96 96),Z1765,Z1765⟩,⟨Z2684,Z6768,Z2684,Z2684⟩,⟨Z3471,(R Z7681 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3749,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1156,(R Z4855 u78 78),Z1156,Z1156⟩,⟨Z2000,Z6110,Z2000,Z2000⟩,⟨(R u117 Z2848 117),(R Z7030 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4026 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1311 u30 30),(R (R (R Z4980 u15 15) u79 79) u96 96),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2235,Z6378,Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R Z7228 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,Z4246,Z657,Z657⟩,⟨Z1475,Z5188,Z1475,Z1475⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6594,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u112 Z3293 112),(R Z7470 u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u68 Z999 68),Z4689,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z5694,Z1818,Z1818⟩,⟨Z2717,(R Z6796 u30 30),Z2717,Z2717⟩,⟨Z3528,(R Z7719 u110 110),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34191 ok34191)
