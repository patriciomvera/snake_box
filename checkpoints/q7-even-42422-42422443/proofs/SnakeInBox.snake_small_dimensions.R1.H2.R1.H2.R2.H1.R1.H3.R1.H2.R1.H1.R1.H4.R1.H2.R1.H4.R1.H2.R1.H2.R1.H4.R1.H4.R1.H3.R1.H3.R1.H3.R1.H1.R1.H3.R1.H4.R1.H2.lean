import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s40739 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 113643491687329514818043960) (lf 8117414146134136815628) (lf 155653)) (node (lf 1297054836503805968) (lf 125353386082332) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 94905178124558541550665754) (lf 116559910174766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191309338) (lf 9150621013826612281444) (lf 12765696388745191309338) (lf 12765696388745191309338))) (node (node (lf 1384601) (lf 3244301) (lf 8117288049742616723476) (lf 1384601)) (node (lf 11879653543) (lf 13825531982) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 12214435894) (lf 1613893) (lf 1613893)) (node (lf 6510321753) (lf 1130524462681915412) (lf 6510321753) (lf 6510321753))) (node (node (lf 1812111379) (lf 3506487) (lf 8117414153830718210074) (lf 1812111379)) (node (lf 105015240155307) (lf 1035951068658057312) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132458688525) (lf 15435874380) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712016101) (lf 1022418281623388198) (lf 16712016101) (lf 16712016101))) (node (node (lf 12416458905) (lf 3424613) (lf 8560081975002093977638) (lf 12416458905)) (node (lf 103916265447589) (lf 1026938369496236060) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 1135026961187029068) (lf 119311307415701) (lf 119311307415701)) (node (lf 1958065) (lf 1044959922884509788) (lf 1958065) (lf 1958065)))) (node (node (node (lf 1335431) (lf 2072827) (lf 6124994650483552600078) (lf 1335431)) (node (lf 8338730055520019054755) (lf 810743599364210734) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1548349) (lf 9150548926545760272430) (lf 1548349) (lf 1548349)) (node (lf 51133398294605) (lf 828739303894351884) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 13624369291) (lf 3277079) (lf 7969840197942238478356) (lf 13624369291)) (node (lf 12550774955) (lf 15301927012) (lf 12550774955) (lf 12550774955)) (node (lf 1026937276696404100) (lf 8265096208204882935862) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 827491) (lf 1044959918186889238) (lf 827491) (lf 827491))) (node (node (lf 29139004465171) (lf 3547567) (lf 7010510433512864399392) (lf 29139004465171)) (node (lf 1450033) (lf 927836086473162780) (lf 1450033) (lf 1450033)) (node (lf 1695943) (lf 125358553464916) (lf 1695943) (lf 1695943)) (node (lf 811051) (lf 1130511270421233712) (lf 811051) (lf 811051))) (node (node (lf 120409073868939) (lf 3285391) (lf 7969849220534656024624) (lf 120409073868939)) (node (lf 93696104730989123407855654) (lf 6715398563727063498796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384967) (lf 9371927887421373104206) (lf 14564384967) (lf 14564384967)) (node (lf 2023651) (lf 7010429357724455305228) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1613957) (lf 8523800687) (lf 8117315068041846112270) (lf 1613957)) (node (lf 8412526037914533249156) (lf 954862085975212084) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1135011022429913260) (lf 9371783757939645825076) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709890978005) (lf 1022407284896333838) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 1171471) (lf 3195173) (lf 7305631311597431685142) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 123154228576332) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 12482871354) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062977070778040484) (lf 1130493677161185312) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 954862087250813060) (lf 3539277) (lf 7969840204539308245024) (lf 954862087250813060)) (node (lf 3691421747) (lf 12482723868) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 138553095848026) (lf 5839167571) (lf 5839167571)) (node (lf 9224444023323630321834) (lf 990893081346408504) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 51129505521677) (lf 3441021) (lf 8117459212916736180292) (lf 51129505521677)) (node (lf 9076653869361651925142) (lf 119858310889516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 8412724220483030745172) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566517) (lf 7969687071156861091852) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 335897) (lf 3293443) (lf 6125012668180596998164) (lf 335897)) (node (lf 8486285992611741450374) (lf 1144014369970962486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325179) (lf 8412670159695316156468) (lf 17114325179) (lf 17114325179)) (node (lf 1843415) (lf 720657310883774484) (lf 1843415) (lf 1843415))) (node (node (lf 3288473615) (lf 3506479) (lf 8117288053041151606810) (lf 3288473615)) (node (lf 8707709976289488486564) (lf 1144030862511161428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012101) (lf 9371873833230728282170) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 1044959918857977888) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214797335) (lf 3178841) (lf 6789149506826970382372) (lf 2214797335)) (node (lf 1482805) (lf 125351037075484) (lf 1482805) (lf 1482805)) (node (lf 51133264076869) (lf 139654889193596) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449927759) (lf 972881979761164350) (lf 7449927759) (lf 7449927759))) (node (node (lf 1319055) (lf 98959536390149) (lf 1319055) (lf 1319055)) (node (lf 136901614297269) (lf 9298167914032467279916) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043033) (lf 8486529212276024311894) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 7010510422517748121612) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 155659) (lf 136904835801273) (lf 8117540246923703418892) (lf 155659)) (node (lf 15100813465) (lf 139646903238684) (lf 15100813465) (lf 15100813465)) (node (lf 105016045559987) (lf 126455514972206) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832853195) (lf 124805710831654) (lf 14832853195) (lf 14832853195))) (node (node (lf 1138699) (lf 3211535) (lf 6789149498030877360148) (lf 1138699)) (node (lf 12416524453) (lf 14362001413) (lf 12416524453) (lf 12416524453)) (node (lf 55531042054213) (lf 119858981978166) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401323098144) (lf 1022408384944848918) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 5570224147) (lf 3227961) (lf 8560262112390119358490) (lf 5570224147)) (node (lf 105015240155279) (lf 1035953267547095140) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124496039062568972) (lf 116562057658446) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712016073) (lf 1022421580158320678) (lf 16712016073) (lf 16712016073))) (node (node (lf 1269787) (lf 3359079) (lf 7969822193439333613606) (lf 1269787)) (node (lf 846777897163571364) (lf 1135026961187029020) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 972894631594852500) (lf 1135030259721961548) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 130857723297968) (lf 6493893502061884063756) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 1597579) (lf 2072701) (lf 5903651735997144842254) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 954858787440328750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064438813) (lf 8412724199592309817390) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398229021) (lf 1022424876948422668) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 24740957921293) (lf 3244315) (lf 7969849205141493235732) (lf 24740957921293)) (node (lf 11745452171) (lf 16644087928) (lf 11745452171) (lf 11745452171)) (node (lf 56630687948871) (lf 8486466144289054965814) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 1022408385213284378) (lf 1876195) (lf 1876195))) (node (node (lf 83417800140907063963435012) (lf 3260741) (lf 6936768493214165762080) (lf 83417800140907063963435012)) (node (lf 1369121227842879504) (lf 11677319196) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040714383) (lf 139652204838996) (lf 16040714383) (lf 16040714383)) (node (lf 1941731) (lf 1130524464560963632) (lf 1941731) (lf 1941731))) (node (node (lf 33537319477275) (lf 3424627) (lf 8560136028093227171896) (lf 33537319477275)) (node (lf 101717107957911) (lf 8264952087519248678956) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 9298185947122674466894) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 8559955859918876213260) (lf 2056403) (lf 2056403)))) (node (node (node (lf 319495) (lf 17114783935) (lf 7010609502809062080526) (lf 319495)) (node (lf 56628003266595) (lf 981883683873701940) (lf 56628003266595) (lf 56628003266595)) (node (lf 1564735) (lf 117659824472116) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520916) (lf 1022418280012775438) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 9961593089371192508422) (lf 3162407) (lf 8117315072439892623382) (lf 9961593089371192508422)) (node (lf 103915460059301) (lf 126452897726540) (lf 103915460059301) (lf 103915460059301)) (node (lf 4899528773) (lf 119859250413626) (lf 4899528773) (lf 4899528773)) (node (lf 65427989127207) (lf 1022418281220735008) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 84023517546404981246148614) (lf 3457359) (lf 7305766425083811184672) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 14362001436) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 136354475212896) (lf 6107586627) (lf 6107586627)) (node (lf 7315693613) (lf 1130507972691607612) (lf 7315693613) (lf 7315693613))) (node (node (lf 51131384569877) (lf 3359103) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515577) (lf 136350985551916) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 9298194957620464107604) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 6493974566855176880140) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1106053) (lf 3482023) (lf 7010456383720266088468) (lf 1106053)) (node (lf 1384489) (lf 102259682131973) (lf 1384489) (lf 1384489)) (node (lf 17114325167) (lf 8265123228703135580212) (lf 17114325167) (lf 17114325167)) (node (lf 14698602703) (lf 1022408384810631188) (lf 14698602703) (lf 14698602703))) (node (node (lf 9731956877) (lf 3244337) (lf 7969741122048971030554) (lf 9731956877)) (node (lf 8707709976289488437388) (lf 1035945571099918422) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 9371927876426256826426) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 1022420480512458788) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3825410069) (lf 3359067) (lf 7010555471708161441828) (lf 3825410069)) (node (lf 33538661720085) (lf 139646433067036) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 981901273039798348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449731119) (lf 1022435875822960708) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269911) (lf 229381) (lf 1269911) (lf 1269911)) (node (lf 136901614280857) (lf 9150395804158429397038) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762026649) (lf 8486511200076538052698) (lf 136903762026649) (lf 136903762026649)) (node (lf 17114783959) (lf 6936768482219049484300) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 548899) (lf 1121531562716496056) (lf 6124985643284297842702) (lf 548899)) (node (lf 2617548835) (lf 11543085061) (lf 2617548835) (lf 2617548835)) (node (lf 103916399583387) (lf 981880382318805038) (lf 103916399583387) (lf 103916399583387)) (node (lf 14698504347) (lf 1022399588180606988) (lf 14698504347) (lf 14698504347))) (node (node (lf 9597722763) (lf 3178773) (lf 7969786154746709934100) (lf 9597722763)) (node (lf 15637881001) (lf 14630821978) (lf 15637881001) (lf 15637881001)) (node (lf 97926681115943859833552900) (lf 136351656640566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843417) (lf 1022420479572934678) (lf 1843417) (lf 1843417))) (node (node (lf 14161191059) (lf 3391803) (lf 6789140497428692369440) (lf 14161191059)) (node (lf 96218744414351) (lf 1144039658738401380) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 125358150811726) (lf 1695823) (lf 1695823)) (node (lf 893027) (lf 1022435873809694758) (lf 893027) (lf 893027))) (node (node (lf 10404224881745549475850) (lf 3211625) (lf 7231979452087373643814) (lf 10404224881745549475850)) (node (lf 846777897163456660) (lf 1135030259721961500) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106488855) (lf 7896161339924160348238) (lf 48934106488855) (lf 48934106488855)) (node (lf 974947) (lf 8117206980551277395980) (lf 974947) (lf 974947)))) (node (node (node (lf 7158066364012550996100) (lf 8389369917) (lf 8117261024846317568014) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 1008901983103090734) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570810925) (lf 9371972905825460846638) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555767837) (lf 1022435872064864268) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 81000833945388945089052676) (lf 3522845) (lf 7010456384819777716246) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 16912539772) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768226848774) (lf 8412724203990356328502) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 1130506870898262042) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371656237060) (lf 3260743) (lf 7010591498306157215776) (lf 83418980840616371656237060)) (node (lf 97318524526737) (lf 954862082686615580) (lf 97318524526737) (lf 97318524526737)) (node (lf 1695945) (lf 126458199326806) (lf 1695945) (lf 1695945)) (node (lf 1958115) (lf 1022421581366280248) (lf 1958115) (lf 1958115))) (node (node (lf 51129237069845) (lf 3424633) (lf 7231979464182001549372) (lf 51129237069845)) (node (lf 101717107859607) (lf 102266124582956) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650887) (lf 8412679184486756958292) (lf 16577650887) (lf 16577650887)) (node (lf 1728691) (lf 7969669056758351577100) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1368199) (lf 8523849825) (lf 7969876223440722624526) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 1144013270325116980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216672815) (lf 126455917625396) (lf 69823216672815) (lf 69823216672815)) (node (lf 138553297944788) (lf 1022425976594284558) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 11745239183) (lf 3309863) (lf 8117423158830949711894) (lf 11745239183)) (node (lf 97318390243469) (lf 1008919575289135182) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028805) (lf 136351925076026) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 1130507970812559392) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 118209782161559) (lf 3473749) (lf 7305793446681575456800) (lf 118209782161559)) (node (lf 12148170915) (lf 15435874332) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 136354743648356) (lf 14295916691) (lf 14295916691)) (node (lf 1941733) (lf 1022435875286089788) (lf 1941733) (lf 1941733))) (node (node (lf 10805797015) (lf 3473791) (lf 10805797015) (lf 10805797015)) (node (lf 11511025036863824265240) (lf 1008900880974053420) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297584074776) (lf 9372081013107238862932) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147447) (lf 7231844329804901122060) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1646727) (lf 3178761) (lf 6125039689778361270292) (lf 1646727)) (node (lf 7046766631) (lf 1135009369605242938) (lf 7046766631) (lf 7046766631)) (node (lf 5570617411) (lf 8412724202890844700724) (lf 5570617411) (lf 5570617411)) (node (lf 1794255) (lf 1022420479438716948) (lf 1794255) (lf 1794255))) (node (node (lf 10805715085) (lf 3391797) (lf 7969786158045244817434) (lf 10805715085)) (node (lf 34637904994319) (lf 1008926172358901850) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198019) (lf 9371972912422530613306) (lf 13893198019) (lf 13893198019)) (node (lf 13282196222757367775272) (lf 1022425978070679588) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5973155865) (lf 3490139) (lf 7969822192339821985828) (lf 5973155865)) (node (lf 93091568025196665124454420) (lf 981901273039798300) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 1117009263874179148) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1958063) (lf 1044959921273897028) (lf 1958063) (lf 1958063))) (node (node (lf 12819030159) (lf 9060319260) (lf 12819030159) (lf 12819030159)) (node (lf 9150418326558640242840) (lf 9297978763947629002798) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9150593986187843240088) (lf 9371981937213971415130) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16577650871) (lf 7010591487311040937996) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 1024123) (lf 7969660050658608447502) (lf 1335429)) (node (lf 11476967587) (lf 954857687928700972) (lf 11476967587) (lf 11476967587)) (node (lf 9224227824150620029082) (lf 9298086850338686091310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 1130491476795719692) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 10403045515) (lf 3293461) (lf 8117396136133673811988) (lf 10403045515)) (node (lf 3154468899) (lf 15033475168) (lf 3154468899) (lf 3154468899)) (node (lf 954873085387358340) (lf 1008906378532192310) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123709890961569) (lf 1022425977131155478) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 12013756563) (lf 3522875) (lf 7305649331493499338784) (lf 12013756563)) (node (lf 8781442908838841073806) (lf 1144052852743716988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920480632667160590) (lf 139651802185806) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 909411) (lf 1022418282294476848) (lf 909411) (lf 909411))) (node (node (lf 12550627467) (lf 3391851) (lf 8117396151526836600880) (lf 12550627467)) (node (lf 34638441930775) (lf 1117019159478976540) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511405016791359471638) (lf 8043744299713359953998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811059) (lf 6124985642184786214924) (lf 811059) (lf 811059)))) (node (node (node (lf 565253) (lf 139105000063164) (lf 7010483402019495477262) (lf 565253)) (node (lf 125906229469349) (lf 837768490630152197) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021045) (lf 102266661453876) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718556749) (lf 1022398488803180558) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 774698310208405636) (lf 3277089) (lf 6125039690877872898070) (lf 774698310208405636)) (node (lf 90671650296583557193433100) (lf 17046757502) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023044291) (lf 9150611981338590085174) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 1022438072027676698) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 810731505810817156) (lf 3391821) (lf 8560118000500578123808) (lf 810731505810817156)) (node (lf 11879686313) (lf 1135006070465789980) (lf 11879686313) (lf 11879686313)) (node (lf 1843401) (lf 123159932829786) (lf 1843401) (lf 1843401)) (node (lf 1859787) (lf 1022435875017654328) (lf 1859787) (lf 1859787))) (node (node (lf 18143888187405) (lf 3219847) (lf 8117450201319434911804) (lf 18143888187405)) (node (lf 105015642742935) (lf 11543347244) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 9371909876321398472788) (lf 1777753) (lf 1777753)) (node (lf 8121131093) (lf 6493947545257412608012) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 598021) (lf 211114689232992) (lf 7010438369321756573716) (lf 598021)) (node (lf 100617059360931) (lf 981884783385329718) (lf 100617059360931) (lf 100617059360931)) (node (lf 12819325111) (lf 981883680853688372) (lf 12819325111) (lf 12819325111)) (node (lf 17114603739) (lf 1130524462279262222) (lf 17114603739) (lf 17114603739))) (node (node (lf 7600842263877932630150) (lf 3506477) (lf 6789122479731647971354) (lf 7600842263877932630150)) (node (lf 130304812884133) (lf 1026937272199315540) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270279) (lf 1116994970222952506) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1022435873407041568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14429905047) (lf 3408215) (lf 8117540257918819696672) (lf 14429905047)) (node (lf 12282388627) (lf 116553870311452) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 138553901154406) (lf 14698569923) (lf 14698569923)) (node (lf 15906676909) (lf 1130524465366270012) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805764239) (lf 3244417) (lf 10805764239) (lf 10805764239)) (node (lf 11511308765289750265880) (lf 9371900847131911159852) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441764505) (lf 8412724221582542372950) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986798679) (lf 8560009903114404757516) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1646725) (lf 3293449) (lf 7010483405318030360596) (lf 1646725)) (node (lf 3825606697) (lf 1089612) (lf 3825606697) (lf 3825606697)) (node (lf 13624729795) (lf 9371981916323250487348) (lf 13624729795) (lf 13624729795)) (node (lf 2089175) (lf 1022425976996937748) (lf 2089175) (lf 2089175))) (node (node (lf 1319057) (lf 3522869) (lf 7969822186842263846938) (lf 1319057)) (node (lf 34637770711055) (lf 1144034161180262490) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504331) (lf 14362001484) (lf 14698504331) (lf 14698504331)) (node (lf 16712016103) (lf 1130524463755657252) (lf 16712016103) (lf 16712016103))) (node (node (lf 14563877015) (lf 3490145) (lf 8117423166527531106340) (lf 14563877015)) (node (lf 101716973740181) (lf 1117009263874179100) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330785989) (lf 1035945568885194828) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114718383) (lf 1044959921408114758) (lf 17114718383) (lf 17114718383))) (node (node (lf 855771900466610318) (lf 117656804573212) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 34638710399003) (lf 8264979110216524578862) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 9371972933313251541088) (lf 1794139) (lf 1794139)) (node (lf 8121032793) (lf 7010609501709550452748) (lf 8121032793) (lf 8121032793)))))) (node (node (node (node (node (lf 286725) (lf 136905775456473) (lf 7231979437793722482700) (lf 286725)) (node (lf 10625756950164750401552) (lf 126452897726492) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 94905178124558541550600218) (lf 117659421818926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584816600607743361050) (lf 9371981942711529554020) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1646745) (lf 3260685) (lf 6125057704176870785044) (lf 1646745)) (node (lf 12416524455) (lf 14227767301) (lf 12416524455) (lf 12416524455)) (node (lf 42336097181763) (lf 113261912113206) (lf 42336097181763) (lf 42336097181763)) (node (lf 53332555800609) (lf 1044959918052671508) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 3422724115) (lf 3522871) (lf 7969849208440028119066) (lf 3422724115)) (node (lf 97318524510351) (lf 1135030260326170720) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458639373) (lf 16643981388) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638241481) (lf 1130504672680280102) (lf 15638241481) (lf 15638241481))) (node (node (lf 14563942553) (lf 3457381) (lf 6936804525309719674918) (lf 14563942553)) (node (lf 103916265447573) (lf 1035945568885194780) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330671253) (lf 1144034160575987788) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941737) (lf 5460875833932270125068) (lf 1941737) (lf 1941737)))) (node (node (node (lf 1597575) (lf 2089211) (lf 6936651389728249266190) (lf 1597575)) (node (lf 1351717) (lf 11677319173) (lf 1351717) (lf 1351717)) (node (lf 33539064504365) (lf 8265123225404600696878) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605909) (lf 1022418279878557708) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7453250302387237781643) (lf 3293463) (lf 8117414150532183326740) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 15436128358) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 9298113876334496874550) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1022405086678351898) (lf 843875) (lf 843875))) (node (node (lf 29139004497941) (lf 3178821) (lf 7969741125347505913888) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 954857684640038940) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714439) (lf 126458065109076) (lf 16040714439) (lf 16040714439)) (node (lf 614443) (lf 1022435874480783408) (lf 614443) (lf 614443))) (node (node (lf 981886983751221386) (lf 3482023) (lf 8117423173124600873008) (lf 981886983751221386)) (node (lf 93696104703966975552176150) (lf 95669054717996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577667287) (lf 9298167932724164952142) (lf 16577667287) (lf 16577667287)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1105927) (lf 8523735103) (lf 7969786151448175050766) (lf 1105927)) (node (lf 8412526040113556504708) (lf 954862082686615559) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 138551150198964) (lf 12080218164) (lf 138551150198964) (lf 138551150198964)) (node (lf 139103322218715) (lf 1022408384407977998) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 43433863553039) (lf 3227941) (lf 7969714098252183502870) (lf 43433863553039)) (node (lf 97318390292645) (lf 123154362794060) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489772093574) (lf 113262180548666) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1044961022799544484) (lf 1022408385615937568) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1237015) (lf 3359055) (lf 8117414157129253093408) (lf 1237015)) (node (lf 3959857203) (lf 622620) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 139652607492186) (lf 6107603027) (lf 6107603027)) (node (lf 1941613) (lf 1130524465097834552) (lf 1941613) (lf 1941613))) (node (node (lf 51131384602653) (lf 3473789) (lf 51131384602653) (lf 51131384602653)) (node (lf 9076626847213796245654) (lf 123156845821996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 8486511196778003169364) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852564565) (lf 8117261023746805940236) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 598041) (lf 3326211) (lf 6493947549655459119124) (lf 598041)) (node (lf 8486322021408760414342) (lf 12482723845) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 9371900851529957670964) (lf 12819292335) (lf 12819292335)) (node (lf 17114603727) (lf 1022405086275698708) (lf 17114603727) (lf 17114603727))) (node (node (lf 2214731789) (lf 3522863) (lf 6125057707475405668378) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 1008923973335646294) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777865) (lf 9371900854828492554298) (lf 1777865) (lf 1777865)) (node (lf 9076870067985174806694) (lf 1022408385884373028) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3825410071) (lf 3211609) (lf 6936723459416915230756) (lf 3825410071)) (node (lf 33538930286629) (lf 126450682920988) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076821) (lf 1135020364117164108) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449927727) (lf 1022435875420307518) (lf 7449927727) (lf 7449927727))) (node (node (lf 1564833) (lf 98964972404764) (lf 1564833) (lf 1564833)) (node (lf 136901614297257) (lf 9372062976718496792620) (lf 136901614297257) (lf 136901614297257)) (node (lf 136904298930389) (lf 9150611998930776129622) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130775) (lf 7231871351402665394188) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 286731) (lf 136905708339416) (lf 8560262104693537964044) (lf 286731)) (node (lf 15100813457) (lf 139647037456412) (lf 15100813457) (lf 15100813457)) (node (lf 105016045559979) (lf 136351119769646) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853147) (lf 124807724097604) (lf 14832853147) (lf 14832853147))) (node (node (lf 1006739467) (lf 3244303) (lf 7010510426915794632724) (lf 1006739467)) (node (lf 15637749925) (lf 14362386518) (lf 15637749925) (lf 15637749925)) (node (lf 55531042086981) (lf 123157516910646) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305049) (lf 1130494776001740822) (lf 15101305049) (lf 15101305049))) (node (node (lf 10134659219) (lf 3277113) (lf 8560280126788628873242) (lf 10134659219)) (node (lf 131404458762415) (lf 1035953267681312868) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124504285601153036) (lf 117661569302606) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712016041) (lf 1130507971215212582) (lf 16712016041) (lf 16712016041))) (node (node (lf 32437539397651) (lf 3408231) (lf 8560118003799113007142) (lf 32437539397651)) (node (lf 846777897163571348) (lf 1026943867054456860) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 990909030104334484) (lf 1144037459110920268) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958563) (lf 6789041407241773760524) (lf 958563) (lf 958563)))) (node (node (node (lf 1335443) (lf 8389566573) (lf 6125012664882062114830) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 963865986695086126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860077) (lf 8486511175887282241582) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605853) (lf 1130511268005314572) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 42333143965709) (lf 3375389) (lf 8117423157731438084116) (lf 42333143965709)) (node (lf 12550758563) (lf 16644104312) (lf 12550758563) (lf 12550758563)) (node (lf 98530627489893313900199942) (lf 9150548930943806783542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1022413882771505178) (lf 1892579) (lf 1892579))) (node (node (lf 83418980732527781374738436) (lf 3293509) (lf 7010555469509138186272) (lf 83418980732527781374738436)) (node (lf 1369121227842846736) (lf 963865983540641820) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 13893198023) (lf 119861129461846) (lf 13893198023) (lf 13893198023)) (node (lf 2056429) (lf 1044959919931719728) (lf 2056429) (lf 2056429))) (node (node (lf 51129505521691) (lf 3473779) (lf 7969849224932702535736) (lf 51129505521691)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 9298194954321929224270) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 5903633720499123699724) (lf 2056371) (lf 2056371)))) (node (node (node (lf 581639) (lf 17114718399) (lf 8117414147233648443406) (lf 581639)) (node (lf 56628540203047) (lf 1008905281503756340) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148527) (lf 119858847760436) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160135155924) (lf 1022420479036063758) (lf 123160135155924) (lf 123160135155924))) (node (node (lf 81605370723237347941498886) (lf 3211559) (lf 7010609507207108591638) (lf 81605370723237347941498886)) (node (lf 95119232770189) (lf 136348502523980) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286983) (lf 123157785346106) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 1022420480244023328) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10256777044238889312262) (lf 3375445) (lf 7969849211738563002400) (lf 10256777044238889312262)) (node (lf 3959840803) (lf 14630469660) (lf 3959840803) (lf 3959840803)) (node (lf 14430150867) (lf 138553498501216) (lf 14430150867) (lf 14430150867)) (node (lf 8389501005) (lf 1022424880169648188) (lf 8389501005) (lf 8389501005))) (node (node (lf 51131384569869) (lf 3383707) (lf 51131384569869) (lf 51131384569869)) (node (lf 31339772813353) (lf 138550008840236) (lf 31339772813353) (lf 31339772813353)) (node (lf 103971162662587912732344344) (lf 9371981933915436531796) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523817079) (lf 6789122472035066576908) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1187975) (lf 3514795) (lf 7231817312605183361044) (lf 1187975)) (node (lf 2751782949) (lf 102263507484730) (lf 2751782949) (lf 2751782949)) (node (lf 1144019321196298414) (lf 8412697181293080428596) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17114554583) (lf 1022413882368851988) (lf 17114554583) (lf 17114554583))) (node (node (lf 10805715087) (lf 3260721) (lf 8117315074638915878938) (lf 10805715087)) (node (lf 1433647) (lf 1135024762768031830) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 9298167921729048674362) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738633) (lf 1022421580024102948) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5972893717) (lf 3391835) (lf 8117360116132747804708) (lf 5972893717)) (node (lf 93089501971846011145191444) (lf 954876376337989660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 1008922871206674508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1958119) (lf 1130522266879852612) (lf 1958119) (lf 1958119))) (node (node (lf 12819062927) (lf 1089564) (lf 12819062927) (lf 12819062927)) (node (lf 833265998702641304) (lf 100067235512366) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 136904298930329) (lf 9298167939321234718810) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783927) (lf 7010555458514021908492) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1121531562716496056) (lf 6493920524759159963662) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 11543814188) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276715) (lf 1008901980485681198) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 1022401787203895308) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 10403029131) (lf 3195157) (lf 8117360107336654782484) (lf 10403029131)) (node (lf 1400875) (lf 14630469639) (lf 1400875) (lf 1400875)) (node (lf 117111478853827) (lf 138550679928886) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101272225) (lf 1022421579084578838) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403111059) (lf 3440955) (lf 6936714450018637217824) (lf 10403111059)) (node (lf 105015105872015) (lf 1135033558861054054) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 126457662455886) (lf 43435743043599) (lf 43435743043599)) (node (lf 1007725) (lf 1022438072832983078) (lf 1007725) (lf 1007725))) (node (node (lf 10404368996933625331722) (lf 3309929) (lf 7969849215037097885734) (lf 10404368996933625331722)) (node (lf 1499191) (lf 1144037459110920220) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 8043735292514105196622) (lf 47834326425623) (lf 47834326425623)) (node (lf 974931) (lf 5682263784414951669772) (lf 974931) (lf 974931)))) (node (node (node (lf 106501) (lf 114852565098911132447113276) (lf 6125039686479826386958) (lf 106501)) (node (lf 125906229436579) (lf 1116988374025961518) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570810909) (lf 100067638165556) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057741) (lf 1022438071088152588) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 81000834017446539126980612) (lf 3178785) (lf 7969687076654419230742) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 17046683653) (lf 26941055082509) (lf 26941055082509)) (node (lf 113812943986883) (lf 9298167919530025418806) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731139018789) (lf 1022421579353014298) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 99516071190675) (lf 3293511) (lf 7305739403486046912544) (lf 99516071190675)) (node (lf 11879702701) (lf 1008905279020367900) (lf 11879702701) (lf 11879702701)) (node (lf 1843407) (lf 136353804124246) (lf 1843407) (lf 1843407)) (node (lf 2056431) (lf 1130507972423172152) (lf 2056431) (lf 2056431))) (node (node (lf 33537051025421) (lf 3449251) (lf 8117423179721670639676) (lf 33537051025421)) (node (lf 135802102669463) (lf 8264979109117012951084) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430036119) (lf 8486466160781729382484) (lf 14430036119) (lf 14430036119)) (node (lf 1126035161941164210) (lf 8117243009348296425484) (lf 1126035161941164210) (lf 1126035161941164210)))) (node (node (node (lf 1630343) (lf 8523817057) (lf 7969885230639977381902) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 837769595309211702) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1432213954964701238) (lf 136351522422836) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 138553499295956) (lf 1022435872199081998) (lf 138553499295956) (lf 138553499295956))) (node (node (lf 11745222795) (lf 3375405) (lf 6051252716781923729434) (lf 11745222795)) (node (lf 103915728511117) (lf 981901275925528660) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047159881) (lf 138550948364346) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 1022424878290599968) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12282159251) (lf 3490133) (lf 8117450185926272122912) (lf 12282159251)) (node (lf 12148170899) (lf 16643981340) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 138553766936676) (lf 14698602707) (lf 14698602707)) (node (lf 2072813) (lf 1130522266342981692) (lf 2072813) (lf 2072813))) (node (node (lf 10805797007) (lf 3506559) (lf 10805797007) (lf 10805797007)) (node (lf 11511308765289750364200) (lf 1135001672419475500) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 103972048137830297449857048) (lf 8265123247394833252438) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800679) (lf 7305631306099873546252) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1187973) (lf 3211529) (lf 6493974571253223391252) (lf 1187973)) (node (lf 3288670245) (lf 1135009369739460666) (lf 3288670245) (lf 3288670245)) (node (lf 13356277955) (lf 9298167918430513791028) (lf 13356277955) (lf 13356277955)) (node (lf 2089179) (lf 1022421578950361108) (lf 2089179) (lf 2089179))) (node (node (lf 11879456909) (lf 3424565) (lf 8117360110635189665818) (lf 11879456909)) (node (lf 34637770743847) (lf 1026940570734198874) (lf 34637770743847) (lf 34637770743847)) (node (lf 14698537163) (lf 9372062984415078187066) (lf 14698537163) (lf 14698537163)) (node (lf 13282196222757233557544) (lf 1022435873675477028) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10268893333) (lf 3539291) (lf 8117396144929766834212) (lf 10268893333)) (node (lf 93091568025198314593222676) (lf 1008922871206674460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510599237843) (lf 1135023662652096588) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114718439) (lf 1022435875957178438) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237135) (lf 113258757996572) (lf 1237135) (lf 1237135)) (node (lf 1116994424628641944) (lf 9371765740242601426990) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9150562459341049888920) (lf 9372081016405773746266) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372063017957162926262) (lf 7305739392490930634764) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1597573) (lf 1040507) (lf 8117234003248553295886) (lf 1597573)) (node (lf 12013838499) (lf 1008900883457245228) (lf 12013838499) (lf 12013838499)) (node (lf 9224227824150619963546) (lf 8265096203806836424750) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817037) (lf 1022407284762116108) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 11476787339) (lf 3162391) (lf 8560117993903508357140) (lf 11476787339)) (node (lf 3959808043) (lf 15033491552) (lf 3959808043) (lf 3959808043)) (node (lf 1026930679425286276) (lf 1135007169977614390) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101304993) (lf 1022435872735952918) (lf 15101304993) (lf 15101304993))) (node (node (lf 14161240211) (lf 3162431) (lf 8117306070738196004896) (lf 14161240211)) (node (lf 8781505959783715651726) (lf 1144052852877934716) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893198023) (lf 117661971955796) (lf 13893198023) (lf 13893198023)) (node (lf 909387) (lf 1022420481317765168) (lf 909387) (lf 909387))) (node (node (lf 14698111115) (lf 3457387) (lf 8560118009296671146032) (lf 14698111115)) (node (lf 31339772698647) (lf 1135033558256893980) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 9150548944137946316878) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987)))) (node (node (node (lf 1155205) (lf 139104999932092) (lf 7969714093854136991758) (lf 1155205)) (node (lf 125906229502117) (lf 12080021509) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021037) (lf 837768491838160948) (lf 139100906021037) (lf 139100906021037)) (node (lf 51132995575837) (lf 1022399588314824718) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 79174300680324) (lf 3293473) (lf 6789122477532624715798) (lf 79174300680324)) (node (lf 90673421238059478307651620) (lf 113258623778892) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023109831) (lf 9371972910223507357750) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474179749) (lf 1130524463084568602) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 954846693886673028) (lf 3440973) (lf 7010609512704666730528) (lf 954846693886673028)) (node (lf 11879686289) (lf 12214255644) (lf 11879686289) (lf 11879686289)) (node (lf 1843345) (lf 125358956118106) (lf 1843345) (lf 1843345)) (node (lf 1859755) (lf 972878682836893752) (lf 1859755) (lf 1859755))) (node (node (lf 33537319477269) (lf 3375485) (lf 8117459208518689669180) (lf 33537319477269)) (node (lf 135801968320663) (lf 113261241024556) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 8265123246295321624660) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131061) (lf 6789095450437302304780) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 204817) (lf 3162371) (lf 7969669061156398088212) (lf 204817)) (node (lf 127005875298467) (lf 1008906381149601846) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866551) (lf 7896134304032744914996) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843419) (lf 1044959917650018318) (lf 1843419) (lf 1843419))) (node (node (lf 1187857) (lf 3522861) (lf 6936696432321592819738) (lf 1187857)) (node (lf 130303739076749) (lf 1035944471454072916) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012103) (lf 1144016568389828666) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 1130522264463933472) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7896026202252887867526) (lf 3424599) (lf 8560262115688654241824) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 117653516156956) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 139653412798566) (lf 14698569875) (lf 14698569875)) (node (lf 16980484269) (lf 1044959920737026108) (lf 16980484269) (lf 16980484269))) (node (node (lf 12819112087) (lf 3277185) (lf 12819112087) (lf 12819112087)) (node (lf 11511308765289616048152) (lf 8265105209906579554348) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 8486511197877514797142) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798647) (lf 6125057699778824273932) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1253521) (lf 3326217) (lf 7231844334202947633172) (lf 1253521)) (node (lf 7046832169) (lf 1105996) (lf 7046832169) (lf 7046832169)) (node (lf 14161600707) (lf 9372062981116543303732) (lf 14161600707) (lf 14161600707)) (node (lf 2089167) (lf 972858890016981012) (lf 2089167) (lf 2089167))) (node (node (lf 1450129) (lf 3408183) (lf 8117396139432208695322) (lf 1450129)) (node (lf 91277957943850287122169894) (lf 1026943869269082208) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 981897982089117834) (lf 14630469708) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257865) (lf 1044959919126413348) (lf 15638257865) (lf 15638257865))) (node (node (lf 10805780629) (lf 3514795) (lf 6789194543922755797030) (lf 10805780629)) (node (lf 103915996995749) (lf 1135023662652096540) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510330785941) (lf 1008926169741606988) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040714415) (lf 1022438076188426328) (lf 16040714415) (lf 16040714415))) (node (node (lf 1318945) (lf 123154228576284) (lf 1318945) (lf 1318945)) (node (lf 34638576115755) (lf 9371783754641110941742) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398278219) (lf 9298194964217533874272) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121032761) (lf 7231970430594467725324) (lf 8121032761) (lf 8121032761)))))) (node (node (node (node (node (lf 548869) (lf 136905775456441) (lf 7969849200743446724620) (lf 548869)) (node (lf 1297089471455625232) (lf 136348502523932) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 94905178115550791936065562) (lf 119858445107246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 9372063007504822370404) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 1646761) (lf 3293453) (lf 6936714443421567451156) (lf 1646761)) (node (lf 15637749927) (lf 14228168788) (lf 15637749927) (lf 15637749927)) (node (lf 55530236715075) (lf 116560447045686) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510321697) (lf 1022401787874983958) (lf 6510321697) (lf 6510321697))) (node (node (lf 5570207763) (lf 3178809) (lf 8117423161029972967450) (lf 5570207763)) (node (lf 105015240155303) (lf 1135030260460388448) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285601153092) (lf 16912449612) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835899593) (lf 1022420480646676518) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14564139161) (lf 3506533) (lf 7010591501604692099110) (lf 14564139161)) (node (lf 101716973625493) (lf 1135024762163740700) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573217476) (lf 1026943867054456908) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1941681) (lf 5903597691702104670220) (lf 1941681) (lf 1941681)))) (node (node (node (lf 1204363) (lf 2056411) (lf 7305586271203111387150) (lf 1204363)) (node (lf 55528894275619) (lf 11678031918) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064504349) (lf 9298140893534214635566) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 1022420478901846028) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 1155085) (lf 3326231) (lf 8560136008302017871892) (lf 1155085)) (node (lf 11745452195) (lf 15436144742) (lf 11745452195) (lf 11745452195)) (node (lf 47834058006599) (lf 9371900852629469298742) (lf 47834058006599) (lf 47834058006599)) (node (lf 811075) (lf 1130491477735243802) (lf 811075) (lf 811075))) (node (node (lf 46731190542357) (lf 3195205) (lf 8117315077937450762272) (lf 46731190542357)) (node (lf 1369121227842879528) (lf 1008900880973791260) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 13893165199) (lf 136353669906516) (lf 13893165199) (lf 13893165199)) (node (lf 109412288176133264657432618) (lf 1130522265537675312) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 18143888236565) (lf 3359091) (lf 7010609525898806263864) (lf 18143888236565)) (node (lf 93696104730988573316399126) (lf 9371729710346070769708) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384919) (lf 9371954909019137376334) (lf 14564384919) (lf 14564384919)) (node (lf 2023603) (lf 7969660049559096819724) (lf 2023603) (lf 2023603)))) (node (node (node (lf 122887) (lf 14093884496544902529086) (lf 8117360104038119899150) (lf 122887)) (node (lf 8412526040113757855876) (lf 963869285229969460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 138551150198956) (lf 113261777895476) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103053766869) (lf 1130494775464869902) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 43433863536651) (lf 3260709) (lf 8117288050842128351254) (lf 43433863536651)) (node (lf 103915728511147) (lf 125353386082380) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466157489704943750) (lf 116560715481146) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1062975421309026468) (lf 1022413883174158368) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10256632912558071889926) (lf 3408207) (lf 8560136014899087638560) (lf 10256632912558071889926)) (node (lf 3557187619) (lf 13825064988) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 125359358771296) (lf 6107619411) (lf 6107619411)) (node (lf 8389501029) (lf 1044959920468590648) (lf 8389501029) (lf 8389501029))) (node (node (lf 33537050976269) (lf 3506557) (lf 33537050976269) (lf 33537050976269)) (node (lf 9076653869361651826838) (lf 125355869110316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 9298167936022699835476) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852564533) (lf 8559982881516640485388) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 598057) (lf 3416479) (lf 6789095454835348815892) (lf 598057)) (node (lf 8486322024707362447494) (lf 12483338298) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200551833775) (lf 9150548929844295155764) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843407) (lf 1130491477332590612) (lf 1843407) (lf 1843407))) (node (node (lf 3288473613) (lf 3178801) (lf 6789149501329412243482) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 1026938371710943318) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1908937) (lf 9150548933142830039098) (lf 1908937) (lf 1908937)) (node (lf 1908841) (lf 1022413883442593828) (lf 1908841) (lf 1908841))) (node (node (lf 5972893719) (lf 3227993) (lf 7010510435711887654948) (lf 5972893719)) (node (lf 33538930286613) (lf 136347495530524) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972254741) (lf 1144027563506122828) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735119) (lf 1044959920871243838) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111055) (lf 98965106622492) (lf 10403111055) (lf 10403111055)) (node (lf 136901614297241) (lf 98967723868206) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709622493337) (lf 9298194958719975735382) (lf 123709622493337) (lf 123709622493337)) (node (lf 16712130743) (lf 7969741114352389636108) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 286739) (lf 136905708339384) (lf 8560280119092047478796) (lf 286739)) (node (lf 123156108083344) (lf 783720902088310828) (lf 123156108083344) (lf 123156108083344)) (node (lf 105016045559963) (lf 138550143057966) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439179) (lf 1022395190134030348) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 1812045835) (lf 3293455) (lf 8117315071340380995604) (lf 1812045835)) (node (lf 12416589993) (lf 14362402902) (lf 12416589993) (lf 12416589993)) (node (lf 97926681079912863791333380) (lf 125356540198966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843421) (lf 828744801452490774) (lf 1843421) (lf 1843421))) (node (node (lf 10403094675) (lf 3309881) (lf 6125057710773940551712) (lf 10403094675)) (node (lf 131403519221903) (lf 1117018060839911524) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939107644646129676) (lf 119860592590926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150634525732254580904) (lf 1022424878693253158) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 32437539397643) (lf 3424615) (lf 7010609516003201613862) (lf 32437539397643)) (node (lf 828761849185206420) (lf 1035951066443415580) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 990910679573102740) (lf 1135033558256894028) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958547) (lf 7010402336126691033100) (lf 958547) (lf 958547)))) (node (node (node (lf 1597587) (lf 8389566525) (lf 7010456380421731205134) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 981880385204600878) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570860061) (lf 9298167915131978907694) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767885) (lf 1022425976460066828) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 42334217805837) (lf 3440925) (lf 8117540251321749930004) (lf 42334217805837)) (node (lf 12550758539) (lf 16912449541) (lf 12550758539) (lf 12550758539)) (node (lf 98531217785703672605851654) (lf 8265123229802647207990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 1022418280818081818) (lf 1859779) (lf 1859779))) (node (node (lf 83418980840614172431630340) (lf 3162439) (lf 7969786161343779700768) (lf 83418980840614172431630340)) (node (lf 1369121227708629008) (lf 1116988373152940060) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 13893165199) (lf 123159664394326) (lf 13893165199) (lf 13893165199)) (node (lf 1941707) (lf 846777891659677752) (lf 1941707) (lf 1941707))) (node (node (lf 15944730714125) (lf 3506547) (lf 8117423177522647384120) (lf 15944730714125)) (node (lf 105015777091735) (lf 8043600165833586163756) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134471) (lf 9372062995410194464846) (lf 14430134471) (lf 14430134471)) (node (lf 1859795) (lf 6789077436038792790028) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1171591) (lf 1148555360443678910) (lf 7969849201842958352398) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 1026919680013271092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 123157382692916) (lf 69823216705591) (lf 69823216705591)) (node (lf 1135030266232520916) (lf 1130507969604599822) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 9961593105863934074886) (lf 3227943) (lf 8117414151631694954518) (lf 9961593105863934074886)) (node (lf 103915460059277) (lf 138547391594572) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047028807) (lf 125356808634426) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 1130506871300915232) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12282175639) (lf 3391829) (lf 8117423164328507850784) (lf 12282175639)) (node (lf 12282405043) (lf 15033171996) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 139653010145376) (lf 14698586323) (lf 14698586323)) (node (lf 8389500973) (lf 1022425979681292348) (lf 8389500973) (lf 8389500973))) (node (node (lf 85837127663781805736280084) (lf 3408255) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813337) (lf 139649520484396) (lf 31339772813337) (lf 31339772813337)) (node (lf 103972048137830297584173080) (lf 9298276022413756923988) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 8121147495) (lf 6936696424625011425292) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1253511) (lf 3547567) (lf 7969687075554907602964) (lf 1253511)) (node (lf 3288670247) (lf 954865384510095418) (lf 3288670247) (lf 3288670247)) (node (lf 1597507) (lf 9150566944242804670516) (lf 1597507) (lf 1597507)) (node (lf 1794263) (lf 828743701940862996) (lf 1794263) (lf 1794263))) (node (node (lf 11879456911) (lf 3309873) (lf 6936768489915630878746) (lf 11879456911)) (node (lf 34637904994343) (lf 1144031962157006934) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107537483) (lf 9371954898024021098554) (lf 6107537483) (lf 6107537483)) (node (lf 13282128667113555558440) (lf 1022424878559035428) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3825475609) (lf 3440987) (lf 8560081973902582349860) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 1008919572671741980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 1026937269984591948) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089199) (lf 1022438074846249028) (lf 2089199) (lf 2089199))) (node (node (lf 1269903) (lf 229383) (lf 1269903) (lf 1269903)) (node (lf 1116994424628740264) (lf 819750794793762862) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9150593986187843240136) (lf 9371954915616207143002) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16577781975) (lf 7969786150348663422988) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 136904768684216) (lf 6789068429939049660430) (lf 1138821)) (node (lf 87650737709102135901454371) (lf 11543830572) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911211163) (lf 1135002771931103278) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 1130488178260787212) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 11476770955) (lf 3227925) (lf 7010591491709087449108) (lf 11476770955)) (node (lf 3154485291) (lf 14630838362) (lf 3154485291) (lf 3154485291)) (node (lf 125908377182403) (lf 139650191573046) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843361) (lf 1130507970141470742) (lf 1843361) (lf 1843361))) (node (node (lf 12013723795) (lf 3473723) (lf 7010501426313609642016) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 1135033558995271782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1504262753983479878) (lf 136353267253326) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 893003) (lf 1130524463889874982) (lf 893003) (lf 893003))) (node (node (lf 12550627475) (lf 3342697) (lf 8117423167627042734118) (lf 12550627475)) (node (lf 31339772796951) (lf 1117018059967332380) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788998) (lf 9298113889528636407886) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974899) (lf 5903624713299868942348) (lf 974899) (lf 974899)))) (node (node (node (lf 172037) (lf 139104127525053) (lf 6493974567954688507918) (lf 172037)) (node (lf 99517413531813) (lf 1135002772669693998) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570745373) (lf 8043600170231632674868) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555702301) (lf 1130524462145044492) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 81000834017453136398098436) (lf 3211553) (lf 8117261029244364079126) (lf 81000834017453136398098436)) (node (lf 33538393350157) (lf 17046741118) (lf 33538393350157) (lf 33538393350157)) (node (lf 127008023060679) (lf 9371954895824997842998) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280644) (lf 1022424877887946778) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 117110136283283) (lf 3342663) (lf 7969822190140798730272) (lf 117110136283283)) (node (lf 11879702697) (lf 1035926877187244060) (lf 11879702697) (lf 11879702697)) (node (lf 15101190289) (lf 138552827412566) (lf 15101190289) (lf 15101190289)) (node (lf 1958091) (lf 1022424879901212728) (lf 1958091) (lf 1958091))) (node (node (lf 51129237069837) (lf 3539321) (lf 8560145037491505184828) (lf 51129237069837)) (node (lf 105015642841255) (lf 9150422824656682041388) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650839) (lf 9150548947436481200212) (lf 16577650839) (lf 16577650839)) (node (lf 8389599349) (lf 5903651734897633214476) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 139271) (lf 8389599329) (lf 5903633724897170210836) (lf 139271)) (node (lf 127005338443943) (lf 12214902838) (lf 127005338443943) (lf 127005338443943)) (node (lf 1432213954964668462) (lf 138550545711156) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15101288663) (lf 1130522263255973902) (lf 15101288663) (lf 15101288663))) (node (node (lf 113811198697611) (lf 3440941) (lf 6125039693076896153626) (lf 113811198697611)) (node (lf 130304812916909) (lf 1008922873689800788) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 139650460008506) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288199) (lf 1130511269347491872) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14429642899) (lf 3539285) (lf 8117459193125526880288) (lf 14429642899)) (node (lf 12550856883) (lf 16912449564) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 139653278580836) (lf 14430134467) (lf 14430134467)) (node (lf 1941677) (lf 990895278759051324) (lf 1941677) (lf 1941677))) (node (node (lf 12819112091) (lf 3539327) (lf 12819112091) (lf 12819112091)) (node (lf 11511308765289750364184) (lf 9371873825534146887724) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123709622509781) (lf 9298140915524447191126) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800663) (lf 7969714092754625363980) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1253509) (lf 3227913) (lf 6789122476433113088020) (lf 1253509)) (node (lf 3825541157) (lf 1144016568994218042) (lf 3825541157) (lf 3825541157)) (node (lf 13624713411) (lf 9371954894725486215220) (lf 13624713411) (lf 13624713411)) (node (lf 17114521807) (lf 1022424877485293588) (lf 17114521807) (lf 17114521807))) (node (node (lf 1187981) (lf 3473717) (lf 6936804518712649908250) (lf 1187981)) (node (lf 25841409253391) (lf 1026940570868416602) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197963) (lf 13825065036) (lf 13893197963) (lf 13893197963)) (node (lf 15638257893) (lf 1130522264732368932) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805780631) (lf 3318163) (lf 7010609514903689986084) (lf 10805780631)) (node (lf 103916265447603) (lf 1026937269984591900) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311307530437) (lf 1144030862041055308) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040911055) (lf 1022438074980466758) (lf 16040911055) (lf 16040911055))) (node (node (lf 1564823) (lf 116557292929052) (lf 1564823) (lf 1564823)) (node (lf 1116994424494424216) (lf 102266258800686) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9150593986187843141784) (lf 8486529217773582450784) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2039929) (lf 7969822179145682452492) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1138823) (lf 1007707) (lf 5682272792713718054926) (lf 1138823)) (node (lf 11476983971) (lf 1135001673023848492) (lf 11476983971) (lf 11476983971)) (node (lf 9224218816401005428890) (lf 9298113871936450363438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725987057755) (lf 1022408384273760268) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 13624270987) (lf 3211543) (lf 7010609506107596963860) (lf 13624270987)) (node (lf 11745468587) (lf 15301640197) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 1144014369366573110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101272225) (lf 1022438071759241238) (lf 15101272225) (lf 15101272225))) (node (node (lf 7748434236364146507923) (lf 3309887) (lf 6494001599448057430048) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 11543085084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695947) (lf 119860995244116) (lf 1695947) (lf 1695947)) (node (lf 909355) (lf 1130507971886301232) (lf 909355) (lf 909355))) (node (node (lf 14698373275) (lf 3506539) (lf 7010609521500759752752) (lf 14698373275)) (node (lf 30239992635415) (lf 1144050653250650140) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384979) (lf 9371909873022863589454) (lf 14564384979) (lf 14564384979)) (node (lf 111830139851395718072385586) (lf 6789068428839538032652) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1220741) (lf 1139548160517701820) (lf 8117288046444081840142) (lf 1220741)) (node (lf 6641602578041397330052) (lf 12080685108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100905971885) (lf 8412553066105004310580) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718556701) (lf 1022401787338113038) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 94567463469188) (lf 3522851) (lf 6936696430122569564182) (lf 94567463469188)) (node (lf 90673421238059478307651596) (lf 116557158711372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7896134315035445444742) (lf 9150620988537844842550) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 1044959918455324698) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7822230218758660702340) (lf 3457357) (lf 7231970441589584003104) (lf 7822230218758660702340)) (node (lf 797232803100295312) (lf 1116992771199516700) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123159128375440) (lf 126458467762266) (lf 123159128375440) (lf 123159128375440)) (node (lf 2056363) (lf 990893079735795768) (lf 2056363) (lf 2056363))) (node (node (lf 51129505521685) (lf 3391869) (lf 8117540273311982485564) (lf 51129505521685)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 9298140914424935563348) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566565) (lf 6936669403027247153164) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 335889) (lf 3195139) (lf 8117243013746342936596) (lf 335889)) (node (lf 127005875364007) (lf 1135007170716205110) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819325103) (lf 9371873829932193398836) (lf 12819325103) (lf 12819325103)) (node (lf 15101255887) (lf 1022399588717477908) (lf 15101255887) (lf 15101255887))) (node (node (lf 1140973581) (lf 3408175) (lf 7010483408616565243930) (lf 1140973581)) (node (lf 130304812884109) (lf 1117009264746889300) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646789) (lf 8412643141396086767674) (lf 1646789) (lf 1646789)) (node (lf 9076870068535266394310) (lf 1022438072430329888) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1253401) (lf 3473751) (lf 8560280130087163756576) (lf 1253401)) (node (lf 12550824083) (lf 119852807847964) (lf 12550824083) (lf 12550824083)) (node (lf 8043744303020015894674) (lf 138555109113976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1957999) (lf 1130531062436134972) (lf 1957999) (lf 1957999))) (node (node (lf 1319063) (lf 3309953) (lf 1319063) (lf 1319063)) (node (lf 101717107974313) (lf 9150566939844758159404) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509721) (lf 9298167937122211463254) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 6936714439023520940044) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1384593) (lf 3178765) (lf 7305631310497920057364) (lf 1384593)) (node (lf 7046897705) (lf 13825064965) (lf 7046897705) (lf 7046897705)) (node (lf 14161633475) (lf 102266795671606) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465285902542) (lf 1022435872601735188) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 1204243) (lf 3424567) (lf 7010609509406131847194) (lf 1204243)) (node (lf 91277957943849737030778894) (lf 1026943869403299936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132458688581) (lf 15033172044) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257833) (lf 1022413883576811558) (lf 15638257833) (lf 15638257833))) (node (node (lf 12416393365) (lf 3375461) (lf 7231916401692590342182) (lf 12416393365)) (node (lf 103915996995733) (lf 1144030862041055260) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510599237829) (lf 1035947767908483148) (lf 121510599237829) (lf 121510599237829)) (node (lf 1958121) (lf 1130524467245318232) (lf 1958121) (lf 1958121))) (node (node (lf 53328528777241) (lf 123154362794012) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576115739) (lf 11677564974) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696388745191374922) (lf 9371981940512506298464) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8120901689) (lf 7305757406889440149516) (lf 8120901689) (lf 8120901689)))))) (node (node (node (node (node (lf 155655) (lf 136905775325369) (lf 8117423153333391573004) (lf 155655)) (node (lf 10625756950164750401552) (lf 138547525812252) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 94905178124557991190806554) (lf 123156980039726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832853203) (lf 9372063008604333998182) (lf 14832853203) (lf 14832853203))) (node (node (lf 7379454317793767374980) (lf 3162383) (lf 7010501419716539875348) (lf 7379454317793767374980)) (node (lf 11879653541) (lf 14228185172) (lf 11879653541) (lf 11879653541)) (node (lf 55530505183301) (lf 117659958689846) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510288929) (lf 1022405086409916438) (lf 6510288929) (lf 6510288929))) (node (node (lf 1812127763) (lf 3211577) (lf 8117540254620284813338) (lf 1812127763)) (node (lf 97318524477583) (lf 1144037459715145824) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249052438445024641036) (lf 17046683724) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136904835899561) (lf 1130506871703568422) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7969822190145161576596) (lf 3539301) (lf 7231952430489609371686) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 1008926169741606940) (lf 103915996881045) (lf 103915996881045)) (node (lf 990910679573217428) (lf 1035951066443415628) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1908913) (lf 6124958620587021942796) (lf 1908913) (lf 1908913)))) (node (node (node (lf 1335435) (lf 2056379) (lf 8117243010447808053262) (lf 1335435)) (node (lf 55528894341157) (lf 11678048302) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860085) (lf 9371927869829187059758) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605901) (lf 1022421578413490188) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 42333143932939) (lf 3162395) (lf 7231979442191768993812) (lf 42333143932939)) (node (lf 12550791339) (lf 16643981317) (lf 12550791339) (lf 12550791339)) (node (lf 47834057990211) (lf 8265105215404137693238) (lf 47834057990211) (lf 47834057990211)) (node (lf 811043) (lf 1022407285701640218) (lf 811043) (lf 811043))) (node (node (lf 46732801187861) (lf 3227973) (lf 6789194540624220913696) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 1116987273641295900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1695887) (lf 138552693194836) (lf 1695887) (lf 1695887)) (node (lf 1958125) (lf 1022438073504071728) (lf 1958125) (lf 1958125))) (node (node (lf 18143888236557) (lf 3391859) (lf 8117414170323392626744) (lf 18143888236557)) (node (lf 105015777091763) (lf 98967589650476) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415303) (lf 9150611994532729618510) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 8117234002149041668108) (lf 2056419) (lf 2056419)))) (node (node (node (lf 188423) (lf 17114783983) (lf 6936804512115580141582) (lf 188423)) (node (lf 1368103) (lf 981883683739484212) (lf 1368103) (lf 1368103)) (node (lf 138551150149804) (lf 116560312827956) (lf 138551150149804) (lf 138551150149804)) (node (lf 139103322218709) (lf 1022413881966198798) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 9961448974183116652550) (lf 3309861) (lf 6936714444521079078934) (lf 9961448974183116652550)) (node (lf 97318390292621) (lf 126452763508812) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 117660227125306) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1130500274231050272) (lf 1892455) (lf 1892455))) (node (node (lf 10256777027746147745798) (lf 3440975) (lf 7231979448788838760480) (lf 10256777027746147745798)) (node (lf 3557187603) (lf 14227767324) (lf 3557187603) (lf 3557187603)) (node (lf 5839151171) (lf 126458870415456) (lf 5839151171) (lf 5839151171)) (node (lf 7315693645) (lf 1022421581634715708) (lf 7315693645) (lf 7315693645))) (node (node (lf 51129237020685) (lf 3539325) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076653868811560468630) (lf 126455380754476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 9371954912317672259668) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852433461) (lf 6125039685380314759180) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 6936669407425293664276) (lf 79791760605869320014184452)) (node (lf 8486322024707295297670) (lf 12483354682) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 9371909858729212428340) (lf 17114325175) (lf 17114325175)) (node (lf 2089185) (lf 1022407285298987028) (lf 2089185) (lf 2089185))) (node (node (lf 3288604689) (lf 3211569) (lf 7010510430214329516058) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 1026938371845161046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638143177) (lf 9371909862027747311674) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 1022418281489170468) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214797333) (lf 3277145) (lf 7231871364596804927524) (lf 2214797333)) (node (lf 31339638464533) (lf 138546787221532) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 963886874261880908) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735087) (lf 1022425980218163268) (lf 8523735087) (lf 8523735087))) (node (node (lf 12819062935) (lf 102258473926661) (lf 12819062935) (lf 12819062935)) (node (lf 136901614280873) (lf 8412526041208705155118) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762026697) (lf 9372062999808240975958) (lf 136903762026697) (lf 136903762026697)) (node (lf 17114783975) (lf 8117315066942334484492) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 548883) (lf 136905708208312) (lf 5903624714399380570126) (lf 548883)) (node (lf 1335331) (lf 810742499852582956) (lf 1335331) (lf 1335331)) (node (lf 103916399648923) (lf 139649654702126) (lf 103916399648923) (lf 103916399648923)) (node (lf 14698569883) (lf 1022398488668962828) (lf 14698569883) (lf 14698569883))) (node (node (lf 1812062219) (lf 3326223) (lf 7010555462912068419604) (lf 1812062219)) (node (lf 15637815465) (lf 14630469637) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115941660810297348) (lf 126456051843126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304993) (lf 1022418280549646358) (lf 15101304993) (lf 15101304993))) (node (node (lf 12013707411) (lf 3359035) (lf 6493992592248802672672) (lf 12013707411)) (node (lf 105015105904807) (lf 1144039658604183652) (lf 105015105904807) (lf 105015105904807)) (node (lf 12249124504285601103884) (lf 123159127523406) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 909421) (lf 1022425978204897318) (lf 909421) (lf 909421))) (node (node (lf 50031738724379) (lf 3457383) (lf 8117414160427787976742) (lf 50031738724379)) (node (lf 846776247694688404) (lf 1117015860944044060) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1761367) (lf 1144052852273938508) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 7969633027961332547596) (lf 958515) (lf 958515)))) (node (node (node (lf 1597603) (lf 8389500989) (lf 7969687072256372719630) (lf 1597603)) (node (lf 88255274414894044227608580) (lf 1008901982968873006) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 33538661785629) (lf 9371954891426951331886) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057749) (lf 972854491970469900) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 80999653353768227677749252) (lf 3490077) (lf 5903651740395191353366) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 16912523388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217821732469624815622) (lf 9371927874227233570870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 1022420479841370138) (lf 1859747) (lf 1859747))) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 8117360113933724549152) (lf 83418980840616371454885892)) (node (lf 97318524526761) (lf 12080021532) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101190345) (lf 125358687682646) (lf 15101190345) (lf 15101190345)) (node (lf 1941675) (lf 1022420481854636088) (lf 1941675) (lf 1941675))) (node (node (lf 33537051025429) (lf 3252619) (lf 8560145035292481929272) (lf 33537051025429)) (node (lf 135802505339063) (lf 9371765739143089799212) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134423) (lf 8043744303011894837332) (lf 14430134423) (lf 14430134423)) (node (lf 1859763) (lf 7010438364923710062604) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1237127) (lf 8523849849) (lf 8117423154432903200782) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1116991672560844852) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705583) (lf 125356405981236) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295962) (lf 1022424877082640398) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 96216999387275) (lf 3260711) (lf 7969849206241004863510) (lf 96216999387275)) (node (lf 103915728511141) (lf 139646903238732) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973286981) (lf 126456320278586) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 1022421579755667488) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14429659287) (lf 3424597) (lf 8560145022098342395936) (lf 14429659287)) (node (lf 12550840499) (lf 15301640220) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 126459138850916) (lf 14295916739) (lf 14295916739)) (node (lf 7315497005) (lf 1130512370738184252) (lf 7315497005) (lf 7315497005))) (node (node (lf 85837127663780156267462668) (lf 3441023) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 66524279136309) (lf 981879282807177260) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048106303450790821912) (lf 9372062998708729348180) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147479) (lf 7010483400919983849484) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1384583) (lf 3383707) (lf 8117261028144852451348) (lf 1384583)) (node (lf 3825541159) (lf 1008908580172857402) (lf 3825541159) (lf 3825541159)) (node (lf 4765294659) (lf 9371927873127721943092) (lf 4765294659) (lf 4765294659)) (node (lf 17114554575) (lf 1022418280415428628) (lf 17114554575) (lf 17114554575))) (node (node (lf 1187983) (lf 3375413) (lf 7010555466210603302938) (lf 1187983)) (node (lf 26941189316623) (lf 1008926172224684122) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107553867) (lf 9150611983537613340730) (lf 6107553867) (lf 6107553867)) (node (lf 108807751456828358694338600) (lf 1130511269615927332) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5972959257) (lf 3473755) (lf 6936804524210208047140) (lf 5972959257)) (node (lf 93091568025198314593337364) (lf 963886874261880860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1035944469373550668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1958095) (lf 1130524465903140932) (lf 1958095) (lf 1958095))) (node (node (lf 1564827) (lf 1105948) (lf 1564827) (lf 1564827)) (node (lf 1116994424628740248) (lf 8264961095818015064110) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8265118743802991411352) (lf 9371972930014716657754) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16577781943) (lf 8117360102938608271372) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 2056315) (lf 7010429358823966933006) (lf 1204357)) (node (lf 11208532131) (lf 94566926090284) (lf 11208532131) (lf 11208532131)) (node (lf 9224227824150620029098) (lf 8265069182209072152622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 1022405085738827788) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3277077) (lf 7969822183543728963604) (lf 13624254603)) (node (lf 3959791659) (lf 15033171973) (lf 3959791659) (lf 3959791659)) (node (lf 125908377215173) (lf 981884780365316150) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305049) (lf 1022424877619511318) (lf 15101305049) (lf 15101305049))) (node (node (lf 14161207443) (lf 3506491) (lf 7231862355198526914592) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 1144040758250029158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1504262753983479822) (lf 138552290541646) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 892971) (lf 1044959919260631078) (lf 892971) (lf 892971))) (node (node (lf 14698111123) (lf 3359083) (lf 7969822198936891752496) (lf 14698111123)) (node (lf 34638441930791) (lf 1135032458745249820) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788950) (lf 9371900865823608832078) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091)))) (node (node (node (lf 303109) (lf 139105000063196) (lf 6789122473134578204686) (lf 303109)) (node (lf 125905692598437) (lf 1144009971924451374) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665325) (lf 8264961099116549947444) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057693) (lf 1044959917515800588) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 95117487743115) (lf 3244321) (lf 6051252714582900473878) (lf 95117487743115)) (node (lf 33538124849165) (lf 17046683655) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211393151171) (lf 8486529194683838267446) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280612) (lf 1022435873004388378) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 117110136316053) (lf 3375437) (lf 8117396142730743578656) (lf 117110136316053)) (node (lf 11879702673) (lf 1116991671687872540) (lf 11879702673) (lf 11879702673)) (node (lf 1695889) (lf 139652339056726) (lf 1695889) (lf 1695889)) (node (lf 1958059) (lf 972878681226281016) (lf 1958059) (lf 1958059))) (node (node (lf 51131384569883) (lf 3187075) (lf 7969876248729490063420) (lf 51131384569883)) (node (lf 100617327796375) (lf 9371783753541599313964) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 9298122900026426048596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 6125012663782550487052) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 598023) (lf 211114689265784) (lf 6789077440436839301140) (lf 598023)) (node (lf 127005875314855) (lf 12214919222) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309487) (lf 139650057355316) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101288655) (lf 1022438071222370318) (lf 15101288655) (lf 15101288655))) (node (node (lf 13892968591) (lf 3457325) (lf 6493974574551758274586) (lf 13892968591)) (node (lf 103915460010125) (lf 1008922873824018516) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646791) (lf 927843783054819386) (lf 1646791) (lf 1646791)) (node (lf 135805324288167) (lf 1022425977802244128) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 118209782145171) (lf 3359063) (lf 8560181050895361425440) (lf 118209782145171)) (node (lf 12282388643) (lf 17046683676) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 136354877866086) (lf 14430134419) (lf 14430134419)) (node (lf 16980484325) (lf 1022438074309378108) (lf 16980484325) (lf 16980484325))) (node (node (lf 1319067) (lf 3178881) (lf 1319067) (lf 1319067)) (node (lf 94300641405253634983526424) (lf 9150539918246993887276) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043093) (lf 9371927891819419615318) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523800631) (lf 8117288045344570212364) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1384581) (lf 3260681) (lf 6936696429023057936404) (lf 1384581)) (node (lf 7046766629) (lf 622597) (lf 7046766629) (lf 7046766629)) (node (lf 14161584323) (lf 9371972909123995729972) (lf 14161584323) (lf 14161584323)) (node (lf 1761487) (lf 1130511268542185492) (lf 1761487) (lf 1761487))) (node (node (lf 11879587985) (lf 3506485) (lf 7010591495007622332442) (lf 11879587985)) (node (lf 34637770743823) (lf 1135026961791287386) (lf 34637770743823) (lf 34637770743823)) (node (lf 14698504387) (lf 14227767372) (lf 14698504387) (lf 14698504387)) (node (lf 136904835916005) (lf 1022438072698765348) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12416393367) (lf 3375457) (lf 8117414159328276348964) (lf 12416393367)) (node (lf 101716973740197) (lf 1035944469373550620) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 1008923970718318668) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040911023) (lf 1130524466037358662) (lf 16040911023) (lf 16040911023))) (node (node (lf 1564815) (lf 117653515763717) (lf 1564815) (lf 1564815)) (node (lf 1531963) (lf 7600896323561772761134) (lf 1531963) (lf 1531963)) (node (lf 9150593986187708924056) (lf 9298185957018279116896) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 66528440164409) (lf 8117396131735627300876) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 1204359) (lf 1007675) (lf 5903633721598635327502) (lf 1204359)) (node (lf 12013854883) (lf 1144008872278605868) (lf 12013854883) (lf 12013854883)) (node (lf 9224227823600260169882) (lf 8265105211006091182126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555816989) (lf 1022413881831981068) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 11476885643) (lf 3227927) (lf 7231970434992514236436) (lf 11476885643)) (node (lf 11611234467) (lf 15301910628) (lf 11611234467) (lf 11611234467)) (node (lf 1026937276495052932) (lf 9371873831031705026614) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859683) (lf 1130524462816133142) (lf 1859683) (lf 1859683))) (node (node (lf 1220629) (lf 3350935) (lf 6789149504627947126816) (lf 1220629)) (node (lf 8781505959233624260750) (lf 94563100622876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893197967) (lf 123159530176596) (lf 13893197967) (lf 13893197967)) (node (lf 811083) (lf 1022424879364341808) (lf 811083) (lf 811083))) (node (node (lf 120409073868947) (lf 3539307) (lf 8117414165925346115632) (lf 120409073868947)) (node (lf 34638307581975) (lf 1144052852273938460) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 8265123242996786741326) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 6936642381429482881036) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1351813) (lf 2089087) (lf 7010501416418004992014) (lf 1351813)) (node (lf 8412490009117514285188) (lf 12080701492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916332548268) (lf 9150422829054728552500) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725718491165) (lf 1022405085873045518) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 94567664820356) (lf 3178789) (lf 7010483406417541988374) (lf 94567664820356)) (node (lf 90673421238057828838834188) (lf 119855693643852) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486430125394151096454) (lf 9298194941127789690934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062977070778040516) (lf 1022407286104293408) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 954862087049461892) (lf 3490125) (lf 7305757417884556427296) (lf 954862087049461892)) (node (lf 1466419) (lf 1144014369366392860) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 136354072559706) (lf 1728595) (lf 1728595)) (node (lf 1663147) (lf 1022438074040942648) (lf 1663147) (lf 1663147))) (node (node (lf 33537319477261) (lf 3416479) (lf 8560280145480326545468) (lf 33537319477261)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 9371927890719907987540) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566549) (lf 7010456379322219577356) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 598033) (lf 3260675) (lf 5903651739295679725588) (lf 598033)) (node (lf 6715398561535624495238) (lf 1144014369836744758) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551866543) (lf 8265096207105371308084) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603735) (lf 1022401787740766228) (lf 17114603735) (lf 17114603735))) (node (node (lf 2214731791) (lf 3457327) (lf 7969714100451206758426) (lf 2214731791)) (node (lf 6936768500368374268044) (lf 1135023663256404052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270277) (lf 9150512904345811009594) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 1130524463487221792) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1677910037) (lf 3490135) (lf 6494001601647080685604) (lf 1677910037)) (node (lf 6863008549520194945170) (lf 123151745384476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 139654620758136) (lf 1744981) (lf 1744981)) (node (lf 8523735143) (lf 1022424880303865918) (lf 8523735143) (lf 8523735143))) (node (node (lf 12819112079) (lf 1105925) (lf 12819112079) (lf 12819112079)) (node (lf 101717107974297) (lf 9298140892434703007788) (lf 101717107974297) (lf 101717107974297)) (node (lf 136903762043081) (lf 9371954913417183887446) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114800375) (lf 7231862344203410636812) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1646737) (lf 3195149) (lf 7969714097152671875092) (lf 1646737)) (node (lf 11342766245) (lf 13825515598) (lf 11342766245) (lf 11342766245)) (node (lf 8338874188302428700867) (lf 8264979114614571089974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 1022438071625023508) (lf 1843297) (lf 1843297))) (node (node (lf 1543675923) (lf 3473719) (lf 7969840201240773361690) (lf 1543675923)) (node (lf 97318524510375) (lf 1035951068523839584) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 15301640268) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 1130500274633703462) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14563877013) (lf 3391845) (lf 8117360117232259432486) (lf 14563877013)) (node (lf 99517816152213) (lf 981902372551442460) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237781) (lf 1117012562409111628) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040927409) (lf 1044959922616074328) (lf 16040927409) (lf 16040927409))) (node (node (lf 53328528777233) (lf 125353251864604) (lf 53328528777233) (lf 53328528777233)) (node (lf 94905178124558541550665770) (lf 113261375242286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388745191374874) (lf 9372081019704308629600) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 66527500640313) (lf 7969840193544191967244) (lf 66527500640313) (lf 66527500640313)))))))
set_option maxRecDepth 524288 in
private def p40739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e22986c79f26171c24271880aa5ff4c0c97f530981f2021a983d30725e61e7c4078d53104a208c69d8af50bc63484311868b1eb14bfe41192ff1aa54c1e983882719994c1e6a9842d169d4c0e982870126054c163cf880b030a2032981d2f31aa6208c6aa8825104e214498183e9189e351469d8ccd084e33fc313868d1eb14c0e3cf880f0bd6351257acd5510a23512579caf515e6021a97bc94b0ad94bce3cf92f7101a1c24385880f25e6354c411930310a235142f592fe90d320cc4348844a607208c6aa52f7a5e6354c41192f705221c2497f882726054c06411882708d64c02981c3e908854c061328f0aa5ff35544288d45153e14ec97f48fba3b223ea97fcaa1010d21de033887712cd4bde9798d5310461e7c399878910160a3407d84e3030a4bdc58752fd8e7a1ccc91a808725f7013418f48c3935e230a587cb0f1622021a97bc8511a8a2a7c55092f6a5e71e9c39988270e024bcc3c486c1059e110297cc0ef010d4bde146879f0f0e14e429d880b25eb061404349718faa15142ff897112f6245c4e984030e3a211293ec7670faa49f2979c7a70f3e1c0440683810d814bc619992ef8ee20c6a976c40325d218122adc2730451156696b86150e82156c2ac82a3053e00c2975c47b08e61612956c8230ef24ab2974c919124225ca973c8230fce1dcc4265273904a49ca323c8210c8d4afe95f884c92b726cc4ad51eba3d625aa972c185051a4b8e07d8086a41b207c0c7862924194b864908918a5bf268c4c752818e4a4a0448a527b903e113493d52dd89761b7296dd1ed13754b6641388389287272c4a152878d464a1a96bc7390f5a185296ac4a90d994b4e3a98838a5a318d4967c74f25214b360d581bd20d14b2e14683f4a54f02b4245850ca53742ac0dd914c93331384043496b92d6266495351cb904e472420e91cb06b60d7494d52c98a8a17f2453c9b7114d4b1e45c92c590ee019a8e4c8270e7e0aac15691c8a58726bc484490d92ea2432960c5450b2d21be43788d2a57f1e9420b52bd93361c924dec75509e64ac2432c86513794aee1aa88dca5730a9c3a052b78f62161a4bcc9cb12d1068641382ad03421072435c86b12f14976033925d07b549fe413835524fd17c6413835508b210622f6c5ed010617c295ac54f0aa200c2959c7f102b20f1a958c76f0e8113c627a84f100614abe35186d0a55b117c42652ab88ca2132954c6ab0d5e09824cbc969132e4a9e2fe87970e494a962859271126e1e5c951c86f132e1c92950c8330e4a26ec4e58996a53f21ac4b8529d937e25aa94dc4f92535067e050819f253713dc0185299a3d625aa94bc0a108fa046c0185295a516273a949c6ad0d5e00c249ec9a312794a4627580ad0a154a3e2a186210bf94a3635487570d81238e06b82a708ba0c6a46ec7f102b20f02434d2691391144e3518911122a219443488dd1316266c17e86d10a261c92436c86d11c54a2e4d9898ca5130a6c17d528789521b42942c98f13462572932c84524ca0bea941c72512de4a064d1899aa4ff116420b527d903a0a6c227818f23cf479c422527b86920ffa93cc29b0692101a93bc5410b2949d639887270d8149ce32288368c8f191c41b52718bfa142c937c969139624da936c18507e949ae4b49269939626ea933c9a311bd499646f89a313a1498e12f877704c54986028825f0eee486a92fc3d900ce49764858877934221da92dc3590f66045c1e0525988e612fa92bc03f04fe085c120525581ee0832088c05105020c1412f40b980760b4c05c410f8222043c3d95253869e105a928c34d0781493e01e834d06b204e28e3c7ef238d49362ce85a30f65492e01e817d010d48b636c84db24591b6e35586db0e81492610b823ea48f0a2c38652458a3a1a4429e52438d521ab424d5241a29213348a7523f850209fc170452b8a5611e425e523d843a0aba91dc4d70a42130a91cc82705421d0291bc26d04e64432916c051245948d60288283010d48ce0868138a46318443a0522f821a05f409c522d84c600bc260522b8b6216b43d9522980a6136c043522785ae4882912c38f07d5488e08683850271488601d80b8a43f26fc4c5521d91ce23064dc88c0a42f014490b521b84fe014410b8262a4330c1490a521784c60064043521580a20a04132492d936e24b2909c819241e180420089690f1e484643789bb1065483e40c890f122e21bc43589bb12e217fc300878d0e2a20ca904c81f09da063c904886f121e25a4906c40524171e6c3015209926e142a903c227085e219a902c8210eae20e2901c4e5010d48068ff8833137621bc48789a507fe1c843ce51ff8e221c5c3ce83ff23fb26a44d98912a3f7042c09f51f9a3b62112433c63b09161f0c05686a10d72260443388d5127647de8eb87230a1947d603d85eea3e724fc392886b133947c62a085bb0b2947be0cb819b006147b64e5890ea3d721944e651e989d6142a8ebc74f23ad479e8ed840287df1a843e2874907dd47961a7838ea3c71aa435f51e18fe21eca8efc22306420aea8eec4df1015476e4e691d9937e24428ebc0ad057d47561a183fe87df089c35c43ed87de02041f651d3869210128e8c35506b6098a8e7c81d0a86188c2fe51cd939627228e5c6150f6210728e4c6150ab2156c01851c78d561ddc12e86e2a38b13ac8e1c4a90a29) (q (ReplayFast.packedGroup 6 0x4c4490085451a3522ee3e987bd104a205c41388bb0916310c6408cfb19820d04213844d0c46150c90048bb9ed639dc2b1868d1edd216641188591a52315c68389dd091625d47908e771176039c093820692cb3bfc095896392c6224e4dc88928c931cf439985d3809a014418c92f3154917364128823102e1cf439988270b9a01340288ca106324bca2e6c08707d20f9453985cd10a2356c64a8d2918ae350c66a87db0692109c2a1879d106649a44d245cd9a3e35346a38ccb1a72313464587d30a86174a284d30d1eba3c1c47883950f0e1be438586e50d6220943fa806b01b603d407c853b01de14dc28484a10c923be47be8f6f1dbe1a1c2e6887f891633f22e9c343084e113490045cd82de3bfc102c965135e22dc10245098fea1e7c40783c90f7a1d1435886a10f521cf4413855f0ba6185c41885870b0a047c240849b0d6a00bc4c089831366268c49d88f50a123b6c7638e191d9a1a041c182411d820b8c5d4450990621fd43428cfd104a189c31f8d9f0b9a13ac28445cd90fe3c940b7931d0b9921fe08f83c90e7a209c43f816f1ea60e0c12082e31dea2ea61598ba917660d0c1b7487f8066081c45a88b7137226bc43f89650b9a39547a9808b070602bc12082b31de9173641288230b9a163c33e45d38abe1ef43a286a1102e1ea47818f7d0b0a3b7c71a816f0d0e120492c86b51eee260426589b30ba627044b28833135e06fc7454f03904a193a77fc4cf0ba53a7e98288729d1722dc10343958f0e1be438586b1104a1fd4404839500d6036c07a853b01de14dc74585d7094219242d28e9f0b423be47bb4e9f9df2012c7b78e9f1e523d0c72c8e35007213240b182790116497c72283931e2a0bac1324ef99df228d630e8a349d172094411867c9c8b0cac063890991da25d4446439590121e1c37c870b0dca1a443de86a11046205c3d5879f0e7a1ccc48485d70bd2021c027804d00a24c5c18c83c32626326465087630fb6092c3678e451e063bfc745898b131a0bc41ca89bf1366269c4e7879d0a8a21145764ca1962e21445804c9994b621445304909904a14f432486b109421fd498c808702ba17840c1817902fe328477c8f6f1d3e3ca47a18edf1d02326402380e712113be64128ef91b7736ec31c8d7a9df32094411863310a2360a64cc79f0f560f0c41288231ede3c5464c8851195d328641187ab0f3e328430e88511ede3a7c7948f431dbe3a0401c804704f2039c48483c31e2a3294244925e994328d47b78e9f1e523d0c76f8e8101ce3264023890984f23284175832b11d226bc48483d907b60e4c1b3921b1df1328601c826504c20e4c017925f098213247bb4c998f561e7c1e18f151932122c6504f159e2a3a7c1cd8f42a63301b433b85eea62f20944118af110a22be2989ca3710a228c2981c0ff028d374e6f48d9f0952374a539c6851a7228d63118d1e91e33c1c37c870b0dca3d749868823102e1eac3cf873d0e664c5c478880f14e628d47a79313010e17a498153138f3e203c41288230a6e4c0c2eb867ca6071ac441284a126054c0698093131b1218846e253138c32186c6b953019bd636043168dbca3d74b0c4744f4f8bd62c6e29d8086946b1a84027804d00a22c6c58a831907861d7c3e98a3514ba092c98986ce94e7208c3d5879f104e112453991eb010e05e41e08f4ea3d7112439e8733260123c639993171e0e1c2c986873d11e2112453991eb07ca021c980c0ef0636208c4138cd323f335842278c0ca3d7208c4138f4fa62a3582539c44910461eac3cf8827009e014458d8a73078e113452e48fd936623f2478cf0710124c5c37c870b1eba4c3447891eb23f201b41f4817d02ee0f94980931904c600bc7a786b1104a1ea4299849b0b124c0e32493029e9f4c0498c8263005e35643d4879f097e16dc69a88270882334c5e58d1718aa12a42118f4ea3d723c478386f91eba20944118817104e14ec29b8d611a82334c5e58d591a96345c682875f0fa60a5c3a484ef0c3647ac422531f904e1112478cf07262e1be43858f5d261a208c40b873d104e4c7c47853238f8a4c864d989a90f3923c61e48ab11ac2334c6ac80870ebe1f4c07a82e505c61084111838118aa21141a187c5139a0db44df88f0a63f1cf4413806d07d20f94980931904c6085c22182e0a6074c0c6a04887936e221a98ec20312ca4c6e4d788b6a6331cf4399831903ee0c5a98bc7871e0d4c069808d59181a092c649531599a6113464953118fa61d7c98885b6a6274a5442253118946211494a86cca60f4b7c48a52858fb2165494286cca60b26e443f53039a4e341424586211edd4bfe1cd925ea5fb060c07b80869e0f4c343cf87330f122034982828d01f63c1c55791f99562021a783c79f1016208c7838ab510a21a4454c4f0781f61e7c40693050e661e9c3cf92350dbe0a3404380531046205c4138ab914ce2a943af87d325e60ccc97e8a1508920a5c2158f0708820f8452b91f924f54bce4118ab90fa61d7c4138a67102e289c227829b25e60f8451f8427068647e41ff52f390462ae44138a67144e113c2358a5704963c2a7aed30d0f4e1e7c399882725e64c0c97f87010f121afc40686c1051a03ec0208087246a014c36f8ab114ce2a94783842b084e285411d8a3e9e0f3d7478386cb1e9d4bfe9868733260e4bfc146930f8e16) (ReplayFast.packedGroup 6 0xa6c8ea4e9f856e2ad43ef846114d939de86a8fc7035a41c2581c6f90fc2286a4cdd0e52112069488f45fb80820e5473b85fb153e2abc3a287c110322894532844f084e0a6c1a183ff121e272c4dd88331caa27aa2fdce770bf61f945578041072a01cc03b82b716060cf44c18a9f00ee01a400c826100e60cf41aa83611426089c4cd8449078e074422385f09cef0adc2fd87e5156a078c5364e65858a1d02581c3550fca01d4039801500d2006400d807705421164581841f04c208343b5819d247214cc27d45fb80820e542fd8a9e95c3260c123832105f517ee3f28aaf06c201cc03b82b70bf60cf44c18ae1088200f401d803f142610c411391131fba42140dc89ea95c301cc03b833d0e8a1a843e0836106aa204c55a8a130862089c5128aa30ece0a543e9899b08922b8439b87890dca1adc4be8981139626cc4c488d50d9e0bb415d499b944a01dc034801904c201cc00a803f08b245a48b282ef10a240fc54c853301b1260e37c88df8ed61e22409c45b14d917ee55782b70bf6204c4c188df144a113c53248df8e8a1a843e08819144a29943b3842705360d0c1ff890f122a272c4d1897d1376266c46f86b893070adc3f289c908ce2ad2409c7450d421f943e08819007601a400c803f00ee0d5415082e70842204c20f818913d60674548862b1066270c4e089bb134626cc4e5898311e625a435b8e2b0dca2a2c95988dd04c20f243b586dd0db60db4274920a939329b455a481388421d1435087e50f822064224845b156a214451289eb15321d9c72a8833138627044dd89a31366272c4c188f313921adc42287950faa0db454583c90bb61b944094e558c7e29e22fdcaaf0e8a1a843f287c1103200ec02082b70bf629b455a8a250ece3954532842705360d0c22783ff121e24544e589a31376266c419872514f2140427e90029cab1f9401d803f05420b8c4f5878706aa105c210841f03121d1440c8069003201dc0ce8a910c5620cc4dd89cb12d238ac54592b304c21dac36e86db09d21802715c5450bfd328665091b49293268c4a44ca18d6646c24b2c03d0076010485391470372400a2fdc5fb0df22a8c2fd86e508922abc3a286a10f822064512876319422994213829b068625941ff4ca1807600fc1508bb38f0e0b8a535ca1f1f9a06b486d4a1f834a06e47de45fb8bf61f945518a1b075620322fdc449155e1d1435087c1103217ec22c8a65144a109c14d834307fe1d8c4b2c90f122a272c4d1897d1376266c35a88df90661c9427e8a788d9315944b245fb94d60c842248aaf0e8a1a843e08819143e2994512842705360d0c1ff8763121e245448989cb134626cc4dd88df133626a441982fb0e4a1b243ce8a790bf618cc2758a911532195c53f4ba98b3e1eca50fc6b30fca00ec01f82a108b60b9c2068ab513d6287c0938a851016178c40b4a1f807a010450f907b034e41aa58cce731c4e06e47674b13903e0a6c22583fe8d331a6492a4b0386aa0a841e381d1083d2bde1b68983134623d2575c35508ae2b86223841695bf00ec01f8333053a0b8a56dc2bb130226cc46a4ad3a4ce2452567d1fd0f392b3601e803f158f0d341f0838c95831a741064abf844e3ba255ec26b1e2d2aee74f806694e70c0c184841e94e301cc03b833c94db1db44264a6b807600fc3c48a518e6e0b8a50fc03d007601047d486b31f45287601f804122c2462c359918694371dac36f43958d520e524c6c98d1366251a4cbc355077d0e5638086be856f0e5401d803f1e0e3d74986873d0f0e0b8c15b481790a22a6215bc03d00821be435088251046205c3d48827132e1d1c15b8af7163229c45898a1d09da0a5c3af87251336268c4b78a1b13ba4a3c56f4a1b89da01cc581853d0c364b2433b8aea856f1d1c01e803f00821b9435088251046205c3d587a9104e1ef415b8a6d0b1616244ee861710120e3450d87bd0d42208c40b8a510862089c41988bb0d6d285e4d18982932f00f402086a1159e2b1c5358acd142e2afc3af82970e8a1ef42158851158214cc4ee8abb14da13bc3119211132d286e50f8851143529465288851149529b65368a19157a2b8456d8ad308560a5c3af84ed0c4e4a8215bc7bd0e8a00f401d803f00821a8440b87ab091618e435a8e2b1cee3bbc4c089b3138220cc21082b706d20e3c50749dd8bc616224d3c2cf071923c63af86cc90eb26bc43a8066917726044d989c0913705dc043479f860a0982102c16f0d0e133c102473392c2174e4db889a8b9b12a46804205840a1742284c9bf134e1e721cacf5d11e23c1c37c870b0dca4c343cf873d0e661e1c1ca880f0a1217342e9879f101e1ef43a286b10d42205c3d4873d104e021c92583e90b12161c24086170d6a126c4c0802f136609044e0883308420b8442cc8591762109c5d34859885610c461c420384064c6c44f464985da2faa2e6c3950f0e1be438586e50b9a1e7c407873d0e66174c3cf880f0d62021c92583e9030205dc1f284a11cca3b6c76a8565104634a469188511176347a2e6c79f072a203c3c387bd0e8a1be438586e50d621a844128817104e1fd42e6867f09421924043924b02ba0fa40bb83e510b222ec69e8ccf1a46314464786230a860d0c213844d0fae480245dc7bd0d42209440b87a90f3e209c3e988bb1a3a33dc6628c47190a189c1a18427089a))) (q (ReplayFast.packedGroup 6 0x1b8e35586e2a1ab00f48fd415b809e056a05fc03b017d04f601e813c828300f40a046c18d521b02361c6a90d851b8635586e08dbf1aac36f46dd8d561b7211ec03f0479091601f8244848300fc1204243807e090a24dc041093512660208498893f010424f449d80821272250c0410941105e41384168833209c20c441b904e106a20ec82708391b1635486c4907b208441e4839904220e241bc821106d37ce40c8df295d700fc57543958ea20e5256fc75515bd431e41292d6a15f014495450a78082490a42dc85b0025027604e8740a1131304356847b0f65420e7d59055035a42ba83dc7b3023a40fa838c73b055a0aac3d9906b8aaa155c018503f8e7640fa364c16b00721b2281fc73901464a4a814c3bf03ea0f0a801c02d004a13ea7eec51d0d1a14f27edc75f0d9d3ea614e80ef01ea0c6490d82e29f471e844054f7d809a014418c4b038d5609745814f778d521b0440682891da93dbe380880a9ed70d5422c92b29be7207440d8df29ebb1f8c3b786ab0df24b727a9c7630fa62112792c6af0e7609041714f2189d6145a78ac5e9101d37963e987d51bc93a7e1f28e9e8d7f477435f4f078fc6175c4074f03a2a61acc88d4effa00e42ac0dc914c9ae7060c106496992d22d9c6b986251b013be60d281b91f853bd60bc8177101d3bbe2f085b69db71e9476ac80b101a06141f545798af21eca763c54d0f653a7e1f180869cab35642548d349b7b1f9438583e310192bae0378021048127267e79079038e45324d4c04f00a20f1a4c7d0291f0a06b4807496992d218ec3148dbc92d32dec3108b88921f179c40548ff8fca0f940a683c091af1a8c3b187db04961b3a437c86f121d184e1e4880c83231aac5814069955e20640208395007a0adc0348adf11ae2a7c51e8a130d421d143de8acd14aa184c532829708560d240c888a7156a1f5c93d890f1226272c4d989bb135220cc3ce86170a7e23fa453c7df14d906461a48adf142610ac14b8041072a2a7c3de87450d42206401e844907fe243c48989cb136626ec4d4883303222ad43eb88510f3a2a6429f89dd114d064630b8041072a2a7c3de86a1103200f43ef819115461f6c3ce853f0b162a14311862f1522196454c4613959a01041ca8a9f0f7a1d143b8881900ea01cc03b8079054e0d3c368842113d6395441989bb139625a422e841f031206745488e2b15161f8c30986ab12d7485c0f6831e8c271d040c487b312d6184c54841918d5606424b5c7410f6613a429f860291af01a456f8771155e20640208395007a00ec01f83610f822a7c50987450862089c46b844114ca42147ee8343052e25ac4e5890f080a06b44f5496b8d4225f446986b705761b94488c3210f11235e1b0806915be0adc5578a13086201041ca8a9f044e0a9c46b8a5500ea01dc1f58911088e00fc8b7841b22ea0e640f490c69223117403448d7854e2b7c57543059346235a0c8c7710df21b7c182898280d32abc40c8041072a00f401f81910d561ebc034896b153e28945328aa3122228f43a287bd159a0e3c1c68a5508420f24225834904961f6c41983a111fa27024b5c06903222abc0208395056e1f043d08819153e28945328745084e244441989bb1396243c7608449089e2722488c7ad007a010430b88ff8b16229e53c8639150921a627791ce80d301a403b819125521aac039803b007e28945518869147a2b34368843714aa0cf4509824b1dfa38741598ee290d306443558aa3144a01a403b92a900ea00f401f836110d229541f5824b1e0239a41b38ee290d301041ca8a9f03222abc15b84590e761ebc20f81891d8e1ef43a2806900ee4aa440c89eb1caa20cc4dd89cb256606744b48a8b1c562a42289c1ad1d4506465578041072a00f40348019007e01dc15b81910a2620fc4348a9f144a299451e86a10ece0a6c2278acd04be29542358b030fae0d24551824b2322459435986cf1316263c4df89a3122223fc93d83a108420f241c848698a2620640208395153e289451e87450f7a1d9c56686d114aa10843eb845110d11b4601e803f23c9144e40c8041072a01a400c80770a26097c58188a7153e289455a8a6514aa2a8c350874505361d8c3ed824b0cf2199c33d867315162a6453f8a91095213bc30e896b243e1b42453c06900ee0064289825f160620640208395007a00fc54f8a25156a2a8c51e86a10e8a1ef43ef876d14da1d8c1a7838f084210dc2058a1313d61d0414a8e5509d24a822fdd0d720e606b47e44513959a28f20c8caaf00820e5403a803d00d2006401f807706c217ec12f83eb1606144c74f8191144a295455184510496078c4534ec7807600fc210843114260a841734e9f907e01d41b0807707d601a400c825f007a00fc2358a2514ca2954551844f0496229a0c8c07506c201dc1f580690032097c01e803f153e289452a8aa308a2092c0c888a7a30a422c1b39164832329545128aa304961d141fb806900ee006412f87c100e600f401d803f1d3e0cf45098431044e457c841910d1fb6458c42880e702ce06e4206820721c622cc0468101114e064274fc4510fae1d9c40c803b007e0a84173842110d327ac72a88688a2701a403b80190bf6097c5818aaf00820e5415b8e9f156a20643ef8a6d089219ec54f8a2514ca29545518a7f0e8a109c14d8ec10ec61f6c12585129d83) (q (ReplayFast.packedGroup 6 0x4e5624586b8a72708ec1c75391869e41c48b1538f89de1da428c538d881e1eca9c5c4f10e814e2647492c307b54e1e216818f26b94e1638f85fca6e31f043a69370a70725344ac5381812200c29bfc18f12e14bce3e092f2a6fb0d043e0936ea6f716f42cb53798b7a15a29bbc74b24d14dd61a7841ca6e708ec3605371886220ca9b7c6a30fb64c829b6c34f083147ee3b491faa6d70ab420d536990f626ea963d2c704014d9e43a888aa6cb021404085f6a6c74ba430053618e424b729afc34908014d769078400a6b70a0c13253598dca1b02760c7270e5e3b029abc18107e54d568f5832ca6a70d3c1c542d985b21d02382c5410e094d463d9833f08014d3e4498870a69b08ec3ac86c4a69701ec2fb5349868610129a3c77b0e814d162a08568a6870a8420b5341869e1eca99fc2a122c54cf615582ad25694cee04a9220a67308c4170533788ee126299ac189083d4cce3e39320a663285c35a532f89461652996c02706bd4cae94f85fea65315342c2532781de0c6a992c47309794c6e3a385bb0f861504316848b0ad2141498cc93d12a14c5e3de874512de4a7c50b89c50d6e20cc11184210721257e4af879ca6271edc2a285bd25a9033e15480cf06354c46142825ea61b108441c5303821e0de409c52f3886620ca382c5bd0b291afe38286bea5e3108441952ed854e0c7a96ed29f0f394b5e3ab91e2a5ab122c90852d3901a139c40752c989d6488a95fc28d07d54af618d831d054a098a955c59512b625b2954c17d02714a961538416a54349a4300528f821e04e2942c87311da0caa93cc6e7240f1d1c90352118c4248444cf527184760e22934d26b106549963a68832a21343e43fd9108a4c70524930c5d310c5497e2f1881491e31f644e889cf25be256c47885950dca16e440a52598c3613b44d152538c36489a924c6b5248b15a44a98984a487192c41b523b8eae20da919d283245948be4a4896ea45b1514313922789da17f2911c819053610b4950521f8a86485e27785fca42315a4906c94f12d9482e2768600a41321cc476832ca40f122c35a52018e8a20ca8ffc29b080d47f62a08947928e256c2ca51fb852a26528f3c473098147960b6925e933f13b44cf51d5903a4a928e9c629241139160708e448ab320942ac51d1903e4bb27edc81b24c93ea640e92709ea72064900433186623ea2792c6a91e493d3e35192849df314e47a74eef89da48324b8c81f12e11c4e38991fe8d7f1aa435f4ec78fb24b52760c823257d38ae029923a90cf1d3c4334a738ec2471250fc6a31fb5272e40d8f52937f209476348139046204a4dcc823255526de0de8ef89367209c53949b18376287a4d7c81f1d8126b6023930291e31a8c478479f80a21e7a4d5c81b1c5526963f18eee93472074964455b806e156a4d0c44b24f1267e40e928e933b138c922498982fa488a201c81f08051ad635086b4825300d409446cd8d461b32115c037045508b601b822c845300dc114449180721242246c0390919123e01c848e816700cc05940af806602ba058c033016102d601980b48293011c0a44147808e051a0a5c047029505160238144825b00d409640c7808a031a065c0450195032602280c8819b0114066424f8092093a128c04904a10936024824c826300d4098422f806e08ba129c04904a504be01a812e825700d4095497f903e474a256c04b095912be02584ae8957012c25544b1809612c2367c6a30d9d24e64df8938929b26fc4a6497b937e25fa43dc9cb10f5255e4e589889263272c4ab485f9342217a494c9a11251233e4d088ce918b268446248839342220a475c9a111d5249e4d08930924326bc49348cd935e233244fc9af113d22564d78894842b248410a49039242240a47cc92111f1236e49088da91632484458495f92f6257a4a9c97b12a524fe4bd893e915f25ec457499593464af24c9c9b3136123ce4d988f2929f26cc4a749819366260248fc91f132924d648f893492eb25d44c9491d92ea2472476c97511d923464ba88d0918f25d4463485d93722172492c9b91249216e4db885a923726dc48d48c9936e23223cec9ad0f3922f64d5879c90f726943ce4725933e1c9243cc99d0e49085645e821480cf21ec033487390f2019a438c87300cd218e43880668027218c009485f90be004a430c8610025217642e8012a36b122c3a387c30a1a029417382230d7146c622787671036063c14d91e69233246449089d510890ffe40f83fe880f207c2034401903e1002202c81f080920ce40c8832908b206c4224601903a1802302c81d0c0917f640e85fc8bff20742ff4603903a180a35bc6a10d6d1ae635086b8a3231d3c90348a79046229a536c82314d9286e3558a1a856f208415b5187853a4bc28c2c82125a545be13f9260a2d3014493140b981e602e28b2c05324b1238e3bd88e2a2c7209c929452b80a614aa8b0c27f2491457e01e922ea2a70a14916510d807a48ca872c093244d097e028825e84c30144130426380a2098a133c05104cd130602984c0898b014c26244bf80a612fa25ec0530979130e02984c2909b208c426426580a2099211fc03f047d438e02891d0883f209c20f4615904a185241dc821107502f601d80bc817700ec05d42218d5e088223fc6ad08fd04fe01e813e827700f409d4139807a04e206cc04d01b1) (ReplayFast.packedGroup 6 0x20242f95461864e41e4008914701de40e415994512296176403284c7287208bc1b39131101214ec2fb54398116029402f88c3110202bc1dbd43913910c9e008914701de40e4045807d0566017c19380fd001a003ca3088c3110202cc0578487076e22faa30c07d0022451c0779039064e003407e84c922920acca28914b0bb20194263855b04560d843588487027a0ecc36386d928b244821d9c07d0e1a14dc2eb84c2864f022c26491490566017c03283b3015e2204442887d118623b42d58327045516ae264914900be016402b8065090a216c193c20f0422448436c826105d60c9a1d9c08b0bb2017c03283b702820ecc1b088a3113a231c982822f090e02ca1dbc4c9229251448a585d900be01942638ecf1da215fc2bb914d0396140c0da913b01664374440910d11860d841be822f0f661ac440186d50e190ecea28914b0bb2018c263813b0216043485f90dd036a45340a386970b1e17ba008c01101160eda1d4c10d0275004603e82b3014a51448a585d900c6017c7678ed10022157c2c085750afa517483c89c901fe02bc85f8881112a04c41b08367226220241f883b307521eca008c011098e12821dbc0ef2071004626382b30d62517c24c847708da00bc016807d28a2452c2ec8ecf1da2004485f88bf0422448434885ef0bee16ac37b87b3076e098a45fc2b3014a51448a585d900c6017c02c805700ca131c11588bf1182230c42d8907110202bc09d90791392048434b85f70fea20241ed9130a8bf0294a28914b00be01942c0857d28ba2724006944f815e08ac463888480231ac415980a528a2452c02f8065002208ac45f88c3110202bca2785810afa2722a27c5d900b2015c2638499005a11b409d885b01fe41e2008c07d056651448a5820f001a0044108912128ba1a44a28914b0bb2018c03284c70bde17dc2c787f510121bdca27913104c624141c983d8a8bb0294a28914b00c6017c2af85810afa41e44e493e3815e4f8c0955451899645242909450a8b7086411f545189a6453c26791470996452423984c728a1516602f806505de022c12780b328af4c1446554559392514e04980baa8a3514424d45d98bb2452c26791470996452423984c7093617648a584cf228e132c8a4847309a6453c263852128a31bd425f544b80c6019411681310bcb231c44c45dd8736084412845d98bba1794a2585d9098e14848a484c9228e128434887010bd9513e031805900ae174c42d814904220e4c1319120a89b4c1444445e58bba1794a25c5212481510e3ac874105961b022f2c5e50bd217740bf8185010241e489884c70ede1e0c29091490992451c2be914d106e510ca20944925ce2134337870d0f4a1aec1c6911506ce310c625862718a951266a68d070c663582a21cd491a0618cc6ae5441909e214c6a545dd8bb206148988179217e131c2ee914709a213248a7914909861b6436a9121078a0e6c0bf907900f614f434b85e5229a159c64245dd8bb205fc83c8185226201ec2639325248214f42f28787284244ac88a8367288117660bf9079030a01ec26385d90bba510c29e544790aa3582a22cd151a1e214c68c5443898e12dca2291152842510a25bc4c7229e490426884b70932451aa22d13106ce1e1c89594412887451c26485a12291510626384a109321ac4014921d05620acc9108fcea43b017c032822f243a0cb2a1fc08b019550f602f8065056a0c8aa1dc57f027550e62649149098e1484267914b0d2e50d4a1bc07b0a7950d626384d1099e13248a7914b2292168426186f90be950ce0838193028e227c45454318b4212f2a17c7af0f420f0aa16c0f5017550ae1438240a7e713c49f95429851208faa13c7e5077d5096313862b16bd26660208998a8474b1403388a1126a052400784aaa8431aec250541f8f9e17042ca541da56a1622a0dc3491ea550660be838307e9505e04780c8a82b05f41c754139ee63c443658f7ea823158c09546f390e625d4379540f8a8a15046df540d875a05dc1f9540ba81631ec3e38dcea8171ee43dd8c62a813047401851e789aa479aa03c21104510b46168823ea80b10a45975403a806108c2128b1ca8072ec42178b4086130c24076833ca80310cc58e53ff84f248229fec82706aa47829fdc17f02814fe6150841aa7c30d549f053f78b76049c2a0856ca7eb03c405f53f38eea1d029f8c0e9017d4fbe3b38844a7db10e41a788390e5e10729f5c12706dd4fa69688a73128624da956c45f054e4ab43d2841ea7cf10d4932c7bf24c94f261aa845b27924f2a9f2c41908361e9439b884ca72b1d1c9ca53e39106225a9f0c457054e107a9efc4ed0a194f76093856ea7b34b149ec53db92f222aa9ecc9670b9d4f5e3ef880aa7ab41c420b53d38eb610ec41c53d184ba0f1a9e7c23b07194f361f093aca7971fac22d884ca7931cdc20f53c7887220e29e2c75b10714f0e1aa87b2a74f1f949d353c184464efe24086c4a77b01ec09d4fdb8ece3f6a9ddc0ad0a1912ee3ba87ed09761b729dcc2270f8a1ada9dbc34126414ed63918406a7671a8499053b18f2a21129d7c427135d4eb61a6838a9d833b0441c49b98fd61de44dc53ab8f9a4c829d4c35704c14e9e1f0880ea74b0d341f08388a7470a7417253a1853a0c6a9cfc29d0e814e76113836ca737152c3d953998a8617fa9cbc5e31015)))) (q (q (ReplayFast.packedGroup 6 0x1dd428886df01961fbc445815b112a42fc07f812a816749048a784d1228e11cc029803f28a2452c2ec84c71d9e3b44043849b0d7a01648f393250eea14d428d87410bea08643f080310f661b7c06782a304be0d3411e4059a8a216848a5400f80224454145855f00ae41e4052945122961764031805f00ca131c7678ed1001e452426491470afa15d435d89c900b21ecc10d8241047e0d841588131112e23ac196405990061c343f685f50a76126c0118998801f004488a828b007e51448a585d9098e48a400786d50b4e14dc261400f8022445414585d9007e48a42af805728a2452c2638ecf1da2003c1b080b3228e03bc81c805904560ad43d9834d041e0bac177825f22410ad602987b108f6167c84484bd0dee14d42fa422b8022445414585d9007e48a4077903900b2157c02b9079014a51448a584c71d9e3b441d9823f0d8e1b64158912105de083c3d98573229a272428193e328b1083e1b0805720f2004488a806306f644ec0e2943d0262225447440b380a60a2c2af9079007e0294a28914b00c6017c7678ed10afa15d435d847313921ecc098821b112e08fc018888305620224057400f80224454145945122963b3c768800f228e15d435d87b30163086c120400f8022445414585d9007e48a42af805720f20294077903900b2090411e82b1076e1ac4045945122961764031805f098e02bc440887d112a2484443812b001e03fc24890bf0a0616a48a68697019217d428886f70985016604580570022445405294512296017c03284c71d9e3b44017820f042e086c89087b305de15cc2cf914d1392130428186c70162515c12740578022445401f94512296176402f84c71d9e3b4402b90dd011a02cc2c0857f0aee451c8a684d1099206d4281914f229202c414580531102021c49080590daa043c3d980b586fe04e2059d451229617642638ecf1da202cc8a384d10992453c8a480b5027b043c09d40b59006169c2f940b3802244542ec84c7016644ec1c39439027902ce02b90dd011a017c0d982b5015e221447680650659015e2ec810d0276004488a810d00ae51448a585810afe451c8a68503168501662af83b30d6212442368537097d015ea28914b0bb2121409d83870afe44ec0e5914c802351448a585d900be131c7678ed105660c9c1f89079289e451c2649149016a08ac242801121ba043409d857f0aee453428181cb016644ec045837d20721ecc29286d50b4e130a008c2b300ca0c9c00883f120f225941429121042202d424283610452231c115944f228e51448a5805f00b2015c04681b50166453424184870afe218407e88be890b51448a585d9028244342bf90dd036a4532115d44f228e0c9c159801107e241e44b2828522420844032822a816b513c8a38327056600441f8907912ca0a14890821128a2452c02f806528be15fc8a68503016a08ae440887d1186156c1158361090a176402c80570272443407e945ca8bf0fc483c82b30bb2017ca2f80af011a04ec08690dca8bf513c8a38327056600441f8907912ca0a1489082110bb2016402b8065110221f4461855b04560d84242813d01fa0434a2ec85b011a4372a27c3f120f251448a585810bb2131c09d9439805a12624b2c03d28a2452c2ec84c72452021c8a4801f0992451c2d5c58102750fc61938011014a51448a585d9098e047c1f889c90b56451c4b2857d287251740435439a8a2452c2ec84c70afa1a5c38585f68b570fc4052811f076d0fc61938011056651448a585d900c6017c263943907e2002c006821127c602bc890888100a20a1444a89990252451c1b3945f226220242fb43f1a8720c9c00882b328a2452c2ec84c707e2513c1b39131052220242fb945f228e16ac4cc545fa8a2452c2b386972299513e031805f00ca08a44638899110a04a400480ae8b57017c03284c7009a008c81c849d01161ac4a2743f1a8720c9c00882b30bb2131c2d583f1229213248a3899928bb008c24c5439864e004415985d90abe16ac9f183f1229213248a38999009e013485f903901fe022ca2e53e380c6017c005800d27c50fc600883270bb2014c15985ab1332451c2638087003651448a5806300be0194a1c8897025604c400480ff02020d841b380af217e437489888810b5220241f888c309820ec411581e50d8e44842439459207150e602f80651106231405a8487045516ae0318065050a0a44890913104220d9c09885e504510c9e00882b3014a51448a5806300be0194263914f248213448a38473064e157c2c0857d20f227242d58881015e0024005812b0936225c35888c5045516ae0529451229613448a3857d0b02272483c855f008217640318065098e2254466812b026203f4004800d01fe0d9ca2f90bf22621ba42d4923502b644841c98250864f49048a784d1228e11cc263849880230acc2638011229e4904268914708e612640779039011611cc263945f0d62126a008c2b30022451c0779039064e16aca309439228e13248a4822328a2452c03284c70456084489086d90766518e3c186c4a8c316ac008914701de40e42649149056651448a584c70d62121c1d986c70db2448410894588b570c9c83c8011228e03bc81c808b0992452403e82b328a2452c2ec805f098e518424380b31102221443e88c311da16ac00680ff0ab642fc1b385a92262) (q (ReplayFast.packedGroup 6 0x10f43ad930f15360f8a987ca9900fa4c2e19d8f2487c70f8c1a2832f15321cec3d786ab0d5e1d6c6fc91dd261e0984985530f8f42203419783450f5e0a14985d4271ba547760c28087051a52626fcca990f421aac3578fa3101e0a4474f82611ba71aac6a38c0719162bfe227824b1e1127ee3d082991ae6203a1f1c32f087a1d6c19987310e761aa41719257062d0cbe21e873b0d521abc3ad8dd307c60cbca4a43e39ba62bfc6f68345107e10ec21e84210d561d6c235930b0ce20f8c4fd8f2501f6477474f4dd39bda20fc21d803b1ba611ac98580f50176007474f4dd385a62bfc3ad87310e761aac357846301ae0c64987826295ff2bfc3ad843d1bf2525c197c73b0eb6374c197949985120b8aa4bc6a90e761abca4ac24129270ccc1714df99bda3a1257fcded0eb620fc21d843d08d64c2c1f18aff1f4637e4742c0f50a7937e635486af04821cec5d94aff887620fc0fa846b1bda1d6c41b94931bf219b4577c5d70c9527ee57f89fb145e3a14577530b887620fc0fa846b0f421ebc35586af1ba64c2aa49c7a10f5e1aac3578081030a4c2e13083c2a3bb2c044fe8a3115e23a163e991b09bf319f432285ee9bdb1e8498541978336065c9494de9851209026e9c7a10e1620326d2cec91d7e0d9c73143458876332a14cd48b07e109261998788842b0a641248225068a08521a3c121068e0dba6c5c43b19962d346a4875b1d0a063c3d087310d561abc35688371b4a362c426846708d219cc33d8679195a099c6118de9098a092c7874d8b9b4a1e8435486ab0d5a37e46f6866d0ce219142628d8b23ba371c2458f669b4b1aac6e98dfd1bda19b43388ddf095236926e9c6ab0ce619ec33c8dd29d0b10f43d087310d561abc3ad8d4d109a07d4233846903de19ec74282671d52524c7569495286f020ca1b54958e620faca48828d0f11524e1cd8c8aa9230a441f5548f9d7a3e040de81c11d0638dca46c10d01264a4aa45c07d01ee03c479254898afe4feaa43c97325c21002a42c4ef0c0121de43b85caa9071c9c397831aa9031d648f1547f86f23c1aa3ec92912cd51ee1418262a8f3085c11e541f8a8a507a5f3c7c10f7a2f9aa3bc24124ae0a2c36f547586b60aac20b54738dc64c4436e54718d8a0a2c8f1546f82fe4432a36c7850f021d02a35c0f71ae551a637a91e2a8cf122c9b9546585120912a30c1ef083950e60c88983050250e2a2fc6ab0fda4e6aa2ec753278d51663f283c0a6ef48b431393769d8f1a8c76351c98f62181c30791c9083d515e1db807f1ae5515630791ca9d1721d474554518fca4f0aa27c4eb0a29512e049841aa787209c9e1544384c20efaa1ec287067950e607d833ca86b0d5420b5421927a14129f1c99511794e4650b896ea6e71ad4282931d927e26128eec4a109c24772920c34110f5479e3d1854f1016453e270849aa293252428a5147879216e4407511589523d3a768c34d0f65318614b83fe933b1fbc3d94965842e097a490c4f7093523b63d2838891d308ec3ac82e091871f941f09250917f1d649b948a5904e4e42447c70b00d2021a442c8030f65218617c824c822f0d9c114411582b6045c08a87b2906312ac49a888e8eeb03fc09646d986b60aac20e45f382520f4448688988bb305ec09d459f8eb21b022adc5d3028901963c1877d0e810186032806100ba4c742e54551926a229229ac11f06ce15942c4838d18c1148e04085f4896f139427180850106124640583f2890b01ec2fa4483828a003412643f1830208321e2c4db09850ef63d18586876f060c2fa43b381e235ca193c4cd10e90ad61a6942684571fbc3bb825d0dbd086e1e287a5077902ce0b580ff0b220522008c5f50fc21eca007c00f225603ec007912b0022451c2688787229d0046007912b0f0e4904007912b098e01042ec8053010e0a1c88a828122420844146913108e60044a28914b0932126c2af85810d6241e410d822a802351448a585d9098e15f434b84a10bde17dc29e8701096d003ea28914b0bb2131c0078fcf002202cc8a484c9228e0ad42be869709421c042fb42b5816645240078fcf0992451c07a801128a2452c2ec84c71d9e3b448a68691133a14f43be87830a4e1d0481c809524420b348c3913b107a20c45588c0d13320bbc142912084570d9ca25421ba0f24534a2a81b121b9083e08c8093081e068a059c52128a2452c2d0800f1f9e00442ec803b01ea48a4a28914b098e130c37f80598d2217d2008d4512296131c7678ed1229e4904268914701ea11cc24d80110a46146ca2180be80af2254445401188e6126499285d50a79003e263800f0022453c92084d1228e11cc24c4011801e004488a84c700ae50848a34057a8a2452c0078011222a0a2c2ec803f09924524914805700a63be429b943480af13248a494512296176426380590be5003e0089115001e015c263802d016645242649147019f1aec24d40b38aa251448a585d9098e3b3c76880590165032e08c87b28167007c01f828b010e00ac01684c1097a1b5429a85f50dee1ecc1a9824080af131c8a7924109a2451c02c85212649003e2af805700224454052832128a2452c263800f229e490426891470afa15d44e480b304fe032c81c8525264a45942d38a1a819744848a784d1228e490402b90790bb2018c02f84c70116016417791e7264a) (ReplayFast.packedGroup 6 0x374ca5b870d05220a141478837214e0b8c04082690c2e522405285f7017649cc044809301220c64a558e3d169e2d445a08b4316962ca440f874709da1d8c14d91f30a1538f673581a51d563aa471e804905de3912a55cda51d462cbc61c818f1895374e3ad8dd3106d528629284bea9371acc76951dd82c2051a494c9291141374e69084e324921d6c21e930b065e1fd4398948929421e2416982cf067247749368dd2a3bb1cec3548ed31dc23afc3fd86b315422a7c8ee8ec89ba71cc46e98e83292a2cbc3c481b905a638da6e9c7310f120b4c3fd86a91ba639bca4d8e22a94b039c90454a38096011c74c4db38c3e3472690c32f0fea10f46908083010a13941fa89fa9a430cbc3fa8d2127fe1eb46d990a713f650642c44db3865e1fd46908db327ff1d6c21e930b0f5a1cec35486ab296e1c3414790a701020b8c2c4921d8176009409c4d21a4920cbc3fa843d0d521aac35682b1093a34842e18ed91ed200e49ff94b70e1a0a44142828f1de602041348f391e223c8c0a0816d0092039c73e920906ce122490e53ff8b861fd421e86a90d5e3dfc6d982411de61acc9ff82d31c6227eca0c8e7d293706e45a753ff8e621d6c3c44d21887a0cbc69093ff1b671cc43ad8db2a7ff4ffc21e808102824924a5b8291188e1a1c6d253ff887a02040a08e7d27fe3dfca5b82911de63ce41b38c46a7ff1cc43ad86e51b670ce43c44b7596ee1b9c5ba4d218d5a1aa424e87f50d561abc120870d1b663da47798f7f0d6634826d9c6ab0d521fd438685c113f60fd40bb8bb31a3536c635486ab1b661b9c6d852498eb610f4985832f0fea1aa435582991ae6083404180810e1a27ea5d9c7a10f5a1aac35685b715ff148425f49fb93f61fe43fd8f3893f73d143fe8f7e865f2bfc6f6843d294a52dc3ad873b065e00ec5d9432fa936429c21e94a50eb62bfca5189fb0c2e0cbc3d094ab101e492438593fea9731014a58c7230c054ffe21e8b2f0d522d3c3e2843b16820d0c40f89ef0d562d442dc869f010e17a42f08b4716921f642a0887b129652c42b45249a93610f457f87a10eb60cbca5189fb294a429ca55880f291252dc9248e6b297252ec9ff8da4a97728fc6238f15010d52e657f870b294952de35486af051609029ffc1a50d521abc385878704823c9405d80931d5a0d9c7534e6b856239aa924d49b087a2bfc3d0875b065e528c4fd94a5214e52ac407948905624924735ce631cde39d40ff81fd0072527c73c804b09921e1c9ff8e6aa41b48342b65249a9362bfc3d0875b087a0cbca5189fb294a429ca55880f0b721b9430b86a9024e313c3e194b70bc231242a08c430e8e122c92454b7824e28fca5ac70b010d52ae3d688092956007c0368a3f13de04e42c494a7024e2a1aa55c6a9052220243d087ad1d3e021c9258ef50b12529ca558b4f168e52cc3438f692963122c5a154ab85221abc35582632962049c61994ab29673b4c2b28ed8a9630a4435786ab04c61cc439d8c851a4652ac7618e8704960e7c6008ecf066652b60fb8318a95706943438e9b1e223adc1cf81ef1ec5529e73186871cf952963ad8aff0f421cc44068eb3293610f43d08aff10165224406875b294627ec30b843b08421cc43548ed51bda429ca5294a70f120b4c19994ab1d3e28f4a56864514f22a14a57c127091639d2a56ca65002e00540d18a91031e3a8c72f81b91c2552ae3d0880d0792202c3d78a67147e26a451383430f8a11244d78913122e23cc94f836f024e2a1c93985d7152a2a340c794a98a8a17faa53c9ef13d63a7aa52caa1153e3a7aa51c43d0eb64c2aa50c6a90d5a15f424e530b80e601f407a930aa93f1aac35685a1098127eea4789fa93cb4c1405749e393c627940434aff95fe2d4aa4ec4dd09352bfea4d843b087a1d6c57f4eb3867239ce148878895ff10843d087310d521aac6ab8d5118a633443e2881f0686527457f8d5f109a39cc489867908ce19cc6998c911a7e15149b74e73889226bc2348c0a95ff314c3558d5708421f4c3af8aff089221144e691d9135e302c19986ab1aae1f4c398873b0d521e24272870d00fa0a1414582e3017614f404886710632528257fc6ab1aae1e84398873b0f5e1aa47398eb30f1213943868291050a0efc18b8c9115fe302a759c2d30666302c2278ecf1d66069c7134e7395521e8439887af0d521aac14c948b041a020c040817502f61c341e0878919220b4c2268e271d6606b4739549da93e52746af54a19a7e46c4605549f8f421cc40f7884ca93b52743058d3ea93b1aac6ab87d319a246c460581ef03da461aa4dc75b106d52661cd8e86a91b00f4a4654978f421ebc35586af07820f0c2318260a92b3bec74183671e89523e03980750419362e0be814096633694598432f9a920cbc6c55427a84e38cc0dc8e7ea84f06f40e08e0e9bf31cec1718f2500fa0204145820d1dc1374e77386b31e690f8e1f18edd1c6606e40d38e7f28de3ae21f1c3e31c2e06ac0de8e1328de383a1f1c1c1036a071c751946f1cc50a6614c818100e608321a2cf810356523a197c3e305a60cbc1a2875b0f4237e440692d315362a643d087310f5e1aac357870b01ea021c05d8ef501220f049d082671ba537e654d82d315321cc439d86ab0d5e1e243858709101203d474f8df904c60c5a1f1cded07c54c3e0dc8e8287c7))) (q (ReplayFast.packedGroup 6 0x4a6442252f5851a4bd2a3ec2870479173e0b2846f0b22123ca3e85ceaa4f05f409e546381ea02faa11c4e528c6541a0a4c4e12a4d00162c881070291000602585912846001400088a1029155b68f1823eaad703b406c94f501395046080816b03625042ab4c0f316f504c61b38130aacf03e4106556581ea514aaaec69d2ab9558e0bf952d027516ae0bf85aaaac31c9c39b82e0aabf0acc58e555d81f235caaadc0ef01b1480e1479202aab3028404f8740aaaf05fc09e555586a200c2aa9c02f047d554629380ef0a79553e3a584ed0c4e1412984c175261123ee1a483a511f60ffaaa6c7e914d94d064139340aa971de4234884ca68b18e49a2554989d61412aa3d2f306824da2aa2c7a3101d550e26b84be890b1d4c32340c9910e174c064800902890c7603f8484862b0c7439b8314aa83458ca9fc72f107954f694984730f660d6c018553b86aa4a92a9cc42508012dee049922092cf259c30c861f0c3a2deaa9bc2a3014554d66b58b730c722d7a6b5c63f0c7a35aa7a7c1d70c29319625486e71e9d259e4b38b910c462dca4b3c62b0c4a37122e8d2c512ce17422adc7ff06ce319208dc3d70ab62412065c11b019554ce34a820caa63020403e820caa5f0b2c3a0552d803e005c0bf84e3010d258e26c8086825704ac4b185ce85d30e4c3fa83d685bf0b7c39782e8a83b009400f801700565072a95c1490aa212ba059c56508de02cc494848eaa53182c326499d8056097c130835913391b4e369877104c1549e35d870caa4b06141f95481847a5204120552388e6135424c552189be17ba101c1610406051aa8fc291010d54762a6861491472434451551b8fd62132a8cc08b01ba0322a8bc7010ea21e22a8ac4d909790ebe04880e901750e9e1d783a70f65544e086943a864f012c1935511869e4932a87c017003e021aa86c015003a021a1bbc3770f65542e27180f90a79542623a849aa863138c2909430aa0f0a44386550587064aa2a81c38322bd535e04a80970e8151e627181790b4a17ba103c035040e22d445b889310ea001c095530185f2031a6ddc27f28f10ee61dc81109ad30bbc0634b71806a535a256c46f0d9612b22d5c10d0b5514a601d80f1010d147e28f85290e812d66233846904bd28d623b849e92d325a49808dbb0c5e18cc6b44969946a4c02186c969061a2d6431e863916b92d661868b710c7e35a2186c62b0c46189c5ac430386060c343a055018b22051aa60c10106ce04a2160c26f29810ae615c8717058153fe439890d07a153f64688250a9f7130c262807f00520362a1dc17f287547d603f91f4a9f309ac108822ca9ef0a4414486c0924f152c2eb8588800b249c9628005095553d604d830301b1480e07d9202a9e700e426792c4a9e313742c18498a9df023c06349b193623e4c0d48f9e85331d6c14c8838a9ab53540df81a91c2553b617082e701e602eaa75c5911d4153a62c88d2ca9cf026494954e587c2391297fc04f00a250ba749d4e51995389e7b28e271e623c24749827d0066038c0b692fea9cb113464554e3a9863b9c79783691cdd53862bf94caa9bf398c0b58ed8a47f48fc13154dd82be03fc0a254db8f421ebc0ef81d9078d53061cb83d0957b530455e8efaa9b305bc0b38e7ca9af4b1444b812aa9ab3abc0d38e24a99b1cec3d786a90d5e0b94170948d2999534e07194d1811a02baa15c6a90d5e50aaa67c17f0afe17daa66c38b0481532e0b9810b027553260c78cd0a98f05ec10654c583c20c7aa61d4c31ce20d8c73354c386ca0d9c774541587da50541f954c184ee09c477154bf807200dc7764b8f971e06ec0d48e5e971f39c40d28eae96c738f45c74b6196c61b9c5b04db58b06127a6d8cdb11b6952f601a80391ce9523ea478e25037239c2a47c1bb291d52ee00e806b017552be1c28e44a95701240228e42a93f024406c548f837e383aa45c4d9293d39e676981a51d69397673c85911cb91b260d281010d914ffe4ca89150809487603e807b07e93af6041808507e935be0bd81409adb35c46b786e71ad91cce0a387330b953ab634788369cd7043409f4df996862d1c2458b4e9a4305cc6904dd3910e031a690c10b02710a6614c875b0d1a20da197c68b101d0a6621e86a90d561d6c19787f51a42374c14c8e6b1d5a3b247708df90e1a139c3fe8ed89bf3374c735875b087a0cbc69082991d5a3b8403b807d01020a3c6fc921d1d79492601280ba9d7b374c3ad843d065e348414c8e6b1d5a3b84a5b8da518993ab63fa86a90d561abca47948b041a020c040817b04821c34a4a8c4c9cd7348419786a90d56351c3738d448533374c3ad843d05320cbc3fa8ead1cd63b82756c6a90d560a44386808307e939ae3fa87310ff23acc9368ed89c8b1aa43578de89c7b1aa43558b8d0dce2e2a6e9cdd31a420cbc21e87310d521aac3ad8b4d15322a6c6a28d470dce0d1471e8e3705a61e2271ec1b9034e3a0c75e948922be27ea6e9c32f0fea1aa43558dd309ca1c326e9cdd3087a0204042832f0fea1aa469090a727fe2d346a28c4d1a3e0504a578cfc9ba71d6c41b875b0e7610f4a5b86ab0d520cbc3fa84e70e1a0a3c17180810bee0a4403e8d210876522432280bb1a722d346268ccb0126063c7568ea706ce397a690c32f0fea10ec21e87310e761a7c35486ab0eb64c2c9248d2109c6) (q (ReplayFast.packedGroup 6 0x597697485fea4eb0a743aa833324e9596e0ce959aacb3092c9575643903e4764b2156578fde286ab2ac18f0c4a25c2b29c27f04c1305e3b38c16aca34a6490b564fa5d2181260bc765182d4ae63b892b8aaff1dc4abf564d85020cf2b25c44914d93cee79d9240ac93063c8e8564788ce546ab22c7eb08ce29b2b21d6310a11549e3a58d84a6b3088c9ac539388765602930d261028d4dee2de937aa4e34e4ca939270abd35564af44597838a3ed20a1c1430b2d590622f92a4a4831f44920563f8c32487ab1ec7730db94e7e3ad8299273d58ee8f99548ac73217c0a35637808200fc36252d58a864b52aedc5412bb54dee254859496d315049bd4217842e0b8a2abc6390c7a2da20abc1570aae0472115c6f504554eae35193aaa3bf477c36055eb84761b14af59392abf71e841aa84592b3e06644d48195252557763f89070ab73535c05e45c7937625e4adc85431382253c4e1893d2bb917162e285c71d155776aee95faac370d243df961aac6b55543d956338f7e20642a095a2ac631c843cc83feac371504b0d441b883e106c1a78446ac5f188c9cc562d835a3f5ab15c48b2a9158a60ce959eac4f0a9c22e841aac4b0d3cacd56238fc21b72b10c7a51021587e2758994a5931d2c3b492c8ac3b1da44ca561b8fba3d4ab0cc18f2bad585e02880530dc5585639f82e2919f0934450c8cf1141506e3e8941aabaf150caeb5613842e0982b08c035007215baad1c6a32b45583e087813e9ae30d5c6b8560d92a623dab05d2df1d8d58263a486b490bf217c4505607815a4002b02c5692c07254c3ce56018d461d844ca55ff8aa61ecaafec761254557ee31093deabf30d6401855f78c061c8c20153798a824de23e6c7b90f9957d6aa4893f11ed57ce3bd84f30e8157c604981a2abdf063cadc55eda27a06e484f54b992f247b4a5c55eb8902047c2b755e98196068a9edd5b927b6073aaf3d5712b7157961418314abc725e430155e19226577e301871f264157760d6856eab471f6499047cd8d461f34ad155db8b7a15b2aecc81f12da25cc99092e10e42101a24cc4df093156e631095b8abaf13bc30155cf8c4213b4ae755d58d8a5754360537b8f9e4deaaeac4e109314ede3e893b6857b02b43a782bcaba7020403d833caba313ac28655cfa50656e2ae6d08f21de06b47f555cba14640040dc9142ab931d3c4ca55c7851a0cf2ae2c1c5038e450aae1c47509f557060be83a8ab7f0a841a7843708394cfe21b933eab7b13bc30255bb80fa01ec1f953918f86122c9c895b98a8656d2adbd0fb226e069c7fb51b5942e24f48da55b589da180aad9d4d7017556c6a76809305cd4e469c886b8ab5f03cc05f55ad851a0fcaa9fd53f083956ae87b81b1212954ee3f086dea253115ca9d4eff9dfe44a2acac475093143b622e95949fd3435c0d98fc89dff3fa40d390ec93933bfc4e481bd03823e8225cc053097200c2ad4d2830c054f463f793d09e833d0479e887aab4f18ec3128d82a4eb0b941d793a08da702b47d441518eae51c402086a90f66032c94b84770e8215740a883bf1b761b4c93a41518eae53dc11e83f524ea054436983c6ab4b51c404284e1047a1b02ad1c81d0a861422ad0c3f3071951c636294710479567e1aa8459083d567619988e284b30d3cacd8199032a4a4c7b587f104b241ac9a0559b854e117420f4eef89da1c944ca92e112de3bbaaccd29f0c01565e04980bca6730a7c99c5595854e458aac9c77106661d543c482e10dca088cac84d71854a09641104bd796f235c40568bd6ab231d143de86b6ab1f50541c4558d85421d54172958b8a76514aac4c75505420b829ffc29b0ec6207c9ff55878e8e1a841138295085e4a8c46991d6ab0b1b9c46b55838ee20a741998755062e495c1705581854250d2570cae1032155fe14e87550e8155f68e3822b2af3136c25e52a189da189c950544b804e0a7ca764095817a0254a2555778eb64b6258dc539163531861a1842318c153363e289151226285c47986b70ff60db2103c167040d223e384888e80231aac00853f38d564fca9eac82727a9475627691d48003132c000412b82d604aa08dc1630235479e39494cc8aeb15d48f345f382d217ca838c82720e1422602990889f5313b47d445cf8996173a9a2c7bf2689544641395108407041c101499da15e2672059c4cb016535a60478d68a8ab181ca2a53878c564e1a908c54324214b563e192d49e4b1ca47925541869255e2a85c7732aed00160b28004826305a40985309809e4c22a60c169298112b626884acaa031aa476846d3850a1b4aa7ac1652a0135ae31b8d6a842b1a8410a4eb38eaa3aca08bc275022d50162119404a84b1874a125401886250020a4c28b0291534e21c9540a83b04d4a0e54798d2251e2067c4e1019d527e34e950aa80f09aca03530b8e524c2aa1fc1a729a50ad61f082b49d8f1d8476353e781ba50fa6e9c63d27cd0b4614382d0943f1f4c50f49ad82be26b23cfc2810f3d268640f89a0931300f44c448e581c20cac6e988e490271fac409496584fe2592992c0ed29e903a6074949e8e57135499242b78e560ada8b7c21722dd459626a9164a2c300fc8b0557b8ef6035c18f5579852e11341ff55778fce51caaaac3532aa94e8e19993a2aaeb063c3005573887a20e2a91d5230db955c69748404aadf) (ReplayFast.packedGroup 6 0x1ee43fa855f0ea649e42f68d2d0a8216f47b09321122625345a652f1903e0a5c960c4eb2b914ace3a9815119160d2440f87d10f72157c9598d470fda253448993210d42548c6a2494da61a0544645844d0692207c3e887b92c62550443d8bc311de2532959d30d02a2322c1a4881f0fa21ee4351936f10f6244c47792b2a4f349e43368d38a56755045e1894daae6253293cc22b199611942a181511916353422683490fa21ee43fa855f24f217b469685bd2d2a063c5a652798ea649c433b8d0ea4e3150c3b28845139a4a74b21921f0842185c41e494d989a0f3c9f549298f7249e2232cccb08ca19cc69c47cd850a0992232c15119160d242a192e71a8e1f344ac815119161f4433c867b1a5a4dec687422b9a9608ac4278d4c845719cc69c84651996553469685bd0a82352c0a88c8b0fa21ee449489590b2a29b43f38d47095208aa494c623253a21948e7962f0e2a062497893e488cb19cc69c815119160d24aa68d2d0a82352c40c87b914da1f9c6a3936f12da21a4115c67b1a1d05462328ccb08b208ac5a686250a861ee40a88d2d0b7a24a462681270ada252c4bc899f19f924a62328ccb2d1a1b3e21c91630e5e4f1a0a8c46519965a349c98bc315362a641158b4d0c4a150c3f888a5189a049c21781511a8a1d2411386cf06aa577499a85fe8d9f1ee44b7896d142e253c47986b70ada1ffc1b9415192521f2c5a6968d15322a6c2328ccb0fe22294626812727260d5411586250a8617e441087b90fea157c3ab95dd083e05447b582471b76096cb4d86c10d8a351c37284810d9e25342b7492988ca4f8a452c43911491556aac81a2891b185c91d446588ca08ac2a1881d169a31340c781270c4a1094b3d85fe88cb1554b46822b0f7234b4246846512523512232c449169a18940c7834d0a86157c3ab84651a9a26ac4b8896d084210a44a795eb178511962248b4d031e0d343f5846524e2301c5e1829b08525402246c5551a5a1f3c2de822b2d1a1ee42468929a62633f2246cb4d0c4a063c6968543072635143ab968b1a9a26ac4b7896d060a253c4ad856d0ad24b042ca8481099211bc362934d04462f0c214829723ae5374494848c8aab5a341158543169a063c312855508921d4c41c957308422f0c14b95008aab08ac5a686250aaa150cb4695d51a9a1f2c5a6818f069a1d4c41c842102b24acc123965d13165a0c6a393d12362301ab2ed29d0bfd57563f88a6c8aab5a3411587f1069a150c2af8b4d1a8a063c3129271178610a414b855508925406b2e84028aab0d343f888212a0215543ab85f911ba4efc1c095d4a77f192c41d52718d52208421e9270a5ef1fbcb07494d929a262a24fd06b0b6d08ae11593bf1a72127cb468ccb25ee57e622c9392a5ef5a343a98b4d17865a749e3968c90cf02b424587492d45127e3e5881b0d425a343dc8a9915362d343a9849f2ae631340938425068633f431d848b25ee34b43f885532bf2301c22789af122a244c50b894f240e1fe42b8449fad1a1d4c5a683f70d621ee42af8bc310ce1d2421f883719fa185c24580ad093e59ac69685410b7a15a44a896a3927a143a24fc6ad093e59d2433cbc3169a10a4433969d989a464467e486797862d34358855f069a33f424580ad10ce088c1c4838f07be04ec0168025093e02f47fd5085844e10bc84253e39a9a204c66553bfac8a3532306c7cf25ed08aeb4e84212d1a1ee45a68d391a8a1d4c354822b199610ec21c96a31786313469681270a8216f491d8cfd0c2e02b43a7856d12a2255449e83051162073c0c493e1180e0a541fed1d704461b14240850e84575a343548753169a2a6c54c842110420fdc40f96451a9a1f2cb52861707fa313421f812706864efc603822b2afe351c30686a32bf24bdc3f88d2ca77f0d0c3dc844f135e244c4a788f306de0dc43fe8223277e15c21fec6a92d1a59146a6969b2d4a33f430b87cb0ea62d3421087b90fea157cb35843d1a5a17b45e185410b7a0a5cb5383fd27c55a9e4e889cf060a253c9e0d1d7278215a29f1ccfd169a2f0c05694630c163f021fec3fd180e113c42243fd99fa2f0c3a78b4d015a0a5c40f846328c6401471783fd27c619c42758d0ead4b48ecb4656a38aa64ff2b4ed69d1a894bde3dc85410b7a21ec97b56a1a6425a7e4b685fca99b0d0c2118c61044e5332b4ed2052d195a6e3b3875f180e08ac6a3569981820c7ab4bd1ed12f95a5640f8f612bb24c84302891327695a36b468d4aabaf4a0caeb56938dea1e22b48c76909d64a8ab46d68d109e119c6a6568f885a2d32b0ec4ef2c395a364278d4d2d171fac53656898a86049c3dc8343031e1094b3d86030e461c7c5678404ad0f1d448f156858eaa0b8ab41c6e7143d57f635195fcad03052423f567fa25251d4130567d85361012b33d667071959ee1a187b912da25cc94f894f11e64b842b6836f080a1fdc390879cab4b5694b1b8086a7ff1a8c9ff55f9853220943b8939f09ee13e43d9835786ae57e2ac9c29d2b2559e63ad9572acef3fdc04bc0bd2b2e025c30a5675a8c638a2b39c7e90f6559c63a98836acdf0dec3d9566d8c762e42b35c8250aa61fc47685669807e00f41c755238ed6548ab33c23904660982a91c6f52a46478ab32c0d70629598e2319582acc31b9440054218e8e122c276899f284225bab2fd29f133d))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0ab57c6310c5a2d0ab56cd050c762d52b1bc7572c6d4d2e03f934aac7713acb1d56ab852e579ab54d2e108092c4e1a48b12ad4b35549598d06ad470a6c1ff569d890a3422b46c29f04bd5a2e239849aa76b476494e93b4a98b078ca6242498eaa1dc412456558ee21e22960c76525812f3e30e8633179d4e2e3b7938a8e670594399561f8092011c1d25539831e54e29dad3b50c0955ce3a5961ea6631a843a39330a6bf126c2c55331903e1d9c14d8994929b063c4a648e991d2072c0e18fce91d345340df900690df2084b4646b7aae6213cb2a8d4110a6352c22687d126c61adc970960513aa34d432e93308d6f55cc427965526c62d544298d4b10de11343e883492a46101c4d0935f17960a4c60684250eaa1dc41998c550a660b843c488e92662088c3728d5313a2341450b86b6929b207c3dc854312995956427957310a6196c6a55651aca257cab0cc4810b151ade3db87470d6d577e3a9930caae721bc8c25165a2ca16da9a7c29d0ee20ccc18b486f90de5104427886f084211349a786572ae64d3c427886f0fa2195c6a0844d16aa063caef9605a5c2275448b929f0a8a211438d8604a69f213c4378421089a1f4432d934f2ae74d7c9b1cd41031e2d529a7c84f25c22754998d5f31a2d482e9a7812c90df214c210844d06924cc44378d390ea633f441b84ed0c2e2d340c79363080121be4378421089a1f441a4920b2ae61d6c3238b471a3a063c20092e113aa57cc2998d08aae70d84b45520ba4161d6cab98647188d482e2108753090a34745de9541122e20dc5a3929f19ee185c0c7920aabeb063cadac6292b694cc6429886f26621d6c939865b1a3d4cc63a9885310de49cc5de8d1f0cae3424210844d0fa2550497089d52be521be43784210f72213c22687d1069251049988d410a86590c4e695f31a2e2d54b2a95df8cba34d2998c86f0cb6510245ec8bd0ff24cc2437c86f0a665812938c18f2bbd21beafa843d084258143a987b90fa220dc32187532d4a5864aa08915122e4a7cb4e876524e233ec978886f2d461a8c1908d3b2bd634f2b4eccf52bde3432afad605084214ccafa87530f7211343e8969d2d4a578447791cd23da49ecb53c71d10895a965a5927116895a766259271188957d632a87b9089a1f441a4881f2bea49ecb18871d108a273c47993210a825a72afac7b9089a1f441a4881f12264b8447989d52bea5a765a495e118915a2e1fb843eac332f049388bbaac0b214c11555f78c4a5862afac54126421c6442255f38eca2112af0c7b906925a2a437c29710de548a37dc7670df5576614e8318a8371cb439a8788a7a30ebc18c486f90de0af237dc765183112d637d87ed0ed612d436e52b38d42122cb024f41a0f2070c84e4465837e40221fec17302b505460a88c8b045708ac1fe846125660ff43e881510f721fd42af93d11a72150c3a993c7189a0fb41e7834108ca10845a68625024e0dbc477864b1e814f466a6881b25660ff40a887b90fea157c5a68753278e31341f683cf0682049c232842106de23bc33685ed1a5a15042de8f372481119695983fd0ea64f1c6268b4d240a35149e9846519f94ace1fe822b288211846a64f3b85420cf2232d19117850ff63e8822b08921ee4665881f069211942108b4d07fa34e42a18625031e5764af095f688cb3cec6658349103e1f4411584490f7248146a286a1169a0ff469c85430c4a11921fec67307f93cee1fe8ccb045611243dc8d4b169a18f4216941b2c36150c696866b1a710ff6665822b089205446a6846b2d365a742108b4d07fa34e42a19655256634b21fec82102a257d46a286a90eae48ec30b8cfd0ee20ff45e1829d066657cc79d93d10f110ff6a918297015a1d3c48a893d060a0ff2afac82106921ee43a98cfd0e8e122c31d96a317860a64ab9829d189a57cc1e781271a1e57d41b756a38c76548c4338914ad3b4614b4dd4411a995a568f6927a929b1894aec95e112995a4e14d92daad1b1dec9cf568b879e5a26093842506dd5a0e1a48406acf71d543c4565d89ca3a1296dc3ff25b620caaf5c76b1e75576e3dc95daabab1d3cae755c989ca541aabbc04f009a07e2aa6c7b10c29548e21495409d670a24ab08eb2aa03092c48988fd0741534e3129688a4e311341a49270a963034495e53e38ea6548a9c2c9c113764c844bc9384a7a30cc476053358fa24cd29bdc919080d4cd612588d70ff60e8293cc63d085a586a7b0c315050a4af279dc7512d253b06272853c9cd70a6cb484465831e4c84aec891308c925360c78465a962101a115c1510fea157c645822b104211944a68b4d0d9e31341f683cf024e39ac7608d4d08a2301c336965b0bda34b43d287af0b7a583c84b4ec18fea08ac232894d169a1b3c626812702a2322c1a083cf07da1ee42af8ec125ce19ac2108d470bda34b41b786a30a8216f479d88ee9cd71fd41158465169a1b3c626812702a2322c1e783ed0abe3d8484a843b1ade39ac09f8141226243dc012807b034e48847f84f618fea08ac232894d169a0544645855f1ec231341f683cf024e4254735813f06ba10627b0d4d3069e182c20c494d88ca08ac0a88c8b0f7234e42a186cf189a0f3c1a08b4d0c4a049c4a688ef06de108421795771785253640e8979270a4902232cccb02a2322c2328d4d089a0d2440f822b0fa2) (q (ReplayFast.packedGroup 6 0x56fc3aa82a124720624ad89559044608ec1188d55033e350c9c88d2928be34dc2a295b512de285cac8958d0dca044437085330a9311e427d43a3814e253466a83930d8e0e8c5e684372b7e1d5415095b1044608ec90d8d5527a21b9cac88c0f12fa255cac243a3a1ea0e8c2998d188747341c31f87b50e9610d441989c3127a4a4217ac545242d084e99f81ef2b7d02ae041820c814f43d4afd894d19aa20a417a844718ae10cc1a096c507261fd41f687b51a0e1d2c41989c3138224f447993eb06de0db4694897f1a8613b410980a70156142a109c7b526ed029e3e896c5129a33543da83930fea0fb462b82f51052111c68384330e9620cc4e1893d1382264c1a088f306de0db49f58d29024625fc6a18f2d068e23f433f8ab7156634dc2ea80a710ee09ac39983a2814f1f44b62894d19aa1ed41c987f507da315c17a8829088e341c219874b1066270c49e89c113260d04479836f06da4fac694812312fe350c79683470562206455b8ab310023cdc13b8af70a6621c490485491a32465c19982d3181e3fd4b0e80a704262172796c7b51e5a2004268954e9e5b133caa7497f85421d5432086571a3225fc1698ff7035a067487d497f89d6088c17180a50a150bd662b83412d8a0e4c3fa83ed0f6a253466a90f52bf625fc5e68d0705421d5421991a71e5a3cbc40c882715722ad43a588331386270447993eb06da34a411186412b1253b4173944b1a860ccc19c80250122535c8b48c0f2716411c8c182f52c3a346287ac8551a9925fe3a68433068257ec9b891a71386270449e88f327d60db46948223044e19046aa8d071a861d4436280ad09024f7a4a6c7f507260fdc11586b71a5225346b087b529263534aa483ed2d8a315c22195c516ae1d54afd8b57085a0d248d386411a0e350c3a5818f106643d44e089bb11e647b41b6897f04460a4cad855498d6e25346b094931a9a1ed45ab95490dca57143aa88bf0a66355468c86a10dce356c3b595fb0f12341c19992c9181d57165ab8bcd2bf60a5c3a6842d2b89552635b894d1ac2524c6a68b57085a1ed4aa48bcd0e9a0a5c683863f2b8b20cc4dd95c52d79552635b894d1ac2524c6a68b57085a1ed4aa48c0f16264b844e395fb10661d2c68355fb8c7e341aaa4c755053a0ccc2998d191a0e1d2c31f84eb1066270c50b893d0a165524052848105c64d3411195911aa9524e35b9447129b1adc5ab822b1a520d2441495fb1a9a57bc3a98d0724e6350c0c7894d014a02b45e696792d8a315c3dd96bf12da25cc47992e106da2c4c4bf8223181e0a4ca4956bf8d6e08ac6948d0716ae57ec6a6875324e6350c276818f0c6a18024a6c4ed031e18d44a6893712f218024a6c4ed031e18d4300897325c225fc38b894cad7b47b44bf56b7831e5a9630f9484abf71adc11584851a51578627684eb1a86195c68c53df8c524f7aae2c18f2d714f463b8829d06664f4417251df8ea257ac37a91deaa8f03fc5b8553d89da2652a80d28d1b761b7aa34c42718ad3ace19c8eb2a573209c95c53e390423b429dcc1b92b8935a60708d68a73f1f54af953958f864e529b0c821273d4d6639d95faa40f1f0c90353458e924ee229ac3c90a692bde3e09546936b014ca9e494d89da186c28548bd8e924ee41138af6845726d411587b90d6e0d242ab894d117a4d843a58b57085a20cc4e0894f0ea234dc2de9633268a356c2409468917b253411586b70aae1f441a4881f1a0e34dc45e8d54929b19b44a648bd8a8222f2717c8f313260db49ac8800845708ac4dac673129923561a49501162508ae3dc86b70fa25afcaf796b70456170c3188d611a0e2354b628c57024e578447b88f912a626d42b888010902122c37292d71aa923563a996792d4a1adc1158d07179a02b414b86310b8625343dc855f0fa21fd41a4881f28c638bcb5e88d4a78357f449b4e2f8d4638bc6ad85ed0fda4f8a46ad3210f3a23544a993c0ad4b1adc11586310b8625343dc87d10692207cb5296bd8a8219b469b56b78d6e25346b087530c8620daaf7c4250852315c6b093abacf22f329b0c6b71a0d25369b0894d10aa05442af8829061a1ee435b8349103e350c5a58cfb085a197c3a588331a5627042a0961b275611249738d3ca6c325341a487d10d6e1ee4b5e8b571a0e10b49b0494dabde25346a055ef8abe57bcb55c64b2ce14a0614d9281162557be33396aa929b1ee43e88349103e150c4a695ef0c4a063cb5b9398abdf2d0cb558b550fa2150c310881f069222f42af8b4f2476199c325494d8842150cb5587b90fa20d2440f96c10c4222f4b6394d3129a57bc214844912da4b9c9d596c998a23564b3c8bc6ad8f2d3c9028b54ad831f4440f8b4329a610a45dc8d052cf2310a9b0c543103e063caf793612bcd5aaeb6386b70fa20d246a18d611a0e5b0462b967916ae063cb558bccad8f1adc3e88349103e10846a18d611a0e150c3109205117a3552b62c3cf18ad22f63dc88bcad87138c29e48bd8d424acc24587471179473e2a18623270a20cc3888715264225b48e756c1903e534c5ab56bf8d6e2d5ab5ec8550cce0542b5dc96d12e64c84970872108095ae632d8d42ad6f25b44b9932125c21c844bf56b596262f92b1ec6190c622d2a997c7e7265e58f22ccc04b008e1662b59c5430a82375ab58c62f1a095ab6b56863d0c72) (ReplayFast.packedGroup 6 0x3462ac0c7c10c3a21a43a28d551ede2d5c2dc8f3c950b10842189581179916b622c81590b5a44a454288292d82230c56f8446ad832a1433c8ab52b4b213c5544a858b5a44a47b5845925760a0c542807507ea10e45574a8593d6116495d87f106aa26a47b582832dee06242d6912908425bf40ac88c3007a010449383c9155e28f49c995a5153e284c11387c5150a18949cc81272d8225b2b7ec66d1521569603a807300321d5cad24ad590a6054456a49e3886210d44f156fb8c623cf2b7cc54b27f916b622c8f6b25760a0c33c807506aa16b41fa966908722aa455a884f155d16b622c8f6b25760a0c85787f127fa006414182610df21dac2d686dcadef01cc22c92bb06aa0564acd96f70cc20fc2b7bc073002a19dc06c81f8adeb175c40556f387060faa8f0c35723c152d6539898d1d8d4d8638494b48eef2ec40568b4088f31ddc12e847926c1588e37c9622ade3461c0608516addf1f944df4a87950a2a1c04356ed817602fc3aa94d692c7014c4b15539868654e2b4cc2472d315bae90e83f0add346e4851856523790bee3b182faac0b1f54b0256e78e9a10d441956e5889a586ab71c3bf03ce0f0ab70c4ef05ea48bc28c53b58a8a58149da8407139a5a9aadec5452b795b7e3a99272adbb0cc429e56db8dea1b02b6cc4d709815b5e3728ec6a50f1f649435635904a1ce427c9634adab1f4c42248d58fb623529a4cc6123b64e7a999c54326653d4e0c793488a1f1e5c3c587910f323d4a283c50f0e2a141ab69c6ab0d521c32b68c8252b655b3e50b9344aaf310ac3a68297122e2714315818f10661e3c2024ad38e8e1ef431388328dc71a843a384eb10f11b7e07c83f088f31b8c36f84792af10bee2258b1304962b4c17d56cd92ca097c1418388ad970a2c11f56c786b60aac20f56c59fe2069c89856c191e60dca23ac75128ea4ae423a9470ad7f0e3c1c5828926ad4a1e3b09286ad7b18fc3a592f2acef024c01855ff904a57fab26c22723ad58ee3cd8793089e24648ff562b807e00f41c640a7814e3252ad0c077007e00f403a95a0a36f42842b391b698cb1d8463253eb8d424faa375ccc70456321a244c4890dd61ad2b0ec42d0c6e4b6aafdc76b28e557b626d84bea9271a84a49531d8e8e481c316931ca7471d549d14e6b903e39aaaf0ccd52baf10b45ab55c58f1203ec29e55b589de575a382c7cf0e09563607683072c993feeaf68ffaab13113c2288c7cab0b1944800556f857e039415d55498b860542a8fc99f25aa25bc3fc8a17240d524e3a491fa97ef1d943b38bf6a66313ac998531da63a58aa433c6391ba6219c4e1545f85365872a25c42d16a521a6434862324d1484e315842d24254fae24587470c5a58ea9e8c7d710894ec63168541276132866509174a76316ec2b4539190361d942758995122a27449d883fe959f206c1a48acf24f54b2631f92c8a68f18e490388bb10654c6e0568ff0a5cb55bc4d552918bc6203a945c4eb263548363b687df2305482e26c84c0a32f12042c251838ea21c04a8b8f6f0d7e4b9440650f589ca547a369c6290da5411e1c088148da71d3c3694fa98c560bd279ed63f024e150c9064f37887e20e2796c0270056068a736c281043a0bfc12f4483913e23342414def8116031a4bfc2d32ad123de0b58101241512ee7e581c720e90e8e2458dee814f029c6b09185074634a43dc8b57014e35844a68cd5104e1f443fa8393084210e41f696c518ae0d0409393eb11de23dc4a984bb1a862074312854310f6576c351869f1cda34dc6ad87ed2c1d12ee21083a31a52253466a80a71ac210e462b87b916ae5b141a093eb11ee254c47a893d024e10ec5e68d070c76576c69b86691a324b4432a8d4c87472d5c0538d61129a33543fa83930746350c2a6864509760fb4b62883b08762f342428d4d1a0e02b431a96768977191421c883a8747029c6b0894d19aa0e8c6aa875709764f1c62b4957817a565c156841c8977029c6b083a31aaa1d5c25d86471a991ede012807b027112ee5ab8d070c520e4c3fa836107da1eec1e78341074635540538d610fa212ec69b85c1117a1a8c79e8f371ab615f437a92d68977152c0538d61129a335425d88768e07092c6ad44bb9a0e1eec1e7834116ae253466a842f015a12ec111836d11ea24f418292d123ae0ae468c82950642238c60744bb9a0e1d3c5ab80ad085e0ac41c987f506c20fb43dd83cf0682029c6b083a31aaa1d5c354894d19aa1f4494686c50dca1c0c37a84811ab64f7c49d88f3251638bc1b788d70b72047c60786870b0e4ae4a318fcb01f23f721d1c81d16ae029c6b0894d19aa1a843db83a32d8a315c1a084851a9a4f4c5e6842f044e17541b686e50dce23d44778d5b127a49042a28d37097634649688d06917b207492c854525b921de9e98bcc8bab10bc45e43a3814e35844a6945d19a9067e2a28fa8814f029c5ab4111854e4d1a053c7b51032253466a88270726029c1a790f51a0e1d2c31f83a31ab604445e684351066270c50b893d060a067c2858d550d42481c694945f1a6e57842ea8d1926ee47ec6a1965b181d175621a865726ee350a285c0ad0ea21bd4285419f815a1b940cf8d550ea2142e8f186c10902088c8fb419f815a067c359850e833f02b48eb87230a1504463b586ab1a0e18fc3a5834f104e2ae455a8437267e))) (q (ReplayFast.packedGroup 6 0x1aac6ad8859288e1084b87873b0e525bfc0ac844519aa34dc17180a51a0e18fc41989c3138a4b7c4578ec7039e34640c786711a853aae14282609d4f3a9c75582b31c255c7655a832510b2511c9ac8442a88f1ebc35483891aaa5c746b04859864a5c2442c87af07123484a718c5690b30c943d087af10b20b4cb8383bf08b2511a289c5131cc559fe27396d2a88f1ebc42c83252cfe58ac221485990b21112a1ac281215d21663d784472c564d621dcc6ab0d5e511cb8497230502098419983b9088a07449f043b9a88e5c8c35586af050209841999709077205d407b832525fe5c3c39d87af071250d455a80871ac221647ad8f2f26c2139c7a887fd1abd5c8ea2397090f421ebc0ed83beae4301fc03e96d2a88f4bfc3d087af2e46511c39487310f1213943d086a90d565c841428183101e1c32b91d2ff2e455c967748f1b05663892b91c7a10f5e0f041df81752e431cc435487290d561e2427280f9050a223c3864ef79e4e3bdc1598e32ae3f3c6477382b31c453b9613a82791dc95b8e2408588864b00fc3d087af0d521abc1928287047e0ccc85796e3077d0c96192971905163daa1e9cef52e110c96b8983d306495c4e3d0880e864b00fc97f83251b7a3be2192d70f064a4bfc3d0880d04461aa435794b70f0e5b2c6aa8d611a9a1d143de959113022704b8984210d0a20cab89c4e30f5e0e2c0bf971e864b1fd401f92ff07261aa43578ee11d9252dc3c3870b2d960d8476282b104f20c94b9082eb215e50bab87c7a10dca5c3c406971287a700fc27192ff0f421ebc07c8183010e09fca7343259d923b141e991eb06495c8627181792612021c7648ec501b64d541e9571f807e1cec39482e5046a03d4043571d8e761ca41708c57157f2afc5e645a98d561ab42d484c0adc71aac357879f2e124bfc3d087af0d5250acb2a82d10716042c0f896e3207d5c6e77186b31e195c4e35497130d565c42b3fd2ff0f421ebc199833905a642bcb3f83beae331cc43948788ae1f1b9439887292e1e1e2255fc431157d5c5e55c8ab52e2a0f8462b94e50e8a0f2439d8729138624f41b98bcd26160b8c74f80a50a623464a2491e91a0d0dce4e088f31386285c3de87450f5a10c41138ef30d720dcc08f85651ad7162469445578f5a185c2c28d6b0aae2df2b8ac6a90d5a5272b87d70f0d565c44b8786a92e271aac24f8e04ae23356c3738d5eae1f1ca455c970d80d25c2e6f680fb1d3d5c263d087af0d561abc1e0879f285d526ea4d8ebeacff1e8439d87af0e520b8cb83833306720f0cb3f815303e240fab83c73b0e520b8c1998339215d5c163948838a32f185c8cb57038686109c1b6569b844e2f32af6c6ab0d5a57b2b3fc7a10f5e1aac35782612dc5595635486af059e5756143823ea61f4c3c71b54e7877e511e0ed83c2a7fb044ca7353998f4220329c9d3931a914aeea238d4c9ed71394b694c77973a31ec0938dce8b5b0cdcb2a449f9ab61b9c6aa445398f631dc3738c7884b31cbc39b8788839b214c0a8884f1b89055e22c867908a616b49ac8f6b25760a0c336825907ea055c24f967f08421984b7c81cca72705446e341cd87ea05f40c281cd2726350c5ab8c571a52353430f81272a92192c85641cd831222946298b531a7e34946a487c7024e150c30f939912da25cc4a788b1039a15b2452c8532e01096ea23969b1a91096622985ad08b219e4b7f93591ed61fc41aa89a90cda209c12c88a5267e4e6caee93fd1be6567c835818904b657546ae8bc91aae34fc6af8d2518160a543a686a30ebe573c68155d59be657544278d431ab62f346948c0f0d460a543a687632b9e341aaeacdf31a4e35045e58d591ac2303414a86a30ebe57546825447a88e35744288d5ea88f5104a23570182a2347ab7fc2ad0332567a24fc5ad0fe20d5422c89a925763dac0ac818502ae06640ca849eadef13b42778cf4ab6b1a8c3b095b4a72719e46af52f981ee571a88dc4e325f1275e26b808682af116495d817d030a16b47b582830fe20d544d48159083e5bdc0ab82ad093d246e88d912f05663f5a25cc1511a91127e3f8825b0972127a229c66106aa116433685ad26b25be44eb9393061a0a84acf818902b2230c41387f111fe4a3c22987f50b1e1934b7e891b1a962d3469c8c4d0f82150c093939912da49340eb81ed129e42b4840901b0ade037c102491b88b2114c4eb9393123656064288b5492371164336845313ae4e4c48d8a8590a2350248dc4590cda056446185ad26b25be422989d727260a84acf81892dfa0c3448d84210a8617fc4b988b110a2560462a8d170f8e2a12b7ecd2710a2347ab1ed087168e36ce6d98d1ea10f58f45a686251a71275e2d6935913ae1984b7c8f3d8cda5aaa542c1271e7a073634381cc93af246c22c81591186111a48dc5ad0fe20d5422c89a927a9114e33c85ad26b25be46948459150a19e422993931ac1114e542867908b20564461835511fe16b49ac87f11ed60e4c41383f71b765bfcb80928f16ae049c6b087f52dfa215c6aa89d7044e246c2299086ae0319e45e656ff88b20564461867918ad5bf6380928c950b19e454256f7ab365b1c1304a858b5a4d64b7c8a851a51560622c92bb06aa23fc2d68f6b05061fc44d485370a62021a542c4590cf205644618c57150a19846a6866d1a861fc4ac096c18cee) (q (ReplayFast.packedGroup 6 0xa64adf94ad1ac2315c4e189c1138e1ef41a08215079a4b7c47e83a526de4abc083859308e258e2a59c6ab064a1abc17582671e12525c2068325014e1aac6ad86a91aaa1abc17582671dfa0f4c3d087af101a203c37288d7131625ec43294ad179a5b2c9a2870b1dc6315c159838d1c3a03d4a9654ad8d52355439c87ad053256fc6b08b5718ae1d1497986170c5618546a154978e761ebc35786ad083a06640ca8ab9156a00c2853c7bd0e8a587224fc6871ed11246041808507d50f4e24f90a7093e0c941e987a10106021426f8490a5773b5c76186cb1dc12e7e26884d31ed12e4e0be96f296fb1aac357947a961f1aac35684c10cd212fa504ca0916fa2e7c3178b92941328246e3863d1bfd282631b86311ba1127e24f8a0907a60c943d087310d521ca435586af0f1212dc14680fb2caa098c95d8185161e5c6c6ad86cb24422ad44b152bb864a0f4c3d0880b014d48867b386b31de13d1677985651ccd127e7a28a0907a61e8435486ab1016127c6af4f4589c606141e983250e621ca435786ad0f1220e414680fb2b5a543ca868069157200c2652cf7d2b3528261e98f71064a1e8439887ad0e521e2407d84b7051a52947a28299107251741c194971d063b84504880b1efe16242b28ce3141732944a68dce94130a341e98185244238dc0dc8a0b14124bd27a2d2bb15723d1295dc3d30e521cc43c4828d064a1e8425b8f710f5a1aac356880b1efe4aec1f9853302fa05dc25f8e830b123a845d98f790aca16446dc4f4587a61ca43988789051a0c943d084b701f6061497a80691e8952963d08ed507d9525e1f893570d3a3e8aa0ed4b31cc54f1e1c18d8aa63b526c7704f7d832a066494940a7814e357a795c703181d2c5e66a95d71ac1297e3e18f2a87a71e1c1e947038e0632521e9c3d30e12297c40486ab064a1abc14882630f5a1aa435685330a76126caf68f7d162e492c4ee931d278e50241258c94a8131aac6ad53c79efa303a98ecf111e1a39a42b28d28962f0c94355804f14c22c5c51b8bb304962bb47888e890b223c3a7beca5f0e620a4439d8f7d263a2ad458d531d8d5a0f4c3848a5f0e621eb4148853b0e763df492586ab064a1abc131831706321e843d780751dea07ac0699408a6131cc439d833701de0c6252fca5f0d560c94357829104c64c24398873b0f0e0c5a984ca5f0d560c94357829104c61cc439d8787295932ee07b83f094bf35341e988090d560c94357829104c6297c60786df0aae0bb43c38c9d9d8a1a1c7914c6199aa112c64a4a5f87a6202452f8f630d0e1b7c7674a5f94be0c94235873b05220c941e9880918c20fac39493c70f5a1ebc0348c9d0b125074b79841d03322ae49494c9d8d521394356849a98c31eb435486ad010605f424d858894bf35341e9930907d2202435583250d5e0a4413186e50d52303c36f855709ca318465d8a6114be32940438537193e4c7464e530987a6202435583250d5e0a4413183eb030235342ab91e518c2303a8f2c3251929318635587028aaf3c443438ec287a71aac3548291064a1c3404183f286e7236c15f43258f421cc4394837315722ad419287892e162032192c32505322f3455a8ab90d52355435783731b7a08fc38483d30aae0f841f28e9f1012315c58d80f501f2089c6a683b90d0e3bca2abc32506e60f4c38490a705322f345598ab7156a2ae43548d550d5e36f411f87f507261e844078c610aae05e49848c5726c2089c06d8eed1dce3afc68384871dca4792630c3731b7a525a55fd3452d2e31821e9c3730e121b943548d55064a0a645e68749156a2ae43578dbd047e1ca441c84210f42529462b8abf26c23a7c1e954a58e5220dc3d783e1274e0e34a709708a44303cca869220a88f139c98545138a26397e0dc81a71cbd4c2e14796d29ad71aa435795d495b70fc410681750102525a1b9c32505321aa43578d5f1aaa0dccb8c96cb179a1d2455a87a10f5e3dac148828507860efc224855718ae53349ac8cd48aaf0c94394883908421aa46aa8299179a1d243d7945d071a2d5c66a94cb052e49cc6838d43015a474a1b9c0fb06e61aac3548d552e220c9414c8bcd156a2ae43d787290aae20e441b96550d2e138c77d92f5299e089c1c68c568aaf0dcc35586a91aaa5c447bf8d5f064a0a645e68ab515721eb4394883913f6595414694191df6089c62b83df010e2c6c26e95491ad50dce1478f6a864b0c94a2382911ed60dcc2108d610d5235543a28ab51572511c192970f07c20f949b0880918ae2afcb8a853b26165c5c2ab8bcc957f0c8419d8337179a303c1139345052a2b6a1b9cab51ac22ae43548d55288e0c94a5294e507c20f949b08c5706e60cec55f4373864a52941f08c57288e202455a8ab907ca4d84a728d610d5235541e4873b0e520b84b8a853b179a0dcc2abc55726e15296192944728d30a447b554479ac22ad49ac83251572511c1f083dd07be3d12a23ccd52e1e51a42218f5aa68f2ae439d87af291a1074af04f45956a2c6c95d4f2b8e8a4d1a42cc7292e190ee670b8ec505663afa192c3250f5e5c741c68ab3156e2ad43548d5507722164a2392ff2e1e1ab45ab9723285e4d64a4b844504d20a141588f451dc23cac1a2816d29e252947b884871a0d5c8e55a92ff064a1ebcb8e838d02164a4c5ab811f1ac21aa46aa87bd0e8a) (ReplayFast.packedGroup 6 0x936024827110e1079e02480471e1a0ec474b40a5973e133407d89631ecd015e72780a51bde015c09440038006079c1c9839b049a3a5a0f3cea903cd09360ed81d91ebe382472741e78792091c3d087af0f0e2034a738c90800709bc02486a90d5e3a6401e86e903ce3aa465c89d71da603dc0bd88a104a60f5c74b89051216174c464824d000608449628eed050e0b4471480dd1c9e0134744911b010e3ad47b484d7000a3d9a4ebc1e719723aa4374826f00921aa435783d9120a242c464824d000608449628eed01c60b4471442539d3205cc02781e719723aa401e826f01ee22841eb9203120a3dc4464824d04a608443658eed1ece0a1c4eb4cb982ba05b40b88ed31ed21a4c92a41e78dd23a6401e826f00921ce439d86a90d5e0e6c1cb8e971ebe013c08592931dd607c40f380a31da6393c75a82d102da3c5ca7794bf26cd1ba674c83c9048e1e8435486ab1d523bf474b942f07361e1c7b8880d19721ba465e4efd807a013c0b985a924063dc274cc3c91df63a641cd8e971dfa16a4797c7871ee13bf61e48efb1d320e6c74b83971ebe3bf47698f171cea3bb41b38169297a09bc02492c512163cae75483da9e2f037c784c1f11c9d16a62638b9f099a16a47b34efd87923bec7758e989df71ebcb2a838b28553a6673a816904de3bb41088367049a232448283d091430d84a158eed06ce39d41088d2102723a5c07e839b02c63a6445081449d533aa43fa930b09ce1ff47b44eeb87360e5c74b81db1ebd3aa63fd8f70893f3ad4a89849e919b52bc7228e7506c206e40b38128814b029446681ef1d513b8e8448f669d5303f475a8101020e39d474b803d009e40fa74cc26f07360932466c7310e7623344c4c31f1cd20c6a466ce4f1ebe382404580dd1d32222c466800d0d561abc1338f0d1d523a5c08380ff073e3ad473a824d04de09ac79a89891dd93aa607e80a5009e07a475a903f020200f473a4e098d561abc17582f91c113a6635586af018e4c041758e0984ce3c324d9cd3b044e2f02459c0df01ce391a1e9ca9f268a284a192cd5110a63512189c2851ed50856398873b116505564d9821502aa11241928c0f07a60c4a459c04d00a20c7a1e9c7310e761aac90d942b062d0c4e45982151c1247940aa83250e761aa439486ab0d5e0f4c1cb8e991dd23c1491f83129d33085474c88b308850f4e45982151c123a641e984431e5d3a664d98c0f156a32924d9d1e502aa112439d87af0896335455c8ab5136508568f2815508920f4c39d87af2c5608542258cd5157226ce7be841e842b303c0aa8449064a1cc439d86ab042a486c18b83331ad508560aa8449064a1cc439d821506663a6418b4215864a08541e58e692e3108561e987af071a0e24459815508921cc439d8317063e01347448214916747940aa844907a60c943d087310e761ebc35486af05323aa466a844b136658ac55c80a7181e20341e596cb062e0c7c1c680ed116526ce35782990d52090c4d981549d531abc14c86a902aa11243678243136747941e983250f42029c189880d0dca26ca6dac39f1d1d26ce7738efb072e0f2c77148b38f422034407817f26c108564d9844482ab0c9464a8325014e08546078db51166055455c872906660c9473493090f420f4c406880f2caa1ebc447817f071a111a734c6ab0d5e0a041314ca5994a0144734447188e23b22734c7310e76117497d8ca49b6b0c946da87310e7639a474c83189cd336d41928ea903ee39a2754c6e52e3132963d78ca49d330f2cb8c4e89807a1abc3568099021a00c2734c7310e760c5c1e58f649c970d2414b92da9b6b085460748b391660a6410a83d3064a1e843d786a90e521abc41b8db5101a4b4c407870b2d960f2c1c6817f2876543c9848c0e9b6b0c94053469983061a62459c6af05321aa412188b306263baa459c2151166117460748b382aa0a6421f44538372386a1e5c6ab0d5e0a141314155842a50246da81551e8d0c4e62b969b1aa905560aa81f51d2105560aa83d31e5e0c943d087af0d521aac357839b1e0a098c90d828507123d6c406845282ab0f4c79783250d561abc1b083cb02aa3c1413182670626486490d80811c963c6ca7188b3221a3aba459c08f11c905561e98f2f079a0d8435486af07363a440aa88b3010205cc12094c282ab0d841e98f2f0d521aac35786ad0216530ca5b82411eb602143658f4d02aa1302459c1e703b607c47578ecb1c96037ca7788871166080409c8b8e9b6b36d4704829918ae2f342178b569c13315c6b0843316ad36d610a83d30f5e1aa435783890716303c6da96cb053235849a393a29b6b0c9405383d327311c0e7448ea10d963a62238d4991d85085619286ab0d5e0bac133821508d63cac7844215864a0bac39d87af1c12107c238841d0d561abc13383d30f421aa46aa8ab9156a029c3818ea916ae36d476180f703be390c04782152ba64d844064db5acaa1aa435681a50356069c7348f131c3a36d407982d32e36574c9b08f169c132ae455a8f7c88e30bac19286ab1e562ad455c86ab0d5e0c9417582671e123bf4a4b840d07a61e8439887af0d521ca43568d55014e52cc0188089042a2f343c4880f09ce5b2c3858ee3044e0acc62b8e1d071a03d40bf950c842b1aac6ad87db0ec62acc55b86a91aaa1abc19282eb04ce3aa470483d31e02)))) (q (q (ReplayFast.packedGroup 6 0x15e0038eb50202018c79a816900ae04a444988b5020a3b4c0ed8f1f01ce08020edc063000e3ad40808f3502d2015c0948899121a0294795410580c63cd408280031e1a39a4098c1dd2e1104160828eed000e3ad408080631e6a05a402b8129112e220c78f81311c520acc0814131a8c6041477680071d6a04040318f3502d2015c0948899121a225c46280a50d560ac411794071e1a2cd40988f7106260ba41e5413180c63cd40b486e707b504160038eb50202018c79a816900ae04a444c890d014a52dc7b887fb07b5040e04680e5015d015e0038eb500c63cd40528169023e00d43d087ad0f5e1e9c35486ab0d5e1ab41b383651dda3d2c01f8efb048252dc575824324ae0b5c78f80851ee20ac47868e2901ca0124a68888110ea0c9c2d48f67294241ea003c0631e6a047c003836106ce3bb477d94b72e31001e0038ed32aca38a408180631e6a05a43d087af03da393c0ea81d107823d7c7048056820703741f94007800e037c1d6400780c63cd40b480070401029613e82791141001e0318f3502d2047c01a8e0b0d3e1aa435588b5116e22e444992c311d602947768efb1e3e09e4081836102520f6c00387f50ff621d47b884c7248d040e0318f35023e3bec78f827902d200d435486ab0d5e1ab4a5b824324ae09047b882b11e1a021419383231ece0bbc25f85251c9d029645b92c3116a23044498169006a09d41b3813102520f6c1e88007001a041408187d10f7221d4114822d10f61d244be848880c7029478f84b71da6039c0f3806303b6224c982873b0e52559471483f9015e002446682e3163912de0eb8062814b018c05281e703ae3b4a0f3c06303720792052c063014a0796ab28e28814b1e1c7b880fb051a018c0ed93050f4212dc0f28e4f011602bc158833d014a3b4c0c08ac103aa08347b4880b042a2c6c3fc8aa8814b12dc0ed930503ca393c04580af056203ec1468d6b1dda0cf417587871ee209dc05281e7112600d40b3812901fe3a5c2d48875111637ba0f2c0a500c6076c44981d31da6059c09480ff03ca3a5a25bc4b700c5029603180a5096f038c06e8ed307e7074c72740a580c6076c98280a5015e022c1d6c1ed1c9d04be2e285d0814b0d847228eed0f0e3dc413b81e7006a089c052815d030a3da45cf87f90de502961b08e451dda03ec1468787044e3dc413b81e7006a1aa496587f51f462b0476981670de627fc052406383b64c1475a83f31c5206b42968f1f025e1e1c0318f70825f076c75a83f31c5206b40808893025204bc0b5815f0abe3da4a3c8e9680c7076c9828eb507e638a40d6852d1e3e0a3425b8ed303021cec1b0806307d6016c0b5815f29a23da474b82b1293e0ec41d6957b25f114b607283f929a1018e25b8ed306c23914776806303023ad41f98e29035a079c0ed9305006a0a3496583eb0fea14b406e8e4f009a1a6c14c88588d375634a6d452d84ee534411386f280c712dc76981811d6a0fcc71481ad0202076c44993050d52017c03194d10dd204a41fc8f4b1e3e595414687871dda3dc41138a9f014912de75a83f31c5206b408081db11264c140b3943f0dd204a415883f91e960d8478f828d01f61e1c29643f39d6a04040f381db11261a6c7698e7902ce04a41b08e451dda0fcc25b827304ee22821f9c69d04a63dc42d483f28d3b03d401d8f69173e09342658f7102ee3d9c148922883cf01240f38b7d1e191a6e07a81db11260fc434e869b1ed250447b646e98202076c44981af02520d841b48e451dd912de07a8eb50202076c4498ed31cf2059c09483611c8a3bb41b48f4b096e3c7c146878705a614b619e94a527c210fa25bced302ce3ad401a80e710ea222c25b8e4f29de0bbc1788f0d1ebe0eac5be44b78076047c3d687af0d5e1ab40268091006207cc08e43f98d521abc15882b328523bb20edc89d03b61ba45be41db83b63a5c07f83f9113a138c26b84b71ed10fe60ed8e97113a03fc3d087af0f4e1aac1fc8f691766422425bd4f51ecd0fe678681db1d2e232444e83f313221e843d787a70d5606141298f71135a163c8448f670d221b2c2fa87f50de10fce35586ad098e09341298f71099a2bfc7b34253852220247b5424d898e1e843d787a70d563da42658bb31dc5076e1f98f5f03b638a425b8f0883b722241f98f5f04a60fe478f81db00f203ec0bb824d2b5a013c78688cb0d521abc1688eed042209ac12793611ee21b2c26b8f66896f222412980dd1bdd076e07d828d02ee013c04381db03e200ec7698e4f1c523c5c6f743f987e63d7c25b80e707f112de786826d04a6239c19543f983b63b4a129c3f31ebe3c341298f1f05de3c221f9c177049a3c3422483f31c120bb47278f1f01da0fe40aa828d05d61124ae383eb267e56221fcc7a10e6221321f9cf0d04a63c7c13688e703e6393c070832a84a709340bb828d07e61e843c384b701f63e8ca8785a502b509367868253049a059c0ee8ed2849b0eb47af8393119600d435486af119232e47b885a9049a21841088eed007e3914144823f07024cfc7a583f91c9e038406e89d687f3013c35586ad27fa3ad41fc8ccf0d963d9c29685b3098932e61d68f5f0726232c65c8eed0422218643081f31c9d32e614894e51ed5275e71482d11e3d2326136827111433cbc78f42538726227412946e987620e4c129d4dd1d2d) (q (ReplayFast.packedGroup 6 0x3b4c756830c825f3da41e587ad0b0a000c73a94cb1d2e076c052810d1d6a0094031812f0d2a3b4a0edc58f0b22076a097c0630cfe080c06d80e3017638a2052c3cb0f5a16140018e752996093474b8f691eda018c33f87390bb204ec7698083176604a47b38591014a3ad430a810703562dfc399862116b502967b483cb0f5a16140018e7529963a5c09d8083176604a47b3859102fa3cd405285d91da609340b280471eda018c33f81e507e6393c5b789f701be04ba1e5c68d00c50c1e3d087ad009e014c2db419397a62f3c5e84175809a4e02031c0031cea1aac35680630bf20f2c183860b1d6a05d4769817b091219c40f081dd098a393c74b8f67011e041c0c988a9113e53d47b4857f07f11226336806282eb018c33680031cea127c74b8d21091205d40858173274e056a24fc4891ed205bc03183070c163ad41e585f9093e2c3c7b3859128660224046942d1c51127e6f681748913018c18380031cea05fc2bf866d07f3138c2f743079eda0c1c7698685000639d403187ad0e7218541e5803d0d5e1ab44fe91ee8797018c39c87ad07963db430a83f31e9e3b4a1f9c0031cea070c0e08f4b1c52540ca468f35009e014497f8e971e1a0e6c52b43cb82ea018c0018e750f42182c75a83cb287608b476981a91e96541440743cb80c6182c75a80031cea0094a168e29034e08b4769430780c6079e39c87ad1e9d05d60f38ed302ea0c1c6a4432385e22392183c0031cea1a143438f6d064e3da20bac0031cea018c33683071ed205d43fe8f3482eb000c73a80630cda0c1c7b486ab295e508c0ba4307807a1ce43d6817f0bea17b4038857f032e1852174c17f045f138c2fa41e783ce018c11781e31ebe078472780031cea05ec0aa87310e76495478f831b10a6213c1788151185a5b7c60d422f800639d40bd81e702aa018c398873b0f5e1ca435586ad0ce207840eb81e30cda13147278eb5083e3d7c7b3808f045e113c92a87891e3e3dac13488e4845f333c67284a919bd079e3398062826319ec5b6406383ce0ba40018e7500c61e84398884d03c63b4c1178729053220e441b864b0afe3da4183868702610c1e03187a10e6221340018e750706118421f42e98c9e0d947b6422f8fea018c0f380031cea08bc1748f710ff21fec71e8f691e6a138c18394cf07963db2174c7a10e6221343fa87ad0d521aac1748f690ffa3cd4a83829109b63d9ca068e970b6e53a2174c003064639d2117c7f500c6000c73a822f1ee20ba47b4832382fe139c33c85f485d31fd435486ab0ffa572479a422f90aa079c0018e750ff21fec7b48f35060e0c8c7b6861f16a9018e1178f6d05d2018c0aa83f30e5220e445287f5000639d435486ab0afe3da43fe8f352a0e0e0c75e43f3845e193c7b643bf82164a4a117c2e900c61fd40aa81e70f421eb43d78617077e187c31581f112ce1614117831304a63a5c78690291e6a0e6c65943bf8c2e1ca441b8853109e2e42174c06303ce1aa43558f7105d23db41df83cb1c7a18745cb86e717350f2e35486ab0c3e18ac6fd86e71bed0efe17481f0875b1aa43558b6085d3018c3fa80031cea0ba4193c4e3299d0ba67b880630ff23da2031c0031cea1cc439483ad00c6193c325857f1ed20ba43c483271a921a1c769817b24a90ba60018e750afe3da41748d490d0e3b4c27281dd17650ba60018e750afe1ca441c87091e0e0e0c6908bb280c70eb433e80031cea1e8435487290d5e193c3258299107215fc7b4806305d235245c58b25064e203cb6583831dda089c59942e9800639d4398873b0d561a1c769817b03c649540f081dd1c563d7c18d8f1f1c9e3a5c7b382f10b222caa031cf690e5220e414c80630d0e0ba2031d4631c523da40018e750f421aac3568d4900c614c440784c107063d9c69085911d2d0eb60f387291eda20dc1b2d42506ca187c3148d8886cb2e4430d8b66864f1e84405830710190c8e2bf864c860f1ca441b8839058315fc9e3422f800639d40f481dd29c23ad476981ab1ed9079e0018e7503ce3db4117864d0afe3da41608ed30d0e34e2117cb4b03ce3db469c822f05d33b4c160c003045a39d2117c2992cea000c73a81a7093d08b60bd956683cf079c1168b871bd618fc6bd422d83ce0804114cb890c662d72100c6350c6e36020f8c729106d079e3948617106d07960268e8883b704a47b341758ff23dc2098c80f1a9104a635586ad2db1018e5ed80ad1aed001e0bd80f10419000e00380031cf2018c0f240038d2a000c78f81e31ebe018c71480f10e621cec35586af041a2b6c040817504c63a5c7868317073e1922031c007035a06e475a8ed303aa018c0038003035a3ad40dc8ed302523c3478f8f350f421cc439d87af1ebe0c5c1df82ed072e2faa094c7a10e621cec3d786ab0d5e07540e981d106360f041334003800e018c79a86ab0d5e04a471481b9038e3b4c7b680f700063c3414082630d1e2b6a094c0631e6a1aac357812900063c34140813104c504a60038ed31cf206ec4bf8f4a820b1abc356803b2ced015e1408307215d001e0318f3502d2047c3d786ab014a001c75a810100ae0d841c681291df6224478f8887020a393c2f98393243635a47864105800e3ad408080631e6a05a402b836102522264486811f0f5e0e3405286ab0be60e4c90d8f0d05820e6c7af81f11d2d) (ReplayFast.packedGroup 6 0x1ebc35486af0b0a07ec09481e703d63dec7ba81db01220b443c3838910223e046b784db1b610246009829902ea000c24087ad0b0a07ac0f3805b001a024402e41eb8e721eb47a7896881231ca439d82e100761ebc116838b0121079e0ba800309021eb42c282990026003416981e712d23c9c07081e11cad05d614c80130c9e05d40efc671293d05d614c86530f5a004c0018481018708b42c4405b8026036c02d83f080bb3c9c0708e5680b71a54009405598aa213c6294013816605d47518107001a036c92480b31d46003435486af00b638fc070808f1d8a0b443c38ebf00aa1a7c00940558d5e016c355879f03f1004e00180b31dae11bc770805500ba00e476192bb0422004c42e8935119612b4061824e82eb559400641738532518a02dc03b0d5e1ab40ba400d82e6003407280dd1c8e02cc0f08ec4801b09440fd812903fe05cc06e80b301b6000c24086a90d561e1c0ef800d072639a41f88e871c7e3b647708ec325763b5c1cf85911d9e3784a4d81eb295e144c5c1400d83be07fc0b980dd0166036c006805707e238fa006c1df0f0e09440fd812903fe02cc02d805f00ba036c001824307e23b6476192bb1dae11bc2c884af2a5624cc00694fc848705cc06e80b31d0e078471d41df8f0e09440fd812902e6037405987a10d565c244088e6903be12ac1218e9b1d423a3c381847089571e844088ec90d563b6477092bb08e31ffc65e4243ae1239a43d08787102207ec09486ab13f632f465594130b22078472841dfae1239a43d08787102207ec094847103be27ec12184ab07363c3c2c88d3284871aac3818d5683bf5c247348e4903be090a0fdc7a10f5a07ec2db44db80061aa47a285652a923a0c72e86b31bc512ae79c839b1e21094606d81ff1ae6138c0b980e501ba02cc06d800309021aa43558e3f1d8a0134292878700ae3b0c95d825125ea00fc98e8b0884a33b8474387a10d563b24b84880d07361fec65e41ff8d221e843d681ff0b6e197432441ff82e602cc094825103fe123e34a8e8684a31a5476c41ff8cfe039406e80b300b6017c00186a90d561a5471f8ec51dae1e1c02b846f0b224aec2578d791bc224b424589610b9505ce0b98e2d291604a40fdc4d7176505ce0598e1702e60784706417382e638440598e1701b6038470f869503f608343c38e371c1e1e843d780830302060c5d98efb1c460e344088e310ab6386a0fdc0e11c3e02cc70b86950b2251ac71841738166385c0bd80db2a6502ce02f80db0006038c06f84db016638343c380571c6e38742928e2d08de1b2c0b98e1103da384c08381fb095e15448ee41fb8a4a38b42c88e310a4e1a44b6141738166038c06f81f31c1902ce35784db0d520b4406f80030f421aac3c383af1cb63904359869f1ca205cc0ff8e53091e0144734879f072602cc10188111c9209443ff8da7095205646f140b39ca639440fd80031c7602cc71c948d03f1123e06f83af03fe394c34f8e510006136c3c38e5b0d5e1aa41688e410d661e843558e430d96123c4058e00891f1e1c3fc8e5a84a3394c72d87a10d521aac4088e490ffe38020ffc0df075e1a7c728800309b61e1c72d86af0d520b4472086b30076036c35584e303fe38ec3748e430d962c2c97a97091c920e6c65b41ff89c6000c06f83af0d3e394423784db0f0e396c35786a905a23904359803b00be036c027817925ea021c72482811c861b2c0ff892b091e157ca3c41ff8422017c02e88d1118e25d412894f9079e1bba0b9c00301be0ebc34f8e5108de136c3c38e5b0d5e1aa41688e410d6600ec02f80db0a2207fc027817309c651e40bc855f010e123c14089231c8624b4256417380760ebc35784db0d520b4406f8e410d3e07fc02785111ca2000c3c38e5b0d66017c06d84810f5a1ebc72985310956390c1408203010e39240b985351c7112ae001846f0d6612b449788c1124a53e424783610abe159486a8e3883ff144406f8e510006136c3c38e5b0d661e843d686a91c7612ac271852f1ca616dc2c88dd903fe2e02255c0df1c76000c23784db0f0e396c359805f01b61aa435585dd1ca62ecc2c884ab1bc22b9c49786cb124a390c2478e6905021594b84808702fa38e22eec0df1c76000c35984db00ba036c35486ab0dd2390c25686cb12662c2c46892f50bba3922374c0511cd24bd4b84469f8a421922292c5250c911a76001848124421b2cb8d469b8fae0d249da46498d561ab4aa14621919e051226dc4db075e22ca2f9c4cd2589114ea47965508a6399a080c10116e11746148899887571cc439d86ab0d5e0a0c1308263246a0eac07d93268b8b2dbc5bb84a916d516a675c81a51cfd15be7bd81bd1cf914b629681ab03523d5a1dfc04f077d14b675c81c31d5d136e07380e31c3d131e02580491e1d13060ed8f74896f05b479c449f84d242bc55e44899b861b9c6e043f39efe53ac7bc42439e0236d479840918e761aa439486af0486024417241d980da08320e9c387296d024635786ad009a024401887ad0f5e07640e9811c8797022c47243b183c62132126c15f2a8d080e1d88b7c83b73dec2c88e9c825f15042b741058d1e0832057c04f02260412052ce631dba071c70b4003ae2a000a031d44d015d000e001869100c5000e1e587ad0b0a3db403180031cea1ce439480a5021a3ad430a812f0356))) (q (ReplayFast.packedGroup 6 0x94400c83690fd64f2c1aa845b0ee6510a1b4c43b002e58dc1b48aa9153e2a8c4f58a3d14aa284c3dd86e706820f3c2ea436980ee094400c8075002e19042e5882100e600f400d804100f21aac3b987e725ce51cc20587530e8250c47ee858d15522a644f58a3d06d22a1a00bc725002d21a641b88179fba1d02392c6410db7118445340178c82591400b435f8f8a4e7200bc6410fbe01dc03a83eb101e006400b835f0b96208403c8753106e19e42f78573087e0a643d94369824e18c42e190ac80b7016c8d483692135190601d8ab48bcb092c94343a7874e1ecc1ba8eda8b971a34b384505903a3bba238c7530eda1e2201dc03b155e29e4b1b8a9f0bca284c3a48251144a0a5435087530ece206c03a8073007a010403b80790a0a2a644298aa9106e185c2388a870b96249c5488a8b09da4a0c4d144718ea6141454c88370c2e58dc54f85e514261d241288a25052a29c43b3881b08e2122c9f58a7f0ede1e24372960926e62614276895315224ec43348a8a8a0b58dc54f85e514261d241288a25052a1a843a9881b00ea01cc03b8079090a14cc5438a7f091613acb488937106e185c28245e58bca2a64b1b8a9f14f21d1c350875304a228943b3881b230a4f4c41b842114ca190c4f5829b1dde2a422f2d679147a1d4c1288a25104201e44298aa9230a4f4c41b842106c62994551844f135e4b844ea89ca8a37113c27fc29b2c9113f6312921e86e7423c7f581b922550d8e3b586f913061f840c89623058a202c36d86970a36571202dc36300b500ee01d807500e601dc03c8a8714f20dccad285e5102e010401e892713ba19043d89669153e2a44545842110c10dce428884f14f2094401e804110d213f42f284ff06e628845068a33145e10c44938641110513fe414875500d256921b9c851109e01d4039803d008201dc03c8373141e293c52589270c8229144f19377148d0dce509876710a2213c40d807500e600f4020807700f20a542188373161a2bec493864115ca4ddc579437388621d2c350837289fb213c53c874b007620a440d8251008228a45208add0ece0e540348ad90eaa1a8450c829508620dce113850107de0dcc9b889c3060a13fc4ca437389fa140c1b987248a0310c43a5897d130e260495188db13820afc280937089ff13fc15f48698f7a1f04434488394564ddc51648818ed6588a434c5e51499171e3df8868807700ec52a95a5159a28f40208395105201a454f875514f2171c5094867889e4eba01dc07704a200641c9825f105200ec01f8041109e1ffc5548395032201a453c8a9f15461d54245824b14e2284c8b38fe3056645f23ffc25114491b461a0855a8cbb188c3df874b24d2267a2e3c48b0c721ffa238c7c30f7e2a7cb1b8aae878f1d143df848b0c72171a128c25115be284a128ca79078e09442388a54878f219cb1b8a9f078e10844f59191085228f43688a6488e30f1c4339637153e1974566888084a311c45328297078e219cb1b8a9f0916000c3e186a10cba094440d807500e600f401d80410fae550456789150a82150c50b92c115162a4490383ef14fe1f8c3728a3d0cae57fc406820d13d60dd47fd4471878e219cb1b8a9f08e2220651e919113d5219e1e3865d00822abc56f839514262a7c53c886713d52166226842b1c951ffe9b888bb07dd1f463a792a6878f010432e803d078e249c3ff85cb0fa11ffe32e83c7008200f449387ff04a201d401f807710b2178c4ee86410f6255149128421155e2a2c53c8a91072a4ddc3de8a9e90c31ef49bb47ff878e197412880410ffe2abc42888611102178c1ca8afa9103218432e87e510161c0454f48618ffe2abc32e8041007a249c56687bd10c2190454889eb151629e451e887588664dda430c2510ffe216640b8aae8fff19742e58041007a249c3e8cadf14262a2c53c8a9113d61bc62a286d2849b011c12646ef8fc21be4405465d84a2569432e8a788dd31f5c567465d955e19741e386e9155258dc54f951f15211ba6b38865d04a2190c56a8aa88cbb0944554884f0cba2aba320c03d00821534320858a8cbb121432e46c5808e498a12ec2a704ba55ea32ecaa904a2214c54c45e5807e01042eec7510d89172e2a6803d0082172a2adc6a1264509461288ab50cce156a2e5c6450b15156e25c8075007a010403c86790bea16243d1954a8a6b41fc7ea81ad21bd14be3a592a08a4b1ec42c544db8f621622128c25109722ad226ad4870bfd12e63ef954a895b4204b1690e0895718f4b0d448f9e064572238c4390da109461288ab488bf3e7c83b81a720cd0d9e0b6909684a309441b383c780ea01cc03b8079150d0d9e5548a65137208ac52a4359895249da128cab5255a2ad4128845f054e1de403a807300ee01e4973896a84a31de49e54063811603740318dee849f014402787b10f460f1a121c051009a1cfc39a831e83ff1354b4541e7832a0d74acd4117822e1794a6041dfa2d24e8412f41db9042209c22141758aee1eca061c3590239024625c8b7280b70d9c85240138e8e519a006c05b0166004c743800d000612043d6809127ea0a64327865303be030a048c01300b602cc74380db1ae6004c74e805b01663a1c00184810f5a1ca42c2883703d5016e059848f0027004c34a800d28c6004c06d8d7302ea0a6402d8013001a000c24087a10f5a) (q (ReplayFast.packedGroup 6 0x22b60198035031e22ac45681ce8c8f22cc5418a110eb6191a459c033006a1214b3891850c8610845418a7713d22a3c3a788b31552063c3e38a63087228ea554c63b006600e49ef93191521082e104820b010d2a8e3af9114873b256c2a0839d2c652a7e3e09376873b0e742cd492588a22492313c033007213b4313850c86e30d0c2a187c72c2258341b84a99806e00e43e286b8915b22b42a1894f2c2122ae3c7878d006600d40c781cf297222aa548c5432c212a2e18282b894ff00cc01c95d094f31ef435c410381ca09b455d810294e309941338085005e12fa532c7d909521d842778545128e145252ac365040237aa1d5c16502d6417200ac01507550efe00a83be949f005488d4a4d802a3292525c0151ef9291e00a9360948b0054b1a4963802a258a520c01523c128f600a920c946b00548c14a33802a4e2a1abc01506ad28be00a91ee945b0054aee4a2b802a4d62514c0151635289600a95549443005497a49b5802a26d21a2c0150689065e00a8196943b00548e44a19802a4cf2509c01528a9283e00a93f2941b00549ea49ff802a41aa4fbc01520e127ae00a8f2493c7005483d49d7802a40fa4e5c015252d26e600a8e9e933f005497e4999802a3be22acc0150ab1265e00a91ca89e300542784991802a4ad24c6c0152525261e00a9228806300540184087802a021a4c0c767119d25d63138b4a92d70e2c4b3c7a5101d2496125892492c3058c9c4832c92a7028427d49358f5a586400149338f7a4802497c8232ce524ae00a87ab06ba0d6c150938a924b4a1c94a939e924709949ad82851029239e00a84e325c523960c7921291bf20648e748d5903a4cca108c21112c907ae30b81ea90b31d3442c403d868600f223cc7ef08f123463ea93b4919f1f5497248cd903a517a2eac7c50ba9232e30c9420919310b4af748898c62222222dc7a908b5044641381108403187c10048c78ece58ea451c7b926f115d622588d489eb1f1c45144578aea28d203cc4f500f1097622b825c918b03c41f8477b8a961dea45dc17d02fe205245cc7c3256522de40c8af6916b20749c248b38c524f6a454c8192ae5228e1a1968891432074a69489d8f76490244dc7bb276d00060b2800091330054273828f25f9225e63d8c7717c62e748428e048d831b0421a8433174d22463f1939a8e431c8c390881d0a864cccb4f48898f8e4fda434d24f02e91ffe2a585d70b0d1dee029804f0bae1f8c2db4727a4b248bc5394211802a1dc490d87e10df209248c1916081ab05fc2bf94cf01aa1f8c2f740d582fe035208bc211022d1b0e1a686c28e4b1bf446f46cd802a43d2361c7f1273505d60bf817502791b06a008b2e8d6300cc06e88628cc71d3c0c782972b9d197e3f881590b6d1906254941e8bbb1b342b8c98d0a2915ae06b877b08ba4bb2280c03500663e5222dc17f0aee04f20a5c3d91146052a1f7c2f105de46521e9d04520820bb482742bb8fc65bd2080c423052e0d0c11387c50e92270c4e089bb142e0c1447991ed07de0aecab782bf2e060dc420284d104f206b40b4810086bf0d041e7835e86d300a401681a284a327a496340d58afe04f203cc2a901aa028a03bc5710f1a15aa03ac75b05be0b9410c824080e740dc88f82ef224d010600a804080b7005407d8041a4064bd4406403b8ea21c04360401b87821e7c1e14019802a013c44d40178e4e1cdc173401580762ad43338015155200641e94015802e0f4c00d87bd00762ad400a8a790eaa19e43398a1315162a442159376807f235c9838b12802f005c532401b807e010400d401780762ad400b845b00b629b2034cf890372404a00bc017069e1b6cad0405b802e0d3c3ef87eb2b41005600a8068807b1f042139692802f28f401d8ab500ee01d403983f5007e01041e980170037177454f401990aa2a6200bcaa9002e01dc03c86b10e1a00f453287e70eda094400c801b00f221544098a990cc6016ca39403d8fce094451284272c964ebc9708855138e2a6432c8a7915a62a4200bc641153e1d1432f801714ca00f4b258755299a284a00bc641153e005c1b48aa2802f0944512801900ee1b1c1308501002d197e1288a25003201dc3f387eb04c22a8c00bca55079e005a01ec251144a1db4411865f0fce1fac5518a55089600f232fc76d1046006c03c964b007a21545518a990dba198c02dc65f097900f61288a25275e0a6c3208a9f007a00fc3b186e7292a2afc50987450d42206448a8a17132a5644274805b0e820b1412c4641807e010436145018fd6116c4cb43d3802a2aba1b4c7e70eda006c03c83690db901ce00a8aaf14f200ec03987ff156a01dc128801904be064440c8041072a00543ef80691daa1d543728a9f1546284c1e986a1044e1d8c14a850080e7591432040178496287200ad185002a005c21c8a64802b108432082510032006c03c88890dca00545128a551626245496f88d70e4a2a8a00ac2510032005400b8439087a0abc320882100e601dc03c8acd2da61d4c3b688689113005c128843d14e211c43204883837206947dc40178c82591400b4773906e1d6c21f40178c82094400c801b00f2005c392c7730fce51cc1b4c67b0cf212f200bc36900ee005c21086412c6e01e438687530eda1e241908251144a2a8c5328a5505f70a6c17d436980ee01d400b83f50c82) (ReplayFast.packedGroup 6 0x1f7445e4aaf88522aba56cc039006e00cc7ef4ad595aa33b465a844b185d2b5656a8bf908a231fa56ac44f089a2fba569d21504412b3e0c79484959b1a5cb614483831e120a560d1930d0e448255fd50d2a1e068a55dc085010217ba55ac765108a4e7c45887d719512abe14b874f0a0925f63af87d3240e25f4556d1cd10892aa635984d10de52a9eb658388954b0d3c21c953e953b1f1cb7d42b5856a45845634a9989ee13e40184a9786a208fa548c8d512d92a261f0880c88070a6c2278402948b13dc5224a838f665c542c24a7f895229f68a4896e94f301ec1f54419847e0e221aec35d032a106253bc7632cb129a612f8283050a2032531c48b248a4e5251dc81d2b5128e62828a238f32579a50dc28b05220e32508c3430ab5279e3728247143d277e37a9686930b148433e493f870208f2480c29d2d1923d6146828905bd23be005838906a2097a470c0f52b65236620e86d90f5e0d7451948cb8c3e55d2031c949127a47a40318f208e331c6c38c96a08c4356245f5844d17e9120e995825c818f597c12e400b869a0e22004c26d0906222c063800900161882455ca212bc921e60bf85812a41166e1cf859a9083113c9f7475989da18a42fe4613850e0e2212ec85104b9101e3f086f71019097646c84071102184c12e89d3181a2c0c64987d72be6148468b46138c2609744e98767108a1f5c3ea8c9319a6055c69a46138eb209744e98613108a1f5c649461390f221042038191048e1be43f0875904ba240464983490c260e8243cc75904ba274c4588917197e1f5c422871d08022e6a3acc40704ba274c4588759115635623cac9492de11d664e987952be61e443b284ef080e238440d829b0eb22b843a188788f2b1e54203825d13a622c44708dab0ed61be40c88b03048e306437d9289108a0c843ea951713ce36a46b188cb1b291e5612e89d30f2a23bc3b388450faa34d2477c40704ba22ac46cc25d127d1e56203825d13a622c47ae8d588eb309744e988b1122e1d9c422879523fe063c5cd440784ba277a200c349031e101a12ec25d2ce10af60c7840084bb261412e8759106a0af43f0876b141d0af64c2875908420974477861713a622c446c881b1a4634045a888f527a651745e38c5114221f243f187e5108a34c4647871d0eba151492c8341057a25b42ad83212a2e353a508c9d311622a9446c89171422211438e875d146a59346a748f593a622c466788f5080128463ca87d70faa323c69885d705763c1c9d38f6f0dca0f246288d4f0baa54e45e393d3199d283e37c89832c2e203440589e989c6061402d4759a30a2612200c9d3122e10043cd875884bb23bc4298d2504ba26144e98a0f13d2284435588531a66334460596f90ece4f446484a1190a622c46ab4a0f93a6214c4588d57130a09744f489d310a61d4c41086ab1a662aac66887ed0a965be415387b319220d741ad87d7141e57cc68a49e98ea6208498689d310a622c448b8d331aae2d4c3f6854b0d56063c9a8425d930a274c42987530c2e22c446c89170cfe20fc3ea8545273e211438e870f0e361d9c4d1896d1aae5114605883916a6108412e89e919a109763a988390842206ca2e825d27a6314c6488bc90682477c2ad832493d3063c3ac4985930a277e33f883f04b52616477898513be214437c8d2713cf0aec69a49df930a185c4e987d50a8a211438d89a312da256c2cac7e111021be4251880b0b7216524c2c851127f274c4588d58851f1f8437c898316060a3c76a48f5999e063c5a848ef8bf2157c33f864a91631d7cb6a48ab960630323acc4d508061e54b5346fd929623bc3e3812709ea451c2b6427f84fe584a12bc2570dfa595a147c28f0502286a38ac4370eb11ae692c818f2ae1191e3a78305127a02b48fb4627903a54f21b8c02d005e11fc4c8813a86d702f405f802527790afe44487c70a82580a03bc2bf154e01dc544862706e22ab4323918510421f8c01c800314ee192c2a585d71e0e0dac3d98f6f06ea23d454e8a3b142e1d1c54c436b88421f8c01c8003006e00d42a58f070f660f241ba833f06d628ea323c0770cda2a221b8c07715120dc454b462780ee2a2454b9671155a0dc633c8370891b185cb384077952e01dc2468a770c2e18ccb388aac891b2a7401b803914ee1d1c2468aad2ce21d4c8c284210c4e4e5435c8a99150628ec939945d13d22a3c4558a628c4f261449f88b0891b1d1c4f3898510a224fc559862714fe1232283c7150bf901de54b864700ee2ab2246ca8f0cde29f203bc48d2ce201dc5418033007219145478a770a8a494c554896e80ef00cc01c85bb00ee254449e96710c2e141a458c617006600e4283c50714ed01de01c803500ee18c44f446478c8e277c51e4647952e0dc64288ab2857f0dc43238033006e00d44f4862b14722a745348a770e96189c4a0893d1162236c4e181cf25e606240c78a3b14c60d3cadf959b1422288c14a82be8c4f1d2c3134a6993d21084219842d086a28ec5318a110eb308ec15087592b6256fa51cc74513ce261449f862714ed279e01b80390e8a29e24f0c5e3117f1f7c40748b38e0222fa456c3e72495191e32d8a8e86e32ab4459864714221d6cb3c93d3106e20e430b8643151e108401b8035115a279c1b889e0915b10840198039115a29a451c87c715222544554c93d0a0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39066f78e4122853a867508fc50382442a750c1a703564032114cd7b04513a7e038806d0be939e696985ee8b2f0e0c40640ed84f24b1a026c04d01d912b616995ae81db03b402043ef8b2e12b21e9c3ef07a639e48d14e9b8836111274cc1bd038606ac8334e97a682382a317c62f168d186631786191a81393e2228caa9c9330e46238c330456314a4f6c16313d9255e1a789569bdf37bc7249001034e4402721c1b703963ed26f7c1a90386390a5b3d21b16ce0e325c3cdef170e07040de8f9a9107393c44181a71f353a2615680d89c13382480d4b879fde06e48494a97952e0e2a58fd47506ba2c7a54bca9707210d96522951c84530d941148b8693131cec4c44e7985f245fa73ac60b0c9d35ee1008a5594aa18fc3158d7a931b1ebc3d6898c9ccf06bc87043fd82160ff2732d1bf0d6645da31cc63919fa5ac467b46399cca352c31c8d1e9ccb18b43198d269cbf01c403685ee85b70e2c1c887af05b527b61cd800884a327b41284e5d82fe0ea25edc04717b5396e1a8838c9363012c02390c080ef01dc963471d85aa39922cbc9b720de069c7d3445f9362117c38e859720bd393e44190629c973eec0dc90648a47021429145138a26385c72f8e0f034a384a724c1c103563ef2723c17506fa382a722cb53165e0f3c59d4e43837e3f0a720cfd70366438271fcfb30372417271ecedd1d9606dc75143ef87de0f4a71dc1851d7a17d271cc4250866334a6f7d12f1bde41ca714c38705c5387e0b6925c9c230a045b349d783d207cc4eb42e78e521cec1734921819610342aa452592421492172c7290e760b9205ac17f021e02d40ba4cab9c3e32ac7088f950396420270fce1f037e06ec0e18fa69c3f572c0de81c11f3d38460e493b91fad32ae7e693b920ed32a66548caa9c1b208c06584d98ce6155216cc4d909850b2616482d89c1705fc9474e09837206f47c84e01944a0e326f7c1c71f91378e5e48bab129a2ec26f0c61b1a81370e4e0936f1a8d0b6e16d952e9b831cb4b0a4db58062264423f4db19caa345a6c0d481016236025edc04b17b532ae655905502c641d213dc26904ca09ea6d5c035006e00cc7cb4da987320e7c88f498d823a2632676c04719d9369e1cb90b89953059c6544d9f84e609e48884d818d5e1eca6bcc27504fa45b26b4c6b1110e4f9a676c049008a408265bc047196d33960288281010d32fe0229026997b07a42db4cb98e5e0a9414e956c8b9f1acc2e74cb7808a407a1b3cb7f06cd32ae0b4816702be42ea63dcc7b206a03747e44a898fca2a22654c16d02c2415a652c23f071931fe143828d071931ee07180df1f112cd66678cc31d8e331a37bc3c322c21bdcb3344e1966a2112239c4e108e607fc37b84be97a7059c5e9409d8552027418c4c77804a056a60dcb6724360e3a5f1c2b317892f6e022902487bb03840728f84803300641ee815a97a705ac0af90c297a305840b7905a93cb1abc39487af2ada0e322f9c04b0be5022604489e4973f0bb41789010967f18846074b219faa06cc86f437f86fe1eca2a8c551233209cc8b9455184ea09e48b5427b8aa22c8413d826d23152c862a8917b04e2466a2a8c26f04fa09e48c044b18b2253d42a884b0963f4dac0184a2d86aa28b24d8c45f037e26c224ac495006129ae8e3957d0e5600bca38471d835e06cc7ca445f94d6117a004c2ef00110deeaae86670fbe1b7c407432f8cda192a031d679069a2cec0318bb3065e199c5e9432f8ea620dc41c83750f4a0cba031cb4d00c61c743d28753230a49cc1ba880d0dca19cc1a68b3b230a10841bd803b17662c745a78b43168e2d5c90396972a811c760318bb3173e0cfc3a9918508420dd458e829707fe245c94f92431e0e49cc5a18131969249645a54063869a2cec1a68bb317b62cfc5cf8b5300c61d4c41c8421067e2f449398b1f0e3a04c258fc67b16411c7614b83ff122e4a7c5a58b4324b22f8a031c753106e185c41c842117662e7c19f8bd124e6018c60c8b4a80c725bc4b992e107fe5a8c38b871d052e018c58f4c1985ea2f8e33c8b4897b72ecc1a6883f16762f4e4a68b52973b2d0c30d8b4a86f70dec8c24b3f967e25345ce4b9f973e2ece1a78b40973f0d343d28bb3173d2f461158b4697672cec225954b16512e7e5cf844d16ad2e7e1a68b3a97370de48af428f851e50e25cbc54525560bd25c8c7c727b92e3635587ef1da1283e3f08a0e9713060407c86cc9707188cb17926b24c9293e0268a4e9703086411e4b7f82d605bc0b8907496fb3f4415991168d77026404f831a819f1aecaa980ce96ef03d426e853c8257164407f812a8e431f541a1872116e1217e42f814496e712a4284895924ed2dc60c7840525d226aa5b7d06921ba06e47df4b6d8dca582a5b5d14d215606948824b67843e098a5b0c5e90bce44349af4b2b831e1352587c29709da15142fe896f161e1a8c3cc8b2b17192d7632292730e5a54725add5450b112cd63eb87d30faa32a2595c18f2ae257d258dc1ad034e41e2587c2970e9e4bc43138d9e961b113415e4b098bae152c3f18d21251e16dc33b95ec95ff013c028821a95f702f441a94d695e718945794af780a20a140434af38686150c0c794b90df904be2a09603025d0af60c784252b320af2575c0cb0f664cb40d14ae7852e5a0a572c6a1155d2b7e2288b2895bb) (q (ReplayFast.packedGroup 6 0x235417682f11f0d23567618f8c8def1bdc0d688d505da0bc481548d5a05a0bbc87346f7973e422c17790168d331a6442988551ba11a666e788511b99188e6f0861d0c6633ea30ccdc105c60a8c6da4409899a13448e043a78ee23d843c443178c323afa0e6c29d04921dc418b40c7839a371a05cc4e32aa1013600184d109923de2020c66d009a010457781f0809b01342ef85d70082108405c86690e621aa439495c50dca347c6a58d4514be33f205cc5d7009a010433c81550d5216e479096fc809b01042eb80030d5219e40aa88511a4e354c2458d04808319b42eb96ab009a175c68f804d1536013469c85df0bc2031c38a80410bae0134a8881570cf210842a180b90c461efc6f98bc3150a313464592651eba0d046e140b9809a352a020c04d153602e433c859d018e17843f185df0e2a010421f833727c6317a05cc04d018e17842eb85df0c9a235400e801f13fa068c05c813b28d60fba026c0c70bc21f8c2ef804d074e51ac413859d0b4a102492645538e2a111a1d3c6790cda177c2f080c70dee1c545338553104259c419d843d06722cfc34c86170fc601346308f17089216741d3877f0e3a13a44f78a3f057a2a5237bc66d0aa6175c3f188212aae031c2f085df1da610fc37b8c5f066a0cdc5434ed3967e031c2a996710d32185c2f087e30bbe01343a985d71042555c795843f0dee317c3b88335066e57a40438f17089249340318ed315293cae06385530bc21f8c2ef85d71042555c5338041087e0cdc37b8c5e967f2cfc0634c5f818e59c434c85e10fc6177c0268753104211ac78b87812bd12cfe55c8b3e91bf0cd419b80868aa7177c2f080c70aa6111438a885115612356222871586720cec04340c78cf2031a2e3ccfd169a343c6038c4d178635142b4c4eb2b0d154e2eb8552818f19b42eb85c7018e5aac2eb96fc878f1f0462f40c78bae5aac2eb84210b721c544b480c71a1e33f46a58d390ede1d2c3df8543106627044a795170ad2122c6a240c7878e171c38a815711aa238c4288c931a8234146068451018d23564288d168e2b171c1e381570bae10842dc88d50a223c84542871511bd23562e383c702ae23542d0888091bf322c6a58d39189a1f5c1a088de950b3ad45e1874d1a95235630c8a852a22487c4b688511926356462a87d70d460d0446a45c78bae34a4b6083c70b72171c21c8f2b1a99171e6a683c70b72171c21b8f2a9e5f1c047bb4f2b96ae350c54e8c568b8f10846b08d430b8e2f32792c77101a24e82522c9330e8a23344e1444187ce021a1e3c66d078e2bbcb3843c7948a175cb7e866d0886111445985d7084225a42208d4b169a34e46a28933078e33f2220c441148b175c79e85539a9a34a45ab863119aa2ae43f18421088611146b088b31aaa24cc4dd91ed1e4a20942a9966b148a3254abf8b13181d3c966948d6116ae350c1e38d069e4334e467e92d51a8911064288d4108823c840638d049e43112498a815911851106669844118aa1d541a189831ab21a8c3e988d512da58fc33b8d168def1f8c0ac83e115121bdc46143cb85e20f2a787c63d1ba624cc5e24ed38a86120a749d1db1081386e38b92f28203270c08096ce9c1f274442245c78e9a171a08bce231c26383c70d81171c391026788840903f10c2e7498d4c86030c04185874098c320843f185e10196010400e81a2967f1f8c2f0805a935b3c3c21f492d8c42318459f4147935a051c083905e895f24b425743b5876a0c3c4414a0f8cda1932495c6690c950f06b808d4886af0d5c1e047d18f5e24aa31dc63b0fa10d469ad83508eeb0654769436782ce0d9a358c753141d0846028821086230114358409b81360c420afc15f0ee9262639889889af309e46bc4bd182ce2f4249fc7532db5033e14580ce8e0f0a2449f445b8f46116a11bc707046d142e3a7850a9c5f1d5c717405b89c6016a23ac6a908e923de01a88f68bbb1d842ee4f1f903a56d24dac8271369304e0d581a71c6530466088c130c52308a608c6350c3e304278bc5a503f10c5e57b8316958f352445293928def118c1a686f7158d3c46413938c9e1f209c2078a4b0f653c367c281c7201d3c265a696af168d3c0e1cc839721913b0e1778fe09d331cfc11084f09b3f1eac3d78e4684eb367c8878275224d0c46188923c9ccf3c0c7338e99210206a48374e999d3206dc82f4e679e063b0c0dd8e669e073c0c83b8e9921453c0e7619143034a4402758ceb10352070c75d4eb19eb206ac758435192ca099c1a883889e030434a37834f03453bf6ab48caa95332a64a8e49b7868a3b821f7c3ef136e3bf47da81c720bd3bf60da81b11f293be6a0b95191f693bbe9e18a192b3d167e0dc81bd1c6908de11b859e9d5306c47544eed821a068a63dc44508860b5c1c6449b805a126a3b9c77308850f761ee8c7a9c97392c0d381a51f392a9e553880c9dd710a42168bca8d7b2e0435e87409dc752dca718b2e9db72d3467e863b1a3d37866f08d0494cb320c6448a65191d3b4e0cc835b00610e9e1d3880c9d9f01f41f5455d8e4e330223bc4770ab93b0e0e48e990362436a75fcd270c3a3472441c21d04bd17ee44185fa9d6b352c6878d390b8e347a46fc7bf11bd3ab63d787ad13c526de4db83ef035607047c943dd81ce0f72754c1c703923ef25efc90112ca0b8a30dc61b17bd) (ReplayFast.packedGroup 6 0x14446f4f219a723c846964241a7a614dc1208339157d3ce679c8f4b0ab21a6e0f481ed03de461c31988c304262b5479e869a9e973ce40c48f4b1eb734e46968d4b14aa2f0c4d5874d12de4a7c49e89c5126635141ca8cfd090213b49dd4f4f9a7234b46a58a55178626ac94f95789e973ce433e81ed03de06248c389710eaa1dbc54d8ccb14963d1e28e923892e30fdc69c8d2d14aa3afc4b84f39833a3ce47a2cd4b1e7b10b46654f39833a332c0ce860b1e72352c2228bc32b2e33f431f96069e73067433881ed03de06248c38d0f1a5a301c75f8a5194a24e7a79aca5110812dbea5d87152b5d2c6e5b78b1b1f9e06947d04f3190065712795d0751f9606b486c4a51a3b6100a120c7532ce220849e982992cf255947968bcf10061c2caf4824114a12f3ea0d825918be0b8c5e78acc9e4333f43788bc29ddb34b46a68d3919960c2c9bf4ca39d7e29a66968d4d1a724dfc66540b1910a1c2c058421f8bd20adc0c887e10022087c5344c71994624cc9798c7086b70aac1ad82209da71a8c99095a30fa6377a6f5c7b11bd53b461a4938693db03844f64ec386aa516275fcccb1a9a113c6034eab8f9646c25f1c38b160f1e944064af189522e5a571cbe323392b4687e909d035a3fe21b2c54d104a15fc1b2928e94df13c46da4a3195e22c1c51891b114dd296e5808ae314b62c1c568892514613996412872d0e6a56ca71fcbd117a641fa3c2c71d0f0a0c0419e4e09a8a20d546f545c98b9216fc6994dff8f5a5b8c0014deb9432107a1bfc2e506fe0b7a541c7af0f5a2a0a650cd051a82496469a423d851208f25f1cca122ea2f8c7fc44138db2104c156811d0061023e04783229bc31e8c3c3880a9b9b59c412d4dc98df23aaa35ec7e51da1128625086bd0075371607280e11f19134e26584d2900b20143d94005a1a6446400290b69b6f20943048671264a1d026cac0931dd933ae37a87f299670d0c9b445638ac65ba2063c151018d1a6e34d8dfe99471d14a93469b9bd637746758cb3031e1a6a60ecfcd036a436a5e7c07d04812e06a9a8d892cda37122b1d1b70ac2158c84f4a99a06e03747e5483d82ca20f2269c4d322ad20f60b890ba81cf039c896903b226a430c4f691228c3736ec5c0957a83272f3c30d819288cb3f1c2328fd88b0b1e8c2c240978a9a025a236c1351531039e23680e701be410a236d12d01c240ea232c6cb1fa5109e6ca8c1d1b6e328c4928dc8862f373418b84650f5a1ebc3d387a115061ca441e842712d215647ab44279b9a0c5c23287ad0f5e1e9c3d08a830e5220f44b48f5708da109a43fc0030d52351443f8d1e862f1194394883d1b9a1eb43d787a70f422a0c18b8edd1ba31a1c7bd4dcd88ca065c8634b9d8faa1f5c6534a11973a18d430f8cfa932f207c50845c3932e346c2e18d3298c3500ca028ba69553109462249bd8c6218d467b4465907611924cbc5c10b7634922accd4b169a10d45e1446588ca221c2ac46339a962d342198c4c8ab315642328d4b132e18cc12d91bd1a9a332c69686711a1e26f4185844f180e2aa45818d47095246ec39584c5098646e41ca802f010a1c246a2823f1cc92aa66a68ccb237a19c44de844f180e1dc42249274937b343c69691b3273e07d44e690cd10ca164449991bb1a8a1cac1ca49978ab2352c5a6863f19f918ce6a5968f199515662ac888708c911061f48440885f1b045aa8bcb085e31522acc6330ab23184215c42b1dd62ec421a8cd288572d0458e842b16a92616523880a87cf1c2c1f38814915b22b495448d988d607e22acc4650ab2221e0ce89968ab318cc63084650ab21cd43198755104a184458b88e11c82560230ac2771551156623288252afe1d5458b8831110e18542ac87a30efa202c12d488788ca18cc33881ed03de066c12d860f104a55fc44388d928da1e1c16388152b8232acac048d98eaa260c1e98923274e1f947b79257285a0b7a443c5870b0a1cac26e8881110e0f4c3c388bb0e29221e49196ef1b7a4ea2418cbf5181a10b459446338c661f4631b86351a0918ce5a1863316a918be31786370c62349a317c62f16a9141e41289bc88cb141c232846d1a5a34e467e8bc30a8a1b4c5a6446d8fa219f2232c22908ca3182188d519110e0c42232c2290a0e19f43e8867d0a22149c4c2946311b232ac720810d03d207bc0cc9475006211b42329159207a45547eb90c52a32132c2c8883088cb1a1c23248d9ab022d5a3e8c82705421d543e888d903de4d0a38cc2230075141e38c850719a5370e94f825c8a0f141c38c8dc318c2350469a8b1704b62d549b18425116a4e9c62a4dc38a0e1c646f048b5a62a1a6c64947198a0e1c644288cd48e331c6445a8c61a37a1a1c8a148b5885a21445ab482d8fae321a38cc61d10a2350a283c25b084e141c6968d391996353452a93a706164dfc5a64507884e29547aa8df31a5a34e46658d4d1a9631343ea854506861f043ce88b5253e141c419442784b6109c9d38a55084e37cc6968d39199635346a58c8b061615143ea882d08560d2438c8bc3108a22cc4e793b315e9295652a8b4c884f352c66584271899317e3aa92b0973f1e2429b8af6929b322c4a68cca967f3aec76f81a71c692bbe71f90c4950f382481e4a85814e332464486b71a7d297e7f3908d0372449246ad0ab220a06b480346f78dee))) (q (ReplayFast.packedGroup 6 0x322c31e96e485c320640588f45007e4e9c3f283c71ede110c57a86a10e8a0b84b318b03092e377c6e38c751bfa150478783430fb24da224bc3c71032162c68f8c4d1a5a15046598f0e85c33afc68f8c4d180e18f401e403f9996096c6a580b105c200fc6a640d98e125b7201fd3a7007e0c2c54d8c8b01b2175457a87510e020e542d68815092e11022eac7bd0e8a1bbc6a3854d0baa1b9435a89cd116117561248bc319fa18fc42c403f9a9a1bbc2c58d471a5a322c60389250aea0bec68783c906421dbcaa288152a2e1b9456a803f0e8a1ad44c589cd0baa37f461788d7196917564588841185500fe6148cb1007e37d2170c0b10dde22146a6844301621bbc6268d2d0686175418580d9189a0b845e193490ce2343a170c7710eaa0ccc14e824927460b8419894b72da1175662687e51ede202c407966315ea1b941e485d5178522166a6858b180e2fe462648618f422a0a40bc247250d1ad63de897b10ca1ad48cb8832878f1efc1e341139c963caa058c0b102260c7433d96c28b5334b469c8ccb1a1e2f0c67e8d470ec22c3a2a9c179045d1496017875109f61d0221dcc070896322a089cb4d0aa616a408980b1063a557443088270a4a1d4c21d88850cfa1dbc27185f502f205fc1f7851310fe102c40b4885863a02fa430c4210b52044c058955d10c219f427185f502f205fc1f7861710fe1124534487f8a4e07e2430c31d017e096c410831d05325bb43b7867c8b53044c05885a90bd915a65f08d891b4631cc61685691bed16a65ae825a8227044c2a9d1850a49153e1538f3a8227149408980b1033a104474f8a4b0ea620dc3a98821063a138c33e876f102d044e2928753106e044c224854f0842185c53441138a4a1d4c41b854f0a4a02c42f685a90ea6208474f85230ae615f42bf867d0ede044c199843f0aa60614199876f06d23cb43c389e52ada556470045539d3e148c473411390420c742918d49067a0a6421e85551c76044c2a945a983de14943a988370a9e14943a980b10bda20842918d490ae6138c2fa8179030a19f43b787891ed615542a980d7230e3c822a9c99d043625322a7c5250ea602c493985ec8a4b02c412d421f8c6656fc2ac40b181621f7c10f954b114e4614224846108422d34339867b09ff343c69c8d2d1996301c277854509fd087e0588673114e5914224846101b22d320cbc8a708d259140c888812a2a065c0178abb16b1065e2f3854f043d036669c8d4b19963b4464540b1969a3534058967101b247d432586711599036605880d927a6065c5ae8f208163065caae85250ca602c460883ee816302c429291f5017d149629280b101b2065caae946307de21e41ca8553045239042108d391a5a352c67e88611a89154e2bb85e70ce2431ca8e85530e5a1cd47984553904e3a5a292c0b101b2065c2be83950afe15cc30b88272aba193c338946308be144c2109451173a111c1a793412cb622144038c17071a154caea85252d8d154e60b845f0842096474d8525889221144e688651a9624cc6a240b181b2209c0cb955d042602c48fa93fb0a4a19f4326876f07de21fcb7645258ce20d8e8fa96c28163036410987552aba17a42f380b10cfa1dbc327824107c63d1a120c5370ede1d54a5d8b6f111e59ea058c5e701b2084c3aa8827032e19c42a680b1218e547439a95c510061c044428e0b0a4902c60cb86710bce0364109955d2912308c2be839501b2084ca4486090a9a065c33885e70bd20a84acf8b9d0c661d54413955d06c63a14289923925721d7452d855305c602c430b8755104e2f3cb638449108a27444e6894910ca31c46ee8da31bf647146c440d981b20904b38864b0482461406c867d0ede1ac42c585a9087e59c430b84211042065caae85730afe518c28986bd1dd916a6b38864b0ea614c48c284210bd216a41998a310e2916a629b85310ede1e245cf80b9148e57645184241aaba065c06c864f048208a422294631c81090606c867d0c9e1dbc0cb955d048247d44b482b70a6217bc0bf83ef2dda0d962d48edc8483036433e8f450a6e17a43aa8a9b0482223c12440d98ce20d948fa80d9159a59c206cc365157647d40cb955d183e036422295631ccd0366aae819706ca47d460f90c71cbe19c46cf80d907de399c732954d1585367e9fd84431ccd307e1b28652960b2e3c76540d9a99605fc09d8a47004a092454480d8958731ec27184408b171f543e98dda86cb19c441281972aba17a42f3854d16ba307c863951d0e5a1cd427b95c510061c048a788850b16367c1b28b05158652ec31f8e40983f065c5ae85e70ce255742bf8c1f088a308a60fc57f0c12065c5ae854d0bce19c4412955d1c9e3a14289957f183d393e2218c239d0a117a60fc6bd08d62b5458d4c11957647d4ab14bf9889e3a4c4d740d981b223624b8c421278a332c2148bc28d372fe46118c1126fe307a120cd391a5a332c93e8c06832f2d346a682411cbe065c33e869b12e25aac0c485591eb525c6525876f0eaa3d1a34dc19704825aac0cb81890d363d3c665469b83de065c0f68189230e1a6c4b88cca832f090472e91f51cbe0624aae88250c16067430881972ce2393c79a8d4c9c9f55fc05f8e4e9e6b332c79a842d1a953cd66968c070faa3cd2120cd4d0bce17a479c96710c8a15f433e839504823c8279ec8e30ad6) (q (ReplayFast.packedGroup 6 0xbcc201892919d2339c6798b17132b1ed49bb8cda8f234a1c17c938e8807100c4ca8a511a6d180e3cb87910f32162c3014a51885a357c3da8a37a6ee341a4cad6b9080710b44ca862b031e213c90784031815265632d83fb909e34fa179c43b0cb60fec1798bfb19d2339c67087690c5613bc7d4896f253e25244e28b17126633c41ca872b110212ae8e18cce85e70fec66383fb17ee196c6f987d5198633242a2862b09de3ea4b28896f12da4b7c4a78bf514ce18842558ccd0d421d144ca82f3250e082466744ab8fca1c041ca8a89272e120461c8b9119890fee32d83fb1a6e10b468c8a37095618ac0c78505241e4a7c4e29579126629446074a37885a1f946a1862b031e1414907929f138a55e44998a51146e2e94618823714ab26647b74a51831e59f45e68d55068622cc62b44ab885a32bc61384ab1626178c48a86ef25be17946f843fb8cb60fec5288d2b105a10b48d88c0294a329545288c0494ab10b4315862126fd29463ea842d236221044e691d9162632223c7c349089a4d721fdc42d0cb61e3c1fd8d0b11cb34ac6018d1b09de150c28d43fb87f6294244dc7192362312a1fdc30d0eca1f54216865114aa1d2c275889b15121be41fd829b089e143c9c8489b8e960c34216844311363d549bb922318091e3e3f285e3274e1bbc7b788e51a1634ac6018cf91a62063c277878e91cb29443ea842d14aa10b4472844f180a2f9c9bb48e589d618fc3a5842d0a1e4e44472829b1809295667d91b117f929462168a458faa34348d88bfe9477324c4928d589463122c5c8420984ae1be4514899907ca053410488bb030d28760c8825513321bba494c84f19a122a650b8d5f1a32356c45195db0d461d844948481024e4bc46aa8c57269a2f321fdc765085a1d2c31f8c0118121efc3518833138627044dd88a92c6647341fd939e8f1f1d2c21686a30f1e4ffa4e5c44f14a126864278d148c0b0d0c30248f1895223c23c7c78f25912676607884f1815262e64492791a39166e2cd928692f74a6428249719a2e14146a0489b8f7e1f04623488f937625e44e088190a8a18ac93848858a8a063c2ea85048e3310945fc4605824e18322a3c6a1148912ae6df84ab184d10ee5a6803f807e10ec2a384610ce6204c45392e728ba352433d96710c2e34b46a38d39189a322c44786a3103a151444d896c8a8f00fc33d8547199516a61999187269e55fc1d7921b1b81151e01f843b0e3259143a986731a5a343c69c8d470a8e1d842778545031e11a441c86052ce210844b7861712925bc42d44719ac8a4b9c23486730a8f34b46658d391a1e322c603818f0a8a13bcb2789a0887700fc33d8d2d007e10ec3ef8d490ce61f2438c8a551a72351c687888f0952151a21dc03f116e00fc33d8885087600fa38cc03f0fce1c6445bc46114d9223e69682f51a1d1c6601f867b110a00fc3f3843b9e8a1c64aa5843b19952216b22803e8ee715143e784a9242e151e5cb896f25be1fe476344ff8d4a151c990443b887613fa255c44b09551c66339803e8dd3162c302403f807e2d32058c7c1086620cc45b89bb0e3e578a01fcd4d007e02c4790421f8ea64ae4a2e94510fca36f44e58f6f048a35c201fc03f27a602c479080b1007e1ba410f95bf1a9634b469c8c4d153e33f2374c213031218cc6a58d39189a14bc67e456989de4a0c17a452f8f8214ba058c03f033a02c43a9945d0ce22d749e988a51a92093cb38828f0dd2293430492b8816300fc05886710ad20d3cb2d825b274e1bbc374cc071a5a343c64589251a8d15a601f819d0ce2206c058825b0ee6111cb1385f10db2305c5ce86e90e3215a23b9c2a109ee58a460b8b9d1a961c666038c4d19fa322cb5e8451155a26ea374c701007608f440a44f988a2211227bc19d104e29340f3845d2afe5b1c12143c788b20d545158e090fca26a2121c4f909ee090a127c459145651441278a1c8487090c018403f999635341e3803f0ee51ad601d8701208d00fe35a83c7016200fc68f8d2d1786421c3748429274e3bb201fcd2d007e1ad41e396790dd31f5468f8d39189a421c0c7842506861f1c34d46b58d6a3532009c7c300251ad669683c70ee602c401f83c70d6a46143778421087e4e9c68f8cfd1786351c6458541052e1a8ca9186e9122a1f0c1828d450e32475a35ac3c7007e208405882990d6a55fc27983c110b31dc43a986ef01b31d1c06c82488d6b3afcb3c88a51a9246143778421189a301c35a8913135d1dce4528d488d6b207c68f8c4d1a8e15041a187c71da50f1e66583c71a9916b69839286878f00fc3a9930d007e1d4c41b86b5007e0f1c30b96791a5a34e45e18cfd14d2063c2a2829709da1d3c4218b710f3228ea1e3c3c71a921adc35a85ad0ee610946264773807e1d4c79b86b5007e1d4c41b861719461d1e2318333230e3c9406b8ec104911ad6b6f803e8d3715142c589aa8bab0d0c3dd858a8b5b32b4653830b186e063cb0295388b17207cb5d4505831e56f224bc5452be90f1e01f8971007e1d4c9398d4d007e59c430b8eed016200fc377858b2ce2185c8c287e5274e203c4058f6f087e0f9438481cd1d7e1a6c3b3829b078e4dfc6ed8d771bb21a8c3a38504878f2fe463442e1842237020e6c46306663c940e640c78ee620ea01fcd4b19963d1401f80c71a920b846a68d1f1a5a) (ReplayFast.packedGroup 6 0x2ef43148429091b0a5c557879916e10d2e0c6969d0ea659c441c96790c2e108440f8bbb1a1a345467a96f7031e4dfc3dc86031086198a0c6d679031a0d2c2468d2b2bee25cc9708bbf039a548c643448d8eca59e43ea8541091a063c31295f7119e25bc4b68449089a256c24b8143175610a414b8a2325e1050e9d388c30b72050a24bc1cd19011236b3c8cfb0d6e2f040e6874f0d4610a414b892927210d2e1a58d1b273e25ec68e434b889a0734642418dace246140e686170842342c0c5937f1a19062e2268c82825f049432d812f0316502c0c68d9d1b72379c6eb8c672d66228431295f7024e25b44a788f30ada1fdc27a418b824a196c097834b0316346c695818f0a8657dc624848d0f9634ca246c42506861f1c2c5434b824a196c097834b188e312c0c78625135612344b6895b1c92314c38284a30952471c628434b8faa049432d812f103e10941a18497024e1f1c2a084a71a1a1d4c69f85bd0a1248ec41d8d3b087e31941a545098c2e150469f8a8519f616f430688b90d4634ec1a58a6b1a79129e3ea818f0c4a1a6a24bc4250faa342468e88851a490e8e14b96a8825f031c30b84a7025e36746dc8dd70dfa319a097c4a7025e318c62e8c6f0ee2461435895f7087e31e44b78b6d049104be253940f1192207c1a18605092e049c3e385091b061dc48c286b1087e37c419986a30fb2545c1d1812e8c0b503c4648dbf1b2e14140c784ef0ee24614358896f09aa10fc6e5894908921d84b7844a78c0a129c6248d0b1a561bf621285430a11129e30287d50a82129c246876518964614afb84ef2ca210fc4b784490f29129e3028541084a12343b28509094e1a8c35bcd3d0ee21ac2302cd1b188e10941a18d090eca207c68e87710d624dfc5b88d2308921c5c395418da8161adc0c68c57103e10946a1818f09de189430186051abd1ade6318dcf1b7e365c2ccc425132914263e38343031e1664afb44979b4231746b2818f15e60d0c3e38509092d062e6c88c5b1b36062c6cc459995e614263e4858a894f1f1c2a083430faa207c284932110f627344b686fd108a14143f28928891b2aa46848c451a1a1c846854485887612141794479a38e55f423d8b8c86972a1423c8d3c824b121432d8125181e3004602834b17ca1d4c9868bff09fa25cc9708765031e207cb3c8bfd17460a5c331879908090d2e2a18625031e10941a187c717fe13f44bc834b0b161f2437e434b8a8618940c78361084a0d0c3e3858b0f9629a2092c65b090a04941a5418d9b3a06346d0434b9a520a6c68c87691192341c6a1818f2bce28e41a1874f2756315a0c6cdad18ba1f3c450418b8f962282092c48d090a196caef818b148a23940928767089e0a6c3ea8541273e4dfc38c89d1139a476493d9631031a31b46bf967925e22f720c6c44f273e27443b3818d26624bc41a59679175a2f143808a88869730d45248c6b0fca36f452a418d939e256c3ea8c9718b216541f088f11af9062e227829b102e062c6b38daf09d6063c46391d08317113c9bf8d1c824b1ee43e586b7089e15044e585bd273e06340c589cf139a253c4ad96432bb658443828b690b320d2c09284a710bd205e2278d93102e3642534cc2117d21f541a1869a9473350c694818f147129165228d0a932b1f3c44248b58cca10ea37fcd6123f24d8c69a8c0d1302350212ac2550dfe54ea40bc18f13010bce21d866505e51e3e3758d1a8eef1134648463d8c7a18fc67b45ad8882203a250c7d50fb2356a179c43b0cce0bca201cc05191234f412585ad16250bce21d865b05e6100c6b084a119a51cae25486a30a8a485cb70856912de030414992df102e0c7a250cd41094234d40c788b4894335042318d35031e345c3b284ef0a0a25bc4b9894925c25bc45e58eeb052e10143cc8aaf1a09100e32d8403094233a46738ce10c563ea44b7929f127a271458b8933132a33c467983950902553c66d44a19992331c31587d50a8a213c661876509de3ea4b28896f12da4a7c224894912b627146688771056e5bc4222842b126633342ca86a90ea20e546678cc12b721cac25487771ff9100e201878f094234dc053862b085a34647d4929f138a55e4499898b979a262c6aa44a18f1e100c69b84630c5605542168d1909de3ea44b7929f12922714abc89330942357c5e687b52de21c3c41944a18ee20adc3f281cd088629a43a88701072a1afc6de8249272e56542504a69acc62f1252dcab9146a3552447c88f12651e3eb5c8403885a100c315818f14b629a43c78c8694d310b4315818f26fe26ac224844d12de4a7c4a4957919062eac3b284ef2de1296e315846314b6342c3b284ef159e25bc94f89492af25bc45df4a5b831e18ac2168771109e26ac4b7929f12922714abc893314a21d9427796f117922f1450a87e51469294668a8bbb1a22262e38082488807196c68684031a560fec494939f139a47644e892df1912262ca9185e317821bbc12496d71a7922ce5e088b31a7524a62268c888807196c20183fb039b0d3423183e111862a243f288ff2522532c3808709039a0ad2201c4631a1a110c1fd8b030fca34f43518cfb0eca1dc454a8c4b146a5af4ac189c325e22f02179c2f319a60bcc21d865b1ac2100c69a87d51a2e141494f89d310823032201cdd5184a1f5442089cd253a25c2179c43b0cb6)))) (q (q (ReplayFast.packedGroup 6 0x354c37182f70a2d050e6ac8e550f2102c660684511925015608f81250876015405881431a6e0d3cacd819921da108422e933f149a18ac2fc8d191f524a7c4e289330ee2073c5e6874d2dce12143da8e051c0e1d441a589de839f1dc422e8a4d0bf208245e28b110e9a28742428e02828704941a7959b031243b4210845d267e18ac21d81431a16213ca428bbf1a664a7c5c189c51a3624cc2f186b51a5d050e092834f2b3606640c490ed0842117499f82a7149a18ac2fc88270a8a1f5442789ab12de25b494f893d060a256c4e28933028613bc3b28771039e0e745e48d511aae142c681439d8b2a353c104c75106960e520a1cd151a221dc43a883952b861d02058c12500aa1174153811f0286082420d8447031234dc952833f225218ac40e854501623ea494f8c57138a12549b887dd175d02c62a2862b18ba2f5464f874d0fba02c2104c125023e01540a18d3708ba293431585f9104e34642778fa912de4a7c4a489c50ee25bc49a782490666461cabf870f0ec2034c1d784fb25e631e46e0802f0dea1b5ca3b4143824a015422e82a7023e18ac0a1841b088e1b040c492a50412521494f89c512660fec9b88a15073a2f121fdc45d254a28fc627839d88ea1dd2104cc450a5e33d20a1c12508ba050c277876504123124b788cf9046f251443296bc84131d94277845d1f521e544b741439a160ac44278a51188a33d43de887480ab047c09280550286082469b8c0f1a323ea494f89c5073a2f32104c2130249050e31581431a1608246018bbf046e0e76277862b103a1d34b73839d0f1a25bc90b423789de20744e189bb12f217f43cb84a7177d0826150933f086e56fc93f84490312521494f89d3105a57ca0a1c62b103a15143ea884f041213bc7d4965112de25b494f844912b6271499f8143181612345e44143a5be11243ea8143046e2fac2ca83fb181108de228848d175508262a2862b103a2ffc4d0876704122eec3a68295046e5b9c3c58cf52dee48ca11bc7670faa27044dd895b239a211422484510286320a104d33f2b7e11240c4847880ab047c02a8d3718ae1f042198a3680ab047c092843b00aa342c6248c0319f210cc4278d332d7a14bc32e89bb0312346c8e685e3078e1bbc64384511569015631585450faa213c2558fa92ca225bc4a492df046e01545f28a3f08a230cc104849718a108de7d4929f138a11242a2862b103a10cc24a96bd26e224cc19f834114f6340c5dc8cff190208dc47f8a288957311421987c126ee33d2253c74d23f5125e2548790892b27143e092f30e221e72246c74d073b0e74b7343fb8952166a1cec78b23f5047e21d811f0cb6350208fc43b023e5ae21a5d5c32571047e08f81250876196c68683fb1a5633ec3ea87650c7e1d2c275834b1a3a1efc1ce8dd310662f04459842105424cfc3aa91b50892383a1cec5410faa270c4e089bb25be256c8e68595273e34f422484a9250e050c1ce8c8886972a543b2834f104e178c9d386ef191234f44928c05149a0a9c0f3845d21da566c3b884210332073c4e189331a76149424a8394839f12a44a492df0a325a64943411f88765ae4092843b0cb634341fd8c4b1a56047c224939f139a2194b5e8cfa823f1d94625834b103233ec31f874b09d65af44e189bb138a24f44a491cd115e4e7c2468c8908a2301415396f1088e02545e0841b254a02b40c487b1039e1434800868b023e12042c48650891b33ec2758a9514565bfc2468447012a2f04a3a80ad039a5612246c949152a5bc41048c051a7a12a4b0082f70a31121640e87610e5511e6685898117fd0d2e219865b18950bce3b587ef0e82152436e41cd93225142092c43b0cca04920c6cd1b0dd634ca097cc010e32311a092c43b0cce0494179843b090a04bc6708ce719c6150432d8ce909de189490f896f12da253c4ad818d19e6228c38284810952333c4ef8cdb262633c20c6c93d230a336c210818d19e20e5401d848104462e443238c412cf22eda0c6c48b0c762e445db843d188104be0928cc708760bcc0928485031a04bc66281cd09fa25b44ad894f12de24f431284ef069611e4668434b8c4a0d2cb3c848d114633042458ccc891b3364677863b176911e64518705090212a44ef8cce869718942a1834b2bb6049c61d931318790d2e66c8c3f146233ba0e6ccdf0b7a1ee42a18cd726261d649088cdd12de12044ef92d725be1b9459a418d825e331c0c687d50a8a330c3b28cc509fa25bc4b6894912b61654255418d89de13b466b412f8cb63322092c43b0cce0bcc410843b024a1214097865b031a0734b3c8d190696569c6a195f712de25b44a78d37014e341c23c88a88697207c6df8db914162f646ba850509de11e414b874f12de58046e541cd831a196c09781252cf223240e68d292b4e350c0c78bcd1a0e1dc435882970e9e3c7c6ad41cd9b42365c6b28bd5031e073414b8c9f0692579a0c6c65b025e04940c6834b1a36342c3b296791a56063c31284ef177e34cc2b68cf886970494097865b031a20a441087d506961d9424b85412cf2129c31295f72ca225b4226895b0a121d4c41c8421091a0d846f18bc908f21c1425496c88adb1ee42148603155d14266818c810e0a11e42e644a7acf2208440f8d3f19f62a145e084eb08f20a5c3a78d3d095258044ae8704892f1d94b3c8d1d19ee) (q (ReplayFast.packedGroup 6 0x1f043ef954b0ce6229c224803d1f524ddc4b992e12a72330201eca95180a332451e803d0e8a34ea182c4610ce64b9c4538d3f04aa355a170c0951a2e10cc3e0809500aa18dc0808a8110aa3454b2288a7147a320c33984611a221f741a08d0d111e330a080c10118aa025402a810110a2315a112c1892d49019e0338871123e217411286ec84ab12a411bc76106a9073e30f82f48203025402a867f04b6025402a81cf020208dc4288d171a6a334c6ac8de50e3230346828a73296a2514372893904924b445e541018fc21dac37c810110a234d466987d50e32303412a8b031da9040644084a30df21dac3f08e391a6e2adc6b08cd514b618dc49989c3138225244a7888902022f3412482e0839f025402a81cf060a214468b8d351bca36c43b282f31a4e0d2c6a0820106ab13bc53e82f4869706741e38a3b181a0a9c22e84f708350c160e78095046f346469b8d611ab6341c11b8a72839f025402a867f1102128c141862f039e214469a8d270faa0bca141c8810df206443f082b7121e203437784bd030a0a0c76a847b06aa0042179c889270647c20e7c7e1012a01543b596170df206443558d19028634dc6b08a5b126627044dd894f12f222247d48d291a8620340ce8eef039d047e16c811e85c334646078769289e341a058c0b11ac1025633d8094848b333c0888d3c8447322463e84250221079e2148297015a1d3c8e941118c3e15141a1818f0a15025604a88b5022234dc4298d32822322d404a811103ce214c5e486711a7e1bc468141e782222f343388504839b500c6308c388223025445a867f04b604444298c531a6619c469f87d510a619fc12d8d0324b24a7c12e93d319a21c642268c0b0e8e3242088c095116a357c62b8d37014e1f3cafc8cd5084a19c46a1861f0a8a063c2ea94a8812b13f445a8671012a073428c8753230a28446958c4919f22efc546828f084210fc27680ad1a621d7c1118c03149a11740f388e30ad6044427883211b765b1c01d81891a5e18041138a8b12dd088e056874f052a47520e6c6710cfe14648c293d305c234ac67c8421198e300c276818f118e146a04ac8b509fa19c43b7881b0cfe1f5404a8753230a59c450885310d62192c1d1843f044615140e68245149a1174471856b02223cf419a8dbb09d2438c01d89a311fe25b418286f119fe32043688c42848b15145d186d317f907368c2843f0d621d4c410881b0ece07345dc8a7b1a020a54351824505e61f945159451078e28d450c818919fe1d044d5874909d24a0a122c7670faa233c422818913a20f1c96f8c8111ae092c37289111fb507362a29185087e49644b7929f25be097422886d30d6259c450a8bc717561f9451583552dfe51446de8a35039a28642b982451016279c1104223a30a19c41d1843f0ea61dbc33f96710c9610843588c4b19f62f0469e822306963014526851d02210d2e3af86a30e9e2a54410881b052a475c46991cd254622c42748451191228ac1a594508447088c01d89b2874719fcb38864b230a10842988a110faa4f4c29b82e1074614bc44d937f144e1492297ccc114ce496494f825d0a4b18843f2850d937236f478a80868747332444d8c0485c30a643b788210a6e5bb406b886f06661d1c17095d8812b22d427e86710a4a143404a842f10a232846698bcb12e64d8c1a183a2812b10bc22388510cfe08a43278d411a0a32845e580ad253e400412e84490129149645a84fd0ce2149429785439c7230e42168c548a5f110c45a867f0452193c7ab8f590ede214429b8cd32dda4e8c37f4525ab3a0a8441387550ce21dbc29284590fca28ac1aa874111fe26a429b8531148e1c54a0d452590a2350465080b11b8514664288d348a1b214462a44fd8ce213f469b8bcd0a0b350c3788d0689fb22d415884fd0a0a335462b8d37084a0d0c3b786b11ab6128435186711a86341c35c88bd05361f144c58c0e8a0b13f4282450b8b1652a21abc36915fe068c0a983568a13139c2f74505916a2c5c6b08cd518ae34dc31b83430ce2350c0c794a9241e4a7c20289c51c3513f69e984fd0287050c6b044fd8ce2358462b8d371a861f0451b44c584ae1314b384305860a2eaa262c68d087512ee1798bfc89572eac2288ba2894f02f43db80be892b125425381c103563ee2253d0f3034e3fba24ad0d7225e06d47e4448dab6e0fee1fd81c103563eea1fdc3fb21b111e684a81bd226111d623a9099226e06e47fb4475897606f40e08f9c87f706d47e5439d9fd206a40df8fb8869728643a043058fae20745d38bbf17722f141a085450d421f1496e875885e7341c2288c8084af10ec33280548413312c64483cf1a7d073e1418ed4828710cc62b40558876199c02a411fa5d6131202ac0551ac2015469a8143024a047c02a81cf08ba4cfc2a28d050da62f2a0e7c055023e04940a18d35039e1f542a2845d054e293440e85f91a2e13bc3b282f512de25b44a496f1088e106c9528199067e08246a9855b18a908263a8847509f64ae20a1c0551ac2015469a8055023e050c0e7c6291a09050e3ea811f0a8a0154092843b039e345c17a965112de303496f894909de20745588bcb0162050ca4982571aa657acae98a28839f345c60682f512de4b7c4a487d50a8a594494f84ef0eaa0a8437d85f9103a209c0588a2b2dfe050c68282f30dea) (ReplayFast.packedGroup 6 0x2dfc0b4447ba1d2069c7f2443382de20f21b7d14106de43fa214c8972a9234a20b4c1692269106e56982e282d305a40b6907e86b30d648a044078bc2177c0434403808e0114811430b989a0c2c6a68d0f1a720af466543f5884a332a190c19506410f266d390ba878f5354765436f834e3ffa1b6d049219627b48c642bd89de0af21b1c4ab17990d6685081b91ffd0d1e2eb854b0fc632f4190c19913690bde1e78c8a85e7463c8d982f920950ae6a3a8f2c8527421c6d940ab80fe02aa097c349025d0a0e0d690a284ef199c01f424580fa29e211bc1850bdd0896a1b956683030fc40c08ece84471dc493a421f8c6e18d464d41d980d607620e3d5d324a9065e01d82cf2a2d04be2a28b2a81834f4cb3893e128a215cc10f409580de01b41fa8afe80ab1f641ac403d898a015401e80950182312468581971a66229c8c2846908c219cc21f8c03025e34aa0cbc09500aa342c01e80c1032e19cc23093d31a564b9c5368bbf0c3e34c43d2876119f21d3c05692d123aa24dc1498979044a107a0cbc09500aa342c624803d018259143a988210f1e49cc41c8d2b087e04bc14c8c032a961f9c0cb40d9a5d25ada060c67f00aa00f404a8d0b1a6e071c699918505c2108469880d927a633e45df87d310361d9462484eb25a21d3c0568937128247344a195fd11b6211428b829305ee11240608c0325de1dc4190831f057236ec113803b1a5d03661708d310fa646142108c490ea6331c21f8bf918061dc406c41c780aa214c69b412fa7a64f14663842102030d0c1e340c58ed61d4c37a95c509ba478a033c6810d0a3f540e3907e80ab131402a803d0202019c0978c4b039e25bc4b6897325be256c97080c50fbe552c5f282e12c8a31442f28c32818b314c3208c510fce29b42308c390ea6591441c954b18661084b5a40678202131402a803d025e019c3ef822308c24f4c42692e70eba0bcc2a284ef039e29fc06242238fbe552c453918505c2591422484210446073c4b992e12a720d8c667422388063322091cd25153a34fa033c12f0202131402a803d00ce118497393d305e615140e7896d12b6031432080df8e4e340a062cd010da62f1a033c12f0202131402a803d142220843a9876d1072591c210843f053208dc14185c10f9e1eec12282230fce4b9c1e783412a961124033881d0a8a073c2cc896d1c5e156c66640678f761f3c2e08a11151e33245498cfb180a207c2758769135e24544898917129223cc4c984ff10d6145428b836d06de0d1c4008689094a037c06282770246019a141ccd11a7e355c1a18545031e4b9c22484d4846f1b1c1b1819708061c9c2cc8d02832f11a42d4412f8ce604062628055020208dc62b8765025e312c30f8355094612a44408c50825f040411b8c5700aa131401e812f032e311a097c7d50b760b846288c43095247f45394101898a040462b885318a50406262867f007a04bc14184c5012a040211bc4c50cfe025411b867c86c7157466442e18ed61ac211bc237007a04bc15fc645018d08de01e812f098a19fc04a82370cfa19fc141c6451b9908de0978055098a00f404a8237057e1d9433f8a1127a60a0c17981cf06aa0b844b742f399f62f049f48d3c857f08dc6a18d07039e25bc49e92d110ed08de0ce8b5c825f0154262867f007a08dc09785ed0b860afc3188889129647341b187d510a64e7c1798cd1089a113c25184a91922302c8e38d5686c7049c410815519aa357c053881f068618343518e7b25ee356a15fcd2910a63492097c03d046e131402a812f1112252c49891cd12a225242a082bf0faa1d949cf82f3089212a48c28595087e333c680871909d65bc460442bf9112255447c89511292335468384f5251629cc1e48d55080e356a097c2371a52331426287d5025e19fc01e809506c619fc8c28859087d08de2628055007a0afc11b440590a6029a15fd3d310a60afa11bc055098a00f411b8d251112254449e93d3051f2f249688d02846f131402a803d0ea64f4c14784a1046e2224179895105c312a449e8bc725a2340215fcd291a0e2f34444931925a108de5de8d2327d233da088d0ad22b206e48044055898a025462282371a2a1f3c3dd80551a1a0afc6618aa902210afe01e809500aa34342a293d317761b4c67a40558ce6015211bc055012a3114262803d0fbe552c5ff86731a1a151467a925912e64b8415f8cc3155208da15fd3d30da62eea02ac4c5012a0154080c67f0cf9015604a84c50cfe511404a8c45098a00f402a8101032f19145ae819d018d040668c87d51036342417982bf09461a8c4408d1280ab0d041a18c83049e330a01ec03d189200f462a809500aa101431b803d02023144254876105c20d546254101812a015401e81010cfe215462981970ddd101604a803d18890f1e0c796b725d259f2182ca91243d00f604a803d00aa34d418283a390aa34ca182c03d1a6a10cc04a80550c6e2a340808d0b05c234ac4538a3d08c211a46978cc70a8e300a170c673020108de14d8f52807b025402a82e1020200f411b8e3919a60d0c33982011a8225c49b1854512e6135497084492cfa10149738c0d0e2e35643bc8484846f118433992e70402350472a82371ab100f61708101012a015431b87c108662154182803d19a2591464887dd02220d2e3398d3e807b18dc42a83050866))) (q (ReplayFast.packedGroup 6 0xbde15d86f905ed0c0e04983ed007a1d5415e84910cee19844c182f71d0a14d217bc7e30a96249c2eb9164857b0fb46c5817d29220aea147d4c91509050e84a8ff1035a43da09fc94d1a91049ea2282bd014d048e3f185db101d034e3f184bf107103468c380d88127024c01e86610cda034c06881218cee0892069c7e31e0e203c02093be81a30344069803d02ae024c33c86610ea619dc336810101b20ccc79b410182020fd206cc0d928890406090885302010486629842519a1034e06980d1007a19dc330866d0cf2024ca2280a70a2e04fc9e981432ad20a3c2078121052622946a48c531a7e324469281230682049c18286871cc10486049803d0cf219b43308677027e4f4c053944503d206243a988210b1e157c41b8617057a0bdc5e18c4d153633f452580ad245649347ce8ff31f5a3fd409084cb0e650af64298d3f1792340ca42926f25a10a3e3a992d881a7024c01e86790cda198433b813f27a61d4c0689445014e56bc8c284210616034c0898b1b05ee214c1478c91066e566c1cb84a31c2212d429e40d3a7a619dc33688211a42181429781f9264a107c3d287af251e16dcae9830301a6152209fc357027d050e33b8661286e4432080c8c919a9034601e86790cc2050c21086770cda51140688157087e1d1c06cc0d91d7e08246a18c0f18ae040466a420990a633442278c0a81a300f433c86770cc251140498753057a050c33680a701a207bc0f6820927a60d7c14782f71786322c6038451263633f2104c421087e128449680d881a300f433c86770cc2511405387651036024c3a982bd028610843368209027e4f4c18596c701a20a3c6a482f702a2347c24681130b0651c42e340d1949a0cec95c80d10b51082610483fa86af185c06342bd81260af49e9959706ad0d7e22e833a86af024c15e93d327e2129c01e81570cf219843a98143084219dc0539445061607e4b6385b50b660cec2cc95fb051e0bdc6458c071a8e092c4cd428f8eca145c429828f192213e4605433b854e4bba185c03d0cf219dc330944502ae029c3b2851701264f4c224845d108a27444e792df11e623f41478d49178631346458c0706be0d0499a8d45018a351a147c9d1127a214c14742bd807a050c210866d075e0c2c0ac82bd03f2083c46e42bd807a19dc330866d0cf2112423180d9a88a03646a48ccb180e35347558d3881b303644298c531a7e334430f82bc81b3350c6078c5719aa03644d7430b828610fc166803d0cf219841d786770cda0c2c0f78d9525de04fc496820908f10c2e0a1843f059a00f433b86610cda19e41d7830b1a4207d4977813f125a156a185c3af03f211acb2e824882874614049413fa88a2a14053830b09de214c6298cd1161a3242049c093007a19e433085a50b6a203c12d40f3a8c2105a049c03d0cc2050c01e862b0fc6024ca35880e812700f433b862b027e050c049844700820cec19c8815030e261c30040938cda3c1c4b4864d0fc619e4292860d19563bf40f7809301e60ccc19c855d06ae055ca3a825f0bbe101c407435786ae24b20a1c03d0cc2050a278c2a126750db6496836c88eb0c544964143807a18ac78387e30fea19b433b864d12d204fc0a181d703ba078c25f803d0b1e13c4312919f219a18ec8d94143807a18ac33b813f1e0e19b44b4864d0fc618bc0f781e903da050c0208443088e2054aa28cbd030e055c8c3870b0df229c44c380f508e9050e01e862b1e0e19b44b4864d0c5e07bc0f681e90cee19e409f87f50b1e157429286450a8610bc319814302ae461c42880b08c8b467c866863b84f2052a317c03d0c5619dc09f8f070cda19343f18e67097f0104407413f9e0e348409f93fb028200b440a860101061be425f462b807a18a633c825a8c4b150c9fc842e8c1b283c7334535941e0fba0d2c1a50a6914be410948903e214ba302c7a90f461eb42a5960e8c07433c82691ab232627b48d046018fc655142db45f98ffa081223aca8715de11d452f89ed170d177e0278f03193229722eac7530f121dbc2e6d6c30a7a13742c445bda2f2468c15990068b33166412f45a99d82506a2d3cf8d1fc23ebc4f68ff08b37416480b89ed2115085e3aa821717be166639282668b17069c804456da10627b44c7456b8d0e4f6426584cf22a1085e10e82168abb4a6c8d9455bab560826104861f05ed14be2d18e0a8a4b426489b81bb234d0f2e8d3919f2096400413c83ca8a3707040de8f828a33246c2478bc489db13b487d42f79a920bdc62645178f961f5c6484515aa6202ac07896d32dd9142e4968ad08a0b152c2db436da34a0db48ce44ffa1e2069c7f644fd886607f4073426d84da09e48c441b997a206e2135d237223a09ac88744f785e24a120a5c16302950fd61fa8c4c8947128c73b44f5859a0b743a04283a0020a0c88044f1a34e42640d790fa89db42d481890f313da43aa250c29d09420b8a274d1a3209e46b486889ed23290eae0018e7f1dba3ae43648f7a801304441d58aef150e002452f414b8732052a1f5c159029e0faa26ace411bde390c60e41b1a1ba06c483c44bd8b4e2ea2255d03d224a431489b89ed225d12960fe81b997a638fc0b29054834b06947d281a720d906960dc81a51f81128e2518f99034e4182251c1b9034a3eda250d3a122de0c521b3cf8b202a06e481b416986ce) (q (ReplayFast.packedGroup 6 0x1dcc60441a79f62430c0d390b2812f025c1b5432b8ada128a16ac9651cb64c42151c73d071a278c10c8ceb2d950876397821d0b3109de13c832b23d60f42130c73d050239b417f821d171a098210bc5a50aa50446088840710460c82088c111080e002421e82018ce6193a088c40700120804167811124aa32ec0f1817b071a1e945364111801210dc2038201059e0b54162811106fa0e0c411876d06661c74212848d0ce619e433d803f2c8a55ac1fe81f910921ecc723847d0f0e0d1c3b695c509f6135c013950b01bf34fc6998d5701be3452088c00907de1db419c8e0d07ea04643f587e9071a00fca92806780ce0ef42e181108403101c004820103c608b4a9880ab25ce1db43aa964514da1e249ab87a5279e1c32100c4071046002421b843d081e0e0c1c38dc108521db43aa957f0e820a8c33c96450ce609dc33d82e9042e0ff4100955b09da12ac343858a8853002421e8437080e103c212c10d10461db43aa84d8881f0fbc5c3876d0eaa38340f688490682461c4e482f1180e302c42a8c0c880f002421e825a87f72094304946c82331eac08c855487eb2094918439d8e621ca43c486531ed637fc327866b0a45031e86380c6872f452c88181a720090dbe1ce8efe83b7076c87c435fa30a096a1acd6c521ed0d5e3b7851d0e810d1e3fe8194838b523c70b8ecb038a398a052d42701490d06543851b1e190c8e898839b22410c863aa876d11c10c2e22f860b19550a163fc87fd235d032e06591070b1645620b4c3dd0a2617ec089874104f205a40d287fd1a921a1c280898f008a0c1417784a3050a220a182d2850b7e3082047c4c9099e3dca045c0d9060a06b4045827904e645c2045c323011e022c7e041ada20640140d690a8860b40bc7c781ad20310c0e279943685ef3aa47cf81b520cd08f627f80e683ff0dbc59081bf03523f020edd135034e3fd20cac7fb2212402c0d3915a81b3424487881ad1fd9034676c8eb7034e38c2065c0cb1f82070486f40cb835606d47ea40c786ca24d44b44095879646ca049cf1d1c9a3ccc78589ed1d2901d658f8199006100f612c96848013024c01e866d0cc2002403a915f03ae02540ab83ed048a06545bd80d90082031cb38803d012a055c04983ed0fc6202c3c3803d00ea024c8af809502ae0fb40ca866d0cc2075c004824516f6031c06c88350fc6202ca48806d0332292c78889ff081e10440f681ef07da0cec18540c780ea002401e809502ae024c1228b7b07da07a40eb915f0cee1984336844701a1025603a81d70126457c004803d0cc219b404a843f0196175c06380d98c9632aa065c009087e025403a81e903ae024c8af803d0cee198433695971956034441c872903b6192a04ac07503da07bc0498009007a19dc330866d0cf2032c1f680951d7a487493681cd11560362065c009012600f433680751e5a08f41b481d722be198433c80cb07da3af421f81cd04b60d6490281ff093a2b1c2148ffb0d0e229483b85651a4907fe2a5858903fe197a065d21d16f501d601e86610126031c03a80cb104e055c17b830500820c0a182c0c7007a024c03a80cb104e0bdc0ab86610cda06041f786770fc60c12185c2e11e5e248ca3282208607060422f42f79b1605f458482ba8197031c004803d0cc2024c065843f0dbe117a065c03d00ea024c6c5817d061501d601e866101265bac01e809300ea031c065845f001210fa15ec54b1d821752065c03d012601d404992a9004a007c016803d0c0a0024181843f104220e43948a4107d9031e004946280eb055c1f64009807a198403a87e300121d6c41c804110161e1c01e866d00124f4c03a8661018e024c14c875b107201043f1880b104257a439b8f2d01960b8c3808de883b720843f1854b072e2baa004c0cb007a01d43f180c703da07a40f781d70126457c33b86610cda034421081db08860104207815703320a840ca864d12d227243aa91871e5e002416792bf00da292c15e89ff0dde106a15ec6610cf2075c336819512d2193408881ef1392055c3f18677197a201419080b115ea123c3a286871d6900261ee8b87042e00220cac195068e249a068ccab05ee1932065c03d00ea1f8c063866d01a220849e98299019657c2068c0c7012600f40688157048a514a080cc0d181e214460340d180ea031c0f681e903de075c049915f007a19dc330866d0cf257c4221854302320adc17b91870c9a25a42ae8f5722863afc9268687237900265778009073e297a03ac0c703da07bc049803d0cee1984336867907da055c03a842101a101d601e86790cc2024c1f68157057a096c33b866d240a23d403a83330202036215ec093018e4874a2940c7807a198404986df007a19b415e815702b20d041ab835f018e198433b875b1072010432583978fe2202c2a5892708e6197a1afc03d057a05640ab834106ae1d6c33b86610cda19e441c84210e8e03621abc03d0cee198433c84430c1a0bdc12d4341807a1fc4049817d0682208414c928e8683024c0be8d8b007a0c0c185c2bb056e2c22181c03d0cc218a215ec03d0cc2024c0c0803d0cee1984336809306064f4c3ad82bd07da1f8c41c80c700820c16405829129220fac325854b124e11cc4d24303807a024c181814f0b4a16d41f6949110150c0e01e8093057a0fb433b866106060bdc30682d30a69) (ReplayFast.packedGroup 6 0xc12034c1450c05017e00086df00bd019e06c81ad0dee0824607405f80be08b4000405f8002078c0ee800924a21fbc3d1821b00e60d34a9881d903ae0444061838d2c26458411987710ea2017c13087411466090c33e405f8ea20024119800103c607840ec92ef055200c4977873f0ee21e247159680805b259472d825e804b520c1d3400182220004007c821263d0006007866d0cee000403381110012009421c86790ea6490c3a988370c2e1b0c02f400f801e17b401f811100024fc40f981f700ce00240128439005a19cc33d92e706ce0e0c03993f10b86069c1cb81db073201a2039c7eb24a101a6532818c805b002408880670002009421c800f0bda00fc9f881f303ee02a46e680730ea60e5c1c181db047249443f7821b0136147c33e94450c121d043b882091abe34dc6ad8d070ff652d2012c1f70012096c33d8024801f04440008067007e07dc004800f0ce619ec05c8a6d0f4600b41c192e727e203bc76080df068e076c34387f9227100b607785cc804b03bc2228e9b069e566c744400f83e607dc12d8b5d10fe19f2000c0670222002400081f5001e3c5c03485b50b5e19e433b866d02b21ecc1be80250c963732012d2b70c2e017a007c001001e532c0338111004a19cc3258340804b518c039400f807e00040fa80670222003c339867b25ce00643a994630eda591453683fd0f46154c2c494370b9a13740ad80fb2b76571480183a702d100663118276801f00fc00081f5009e019c088800904b6373421c883516ba19f4288876f2b72154c00c838306fa0e1c1fe8135026e160c2bd87b30776003c0a280791ae2599453780310966237a007c39706b22b04343817104de3f3c81c800f0621006612d8b5d0cfa154c3b795b9007e07d40278b1b028a01e400c81a50a3a14dc3a082a51322162401281770ba256b412c402582261ff46f18a851a06079c66840198ede013c004834d02a6053428e85370a621d0400c808711be0964145838c8003019c0fc811100120dac000867b0cf2119c2348849109600fc012810f005a50dc09d402586822bec012402d86fa1ecc2bd9670804b0fbc41a9437045e0694343802b08e20094add8ec080571e1c07d95c5010a0cf2012c11308e217ec16a832a80030024088806703f20dac3a988370002192c33686710c12181ca3180a903f20dac3a9883708720d84039838306fa0e1c3d985ed286e04ec016802b004a03f4a78809c8153170c563409d95b2069c0ed809d0efa1dac3c08d79032a1fcc1c9811a813b076c0d3816303f21d04157846306020c3c3f987890daa039a039c5ed05e22b1a000c11100ce07e41b580090ea620dc30b843916ba0004361867700bf04fc0668005880a0a3a000c11100ce07e41b58b5d0abe00243a9883708720d8401f867d0ede56e404e805f07060e1c09b858315b21dbc288851d0a4214dc29880730f0a1e1c1808ce504d211ac1c980c908661a1c269800522662a6400090ba800b2f6c3fe83d7120a241c48585d311824b1400280e301ba02a4a03903281c73ed47d58107023503260d381db032a058c08d83d7020e24148178fc121be038c064407397b62b643b78511173e13f4073868704ea04b48998fcb206e01cc2658d68825b0f743fe856b0b7e4972073c3dd17b6069c11e80e708f6076c136839b13da53fc82984c920a1017e3b78511094a06943439083131e14742908537025a222c77c951900be0f747da8fd30f0a1e1c083828108ca12c2096c895113e057c0a3859120f90276088806703f20dac3a98b5d106e15fc2be85731d3e0c74291811100ce07e41b587530cfa1dbcadc803f001210e41b0851d0a4208bc3c2874108fe05740c283dd0f1217ec0898279013a1e94151839307a2242c475832d025a214c6818cd103ce34fa04ec7b327c60ed4512809d08d50dae222846104b50d9e2f682f107810d06a3183ee85e3170c0d240698b6a16bc9a04067822200240c4806707060df403481ef0cf219dc33688dd05e210e4b38861701990bc6314806980ce0bc41d480690cf650da178c067021a00241be80690ce60bc421c96710af620d43d988470aa90bc6034867b0ce607bc01f8d7b04ef4b9c06f88551a2e350469a87731ab101a60048067021a096c21c8dcd0c1620d433e876f0aa9019e033860b0c9601a40338111001209dc21c88350c1619ec1b481ef25ce254c0f68f2d14da1db4b2287a32ab21d0415783a7066e173213bce7500cd01a6088959700d108e605388a5024f1ddc668406980ce182c12d88352486019c305800904b610e403486c30cee185c0c48111019b049c09f406980ce096c41a80090872182c33e876f0aaa03f4af487a32ab2046479681e903da07bc088864b00d203342c4414584122f34096cd4319aa079c68340cd88720da42988537293a03341c094f7127e2afc1ef87f2819b0e340c382392a1d01a62af803f0afa148c3b7851100120d8428e822f0e8205740c282af071a0bac65c823f0f0e1bd41ee83a7072604b41ee827706e60514066806920690516445888d258624741ea885308a904b61b380cd1116225444f812d028a415a033c111001207bc6e681ed0ce619e433d803f2b2e59c42228411088a0d3c97388130eda29b41788c7f00ce0c74a92833d16ce0c7a178c34113922e1c97782f11af62ffc6028c0b1806))))) (q (q (q (ReplayFast.packedGroup 6 0x5364a6f40a58756431c186406780061204a0e403181c6557407180a500ce00c4064872902fe1e8439d80e70f0e016c07d880d00de0074a5794ed067a07bc10a40e781c60294033803101ce1e843d687af0f4e1aa4357837f154e1ca439882530f1100c607180a5006203d4033810b28a614b471e410b8afe037a033c0e3014a05fc2718031008217bc2bf810b00ce0294071810b01ce0e0c01a86ab0d5a00c4020920b29460034001817f09c617bc2bf811d09920e1c1b087f50f42165c3c3811b04ea154477281c11c45047676b8e2d03823dd208dc003007221cc48683db1e325c7c904410b814a038c0bf84e3006201042f7857f0f421ca441b80090b2e042c1209462821703d40188ec081a33d5c76e81bb1cfd029605281c52aca0342063c7871019029608581f101c600c42718041021624d411b80a501ea1ebc06390e5071a0022085c10b0a261e8439881e903da07bc58c811b109a055400488c308722624310411b8216144c0188e748217038c01884e328c6037c74282990bd20902073d48907c5038e3d0880f01ce1e8440780e302161e9cae0950310c200c439488391ce9042e3d0810b101d044651d8d348217038c08580c907060022087c7a110160a441c187870199042e07180fd8f42202c0be80f529761b32071c7a1101e038c073c0f900620fc2071c0e3014a55946ff8031218e0a4c1b240e39bfe00c406f85130c16192a06fc1730ca503760b8816f1d9103667728f18819b27ac22340bf8ade3b62018c695019a036434580bf0061036606187a10e761ebc40780d901ba540c07940dd819a1a54346803081b3033434a868d0149033634886952b161a3406640d1960a2e3c75181af1cc503363948837218e1e843d388611016203c272829101ea52ec186924b06c90326a6a83c71c2e06cc75140318062385c76e81b51d45030e33f8661024902fe3d380a5017e178c43040bf8f423974ae0880e816f1b0cb35864a80f308c41618a328033006403c876d104603d4b7640af81d22362054cd4902a21222051c01f00da04ea04ec047008a100c65b81a92039022e7588edf1d4a06dc76640198002006426a808b230a193a045c67300f100660008019230a39d2005d2510016086c3f7965280f300041af4019800201e40f786730cf619e401f800100f259c400c40799076096a012c6cb15d1006e6a48afd0dce2c02000c01b03ba006c0008009004a03c4a6388c50f5e1aa4357838d05ae54c411f40258002006c0eb822d0f421eb43d787a703b207844f1401b8036000401284ad0e721cec0f4851301160efa033c04f014a042c4eb4025804a000414c94630002006c004802505321cc439c873b0f5e1aa439486af00be1e24b6584e5071a0efcaa881e90145009600d80010e76009403382d312fe01e2033c00100361ce439d8067077e07a40454069877e1ce4034408b83e6028a034c1f31cea54da033c0671cea144a012c01b0002085c03480250116518c1df80b70c9e19c404dc7310e523b043c4408b8036000410b806900e737fc32940258036000439d800900e6009403cc1f51d3501ce0f4801a80d31e9c0338861015e532c063406783d2019a02fc7310e5251a43c4402b80e201bcb6940258e761ca417183870a25006e00080250f42006c398872900be0a6433d954b0055017e012801b040200043d0801b14da01a4169805e80d307bc033d0c7006235ec76e40258002006c39887290f1213947b5807d0049017e2308444804b19ec29e401b80020024012801b070659540aa86a904b60c9414c800309021e1c98e946308a61acc987403198263ae40e08e128037000401287a10d5e1aac3d7801b1cd20024b2a838d02aa000c24086a90f0e096c14c843903e2518c018832713f607ec09494a3009a017c98e832480bf049c713403181f61e1c0aa800309021ce439d86a90d5e1ab40fb81ef08d6028c19a813f064a214c98e8aab0d0e00c4a9680d0804b00040128008806b00d476481631d0d00d60b0816d1d1d009639887af0e521e24189946909ca3daca17828b1436096c14c843903e2378ca3194cf077204fc007c687193a3bcc1598e30800b52ac00180391e46394c13684f680030444007800102420444004800103ae009407b9531067a589422287530ee249540bd805f26ae078c0f081dd01560764002867b25ce29b45b384c30f4a1e8c18f838d023a1cfc15282a9006211fc0a495c4800b0004112800103ae044401280f72a620cf405f80790ce20024b1284450ea61dc492a817b00be4d5c01f945703c607643c3851d0a42490ca3682a505fe264437087f30f6659bc19f928d006a019c14280a7150a001466888d11a6500d603381ac804b00041168001004a00b633d8224804b017c000811127ea0004a989357007e515c0f181e103ba02ac0eb8111005a0bac19d8771062a520c012878901f257ac57b915322c205745ed8dab044a19c4045803500cf029c6f18a8510a6210c1928d0315ca334201ac1432b9a371413c85c9250900b6004800103ae07740f18dcd2a624d5c01f945703c20764088802d006a19f4303806908722d742e1806680d3111474d834f0546096201ac009000254c49ab802d03ae07740f18dcd007e515c0f081110ce2193c21c8537041a0574034814519da050cae6859b0ffa371413c86f7006a) (q (ReplayFast.packedGroup 6 0x529c2b2941281131a3400284ad00ee0a6407d801500021cc439d828d014a039cae3831f0112061452740899bfe04fa03bc005095a1a3400780771cea000c240873b0f5e111c74d8c7f014a279203bc68d1cea003c00296550d1a00540008333093e12b4b83833905621a7c0268057000600e403988e702ba05e40c2800d131a045c044887080bf1ca441c80152b5a591412d400f8f0e0016b8c800500be1a34b828299002a0c9ca31822d002a1aa400082990d5e5b2c58e8b4d001e0ee202fc08f0d1a1cc43948789002a1ebc02f8f6b05160e240048076811f1a3400a800100ef00545aa8b5310aa2d32002c0770d1a005400287310e52138c3c496d300fa148c9b28677057901de3468015073a096a033c0030aca133c0598687040d001639487310f1200143d7868d0e5220e46ff9529002a017c34f80df071600240228066800b1cc439487890d1a00540008dff0122037c00281d70089001600a869f1ed60a2c047831300be038c04d814500ce1a1c0f681ef000a3d8a033c145002a038c7b5828b04d20c4c02f80030072023c263887100ce224c03b94a7193a4824b8f8ea70d0e530477940a5851a00543d087ad0f5e1e9ca06830913c5019e3d7838d1b4a019a03bc003007202cc745405d909e2d4a025c28d2831005600a86950096076400a404b802a557400a87a10096202a022c7a10f4e0112025cb89101d01160f081dd1d5900c67938f1305de395a00fc12b0005005600f80150f42031a00fc015003e00c43d0818501f900563988729002a1e2201ac57f0ca5005601a80150e5220e400f80310d521abc40480cd02061c2c02285d7009608a4863805d2d96479ca5d82e480bb431c0bf87af0149012e025801e808b007c01a817f02061c2c5278031002a1ca441c8809019a1fd400186391dba3c9c79f805d1cae05b413c804529163dd4264807680973b740258f26819b15fc09f40358e521cc43c48015003e00c43d7880907163b8a00ac03501b2007c0bf8015008210843d08729106e1e1c02d880d0b2e540c86380cc81b3005449a8035003e01043d080d91cbe03b44f4880c81db1e1c01a40d9802a007c01a85eb126a00c43d0805b00061aa409340358e621ca43c4811d03a6007c0bf8809002a1ca441b80ed02061aac35680412416000c39d810f0e16293c171810b02720504264803503261a141dc4035802a040c076810f028a036400f804109c605fc2f787f50f5a1aa435690c716c207a41b08035023505063428ed682731aac356801f0082482c085810301da08a400a810301da043c0a280d9003e0104271817f0bde00c43fa80030f5a1aa435690c716c207a45af8b8b06c200d4243811a823b040c00a89350e5220dc31c80ed802a3c9c00f80411dba1cc439487890097000c35586ad24163dd4264804b016600c401c88091e7e05b4076410f806252eca4690c714222d3200ac01f002a01062ed8040802b005400f82c102fe15fc3d0868b1cf100563d08015018e1e8400a880d003e1a5c398811d109a1b9402080310d5627bc5a88b49021e17a45238b430a6e52d45a2410f83de138c34b80df03ee043a08ec1550f420054406801f0d2e00c435486af023a5b2c5a682992b01047600a801f0d2e010408e4121a8c60904742411d81b21ebc1c686ab0d5a007c90586970062000c3548b4d169e2cbc6d28851016604745aa8299163a089c77884c904a104760b3816d1cdd040e00f85e30205043e3d087a70bde397c0bc8eac820700c409f40fd93de016a066c6a9147e2ac45468aa114f62a543e29376802b007c40486ab0d5a1a5c020920b009a138c11b855f02a6061400a8abd00621e8435480cd00b6013c5018a01001a1c0c34e824d1d05033600f88092e3102961c4910c803f007cb8940578216015c26340679bfe3b647318ea300ce290c47b409b8f5e0e346ff80671661007e066817d003e44341f081e52a0652bc05280312aca3e8c35586af28f61cc439d87290f0e20e418c809b0aae1aac5948b5104962cea04dc2e70ab25c94592401f819a05f46f68015295e1e8440587870062029407e801f02061ca441c82e70e761ebc090401f82fa0e0c09c801f028203f4a5787a10e761ca4405878705221b341718537021e49cc5c9843f2792026a081c00300723d44757811d1c4a3ba478d8f05099e0acc024810282a7000c24087a10f5a1e9c3548289070236020a8cf810d063dfa096c07100d614f2066c0cd025a051e0a38ed90d023b720a3c6851ba1026e3d68649013619f432f8244828b02cc76280e51c2d050e230867c825b0334394812d10720a646ff80a501be00c43d086af0e0e202c3c38c9d02861a1c779955f1c61050e6ff806707722c8a09fc0030d5237e2096cdff014a194a095c5610ace39f2094c1f112d103360528031169902963d0880f025a000c240868d014a00c43fa87a10e52202c094958b106e1e1c148817707d2033429989eb0c9210bc0478f4d1ea239c47488563025502963d0880f014a04b60be812980621e84355880b0dca0a442998a2914060c1c4fc89f3296a27c2093ca0113ea122c4f840a58f5a000c24089dd0cfe1fd4394868d106e0292047c08f0005048620e842a823b3b2c0b78f5081b3036477282731dcd037606e84b71db1042e02580451ca1039e3d087a700a2015c1018eac81c7) (ReplayFast.packedGroup 6 0xcab540b980064d02059c00329ad02a6001928e814b000c1bb40a3800604f204dc00328d902460019450811f000c4df4089800615e203ac00324b501ce001923880d3000c3a0406780061eca030c7e30b59017e2548b5080bb5bc458e405395be2cea014c0291651013660284511911012e067838c80932d5402e8b56808b51d403a40438eaa0a741998e29274500e61a683c2806f04dc0c340318cfe198412b402b800605f498188048053113c5a0400f8052003a012ce6d0439007e09180d280371a4405c4015806e1852007c02306e1003630f8482800b1f0c53140038006006c0ec800c80070034aae87a7000a2184001801b001a07c40f54003801e000c00d800d0e621ca43c484e32a62267a007c01b000600340078d728007006c006801f045a00140158e331ef6000c73f85651f021e9c4308015004a1fe45eb402b800a1e9c4308f7b000639fc2b2800d27ea009614c80150d561aa40028f81015200343d0873107621a6200fc0050f4e218400d800d001e007c73f85d91ade04cc106401f800a007c719801500063dec267816b0f0e3dac1898f2704d20a2c0728030803f00543d3800d0e62145200dc695001b001400a800309021aa435586af00960114037805100a600ac0068edd25763b845808b0b293608fc14c8b150c6e280a006c045002a001402587a7003e028c4308e9f0b1e003401286ab0d52006c035805300a2007400186ab00ce02ec31a85031c3a38b43658a02804b011400a804b0f4e001400f80a310c23a7c2c7800d005601ac00e8003017638dc047850313e1003600a802b00a60134027800d00a2010c002800300723a747898f751f020584138846f0d9612bc431401f808a01b4038804b000a005449a85f7004a017c00f80bf0d062b5a022c005009601240348061126a005400180a5008a385c281808900e50116002804b009201a40308935014a1a14022408f802a070c0e0808e808b012c00a80030122011428181c3011f00047124089839600047654061802a1aa435580a900c218d4316808f011101a6024804b000a026c49a80691dc200141a28003014a38dc281868516bd0296002948d28c6431c14c822880d300540348005013624d402582e90092003c76081f10cd208a204dc04900d2012c00280150bda4d2cb618669025101260028069013624d40bf80490096005417484e3000a005439887292b8a19d46e64091802a352435486ab1b0a1b9c6c34049800a3b7405980150d521aaca23800f09ce0244a838af704d20a2c79f816d0062001400184c929163dd2018c0051e26012479380030072482494282b11dee4fc4018409b800a3b740598069009600542f6934b26ca163c04d84e3010d026e001800501223e0426880390d561abc0ae817f030a05e473f8f3f1d3a03fc13e86c507260e6c1318f1281230054b3f408f8d521aac5ba4089802a2de2030c0610c6201ce1d6801516c901a6002804b002a1aac3d388610d5201a40a380a880d301a43d3800510c2012c00a89b71dc2054404840698f4e0014430804b002a51a40f881471a922e040028f7b0ffa3cfa012c307002a00ac0298051009e00143558f811e263dd4260802480cf005435486ab15962b243738ac4809700140f886910095018600a86a90d5635b2025c667000a01a434f87a710c219fc00181550096532c00681fb0cb6095c1868edd1ef61304102884f1709012e299869f0cfe018432d8257009501863d3800510c219fc001858f0caa0c3476e80d11ef639fc2b2806100cd01a6002869f0f4e218433f80030cb61994330825700964f1ca65800d061a3b747bd8f3f098217e2025c7a7000a218400186ab061a3dd47bd8e7f0aca1712002c0690096076400240698d1e012e002806d00d601c400a868d009617d433b96c28097001400a804b0d1a1ca441c800100bd012e3468069000a0074a16804a80d3001400a8a07140a21544fe404b8d1a0014036806b00de01c400a873b0f5e000406480f30095017e18380150056014c02786a90d5627e45028a0114061b9c1f9404b8c162afa022c01516c5003e00a9720800b1ca40228839000a017ca15868d0012003c65d8045009608b4a71405f800a003c3468cbb008a1ebc02bc22d0715012e00a8088801f0114394883900e6001434f8057002a012c3468327008a003c02f808f1ad60054193869f00ae023c35486af05a2005435589fb1a922e649d18069286a2cb4b84855704962cf2039c0050d1a01143d786a90d5e002402f838905a235ac06482991ce9017e025817d0d1a011402f80048097011439488390d1a0014022804b002a1ebc039838b1df6538c044cb331672215459b4073800a1a34039807781f6026a025c7af0d521abc00481c505a20e3a022c0050d1a1cc439d804b01ee2b6c92a81d71cd205eca62804505a6071a025c0052caa1a3400a8001001e000c01c84810d5201dc02583270d3e037402b8088811f037400a800300721204354808993f635245ca931d01661a1c7bf86151de501de002807701121e8430582992caa1eb43d7808f071a26b2047c00501f61a34047809b89c62882047cdff0c95022603b8299000a12b434f96550d1a0054000800f0f421eb439d87af0f4e1aac3578089071a10fc20f879f011e02e410b89e2811f005400186ab1bfe27ec0488b9916f2))) (q (ReplayFast.packedGroup 6 0x2d5c0aac85316a5054e3f291850ea61c047b786bf101a01041f285ee82670d84004404d809a350a096c27d0be504963f285310a1904860048b2e801b063c006825d0f261e6c94f88cb0e461c6c9bd40df889a1f5c12e929f11961c8c38d89190801033e0c7861f2951030e3a883951ede3cbc24c8dbd0046266205dc02713dd02c62278b56815f152c06f40ab8cf210ea04ec81f2501025609282568127186c6dd82872cc9022e0ea95be80f3000400a4057869a4e9c54488ff0a1100d63b586f52a0100b610d8474802f4c3421540158012009c00a81e303ae07840ee80170116025401682230eaa027403c9339006a1b7c00540358eaa01e499c95310156088c9b69357125a097c049803501e2033c294876f286d00d601a8057036643bc858902d13da439a03cc755197649540bd839107161eac1a98079286d0276111936d013a32ec92a817b07224eb411d823105a2142a04ed53104461d549b693390dbe002c12f836c812b005401381d88117005401386df002a4fd400b800903c6075c9b681e1004e4614215809d02f64954045864f1af6025204ec017002a075c01382f70506193c045c67304b5015e7f58faf1f1a27b47f040359fe206cc87b4017802a009c00480ab03b2005c07c8440802f0054004802700ae00540f188a70012075c9b681dd1186009c0f08017044624b4a9880350eaa4ce40ef809303b202ac3d287b1011605ec294837e8117009c00a9531001200d40f181d703c2077400b88c30eaa4ce40ef88a726da088c1b6892d03b202ac8c2808b0a52573437b88308117060c4b34035a8d632ec92a817b12d5005ea98801728d632ec92a817b00632a5c1c587012c41005e9b6918508564fd4a9888c3114e00c400b892d1ff22b447a490fd06f20e140da803b2366193c32986070b06046c5714031aa621dc495e88810a42089200bc01712ca23ba00bc42b06d9005600b9463002a1d5400b8035011600c4042c77101c500c60138019002e00d4045812b1cce00c400487e5022a0d341f093a501ba40a440882311b9100c600b8031075e11ac0458e67004e006400481f907fa16d42d794cb28fe019a01ad565002d00c6004821312ad005e0138019230a002400b803521da084c018864f09aa07bc0f488a711d2230c058843506c500d600b80270032461400480850c9e35ec01a84d5037e07bc0f49007114e230c2158b1727461882042c017004e00648c2867308562c5c9d18015001213540f781e911d2230c3104035806a005c0138019230a00243278d7b09aa32ac76f81ef03d20434453914d1186068c2158b17014202fc3104035804e00648c28009069e03cc8768213055600c43278d7b09aa3f5c0f781ed03d2453481e88c3218a5b34892839f05f22e840568bec8063067400a84d4802f009c00c8009002a135465581ef03da07a445388c3006200d4338866d002e16e40968316806b04348c28d7b03463d648d9809f0142229c496877101361aea018c0091186229c8c2834f082e0a9ca3a819d2d9a35ec179918f236643341cf8bf317e221445f740278012030ca2e8030802f0c2c32d9185002e182c01a81fe802f196c336803f003246143e8830b001219cc338882509aa067430781ef03da04548de91b302fe397449685e70ee204b446f83cb06362e6c08d8258802b00243468019230a39d4329864f0a9a20943388115286e005400b8120802b0054a31868d0032461473a86530c9e0c2c2bf81ff104a00242a681150cda0ff42c1843b0abe1fd409086ef06f20e1408d86871c56068421590bd227a444c89f85cf22890056a31868d0032461473a86530c9e0c2c2bf81ff104a00242a681150cda0ff42c18671025a10ec33986090fea027438484d7010a1b642158027054a04cc090836f070a1a1c7e690bd227a444c4d8914501ca005204ec1ff0032002408a83fd025a10ec8c287f50a7a554406d80fb03f2027404286d908d610ac152877100ca0c641088687217a44f48899145002b059400a4085826a36d43778e2a804f00641ca918508d610ac0fc955b2aa203bc01380850e120cf411f892d15c5005e33986090cda19c441280090eaa084c05f8155015e0c2c1fe838503f20b7c00b80ba815f50b463b80ae82431a3400c91850c9e19b43389437104a0024329854d022a19cc3048e7502a605540ac845f17c61c2409041598d1a15fc1fe881503f21c24aa84155842602fc23541538c122094a31830b0afe160c4078815072a23b4145945b00c905460fa92e6824b00245528124828f09fc1e141459a86197468340738eaa01ca0a0d5d5071102e63f189ff017104fe095946281330264aad40438886010c222413d8a9e026a09cc27926aa0f62064cb45169224945a840b78fc6203c1ba80c88007000c05b406580060192099c00307f50466001811880f3000c03c412b80060c8200cc003003104a600183568183000c0604127800612f2091c00309e9047600188688237000c4024117800636da08ac0030d79043e00185068217000c62f41038006391a07fc003022903f6001892081ef000c16440ed800657a205ac0030169039e0018e0c81c7000c47040df800624ba06ec00308b50366001817481ab000c06a40d380062242068c0032cd5033e00196ec819b000cb7740c9800657fa063c003257102fe001957e8177) (q (ReplayFast.packedGroup 6 0x114008800f069e458c9b6806d004a01dc0c9802703da01c203bc25909ca06ecb5f8389045a0a2c0d9400ba1da517403580450022003c93f84590be20aac036819d00ee02640dd81d1001502660c98027009101dea2e868d0c9d01ae33988b70fd60d3cb2087e706a2461400881e708c219ec333916326da02640ff8229003201b41e98b28808b19e41a780f3069e1cdc397804500d6021c1178e73069e08bc39b872f07120a2c3c44071965205a41e9406d869e03ec117854e80d70044a2e825a808b00441a7808100f65174038873f055a0aac05d806b00da1fb40a780452b1e153c12c8149018e05f403b81ae818f105403d935302f613c4024825b0d1a1352022c34f00d61fb415682ab00da02ec15382a10e7e004402280c90712086c06340c98fda1cfc03d8081282a571c063c259029201de2d8847e80e30d3c079401180220fa49a9834f0712084c04088bb0e0208fca3a81ef0db1004600783e7002101be0648b3a802300443f181f28023021c1a7806f00721374298839500b201c487680f304260cf41558011083101be1a7853701f601640388011071203cc10987370556545c11f40598cfa050c4534011869e209c08d825901e5003e1a7882700224cfc8b1936d008a1cfc156819d00de05fc06c85ab001e049c02c8803072a096440380c680b3138c02c406f8022458c39b9475267e138c1a7838b071e061403b8289010e08fca8b85f50b4601ba008c1ef08b21a44271834f104e56fc20e86d90e6e1cfc156822302fe037406c8107026a16040bb8127002238aa111c4e307160e3c1118077051208fca8b95ba845f0a34309422387160e3c14481952a4908760bf8192843703eca1e409596ae025459d405380a62d5a015c7e30576034c2eb84730056136a10bc0e106522424a7741f3869e01ac07940039a92000c0558d4c800720fca2088210ea6461441b8b4d0876002421c80031299072e35081f2837f150453984a90b76251a0d3c3db258627620a0c0670aee2042063c17f221a0ae4780814081531a3400c4095889a2d02023c047197d013e04a821b0bc6185c15b853b0a7202a43a88f6f29ee013c1de40a9832a06fc0be80a9034e126c2c240958436178c30b96710cc219fc948925f0b0a1c243809509229e1e0c0e580c70cb60da404a816982d22d520e5c21b25221f9430b925f0cc214cc37289e1039659c410b821d019218fc67c8bfd1a0e33d44928d0081932d5c0648b28842f085c68b8d59296a34d210ecb3b0c7e320210dc6172ce2086c693821b0c7a2d1a10dc6172ce25ab210bccf91ac6363c64d8c15124a363210ac84f164d0846069837d0ffd083642a8b52841712a42b885e4841324acb38420790a22d32102c7e5274e047415a420381b24eb205bc661016d04fe411813e8257208c09541bd837a15720d7c40b035d079e23081e6824b1f7c092411d82fe0472100c68d2a5107fe3468e7483f7199c05541f5853e106a0f9c81d0ad106be20a81ae8247048c16d41f1952e1c045f141eb8bce17a401c41e783ae4f920b9c9670f4a05cc406408d85ee0a0a00dc3af001202340f084d50706006c0f2c661000203be3f18041101d006e04681e109aa0e0c04a867f0002006c33f881501de149c760408d83c20fba019c03310fa50fa019c04700661a9c352808c83bf19b421d41078bde1f8c2fb408d811a041c42d41c981ea00e20decf41037a072489d41dd8b1a16242a6864e808b0d74022405f80be2d120edc009168d06fe2c384570b1906860df8083034107662a086a30fb22dca0d8cb6b259a06c20ead679001102de3a99185008202dc92141d391021f8437c86ef101a168455d91f507d2258a0ddc1bb04b1072e37c87e1272d070e3f181c3057507161a483fe8387152c783802b0ffd04969eb880d00ee11c200ec01d024902e600e80b8808b00740224077803a01da030c01d00c106fe00e85ac837700745c441b7803a11b2060c01d018106ce00e820a835f007420941ad803a37aa0d4c01d110d069e00e88ac834300744c24195803a11020c9c01d062d063e00e8618831b007438a4187803a3a620bbc01d1b6905d600e8a3482e7007444c405b803a016a0b8c01d148d05be00e8a3c820b007451740bb803a28b2043c01d145101c600e8a1280df0074506406d803a27fa035c01d13ed014600e89b8809f00749254039803a021a011c0231b520c8a011c3c9217d00864538000803b007441480210176013a010cab90042199c4f7806d00d6083400c4021914e1124b228667003a27bc05584610ce619e431b8a67151a295c54a842d025d0076558806b00e20074b3886430ce214f200ed67100d601b4037805100e22afc082957713de014401391850002192c3bd803f001200e421e8421003a185c010844900460abc234816e804727bc8c280270002192c3bd875310420074011817109f619f43b6806882e327bc0288027230a0004325877b007e002401c84210c2e19ec0b7c16f02e2299c06f8a9482e327bc53a8af9025e2bb20b7c9ef14a629840068a58820b01b4035810480a327bca2e8008809f2ac44288a9a80731f94028804f007105963b8816480730f8401c416d8fb629da0b5c855192105a64ba8b4282cf0b641e2880a82cb1d5412480bf0666260c19884e51fb905866a88c4f079e32320afcb4d02b3) (ReplayFast.packedGroup 6 0x2a243808204802f005c03385cb00e22d32033c0670b96000c5978b4d12e64a7c970825d16ae46143b684210872546c5a081c51675019e02b8b1d00062cbc14b829516822ecc59484392549005e2e58b4d002e019c12e929f00e349645a1406780562d2a00bc02b1696019c5ab818900062cbc9f68057163a151440e8b410cf611a42338b4516522cec27796710c2e485c4b7897329264b845a78b130eae005a033c5cb169a00ac508806716ae15142ff897325c2015c5a08b1d15ce119c59d406780065174597405780060754b3c8b2e80ab20843f1806680571d4c04c8071107e172c41c802b00061d4c03881212cf220e42109273012619c42e582e1016e015467a8bbb1a12344c04e815300ae2a2468884490dca25f204ecd130ebe320c0c5954123b6138202ac0710132000c3a99273024202dc1709679012602745a18cf719f22ee468085410b762a8c02a86e512b22a248ec95231901027600180710ea649cc41b8121016e0b84b3c86170126206c27580a70faa02745a38bbd1a464b3c14b874f2781029e275876510362d246988bbf259e1a8c14b874f23e5027604c85cb00e2000c3a99273106e048417096791072108430b8093251606fc6a78b51178e054c9678297191e5a5449b40938ea60264038867110a649cc00180931872330c6688cc5198202dc1708cc7199e1f540df4093a8ba0482038c5cb00e202ac04940998b96077a049c5cb1a9a01c6038867316ad01de1ba896680e319ccb6f85cb1a5219c468c8d07001201c469b928b0b7635540ea8bcd25a224ec4ad80c500aa356a038c0b701a2029a015c00102b1004e42a801d005601c433c867b00262c4c48b929f16a6345469981cf0695004e015801302d501c60158855289500ae00e8013053620a40b788a70cf6112433c86730c4601c4015842d105e2d145a78b490ed2072a038cc891a762d2c1a490a6805719e4038802b190604bc5a240718a1e1da42a384ef191a34bc04e83490fba15144158712805719e433d8d0a8053112c1a4829b10da240c17e928907420e94070827912c1007642883f710522c5c17583f7002624b44288ab71566325442a829b10322c4c48a891325c2499c96f89c70052356c3b1824b0fb615d417d88d702da0bf447d8279099a03840b186f3025a1ef4485801d07b500a6053867f10521dac3f081751aaa5124499401d91fa0d0c3b1829b04961f6c2ba82fb26de235c0b688fb05fa587c13c83cd021203842c984cd24c1004eb22801310a219fc414825b1a860adc30e801d1a6e00a45ab8009019e04541f08a89274e1b943808577262e2bd2014c01310a20fdc6948829162e051200ec851105219fc12d82b716ae002408a859d274d004e428867f05d620a4b22825b0fca20945ab8009022a03441a683e115124e9c6de854d0e121be408e91f500720e3477a8146800b1a8c3af86268007000c1b0807706c2002400e96df0b962d0c0388b57169a2d1c7848005168a13ac8c282e116a21f4c0df8b490fc601044058f6f0dca004c5a740058b9600747848b47168601c45ab881b169a0d8441084f300522d242a087d50b761d4c8c2876f00d200ac5a788b9000a0d0c1138b4127a62c72015c03b2a2e065c10c947c8053172c104401d8b962d345088029168a19dc2e58b43169a28440148b4500e22d5c5a5881b06c22d2409885450faa25b494f825d089259c48c2864b003a035c8c3843f0126030401d8b3b0da22d3a00ec0530a6e0072014cb4b0a220d844108029243e0bd490b8b47169214fc2eb8f0705761f8c015829107d61412014c5cb00e22d5c5a6896f253e285c96f825d01322d2401482e116a100a63f1844900e22d5c8c2804110163dbc3728b4f143e4d141238b1d269e4f4c01440998eca14441aa82e100bd01c61b0807101760264b38861702662d045a583430cf612e45a28b290536031c064896f12e6252496f92e107fe1124973867916a2125c5a440c98cf630645a240c788424f140e640bb80e2000c1b08077057e002433785cb169a2d145a18b470cd605bc5a4928b169d0266001836100ef00245a9407180060d84004803588c2229c5a94003813219e41b080090066000c5a440338cf62d12001c5cb0fea000c2e080330f9e0d8404c80090ce659c430b8af1169500ce04c8361001200cc23092e716a100ce1b0807101320d8400487bb0fea172c1a1803305620a5c211867b018e000cb228b4516921f3c2e080bb16a21f9c9738035089219cc1ff8077122615144ad8993132e4cbc0b096608177172c3fa80030b820d0c40f836100121eec05d81d901925b7c5a540c986c2076a05dc5450f9e1a8c4af8640810f172c5a6403386c200242e58b4d018e0d843dd8099068602ec00487f5168e2d243e785c12dbe59c433d91851696185cb228b452dee10842a28b97168604fc1f68e4516761ba4043805f15ba38844bb81511d1a00cc34440c78cf2026205dc0090456591459d409986c200243fa85cb02bd021e40e8979244e17f4640871f113901de0048b4a80e300245a0406d8b4e3faa035c37501a501161c0935b044100461ba80668017002ca2e806b00221a3412d400f845a5afa005c34f01e6003c005945d00d600441a782a100da096420a9463008a06ecb5f8389018e08b41458086808b1354024400f8352002c876945d00d6)))) (q (q (ReplayFast.packedGroup 6 0x45401c854b065d0076b128042800b019c01a82070cb600740028b4a803b016c5a4400580b60014019801d163a084c59787c1054200d43ea8545168648b49bb896d0842256c93f8b3b0182035200ec05b000a00d400e82148067033402d8005009e014c158865b104e2d245a58b43167648b40198459253e2d3c10289c500c224ca029c65b006a0e4c3eb80cd009e14cc3a6805b006a20fc5a48b4b16862d142a2922d2ca225b4224805312b61dc424280d58b2a2d42066cb53109e00d202dc0350cc2081a01acb5700b62d5c0668b4d10aa00d2069c095032a0272068c5211101033e0b8881480d30c0c03440498eda1f7c073401d8426002400e8049019b19fc0fd407190a201c2062c8030205025600480050cf2198404a40b79cce0fbc16e80e280d7031433f806b0db602da062cb29004e301a035c05f00d6199c4ce40c3937a3b6a03cc02700f102c6346804a805b1124016406f81f604f2030c4310241017e00b8021804222da028c69301f2138c02f8051032a060202fc4e3018a0eda009d1f5002500ce3f28032805300740f18018803b03345a64005800a2d22009cabb0679001602d858f1682019c02f8b29053600a458e874d009200740098b4d0fca1f84002865700dd00a6158805b16ae017c5948767168202c414d87d500ce21044e889cd13aa499c8ec8867109e01243aa801315c21f945a88b3b049600a202fc05b00c2019c5a0805f163a0a5c3a68049000b016c5a58b5700ce004c5a187e1245a2d44002896e80bf016c0308b4b16ae1f543aa833301862d3402482490a66260c3728b4516a2017cb7b85dc8187016c5ab885100cd02565ab820700cd018602d8b5700ce081c02d8b5700c2004c5a187e50fc202545a8875f0cae2d1402f84eb273e45244e840618092016e02d8b5303f62154033405d810601ec2f0806080b71f7c009cb4100ba2ca402d8b4d0026019a052c2b700724e9c1a683e101de080a02ec06700b62d34428954b16ad016e3328b4300ce2d143a586611692013c5a08033169e1a843de805b084202ac32d8b4b05ea25bc50b88cd2b262ca202dc4eb0e964ddc4198b4b138626ec32c8949239a39ac5ab939f16521d9422492f100b900ce15b839500761c047b784df272e203406193370149008633387e90876212401087df00661f9c6ab805b0ce619ec69f8d150c3a0952010c7df10aa00840f3801900cd00860108066819b0834033405b8fd2016c3338d2c80b71f7c3f483a30fd2016a045c08b267d032641187df0205031eab082df1d6659ec27281c8818b19e400b40c190324df2001c00303b9010e00180428093000c02440bb8006087a05bc003020102be00184268157000c21540a78006080204ec00318f502660018e9a8127000c1144089800635ea043c003141101fe001844480e3000c5e5406b80063032033c00316a9018e001864c80b7000c69a40578006111a025c0030ca500e6158803907c24eb402582d7059e015c0ae805b00c6020c3f2834d029a23fc23183c304fe1dac440852b01ed018e00183e10fea0e4c412864d12d23d0c7948e3501ca04e202dc05707c21f9478a4057a74e0fe40258235069a03340f585372c8a19f201cc7e500724e9a02ac17b0439012e9d383e1069a0e343f28039856e0472019c0031ab900ae0158ea5036a3862015c1ab0382385200bc00304b500460068011069e596a008c34f011e1f84066882701a6000c21d86710202004442881111a2d004669b8d071a3232546ad84eb0ed2082a006c64f0007000c3fa80628007005c2e580030ea60032001c055000600cc3ef81a10022016c02b84b92ba500464108057000600cc3b6946306f601543ef81a1230a59c40158753114e03f4170801106c211c4271870b02e2057425c964504ca012a019c5cb005601548c28003003e00e433e401f8fc601040d04003806601548c285cb0ea6007c001802b0a6e19f200fc82100d6007a001c03300f6229c0fb80550cf22084b2287df01fe0b8433d816717b601f425c8265230a00ac3a9876d01fa172c055837b2ce200440018125027e036c03f83610b962084033807101aa2024654804a80e3005c4148821101e01dc1c18381023602240d281b91bc2215c2fd826b13b653cc5be406786c2005c0fe804b101e0e0c34381a48097005c2e588291042035440481130946215c13781a680734614b3880570056172c03380388023018c02a91852ce220fc3a9802b0b962084025867d0fc6007c008854b0c95012e8c2967100ae00ac2e5864b009614dc01cc7530a621dbcb3885cb1042065401c8171102a1e2458380d518fd012e1f4804a80cf0fa4325804b8bd204dc03b881500962d6a031c753002e172c006c0011071000e006805700062e9a02ac009002d0036a2e80570b962f0c02b802b1782015c0068bc9002e187c8c28421002e015c5e68bb10cf2229c5df8449025e59145d5400d802e015c02a8bb1001a037c22480671755015602b8bc8802f0154038801700062d245a38b2f16ae018c05740558006021c038801716922d1c597854b00c601540aa40718abe00ce01585cb2d55005e2e5802b1696005c2248b4d2ce2185c03892e716a21f640498b530b822bc401940938892229a038c5cb00062cbc00b84490d9e2d345ab809500ce055200bc02b002e2d2a033c0571042) (q (ReplayFast.packedGroup 5 0x5e013800700124dd40558001002e19cc9fa800d0119001e0008007003a0094015d46308bd009600e8057003a518c00380350002007439f873d00fe0a9c205834f004a2c6c251806b05da17ec63f806e803b001c39f87370e7a000403980bf003a0b341f7868d004219cc0064021800200d4235892d1635007639f873700e6025400380790e7a000422f82c70596048c1f480c68027000401a846b0156142a003c07900021cfc39b800700e6025434a8013003a32ec0b9838a803b06ecaae896a80271cfc39b8073012a1cf407b82c50376557403b838c800f002434a800700fe1cdc15582a7069e54c40e3951703763292003c695000e32ec0dd4007aa6207c2000c0010d1a002400383830029001e01a80070cda0ff400086090ce219cc412822d0152002400a804b070e0df409a857f0b06004401e807f00661d5405f81f901d207d4a7d818f022e1dfc40a4007801a00060098001004e001a009c027003a004c010803507fa00040fc802b0cfa1dbc0048089002a12b4a3182b10eaa084c23582eb01c63aec79482171cb100ae4128009000200d404b8755042602142354021875e000200ec01900121f8c15b801d00ba028a00ec2b70385004e3b688230002008400980b30eaa006e03f8014802704ac05e4001804e014c26a802f003a00241c1802b003600d400080470076532c0fc846b086e574c05187e300261e1c40a403b8012014c26a8383005600bc0008047003a0df401a803d242a00ea023c0c9117d00f637c87e1028100ee00d8053001204dc01a802b09aa00bc0008211026a056c0fc801d08d6102c1c3837d007619f40c3809a807700d433981b7011e11ac3f0921906b500be029800909aa0e1c015803d009e196c33880c32a3a01e43968735007600bc27180c52b8900f60138053001213541c1848d00360f741c38361006a000401d805b07fa011c0308137007a00bc45f867d0a6e033a01ec03b0fea125413c802b09aa21e4062810315b21f8401e8e2b0a323a842048e1e80c3016c0138c11006a016c1fe80270876006c029800909aa0e0c000801d0196074c49186870955016e029800909aa0e0c0f24053804e08b200ec01d001100be0db9329005e5272027c027012500ae0158b3e806b009c01a4039918a027201ac03902ae11640048035086e209c1a680010fca0f84761824f012223fc03a81e9035a11dc0518395056900e601a800900fe00a43f280a4806b002401c93cd004e00d201cc0270012002c01c82b7005100e601480090fca4e9405a93a68053005c007c035012a0064000802914da1e940074035802e1db4014951a8067002421b80bf08d6) (ReplayFast.packedGroup 4 0x269c5f140038eaa0044003809507d202040008035004e003c0c886f90ed61f844808811030605fc2f4801300c60464b1e800301d9004e41280688023001c0248000801f003c00380110bc200fc040809507d200d40bf8b6702f217a403d8083000207bc0f680a7230e00b44e481bd09d20b34069820f010e18dc318810f015d00460078007012a0fa40408001006a07bc0f681e9230e00dc4968265014e13a4b1e80870ce219b401f86370c6202ba007c1d70001001e013802880070e2c76f8e81013a167a000c0270022000c00080070019000600b8011000600240458019011200041bd800e8003004400180090116004c000803508d624b446a40198022000c003c007021e089200bc01100060024045800101e20ecc1f88079002a259c01c40138006001c3b88011066607840f1831a8007002400c82b700221d54003812900060adc0088001006a1dc40b280b680070adc00980112b7e000401a8021125a11ac0d880b101ea2ddcb6180028027004400086730eda003405b40118002004c03c94630012009c03f86db002e0fbc008804a802f004c00381e30131004e000802b004e00240009531002e004c07883b307e200c2009c01706f6001c004937500261dc400b80272a6200240038001006a07c40288cbb07e21bbc0758c1b0631))) (q (q (ReplayFast.packedGroup 3 0xd400988250336005c0eb81ef03da07a4336860b0c2200fc00a807f00860df41c395030eaa24b401e811f03ea05dc08282670926063403684e90382008c05d40178ce2004e000800f021a068c050809f0026005c085801a802f009c000800f021a068c050809f00260194001800702760aec008867c80270adc003400f804e003c008c007000207bc453400f8002075c0009565001e0004305800c801f005403f8001006a07bc0f689c9230e24b2001c007012a02041f4800300fe07c40008095026e029c003809507d2000c03f817f117e009c02e80548007000c3c38007012a0fa440a80950006001c1f4817f160e) (ReplayFast.packedGroup 2 0x209c01a81ed03d2016400695970112003c19d812901a201ac3a183d30f9a486c9ad827b002616f425d85bd015a00447fb814b1f65004e0388bcc802300d42de80ad033e0132007c003004e00040ce800b0822016400188270a3a026a003c6db00f1000e00095650002003c0868003027600440138007012a)) (q (ReplayFast.packedGroup 1 0x9c02f8003000206641a780350016104420680070172007c077804100fa1bbc0228771066e52c2003c003000e1314000800b081a10443fa8027033a) (ReplayFast.packedGroup 0 0xa002400182130006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40739 : (runProg 6 (evenMask 217) (s40739,get4 s40739 0) p40739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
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
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h102 h104 h111 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40739 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3076,Z6844,(R u1 Z5 1)⟩,⟨(R (R Z779 u15 15) u32 32),(R Z4028 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1470,(R (R Z5237 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2319 u47 47),Z5854,(R Z2319 u47 47),(R Z2319 u47 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3375,Z7078,(R u68 Z171 68)⟩,⟨(R u68 Z1002 68),(R (R Z4428 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,(R (R (R Z5431 u32 32) u96 96) u102 102),Z1712,Z1712⟩,⟨(R u64 Z2466 64),Z6156,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3578,Z7358,(R u1 Z392 1)⟩,⟨Z1157,Z4656,Z1157,Z1157⟩,⟨Z1933,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1933,Z1933⟩,⟨(R u120 Z2703 120),Z6406,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z589 68),Z3778,Z7576,(R u68 Z589 68)⟩,⟨Z1325,(R Z4870 u78 78),Z1325,Z1325⟩,⟨Z2177,(R Z5685 u102 102),Z2177,Z2177⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6694,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 (R u117 Z3136 117) 121),Z6904,(R u65 Z26 65)⟩,⟨Z859,Z4190,Z859,Z859⟩,⟨Z1500,Z5282,Z1500,Z1500⟩,⟨Z2353,Z5985,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z219 65),Z3427,Z7132,(R u65 Z219 65)⟩,⟨(R u117 Z1058 117),(R (R Z4448 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1764 u102 102),Z5466,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6226,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z446,Z3620,Z7414,Z446⟩,⟨Z1182,(R Z4757 u78 78),Z1182,Z1182⟩,⟨(R u111 (R u104 Z2008 104) 111),(R (R Z5611 u32 32) u96 96),(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u53 Z2732 53),Z6464,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z645,Z3823,Z7655,Z645⟩,⟨Z1363,Z5058,Z1363,Z1363⟩,⟨(R u111 Z2220 111),Z5731,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2936 121),Z6739,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3216 64),Z6967,(R u68 (R u65 Z65 65) 68)⟩,⟨Z914,Z4274,Z914,Z914⟩,⟨(R Z1548 u96 96),Z5339,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2375,Z6046,Z2375,Z2375⟩⟩,⟨⟨Z281,Z3489,Z7195,Z281⟩,⟨Z1102,(R Z4486 u102 102),Z1102,Z1102⟩,⟨Z1815,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1815,Z1815⟩,⟨(R Z2608 u122 122),Z6296,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z492 u78 78),Z3679,Z7448,(R Z492 u78 78)⟩,⟨(R u57 Z1239 57),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R (R Z5630 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2752 117),Z6519,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z667,Z3876,Z7799,Z667⟩,⟨Z1390,(R (R Z5119 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2248,Z5768,Z2248,Z2248⟩,⟨(R u57 Z2953 57),Z6774,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3325,Z7055,(R u4 Z155 4)⟩,⟨Z966,Z4368,Z966,Z966⟩,⟨(R u79 Z1595 79),Z5376,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6109,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩⟩,⟨⟨(R u4 Z340 4),Z3542,Z7303,(R u4 Z340 4)⟩,⟨Z1124,Z4586,Z1124,Z1124⟩,⟨(R u68 Z1860 68),Z5541,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z6342,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z551 4),Z3725,Z7490,(R u4 Z551 4)⟩,⟨Z1288,(R (R Z4843 u78 78) u102 102),Z1288,Z1288⟩,⟨Z2147,(R (R Z5652 u32 32) u96 96),Z2147,Z2147⟩,⟨(R u53 Z2818 53),Z6581,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z3985 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1424,Z5176,Z1424,Z1424⟩,⟨Z2278,Z5802,Z2278,Z2278⟩,⟨(R u121 Z3027 121),Z6809,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3098,Z6874,(R u1 Z12 1)⟩,⟨(R u79 Z791 79),(R Z4046 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1474,(R (R Z5242 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u111 Z2323 111),Z5903,(R u111 Z2323 111),(R u111 Z2323 111)⟩⟩,⟨⟨Z175,Z3384,Z7096,Z175⟩,⟨(R u68 Z1010 68),(R (R Z4433 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1726,(R (R Z5435 u32 32) u96 96),Z1726,Z1726⟩,⟨(R (R Z2476 u40 40) u47 47),Z6182,(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩⟩,⟨⟨(R u1 Z402 1),Z3583,Z7390,(R u1 Z402 1)⟩,⟨Z1163,Z4674,Z1163,Z1163⟩,⟨(R Z1947 u40 40),(R (R Z5598 u32 32) u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u120 Z2709 120),Z6414,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z599,Z3784,Z7583,Z599⟩,⟨(R Z1336 u122 122),(R Z4881 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2186 u122 122),(R Z5691 u102 102),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6719,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3158,Z6917,(R u65 Z30 65)⟩,⟨Z885,Z4214,Z885,Z885⟩,⟨Z1508,Z5292,Z1508,Z1508⟩,⟨Z2357,Z5998,Z2357,Z2357⟩⟩,⟨⟨Z242,Z3445,Z7140,Z242⟩,⟨(R u117 Z1065 117),(R (R Z4458 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1782,Z5476,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6242,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z461,Z3637,Z7424,Z461⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u104 Z2013 104),(R (R Z5616 u32 32) u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2738 117),Z6480,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z655,Z3837,Z7695,Z655⟩,⟨Z1370,Z5081,Z1370,Z1370⟩,⟨Z2224,Z5741,Z2224,Z2224⟩,⟨(R u121 Z2940 121),Z6746,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u111 Z3256 111),Z6992,(R u4 (R u1 Z91 1) 4)⟩,⟨Z930,Z4284,Z930,Z930⟩,⟨Z1553,(R (R Z5343 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2395 u102 102),Z6058,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R Z303 u15 15),Z3498,Z7223,(R Z303 u15 15)⟩,⟨Z1107,(R Z4496 u102 102),Z1107,Z1107⟩,⟨(R u4 Z1822 4),(R (R Z5513 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2622,Z6306,Z2622,Z2622⟩⟩,⟨⟨Z517,Z3684,Z7454,Z517⟩,⟨(R u57 Z1248 57),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),(R (R Z5635 u32 32) u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2760 53),Z6536,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z671,Z3880,Z671,Z671⟩,⟨Z1394,(R (R Z5124 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2259,Z5781,Z2259,Z2259⟩,⟨Z2999,Z6781,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3335,Z7059,(R u68 Z159 68)⟩,⟨Z970,(R Z4373 u102 102),Z970,Z970⟩,⟨(R u79 Z1599 79),Z5390,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 Z2438 111),Z6118,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u68 Z361 68),Z3547,Z7327,(R u68 Z361 68)⟩,⟨Z1128,Z4604,Z1128,Z1128⟩,⟨Z1871,Z5565,Z1871,Z1871⟩,⟨Z2669,Z6362,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z560 4),Z3733,Z7503,(R u4 Z560 4)⟩,⟨Z1305,(R (R Z4848 u78 78) u102 102),Z1305,Z1305⟩,⟨Z2157,(R Z5664 u102 102),Z2157,Z2157⟩,⟨(R u53 Z2822 53),Z6610,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1436,Z5205,Z1436,Z1436⟩,⟨Z2284,Z5818,Z2284,Z2284⟩,⟨(R u121 Z3037 121),Z6819,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3102 u122 122),Z6888,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z4137 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1481,(R Z5250 u102 102),Z1481,Z1481⟩,⟨(R u111 Z2336 111),Z5962,(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3412,Z7113,(R u65 Z202 65)⟩,⟨(R u68 Z1016 68),(R (R Z4438 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1737,(R (R Z5440 u32 32) u96 96),Z1737,Z1737⟩,⟨(R u111 (R u104 Z2485 104) 111),Z6194,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩⟩,⟨⟨(R u65 Z422 65),Z3591,Z7400,(R u65 Z422 65)⟩,⟨Z1167,Z4692,Z1167,Z1167⟩,⟨Z1977,(R (R Z5602 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2722 53),Z6430,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z620 u15 15),Z3794,Z7597,(R Z620 u15 15)⟩,⟨(R Z1340 u122 122),(R Z4887 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2198,Z5708,Z2198,Z2198⟩,⟨(R u57 Z2920 57),Z6727,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3174 64),Z6928,(R u65 Z34 65)⟩,⟨Z895,Z4228,Z895,Z895⟩,⟨Z1518,Z5302,Z1518,Z1518⟩,⟨Z2361,Z6010,Z2361,Z2361⟩⟩,⟨⟨Z250,Z3458,Z7179,Z250⟩,⟨Z1076,(R (R Z4464 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1790,Z5488,Z1790,Z1790⟩,⟨Z2560,Z6256,Z2560,Z2560⟩⟩,⟨⟨Z466,Z3647,Z7435,Z466⟩,⟨Z1211,(R Z4789 u78 78),Z1211,Z1211⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5620 u32 32) u96 96),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u117 Z2742 117),Z6498,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z659,Z3860,Z7733,Z659⟩,⟨Z1375,(R (R Z5102 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u111 Z2232 111),Z5755,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2944 121),Z6759,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3267 64),Z7011,(R u68 (R u65 Z117 65) 68)⟩,⟨Z941,Z4310,Z941,Z941⟩,⟨Z1571,(R (R Z5347 u32 32) u96 96),Z1571,Z1571⟩,⟨(R (R Z2399 u78 78) u102 102),Z6074,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩⟩,⟨⟨(R u79 Z315 79),Z3505,Z7261,(R u79 Z315 79)⟩,⟨Z1114,Z4528,Z1114,Z1114⟩,⟨(R u4 Z1834 4),(R (R Z5518 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,Z6316,Z2639,Z2639⟩⟩,⟨⟨Z529,Z3712,Z7461,Z529⟩,⟨(R u121 Z1270 121),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),(R (R Z5640 u32 32) u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6550,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u79 Z732 79),Z3884,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1415 u32 32),(R Z5131 u102 102),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2267,Z5788,Z2267,Z2267⟩,⟨(R u57 Z3003 57),Z6785,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3351,Z7069,(R u68 Z163 68)⟩,⟨(R u4 Z980 4),Z4414,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1674 1),Z5397,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6130,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩⟩,⟨⟨(R u68 Z371 68),Z3564,Z7338,(R u68 Z371 68)⟩,⟨Z1137,Z4624,Z1137,Z1137⟩,⟨(R u117 Z1909 117),Z5576,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2691 u56 56),Z6374,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u4 Z566 4),Z3739,Z7517,(R u4 Z566 4)⟩,⟨Z1313,(R Z4860 u78 78),Z1313,Z1313⟩,⟨Z2162,(R Z5669 u102 102),Z2162,Z2162⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6622,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4004 u78 78) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1444,Z5220,Z1444,Z1444⟩,⟨Z2291,Z5831,Z2291,Z2291⟩,⟨(R u121 Z3041 121),Z6830,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 (R u53 Z3110 53) 57),Z6896,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4150,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1496,Z5266,Z1496,Z1496⟩,⟨Z2349,Z5972,Z2349,Z2349⟩⟩,⟨⟨(R u65 Z212 65),Z3418,Z7124,(R u65 Z212 65)⟩,⟨(R u53 Z1036 53),(R (R Z4442 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1760 u102 102),(R Z5447 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2493,Z6206,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z430 65),Z3596,Z7404,(R u65 Z430 65)⟩,⟨Z1178,Z4730,Z1178,Z1178⟩,⟨(R Z2003 u47 47),(R (R Z5607 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2726 53),Z6450,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z639 79),Z3803,Z7639,(R u79 Z639 79)⟩,⟨Z1347,(R Z4895 u78 78),Z1347,Z1347⟩,⟨Z2213,Z5717,Z2213,Z2213⟩,⟨(R u57 Z2927 57),Z6735,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3206 u122 122) u128 128),Z6937,(R u4 (R u1 Z39 1) 4)⟩,⟨Z905,Z4257,Z905,Z905⟩,⟨Z1533,(R (R Z5327 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2365,Z6030,Z2365,Z2365⟩⟩,⟨⟨(R Z275 u78 78),Z3472,Z7189,(R Z275 u78 78)⟩,⟨Z1097,(R (R Z4468 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1805,Z5496,Z1805,Z1805⟩,⟨Z2585,Z6278,Z2585,Z2585⟩⟩,⟨⟨(R Z487 u78 78),Z3672,Z7442,(R Z487 u78 78)⟩,⟨(R u120 Z1221 120),(R Z4797 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5625 u32 32) u96 96),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u117 Z2747 117),Z6514,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z663,Z3868,Z7744,Z663⟩,⟨Z1384,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1384,Z1384⟩,⟨Z2242,Z5760,Z2242,Z2242⟩,⟨(R u57 Z2949 57),Z6767,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u64 (R (R Z3289 u32 32) u56 56) 64),Z7044,(R u4 Z151 4)⟩,⟨Z954,Z4340,Z954,Z954⟩,⟨(R u79 Z1591 79),(R Z5355 u102 102),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u111 Z2430 111),Z6088,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨Z330,Z3533,Z7296,Z330⟩,⟨Z1120,Z4566,Z1120,Z1120⟩,⟨(R u68 Z1853 68),(R Z5529 u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6330,Z2649,Z2649⟩⟩,⟨⟨(R u79 Z538 79),Z3718,Z7479,(R u79 Z538 79)⟩,⟨(R u121 Z1277 121),(R (R Z4839 u78 78) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R (R Z5645 u32 32) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2786 117),Z6556,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z736 79),Z3889,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1419 u32 32),Z5156,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2272,Z5796,Z2272,Z2272⟩,⟨(R u57 Z3013 57),Z6791,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3357,Z7073,(R u68 Z167 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1698 65),Z5411,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6142,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3570,Z7348,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1146,Z4648,Z1146,Z1146⟩,⟨(R u117 Z1917 117),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2697 120),Z6388,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3762,Z7535,(R u68 Z581 68)⟩,⟨Z1317,(R Z4865 u78 78),Z1317,Z1317⟩,⟨Z2167,(R Z5675 u102 102),Z2167,Z2167⟩,⟨(R u117 Z2847 117),Z6646,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4016 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1450,Z5228,Z1450,Z1450⟩,⟨Z2295,Z5842,Z2295,Z2295⟩,⟨(R u64 Z3069 64),Z6839,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3086,Z6848,(R u1 Z6 1)⟩,⟨(R Z780 u15 15),(R Z4032 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1471,(R (R Z5238 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2320,Z5856,Z2320,Z2320⟩⟩,⟨⟨(R u68 Z172 68),Z3376,Z7082,(R u68 Z172 68)⟩,⟨(R u68 Z1004 68),(R (R Z4429 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1713,(R (R Z5432 u32 32) u96 96),Z1713,Z1713⟩,⟨Z2467,Z6162,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z395 1),Z3579,Z7365,(R u1 Z395 1)⟩,⟨Z1158,Z4666,Z1158,Z1158⟩,⟨Z1942,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1942,Z1942⟩,⟨(R u120 Z2704 120),Z6408,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z590 68),Z3780,Z7578,(R u68 Z590 68)⟩,⟨Z1326,(R Z4871 u78 78),Z1326,Z1326⟩,⟨Z2180,(R Z5686 u102 102),Z2180,Z2180⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6713,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 (R u117 Z3142 117) 121),Z6907,(R u65 Z27 65)⟩,⟨Z864,(R (R Z4201 u32 32) u96 96),Z864,Z864⟩,⟨Z1505,Z5285,Z1505,Z1505⟩,⟨Z2354,Z5986,Z2354,Z2354⟩⟩,⟨⟨Z225,Z3428,Z7133,Z225⟩,⟨(R u117 Z1059 117),(R (R Z4450 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6234,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z452,Z3632,Z7418,Z452⟩,⟨(R Z1203 u32 32),(R Z4758 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u104 Z2009 104),(R (R Z5612 u32 32) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2735 53),Z6474,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z650 u78 78),Z3830,Z7656,(R Z650 u78 78)⟩,⟨Z1365,(R (R Z5060 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u111 Z2221 111),Z5736,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2937 121),Z6740,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3220 64),Z6977,Z88⟩,⟨Z915,Z4275,Z915,Z915⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5340 u32 32) u96 96) u102 102),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2377,Z6050,Z2377,Z2377⟩⟩,⟨⟨Z291,Z3491,Z7197,Z291⟩,⟨Z1103,(R Z4488 u102 102),Z1103,Z1103⟩,⟨Z1816,(R (R Z5510 u32 32) u96 96),Z1816,Z1816⟩,⟨(R Z2610 u122 122),Z6298,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z493,Z3680,Z7449,Z493⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R (R Z5631 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2753,Z6520,Z2753,Z2753⟩⟩,⟨⟨Z668,Z3877,Z668,Z668⟩,⟨Z1391,(R (R Z5120 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2254,Z5769,Z2254,Z2254⟩,⟨(R u57 Z2954 57),Z6775,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3327,Z7056,(R u4 Z156 4)⟩,⟨Z967,(R (R Z4369 u32 32) u96 96),Z967,Z967⟩,⟨(R u79 Z1596 79),Z5381,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u111 Z2435 111),Z6110,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R u4 Z345 4),Z3543,Z7307,(R u4 Z345 4)⟩,⟨Z1125,Z4596,Z1125,Z1125⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5550,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2665,Z6350,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z554 4),Z3726,Z7491,(R u4 Z554 4)⟩,⟨Z1299,(R (R Z4844 u78 78) u102 102),Z1299,Z1299⟩,⟨Z2149,(R Z5661 u102 102),Z2149,Z2149⟩,⟨(R u53 Z2819 53),Z6582,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z3986 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1429,Z5191,Z1429,Z1429⟩,⟨Z2280,Z5804,Z2280,Z2280⟩,⟨(R u121 Z3028 121),Z6810,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3099 u122 122) u128 128),Z6876,(R u1 Z13 1)⟩,⟨(R u79 Z793 79),(R Z4048 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1475,(R (R Z5244 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u111 Z2325 111),Z5923,(R u111 Z2325 111),(R u111 Z2325 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3385,Z7098,(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),(R (R Z4434 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1729,(R (R Z5436 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u111 Z2481 111),Z6184,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u65 Z415 65),Z3585,Z7393,(R u65 Z415 65)⟩,⟨Z1164,Z4676,Z1164,Z1164⟩,⟨(R Z1948 u40 40),(R (R Z5599 u32 32) u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2710 120),Z6416,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z605,Z3786,Z7586,Z605⟩,⟨(R Z1337 u122 122),(R Z4883 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2187 u122 122),(R Z5692 u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2916 57),Z6720,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3169 64),Z6919,(R u65 Z31 65)⟩,⟨Z887,Z4218,Z887,Z887⟩,⟨Z1509,Z5293,Z1509,Z1509⟩,⟨Z2358,Z6000,Z2358,Z2358⟩⟩,⟨⟨Z243,Z3451,Z7141,Z243⟩,⟨(R u117 Z1067 117),(R (R Z4460 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1787,Z5478,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6246,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z462,Z3639,Z7425,Z462⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4775 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u111 Z2014 111),(R (R Z5617 u32 32) u96 96),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2739 117),Z6486,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z656,Z3839,Z7700,Z656⟩,⟨Z1372,(R (R Z5089 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2225,Z5745,Z2225,Z2225⟩,⟨(R u121 Z2941 121),Z6749,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u111 Z3257 111),Z6997,(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,Z4286,Z935,Z935⟩,⟨Z1564,(R (R Z5344 u32 32) u96 96),Z1564,Z1564⟩,⟨(R (R Z2396 u78 78) u102 102),Z6062,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩⟩,⟨⟨Z304,Z3500,Z7248,Z304⟩,⟨Z1108,(R Z4504 u102 102),Z1108,Z1108⟩,⟨(R u4 Z1827 4),(R (R Z5514 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,Z6310,Z2623,Z2623⟩⟩,⟨⟨(R Z518 u15 15),Z3707,Z7456,(R Z518 u15 15)⟩,⟨(R u57 Z1253 57),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2112 121),(R (R Z5636 u32 32) u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2761 53),Z6538,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z672,Z3881,Z672,Z672⟩,⟨Z1396,(R (R Z5125 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2264,Z5782,Z2264,Z2264⟩,⟨(R u57 Z3000 57),Z6782,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3337,Z7060,(R u68 Z160 68)⟩,⟨(R u4 Z973 4),(R Z4374 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1601 u96 96),Z5391,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 Z2439 111),Z6122,(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨(R u68 Z365 68),Z3548,Z7328,(R u68 Z365 68)⟩,⟨Z1129,Z4614,Z1129,Z1129⟩,⟨(R u53 Z1874 53),Z5570,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2680,Z6366,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z561 4),Z3735,Z7508,(R u4 Z561 4)⟩,⟨Z1309,(R Z4849 u78 78),Z1309,Z1309⟩,⟨Z2158,(R Z5665 u102 102),Z2158,Z2158⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6612,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1441 u96 96),(R (R Z5209 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2287,Z5821,Z2287,Z2287⟩,⟨(R u121 Z3038 121),Z6820,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3103 u128 128),Z6889,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z4138 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1484,(R Z5251 u102 102),Z1484,Z1484⟩,⟨Z2339,Z5966,Z2339,Z2339⟩⟩,⟨⟨(R u65 Z206 65),Z3413,Z7114,(R u65 Z206 65)⟩,⟨Z1023,(R (R Z4439 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1740,(R (R Z5441 u32 32) u96 96),Z1740,Z1740⟩,⟨(R u111 Z2487 111),Z6198,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u65 Z424 65),Z3593,Z7401,(R u65 Z424 65)⟩,⟨Z1172,Z4702,Z1172,Z1172⟩,⟨Z1990,(R (R Z5603 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u53 Z2723 53),Z6434,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z621 u15 15),Z3799,Z7600,(R Z621 u15 15)⟩,⟨Z1341,(R Z4888 u78 78),Z1341,Z1341⟩,⟨Z2204,Z5709,Z2204,Z2204⟩,⟨(R u57 Z2921 57),Z6732,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3183,Z6933,(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,Z4242,Z899,Z899⟩,⟨Z1519,(R (R Z5314 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2362,Z6014,Z2362,Z2362⟩⟩,⟨⟨Z251,Z3469,Z7183,Z251⟩,⟨Z1088,(R (R Z4465 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1792,Z5492,Z1792,Z1792⟩,⟨Z2576,Z6258,Z2576,Z2576⟩⟩,⟨⟨Z469,Z3649,Z7437,Z469⟩,⟨(R u120 Z1212 120),(R Z4792 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5622 u32 32) u96 96),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u117 Z2743 117),Z6500,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z660,Z3861,Z7737,Z660⟩,⟨Z1377,Z5108,Z1377,Z1377⟩,⟨(R u111 Z2233 111),Z5756,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6760,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 Z3270 64),Z7017,(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,Z4316,Z942,Z942⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5349 u32 32) u96 96),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6082,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩⟩,⟨⟨(R u79 Z321 79),Z3527,Z7293,(R u79 Z321 79)⟩,⟨Z1116,Z4558,Z1116,Z1116⟩,⟨(R u4 Z1838 4),(R (R Z5519 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,Z6318,Z2646,Z2646⟩⟩,⟨⟨(R u79 Z531 79),Z3713,Z7464,(R u79 Z531 79)⟩,⟨(R u121 Z1271 121),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),(R (R Z5641 u32 32) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6552,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u79 Z733 79),Z3885,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1416 u32 32),(R Z5136 u102 102),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2268,Z5789,Z2268,Z2268⟩,⟨(R u57 Z3010 57),Z6786,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3352,Z7070,(R u68 Z164 68)⟩,⟨(R u4 Z982 4),Z4416,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1689 65),Z5401,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6134,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩⟩,⟨⟨(R u68 Z372 68),Z3566,Z7339,(R u68 Z372 68)⟩,⟨Z1140,Z4626,Z1140,Z1140⟩,⟨(R u117 Z1911 117),Z5585,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2692 u56 56),Z6382,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z574 68),Z3741,Z7518,(R u68 Z574 68)⟩,⟨Z1314,(R Z4861 u78 78),Z1314,Z1314⟩,⟨Z2163,(R Z5670 u102 102),Z2163,Z2163⟩,⟨(R u117 Z2843 117),Z6634,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4008 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1445 u96 96),Z5221,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2292,Z5837,Z2292,Z2292⟩,⟨Z3050,Z6832,Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 (R u53 Z3116 53) 57),Z6897,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4162,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1497,Z5270,Z1497,Z1497⟩,⟨Z2350,Z5974,Z2350,Z2350⟩⟩,⟨⟨(R u65 Z213 65),Z3422,Z7126,(R u65 Z213 65)⟩,⟨(R u53 Z1038 53),(R (R Z4444 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1761 u102 102),(R Z5452 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u104 Z2495 104),Z6214,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u65 Z431 65),Z3606,Z7407,(R u65 Z431 65)⟩,⟨Z1179,Z4732,Z1179,Z1179⟩,⟨(R u104 Z2004 104),(R (R Z5608 u32 32) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2728 53),Z6454,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z640 79),Z3806,Z7641,(R u79 Z640 79)⟩,⟨Z1349,(R Z4896 u78 78),Z1349,Z1349⟩,⟨(R Z2215 u47 47),Z5722,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2928 57),Z6736,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3207 u122 122) u128 128),Z6941,(R u68 (R u65 Z62 65) 68)⟩,⟨Z908,(R (R Z4261 u32 32) u96 96),Z908,Z908⟩,⟨Z1535,(R Z5328 u102 102),Z1535,Z1535⟩,⟨Z2366,Z6034,Z2366,Z2366⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3473,Z7191,(R (R Z276 u78 78) u102 102)⟩,⟨Z1098,(R Z4470 u102 102),Z1098,Z1098⟩,⟨Z1808,Z5498,Z1808,Z1808⟩,⟨Z2602,Z6280,Z2602,Z2602⟩⟩,⟨⟨(R Z488 u78 78),Z3674,Z7444,(R Z488 u78 78)⟩,⟨(R u120 Z1224 120),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5626 u32 32) u96 96),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u117 Z2748 117),Z6515,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z664,Z3873,Z7750,Z664⟩,⟨Z1387,(R (R Z5116 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2243,Z5761,Z2243,Z2243⟩,⟨(R u57 Z2950 57),Z6768,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3317,Z7048,(R u4 Z152 4)⟩,⟨Z958,Z4344,Z958,Z958⟩,⟨Z1592,Z5364,Z1592,Z1592⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6094,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩⟩,⟨⟨Z334,Z3534,Z7297,Z334⟩,⟨Z1121,Z4570,Z1121,Z1121⟩,⟨(R u68 Z1854 68),(R Z5531 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z6332,Z2658,Z2658⟩⟩,⟨⟨Z543,Z3719,Z7481,Z543⟩,⟨(R u121 Z1279 121),(R (R Z4840 u78 78) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R (R Z5646 u32 32) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2788 117),Z6562,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z737 79),Z3890,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1420 u32 32),Z5158,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,Z5797,Z2274,Z2274⟩,⟨(R u57 Z3014 57),Z6793,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3359,Z7074,(R u68 Z168 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1700 65),Z5416,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6149,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3574,Z7349,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1151,Z4650,Z1151,Z1151⟩,⟨(R Z1919 u102 102),(R (R (R Z5590 u32 32) u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2698 120),Z6394,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z583 68),Z3763,Z7567,(R u68 Z583 68)⟩,⟨Z1319,(R Z4866 u78 78),Z1319,Z1319⟩,⟨Z2169,(R Z5680 u102 102),Z2169,Z2169⟩,⟨(R u117 Z2848 117),Z6674,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z758,(R Z4022 u78 78),Z758,Z758⟩,⟨Z1458,Z5234,Z1458,Z1458⟩,⟨Z2300,Z5845,Z2300,Z2300⟩,⟨(R u64 Z3070 64),Z6840,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3087,Z6851,(R u1 Z7 1)⟩,⟨(R (R Z783 u15 15) u32 32),(R Z4040 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1472,(R (R Z5239 u32 32) u96 96),Z1472,Z1472⟩,⟨(R Z2321 u47 47),Z5861,(R Z2321 u47 47),(R Z2321 u47 47)⟩⟩,⟨⟨(R u68 Z173 68),Z3378,Z7085,(R u68 Z173 68)⟩,⟨(R u68 Z1006 68),(R (R Z4430 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1715,(R (R Z5433 u32 32) u96 96),Z1715,Z1715⟩,⟨(R u64 Z2470 64),Z6170,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u1 Z396 1),Z3581,Z7366,(R u1 Z396 1)⟩,⟨Z1160,Z4668,Z1160,Z1160⟩,⟨(R Z1945 u40 40),(R (R (R Z5596 u32 32) u96 96) u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2706,Z6410,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z592 68),Z3782,Z7579,(R u68 Z592 68)⟩,⟨Z1328,(R Z4874 u78 78),Z1328,Z1328⟩,⟨(R Z2183 u122 122),(R Z5687 u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6716,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u117 Z3148 117) 121),Z6910,(R u65 Z28 65)⟩,⟨Z873,(R (R Z4202 u32 32) u96 96),Z873,Z873⟩,⟨Z1506,Z5290,Z1506,Z1506⟩,⟨Z2355,Z5990,Z2355,Z2355⟩⟩,⟨⟨Z228,Z3430,Z7135,Z228⟩,⟨(R u117 Z1062 117),(R (R Z4452 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1770,Z5472,Z1770,Z1770⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6236,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z453,Z3633,Z7419,Z453⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z4761 u78 78),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u104 Z2010 104),(R (R Z5614 u32 32) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2736 53),Z6476,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z653,Z3833,Z7688,Z653⟩,⟨Z1367,Z5072,Z1367,Z1367⟩,⟨(R u111 Z2222 111),Z5737,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2938 121),Z6743,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3237 u47 47),Z6978,(R u4 (R u1 Z89 1) 4)⟩,⟨Z916,Z4278,Z916,Z916⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5341 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2380,Z6052,Z2380,Z2380⟩⟩,⟨⟨Z297,Z3493,Z7198,Z297⟩,⟨Z1104,(R Z4492 u102 102),Z1104,Z1104⟩,⟨Z1817,(R (R Z5511 u32 32) u96 96),Z1817,Z1817⟩,⟨(R Z2611 u122 122),Z6302,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z514 u15 15),Z3682,Z7451,(R Z514 u15 15)⟩,⟨(R u57 Z1244 57),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),(R (R Z5632 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2758 53),Z6526,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z669,Z3878,Z669,Z669⟩,⟨Z1392,(R (R Z5121 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2256,Z5772,Z2256,Z2256⟩,⟨(R u57 Z2955 57),Z6777,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3331,Z7057,(R u4 Z157 4)⟩,⟨Z968,(R (R Z4370 u32 32) u96 96),Z968,Z968⟩,⟨Z1597,Z5387,Z1597,Z1597⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6112,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩⟩,⟨⟨(R u4 Z346 4),Z3545,Z7321,(R u4 Z346 4)⟩,⟨Z1126,Z4598,Z1126,Z1126⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5556,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2666,Z6354,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z555 4),Z3727,Z7492,(R u4 Z555 4)⟩,⟨Z1300,(R (R Z4846 u78 78) u102 102),Z1300,Z1300⟩,⟨Z2151,(R Z5662 u102 102),Z2151,Z2151⟩,⟨(R u53 Z2820 53),Z6594,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z742 79),(R Z3988 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1430,(R (R Z5195 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2281,Z5809,Z2281,Z2281⟩,⟨(R u121 Z3029 121),Z6813,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3100 u122 122) u128 128),Z6879,(R u1 Z15 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z4122,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1476,(R (R Z5245 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2326,Z5954,Z2326,Z2326⟩⟩,⟨⟨(R u1 Z180 1),Z3388,Z7103,(R u1 Z180 1)⟩,⟨(R u68 Z1013 68),(R (R Z4436 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1735,(R (R Z5437 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u111 (R u104 Z2482 104) 111),Z6189,(R u111 (R u104 Z2482 104) 111),(R u111 (R u104 Z2482 104) 111)⟩⟩,⟨⟨(R u65 Z418 65),Z3586,Z7398,(R u65 Z418 65)⟩,⟨Z1165,Z4682,Z1165,Z1165⟩,⟨Z1949,(R (R Z5600 u32 32) u96 96),Z1949,Z1949⟩,⟨Z2716,Z6418,Z2716,Z2716⟩⟩,⟨⟨Z607,Z3787,Z7588,Z607⟩,⟨(R Z1338 u122 122),(R Z4884 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2188 u122 122),(R Z5700 u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2917 57),Z6722,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3171 64),Z6923,(R u65 Z32 65)⟩,⟨Z888,Z4222,Z888,Z888⟩,⟨Z1510,Z5296,Z1510,Z1510⟩,⟨Z2359,Z6002,Z2359,Z2359⟩⟩,⟨⟨Z248,Z3454,Z7163,Z248⟩,⟨(R u117 Z1069 117),(R (R Z4461 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1788,Z5481,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6250,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z464,Z3642,Z7429,Z464⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4781 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u111 Z2021 111),(R (R Z5618 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2740 117),Z6493,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z657,Z3840,Z7701,Z657⟩,⟨Z1373,Z5094,Z1373,Z1373⟩,⟨(R u111 Z2226 111),Z5751,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2942 121),Z6753,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3259 u128 128),Z7004,(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,Z4290,Z938,Z938⟩,⟨Z1566,(R (R Z5345 u32 32) u96 96),Z1566,Z1566⟩,⟨(R Z2397 u78 78),Z6068,(R Z2397 u78 78),(R Z2397 u78 78)⟩⟩,⟨⟨(R Z306 u15 15),Z3501,Z7253,(R Z306 u15 15)⟩,⟨Z1110,(R Z4506 u102 102),Z1110,Z1110⟩,⟨(R u4 Z1828 4),(R (R Z5515 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z6312,Z2634,Z2634⟩⟩,⟨⟨(R u79 Z525 79),Z3708,Z7457,(R u79 Z525 79)⟩,⟨(R u121 Z1265 121),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R (R Z5637 u32 32) u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2762 53),Z6542,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z675,Z3882,Z675,Z675⟩,⟨Z1397,(R (R Z5126 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2265,Z5786,Z2265,Z2265⟩,⟨(R u57 Z3001 57),Z6783,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3339,Z7063,(R u68 Z161 68)⟩,⟨(R u4 Z976 4),Z4382,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1659,Z5394,Z1659,Z1659⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6125,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩⟩,⟨⟨(R u68 Z366 68),Z3550,Z7333,(R u68 Z366 68)⟩,⟨Z1134,Z4620,Z1134,Z1134⟩,⟨(R u53 Z1879 53),Z5571,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2689 u56 56),Z6370,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u4 Z563 4),Z3737,Z7510,(R u4 Z563 4)⟩,⟨Z1310,(R Z4852 u78 78),Z1310,Z1310⟩,⟨Z2159,(R Z5666 u102 102),Z2159,Z2159⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6614,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R Z1442 u96 96),(R Z5210 u102 102),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2289,Z5822,Z2289,Z2289⟩,⟨(R u121 Z3039 121),Z6824,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3104 u122 122) u128 128),Z6890,(R u65 Z20 65)⟩,⟨Z833,(R (R Z4140 u32 32) u96 96),Z833,Z833⟩,⟨Z1487,(R Z5256 u102 102),Z1487,Z1487⟩,⟨Z2346,Z5968,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z207 65),Z3415,Z7119,(R u65 Z207 65)⟩,⟨(R u53 Z1027 53),(R (R Z4440 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1746,(R (R Z5442 u32 32) u96 96),Z1746,Z1746⟩,⟨(R u111 (R u104 Z2489 104) 111),Z6200,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩⟩,⟨⟨(R u65 Z427 65),Z3594,Z7402,(R u65 Z427 65)⟩,⟨Z1176,Z4704,Z1176,Z1176⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z5605 u32 32) u96 96),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u53 Z2724 53),Z6436,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 Z637 79),Z3800,Z7601,(R u79 Z637 79)⟩,⟨Z1344,(R Z4891 u78 78),Z1344,Z1344⟩,⟨(R Z2210 u47 47),Z5715,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2922 57),Z6733,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3204,Z6934,(R u4 (R u1 Z37 1) 4)⟩,⟨Z901,Z4248,Z901,Z901⟩,⟨Z1520,Z5319,Z1520,Z1520⟩,⟨Z2363,Z6016,Z2363,Z2363⟩⟩,⟨⟨Z254,Z3470,Z7184,Z254⟩,⟨Z1090,(R (R Z4466 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1799,Z5493,Z1799,Z1799⟩,⟨Z2581,Z6262,Z2581,Z2581⟩⟩,⟨⟨Z476,Z3651,Z7439,Z476⟩,⟨(R u120 Z1215 120),(R Z4794 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u104 Z2065 104),(R (R Z5623 u32 32) u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2744 117),Z6502,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z661,Z3864,Z7739,Z661⟩,⟨Z1378,Z5112,Z1378,Z1378⟩,⟨(R u111 Z2234 111),Z5758,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z2947 57),Z6764,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u64 Z3276 64),Z7038,(R u4 Z144 4)⟩,⟨Z950,(R (R Z4318 u32 32) u96 96),Z950,Z950⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5350 u32 32) u96 96),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u111 Z2428 111),Z6084,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨Z323,Z3530,Z7294,Z323⟩,⟨Z1117,Z4562,Z1117,Z1117⟩,⟨(R u68 Z1848 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2647,Z6320,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z532 79),Z3715,Z7470,(R u79 Z532 79)⟩,⟨(R u121 Z1274 121),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),(R (R Z5642 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6553,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u79 Z734 79),Z3886,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1417 u32 32),Z5147,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2269,Z5794,Z2269,Z2269⟩,⟨(R u57 Z3011 57),Z6788,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3353,Z7071,(R u68 Z165 68)⟩,⟨(R u4 Z984 4),Z4420,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1692 65),Z5402,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2444 111),Z6138,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3568,Z7343,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1141,Z4628,Z1141,Z1141⟩,⟨(R u117 Z1913 117),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2693 120),Z6384,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z577 68),Z3756,Z7522,(R u68 Z577 68)⟩,⟨Z1315,(R Z4862 u78 78),Z1315,Z1315⟩,⟨Z2164,(R Z5671 u102 102),Z2164,Z2164⟩,⟨(R u117 Z2844 117),Z6638,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4012 u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1446 u96 96),(R (R Z5222 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2293,Z5838,Z2293,Z2293⟩,⟨Z3052,Z6834,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 (R u53 Z3122 53) 57),Z6901,(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4182,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1498,Z5275,Z1498,Z1498⟩,⟨Z2351,Z5978,Z2351,Z2351⟩⟩,⟨⟨(R u65 Z214 65),Z3424,Z7128,(R u65 Z214 65)⟩,⟨(R u117 Z1053 117),(R (R Z4445 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1762,(R Z5453 u102 102),Z1762,Z1762⟩,⟨(R u104 Z2498 104),Z6218,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z436,Z3611,Z7411,Z436⟩,⟨Z1180,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1180,Z1180⟩,⟨(R u111 (R u104 Z2005 104) 111),(R (R Z5609 u32 32) u96 96),(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,⟨(R u53 Z2729 53),Z6460,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z641 79),Z3808,Z7643,(R u79 Z641 79)⟩,⟨Z1355,(R Z4902 u78 78),Z1355,Z1355⟩,⟨(R u111 Z2216 111),Z5724,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2929 57),Z6737,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3208 u128 128),Z6942,(R u68 (R u65 Z63 65) 68)⟩,⟨Z911,(R (R Z4262 u32 32) u96 96),Z911,Z911⟩,⟨Z1544,Z5334,Z1544,Z1544⟩,⟨Z2367,Z6038,Z2367,Z2367⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3486,Z7192,(R (R Z279 u78 78) u102 102)⟩,⟨Z1100,(R Z4474 u102 102),Z1100,Z1100⟩,⟨Z1813,Z5500,Z1813,Z1813⟩,⟨Z2605,Z6286,Z2605,Z2605⟩⟩,⟨⟨Z490,Z3675,Z7445,Z490⟩,⟨(R Z1229 u96 96),(R Z4810 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5627 u32 32) u96 96),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u117 Z2750 117),Z6517,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z665,Z3874,Z7759,Z665⟩,⟨Z1388,(R (R Z5117 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2245,Z5766,Z2245,Z2245⟩,⟨(R u57 Z2951 57),Z6769,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3319,Z7049,(R u4 Z153 4)⟩,⟨Z961,Z4364,Z961,Z961⟩,⟨(R u79 Z1593 79),Z5372,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 Z2432 111),Z6102,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u4 Z335 4),Z3538,Z7298,(R u4 Z335 4)⟩,⟨Z1122,Z4578,Z1122,Z1122⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5536,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2660,Z6334,Z2660,Z2660⟩⟩,⟨⟨Z546,Z3721,Z7484,Z546⟩,⟨(R u121 Z1280 121),(R (R Z4841 u78 78) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2131,(R (R Z5650 u32 32) u96 96),Z2131,Z2131⟩,⟨Z2806,Z6564,Z2806,Z2806⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z3891,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1422,Z5169,Z1422,Z1422⟩,⟨Z2275,Z5800,Z2275,Z2275⟩,⟨(R u57 Z3015 57),Z6796,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3372,Z7075,(R u68 Z169 68)⟩,⟨(R u4 Z990 4),(R (R Z4425 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1703 65),(R (R Z5418 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2448 111),Z6150,(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨Z387,Z3575,Z7353,Z387⟩,⟨Z1155,Z4652,Z1155,Z1155⟩,⟨Z1929,(R (R (R Z5591 u32 32) u96 96) u102 102),Z1929,Z1929⟩,⟨(R u120 Z2699 120),Z6402,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z586 68),Z3775,Z7570,(R u68 Z586 68)⟩,⟨Z1320,(R Z4867 u78 78),Z1320,Z1320⟩,⟨Z2173,(R Z5682 u102 102),Z2173,Z2173⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6676,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z771,(R Z4024 u78 78),Z771,Z771⟩,⟨Z1459,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1459,Z1459⟩,⟨(R Z2316 u47 47),Z5846,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u64 Z3071 64),Z6841,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3088,Z6852,(R u1 Z9 1)⟩,⟨(R Z784 u32 32),(R Z4044 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1473,(R (R Z5240 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u111 Z2322 111),Z5867,(R u111 Z2322 111),(R u111 Z2322 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3382,Z7086,(R u68 Z174 68)⟩,⟨(R u68 Z1008 68),(R (R Z4432 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1724,(R (R Z5434 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u64 Z2473 64),Z6174,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3582,Z7388,(R u1 Z398 1)⟩,⟨Z1161,Z4672,Z1161,Z1161⟩,⟨(R Z1946 u40 40),(R (R (R Z5597 u32 32) u96 96) u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2707,Z6412,Z2707,Z2707⟩⟩,⟨⟨Z595,Z3783,Z7580,Z595⟩,⟨Z1331,(R Z4876 u78 78),Z1331,Z1331⟩,⟨(R Z2185 u122 122),(R Z5688 u102 102),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6718,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u117 Z3149 117) 121),Z6913,(R u65 Z29 65)⟩,⟨Z882,(R (R Z4204 u32 32) u96 96),Z882,Z882⟩,⟨Z1507,Z5291,Z1507,Z1507⟩,⟨Z2356,Z5994,Z2356,Z2356⟩⟩,⟨⟨Z237,Z3441,Z7137,Z237⟩,⟨(R u117 Z1064 117),(R (R Z4457 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1776,Z5474,Z1776,Z1776⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6238,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z459,Z3635,Z7423,Z459⟩,⟨(R Z1205 u56 56),(R Z4765 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u111 (R u104 Z2012 104) 111),(R (R Z5615 u32 32) u96 96),(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u117 Z2737 117),Z6478,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z654,Z3835,Z7693,Z654⟩,⟨Z1368,(R (R Z5075 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2223,Z5740,Z2223,Z2223⟩,⟨(R u121 Z2939 121),Z6744,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u111 Z3254 111),Z6982,(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,Z4282,Z917,Z917⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5342 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2386,Z6054,Z2386,Z2386⟩⟩,⟨⟨(R Z302 u15 15),Z3495,Z7205,(R Z302 u15 15)⟩,⟨Z1105,(R Z4494 u102 102),Z1105,Z1105⟩,⟨Z1818,(R (R Z5512 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2613,Z6304,Z2613,Z2613⟩⟩,⟨⟨(R Z515 u15 15),Z3683,Z7453,(R Z515 u15 15)⟩,⟨(R u57 Z1245 57),(R (R (R Z4828 u32 32) u78 78) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2097 57),(R (R Z5633 u32 32) u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2759 53),Z6534,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z670,Z3879,Z670,Z670⟩,⟨Z1393,(R (R Z5122 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2258,Z5773,Z2258,Z2258⟩,⟨(R u57 Z2956 57),Z6780,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3333,Z7058,(R u4 Z158 4)⟩,⟨Z969,(R (R Z4372 u32 32) u96 96),Z969,Z969⟩,⟨(R u79 Z1598 79),Z5389,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6114,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩⟩,⟨⟨(R u4 Z351 4),Z3546,Z7323,(R u4 Z351 4)⟩,⟨Z1127,Z4600,Z1127,Z1127⟩,⟨(R u68 Z1864 68),Z5558,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,Z6358,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z557 4),Z3729,Z7493,(R u4 Z557 4)⟩,⟨Z1302,(R (R Z4847 u78 78) u102 102),Z1302,Z1302⟩,⟨Z2154,(R Z5663 u102 102),Z2154,Z2154⟩,⟨(R u53 Z2821 53),Z6602,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z743 79),(R Z3993 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1435,Z5202,Z1435,Z1435⟩,⟨Z2282,Z5815,Z2282,Z2282⟩,⟨(R u121 Z3036 121),Z6814,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3101 u122 122) u128 128),Z6886,(R u1 Z16 1)⟩,⟨Z811,Z4126,Z811,Z811⟩,⟨Z1479,(R (R Z5246 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2334 111),Z5958,(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3390,Z7109,(R u1 Z186 1)⟩,⟨(R u68 Z1015 68),(R (R Z4437 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1736,(R (R Z5438 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u111 Z2484 111),Z6190,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u65 Z421 65),Z3589,Z7399,(R u65 Z421 65)⟩,⟨Z1166,Z4690,Z1166,Z1166⟩,⟨(R Z1950 u40 40),(R (R Z5601 u32 32) u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2721 53),Z6422,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z609,Z3789,Z7593,Z609⟩,⟨(R Z1339 u122 122),(R Z4886 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2189,(R Z5707 u102 102),Z2189,Z2189⟩,⟨(R u57 Z2918 57),Z6726,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 Z3173 64),Z6927,(R u65 Z33 65)⟩,⟨Z890,Z4226,Z890,Z890⟩,⟨Z1517,Z5297,Z1517,Z1517⟩,⟨Z2360,Z6009,Z2360,Z2360⟩⟩,⟨⟨Z249,Z3456,Z7173,Z249⟩,⟨Z1070,(R (R Z4462 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1789,Z5487,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6254,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z465,Z3644,Z7430,Z465⟩,⟨Z1209,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1209,Z1209⟩,⟨(R u104 Z2061 104),(R (R Z5619 u32 32) u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2741 117),Z6494,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z658,Z3854,Z7703,Z658⟩,⟨Z1374,Z5101,Z1374,Z1374⟩,⟨(R u111 Z2228 111),Z5753,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2943 121),Z6755,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 Z3265 64),Z7005,(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,Z4302,Z940,Z940⟩,⟨Z1568,(R (R Z5346 u32 32) u96 96),Z1568,Z1568⟩,⟨(R (R Z2398 u78 78) u102 102),Z6070,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩⟩,⟨⟨Z310,Z3503,Z7260,Z310⟩,⟨Z1113,(R Z4510 u102 102),Z1113,Z1113⟩,⟨(R u4 Z1833 4),(R (R Z5516 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,Z6314,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z526 79),Z3710,Z7459,(R u79 Z526 79)⟩,⟨(R u121 Z1268 121),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),(R (R Z5638 u32 32) u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2763 53),Z6544,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z677,Z3883,Z677,Z677⟩,⟨Z1398,(R Z5130 u102 102),Z1398,Z1398⟩,⟨Z2266,Z5787,Z2266,Z2266⟩,⟨(R u57 Z3002 57),Z6784,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3341,Z7064,(R u68 Z162 68)⟩,⟨(R u4 Z978 4),Z4396,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1663 1),Z5396,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2441 111),Z6126,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3563,Z7334,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1135,Z4622,Z1135,Z1135⟩,⟨(R u53 Z1885 53),Z5574,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2690,Z6372,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z564 4),Z3738,Z7512,(R u4 Z564 4)⟩,⟨Z1311,(R Z4859 u78 78),Z1311,Z1311⟩,⟨Z2161,(R Z5667 u102 102),Z2161,Z2161⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6616,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R Z1443 u96 96),Z5215,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2290,Z5827,Z2290,Z2290⟩,⟨(R u121 Z3040 121),Z6825,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3105,Z6892,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4142 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1495,Z5261,Z1495,Z1495⟩,⟨Z2348,Z5970,Z2348,Z2348⟩⟩,⟨⟨(R u65 Z208 65),Z3417,Z7123,(R u65 Z208 65)⟩,⟨(R u53 Z1032 53),(R (R Z4441 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1752,(R Z5446 u102 102),Z1752,Z1752⟩,⟨(R u104 Z2491 104),Z6202,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u65 Z428 65),Z3595,Z7403,(R u65 Z428 65)⟩,⟨Z1177,Z4708,Z1177,Z1177⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z5606 u32 32) u96 96),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u53 Z2725 53),Z6442,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z638 79),Z3801,Z7638,(R u79 Z638 79)⟩,⟨Z1346,(R Z4892 u78 78),Z1346,Z1346⟩,⟨(R Z2212 u47 47),Z5716,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2926 57),Z6734,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3205 u122 122) u128 128),Z6935,(R u4 (R u1 Z38 1) 4)⟩,⟨Z903,Z4252,Z903,Z903⟩,⟨Z1531,Z5320,Z1531,Z1531⟩,⟨Z2364,Z6022,Z2364,Z2364⟩⟩,⟨⟨Z257,Z3471,Z7188,Z257⟩,⟨Z1093,(R (R Z4467 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1802,Z5494,Z1802,Z1802⟩,⟨Z2582,Z6274,Z2582,Z2582⟩⟩,⟨⟨Z482,Z3671,Z7440,Z482⟩,⟨(R u120 Z1218 120),(R Z4796 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 (R u104 Z2066 104) 120),(R (R Z5624 u32 32) u96 96),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u117 Z2745 117),Z6513,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z662,Z3866,Z7743,Z662⟩,⟨Z1381,Z5114,Z1381,Z1381⟩,⟨Z2239,Z5759,Z2239,Z2239⟩,⟨(R u57 Z2948 57),Z6766,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u64 (R (R Z3286 u32 32) u56 56) 64),Z7042,(R u4 Z147 4)⟩,⟨Z952,(R (R Z4320 u32 32) u96 96),Z952,Z952⟩,⟨Z1590,(R (R Z5351 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u111 Z2429 111),Z6086,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u79 Z327 79),Z3531,Z7295,(R u79 Z327 79)⟩,⟨Z1119,Z4564,Z1119,Z1119⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5521 u102 102),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2648,Z6322,Z2648,Z2648⟩⟩,⟨⟨Z535,Z3716,Z7472,Z535⟩,⟨(R u121 Z1276 121),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),(R (R Z5644 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2784 117),Z6554,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z3887,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1418,Z5154,Z1418,Z1418⟩,⟨Z2271,Z5795,Z2271,Z2271⟩,⟨(R u57 Z3012 57),Z6789,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3355,Z7072,(R u68 Z166 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4421 u32 32) u96 96) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1694 65),Z5407,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6140,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩⟩,⟨⟨(R u68 Z377 68),Z3569,Z7344,(R u68 Z377 68)⟩,⟨Z1143,Z4642,Z1143,Z1143⟩,⟨(R u117 Z1914 117),(R (R (R Z5588 u32 32) u96 96) u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2694,Z6386,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z580 68),Z3758,Z7527,(R u68 Z580 68)⟩,⟨Z1316,(R Z4863 u78 78),Z1316,Z1316⟩,⟨Z2166,(R Z5673 u102 102),Z2166,Z2166⟩,⟨(R u117 Z2845 117),Z6640,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4013 u78 78),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1447,Z5224,Z1447,Z1447⟩,⟨Z2294,Z5841,Z2294,Z2294⟩,⟨Z3062,Z6835,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 (R u53 Z3123 53) 57),Z6902,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4186,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1499,Z5278,Z1499,Z1499⟩,⟨Z2352,Z5982,Z2352,Z2352⟩⟩,⟨⟨(R u65 Z218 65),Z3425,Z7129,(R u65 Z218 65)⟩,⟨(R u117 Z1056 117),(R (R Z4446 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1763 u102 102),Z5463,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2507,Z6220,Z2507,Z2507⟩⟩,⟨⟨Z440,Z3613,Z7412,Z440⟩,⟨Z1181,(R (R Z4756 u78 78) u102 102),Z1181,Z1181⟩,⟨(R u104 Z2007 104),(R (R Z5610 u32 32) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2731 53),Z6462,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z644,Z3809,Z7648,Z644⟩,⟨Z1358,(R Z4903 u78 78),Z1358,Z1358⟩,⟨Z2217,Z5725,Z2217,Z2217⟩,⟨(R u121 Z2935 121),Z6738,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3211,Z6950,(R u68 (R u65 Z64 65) 68)⟩,⟨Z913,(R (R Z4264 u32 32) u96 96),Z913,Z913⟩,⟨(R (R Z1547 u78 78) u96 96),Z5337,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2368,Z6042,Z2368,Z2368⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3488,Z7193,(R (R Z280 u78 78) u102 102)⟩,⟨Z1101,(R Z4482 u102 102),Z1101,Z1101⟩,⟨Z1814,Z5501,Z1814,Z1814⟩,⟨(R Z2607 u122 122),Z6294,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z491 u78 78),Z3677,Z7446,(R Z491 u78 78)⟩,⟨Z1235,(R Z4812 u78 78),Z1235,Z1235⟩,⟨Z2083,(R (R Z5629 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u117 Z2751 117),Z6518,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z666,Z3875,Z7764,Z666⟩,⟨Z1389,(R (R Z5118 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2247,Z5767,Z2247,Z2247⟩,⟨(R u57 Z2952 57),Z6770,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3323,Z7053,(R u4 Z154 4)⟩,⟨Z964,Z4366,Z964,Z964⟩,⟨Z1594,Z5375,Z1594,Z1594⟩,⟨(R u111 Z2433 111),Z6106,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R u4 Z339 4),Z3540,Z7302,(R u4 Z339 4)⟩,⟨Z1123,Z4582,Z1123,Z1123⟩,⟨(R u68 Z1859 68),Z5539,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z6336,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z548 4),Z3722,Z7489,(R u4 Z548 4)⟩,⟨Z1282,(R (R Z4842 u78 78) u102 102),Z1282,Z1282⟩,⟨Z2136,(R (R Z5651 u32 32) u96 96),Z2136,Z2136⟩,⟨(R u53 Z2817 53),Z6570,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z3922 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1423,Z5170,Z1423,Z1423⟩,⟨Z2276,Z5801,Z2276,Z2276⟩,⟨(R u121 Z3026 121),Z6798,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3373,Z7077,(R u68 Z170 68)⟩,⟨(R u68 Z999 68),(R (R Z4426 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1706,Z5424,Z1706,Z1706⟩,⟨Z2454,Z6154,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z389 1),Z3577,Z7357,(R u1 Z389 1)⟩,⟨Z1156,Z4654,Z1156,Z1156⟩,⟨Z1931,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1931,Z1931⟩,⟨Z2701,Z6404,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z587 68),Z3776,Z7574,(R u68 Z587 68)⟩,⟨Z1322,(R Z4868 u78 78),Z1322,Z1322⟩,⟨Z2175,(R Z5684 u102 102),Z2175,Z2175⟩,⟨(R u120 Z2892 120),Z6682,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z773,(R Z4026 u78 78),Z773,Z773⟩,⟨Z1469,(R (R Z5236 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2318 u47 47),Z5852,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3072,Z6843,Z3072,Z3072⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40739 ok40739)
