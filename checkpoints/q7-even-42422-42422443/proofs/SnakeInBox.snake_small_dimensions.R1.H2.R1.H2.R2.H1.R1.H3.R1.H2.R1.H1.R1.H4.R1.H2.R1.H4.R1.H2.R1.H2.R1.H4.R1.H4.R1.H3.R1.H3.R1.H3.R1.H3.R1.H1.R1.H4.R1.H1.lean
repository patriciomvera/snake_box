import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s32426 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3227927) (lf 7969840197942238478356) (lf 155659)) (node (lf 2751782949) (lf 837769595174993974) (lf 2751782949) (lf 2751782949)) (node (lf 13758963909) (lf 136353133035596) (lf 13758963909) (lf 13758963909)) (node (lf 53332555800609) (lf 963872582355566650) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11476770955) (lf 3195205) (lf 8117450182627737239578) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1144037459580928096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 819749695819005996) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 139646433362004) (lf 1958125) (lf 1958125))) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 1008906378532012060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 918829987132964910) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1126035163149123762) (lf 1044938474623098940) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 33537051025429) (lf 14362402902) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 11543412780) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029609626) (lf 9298167918430513791028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056411) (lf 7305586271203111387150) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597603) (lf 3227941) (lf 8117261029244364079126) (lf 1597603)) (node (lf 12416589993) (lf 1144014369836744758) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489772093574) (lf 917588) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811043) (lf 927853680941187148) (lf 811043) (lf 811043))) (node (node (lf 918828891447050372) (lf 3375445) (lf 8191201133424225517600) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 13690830876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 7896125292435443646508) (lf 13893165199) (lf 13893165199)) (node (lf 7315497005) (lf 9371981937213971415130) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782161559) (lf 3506557) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 981896874993221660) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 1035923579323858990) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 16912539772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913260) (lf 119858445107246) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555767837) (lf 9371783759039157452854) (lf 53332555767837) (lf 53332555767837)) (node (lf 140204310257855) (lf 6124994653782087483412) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1368199) (lf 3440943) (lf 7969849206241004863510) (lf 1368199)) (node (lf 6862972516324592599178) (lf 981896874993221637) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1777865) (lf 139652607492186) (lf 1777865) (lf 1777865)) (node (lf 108203214782563297027211302) (lf 981896876469731404) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731789) (lf 3359067) (lf 7010609516003201613862) (lf 2214731789)) (node (lf 3959857203) (lf 94563637493788) (lf 3959857203) (lf 3959857203)) (node (lf 113263389507728) (lf 8486484153190006341676) (lf 113263389507728) (lf 113263389507728)) (node (lf 8523735087) (lf 846754801915494414) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972959257) (lf 102263507337244) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289750265880) (lf 138546787287068) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048106303450790821912) (lf 819754095744565300) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16577781975) (lf 8191048000041778364428) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476983971) (lf 94565516541957) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196298414) (lf 12080513076) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1826911) (lf 8265123229802647207990) (lf 1826911) (lf 1826911)) (node (lf 8121098337) (lf 8191048004439824875540) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1253509) (lf 3211577) (lf 6936723453919357091866) (lf 1253509)) (node (lf 103915728511117) (lf 138547391594580) (lf 103915728511117) (lf 103915728511117)) (node (lf 59929625468941) (lf 6641611587432091074604) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712016103) (lf 981902372551442516) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 3260777) (lf 8560145035292481929272) (lf 1812127763)) (node (lf 64325524332597) (lf 819754091852234780) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133264076821) (lf 810743596075876398) (lf 51133264076821) (lf 51133264076821)) (node (lf 974947) (lf 1130524463487221792) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 11678048302) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178115550791936065562) (lf 1135030259721961500) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189259) (lf 8265069185507607035956) (lf 52233044189259) (lf 52233044189259)) (node (lf 136905641238745) (lf 7010591487311040937996) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 30239724216359) (lf 95665028186117) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 112162668904506) (lf 1597507) (lf 1597507)) (node (lf 140202833862871) (lf 8043699252721969889338) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293449) (lf 8117306064141126238228) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 8117423157731438084116) (lf 1138821)) (node (lf 3288670245) (lf 100061195714565) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 117661569302606) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321437) (lf 9298140900131284402234) (lf 15101321437) (lf 15101321437))) (node (node (lf 13624270987) (lf 3162439) (lf 8117540254620284813338) (lf 13624270987)) (node (lf 97318524510351) (lf 138546787516421) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 8486322023603420708908) (lf 1695823) (lf 1695823)) (node (lf 2056431) (lf 9298140915524447191126) (lf 2056431) (lf 2056431))) (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 1144014369366392860) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110882003) (lf 918829989012013102) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131061) (lf 6493893502061884063756) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569883) (lf 15033491552) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 126455380754476) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817045) (lf 1135006070466281524) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389500989) (lf 6936669404126758780942) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 303109) (lf 3211559) (lf 7010501420816051503126) (lf 303109)) (node (lf 3154485291) (lf 102260219002885) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 119861129461846) (lf 5973286983) (lf 5973286983)) (node (lf 16443580581) (lf 1008918473160163404) (lf 16443580581) (lf 16443580581))) (node (node (lf 9961593089371192508422) (lf 3490133) (lf 8560280130087163756576) (lf 9961593089371192508422)) (node (lf 62125695688749) (lf 14630469660) (lf 62125695688749) (lf 62125695688749)) (node (lf 131406606491847) (lf 963864884029325356) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484301) (lf 1035951067114553440) (lf 16980484301) (lf 16980484301))) (node (node (lf 7896026202252887867526) (lf 3408255) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 981897974504865820) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1144009971320356910) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 8559955859918876213260) (lf 8523800663) (lf 8523800663))) (node (node (lf 1297054836503805968) (lf 783720902088310828) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 69823216705583) (lf 136351119769646) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718556749) (lf 8265060179407863906358) (lf 68725718556749) (lf 68725718556749)) (node (lf 1148555360443547838) (lf 7305586274501646270484) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 335877) (lf 3309873) (lf 8191345243114743496726) (lf 335877)) (node (lf 90671650296583557193433100) (lf 1117004865827602437) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107537483) (lf 138553498501216) (lf 6107537483) (lf 6107537483)) (node (lf 131407143297191) (lf 8486511192379956658252) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715087) (lf 3490139) (lf 8560145025396877279270) (lf 10805715087)) (node (lf 12550840499) (lf 1035922479140667420) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 8486511174787770613804) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 792714904921833492) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 119852807454725) (lf 12416393367) (lf 12416393367)) (node (lf 12416639145) (lf 1035945568885194780) (lf 12416639145) (lf 12416639145)) (node (lf 123709622509721) (lf 7600896326860307644468) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147481) (lf 6789122472035066576908) (lf 8121147481) (lf 8121147481))) (node (node (lf 29140078338083) (lf 1135001672419213317) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819308721) (lf 102266795671606) (lf 12819308721) (lf 12819308721)) (node (lf 53332690001999) (lf 8486511180285328752694) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227907) (lf 6789122476433113088020) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384593) (lf 3326265) (lf 6936768489915630878746) (lf 1384593)) (node (lf 6936768500368374268044) (lf 117656804786262) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 9297942734051098345516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712016041) (lf 1144031961552699476) (lf 16712016041) (lf 16712016041))) (node (node (lf 12013707411) (lf 3391851) (lf 8560145037491505184828) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 963869282075574300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 9297969756748374245422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 846773493613166640) (lf 811059) (lf 811059))) (node (node (lf 120409073868947) (lf 12214255621) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 1144040757645852700) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 98963563380788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933528) (lf 7969849200743446724620) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88859811084653856798556166) (lf 1135002772535476270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161584323) (lf 119859250413626) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 927843783457488954) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244301) (lf 7305658332095684329492) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 8117459186528457113620) (lf 1138823)) (node (lf 7046897705) (lf 1008906381015384118) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768159698950) (lf 13825343566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321377) (lf 9298167921729048674362) (lf 15101321377) (lf 15101321377))) (node (node (lf 42334217805837) (lf 3375437) (lf 7231862355198526914592) (lf 42334217805837)) (node (lf 131404458762415) (lf 1144050653720461432) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920488879339946054) (lf 7600896322462261133356) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1663147) (lf 9371954913417183887446) (lf 1663147) (lf 1663147))) (node (node (lf 98966046916740) (lf 3506553) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638307581975) (lf 963872580610506780) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 927837188266770478) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980582645) (lf 5903624713299868942348) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477261) (lf 1089648) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980091067) (lf 139649520484396) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294605) (lf 7527109351664846848054) (lf 51133398294605) (lf 51133398294605)) (node (lf 1139548161054703836) (lf 8560009904213916385294) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1351813) (lf 3326247) (lf 8191102048734865047574) (lf 1351813)) (node (lf 11745468587) (lf 1008908577555300357) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 136353804124246) (lf 7047159881) (lf 7047159881)) (node (lf 134156258181284) (lf 1144026463994544204) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 927820697673220230) (lf 3424599) (lf 7010609514903689986084) (lf 927820697673220230)) (node (lf 97318524526737) (lf 16643981340) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101190349) (lf 94565516869676) (lf 15101190349) (lf 15101190349)) (node (lf 7584211047) (lf 1135030259722092640) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910037) (lf 3539327) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 1117005965339246620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 6863008549512073887796) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 5903651734897633214476) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100813465) (lf 837764092583575557) (lf 15100813465) (lf 15100813465)) (node (lf 12819325103) (lf 102266661453876) (lf 12819325103) (lf 12819325103)) (node (lf 123709890977997) (lf 963870381587464246) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523849841) (lf 5903651739295679725588) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 598041) (lf 3506485) (lf 6936696432321592819738) (lf 598041)) (node (lf 90673421238059478307602444) (lf 113258624057422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698520779) (lf 138553901154406) (lf 14698520779) (lf 14698520779)) (node (lf 1108013067185733798) (lf 1035940071998275660) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 11879456909) (lf 3514795) (lf 8117414165925346115632) (lf 11879456909)) (node (lf 12282388643) (lf 810743593928343580) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 9298194935630231552044) (lf 14698602707) (lf 14698602707)) (node (lf 7584210993) (lf 1130507970007253012) (lf 7584210993) (lf 7584210993))) (node (node (lf 14563877013) (lf 126452897726492) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 1144031961552699420) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930329) (lf 837768494254080052) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121032793) (lf 8117288045344570212364) (lf 8121032793) (lf 8121032793))) (node (node (lf 10773132748219717271556) (lf 819750798618968110) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12685090977) (lf 117659958689846) (lf 12685090977) (lf 12685090977)) (node (lf 69825364451415) (lf 1035927977370370102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3482023) (lf 7305631310497920057364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646761) (lf 3473723) (lf 7010591495007622332442) (lf 1646761)) (node (lf 8707709974640019669132) (lf 119855693824090) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 7896017206044386557996) (lf 13758980237) (lf 13758980237)) (node (lf 893003) (lf 1135026961187029076) (lf 893003) (lf 893003))) (node (node (lf 14161207443) (lf 3539307) (lf 8117459208518689669180) (lf 14161207443)) (node (lf 103916265447573) (lf 98963563118620) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726246480931749908) (lf 7527109347266800336942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007251) (lf 855787289937690684) (lf 2007251) (lf 2007251))) (node (node (lf 119859250946194) (lf 12483338298) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227824150619963546) (lf 1144050653250650140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350227) (lf 963869283820683316) (lf 122610379350227) (lf 122610379350227)) (node (lf 1121531562716496056) (lf 8117459182130410602508) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 100617059360931) (lf 927840484519739397) (lf 100617059360931) (lf 100617059360931)) (node (lf 945866985711370435) (lf 136351925076026) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1144037465621479630) (lf 963872580610719802) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244303) (lf 8117360107336654782484) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335435) (lf 3277089) (lf 8560289130689348747284) (lf 1335435)) (node (lf 15637749927) (lf 100064484524086) (lf 15637749927) (lf 15637749927)) (node (lf 127008023109831) (lf 14362001492) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101272225) (lf 9298276008120105762874) (lf 15101272225) (lf 15101272225))) (node (node (lf 81000834017453136398098436) (lf 3408207) (lf 8117360113933724549152) (lf 81000834017453136398098436)) (node (lf 7010555477762724118670) (lf 11677319196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966972619) (lf 837764096207568940) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 9372062999808240975958) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256777027746147745798) (lf 3391869) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107957911) (lf 1116994970222805020) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 95665028497454) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 6789068428839538032652) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237020685) (lf 16644087928) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685058221) (lf 112161863598126) (lf 12685058221) (lf 12685058221)) (node (lf 51133398229021) (lf 8264979114614571089974) (lf 51133398229021) (lf 51133398229021)) (node (lf 9335178535360133824700) (lf 8117360104038119899150) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 319495) (lf 3457325) (lf 7305757412386998288406) (lf 319495)) (node (lf 12550791339) (lf 1135009369605242938) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 126458467762266) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 963882477960216652) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3211609) (lf 8191147093527231856678) (lf 1187857)) (node (lf 11879686289) (lf 810742494416699420) (lf 11879686289) (lf 11879686289)) (node (lf 15101173961) (lf 8265105209906579554348) (lf 15101173961) (lf 15101173961)) (node (lf 8523735143) (lf 1144052852273938544) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797333) (lf 1105948) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 123151745450012) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 7896026217641687826484) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 6936669403027247153164) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422904355) (lf 981879282806915077) (lf 3422904355) (lf 3422904355)) (node (lf 17114325167) (lf 117659824472116) (lf 17114325167) (lf 17114325167)) (node (lf 123160135155916) (lf 8265105215404137693238) (lf 123160135155916) (lf 123160135155916)) (node (lf 8523751521) (lf 6936669407425293664276) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1253511) (lf 3424567) (lf 8191075029336124031002) (lf 1253511)) (node (lf 103915460059277) (lf 123151745449989) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 17046683760) (lf 14698504387) (lf 14698504387)) (node (lf 13282160193960348811304) (lf 8265105228598277226574) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1450129) (lf 3506535) (lf 8117414170323392626744) (lf 1450129)) (node (lf 6863008549520194945170) (lf 981880382318559260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 9298276000423524368428) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 1130525562327777302) (lf 974965) (lf 974965))) (node (node (lf 7969822190145161576596) (lf 11543085061) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 1117012562409111580) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 7896125296833490157620) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 113643491687329514818043960) (lf 7010510422517748121612) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12148088997) (lf 95663149137925) (lf 12148088997) (lf 12148088997)) (node (lf 104466222612640) (lf 12214730806) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025195735) (lf 9372080996614564446262) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178761) (lf 8560009907512451268628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1812045835) (lf 3309887) (lf 7969840201240773361690) (lf 1812045835)) (node (lf 34637904994343) (lf 123152819290117) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758931085) (lf 810742498443296812) (lf 13758931085) (lf 13758931085)) (node (lf 811083) (lf 1144037459110920276) (lf 811083) (lf 811083))) (node (node (lf 1220629) (lf 3457393) (lf 8560262131081817030716) (lf 1220629)) (node (lf 6936804533563976614036) (lf 927841584031383580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775720983) (lf 837765195719196718) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 891816086956720188) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 688133) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064504365) (lf 100067101294636) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245066907) (lf 9298140896832749518900) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007707) (lf 6124985643284297842702) (lf 1007707) (lf 1007707))) (node (node (lf 8486322021408760414342) (lf 98964972896308) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953868501719538221060) (lf 13690896460) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6510338137) (lf 1116994970223018042) (lf 6510338137) (lf 6510338137)) (node (lf 3293461) (lf 7969822183543728963604) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286731) (lf 3277079) (lf 8117414150532183326740) (lf 286731)) (node (lf 3288670247) (lf 918834388467810358) (lf 3288670247) (lf 3288670247)) (node (lf 918844288368394372) (lf 138552156323916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510321697) (lf 9371909862027747311674) (lf 6510321697) (lf 6510321697))) (node (node (lf 13624254603) (lf 3260741) (lf 8191237158922709663770) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 1144037459715145824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 7896026213243641315372) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 1135043453861691476) (lf 2056429) (lf 2056429))) (node (node (lf 83418980732527781374738436) (lf 3424627) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 1035927976698888220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 7896125293534955274286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 990910671921840216) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069845) (lf 14630469637) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860061) (lf 117659287601196) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224362949183415074970) (lf 9371954894725486215220) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056379) (lf 8191029986742780477454) (lf 2056379) (lf 2056379)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 6789122477532624715798) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 918836583665713157) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489704943750) (lf 16643981396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906709701) (lf 9371873843126332932172) (lf 15906709701) (lf 15906709701))) (node (node (lf 918828891648401540) (lf 3391829) (lf 8117459193125526880288) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 13825064988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845519) (lf 9298077842039919706156) (lf 16040845519) (lf 16040845519)) (node (lf 2072813) (lf 1135026961187209306) (lf 2072813) (lf 2072813))) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 112157702848540) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 9298194936729743179822) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663780156267462668) (lf 17046683653) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 123156980039726) (lf 1564735) (lf 1564735)) (node (lf 68725987057741) (lf 7600977392753112088630) (lf 68725987057741) (lf 68725987057741)) (node (lf 140203773386943) (lf 6789077440436839301140) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1630343) (lf 3457327) (lf 8117423158830949711894) (lf 1630343)) (node (lf 1417261) (lf 1008918473160097797) (lf 1417261) (lf 1417261)) (node (lf 1908937) (lf 126458870415456) (lf 1908937) (lf 1908937)) (node (lf 131407277777095) (lf 9150566957436944203852) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473613) (lf 3391835) (lf 8117414160427787976742) (lf 3288473613)) (node (lf 3557187619) (lf 963864884028997660) (lf 3557187619) (lf 3557187619)) (node (lf 123159128408208) (lf 981879284283686956) (lf 123159128408208) (lf 123159128408208)) (node (lf 7449731119) (lf 675621314609987604) (lf 7449731119) (lf 7449731119))) (node (node (lf 5973155865) (lf 102263641554972) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 139646433132572) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 9297978767246163886132) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781943) (lf 8559982881516640485388) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013854883) (lf 94566926385196) (lf 12013854883) (lf 12013854883)) (node (lf 12819341497) (lf 136351522422836) (lf 12819341497) (lf 12819341497)) (node (lf 53332690034775) (lf 8486484158687564480566) (lf 53332690034775) (lf 53332690034775)) (node (lf 1729451534465302624) (lf 8559982885914686996500) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1384581) (lf 3227961) (lf 7010510430214329516058) (lf 1384581)) (node (lf 130304007577741) (lf 139646433132549) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285601153092) (lf 783720898799976492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835915977) (lf 1008923970718318676) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570224147) (lf 3309929) (lf 8191345261806441168952) (lf 5570224147)) (node (lf 31339638464533) (lf 837768490630152220) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 8043591159733843034158) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 846766896543399972) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 12080021509) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 1144037459110920220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52233044189211) (lf 963869282075836468) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905641238713) (lf 8117396131735627300876) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 30239724199971) (lf 95666438012974) (lf 30239724199971) (lf 30239724199971)) (node (lf 4765294659) (lf 113262180548666) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 8265060181606887161914) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326217) (lf 6494001592850987663380) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 8191210134026410508308) (lf 1204357)) (node (lf 3825541157) (lf 100064484294710) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 119860592590926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212065) (lf 9371927876426256826426) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11476885643) (lf 3211591) (lf 8191327230915257237530) (lf 11476885643)) (node (lf 105015240155303) (lf 139646433361925) (lf 105015240155303) (lf 105015240155303)) (node (lf 43435743043599) (lf 819749697698054188) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958091) (lf 9371927891819419615318) (lf 1958091) (lf 1958091))) (node (node (lf 810731505810817156) (lf 3252619) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 918836583665713180) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 9371864819434403758126) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 6936615359831718608908) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888187405) (lf 15435874309) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570745373) (lf 11543642156) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555817037) (lf 1144013269855240244) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852565098911132447113276) (lf 7010456380421731205134) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 565253) (lf 3227943) (lf 6936723451720333836310) (lf 565253)) (node (lf 3959791659) (lf 102263507550266) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 123159664394326) (lf 7047028807) (lf 7047028807)) (node (lf 15637979301) (lf 1035940071327039564) (lf 15637979301) (lf 15637979301))) (node (node (lf 113811198713999) (lf 3539285) (lf 8560289137286418513952) (lf 113811198713999)) (node (lf 62125695672361) (lf 15033171996) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609439662223) (lf 981879282807242796) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484269) (lf 9298194964217533874272) (lf 16980484269) (lf 16980484269))) (node (node (lf 963870386017198214) (lf 3441023) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135801968320663) (lf 1008919572671741980) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 9298276001523035996206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800631) (lf 5903633720499123699724) (lf 8523800631) (lf 8523800631))) (node (node (lf 10625756950164750401552) (lf 810742494416699397) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216672815) (lf 138550143057966) (lf 69823216672815) (lf 69823216672815)) (node (lf 51132995575837) (lf 9371864823832450269238) (lf 51132995575837) (lf 51132995575837)) (node (lf 1148555359906676926) (lf 7969669061156398088212) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 335889) (lf 3375413) (lf 6125039693076896153626) (lf 335889)) (node (lf 90673421238059478307651620) (lf 1144026464464650316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 139653010145376) (lf 6107553867) (lf 6107553867)) (node (lf 135805189808295) (lf 1008918474234003532) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456911) (lf 3539291) (lf 8191327237512327004198) (lf 11879456911)) (node (lf 12148170915) (lf 94565516541980) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 1008900882047959084) (lf 5839167571) (lf 5839167571)) (node (lf 17114718415) (lf 828743701940862996) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563877015) (lf 119855693643804) (lf 14563877015) (lf 14563877015)) (node (lf 12416639129) (lf 117655261069340) (lf 12416639129) (lf 12416639129)) (node (lf 136903762043081) (lf 7896044232040197341236) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147449) (lf 6936696424625011425292) (lf 8121147449) (lf 8121147449))) (node (node (lf 29140078370853) (lf 1144008872278605868) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819308705) (lf 112162400469046) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701911) (lf 1008906379606097974) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260675) (lf 6936696429023057936404) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646737) (lf 3359035) (lf 7010555466210603302938) (lf 1646737)) (node (lf 8707709976289488486564) (lf 1117010363385823237) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601103884) (lf 6715425585324827770924) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1117020816129196200) (lf 1008926169741606996) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14161191059) (lf 3441003) (lf 7969876248729490063420) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 981883680853491740) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762089264516544363790356) (lf 9371756733043346669614) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 679987) (lf 855780692867924016) (lf 679987) (lf 679987))) (node (node (lf 120409073868939) (lf 12214902838) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 138546787516444) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357895706) (lf 1144013269855010868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521933496) (lf 8117423153333391573004) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811120682653817520134) (lf 1144009971790233646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624729795) (lf 123157785346106) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 8043708259921224646714) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260685) (lf 8117315071340380995604) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 8191327227616722354196) (lf 1204359)) (node (lf 11342766245) (lf 1035927978779656246) (lf 11342766245) (lf 11342766245)) (node (lf 127007486189767) (lf 136353267253326) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101305049) (lf 9371954898024021098554) (lf 15101305049) (lf 15101305049))) (node (node (lf 80999653353768227677749252) (lf 3440973) (lf 6494001599448057430048) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 1144052852273938437) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879339945998) (lf 837764094328520748) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1126030764565676202) (lf 1035945569556414550) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 98966248267908) (lf 3187075) (lf 98966248267908) (lf 98966248267908)) (node (lf 93696104730989123407855654) (lf 981886979388424220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 963865983540953134) (lf 135804250415303) (lf 135804250415303)) (node (lf 2040053) (lf 6051198665889813790732) (lf 2040053) (lf 2040053))) (node (node (lf 51129505521677) (lf 917511) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399665325) (lf 98967723868206) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605909) (lf 7600896327959819272246) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054703804) (lf 6494001589552452780046) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1613957) (lf 3375405) (lf 6936804516513626652694) (lf 1613957)) (node (lf 11611234467) (lf 102262098051077) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 138552827412566) (lf 13490512069) (lf 13490512069)) (node (lf 129757942939812) (lf 8043744298613848326220) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 7600842263877932630150) (lf 3473751) (lf 8117414159328276348964) (lf 7600842263877932630150)) (node (lf 11879702697) (lf 16912449564) (lf 11879702697) (lf 11879702697)) (node (lf 13893214353) (lf 1116987273641623596) (lf 13893214353) (lf 13893214353)) (node (lf 8523751535) (lf 1144037459111051360) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797335) (lf 3309953) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 1135020364117164060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 7527091336166825705524) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114800375) (lf 6125012663782550487052) (lf 17114800375) (lf 17114800375))) (node (node (lf 15100813457) (lf 837764097616855084) (lf 15100813457) (lf 15100813457)) (node (lf 17114325179) (lf 112162266251316) (lf 17114325179) (lf 17114325179)) (node (lf 139103322218715) (lf 981884780365381686) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849825) (lf 6125012668180596998164) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 598057) (lf 3522869) (lf 7010483408616565243930) (lf 598057)) (node (lf 97318390292645) (lf 113258758275150) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 139653412798566) (lf 13758980235) (lf 13758980235)) (node (lf 1108016365720617126) (lf 9371981929517390020684) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187981) (lf 3408231) (lf 8117423173124600873008) (lf 1187981)) (node (lf 12282388627) (lf 819750793317302300) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 9371981911925203976236) (lf 14430134467) (lf 14430134467)) (node (lf 7584194609) (lf 999880487781253140) (lf 7584194609) (lf 7584194609))) (node (node (lf 12416458905) (lf 7516422149) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 1008926169741606940) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570696) (lf 9297996781644673400884) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121032761) (lf 8191075021639542636556) (lf 8121032761) (lf 8121032761))) (node (node (lf 11611185315) (lf 837765192095219717) (lf 11611185315) (lf 11611185315)) (node (lf 12685025441) (lf 119858981978166) (lf 12685025441) (lf 12685025441)) (node (lf 69825364451407) (lf 1135007169977909302) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 7969714097152671875092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767374980) (lf 3506491) (lf 8117396139432208695322) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1117012562409111557) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 8043591158634331406380) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 1144034160575987796) (lf 892971) (lf 892971))) (node (node (lf 12013756563) (lf 3285391) (lf 8191246184813662093372) (lf 12013756563)) (node (lf 101716973625493) (lf 1144013269854748700) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 7600896323561772761134) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007219) (lf 855787291548303420) (lf 2007219) (lf 2007219))) (node (node (lf 119859250946186) (lf 12483354682) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224218816401005428890) (lf 1144052852273938460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350219) (lf 8265123228703135580212) (lf 122610379350219) (lf 122610379350219)) (node (lf 1121530463204868280) (lf 8191345237617185357836) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 127005875364007) (lf 98961684070405) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446862) (lf 981886979388637242) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293455) (lf 8191147083631627206676) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597579) (lf 3293473) (lf 5903651740395191353366) (lf 1597579)) (node (lf 11879653541) (lf 1116992772072472630) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 14630469716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714764448) (lf 9372062984415078187066) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 774698310208405636) (lf 3440975) (lf 7969822190140798730272) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 12080021532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893197967) (lf 9150422824656682041388) (lf 13893197967) (lf 13893197967)) (node (lf 7584194605) (lf 8486511200076538052698) (lf 7584194605) (lf 7584194605))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 1135009369000722460) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 963865985285799982) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007221) (lf 6936642381429482881036) (lf 2007221) (lf 2007221))) (node (node (lf 51131384569877) (lf 16644104312) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091061) (lf 113261375242286) (lf 16980091061) (lf 16980091061)) (node (lf 68725718605853) (lf 837769593765707830) (lf 68725718605853) (lf 68725718605853)) (node (lf 2089087) (lf 8117414147233648443406) (lf 2089087) (lf 2089087)))) (node (node (node (lf 581639) (lf 3506477) (lf 7969840199041750106134) (lf 581639)) (node (lf 11745452171) (lf 1144016568389681157) (lf 11745452171) (lf 11745452171)) (node (lf 1646789) (lf 14630649946) (lf 1646789) (lf 1646789)) (node (lf 57731273252903) (lf 9371909871923351961676) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140973581) (lf 3227993) (lf 6936804525309719674918) (lf 1140973581)) (node (lf 797232803100295312) (lf 819749693805658140) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101173905) (lf 8486466138791496826924) (lf 15101173905) (lf 15101173905)) (node (lf 7449927759) (lf 9372081032898448162936) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410069) (lf 94560953008133) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 126450682986524) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769429) (lf 8043600170231632674868) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783975) (lf 7010456379322219577356) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532131) (lf 981879285692973100) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 119858847760436) (lf 140200551866551) (lf 140200551866551)) (node (lf 138553499295962) (lf 8486466144289054965814) (lf 138553499295962) (lf 138553499295962)) (node (lf 8389599345) (lf 7010456383720266088468) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1384583) (lf 3473719) (lf 8560009910810986151962) (lf 1384583)) (node (lf 103915728511141) (lf 7516880901) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504331) (lf 138555109113976) (lf 14698504331) (lf 14698504331)) (node (lf 13282196222757367775272) (lf 9298122896727891165262) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1204243) (lf 3539303) (lf 8560136028093227171896) (lf 1204243)) (node (lf 1482805) (lf 1008901980485435420) (lf 1482805) (lf 1482805)) (node (lf 981902380672499858) (lf 9372080991117006307372) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958563) (lf 846761398985261082) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 11543830572) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 1135026961187029020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843141784) (lf 8043699249423435006004) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456473) (lf 6936768482219049484300) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12148121765) (lf 95666437783598) (lf 12148121765) (lf 12148121765)) (node (lf 104466222547104) (lf 136351656640566) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025195727) (lf 7600977394952135344186) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211529) (lf 7010501419716539875348) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1812062219) (lf 3350935) (lf 8117414153830718210074) (lf 1812062219)) (node (lf 26941189316623) (lf 123154228707424) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611405) (lf 9297969755648862617644) (lf 15906611405) (lf 15906611405)) (node (lf 811051) (lf 126451354222676) (lf 811051) (lf 811051))) (node (node (lf 46731190509587) (lf 3482023) (lf 8191345264005464424508) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 100061195714588) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 9150422825756193669166) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 972880880249536572) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 1089620) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504349) (lf 102266124582956) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610245001371) (lf 9371927873127721943092) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007675) (lf 6493920524759159963662) (lf 1007675) (lf 1007675))) (node (node (lf 8486322024707362447494) (lf 1116991671687872517) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 11953868503918561476612) (lf 123158993305676) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018337) (lf 1144016568389894202) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326229) (lf 8117396136133673811988) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286739) (lf 3293463) (lf 8191201126827155750932) (lf 286739)) (node (lf 3825541159) (lf 927841584031383557) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 139651667968076) (lf 1630279) (lf 1630279)) (node (lf 6510288929) (lf 981886980865081402) (lf 6510288929) (lf 6510288929))) (node (node (lf 10403045515) (lf 3293509) (lf 8117459189826991996954) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 126452763590758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 8043600165833586163756) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 1144050653250650196) (lf 1941707) (lf 1941707))) (node (node (lf 83418980840614172431630340) (lf 3473779) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 100063074762780) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 8265060175009817395246) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 5903597691702104670220) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025421) (lf 14630838362) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 119858310889516) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224371956382669815962) (lf 1035926877858742324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 5903651735997144842254) (lf 2072701) (lf 2072701)))) (node (node (node (lf 106501) (lf 3326245) (lf 7305631311597431685142) (lf 106501)) (node (lf 15637881001) (lf 918836587491065914) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 16912449620) (lf 1646665) (lf 1646665)) (node (lf 15906709669) (lf 963882476215369804) (lf 15906709669) (lf 15906709669))) (node (node (lf 1171471) (lf 3424597) (lf 8560181050895361425440) (lf 1171471)) (node (lf 1450033) (lf 688156) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 9371864818334892130348) (lf 14966972559) (lf 14966972559)) (node (lf 1941709) (lf 1144034160576168026) (lf 1941709) (lf 1941709))) (node (node (lf 819738705199775878) (lf 3359103) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841239) (lf 1135019264605519900) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 1116988373153480750) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 8117234002149041668108) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736230924) (lf 17046741118) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638576148527) (lf 126455514972206) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555702301) (lf 918834385179476022) (lf 53332555702301) (lf 53332555702301)) (node (lf 1148555360443678942) (lf 6936651393026784149524) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 204807) (lf 3522863) (lf 8560145016600784257046) (lf 204807)) (node (lf 26941055082509) (lf 1035940073407561804) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 15033303136) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777063) (lf 9298140910026889052236) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604689) (lf 3440987) (lf 7969849215037097885734) (lf 3288604689)) (node (lf 3959873587) (lf 981879282806915100) (lf 3959873587) (lf 3959873587)) (node (lf 123159128375440) (lf 9298140892434703007788) (lf 123159128375440) (lf 123159128375440)) (node (lf 17114718439) (lf 720657310883774484) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 112155286536197) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 981902372551442460) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 9371765743541136310324) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577650871) (lf 6125039685380314759180) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013887651) (lf 1116987274514333740) (lf 12013887651) (lf 12013887651)) (node (lf 12819341489) (lf 138550545711156) (lf 12819341489) (lf 12819341489)) (node (lf 53332690034767) (lf 981884781841825846) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162371) (lf 6125039689778361270292) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646725) (lf 3277113) (lf 8117315074638915878938) (lf 1646725)) (node (lf 130304812884133) (lf 139646903238740) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249052438445024641036) (lf 7895990184446622285868) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136904835915945) (lf 1035945568885194836) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10134659219) (lf 3342697) (lf 7969849227131725791292) (lf 10134659219)) (node (lf 33538661720085) (lf 918833285130780700) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327403610133) (lf 8264952088618760306734) (lf 64327403610133) (lf 64327403610133)) (node (lf 974899) (lf 792724802137096230) (lf 974899) (lf 974899))) (node (node (lf 50031738707979) (lf 12080685108) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559963) (lf 126451354222620) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 1008905279020630068) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905641107641) (lf 8117414146134136815628) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 56628540203047) (lf 1116988374025961518) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 12482936890) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 918836586081779770) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178765) (lf 6789149498030877360148) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 8560145015501272629268) (lf 1335429)) (node (lf 3825606697) (lf 963870384741597238) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 123159127523406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321433) (lf 8486511182484352008250) (lf 15101321433) (lf 15101321433))) (node (node (lf 13624369291) (lf 3293511) (lf 8191345245313766752282) (lf 13624369291)) (node (lf 97318524477583) (lf 139646903238768) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534031) (lf 9371765739143089799212) (lf 52232104534031) (lf 52232104534031)) (node (lf 1958059) (lf 8486511197877514797142) (lf 1958059) (lf 1958059))) (node (node (lf 83572884127876) (lf 3408249) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772698647) (lf 927843783054671900) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 927837186387722286) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 7010402336126691033100) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 15436144742) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107381) (lf 136350985551916) (lf 12685107381) (lf 12685107381)) (node (lf 68725987057755) (lf 9372062981116543303732) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 6493974567954688507918) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1155205) (lf 3260711) (lf 7010510428015306260502) (lf 1155205)) (node (lf 3020251147) (lf 963872583764852794) (lf 3020251147) (lf 3020251147)) (node (lf 5973286981) (lf 126458199326806) (lf 5973286981) (lf 5973286981)) (node (lf 16443285669) (lf 112157702914124) (lf 16443285669) (lf 16443285669))) (node (node (lf 113811198697611) (lf 3359063) (lf 7010510435711887654948) (lf 113811198697611)) (node (lf 11215841098488869093392) (lf 15435874332) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405532684431) (lf 1008900880974118956) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906480301) (lf 9371981940512506298464) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870385950048390) (lf 3473791) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 1035941170838618140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 9372062977818008420398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 7010438364923710062604) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297089471455625232) (lf 810742499852582956) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1432213954964668462) (lf 139649654702126) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 68725718556701) (lf 927841584434233398) (lf 68725718556701) (lf 68725718556701)) (node (lf 9408965512754617893054) (lf 8117243013746342936596) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 598033) (lf 3424565) (lf 6493974574551758274586) (lf 598033)) (node (lf 90673421238059478307651596) (lf 1144026464598868044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893214411) (lf 15435956326) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365787996358) (lf 9298167931624653324364) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1187983) (lf 3162463) (lf 8191345251910836518950) (lf 1187983)) (node (lf 12148170899) (lf 1116987273641295900) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 9371954890327439704108) (lf 6107603027) (lf 6107603027)) (node (lf 17114718383) (lf 846758100450377748) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780629) (lf 123151744991237) (lf 10805780629) (lf 10805780629)) (node (lf 16711622839) (lf 1117010363385823260) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043033) (lf 8043618184630142189620) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440164409) (lf 7010483400919983849484) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 88253503491431971867082756) (lf 810743593928343557) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819243169) (lf 113261912113206) (lf 12819243169) (lf 12819243169)) (node (lf 69825498701903) (lf 9298167919530025418806) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293443) (lf 7010483405318030360596) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384601) (lf 3391803) (lf 8117360110635189665818) (lf 1384601)) (node (lf 8707655931444491223180) (lf 1135024762163740677) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980293) (lf 6862999537914772619308) (lf 13758980293) (lf 13758980293)) (node (lf 893027) (lf 1035947767908483156) (lf 893027) (lf 893027))) (node (node (lf 10403111059) (lf 3457387) (lf 8117450201319434911804) (lf 10403111059)) (node (lf 101716973740181) (lf 1008905279020367900) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 6863008546213539004462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395718072385586) (lf 846777891659677752) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102264984453258) (lf 12214919222) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 139646433361948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584816600607743361050) (lf 8043744285419708792884) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1121531563521802424) (lf 8191210129628363997196) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88859811120685952352403462) (lf 837768490630152197) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161600707) (lf 126456320278586) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973774) (lf 8265069188806141919290) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162383) (lf 7010555462912068419604) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3211553) (lf 8191345242015231868948) (lf 1597575)) (node (lf 11879653543) (lf 1035927976698888199) (lf 11879653543) (lf 11879653543)) (node (lf 118211393151171) (lf 138552290541646) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709890961569) (lf 1135009369001164858) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 7969741125347505913888) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 1144052852743716988) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 7896044227642150830124) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 1117010363386036310) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1008908577555300380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 981880382318870574) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 6124985642184786214924) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384602653) (lf 1106032) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021045) (lf 100067235512366) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398294557) (lf 837769591886659638) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054572732) (lf 7969741115451901263886) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 122887) (lf 3391789) (lf 8117396137233185439766) (lf 122887)) (node (lf 12550774955) (lf 102263507779642) (lf 12550774955) (lf 12550774955)) (node (lf 1646791) (lf 139652339056726) (lf 1646791) (lf 1646791)) (node (lf 134155989450916) (lf 8265105227498765598796) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 927837190414786694) (lf 3490135) (lf 7305703377987562766374) (lf 927837190414786694)) (node (lf 11879702673) (lf 17046683676) (lf 11879702673) (lf 11879702673)) (node (lf 15101190345) (lf 1144008871808499756) (lf 15101190345) (lf 15101190345)) (node (lf 7584211023) (lf 9372063005305799114848) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410071) (lf 229381) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 117653516222492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 7600878312461798129716) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 6493947545257412608012) (lf 16712130791) (lf 16712130791))) (node (node (lf 123156108083344) (lf 918828887084204037) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819292335) (lf 113261777895476) (lf 12819292335) (lf 12819292335)) (node (lf 139103053766861) (lf 1008906378532257846) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523817073) (lf 6493947549655459119124) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 79791760605869320014184452) (lf 3359031) (lf 7969714100451206758426) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 1135020364117164037) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 16643981424) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 1035941170838667342) (lf 1908841) (lf 1908841))) (node (node (lf 11879587985) (lf 3424615) (lf 7010609525898806263864) (lf 11879587985)) (node (lf 12550824099) (lf 927837185984806940) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1135001672419770412) (lf 14430134419) (lf 14430134419)) (node (lf 7584161841) (lf 1044916484390543380) (lf 7584161841) (lf 7584161841))) (node (node (lf 14563942553) (lf 8926396444) (lf 14563942553) (lf 14563942553)) (node (lf 16711622809) (lf 1035947767908483100) (lf 16711622809) (lf 16711622809)) (node (lf 1008925627905540248) (lf 9371783757939645825076) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8120901689) (lf 8560009903114404757516) (lf 8120901689) (lf 8120901689))) (node (node (lf 12148056227) (lf 837765197128482862) (lf 12148056227) (lf 12148056227)) (node (lf 12416589985) (lf 123157516910646) (lf 12416589985) (lf 12416589985)) (node (lf 69825364418639) (lf 1144014369366868022) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 8117288049742616723476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3522875) (lf 8191183115727181119514) (lf 1138699)) (node (lf 1433647) (lf 1117012563281772634) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 8264952087519248678956) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 123152819290196) (lf 909387) (lf 909387))) (node (node (lf 14161240211) (lf 3408241) (lf 8117540273311982485564) (lf 14161240211)) (node (lf 134702591025301) (lf 837769590141796380) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 837765193840148526) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 1130507972691607612) (lf 2056439) (lf 2056439))) (node (node (lf 981886983751221386) (lf 13825064965) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 95669054717996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350171) (lf 8486484157588052852788) (lf 122610379350171) (lf 122610379350171)) (node (lf 1024123) (lf 8560280119092047478796) (lf 1024123) (lf 1024123))) (node (node (lf 6715398561535624495238) (lf 981883680853491717) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 139650460008506) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1008908577555513402) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 6936804515414115024916) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 7010456384819777716246) (lf 1335443)) (node (lf 12416524453) (lf 1135007169977434117) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 15033172052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843875) (lf 9372080998813587701818) (lf 843875) (lf 843875))) (node (node (lf 918813498284261508) (lf 3457359) (lf 8117396142730743578656) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 12214255644) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966972615) (lf 9297996777246626889772) (lf 14966972615) (lf 14966972615)) (node (lf 8389501005) (lf 9298167939321234718810) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777044238889312262) (lf 3441021) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107859607) (lf 1144016568389681180) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1008901981559586862) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 16912449541) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091053) (lf 11677630510) (lf 16980091053) (lf 16980091053)) (node (lf 53332555767885) (lf 9150422830154240180278) (lf 53332555767885) (lf 53332555767885)) (node (lf 8523604031) (lf 8117423154432903200782) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1171591) (lf 3522861) (lf 8117414151631694954518) (lf 1171591)) (node (lf 12550758563) (lf 1144016568860000314) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 136354072559706) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798918) (lf 8265123241897275113548) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731791) (lf 3277145) (lf 7010591501604692099110) (lf 2214731791)) (node (lf 1466419) (lf 837764092583575580) (lf 1466419) (lf 1466419)) (node (lf 123159128408264) (lf 963864885774172204) (lf 123159128408264) (lf 123159128408264)) (node (lf 7449927727) (lf 138001326563388) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893717) (lf 98959536390149) (lf 5972893717) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 7516880924) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426865689) (lf 8264961099116549947444) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783959) (lf 7969687071156861091852) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476967587) (lf 1008900880973791237) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 123157382692916) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553297944780) (lf 963870383332311094) (lf 138553297944780) (lf 138553297944780)) (node (lf 8389599329) (lf 7969687075554907602964) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1646727) (lf 3522871) (lf 6936714446720102334490) (lf 1646727)) (node (lf 97318390243469) (lf 8926396500) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 139654620758136) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 9298140911126400680014) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1543675923) (lf 3178857) (lf 7969849224932702535736) (lf 1543675923)) (node (lf 33538930286629) (lf 95665028186140) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369429) (lf 6862999539014284247086) (lf 48933972369429) (lf 48933972369429)) (node (lf 958547) (lf 1130524463084568602) (lf 958547) (lf 958547))) (node (node (lf 32437539397651) (lf 11677319173) (lf 32437539397651) (lf 32437539397651)) (node (lf 94905178124558541550665754) (lf 1144034160575987740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454455960) (lf 918833287546896436) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775456441) (lf 7010555458514021908492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6641602578041397330052) (lf 1008901980485435397) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 104465954111648) (lf 138550679928886) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202833862875) (lf 918836584202731578) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 7231862348601457147924) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597722763) (lf 3547567) (lf 8191201130125690634266) (lf 9597722763)) (node (lf 34637904994319) (lf 1135030259721961477) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832738445) (lf 9371756731943835041836) (lf 14832738445) (lf 14832738445)) (node (lf 614443) (lf 136347495825492) (lf 614443) (lf 614443))) (node (node (lf 46731190542357) (lf 3539313) (lf 8560262132181328658494) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 963870381587218460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 9297996778346138517550) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056371) (lf 990895278759051324) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521691) (lf 1106004) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860085) (lf 112161729380396) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675210) (lf 8486511179185817124916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072827) (lf 7010429358823966933006) (lf 2072827) (lf 2072827))) (node (node (lf 8486322024707295297670) (lf 1116991672695062580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495683) (lf 126457528238156) (lf 13490495683) (lf 13490495683)) (node (lf 6510338081) (lf 8043744288718243676218) (lf 6510338081) (lf 6510338081)) (node (lf 3162391) (lf 7010609506107596963860) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 7969849205141493235732) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 927841587722567734) (lf 7046766631) (lf 7046766631)) (node (lf 47834058006599) (lf 13825114190) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025212121) (lf 9150566947541339553850) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 11476787339) (lf 3342661) (lf 8191246166121964421146) (lf 11476787339)) (node (lf 97318524510375) (lf 1117019160351539302) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 8264961094718503436332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 981902374027870294) (lf 1941675) (lf 1941675))) (node (node (lf 83418980840616371656237060) (lf 3506547) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772796951) (lf 1135007169977434140) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038389123694614) (lf 8486421103894734667822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131093) (lf 6124958620587021942796) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069837) (lf 15033475168) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810925) (lf 123156845821996) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 9298194940028278063156) (lf 1810525) (lf 1810525)) (node (lf 8389501021) (lf 6125012664882062114830) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 172037) (lf 3162407) (lf 7969714098252183502870) (lf 172037)) (node (lf 1400875) (lf 927843786745823290) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 17046683732) (lf 4899528773) (lf 4899528773)) (node (lf 16443580613) (lf 981896874993287244) (lf 16443580613) (lf 16443580613))) (node (node (lf 9961448974183116652550) (lf 3473749) (lf 8191345248612301635616) (lf 9961448974183116652550)) (node (lf 26941189365801) (lf 14362001436) (lf 26941189365801) (lf 26941189365801)) (node (lf 113813078204559) (lf 8265069181109560524844) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941677) (lf 9372081016405773746266) (lf 1941677) (lf 1941677))) (node (node (lf 963853893275631750) (lf 3383707) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 100617327796375) (lf 1144026463994478620) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1135002771931398190) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 8191020978444014092300) (lf 8523800679) (lf 8523800679))) (node (node (lf 1318945) (lf 17046757502) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 11677859886) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725987057693) (lf 8043699250522946633782) (lf 68725987057693) (lf 68725987057693)) (node (lf 1148555360443678910) (lf 7010438369321756573716) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 204805) (lf 3244337) (lf 8191246163922941165590) (lf 204805)) (node (lf 33538124849165) (lf 112159112429644) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 136354475212896) (lf 5302231115) (lf 5302231115)) (node (lf 128108608413863) (lf 9371927886321861476428) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731956877) (lf 3473755) (lf 8117423167627042734118) (lf 9731956877)) (node (lf 12282405043) (lf 1008900880973791260) (lf 12282405043) (lf 12282405043)) (node (lf 123158994157712) (lf 9371927868729675431980) (lf 123158994157712) (lf 123158994157712)) (node (lf 16040911055) (lf 747678910258659348) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780631) (lf 5637373957) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297269) (lf 1008923970718318620) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930391) (lf 7527109350565335220276) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 6493974566855176880140) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 1116987274648551468) (lf 1351717) (lf 1351717)) (node (lf 12819341473) (lf 139650057355316) (lf 12819341473) (lf 12819341473)) (node (lf 69825498701915) (lf 9371927874227233570870) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195139) (lf 6493974571253223391252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253521) (lf 3309881) (lf 8191102050933888303130) (lf 1253521)) (node (lf 130304812884109) (lf 117656670568534) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124504285601153036) (lf 8486285994806401679404) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712016073) (lf 117655261069396) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403094675) (lf 3359083) (lf 8117423179721670639676) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 98961684070428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 810743597954924590) (lf 51132995510293) (lf 51132995510293)) (node (lf 811091) (lf 846767996055027750) (lf 811091) (lf 811091))) (node (node (lf 10404368996933625331722) (lf 12080701492) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 103916399648923) (lf 1135033558256893980) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961290) (lf 1035926877187506228) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136904835801273) (lf 8191201122429109239820) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88858040197222780681601030) (lf 1135002771930857477) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624713411) (lf 117660227125306) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 9371864826031473524794) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195149) (lf 7010510426915794632724) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 7305793440084505690132) (lf 1597573)) (node (lf 7046832169) (lf 1008906378532012037) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768226848774) (lf 126457662455886) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179297) (lf 1008908578629353530) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 8560280126788628873242) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 1135043454465704056) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104501263) (lf 7527109346167288709164) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056363) (lf 1008923971792142422) (lf 2056363) (lf 2056363))) (node (node (lf 810731505810817156) (lf 3449251) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508503) (lf 102260219002908) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653084887) (lf 8486430111093989425198) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852433461) (lf 5682263784414951669772) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521685) (lf 917509) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107373) (lf 138550008840236) (lf 12685107373) (lf 12685107373)) (node (lf 53332555816989) (lf 9372080995515052818484) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 8117288046444081840142) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1220741) (lf 3309863) (lf 8117315072439892623382) (lf 1220741)) (node (lf 3959808043) (lf 981886979388424197) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 14362214486) (lf 7047028805) (lf 7047028805)) (node (lf 134156258181316) (lf 1135019264605585484) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 783705509597364358) (lf 3408215) (lf 7010591500505180471332) (lf 783705509597364358)) (node (lf 11879702701) (lf 917532) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 1035922479140995116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1117015860944175200) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 113257214492700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 9372080992216517935150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 8117243009348296425484) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625756950164750401552) (lf 819749699107340332) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819325111) (lf 100067638165556) (lf 12819325111) (lf 12819325111)) (node (lf 68725718491165) (lf 8043708257722201391158) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523849849) (lf 8191029990041315360788) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 335897) (lf 3473717) (lf 6789122479731647971354) (lf 335897)) (node (lf 90673421238057828838834188) (lf 113255335444485) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 136354877866086) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365787996326) (lf 9371954907919625748556) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 10805715085) (lf 3318163) (lf 7969822198936891752496) (lf 10805715085)) (node (lf 12550856883) (lf 1144008871808172060) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 1035922479812231212) (lf 6107619411) (lf 6107619411)) (node (lf 16040714415) (lf 855765299705135124) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416393365) (lf 126452763508764) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 1135024762163740700) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930377) (lf 8264979113515059462196) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131097) (lf 7969714092754625363980) (lf 8121131097) (lf 8121131097))) (node (node (lf 10773096719422698307588) (lf 819750793317302277) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12685090993) (lf 12214501430) (lf 12685090993) (lf 12685090993)) (node (lf 52232909938767) (lf 9371954895824997842998) (lf 52232909938767) (lf 52232909938767)) (node (lf 3416479) (lf 7231844334202947633172) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646745) (lf 3440955) (lf 8191147086930162090010) (lf 1646745)) (node (lf 8707709976289488486540) (lf 119854284357637) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832738507) (lf 810742496564248620) (lf 14832738507) (lf 14832738507)) (node (lf 1007725) (lf 119854284357716) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 3506539) (lf 7969885255928744820796) (lf 12013723795)) (node (lf 103915996995749) (lf 1035926877187244060) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974708232082422267924) (lf 9150404811357684154414) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023669) (lf 972878681226281016) (lf 2023669) (lf 2023669))) (node (node (lf 119857170497674) (lf 12482723845) (lf 119857170497674) (lf 119857170497674)) (node (lf 9224227824150620029082) (lf 1135043453861691420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825607806998102042) (lf 8265105214304626065460) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9187586568371679461560) (lf 8560145011103226118156) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 100617059377319) (lf 918833285130780677) (lf 100617059377319) (lf 100617059377319)) (node (lf 14161633475) (lf 12483166266) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621479638) (lf 927843785336537146) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211535) (lf 7305703368091958116372) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204363) (lf 3244321) (lf 8560280123490093989908) (lf 1204363)) (node (lf 12416524455) (lf 100063074762757) (lf 12416524455) (lf 12416524455)) (node (lf 127008023044291) (lf 139651802185806) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101304993) (lf 1144016568390123578) (lf 15101304993) (lf 15101304993))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 6936768493214165762080) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 11543085084) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893198023) (lf 8264979109117012951084) (lf 13893198023) (lf 13893198023)) (node (lf 8389533805) (lf 1144031961552912470) (lf 8389533805) (lf 8389533805))) (node (node (lf 10256632912558071889926) (lf 3375485) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730988573316399126) (lf 102262098051100) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 1008901980485746734) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072821) (lf 6493920523659648335884) (lf 2072821) (lf 2072821))) (node (node (lf 33537050976269) (lf 16643981317) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021037) (lf 102266258800686) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605901) (lf 7896044233139708969014) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548160517701820) (lf 8117315068041846112270) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 188423) (lf 3440941) (lf 7010609507207108591638) (lf 188423)) (node (lf 11611234443) (lf 1116994971095728186) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 123159932829786) (lf 14564270279) (lf 14564270279)) (node (lf 134156257886372) (lf 8486466156383682871372) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 927837190347636870) (lf 3178841) (lf 8117360117232259432486) (lf 927837190347636870)) (node (lf 11879686313) (lf 783720896249823260) (lf 11879686313) (lf 11879686313)) (node (lf 15101190289) (lf 8043744281021662281772) (lf 15101190289) (lf 15101190289)) (node (lf 7584210991) (lf 1144050653250650224) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893719) (lf 229383) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 119852807913500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 819754093865517108) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130775) (lf 6789095450437302304780) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 94563637493765) (lf 2617548835) (lf 2617548835)) (node (lf 17114325175) (lf 12080283700) (lf 17114325175) (lf 17114325175)) (node (lf 139103322218701) (lf 100063075008566) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523817057) (lf 6789095454835348815892) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1187975) (lf 3408183) (lf 8117288053041151606810) (lf 1187975)) (node (lf 103915460059301) (lf 119852807913477) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 16912449648) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 1144027563506171982) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1319057) (lf 3457383) (lf 7969840217733447778360) (lf 1319057)) (node (lf 12550824083) (lf 95663149137948) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1144008871808729132) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992432) (lf 846759199962005526) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14564139161) (lf 139646903238684) (lf 14564139161) (lf 14564139161)) (node (lf 9150418326558640242840) (lf 119854284357660) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1117015867454570648) (lf 918833285667848244) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66527500640313) (lf 6494001588452941152268) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11611218085) (lf 918829990421299246) (lf 11611218085) (lf 11611218085)) (node (lf 104466222612656) (lf 126456051843126) (lf 104466222612656) (lf 104466222612656)) (node (lf 12913288357932669026390) (lf 9372062982216054931510) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3383707) (lf 8191075026037589147668) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006739467) (lf 3162431) (lf 7010609509406131847194) (lf 1006739467)) (node (lf 26941189349391) (lf 1135026961187028997) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832738501) (lf 8486313016404165951532) (lf 14832738501) (lf 14832738501)) (node (lf 909355) (lf 1135030259721961556) (lf 909355) (lf 909355))) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 8191327249606954909756) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 918834384642424860) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 7896044228741662457902) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 882808887701962812) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 13825531982) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548349) (lf 98967589650476) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 981883682330198068) (lf 121510733439131) (lf 121510733439131)) (node (lf 1040507) (lf 5903624714399380570126) (lf 1040507) (lf 1040507))) (node (node (lf 8486285992611741450374) (lf 1008905279020367877) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953832472922519257092) (lf 113263388508236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690051105) (lf 102262098264122) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277077) (lf 7010591491709087449108) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597587) (lf 3195173) (lf 7305604289999667413014) (lf 1597587)) (node (lf 15637749925) (lf 1135007170581987382) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 15435874388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811075) (lf 8486430127586663841868) (lf 811075) (lf 811075))) (node (node (lf 7527046280383705464964) (lf 3490127) (lf 8117414157129253093408) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 12482723868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040714439) (lf 9371783753541599313964) (lf 16040714439) (lf 16040714439)) (node (lf 8389500973) (lf 9371954915616207143002) (lf 8389500973) (lf 8389500973))) (node (node (lf 118207768879251) (lf 3473789) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 112155823800348) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 9298167915131978907694) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523817079) (lf 7231790286609372577804) (lf 8523817079) (lf 8523817079))) (node (node (lf 85837127663781805736280084) (lf 16912523388) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905971885) (lf 117659421818926) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725987057749) (lf 9297996782744185028662) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457101795695841518534718) (lf 5903633724897170210836) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1237127) (lf 3408175) (lf 8191201127926667378710) (lf 1237127)) (node (lf 12550758539) (lf 112155823800325) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 138553095848026) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 8486484170782192386124) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473615) (lf 3293529) (lf 8117396146029278461990) (lf 3288473615)) (node (lf 3691421747) (lf 918828887084204060) (lf 3691421747) (lf 3691421747)) (node (lf 1008919579920498832) (lf 9371909854331165917228) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523735119) (lf 846753702403866636) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825475609) (lf 102258473926661) (lf 3825475609) (lf 3825475609)) (node (lf 94300641405253634983526424) (lf 136347495596060) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103971162662587912732344344) (lf 8486322028001467220020) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783927) (lf 8117261023746805940236) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013838499) (lf 1035922481221517356) (lf 12013838499) (lf 12013838499)) (node (lf 140200551833775) (lf 126455917625396) (lf 140200551833775) (lf 140200551833775)) (node (lf 138553499295948) (lf 9371909859828724056118) (lf 138553499295948) (lf 138553499295948)) (node (lf 8389533793) (lf 8117261028144852451348) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1187973) (lf 3178809) (lf 8191093043734633545754) (lf 1187973)) (node (lf 130304007577765) (lf 136347495596037) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688525) (lf 139654889193596) (lf 51132458688525) (lf 51132458688525)) (node (lf 13282196226605859799080) (lf 9371954909019137376334) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1812111379) (lf 3211625) (lf 8117423177522647384120) (lf 1812111379)) (node (lf 33538930286613) (lf 1135002771930857500) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076869) (lf 7527082325669036064814) (lf 51133264076869) (lf 51133264076869)) (node (lf 958515) (lf 846764697520144416) (lf 958515) (lf 958515))) (node (node (lf 32437539397643) (lf 11678031918) (lf 32437539397643) (lf 32437539397643)) (node (lf 94905178124558541550600218) (lf 123152819290140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 9371864822732938641460) (lf 1794139) (lf 1794139)) (node (lf 136905775325369) (lf 8117360102938608271372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1368103) (lf 1035923578652311559) (lf 1368103) (lf 1368103)) (node (lf 103366442483872) (lf 139650191573046) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025162959) (lf 7896125300132025040954) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260681) (lf 7305649324896429572116) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10403029131) (lf 3178821) (lf 8117423161029972967450) (lf 10403029131)) (node (lf 34637770711055) (lf 1144037459110920197) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906480269) (lf 6863008545114027376684) (lf 15906480269) (lf 15906480269)) (node (lf 109412288176133264657432618) (lf 138546787516500) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 981884780365135900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 7600977388355065577518) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 999902478013808700) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 14362001413) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 113261241024556) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675162) (lf 1008905280094470196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089211) (lf 7010438366023221690382) (lf 2089211) (lf 2089211))) (node (node (lf 1384489) (lf 1144013270325116980) (lf 1384489) (lf 1384489)) (node (lf 13758931139) (lf 13691125836) (lf 13758931139) (lf 13758931139)) (node (lf 6510321753) (lf 8265105217603160948794) (lf 6510321753) (lf 6510321753)) (node (lf 3211543) (lf 7231970434992514236436) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p32426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ee91c8f4b02fe414291cc17703163ce2913c02f0062489a91bc2d90e01486638a9218a46b1dec11783a506b548ce30c81b4a46318fc906835aa44b210c4385141a2821bb290cc02f00620b1c912409980aa486404c522f869a0ebc197522d8e6e151c3b4522b869a1ce43b548d591aa243c44d5229859e0cba913c35105fd48961a682fea4471ae431e47dd92161f7402a4819903206b2910c14900e50a2e14581f6a42306b490885428ffb244c3fe521f8aa201ca90ec8d7118d240648d89010dd939760d58e5d10011fd648a87f4a43748440d752198fce1f6a714c58d0b2e164c714521781ba0462726d2171c9a164473b52178b12162c7175215883e12ba909c2c1058a350a42cc90f10b1240e48789030dd922ee48588ba8fdb244c3f652119176397648588169cb7397472d8e889cbb17442ea8e5ca41f1c9c35c852b0a521704202879f237e18f2906c8d710e122ce3968501116618f23f3c9150fcd482e0aa80d500e526b61c0837d1359482606b8072a40f00dc3ff8118a40b22842765203a22a215a410c90b104148060ab807291931e043c1817082e71ca42e884cf0ad223244688873125e0d7c33b879e82e305cc00b81709cb7174c72d51ff84560e041af51fd826a050c28151fb866e0cbc0768149024d47463bf86cd23a121d643a887d119547e63bf873b0d8a1e9a8eed1dd0f4d22c648788b0a3ef1ad4474c67f11d2124244fc8d1113d47d606c8072a29f1dec0b08599229d47ce43e8874a3e30abc14f51ef90b6235e47d88d6a35b1dec1d391aca3db44d448b51eb899e170c2b351e78f06479a8d9c61d236547a6204863ca3cf0db43798792a3cb1e0c16783af06e946be16791aea38b10fc03951058f06440c1b9910505aa0b5c8e24809922620228f1c8190fbf1f7c02a51038f061a4411e823f2205478640b88639216218a474c8e912362262433c8cf10cd477e3c183bd0f551f5e3eb8832a3bb1be41b648ed91da19fa48cc5b30f2a1bc42be44538f061bfc16a82d708a616123e7c7cf1231476e3c1823907620dc28ecc2390d25464e22786929183249c460455780d601bc0da455380aa464c1a1412d81da04b2296c55300de155a293c52d0dee149a8ebc35707bd190630e8640a3ab1b1c20c87410ca5474e39e87a4a3a30ef43d351cf877e1e9a8e6c219042618c2473c7d711ce19fa8e5c67f050223a448d883ea3931e2c33f8917124e239a8e3c89711a220ea3e9c7d31191230e48d88c2a38b116c22951c3811a05a4229c4590045113e229844f0045130e26188c2a383007c0b751bfa37624aa44ac8fb1129448e2db912290db1a6c223809108cd211626685910acd1f4638b86a30c61122e30e886d10e21f3c3e8883f11a623b41428641091619fa3eac7d5108946f642091bb921e23528dcc22f050146de11482a90501442e885867ea36b0e748a651b388121902459c8d711f622ca8cfc79f233e0a028d8c67f118e23ec47651af8d1a1a241d7836ca35b0b141ad427784ee124a8d5c22f058a0d8a8d4c14b0249469e2658500a34b159c8d1c4671182249c44851a19182249c48b484391f6210a8cfc84311f624b28cec0c901960f728cdc1f50d9207e28ccc04103ea1b248af519798f231f43d88c7aa32b0d0402a919390ca1f7e47987dea3230b4c38080f10661463e1f2841c86070104322828f03ed0be617c86f3060546360208215051607d204dc02d04c2026a8c5c7f5122a20528c4c4d10afd03ae07580e90e010126025804900f2024a8c3c2c906d946160928745024d460e1638330a30300bc38a8112a2ff1be437f85248a1f14242878700a2fb00bc0a780728a3f191c21c851e8c931924349517b837607748bcc71b05f945de02183eb089a106a8bac1c1048145ce0ab844522e1147e020851ea2e3010410b80728217039c085516f841a0cf21b5c16d02de0dac2bd8692a2db039c0a7810a8a3f07e4010841e8a33147c28c8700a2d710d48b4c49d0989459e021843900e5459607382f30215458e8b0809d0d5a09aa8b0c02d0135207e48a881ea2bb01048ae515f842601040dd81f8a2bb07e40068072a2b7010410a81fa9113244c44451598efe1ccc8a85157897201ca8aac77522a615ac1ae88c10dbe1f5c48b878aa2a71dd443588730fae1f4c48b88c90ad215ac36e86710f15454636683b90f4d453e1b086eb0ad945363be86a30e2e1e4a8a5c35306aa01ca8a4c44300e5451e38587770e52132c8a2d1430f16245c3eb886b11fe0d6c33d86eca28719b433986ed06b64506481890f10dd44fe0728110a2371e042ed911aa27b20dc44991130cfa11a289dc0670aa944e626585330a0144de36784aea21b13443c0910d0b0a116420e5135924e21aa261c7cf125112f625e806b098544068808584882b105401151338f0608d41c78370a2271a84889513181fe13b2897c6a90b7144b61648300a257200448587f0a2531d1438051278f0211442c151258efa1aa422887990de2160a891c6a90f2d44861a882fca23f10f43b4511d8f0213442f2911b88aa15f288cc78109a2179422a8584a22f24a488ac91b10d9444e048824ea2230b041ad510f887e19aa886c45509a21612885c91b11d144261628360a20f1de426685930acd24964938924a20b160c37f8372a207160c880c4d709b2008a87fc73f0f59) (ReplayFast.packedGroup 6 0x4a9649488c3108946868d0878aa5471a7c3c552a18f8e1fba94fc7fd0f954a7638b862ea5371cdc2a692998e261db294bc6a90f214a5604280b0a5271b34948c7330f4923e6396892d11f224aa484c2b5056601ca47cc8d71162242428086550a621dc22c5c58b089223e2947c6cd23a54a361dc928b8d9a1eaa944c6a90b6a1e42943c73d22a14a0e1179282a50b0e448a6528387061e2c8f6835ea503033405a527f913a231a93ec6a90f2549ee36591d2a4f31aa43cb52778892159a93ac5b10af949ce36585e30f4947263ba822f070647228cac20d232949c6388876aa4df1334936c44b0acd49ae15c82b700e549a6274925d910e231292bc41d24a7007c092524981da049291ec5270a4a135409252398bb213442be522f81aa06d2911c22f06c5485e111866aa42b1ccc907c6cb0f49226e44d88b10a0147fe1f2841ea3f723142b451f7a216234a8f5c13f232947a63e287ca908b112442249bfa46226fa8eec777241d122e361848a8133009404c51cf888e47da8cfc777233d46963bc91a4a28b1dd48a251b7807a49a28d5c011242945ee169925291671874459514f8892453a8b2cf8523f505ce3bd8172a2031e048805163806245ea8a1c02d22c519be3379142a2231cb48f449198f022462886c77f23b94426021910c9267187492e49278dee492248dc77f239d24560c792569227063491c490f8ef64442485c037242d242630e9222851701041454907859e48ba482c777247923ee3bd91fe91f31de48f548f38d6e46da476c3a5235521163bc884491d7053c8b2435f8ef60d7a080c027020118f630e863c839f00a40e741d1805207420e6c02903990fee01583fa87ef00ac1fb43f980560fe204bc025012d024e0128092812b009404a411b806e046a08cc0370231047601b811c822f00dc08b4105804e0412053c035014d02a601a80a883d300e40f441eb807207aa0f3c03903cd07b601c81ec820f009c0834103804e040a470c77b2211102e01d840a881b00ec206441180761042207c03b081d18fe30e863e906b246c41a48a39236228a468c92711d522b649388ac90ab249c42a400791e6001a441c8f3110520b6479882c8fd723cc3f5487d91e623823e4c90b0f9120ae485882a9003242c400485d90fa2172429c87d10a520f643e883c902321f440848b591a222d2454c8d11151225e4688896901f234440748e591f623b2452c8fb11f12136487884c910f243c452487b90f6221a471c87b11c9223e43d888e919f233c4714879919e21e2424c8cf109120be467882e9047233c41148ff919e24ca3e3c9150f8d220648a88808f8b244c3e248cd9226233243bc91310ed209e48988268ddb242437648f1920e1bb2477c9050dd923ae47f86ec8cff23c433f47e391de19fa3f0c8eb0cfd01563f180548fb71f8402a47d98fb601523e5c7d900a9001e3e580068f9b1f3400347c98f92001a3e3c7c7000d0d6e3bd835a86c71dec1b1435d8ef60d721b0c77b06c11e2e3ba878a8f3f1ddc3cf456b8ef215aa2b7c7790add159e3bc85668ad31de42b4456d8ef215b224bc043092d496e01e925aa35300fc8d452278e2a489a8efc6cd23bd474e3bf91d2a30b00fc8c24303842a0c0a8ccc2132331466e020919a8137034404d518f8086463a096c03f0259448e3be9122a3131e048c451878f06461a8b6c02f22d9147e10c851e821700bc08551518efe45420fac04103e907de02081f683f301040fc41fd808207f220fc043083d108e0218422883b010c20e441b8086106a210c04308411ea63bf87a88f4f1dfc3d347ab8efe1eaa3d2c77f0f491eb63bf87aca1ff1dfc87f41fb808207ea2c0c7810b0115fe3c0857e86eb1e0c1ba45858f0216122bec7810af9160e3c08582a24b16d489247958efa1e52050c02d01410276016809c822300bc088410d805e0432059c03d016502de01e80b6a27f00bc89f4127807e049a094c03f025104ae01f812a816b00f405a40af807a02ba058c03d0161027e016809e814700b4051410f805e043a092c03f0249044e017811283bb00c40ee44038066100a1b6c78306d90dbe3c1836e86e31e0c1b843738f060dca3ccc77d0f311e5e3be87968f271df43c947918efa1e4224dc03d093538263ba8e088f8b1f140035269815e021c933c0890d2549962ee8170a4c7107c1f68700a0373cac7cf817f2035498611f823d0e02497e26984d50045497635c863e8937033424d925a892f125c1f5841ca4b702240584e098ef21dec7045259982a175461947738ee649360218526a23f1c4c88f862ea43f1cdc29486f10ed9485600d845724291dce39b85270a520fb420e47718ee21bbc3b94e2f8a9e487a592d24d164a38bc2ca8e44a4af05dc0c58f3ea4ab052c0a4876ca4a73e1400e80ed03ee0cda928d251031e064c7935251a02a062c7b94f85807e010419b4f779f0a3c140bf8f76a49f0044009816ea49b49342d585991ce149365a0859116b5492e1a882f894430ea41d28a20a46326bc4d483a5136521ae30e86bd0e5e21aa4dfc9bf135e26a44d9861d0d7a1cbc0f2822f246121ae0f2863e8faf1f5c43552498de2142c3b65247909e20e647d8838a48b1bcc3b552438896441a920d04d1f8e05fc7a35111845e4442825d04b1e8a05fc7e2523f854a0a0291ec4cf0ba215a244ec8fb1139)) (q (ReplayFast.packedGroup 6 0xcbaa25c5d924e951263a0864ca88f0b3c1b654458bc24b6aa21c8e511dd51062f192daa6d31ce49b4543f8bc6485296fd2df0c6d50ce2ee87a495a350cc56f86a315a150f6330876ea8671c2c56b4ad1a8664d94568543b867214c43b65439881222caa1bc22b06b550d63549364a8671c3c56b543184562adaa17c1bb03e950b637c82faa8570b2489682fb029e043247ec1db0d4e09aa41ec83d11f950a635284870c5e034c334866700e54c9e3539326a84f21ac0f288db10ba0c5aa12d4230296049c8d4850b064a4ed2a11c0ef01e24ed2919c0d724654fb69f68402a76b1d843ad8700823f007400b811f276950860759414a83f03c40778700a6b301f40639161013a4f34057844d0d9e4d62a0ec6c90535506e0b69321015d4f860a593e0a83303740824475890a11d43495417867a219c3fc5415829a043231dc63b03d2103c4478830a827054c06491c4a823062c081521ba43614faa07c2f3021d503638d8636a817223c4035047807600dc82354098d8a1eb29f7d3ef1039501e036855aa80b0364263540388fa131aa00c0d309894ffe19a84c6800b045c00281e6a7fb10e421053598d5a4d629fdc07100d213129fcc7670cd54fde16393c8a7eb1cfc3d453f38e861b240f9864e866b11c423f8692865b0cd437c832ca7e3235c47753ef904e07a29f6c5550962106a9f5c0f30e014fa606e8102a7cf184c2aa53e58eb6144c2ac53e38202000404953e18a2a049a9efc0e702194f7619083190e014f6e23b8402a7b3037c0bf8102a7af01fc04e53d5811605ba9e9c1d103d64f46413881ca79f0c340db81eaa79b01f406380b0a7970204069809ca7931ce419753c782664ee407087f1100204629e2c1b703a1471601991c4a787134429453c189b61c029dfd141121d4ef61629144a777038408b53b980f602a232fc7db119e197a9dbc4cf099639ca6c6cd6b1b1a1c3c7424d6b8e0e1c246b553b5a4be14a28ffc43323fd07360db81cca2531e0c1679128a767054408953b1846a0dc29d7c1550aaa01ac0da53ad87224dd411a86f306e50b0e04881a483930b0c0e482eaa7570b5c1b951e5847247929d4c7b316d54e9e29980ff274b132c27653a3819e028a9d0c147025502d606480b4a73f1fd43ff539d8c6e071c889539b810a05ba9ccd12f0f254e5e360879ea72b2134174539381fe0ba29c8c391271d47461de823923a21be41ba538f859e0ebc1b7538d87164a8e38592a2a7170b3c1dd937f27014e261b783710df21a343d35387889211a29c2c0ff09e14bfe460880a9d2b0ef497f4e7d9cfa399c29d8e949cfb14e42998e7ca6bf1ce49af538381da049a8bdd17b03ee00640b753818e7e0eec3d3537f8d1a0dd29bec6ab0f254dee1678700a6bf1c549af5379838e0fcc31b537781fe068a9bac6ab073a1e4a8cfc6c1233d4dce0488468a6e30b3c1d7836ca6df19f41b1536d86fa243a975c38f25d54dae38c8792a60b0ecc1c89303260a1e4a48dc73f0d9a246a9b4c34d0e221db29b3c72112054d9638c839b0f254d8e16881f6a6c319cc1b0535f868e1db29aec231053d4d6e38d8700a6b308c43495357899a15a29aac1db06014d4e3e7878aa6a31014295534f88961b0c24a534d86ce1c02953c71b254d4c461c1816126214d2e2a39336a6031ea43d586f926014d263a08700a5ab1c4c96a53478cf2159a992c70d0d3e4c929a2c3a30f514d0e39987a8a6830ecc1c687ab0d1a461a967c713259d4cfe386870b1ad14cf60b08172a6771cd4999532187624c8299cc3b1055e0f6a99bc73726654b0638692c0a66b1ccc9995319858a4c62999c71506a21db2998c68d25c14cbe39787311d254cb662c932b8f663112994c14502494c9e0ed8630a3df1cbc0f2886b23de0c4a992c3870f154c8e30e872f12053ade3d987bd1d6d3abe75787bd0f5e3aca757ceb70f663aba990c23925c14c7e382870b1cf94c764688916a3c7478c0d4531b86fa2f0298cc2bf1aa14c5e33d92bca2431c5489053158d2209ba989c2c506b94c468a9835ca61f052c095530da61a36241bd8e14a61b0e241c18d50a617214c3765309842e07ea983c06900da06d2982c6810d0e4432981c6ef0de61e9c980c68d06d9349668e8d250f7a349a97fc6cd0472443266ad2ff07120e1466a52ff9b120e2c63c52fd83ca430297dc067098d4be616482fca5ef0d940b8426584ca1a4a97ac1470249137626e8902a5e7076c978c6a70c6d4bbe1608360a5db08ac1af52eb846a0db2974c2c90e014b9e04380b6a5cb02048b052e382a601ca93ac45124e94b5639a92d4a5c30e348c352df8e024b761f48402a5b71cec36287a4a5570ec495552d98e1e240a96bc6610ed54b5633092cd8c9a194434086c9239a4b340fa52d38e221cd433086a3229a49c4318839d07360d4c968c1bf03b94b3e39a86610ed21dac29883530a02101432686510d02466c966c1bb0c614b2e1f2841aa59316dc94b52c78a9e198c3b452c5843207d2961c0ed23094b061c4878a8b1746c42c552bf8d461c5c3c8511f8cce447a200c6a5080218ba95ec7d311e14a76351929ca577021405752b98e2249c4222876ca393111c8e452b781da4ad60a48124a567007c20e52b18366452a957c50111622312424c8490fb54ab60a7810ea55708e41b652a9810a02da953c1db05f5) (ReplayFast.packedGroup 6 0x23b63bd88ec91d700bc47540c7818e56a293dc07d24f550be109942eab7b05349ef54ab818e52aaa04c73b28114bce38d92f2a59710cc9654497886a125a8ccc1bb2331463e219918eab7708ac1d3835aab731cec9625585859a5612886c235071e0ecc88655b790ea0d82261c4c30f3d56d6389922aab6711142ae520184424802441c21b03b9150609b83e309f60fe44418540ab63145c09455af9202215c189553baa76100aad6c0d3014556ae2208558ab5301f49e686cf015d569e0db81ceab4b1c4c31855a384760a5c93355a18c8e1072acfc0cd094a4a52acec0d12a9d566e03384c4ab33035c0da559781a611f49eb559582aa06d2919c1552465462e273918aab271a04346826aab23000c0e743e787ce100aac7ce7716a62cdc2cf8b5aab1b0544a76871b276554fe23c951aa293034ca9f408d84464522045c08d01161a4aac5c0d904460aeaac4c0d7098d561e321849f083953fe06994feab0b0b2c011558388f2100aac0c0d9098155fe1f293daaafb033425f557ba9460ba2abcd10102d2008a904c1472411480e162831724060d6a974c78325d155de33e86772aeb227424842898512032c8db4463888e118aa28c2c728a155ce38892c8aae34b0415f931caadf1bc437b876caadb149c39b89270a4955ae21a841c854330d460b85cf18810a66150868d05310a0e35b8282a7e719849f9555f8d461e5a3ccd1870e321a1c3cc5557aaae557c60e55498e725522aafd5572abe16b4624556985920e3489055678f02559623f94d4aac70b3c1d792eaaac313642be555faaae2aaaaaec7bb16bd556e16783af2a91555eaab859f0b422acaaacc0c92529555e61285a71549555626885e70af9554e1a29182aaa3033caa7c07f22c139de73b85890b1e16345a0554d96a639acaa5c5ad1d3955261a68330a9730374a5c4e779cee2d842c98b389cef166c2ca8e76a7d304c49f45547917a150aaa2c07100da1552aa1c61907bd550643e865aaa7f11e404f553d8676196a31dc0b1015e122413a863aa9b3106ca6c841ea7d703d49f5553b8d4a18c2a9cc335013954de21b80728ebf1d7c3b280ea895712ac9e65535911e0152a99c7510a8552be06994aeaa630b8c1a15411894202c2139c2e303a109a6134868704e50fd603b818b009a1f9c3fa809507ea5042a97c2cd22f154b62ba85baaa57005c8b0552982ae1d9c1ab55278c8e07e2a92c4e307f154560bf9514aa4752240ee552182ae1d9c2228558aa3f033c04e551d819e45829adc2c726b5546e1f284330805546623c84beaa2f10f42aa551580f20252a89c73d0bd619caa88c22500e5543e4338804a987311462a87bd18ad52e609894c3297154362f685ef0d96542e39f87a6aa131a14257550780ee02ec0545505a83e049a8f0c1a923c20d02a81c4370835540603e80c7013953fe23c809ca9fb039409354fb843e459a4d3c9a7134a01caa7cc6cb0f5553de22086190ab553d603f9142a98f039ca6354f38016004c03954f1837e0b62a77c009002201caa76c0eb02194f8e3f393e2a9d7019c035855ca9d3110406b84bea9cf24044698640a9cb110424e850d0835538e0008094a9c3043c8c080eaa9bf120420154dd8e6e1cd420f42f5821e0bb417a8700a9b712dc71751ff87ca47fc20d94d98d8e193a289c3e50806144c8ff841b0e6a535e258852ca9ab02040418692a903084ca4054d380d201c404f801b080553460a59382a99f2a8c55485d3156949ee0639160964b00b406780728ce71b2c3d645978bd649ea253cb25094e165c2d685a91641165e2538b370b5e389a253c59b0b26165c58f4293894e12b4349428985120a4c349425189f6046204bc245012d0926124867304a1486e270921aa99b052c2888126a997146c0788126a99303b48d444238842108c035801b0165531e0a8810ca27701ac89d53c584024f12a62c225043a18c2a61d39f02051f7606287dca317063c0d5918b0205452606c9148a98300ac21687dea7b710ec9ed491392263c3c0bd8f1aa97f09ac13880d101394f1e05e93c6a97b0b7c09d8100a97704c4a5cc0dd022d52de17281cca96b031c03e80aea96700c40168270a9630514072810ca95f11f404e53e38fea4f8aa56c01100ae0272a55c07d016552a64078872a94f039c08854a581761f7aa51d1351095528600b809ca93f04cc08c549d86c2526e33e856ca93349742765485829e044aa01c0d328051f763ee9484a92f23dc36b549581a612faa49c8cb23e60d72a48c44b0ad5523e221948d81b21312993c71b264d522e3408687053d5226353862ea90f052c28a84370ab1220e44188bc8a4714742918700a90b205c0d65483842e07e2325c6470c961da2a40c1bb03b951fe16a823d06d951f676d8ebf02fe05e47668edf029a043a962c653258a1932a3dc637043e18baa3cc73328c951de06b80d907b551d606492baa8e711442d8858088a71bfc22954718d2208f411f9100a8df133c2b7546d824a149a9b5c39526d551ae39c8330a22318748885469828e049a881c6ff0ae215e48818374a8cf0afc39888d0a8cb0ecc3d354638e7a1ea2a30c5dd2685517e1d987a8a8bb0ecc9a144538b0a116c229545b89a21492a2cc73926f5515e353826ea8ab01fc1b8545387224dc29bdc78326f551461cc82faa89f17648c4544d83ee))) (q (q (ReplayFast.packedGroup 6 0x5952746c7071afa3a3407f9634adbb0b041178360abdf0b0438388c511961f4c443884d23e613b417483610e9a19ec478555588a25552a0ec231055e5072af5c1dd2bd657bab6dc0d5042a0aeab6ccbbd01fe2aaab27c2d12c9d5b5e04e8268873f1c64355839f0f25116e348845908b652cc01156d58d165b3ab69c73d0e015b460e382e691f747b447d42ef85de1c02b67c4d10bce1612b66d5550d165ac2b65c031005e0c02339c5e90ce55b260ad9118a58b10643a086c725895b1e04894a72bae3c928e5c61d0d7a07948e556a58c3e1884b5256c581560a6293cc5b524f15b0e0f28640ad83174c93756af8ef64454b57417382c216540b956bf8e2e4deaaa5ce772a96563ab5ec43d0ab95aee21c852689a714a429384d30839239e30e844b11cd47663bf86cd23b15ae638b8636ad6f1cf4b5ac5e70f515ace2f4920ead63179c8e956afad22240294fd29f02315ab60cb8f30ad57105c96256a983be0af419950ffa1fe121ab4fc5892d3d5a9e362864cad4b596c08c52078f8e04c490356a38e2e1a8c31b56a1806600c431b569f8b8a49bab4ec40929cd5a6e0e382eaac6b132cb1a53678c3a4d9a930c74524c103de021925f0a4603dab4cd1352d2120b6162870b1059589eb138360ad2f05842b656958e161dd4b49c4cb2c755a4633d86e906b55a3e33d8902905b132c416568d8a8e1cdc9e1568b822a077c19b476f8b9e490a38ac7390e2a0d1c3b756898b264d5ab43c7132bb55a163788582ad0705fc7a856818e6a1932b3fc6a52b49472634e86c3239159f636188e4905b1cc48a248038082010c32941e783ce20b440153bd8e4a4ef2b3dc07103ed59e62c98c3aac5f1334b17567783ca23cab3ac1bb066559ce0dd81f6ace31ac432b87210c7d59be39e945aacdb1a9c319566b804e00ac27856699096187439688d0ac771874b1d56678e5a510ab32c0eb0221598e41787cca46f007c0109236acc322a4428565fa7d605b2b2ec8d72221596e0038802acb322a447856578c3a1aec4725655a2c60be2b29c4d10e0159462ec945a91cf1aec47343ff80420ffcaed564f85a6008ab26c67d06c1592e36784550d2559260b09610a93b230489a949ca5ff584497f81a290f321e44025647ab6e5842b22c80f1075590e1f984f0ac8358ccb1fc86f2c7b15b433c8902a97f076cb15801b297d57e60b08c40abef08c4afc95f7233209aab1dc72d120558e614091bd0c7d58de362873b0c9d58d629a84ecac671dec46288cb120647cc33d8362ac6310f420156118b225842b17c44b0ad943fe342869104e10efe36683bf21fd58b62ee9472ac53006c00f816c87d30fa4b14562ba5e64c9cb14c43f080505d600f8174a6ab1c6c9aa56278dd22392835c0910d42093204fc0d1013d3d767f6906b02fe3d72b12d0031eca062c84f56238d422392b10c1970332427ab0fc14f27bd587611a82c907260dcab0dcb6b16de195c5b35619889615baa38d47108a60dcab0bc6f70b09120e6288bdd03ca2eaa239c47309061a4ab0ac61d11a1584e30e872f03ca56bab08c4cd2c1f11242b65607a9aa0272b02c0d1014541b68369605031e581ab06c661212f1cd43274f5b9eb6425ab05d5db2bd6100a8e0c01b2381413682681851e8d3d6e7ad817920d15826389866125aa10ce318863508660f943528402ac0f58140c1904cac0b3ed40be8fc6a0db42647f8817720d9580e0a8810e882f010c20b8022ac03085c0fb55ff85360a643679294abfb052c093541d83e65072afdc5ab0b2a391aafcc26f2a020a62afbc26f2a024d72afad51b0c5e10e4a3d43ef87de136a867c535219d57cea408636a2ff45fc8d4852eabe30b54ae48374abdf19ac31855ed880651eea3d866b0c5d57aeaed8071087e57aa8e6d1cd03ed57ae0ee8630abd31a6c12655e7803e54eaaf2c779099a2402af1c631221e18daaf0c6a704b618c431b843f242d577ea38845306e95776398861d0812539c4788311116a141aaedc63728f60772aeccebf2bae3b6a33fc4490cfe23948f988c7229d575e03f80a0abab08bc16281e510b70c4c140884310b550b6377942caba708e48c3528f8bc24a3aae8c45b0045135e26b84590af9455e25d9156ab9f1bbc3c955cd8e661e9aa23c235288d572e21c841aa8971344a2555c9803200740b755c78f2e1e54a2ac6810dde1e9a48cc7970d0a2462040c0a1010251528f3c6ab046a479aae2c2c106f250daae1c33907ad45ee8bd81faa9cf1874a7353ff81a64ffaa14c7132851570622284c6a3bb18748ee518b8272462a8b4c60d22d10fd609c83f485eb053c17a53ed886a4fb2930c78324c1498e0219262a39f1a648e751a5889246922a0c4290a81047e030811ea84f1cbca1353118b364c428b1c21322c556ee16295baab731b14adc5209807e4822a28c34528a1025e0618096a3ff10cc8ff45138882144a128c13704a152de10094b6a8270894a0953f9844a4fe29f2c44527c94b1e39a92c6a6730e3c99c4eb78f7e3adaad8c14b2b6156fe2529280ab4310e4ad055878872561aad4c443242d1e661ca8798a9ef0554a7b54fd828a53f2a94c2252a51549e10c9526a9bf10f4a6f54e98c3253a20e6c2010399503e0a7940ea7ef0d1c9fb51118d7644429c6c5ad271924ce3938932921704c4485428b842a0a2a483c739120d) (ReplayFast.packedGroup 6 0xff41d185ad07061eec4168e8e9a3b0b142f3918925b6056c68e88ed10e221bc46b88592d7e3aa43dd8eaa9b831c1c6e05721845e5c12aaed55d16c15c7e1d98c4aa8931b24a244d73858a35cc67284cd02c21654b2088ecae3b058461b571b86ee4532b89d7130f215c662d68b5eae2f0cecb8ac0ff06f60ba2b7ac22f058a1c9438384cb120621bc476835b03120604b7a57118996240ab73c0132dcd585e2f484552c2e5acab82c35b23db47b43c556e98c3a3ab2b1ac7072c6947c636691f0adcf016408743fdadce0ff268ecd1d1a3d4e56110917c87fb0ff49ca930518915b8e3438792adaf019c15d430185920c04073942aa72b0ff494296f09d1b0b4c7464dc186760afc1c493929b73054c0da4b018f6a3112488d39512390ff60f996e917d61decb8883fd1b9e47e46e487211222370458085952dc634f41cd9365225e571a488c3fd03e65ba4b888dcf23f237243908beb2d6e36e4265853516021c5c351914d257e4dd4944936506ee161c6438da9122234f21fed6e9257e161c351936507fa2fac392877b2e0a2aaa72fc2af11f90ff6b748beb07fa1a8c9b2914d1cbe4afc2c3837723f20b14392877b0e0e2aac5de833b01fe0ba442888a91d1a1874b7a8c2a9d233aa474797151afd397eb5b8c3687fb5ba435187170e4a5c445f58e9f16c60ff474884cb0a6a453495f937526ca4a241bb8587199a360c7278911845603fc48843fdae225ba45b18eb30d461c5c5f582c50e0e453495f937526ca4a241bb8587199a360c727822b067603fc174884f1096225489a886d1cbe238211bd327297e58ac97981db046e0ff4887921700d25b5a966c62f2a364b32b8ac0ff0c3a5bd2b64c61d2615397eb648e5eae2307ccb8887b51b954d262689348ae271bc42be571197d65ba438382c50f6a1c5c351914d26ea4d941bb8ccb1afe2d7cb86833b01fe55eab87d2f32c564c9c0ed910f003601a411196d6ae1b0dfcadd55f7855e57dab85c1e510de216418957078b2a5b8ab80c92b0f3d577600e816ca4bf03fc468925e9a3b1eec68e5347923a245c48188c1268d573e35d95dca31313442c295cf23115afe39296beade331243d78c4aad7f079443587530625588e32b95ef91da483443555cf88a216faa4dc5ad070620b29eac86f11d93abe3a387bb1d5d4e468af829a91fb08c447e4e119c221eec707536b82c2526c1b1525f90960ba2706c77b045637b6223962295075324297474b843207ea169c1e52ce107ce3a581f3075e2faa0f9d6e903e6514c1c886872b9e07ccb74939128a60b4c2af877d27aa1c5c9f541f383e61d2c3da8e0e950322a427641f38e960b4c26696e9150207ccb7893050e7e37fc3d491f90f4e383c29a85c11c1a1abc3658657287237b2540d6e90e8a4daca299305047e08f45408a8324be5afa9b5c74b17d50e561ca91870d0e4daa3a5c2d30ef2157c3a383592e021d2c2968aab02c21654af783b72e0d57be1698aab0b2a05843a3874b0a5a5c041ac87790abe57bcb83d7070e3e5b8c6b785350ba205c42f7908aae0f16543bc8e911b061c8cb7155ef85a61d2c2af96e48e975c04169877915561654af783b70e9557be1698aab0b2a5c043bc95ef0e971d2c38f9705adc62ef23a5c5950ef2360c1bd874aabdf0b4c555859502c21d14b8084cd2dd21ea42e08569229a0ddc5de859502c213343bc80ff2bdd5c0e48187d30cf215b2451c587257d0bf60a681b483e75ba41cd82c70e320d1417e94b12aa61cfc07c82fb05a613343838e911d662d8c0f985350b2a228ab13c37f04561a6cb1356f196c6384cab196f083e70d14aa9832d0e7e1d0c0dd821303e607dab5ac745076e5ad2169c2d3236a5ba2b4cc07f2a3d57ae16082ea85a757ac62287b52e025ba43518717186e1df43a397032d325bc416992beade31d1c29696e91b06384c6668e9101fe0e149c883910a6a529c80056998d461c5c3be912925125c1ab2ac3af2ca957aeb808c450f6a5bc41bb96e90d461c5c3bd8359186e1df438387472e065c14b8392bf0b0e0b4c6668d831c9e3a4411580ff0582132c29a872309da2444b7a88a107465a62169c3b70e7e45448fc87a90ae21c0416982d12bd6473403694c5024e0cb2b84cf032de95c1e3a284d10e020b44b0584592c525b3c6255705adf65ba2b81d6e90e2e30dc5b1873f2d664a2425e48a389da228c4695701add25bfe1cd914cadfb0e445f556fb8e2e4a22a54d4a903452446048870709da229c45588a910722044488911320d606940e382a5034e18c41ee865506721d62b7cc7232de944a62689128adef022c0b656f58e0e132c29a88d124091aae3558796ade723142b3525d89da49742b356ef8eee5bbab78d14d2dd15bbe30e86b928855bb638c8794add70b1c1a2832e83e7077c0f996711d5958be8d8962eadd33124b73c7bb18894a8e0d383dc91f70e0447d92a2acfb112cb3e474b899a1c1c16096e301fe1d243a584ed2cc20ba2b72c73f2d1f1e9c3d486cb0bd95a262c984cd0eea5a248a988c52d1e0d82b71c4cd01fe1c1c160816106f657bc2b6867d0cf245041b056e18d1a09bab2ac2cf2caa0e341a2932125c21bbc3a1947f0d0e0bf48e694b10659574626b95d10af95b7e35c86409cb317446154e359c6a396465c886d1d1d5956ab182cf071a0d14aa9832f2962)) (q (ReplayFast.packedGroup 6 0x4ef61bb8b0104863a345ae8ea706f659ba746c71916021c941628305268a325c1d183a51d1a45346975345a29a2dca8fdc68b0af9243622084be8eb31c1cb5795c5121a21bc3ac88870caa13a41f9929c96b71ea43d586ef0d021e4a38cc719268a2d6c3de837d0f7607ccb4497430b5a4ef2883c4cd0b264d1c3c5866d0ce2240c462910696b747ec5ad83fd0f82315c1fe87c1268a1c6439282c50ef614ec3a38c3b155e5ca42da80ff0b4214b4b848c2e96b747ec9a287190e0e5d2cba28b5b06f655ec4259135246a30fcb988baaa3f71dec38c87252e0e47ecba6c3fd2e931f0455751fba68a5d2c8fd5431845e50c2b53c73b2d4d4d1658093452e6b1eec62c53459602317c9a28b012dab5bec62053458ef61c6439297072c593c0e36a8ee88e331c6478187bd03e65d24b4497430b5a0e0c9a28bba9e071c645e287192daa5d24ba683fd177614ec3a39729251216d429686ef22a22a6c2d08f030ef62e4cb9a8bb8ae9b1c645e2974b8b6e4afaba4c7192e915b5638c96d507fa1f045e056d58e325d2cba491fb2daa4542ba5c725058a2a6c64b83a517255d265808bc6ae8f114435485b52e255b5637792c8ab5f07948c483a50ea656ba38cc71907fa1ef43e0943518ad1c6638c87bb2daa5a24ba185ad07064ef661d93458e0e177493a84c90dee4d149de56898f761c1c39282c52e860e0c0b08c972d120e942e0928d174d5d0e3dd8aaeadab4f5438c562d96022ad29eac7bb1d132c0462c47198e325d0c8fd974527aa132426597391d114f5638c974323f64f542ee8c3ea7ab1c1c38c974325b64a34b6a4b5b858a1dec5a78b5b099658b42ee815b25b64a345b393d515bd5d16a258c3ea3f71c1c39282c50ef61334ba28ab302c2165464b83a3074a30cc8fc8bab18a24a34b1d85c123f55d162668707251e178496d96d4ae871c64ba0cb0118bd5c961d2882cae072314465890323e619ec1b048e191c221bcb8188729a471c941628b672e4a348ab9fd18915bd5b5639282c50ef65b52b9ec21f05f15cee57985ab1abd5bd630e96f4ae73177493a57379696346c1c19234ae4f01bcb934433a85e10cab9ac3a52de95cce10d83deae63177494647198e324b22282c03b006e1412b97c4cd09963a2ab96c3a5174d5cae628962317555a8635196a0ae5316d4aaa572780ce1302b92c3a5192d5c8e4378360ae3f052ca0f81248f9b233c3e65717a5e62e2ab6ccc510cae315ab6acc5718a22eac32b9188a46b0b1491a56bf845e0d6ab37ccc7073e35ea9b7c23303e915be88a88c30add328e34c8ca29bdb1afc6f6456fa6de15bab20c4550bb61612b1ec68b090d58ce9bc9112a6d71dec115869b11c9325e0b08c968b3b16742d08b22992f1dec38384cd192d4a96952879e96032c043d7936aa7df4fbc63c837b15954fbe1bc837f15e12c06580914c923316cc48c4ea3a3e624c443987d3099e17443cf86750add2c063d78ea3160230929b9c6572221330e0db93ef03a131be661816115952c063db8ea306ee0e741cd93730e061c2495f85870f1e35949648ae718de2c046ab53739d461edc1ce9633183a0e6c3da8ea31ad20cec3da8ea306ee0b146588e6f167a56ec438886f112a213417387170d464afc0e392c90b0e18dc71683f308921a849b9560f82c21664b0756338f6a1edc75195f51ce957de0b0963c9d473a8c3db83fc9d470ddc38387af074e1c94162877b2bee58ccb5f83991d4613343da8b6b2cde05842ca9640ad7f58ccafb87af0e4a1decb5f87b516d65c1c6c456bf8f5e3a8e3da8ea2acdf0e9c98995bb02c23312b19d5f706ee0e741cd96332c7f1ed455756338e0e1c94162877b2c6621bc439884d0fa655ec3da8d77099a05842ca963cac670e9c98995bb02c21ed466155f78f5e4dacafac5b3257d57a635f85d50f3d55ee38382c52e2d5576118829caa97097c0ab861aa97f0dec674545780d2019c1ab53d5ac764f529b5c7b518ad097ead5861a84a7094c12f8692a31318749f8886aa25f235c43550cf8b5a16a45914eef8d1e0a7a74fc2ab0fb93a4611a94569d1b1a9cafb4e35828a04a26b9c38504520aa483541f383e60ff45ea4d1dadaa5ac211bd4bf25e608dc119951b2b711f5e117837f01220aa41ad87d72bd12c06b86822b15b702443508871112a20e488981c70c6e0fcc23543fd87fa2c04b8f8adb16021c941fe83a30e0e34741dc8e350d464d946b98aaa9c6b2b6caa58aab17d630dc1fe83a30e0e13346248383277935ce6b98bea9c230e6c7084d73858a1dec39283fd07461c1c5d18d73067603fc1bd957b121d384638c9365225e1e5268ece1316c63a7c3bd82c5099a058464bc5952c6658fc9b54adb9a3a4a1468e86a30e2e1c941fe83a303e61d1c70883b926ca453495f928926ea0ddc1e283c30b0e2a0c56d8ba3192e1dec162822f06b621c4437889511ae221c71a8e8d1d2138d639d96b31c6a5b64b1a4c978e8e14b46a78c971c1e37fc19d82a9219d2b6e3a3852d0e4a0ff41d18707162a2b6c5768b470ef60b14487833b099614d44378eef12052a0e39e85e709a25ac496d868b2bea5b3c541966e9c232c0470982c516022d8c68e86a30e2e0ff41d1870726ca45349ba83771b06333419d80ff2af6571268ec3fd1a3a0ecc5808c4a9a3b0ff41d196f107723844aae8d1d1892) (q (ReplayFast.packedGroup 6 0x48d418982a506ee570a7b6c4cf2c313da67b485f91ed952a616080ff29520d82b88c7310e1e5c428d9c72d23655d6689a9234aeaf1e0438057558e4e1e7a2bcc6f70af21e9249bc72f126d5d4eae292efa22e342296cc4cd25b145161bd816125dd11ae37386db0dc21ba48a2446588d619c42325751a3f207daba7c6b710d6079436a8280ae9b4a2422885b52d094d9e3879366ae8b0e0434f822b10e624842cd81610f161b7c1b043eb8ca6193c1f595caa44b0e9491a81e5244a0a02ba0c22506ad5cfe16a823d06e95cf64638566ae6f1c6ca1557318b8253e2371c8c1124a15ac2b486750dc61e7a8d9c6bb23655cae38780ff05d54eae08894a72755594e2d7869d2581587e1c9961d05924d54b0f92a69d6b1e04b2946ab873a1aaa474c6bb081218744744e998a763ad42998e98ae531c6c018802f05fd10ce39d86c52d4e10cc3275725876e4fd2875c3b72aa5400680084e721d520d641a824cae271bbc3d4570f97ce058c5e8570b82c62f72b84cbe902c62f4ab7ac6eb0ad15b962d3958ea1ff1ab487f56df8f763082b58c43908395a961d19704ad37210c8dc562f889658bab48c3b723f15a361d48baaad1737d45808db48a7714ec0f956898f6a39fab37cbf326422eaa9d2c533274933ee8688f9b04f6430a677ccef074e33ea283d68b0a0d592e48b878aac8f08bcb3e51a1a486164c8d051558b360e0c8aa562d8e561e7a8a0c777058a45048d656218f623152b0dc7bf188d47262d791c8abf70aec1ee55f188aa1612af4c4510b0956be1c6836eaaf71104a4644c38ba2130c482557197560aa45c747ad8de21bbc2ee857d0d161eb2a88c733069a0edc3b686072685526622a85e90af952461db96e4a83b110ca88539d914e225441c846b08ce0fcc33e939ca827166c8f353f9869a1ce43b653d5ad3e03fc2669498a77b0afc3878900a70f071c3e8536781fe5a6a415c4512d9d200610a81c1050e07d2002c801105600129b2c077014d096e12d9480a69304ac0928737283d4d163888790a6270984ace528f829a042a16bc2d706e949467a481991f91483600d91f78032582a89ec0910d4244f2540ca8110a147b68fb886aa3cf133c2e7926ca19f05842c785c529213a9e2cc93869d1b11244724e898fa252043274cc38402330a473c77911cd397e0c5962087ff1a941ff4e51847a57c26c3c7812c95047e02c811e9af30e6472f4d098e5257a266fc781269133461da941c998b1c9cb6f4c698bb25a325fec39723cd2a0e01e94128e3311149fc47078e1a55c231dc2070c750ff61a7973c82c71c1c0b183fd0f7a1eec0f98a830bba4b6c5fe8c690b5a0e0cb9887190d3a1e2c48e8917226a48d416297372d2a348238cc71902c60ff43dd87bd03e62a0c5fe8c690b5a0e0cb988e392e4a3422634cbfd1506058c1fe87bd03e6177496d87bb0e0e1c94162877b16962d94265928d0c3a56bc56e4bfd9506058c1fe87bb0e321c1cb5b96b1219e0e8c34596cf02b62ff434e8aaf070647b49894bfd82c62a0cb5b83a307fa1ef40f9928f0bba4b6c3dd871916463944684838317f92a0e9ea83fd998a058c38c83fd0bba16762f484bc87fb0ff466292db251a16745d583a517fa31422ceccc5251a4b6c541859d07fa1c643a3877b06ee0dfc1bd8c69074a30ccb7a8c5098d331a4b878ce8950716741fe8cc502c61c1c3928747058a1dec5b58b4f0f82132c0f985dd25b64a345b3961b2e7d16761fe8cc502c61cf4b5891510d161b14b67815b2e56315a1fec163198a24d41fe87c10e321d1c182859d19be453438b86a307362a0c5e08cd1185d337e0b18cc5126a5d32662ccc519bd348e1bd837f18f9337e1fe87c11d11334607f957b2cc258d2662d7412bea058a64bd251214e3f5c0cc8f5297fb1c9491a893710e21d4c89742d3a46a48341694937858a5c2c91a49358bba16cc3ac87912e261bbc34594328eb31774340868528661bdc2be416382c61eec61d81632d121c9438381630e322c04162962d07063a9c602453d8b724afa11bc4cb1851058e0b18c3f02c608dc1fe87c1187508de49b84cb046e14f40b18759126a55ec4259135246a30a49478ba0926f08dc29e81630eb21c1c39282c50ef624dcabd884b226a234430e9691074647e461c493782c624d6b7f8bba846f14f40b187590e320c141bb837b06fe08da470c5e123a508de3a3914d198a35e43538e5f046d14f65548163858a1c940b1870719a23a9c3ac871918061c643928707099a16541628c97074a0e8c8fc81610ef65c1c29e87ab0b824d5c462936717f914f634086cd26ca337a0b1c8e119a21d649a28ab30e0e13342c8877b058a11241ce839b155e24dc49a8a9715361a64115964702ca058c29e83a323f22ab430e86b126461f82668c377099a1d643838725058a1dec74693452e0e325cb24837f074623148fc9367229a33446c38e5f1a454d168a68ab29d1b0ddc38c914d1805238638c8aa08eb32c046208e8d268a1c1c5808725058a23847538ab48a7b0cec11587070e4a0b143bd96af0eb20d6c42b853d0a6a21bc18a96a512053a9e266877b02c2592498b964691c3133438c870716021c94162877b194a2c9c11595fb02c22382746cb011d1a46d47534e8d96021c943bd8e8d07320e745b997071b1d4d1658093bd06ee4d141bf914d19b5) (ReplayFast.packedGroup 6 0x4bc24d2c06500c6018402f89a692d725ac54889ff1db22a524cccf1b1f9605e47dc497b827e3fe2149c2bd052525c639e93c292d726944bd899912e2246c0b1896a9473287c0b18a38934b26948e889a5208e0ef411c86cd00c2017c031806523f21eac8ae82a300be002c004939b0bd202c2823c6cd270140c620e852e9f071e7478e4ed98f762a324ffc7172d41192616383452e5112b62a3936885270b044ff40b3808200f4348868b0545022604486a5006a3e0c82380cd2d11022601a8f83019a00d47c180392062411c76c8293011212b48db40898166006c00c808701121924b3d841c852700d47c180392062411c76c82952b460a4c0585689886a128426054a5804a00d4a5242ad84f60ab2b20c215079a0cb2af3c06d00e2044c086871b2bcd58be39f9272abd317fc59c4b0796022c1aaa6c25525c946263979188aa7b0edc93f4e778b7e57a42dd47998f3239dcaa641b7836e0134025882f1046233c0f5953d2789079e0f38116a38b08948e256198daa5862b10c22522f958663a98c549b9b1ec46e655f9828e06d2aefc75118a9576641787f2ab1f0e043c55509899613c2a7dc1472705516606781b4a86711f42df542b8882156a726c1f3183938a67148e4c9c8b11f4ad645a58b4a169c72245f78bee064c09981aa8a8714fc29d8542812701e40618092a8130394a0a424790be0cf20e6c24703994f5635986b9199d4d5601e804105454cfe1c88792a65b1efc6e749ffae5227fa950d5f915694a5e19d8c54a4730b141159704a2ff204c0d451299c3a363c6aa838315e53876894838906f63872894cb7306fa2c72804d009159d42ce39786bd074a575204cc24501310bc61789484a013402470e838b163940261c0837f16e5200e0b088029d7708640fb4eb98e5a18fa75bc21507b93ac616f82e321653abe1da83dc9d0753ac738c4410989206640c8c4696e32dc43dd8b729b83030409c818b035133163d7962094f75a247414a539222294c62387b918a9294e3db96f09223244440c8eaf0f823ae2488cc471d6e3aea40cc1f31cf1200e30e86bb2c5d1e66b728e772b1e168473845ff83e6311a230c7650a1d114e2d093d4882f24443c544158e6650ca0d0c6ef0de206821f0c7110c261e443409508872f1154b0c43938d96113425742498cc22fb2116c6c50e76200a0eac711252d06e61dc85e3251503f626788d311b2230c45a91e70bfe140207dc03129f5001e2308bef000e03f462c8c570b8203ec0b4c391123103f662c84d10f0217040dc81d5223205a40b5822d18ae5cc488c8169132205ac268878128121c4407e422d8b8229ec7588e7503e63154388873701fb516407e870083ab06e462285cd182106e662b85b30372513c91c83650d0a1e5a0dcd44b0b661e64a279239178226544c88aaf17fe30848e180ff0b5651fc1cb96c71715068601f80430a5d03f68bf804301f9001e003846117de4cb4a258c590b822abc5ff81a117b206e438d8bc11842594c48e884d1b821c4c62a41b983aa26444ca84d10372114cbab41d58e6e5daa0dcc169132205ac5ec944b17fe2abc2688eb525d20af41b4836705aa45fc5e094a7080a105c99f8c210712594c62680ff1ffa247c48e88d7109a331418493928343001c5f7912908c23164389976a81fb0b5420a917e800f118462c800701f730bc2e58c44800f11845f78c5914a630bc80480070b8205a44c8899502d6135c011871b03aa03ea003cc5914a6402438d8aaf02d217d42d8800706ee0e2ca1581db1715001e62c8bff0d3a308455785ad09961c2c4ca899102b61e2c48e8921110e203c95080f9000d03ee1c68300800f2abc610815b0e16132c2d68bff0d3a1e2c48e88871242203c95080fb01fa247c41c816b02d2264c4c7872907262e2c04881a1071a024438d8775285657640e381d51206444c1248023037208b406283e1000e20621c9c2c907264d52950c4f103460fcc0489716a013308455785ad09961c2c39481690eea04445e080ff201216c42bb8bff0d3a594c48e88872c6a13b462a84f90e2651645ec812d254140265578bc10712308407f8169022216b480183652011294e4c889950b82577c1d78a52a5af30bc2ea8c1094a731645ec85c125ae1c6c1c682c92d960dcca38868d0d2200f402184af14a54b5e61785c1267e51cc3ba85d5132a26446108bff155e2f0460894712bbe132cb2982bf2c820f0c48e963b0de21bdc3d78c4d25ae3152950cec30e0d45fe37c917e94d34a840544a5394d21754529576b8f5e3152804c79d20115da63a282d10e015cc639b94098f6e3152219c71308654d4eb0686a70cc250bcad244338cc210ca230cbef07662fbcb5b84612e6217046178c45184224d462b8aaf2812313438585ad25164fd43d49301174e2f6437b837703ca5ce48d98bff11a61a749a957318b9230ba230d7311821117e230845f11c95d9e18681eaa65303949945537808654dabb2cc3d0b8e3172ad7c2c92b5d3dae8738f6b032e4022bb1c5c30ad14bb61bf92eca43b48748d9576182924e0abafd0ed2006138c87a52258d7a48929b0d3612581497e3bc84cd0e1e497abaec69f07161e2abadc3a7105949fe2f087a8892b112c8f3927f0929586636584ae9d47086c15d456f8ba2133c751856f06c624a433bc6770f3d570e1d282c52372))))) (q (q (q (ReplayFast.packedGroup 6 0x532c9ee812502561484a0f4991801246448c9498780fa547a4b5c00922952596004941c812f0914ac880968acb133439586b3074e57943769443125247cc3cf856506c5255e09d82e3067925561f1842707f1253e31487009297009405d87ca928356b404e826329a9235603580690cd5208639186b50812195c3f4c63d0e0b2354248464980121bdc3b4956f044a4b8a319c32d26c60cc22d1caa9183616b461f44f38baa30a2275c13f0bfa06b220dc4470d6a1242149c205061a0d04a87811c850709f413d90c683c73e647cb82791f3905d6157935d05324664ac940ad8d3608a4154824a812b05841b0408f803605d2032cc4b17aa0e9c5f54063826e046202fc23b015a023a019c4f30dba13aa018c239053500be00480d9011a48043b5402d8d924fccb0694812c11003e004803f2441003618594ba80171a043468270801318cc007871b12d6017c016800d006200cc031800913aa19248e8863525e607d45008a2513660aec51a82a9001628dc330894117da02440f28f56801718cc0048a350f764152004c00f00664bcc00780310066503482a80091386002c3dd89c48017003c32489af058a00c4019871b0c6a195431990550eea25ac4d68661137d0026004800b20aa003c38d80310066018c0328649005e1eec3df8c470c6a19aca20841a805f18cc52e400ba0aa252c76c8a9080132554007871b129648641a880090526255c51091d114961f5c54640098d021ccc3d383a3001e41541c0896512aa18cc38d802f001600240188351244e0be43b582bd02da0f141e396bf10e247cc41c8843124602544a787bf0b461c14ac74095801e486482a838112aa08bc16d802f005a261c52388f3055207840f18283049a092c0e880bb00ee20843f4809524964d1c5334987801e1c6c8e88a02929f255482a8381001e489c15e96bf10e2235c32a87332432253c30e86bd10d638345089273140d253e4aa8661150a1f5c4a74955a0aa003c38d894b12d600c401989eb0c9250348e892f313a21a0434a89d7135248c416289e307021eec4f289552b9a1c2c2d496a492cb003c01880330d2a5032382c0310066003c38d86350caa415436f87052d7e315443892190cc2235c50c886b150918ce4dd800f934a003c4b28031006618d4a2a863292cb269400791f9001a00cc03180650cd62a54ae686812d0d003e4d289ff076e0ecc0078965151e28e45304965934a003c1d9899112ca1eec51b49659322267c0078a0b074626944c38965141a1efc3dd8c4708362a1a4cfc00f132225ac4ff89cb13d1003e02f8065130e003c262495f8e1a3fe2007ca0b134a0ecc1d18991130e106c007895f14ca267c9cd8a44933f27fc4cf81e50e5e1adc4b282bf130e1dd43868a0d144e28ac51684cb2d3928361be936d258a21c436a912e941726941d983b7074626444c3896513fe25ac50f89d114020b049b687bf0f7621bc5088a1b0836003c5058a132d2a28327fcc37d2e412a56018803300c601947fc86a70cd618ca532c05f00ca261c22e84c093971eec4f249a592962a344d2891f114a27fc54a869712d627ac35b803100661eec5488ff90e26272c31a82a9147b195436b49a5929625945468a65134a28f4a4989cb046a0e3c35394b2a92727fc4a58a9529264c924d2c94b13fe2a5434b870d06fa524c3c54987930e2692ad1c6cb2785261e4c890552b4650fc3df898692bf25ac4af55a3a0aa568c3df87bb24e6311aad1c0310066018c03286ef0e7619ac31a546d8f7e1ef462a40618e5e5752007c73324e60194007841b083a0184005953d0bc2151ca36441b92d6003400780652d22106cadc52298e7e0eec914549393fe252c54a85ad12ad26964a589a4a7871cfc1db87a6a68f062c0bb8f34a58b08bc9124a5d946a315450c816314b9492e017802d248148c64b5822f045626a2896c1e5236519fe3bc867e88374b6c2f0841a94eb112c8d8969e94e31654b60494b93fe252c4cf4a6782f23ed2528c7110f2527e6388937492971ec44a549db81fe58d24a5c94b14b925564b589da9297252c50c864913f2255448b913512d6278c4a58a1914a228d4662896b001a00c40198063120e07dc38986610c6929461d4936c92ab252c50c870b198a48644fc89550b521a74992878b13860df4ab18a3492ab291c662494b998a25ac4f186c10756252c395802f0062255448b8925226a1e7c00382c526da5afc4fc8377249525564aa938d14a126b6017803106ee492c4d649bb805e00c438d838d2259252e538894b13760afc4b249bb929627e42c984cd0f5e1c2c4dd932518aa29467fc89c293770c143958777123a4d1c99185d30ba225ac0068a5114ce4b14542494b8e16252c4dd869f24622c048db859314e948c69e1838d24614f0e38d802f006244b4918c7af146d26ee38d802f0062315458089bb225a28d24ddc399071a26ca4a5c72b060a1c2c4b5802f0062489c1a882bd05920be41bb839912964f0c4d489b3137648c411784cd0cde5c129e1c70b0d3e46dc51a494b8b2616b44a54a47948e4e6e38991d092d7264482a87b112d548e638d83510ed5474601880330d4a18da7fcc03100663fe28dbc3a7070248e28a0c72b228141564ff899e9e9f3f4c7a7817f20a9457630387a492d725ac8ac89a48ad3524c2b450479faa5a0c82b4ff98e26) (ReplayFast.packedGroup 6 0x262c27883770dba0e644ce81a5127e27b43868591258224744a48a288b231a5c51941a5931613c436e8399133a0ddc0d2893d0e1a1644426891d0f161a5c4a941a5931613c436e8399133a0ddc012802712c61644428884d101e22a448e81a525821a5c53c802b004e18140198a5a8dbb13c41bb83a1133a256436e822b045228c44e991590f6628ea36ec69f06a21c6c0128029049e20dc4198839237644d448f878b0db21b7c36e835b074620348ac87330f4e1dac35786550c7e077c9fb883b0f7e27741d28a0e907727841d28a16901b203453f87bf151520363d987b114f11b7651887bf14651646386859089e30ddc4fc839b072213c44068377004a00a40158a3f128e26dc36e8a28901b27e4014802b101a288c49f89ed13621c3c4a4913c901b27e401280290056009c41d870f05822524175883710a222a4019880d128a24ec350822b049d203644980250056203423289b4901b009c012880d034a00a4015913d0c0a290a41dc025005200ac4f7893d13561b7611591131076225c23244f193f21c4494484f113ea27cc49e86dd13d913c60128029004e25fc2788a5b128e26dc514869b045605841279645034513c6014802b004e133438784f11156214c17582c112dd25fe0128029137228bc52b8a6f0d3608ac387824f129220da4bcc7330ed925d606984c092d301fc0b6495d8876130220dc89d0835252601480271d391b76012802702c21b748b981a291671c4c3b444ef8d7210242ea88b288d311a44ce8997129225744d1898b0efe50fc8ac87330e2648ac3b4876b0a62153c2a3835126121084075897f004e13bc52789d9141210240f28fe889df1cb43ba861d0056009c38584cb09de228446882bd0e0225a450282bf13e125a6012802b004e10248078f2108f24b724aec98f1346199c389898b0d6250fc5398421139a25d42ee873322b21c4c3ba8979266a1db41a6897f12d225744c189630e5a10240f284cf0e1a0afca7349798b821954298897f12f2102426588b2939b1ccca1f877f0e26195434b89cd139e25fc2048974939f5634014802b004e3f7c315900e81d703acb0149cda6860ecc1db83a30e66456499a876d06720f2c30d8587139a25a45468962939b009c4e789cd13a61c3415f837d082d2a3615f91ee94e71ccca1f877f0a8e289c2f084d324aa4d2252fc7130a8e1cdc3b4876d0cd20d341aa8a5f096e33ba52fc7370a8e48f2524c775099a4af49214a4186721dc24fdc3ab151925263d8898e91231cdcb2846958bb2186a2c8c029004e0df4af544698b221c5c95f96ff25924dd42d989fb1492297c2348a728b2300a4015802713f257d45208591129226e495f914d2dfe161c1bb839113ea295c89e8a2f0e1e2134af54591abea29044fc87110b225bfc0128027127a27cc8a683770722281c0b089ec8b2311a4012802b136e251c3508385229a3a9c1c888911452230489a822b229d11a62248025005616443879171114e228444a88c108d21a54350879312760e44b2489b0948355cc014802714824afc8a696ff0b0e0ddc1c889ef147e288c16084cd0e1e59acb3082eaa2e7203426688872cd51b7636f86dd004a009c0b081a3293a202a8b8c4cd2cd545a61759247049d3a76443884d2cd61bac175489b8e5a102435d85cf0896133c44d84909c5338a42d28e9c80130024a9b516780125aaa8abc00928e14556004964ea2970024ae8512f8012498207bc00901ed441e0049156a20b0024904510380125612880c0092af143ae0049200a0ab0024a6d408d801202327fcc00922053e760049428921300244844f9980124ac27cbc00924d538be0048e2e9eaf00249054ed980124412726c0092385113e004844e9c1b00248804ded801245c26cec00922e533be0049166804700240114073801201ca54ac6f90ed92a360f28a8c952333bc1d583a91b392a3e3bf96d2951b46cc8df8d0883f707ec98482190ee12a1e36686c503ed2a1648d975094f7002422091f494cf04d408b4a6588f2075ca6941d9abce01b40ec811294c305848aa4a5d8eea441a525c77925b1025e1048096855b02fc1564a478d3e46da4afc2c112bd17de06085f6948b331453d44958b9e12522b7c7290add28e609f81ae946f07ccb4544c38e52130a51ac7792c8d28b638591a080c30e9403049b38b4226ca515c6fb2b19289e39e953c8b4b163c2d243eb8d160faa49bc3a5126d27fe38789fe820304c408049a581be269222bc0cd2821017e22b805e92e3179c4b84a258e7a49fa510c73f21d50e5e2f48396943f02ec9b249d58772275250dc71b25f1286638d92e894271c6ca2842fb8e360bea044c037011128463bd96268e0f1dd4383463b885618ea1b5c08b06d5282e39396ee940f166497f4a03a2765702500c7771bd90c0638d830093ff0b04b8a49eb8e1e4e4a4f4c7792e0d116e342845a93cb1de4b3e49e3888645a24ebc3e527d9118e34c846293ab08c48f849d180121114111920a84b70bdc12d410181ba04024e5c64724c5271612e959c93870e2c1c38af2937f4decb2f49bb9c9a311a33ec67d0cf61de426692d92de526ce38793a6935f1ed462349ad932a1ee44c448498406212415649a98dde1bc42954325864a1c024d2c18129790bfe38d82fe933f267c29d8c470a6630c24cfcc1d183214e461145218292)) (q (ReplayFast.packedGroup 6 0x29561a8942d05f256349994a4f95561ee45574a4d9ece40140c590a0948732041d38c92948301ac03882ba947f09145c8467f86fe19fa519cdc9074e3ab2514c7b91be9171e9428e168b87171c62085c31869171e2e585c71851287639b96bb0ed126ae343868126a923ce1d38bac8dd70ea41d28bde8dbf173449486df13f24454ae28b7c8dbf1734495888711e61bac36f82bf250a36449b48531257e161c6ee9131161523ce4fc8a1d0b9a24ac42688870e2226ac9b488f30a621a8c8a692bf06ee161c6ee8a41161526ae51189ab250a2fb24d5d2850b9a24b45ff88431bc63644b3b87b91355288e39a87110d46225c330834d25990c4e395831293574a146f3915919e117362e689ab13f228a24d5c9ab0b9a28cc1608a2294674a145198de6944726ac2e68a231466394a511ca17144626ac2e68a332b8a21bc426888706f21c4435192bf149a161c71d8b270e6e28fc6d58a4326d1293659389b31c6128feae2886f10b2213444383790e221a8c8a692bf223e161c5938a3f0eda290e2988e31148303fcb959379006528fe526872f06720f0c1e7896b126e0c4c68581df2d8928ce39996b30a7928c60df8636944726ac94285cd142e27e47258de31c9e0de48ac86cb1a0a573451482a9076e39249628da89357285c4d58a2317f528a616d86c7145d288e3dc95c510de21344438b231c5a0de416087110b4203fc4ff972b13660ce40e38e390e6e1a8c51949ab97f64a143dc8de491e71c441c889aa8b9b2fec50b87110efa288c1bc822b2b8a21c441c88430b9a38845148e2322b21ccc67f82a911e602b40ef81c70fa2198470f92251b464da41a683b7065a1ea48c894cc94531ee471045cd942e288cae288730fa61c4451497530b9a1ee441d8a311c72313472092d319bd28a65148bfe9463433c5914a29ab8a21bc426888706f20b043888a310e6e28a435192bf0b0e2c9c71880ff147727fcb958339038e28ce3b686370a620fcc0194a318d6a1a6cae28871114a235c3888a312456195436b82a9146645641db8d0323f244446834a338caa38ec88886611ca528c6ae2886f116221c441c837913f228a46d58e3b0e6228cc7298a311a1602b433093869467172420491391c6128c616d86c9145f1cd43308e8894531ad48ac8b990d36571443888a510720de415480ad0dae071c32a87d094474a145f04a1da50a323a50bc9f916f9283e32a8a40941327e45c04a05803e008416c435d958e2b045678abb06ba2ae24fbc22b2b8a46b469d467f84561a8433f49f59b220afc6a349f38ace11245f049f19b420afc6aa49ef857e31fa4f6ccdd03ca34c24f3c391179127861c88be493bb0584525972293b31c3c22949d38e52174433e49cfa16243541718ffc939b292c46240fd8e62079420480fd2365272638d83470ed527061dd93f4937b0ecc51249b98042007426d49b7858e0d1c17f49b58d7a5b0a4d8c1f5042e08643b549abadc6514a4d1c06f25f5267610f822505fd265e05582b12ab9260e118936e92ff088410e826892df079c17d82cb03e9258e06e94bc92b35354a9c4953804a030c3ef494d8c3a10248e7416781c2059a4a4c7130e01251e35395a483cf0b1c17d4005804e04e406287ca8007080c00287f1014e000400181e6928b0544a8b493f81c213e408c493d87524e5a49dc3d704360bea473c315022a47722c4c23907620a7a1aec72b06ba1f4c2e387770b1213342b386750cf21e7c9de892886bb1ee43d9835d18ad225e39a866111271c4c3b54677886a1284abe4363858a05841b1435d86ba4afa1afc16125d90d7644988970e2219dc3dc835d06be1aa499f8df686bf17d42af85b886bb225c2fa87b91126157c1ae89f91c224fba1aec5c70f72161c449889713f217d4439855f06ba05847088c6f2b8a2bc21aec92f10e60d74375835e912f19dc3db8c22912719dc3dc87b31cfd19de2fa855f0b7645342fa855f0cee16ec371c7b907222fba36cc3910736354233bc6770f7221cc2af81610db21b8c16086e587362bc2371c37706b608ac1ce8c6e8db317d42dd46778bea157c2dd86770b8e13342c386e311421b941c88893125e20ec5f685870f6e1ee444b8c5519f22c5c360839b0f3e354436c872b01fe366c276853126d1225e62a839b073a00b2449c7b30f72385241dc6b92ea91b962c384cd0b8e24bc439835f06ee19de2fa855f0ad345342dd435f8ad20d7c3728676906f2284425870f01fe27fca1d84ec901b0e4489146dd8b825c922c8c2132ce513c622184c688cb024444a88392c661192175c4ed26ae17ec0cf424f8ef23a320d2c3b3266251e20d1c98b08d213c41bb81a5071e0e340d18a7d1392093c2c882eb1439164601580250052009c1a68739059e241c1d79481066244fc7f08f131fba12042df42eb93922a2401487b9152645641d9947913ce1b2c056822903ca295441b883311ce46ec53b91b32d6e29b2127c69b1511068e0d186970d3e27020d1c24f05d6068c4fb870d258224744a48a5885d724ec49e93250e1a24744a489468347068c408892325821e2c38589f28347258c01380250346056c014870d25822474426894905d60afc3d98a632716285a127c7bf004a00a401389f7137a25343869325123e24744908839109a203c12780ad05d6068c11389dd057a056c1d88374834b) (ReplayFast.packedGroup 6 0x1c44504822b176e30841608a5f184e29cc60e84ad0a8e2f3c3b6970d07a221c434a8c1b0d4616642324a7380c230844fc914d06ee19d416c839b176e0b0452f87b9184d297e8ac85972d6e28946038c1b13c23072504c06114110b6603089f9170245341c88061058619d416c8be507460e6c5db8c21184e0b048ac87d717390b6639b8711229a0f0c3b6854700c20e444fc8a7305b229dc6fa42d98e6e1c448a683c30eda151c030839b05b235a4508c7b91ac90b6603082d90cea08ac8a6837705860e8cae288711072444c0e382c10e6e1c441e1876d0a8e4ae422e806107360e4473a87d70d4614f431b8d171d6a100c1da8a048ceb018455242c380c22a94161867500c22fe233ac0612ae619d460e82d98f7230820e2c1c50482005c16c4a019cde1ee4735467580c219d42cb8c268ceb55cc0308c1d00c230844fc914d06ee018438892890cea0b0450891591402306a508ccb51ce6395c11581612b6e433a500cc0713c3058435a90cf0896231c46591f314220d841178c628ceb01844f0914c88c755cc51442c380c245341cd8bb6849308ac427884b10a220e489a880f20d6571416182a507464a8a030c2490bea018439b914d07360e444fc87110efa118a124c0610e6e45341cd839113f21c443be86750492118e35192bf223e16e42688eb510aa5da4b059629223212f2124d14d07360e445d886a3095a45341c893450b0e092415f8bc884931cdc2318061095a1c442a3876d067245341e18a2507a21a54500839106ee27ac427889504923784702886d1bd628ee2ef8a5e84931cdc38885470eda0ce48a6837700c212b41e18a2507a21a545008391049228c45118bec849345341bb87370e22151c3b6833908c6018425683c3144a0f4434a8a0113d6212c46080ff05e20e444fc824914e21704ad68f830122297c6ed4a018e1e45341cd839106ee27e4388877d163a2c4c57a8777099a0afc39586a3223e288c42a8bed1292187496e86ed0c6e214cb68467580c21cdc388877d0cea12b491685470eda0d4c1aa92bf0c12110c91e93490086298c51184d28d2b16cc34a49bf84561b8c69d8d7b2e1a1a8c56d46e381221a6c22491a32c9119d68a6839b177a2aac03086750a7919e62ca87728ceb228c35180611446118c11580ff09a201842318737229a0e6c1c889f90e221df45fd8c43223e252430e885526d25ad4bb485311896582cb43962907e644640198c0d1402229a287c2bf1b3101868a683912ae601842878bea8acf5bf48a6450f80c21c449449573186e143c03086a9268a161cab98737229a0e6c1bb87110ee62ef2287c0612ae62aaa030c061155e01848a68391153e118c34d80610e224a248a6839b13f21dec115850f0b2e2aa4551969f0896231cb2b8aad0d8a28ba287c0612ae6293c55a4453808208640394061a29a0e6c231839108a6143c5e08bb107860d3419c86750ace47e45d786b7055201845df46758f722f1a287c4530e2245341cd87370d524d142c3928908c60e441bb877d24e22f045dd8bb1099a1ee434d865502c2143c4388873114a1f4c2b686750dae0aa45e38567a2b22e4a287c16104561cdc3b6835f06c20e8c15e8bc70a1e1ea2229c6a9268a114c37187b90e224a2461d42e9a6f25caa124c7110ee6133407f870f142e0ba442588c10ace19e492f872704911b8e8a683770b0e1c4439b87730dc5114e4df87112512118c8a6839108a528c630e8339069a497c3978da0942f03fc387871124e21da419c8531150227aa229c70f0e6e2fd45f48bef22b2165c34d8b9717c61adc15484532d3e14c44638769114a28f24dfc6a9268a161c38892890e6e45341bb877d0ee626fc50b915917a64da41a683b723f21ea42888509065a5da48e64a178ee631024dfc711229a0ddc39b86a9268a161c3b99289137e31048ac8ba0937f1cdc16080ff246a21bc443884d1475118e4fc914d0722118c5bd48e7857e4622231d2bf14fe45344fc871108c64a2454b85870e6e0ddc5c28773858213340b0949d106d118e50b92bf0b0e1a8c39b911f14fe45341cd839113f21c443be877311ce16cc2688eb510aa4da4b5a97690a625a1cb0583f3003626fc88c846315162b3a231c0ff0066229c44a846317221ee45c544639996118c65348e78b0e29fc39b89f90e2216e42568c8515761334b2488c1106d1dce3518737223e4afc8a6839b072227e4388877d060a21544a48eb525ba16e431785470ee61db242aca052c16100c51847738caa0c145118a7f05821cdc8a6839b0efa1c44b3292bf06ee27e419c835507860f44a9487730b721344b5b8b91074e2a2c39580ff13d6401c7e6884b0c0a21544738cc88ee7288c53f82c10ef61a8c39b911f257e1c3c8a6837713f21c443be85b3144a1dcc5678cc719a627ac266861d0e5e4c2a3b9c30505820e9c39593d518ea24ac3cf85c114be4d243b94c75909a27ac5628ac90c3a292a53fd14d073629fa637c7b91a9d2c8e3dc8bbc958f132cb2c950895271ee46434a8d8f722b1a545cac70f722b2a544c7b9195929fe4fc8b7694fb1ee463a4a799686174459a4a778f7237da539ccad0f7232c2537c6b70d6a1ac46874a6d832e06447eb4a63896e12d403944af8d0a1a0401e8043095d296e72c8c3694b32afc5678acb15822b1455d86b30e564a9252bc4f31815))) (q (q (ReplayFast.packedGroup 6 0x1dec95f914d067201841cd8377178e1c3c4ff884b10a2214c89a88a906c2058436f85b3186a1c3c265873113665ba437646df9d425cbc745861d0e5a1bb22b2c42305b219cc95f914d069a0ce4030839b06ee1c441d387b92e1a21bc42689ff177a0c562c392c90b6626fc6ac933d1ab50b66211822b0d3619cc8a692bf0f1e0d34030839b06ee27e438886df153a20d418a8aef15e60b6430e86b92b764b242d9887115ca093c575431586721c4455a870f058a161c35983a70f721cacadd886f23e6221c426885912620b9c18a879f038e18dc1f985651692132c27c84e88acb0b14115869b0ef61874991856509962d142d98b468dbf108c115869b0ce61dec8a683cf07860d3419c806107360ddc38891590e6657343d491f90d96170453f86df15fa2b845818ad30996253438782c10c3a1cb457b88ef251228d457f46df8dbe2a624f0c61d0e5a14cc26588af8812240445791a68dbf0b143bd82a9074a24dc91a8eeb15de2d24b88886e8ce7108c8a683c3069a0ce41bb89f913ee1b7c3398b4315f645648fc8ad7126e2cea36fcc81196a45648fc8c63126e32ba339c9f708464afc2c3834d00c245341cd8377045619cc36f8e6915aa39cc9db816114ee0d8471888732ae61f4cbb18e788dbf19cc211914d079e0f0c1a6833900c20e6c1bb89f922b257348fc86cb0dbe55cc4f28d371b6a36cc6d682c113c1279616289e51a2a34344f08d1693cb08ac34d82a9074a24dc91a8eeb1cda39544f288708dbf1b7c6d28e2b126e340236fc22b0dbe0b045028a01179d281668a8af91a2528061d287d68dbf34dc67082c514b519ce8a6839b176e1c4494492bf0b66108c4fb914d0b0e0f0c1608a010dbe57143eb8871112a21b461391590e6619cc6864a01869a108c4fb8bcf074a309c8ac8b9c93ef108c8a692bf0b0e0d34030839b07220ddc4fc89f7074e290c57d8db11a6e08ac16089051b6616cc3dc8db4920b05841b08875120927de030834d13da2a04359879b08464afc8a6839b13f227dc5738ac12b8a1ee48f98b39126216cc3cf8a79166d27de4f686b308464afc030914d07361c4450289f71ac63994ae287b90c3a21c4731936b259216cc71284491cc127de2118a050456453495f878f0b0e0d341cd83770e224cf450889f7140221c496484651c4d28465028423229a4afc3c7858707360ddc38885b325121b7c508822b15b65712502c06108464afc2c3914d06ee27e4654933d195616cc54449f59f76414c0c58f3a93db45341cd89f900c20d3495f878f106b1c444fa4423a29a4afc3c783cf078601841cd839113f21c443be8423161e324c41a89ed1bf527d63308a2f25aa18bc36392ca93db37dc6f884638b0e118c4f68df288c727c42318ddc93e3133c51149efaaee23a24f6c5b3145120d61a68d951be237dc8ac87332b9a47e467a93090d962fb40f282a91bd2447c2048a052169108e95f8587229a0bc41e883cf07860d3419c806107360e441bb89f913e2456439995cd23f24c2435786cb17da20d4387842316222af457a8b1715322c34265872d05520afc0f284091dca539a211c70f17da03fc2118d9b1c024c6467c932f1bde079426589f4884703fc5f684231b2e325467b81e505523f8a211c0ff0e1e2fb4265872d13da108c1548c7f13de32440f289f588123b1ca73442397da3fb47f1827f03ca3dec6c9842308123fba4f6c4cb19da33cc15f89eb142e213c32a965c906b2b8c6368d4b1aa233746a489ed0d3608a415491b321263f8c469818b106927c68a692bf0b0e01841cd839113f227d44f88d5515c631b46a58d510996288c6a685b318dd288e048869b0ba246924f8c9f508ba0d3419c8061229a0e6c1c883770e1e321c4f88777191e366c700931914461cac26589eb2d922fb24f8cc8713ea117495f834d067201848a6839b07220ddc70189f113d6288c4288bed115228c44d98e0b0b66384a647cc8713ea117495f834d067201848a6839106ee323c6cb872b057e288c5f6861d24be37f42d98ca6991f321c8a682f107860d3419c839106ee323c4f3c2bf13cd321e38789f508ba4afc1a68061229a0e4458e8b1115ea2c5c3bb84cb057e288c5f6963b118a1ee458a85b3162631de2e8884493eb45341c889f5163a2c2c63b8b1693eb45341c8839b00c20d34643833906ee32ec4fa8d9b1c024c646f289eb2ae621446568e0e9977380c4f88de713d655cc4288e13195b22a44d949f580c245341c889f51bbe55cc653c7b91bfd27d68a682f107860d3419c839b07220ddc64789f52ae61ee42874c8f8e52132c3bb80ff0e1e27ac42588ad11a218747678bed0f3a4b3a643cd551a8e3544ab98c6e98ef55cc63ac7b9162931960e181f88dbf45341cd86df1aad28169318a05083d318661d816117dd2fee0b08bd2965b4a845fa4af9899e29da56ac2c1058a3512545c22f12992a0639587270e5236ea53fcb2d15aa24dc57c4a7782c256dcb074a73997624dc6324a5f98c231dc635893718d927be16089ee94b724dc1d28d850fae2bba287c2c10a1d282615492c48d2b05fc0bc8fcc8ceb032c03945c395565c745f544ad8b86296c62542d98dca2bcc3dc8aec85870b0c7b98f2703063d02161c2c3211a06647e042c382fe061c80a406180c245341c88be505b219d416180610e6e45341cd837713f2) (ReplayFast.packedGroup 6 0x68c1cd839113f20a1c2d98a9b051e31b44f88d4c851f2ddc3718bba850f45341cd8bbc83e34afc9b480950e724ae403085f50aaa27e4036913b03e20aec8a6839b00660e4414384ad02e217bc3dc8c7d1aaa4a8467582a920dd0a1e8a6878f26d2025439c92b900c217d42aa815513f201b489d81f105760f740a5871100660e6c1c8877d25120e8c1438333057a2e4c3dc8c7d1aaa2bcc3eb8d5e850f520419192de83e34da404a8739257201842aa814b02aa1c4402c914d073627e43be83b507ba0cb435192bf29020a1c0f8828f0c6e2644349840308b216e20d1d14d07362edc019809500c245341c889f90e22068c5878ac1166a2d0c34d822b257e225c3598587167618743dc8b39259216cc58f8b3714f2133c12784492e79068e0198061229a0e444fc81a31be2324c6fd8463257d0aae0b0856e834727e45c08033184e025403081a3257e225c732861d05b239842d982aa85b31acc33f8e252ae60aae3dc8e628347228c8a68377058208ac48287b9183a57d460d4033984200cc8a6839b178100ce0d1877b0066025403089f90e220b0438782ab11460b646458cd7197a1ce439484cb112e20dcb0a8cce85b30aac451870f03460b043bd8033012a01848a6837704560b646ea8dbd0e52132c48292bf112e37146e885b30c3a372c65688f085b3068c38882ab114600cc04a8061229a0e6c1bb93690e7248ac29893b30ee60b6408b8c5885b33a1c95f92890b66280a08bc22b01fe1c3c160877b09961ca441b84ed226a22b446888ab2b8a0d84282861f0c423b2c429815f02ba1e74b95850323fa00a4b2d811685571c3c0d182c10ef600cc04a8061229a0e6c4fc8711160a2db45658b4b26d248ac26587290d464afc44b85310caa161c5b2861d2c7623bc478886f11ae22a4ae2893309d20e8c0ef83f327920b44b4341a3806602548a683910b8e366c44b93690a6245341c880611c021ca46fb84cb0db21c3c58b80ff0eee2fb430e81a3057a1c44915865526d214c439c80950efa4afc2c384ed114e235c49981df066650949e441a38e1e234445092bf0b0e13b2019c09500c245341cd839106ee1c4498c80330b8e2c5c6fb86d91c021ddc39580ff0e1e132c44b8bed0c3a234442588a12e56071c35192bf0c6e161cb214033a29a0e6c04a806106ee27e40198d691b1631e46b886e5074e56ec0b991f31aee24c40d188971b09068e41d85cb257e16cc6bf4033a29a0e441cd9319012a01841bb89f90e2230840d18b4b1d2e14dc07f83a70e5621bc8f98887109a24c4b9581c70d464afc44b86370b0e3a4c1f9861d107600cc52585f91d0e16cc74741a398b227e48a68377012a3084265870f112e313430e914104562e2a04ac061229a0e6c1bb89f90e220ce41a683c3257e161c3c7842303460aac17882c505b202546c58c791ae21b941d3872b045656ec99e887110de47cc6bb883910b224c42d99289062635fc6ae85cb222624f441d8cc285b3108c4fc914d06ee0e6c0308339069a4afc0d183c30b0e0aac17882c5167a399c6588e81045656ec1d3890523e639bc49885b313da39d462685cb10750256387809516da2b2c5a5822b0996450430e883516c9025638782c50ef627fc425885110a644d4454853709961cc41ae86ed05b216cc33d95bb012a3a9229bccbd2b763a5a1aed1350e1e0b14265873113660b64add8eb285e3161c6ea8b051b6e322c6de8d4113fe08ac1608851120a22a46e289b30b66372a155d15923f22f6499782ab16ca39ec6908d8513fe528c91a42ab858a1dec30e893715ba346468d8ce713fe132c387930a8347108c3bd914d257e1e3c2c382f107860d3419c806107360ddc4fc87110ce6068c155870f05820d748ac873323f214dc55d8c83191227fc26596688a6f29cc26587310a6e2b246339759106d14de160870f0ef6187449b88d1106e2ada1aec2c10b0e14dc2b2835d197e2b0c1d3872b01fe3b3c92f435d899a157c160870f0e221cc416c884b13fe2b3c1d385d106ba4b2452c45658582323455d8c8313a6241229bc537191a32142d98a928a6f14dc65f8cb70b661ee465c453785821c3c265873105b2212c4ff8acf158a16cc54642d98ef644d4468867b0c3a46b441a8cd28557068c21192bf0b0e45341e1834d067201841cd839106ee27e46358c7115720aac63e83a7267a31cc2d98a7c855745648fc8a5e834719cc211877b257e161c8a682f107a20f3c1e1834d067201841cd83770e221d1c34d822b05b20aac8ac87332b9a1ea48fc86cb0b82068c29b85651a7234fc69a894d1a664a244018d3a8acb2e4c8fc8937177d14de8fc87330ef6161c388870f13fe0b0407f8773109e212c42888d7226a22a42b29235173e132c39889b32a1213b4468842d0a6e18747648ec513be3a7a2b2cbd10e66161c26589b3142e19542b28dc3222236ba2b2c5b317a90aae16c8423045619cc8a692bf0b0e0bc41e883cf069a0ce4030839b06ee159436f89ff0582212c4288853226a22a41b08161055636fc6e389b30b66373a155c2c10ef62f4407f870f099626cca8487292cd61bb4276861d1d923b14216853705561b543ee8ed50cc2285236fc5871a8a26fc36f8d3a937f1b8c69987b92ae634f236fc5b30f7234f22b2d14d257e1e3c1a68061073627e441a856508460b1416c822b0ce6)) (q (ReplayFast.packedGroup 6 0x6fe31b9687003a06fc9e041c58e6607145c2867916ed071639981c502c20d7c43987d326ae170490a84c4838b07146ba8d3b1aee282467141c5ab8a44d411b8836822f4afc08b85b883474afc019815f076e025439987110eda4564030914d07360e444fc81a325221ccc388877d0f1e45740e485ed0b72113434981c50e020ffc23b84db003a5a1a0e4c5710ae61c040e2869283470254019873302be0edc8a6815d24e219548ac83770d8a2e745e7923510e2235c4358c1e82bf0254019873325721c443b6915900c227e4ae687a90d024d14303913b0aaa01b40aa95fa82bb45341c88be5229a0e441cd8bb10e1e025438880330e661db429892b924e24564030914d072227e495f88970cd2161c5f6815d2ae644ec2aa82bb02aa0f741d183b7153e03fc5f384cb09da229c4218bef16f62f24b3b8b9682bb0254019873324e21c443b680611406045e95f86a3012a00cc39992b900c245341cd839113f21c443be89352a22215438092dd13725a1a019d14d07220ddc4fc87110066068c0f8870f050e03fc08b815d0392072c0af8c9f1bce1a6c04885ab0d464afc2d98e13273a4e920afc1cb2bea057a0e5c117229a0e445f4815d039607240d184cb022e0a1c8a683910b2a17444f988c50eee068c0ae84cb022e07c414380ff0e1e02548a683910e22221c276853126d21db439a8bed13ce58ea0e5c1c90346045c0f8828701fe45341c8837713f2327c6f38e0b01222cb450341c9822e45341c88bf52ae6057e08b80330f72159a0aed14d0722045c0308be6822f228c388914d06ee0e6c04a81a303e20a1c0af81c90492045c39a87390066132c030815d2592072c115870f2bea2f4c61c861d2281045e265876d106e14c49d991352e1a045a124c711229a0ddc0308033034607c4143815d2592057c0e481cb2bea30a20e5c22b058216543b986e3120a1c7439a8e370c3a27720e4c71102ba4b240f882c10ef6068c143870f00c245341bb89f9039232842d595f5196e13343b9964914ee1c7498b41c982be05740f882c10ef6068c14380ff0e1e02548a6837713f21c4426587290d464afc44b85870b660724660861d11a22b1c42582e883931ca416085d10cfa24120afc15d03e20b040d182870e1e025403089f902be32fc2658711259232943bd92bf112e16cc6698cc72c762314b24415f8e22057496481f105820a1c0d18033012a45341bb822b02be1a8c95f88970b0e16cc0e48e471ca6187439689dc83930b043bd80ff0e1e1b8c1248ea12e56187439681c705b1057e0308c3482bb01841478c35051e0a1c0f881a3012a45341bb871102ba225c756872d05cd0576178822b0346132c14781f105821dec14380ff0e1e0254030914d07360ddc2d08533274a22844559135115a214cae2836113fe5cac0e4815f02ba00a40e5831511a2141430e861f0f8a217c1ae873518a50d7638887470efa1db495c96650aaa04bc0a5834106163b0a18ac3a3012a01844fc87110e8e1c74398876d257244ec2aa806d025e05541a083dd10be0aec43b827507590bc60d184cb051e07c4160877b050e03fc387809513f233342d093a511420c5439682f0862b234430e82f1912e334a147c03313f21ee45c38287051e068c0f88095229a0e6c1bb871105e20c149b487390a624ecc451811685e3025444b8711229a0ddc0d181f1050e0a3c178822b0e52132c160870f1b9228ccadd81732d5e21c474d89292512173435185ab08c90bc639482e789960b043bd80ff0e1e1874468884b2e561a8c95f81c70b0e0b6631b83f3158d0a3e0308c2b0f7200ca143c1f113f245341c8839b00c2025401981a3050e0a3c160877b0e1e0ddc38886a3257e225c2c382d9159e2d445b18b690456132c299861d0d621cb4b1d89010dda234443788d310a622841ad84e907460fcc31b929d2d0e071ca4081bf0caa0b9c9e4863f06122c2216cc287149d0a3e63a8b1c850f07c40d1803300c245341c887110efa0a1c58e8b110d66132c1478bed0c3a0b6415e82bf15ea4da439c922b0a62153c32a926309de2c34030914d07222c4439489430e224b245858095257e19a42d986071c5e2c4c1f085d1233a0e8c95242d98e52132c3bb871125922c2c3878903118a31dcafa8b12850f1c4496481a303e21c3c04a806113f21dec1608287159e2b0c55f82d9112e2b2216cc4cb2c76231463b95f515890a1e38892c91542018404a8033034607c4387871125921dec160869b04564afc2d9828705b22d1426684491416225c5a442d9a57e16cc554828f00c2025401981a303e21c3c38892c90ef60b0434d822b257e16cc14384cb0892282c556428f812a225a143cb2716a25cbc5ae8449050e225c5b442878c3a1ac4b3341f1a29a0e6c54d89f9229a0e441cd806103e20a1c69c8c71051e352a143d14d07360e445d889f9229a0ddc1cd81a303e22f1c14382d918d60e9c0b995f518e50b668a6839b03e22ebc147c1a3050e00cc8a68377073601840f88bc70e220e9c18a92be850f00cc8a6839b16462f1a0f8c1a3006645341cd839113f21c440f8828718fa35545798d8325925cec6af92bf0dc616cc6bd428783e245341cd8711051e0a1c9648bb2851f4afc2c381f1034600cc030914d07360e444fc828f15d235bc6388d4b0b661b8c6b6428fa29a4afc2c3803303e2) (q (ReplayFast.packedGroup 6 0x53a2546c25525221a049a2868b0b02129c90a92db0a622a34573ca2311352a3612a83c72685169612a92910d161a0454687930b7e16042d24a8d94b60954948868b0d0248549a192db0a6216049a28a8c8b4b4ebc2d24a8d878e2a3444d4ae5837a1a4a571c38f07b52b86af0806084ab1834296860d04aa44ec73886cb0bd251e40b84adda5ee45320f8c68d0d0209b40f894f095b70b540114ad78e264faa56ac9890f7e26820cdc19b032a060c82849b397861eec5e244db95622a9454e8163153d0056a90876506a60d344b594f3002a136c4d9953a94fb38245598aa9154a2a9c5518a99153e2a7434b876f099e112c1178731118a23a445892cf15590956306825488ff2acc5548aa5154e2a8c385876f099a164c934425594fa1dfc2969545227611047388555022e1b2c226815715ae11fc8ac825515aa0f7a12ac2bb04aa4ffa56acad529aa458256cc1c103e92b5e220855502a244ec73896170a5a045c01985bb0f3228be5118a2e95ab1ab412c869295a72f145bb83811761285e50b924094bb1c2c52e4ad1889623a2567c6b10d6e2e9253bca9f153a2a6454b8aad286229da565cba30f7e2eaa48aca9b153e2a745598a99141a2ab20bec915144605f40c98f0e8ee703143b94ac98332066c79c4ac78d0258f24c1c983285e09b2562c25d2cd92b0e4cd87bb13412afe1dc82ba957352b47cb96048b4b28bc2d28a05940e281484f4ab7982a2a4e3dd8c128c67246c3194a8d8b4a288a2adc9a30ab52a2655887bb1565226e5518aa9154e226c5564a878e661dfcac64a81841a478a53fc2612c0929f6306913b14f311042634a5b806616fa511ca23208d0a0e332807283c70a0c0f18a5b21a506560c7819502fa3ee2075ca1901d529de154922489af135c8e04a73826a000a504cc15180e30244168be2940f281c5048f6502f241ea0cec189033a3cc2503c17b032a281a4e4d15f18ca0bfa4dfc9c9202e062c7ba4879937e29cc0c9818f1e2d0eb643c83ac9417282c53b8fc2942f285c9a381791e2d29de0c58f4294e73d7c0c58ff094bf063c0c6907a94b709fc85b45a58b4a38a42d7859b1c7929660c09056949f039471a4003861a000a3ebc0370fad28ce0388a32948701ac0338558946b11143358a3380da1562047c4d7011d28c60dd8a86945f2aac514c7bf1565288e48a8fbf02f23c924f9c15706ad13a60a589f288c71f04555442389d2108c23196ad1f61285e9a38fb4942b3cdc0c58fb6942301c4a0342f185e22a7a505c17702f23ca20f8c6810d1a07c41364a09832605f479c4675844619d2503c1911e7d28167a8818520ad280e797818b1f5928065768b6106fa2c52141c28303c527e60c5818f1ee126fe84c89bf1f8d154e09f855293ef0954131869293e71dfc093930f0e7e507a4f8c685262927b634096e093cf27c44f389ed1e2206747ea49f193e206440c681951e4927c6b12818f03263c6a4f6c19b1cbe3d424f3cf4b1cbe3f2a4f2c85513bf423c0bb901690ab063c0be8fc2906f20dc42a49dd9fb23d540bf905a93a741b454c8a9f155a4b1454e4265886e108212bc25704c927260c781931e5126fe0cc8f46937306647aa49b3a9e225224d7d03321aa0c4485d43ed87da48da4cccb7b06fa2e3a4c8c13923c525ee0e181fc92871a5c34d8ca2927704fc8f04913804e00ac0128f1e8faf00ec3eb485590aa3e7c09a8fc892231434329490586160c4485f46338e7e18ca41bc139106d2346a91802103765362456c81f03a122ae020821500e5229e35b969a9143200c69587c11a3d21de0e5897a90a7200c4294855827604e409890228ceb00f433a485398b61f0462448518436088417c4835906a3e3405d8f4690971ce44e44837827e04cc7d146df88761b7a41ac0c1017a3c22401c7bb2c351b7e06986de8e3b04e438e429d8476499c14e41a9827206a23ebc0351f011dce05f80c31e091c7609e8131204d1bb605487ed22fd1b9609981411f551b7ea7791488cfb09e413e8f788adf24442b789ae820f04eca0b8106889f113c7ce467b8d4e18be389862e8ce7242c9cf93e88bff0d3c49d409f84ba027a2e6c1bb23190b9616f82e5215d171eb028571aaca45822b7c5f50f7224422b3c20b2a61159621a864c881f13ec128940b081d14de10a81f4867b543c19e4505859e44ba281c5ff1ce913be5588091171913a62118191122511963a0852a88c706040c28f10884748ec4cc43ff97922fec54e400384f6000a192c50b06490a4e7e48fc5026a0a4a1f0c6bb28710d7e5a687c116950d763e08b58862b19a403942f195320e9454e42ef8d9a1e9a174c4cf255e479a173c5e329f10b663879384851f054c06b8964850f08c4124c6a70d2508de0198c4683e31c6c1774105826a037416f8104837b06f40ee41cb827a05040a18fc88393005c05741c589024f5a0dfc0d3087654620d1c0cd007a055c4b2415f81b2110c260415da83e51a208bc1550aa9025694b8bd880c301b4b6b40338e22018404a80330e661db49388117251224d45014117a57e161c04a88970d46068c019815f076e45341d1815d0e221ccc3b6853125724564030839b06ee27e43be81172ae60ffc89d81c5152e06fc1f981c903962d5c5aa8aff14122b620e5c4cd09d2228489a95c5153507261bb870f15a21b945778a0915c1) (ReplayFast.packedGroup 6 0xcc28689410ece0f0c1a684612d4e31943cc81e315951f763ee817092831dfc019873707ba24561d987992b1a05c451748ff80661692466c6a90d25224e5668abd16022aea42ac7130cd21daa41ec441106f035c2624835988e28dc40c481b819a39c23eec7832699059e03d81668faf0c2c184902e8f8709ec7ac4687888a1d6c2ac45d78f6a2ac22d4caed180616ac61245a58b4a1efc3dc8c5e8b4b31242d1c7b1189513a627487bf0f722dca274cb630f622d8214ac29522e9127e548849f1c360e946eb449f952234b223fc6810d0e0a6a0cdd48125a20cba0cac1390205062623f819b03123f540bd8fbe831306540c48fb0833711fc0cd818d14b111fe23f8fcb032a400a23fc19b213e05dc83d4471817a030478543ffab3a279a1c9d48123fe23420beca2302fa0e4c79881991f610e4e0c381831e21075e0eb894685970e0c1bf8b8e8587060c5644293a2664b941b840ada9425052001c0ad0006097e0a895aa84ab0d441ef40ad950e000a047c0d70c3239c2001c00304aa0b2a001c003015a11f4001808f015a097c12a92db01a2028c04e8a350036537c562425f811e000c12f85510a9e2ae212fc25525221a0400180ad011e29fc52885be815b0a4c05694d70006023c068877f015a1b2c4a040ad815a000c161829304aa023c23c8441291a4b6c51a928d158a018412f40ad815a023a149c25500064a4434593430726000c04780d10882095490a948d0aa222ac05692910d024d149499343058651cc1d983b707920f142d1855b0526427c52c8fd487270ecc23f429387fe297c7df408f89d2000c149847d011d0a4e274800304aa4b6c06984410526099424f84a12356535c04e42938882095400180d325b64a34a5a82930d960e4a149c44104aa000c06984c108e20a4c23f83f32a9d0a4e12a800309d20b0c96d8a35251a52d495f8ab7151241b436a89e505250e4e1c991ab013913a612a9215000613a423e85a889d30954948868b0d024854001929326864d141d983b708fe160427485a3954e2a8c55485cf14f913a612a82c3242a000c9e692910d024d143459343076611fc2c092db04ca034c22084c50e8e11a42a885f5098211e41db83a320da1b5483687d709d21d9c229883707be0ddc2ad8a090b4a0ffc2d19065040a41ca2d2caeb214d168e3ee83ff2102109c84243ff82ee0ffc7f58ffb061a3eb22adc5a30b2a166c61244e989d2277c85444e990aa168c82d8563215511fe03f81712ac205b2161d4f704aa000c90a84410c325002001c2c30006184c29643f387660e3c98042c384aa4a3400192db146a14b45198a4329ee097caa583f305860aec3558a8885874a3496d83dd07be0ecc1db82c287e74a3496d83f313ce0f14b898ae087e7184c43c86d505a726fc85489b91fb10b2eb92930e85870ddc5588aad15322a741698a9e852742ac7c8848f214902b62209580802b00543d4408f8882184c2ad40158f561be49bf4003802a0d4412a9291002a1c6c0018733242a0be43b584450c56206c047958107bd023e12a921525221ccc00a871b0ed6000c17c862b103653a2001c73304aa4d0c94880150e3602b496d921504ca4a4c3a3853106ee023c3e1881b07e613a40198351034a0f1441a82ff0dfe0b2c0fe85a524ea11dc940877302e220dc23f89d30586288c0be82930332000a2d2c255242a1692274c347106a26da056c77f02965412047c25526860f141bb80150e360954948868b25b64854132934307464a4c399879b00660d440d283b7078e0e643b584e90caa023c9548171097a16a42fa855f0ee620dc537857d0dfe0bfc0e38a77192e02b45048aeb140606b440988cd13f2175a047c25525224d0c1e380330d164b6c90a8531151a16a42c0401584aa485400a9343078a0edc1d980332522023c40d87c325b60e8c949847715cd005612a92152522023c40d843d0f8620f41ef81570aaa4d0c1d987330efe12ec21e81570aaa0d4c00a94f329de05b4a39483d84aa4854948808f10364d0c1e183b300664a4434686810e660e8413688358c56224a40dcac70c2616923b9c77310691f0e30c85a5a27639c2047c08f04aa48542d4408f84aa4d0c04792910d020e8c94992db268a0f341d983b7078a2b9a047c5a5011d16a630984bc8b4b00cc30985be811f09549a185a529a24b6c90a826525260edc1d9808f25221a2c34686810e661e6c3e140ad9286206c2d482a9015a20f436b45a997562e642d48b9c90372e3c5be85a917011f0e954803307461d1c0b8855f0afa1364378816d003200444d88ae90ece0f7c1d0826d043e12f42fa8e2f017220dc48a8c97142a06b4409881b119a23fc2eb87c315da280c4fcc4ff13f24042576c5af0b5a2fe250ac879106e0a4c0018199142a2bae851848f1f1d000e7a48f051e56000c7a242939f3e3f4427f829295d300cc1d1876b07862b9e4f38914811f09549a185a525221a3434087330efe2b9c2228761022e4fac30a83b3078e023c0b6826f23ed2b9e12a85a525221a2c9a1873307660f2c3b586f1275e05c430a857c8b4b2ba42d2825525221a2c37885850e224b6c90a8531151b16f42538ae6942b2fdc5cd8bb517c6305434c895e941328245e6489b942a05e40bb8f188b4b1694309825525221a2c96d92150a6216045468ae90846226a574c255242a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf49b392f0814b102430e84cf24da12545a188c7014a089c46b8b1105451b8613f934e8adb1b9c37086e9164615b25ccc77b05821c3c9df4b5d84da0e8247cc2c116b916be20488f888d70e0c2d7846a970f166c8f381e524392c7e20486bb0b9e112c58f9575118d2da63ba870b0b5a4c744fa4b65a1e643bc27c903896c7132c15f870f2b9d24be4978d08963f173c58f4b61922e230448e8775099e166cafb4b27899e05842e78b27163d2d7607f96f896a30f740af877085d3133c39185cf081249b417488c711ae1d4488845078a0e46ca4a1c94305fd2d2e36390968e0f1cc43834b498b721e5a5a1c44b2362479a59dc4cf167318743834b35ac020cda593c2c10e122c8e3bd9702963f05847b64b1d899e583a58dc06107b9283e5079612962f16b44af4b158ea21d4c86e4b1183be46ca587c2c51a792c3635c863f149b132c9f84933a7e224ca48ac7350e2650f244dc89b149911ae23591c881d71e0c075490f8752245448749f587061a5c385878a8d2b27d434a8f4d02ee3c72526cfc91e9205fc827418d831a2932536c1c3136106365368f53031a3c9a539c0bf14e52c2e38d917916131be43b54b078de21bdc3b54b05a01a065c7b74b038d0a160a13cc2791eb91a163c086850d161144b034afd89f213dc8124afb8dca1c747e94af980de566a57bca2f17512bd621d92dc87cf10ec1f34ad39bda53621bcc37915a52bbe39c935a95db10fc2294aeb858e45e2533c0d909e126663b1875d0e01027e04f825d0032220a1c3c30b14cd0de64cc8379070e2fca574c5ad18392b76624859b186d27c63c182af050f27c44f6828690332b74baf4503988e20643da85029403312450083830712353a573cf4b030e4142570c7392ab52b7e15c83da95bb400426f84e11ffd15c606985712b59202eab3916089d313a44054acba7de32641c28d5095934f7c1ff4ac7951a3162562c45108aa12f255ece1d1aaa0e0c6c74abba61a2bc45b5837d162d2a4606993d6951b2f641d38bee8dd72eb43758bf48ddb02f43764a8998325c3c6184a87869a1dc253eca412809297e99986f92241296e1a5834900e529661c58c6c91270e0444947c396361f0c5b74a51ad1a2fca521cadf297e33f2511ca2318b514e674c8e690a7214cc742465f841e197a486c0cd121928de62e8bf517be058c6134a2f973a2e540b18b9694472fcc5808bdc8f872c1c5b94633876e47e43198eb7065919f65118fd71ea605fc82c42798cfa1f0c13c827d1e0d1f0e3e18f0c8cfb19f40bf8a2f04f209f47c34a2f9f1609ec831467d8cfa3f9c13d8f7c9447288c7e081791e4d288e0c581771e81280e35295da93b3033426248fb82a25af2415c33b126d206e266925c90174ea45b645bf97de0ea45d34325857e29720eac1d5064a165c019808b0a6216fcb66880b071a20ac610480b8066022c62b881b18410c960458c21101607542cb808b0a620c941c683b32d6e20ae4ec8c44864b165c01987370a96206c2f3882b2aaa5adc96d9629076e5324192481b8116206c622859722b200cc39b853111f60e644eccaaf178230444ec8c3a91f70e8438d8a0314422f645f78aaf17162e9c61d83a502c223ea48ad117127923ce00c95dc9037167cb8c41d581160754995880b811616960198c5683ab022c62c419f8582067c4058811226a248c9b0408b81161104a46940503aa16941c8881b0bca05c240dd74702e107560458441291a165ca02881b0b4a075451b45a58b4a022a40dc08b088252342cb881b006628da40dc08b0882523488c85ba8e231acc3588c528b4b110448a948c8adf23cc1d58b968a5f44ac50f408b9036022c51181552b6614bc3888a2e8a5f288c04581552b6600cc40d85a50b7d10761ce85be8117288c04595b3088a01b433594eb10363a0c53c859723aa1a9423b856f0f1a0e741cd95f287c70f8c213840c872b242c08c80e11f61022e0458a5b10350d9e444840c864b1074297408b94461d843b3854d0e6e206c0458a4311920c941ee408b8d4a288c33487610e6e206c23b863714a21c4446483670036006404595870a5e16d456e8171072a2ff40ee4a518066206c2d2c5bb10561692521c5110a1600cc73b436791924fac0b7816d06ce3ad2501c51114061ea2511ca231d06165c51bc9bb146b1f04519c7b918b928c6b6c8c5a8a5f14bc26885ba945f00cc1e393430b49288e40d8a5b1446206a515c8151b81288e23d84770c5d1f7640988150ffa1f9ca7181188e231cdc2ba85092a5a1c443ee4a1581c2527a40dc81b257e214a506c4d1224d28268aa833094071cf43bf814b064b507c192812493f302f40d5494b874a283243bc13910ed159e09d856691e70e94479493f828224fa01ac035129513ce2e984f292af082c4ab42ad84060ab24f2c3492c810a5610093ce810f021c14a49df82625062056c0cf0159274e0a694588dcb04e437249bf8876560a4dcc2012b4d22462a38890928f1bdc51541d78cd2075a4a1c213146103de00e80f6909300e4424402f888200ba4a0d2c909811fa635d87e8882f1c3420b47418e82459a40dc033103624562cb85a486cb0d941ee48ff8ffa242a40dc4bd11fe206a41ec83d0f72373247fc0332aaa169241ed32d1bb1206e41e93fb0a96500440d80330e6e23fc3bf8941122a1ea24a0d1590efe) (ReplayFast.packedGroup 6 0x5c41e683c5075a0e540c480d10952028c2428472895305c404a83c5079a0eb40c4839504c611ce56e877f0f462b621d6c095078a0f340b883ad08e6067224cc061022511ce1e28568875b241404a83c504c60eb43d18b0104c631e43cb43ada27e17c42f78a530df64ecc3be8797169212a46394395879a0f14211409582e211cc04a88d5143a0f0c1e8869502fa285c24c879b0efe12cc182950d123613d42cb8c8f0f1a14849408e831376211c372860520363ddc1ca827d075912ce24c847311aa05c404a8a1d07a218dc2f584b31423267c4234637a7f62be41ab44b3942227ca24cc47311aa05c404a8a1d07a205f41e186950be2294c1ce878f0f1a01941a48499096616e224cca530efa05f424c84a30d2606f4519863709e128ce3e88a5280cb2b1c51a8064943b235404a847302e2108c49bc0d71b712356a4280948e3b0d24a868745066f2a1419b409588e605c46468095126e07741d08a1d01ae1df403483dd113605f450b83b70f460ee43d0878f0f1a58644ee88d50c6e12f424c849d0e3a1a4a31bc47708de1a9431b4a1d812a035c2398937146510660b88418926f287404a44ef89de3002263cba7189a24dc5f74095812a155c26380950aae4c1c642877f191a07741d083c70d5247e441b84a3089a1e9c35286ef2bc51b663e089ba83bb4534580409583ba11cc0b8817d0b7232341ef83a103ba05c4239817d0f1e32141ee87a3076e285c44d8ae5108e14b40458c55012a2f6436c81631ad12b960be877f0eaa315436a89dd08ee11bc57296b8990b3214afc959514a614f464685f114a61df498385ef0d521134251849d0d4a26a43c884770c6d32160ee8473146705c41ef8419913617bc0b885030832321442344198eaa28cc62a41dd85fa0f7c64683a107ba07743d0877d0e2e59920eecc8d05fa0f7c2f7913f0df617c41d093b308320444089801d00de01b433581dd0fa1324641a86490f7228da647c17115cf16ec0be42ad908e1d54623860505592876033811288e7034c2398c8d22c2028c00c83a1257e0e843c684811405274e0b08c3c88e732344e98a1d02e211cc64484758efe0f6c0c483b70f46515c9728475014511ce3bf83df07ae4c1c9d1951d076e1e8c1dc801903ea11cc35494d488e74c1ca8e801903ba033c97293a32b2a49ec36385bb2aae11cc5734c8da36a2c02645c0d32c0d096612c83349913033c6dc4c8782e216ec0c44b0190a6530a4e9c905290a321c4e98a1d07ba1e8c64480d316020272644c2590efe0cd2643c9d3290a0f7a50ec5f1190e294c3be8a1c990f294c355847d0b7132160458c550f6e3162641cadd18ef0e745294b01802e044256ed14d14a52966093812b003a03bca2644198832119250ec4a30ae1281e57b8a3707560ea45e4464998aa2f6462c8b0117dd12a625486cf0a561d141e045a7812a2f022c7cadd0b1e169c61f45298e6e149c5038529008628743244a0b8786279a504d0711fee060486a487590ea5b724d7c7451411060e7fe90770306439a489cc77135e40dc18690c0909355b467787708bfb17f433e484794b23d3a156c9131eee3d3c1568849085a211c7e7909110c6159a4eeca0b13b91bee37886fb0dee5992640c547243d31fe7d48177203d17f62fe85f91e9d31e63be8ad981a22b6263bc9af06160c248154ad998e6581a4acc6471d752416089811100ce54aa3ebc9050fae40d23a0c0d312b1061686c9073030a3d8a188cfa31fca0c447fb423f847e1d0238ecad90ca51b96372871c90ef21dc8254c7184b2099c3494ae7a00643647588c76940f1bbc3788528940b3d94638907a833b2814503819d15cd07ce0f98e7495f7033463c471d8e3a2bec09b8f9e969709140e74a5994b23c8c0bc8fbc94b3062c0bb8f3c90ef21dc78a81791f6521de0c581771e65072e43b81cb18fd1b1e3638b4b14b131e62508c7898ff426c09d813f1fa5198e2a6854b00e518be330862e8507198c14142e58282484216ec2e51fb60b747fb49cd8e5e273263dc07f13cd31e621a84c498ef206467d8ce098eb43dc27d903e98e70344aa6847498e305fc8014c6f8e7e0cb419881c315092b9610f86a58d4a2b92636c58f0b4239ca283c6ff0992102439688b12376141a635c72113d1319e6b38bed02c634fa474c69b11d13196a53811109b2449a4e6c9cd24dd29661c18a589487290c1c4838319b91b1e5a586c71aa52d2e1c2837b07123272593c1df1695270e59389c3071231f2200c7130cce1002631c4f709fe40ea5fecf9b207a43648688a7321852fee90680a097ef2fdc7fd909d03163d8a5fbd251031e064c78c417ba09a05ec0c88f3491e307941d586b90c3a0afc39488f11202539c42b84ff062d23a611488e893df10244f749218672225a478c6c107560afc99197008cdb248438692c10cda23c25e8d58b0ee102962e787790d760292593cd8f070a336a591c6c9053d206e07f881a906708ac8358833118244d48a745998d362c742cc84490122468a2b6c4490cfe0dfc2b646e38b2a1b8a2d5c5ab10d91d36276874d13fd23e630e88f88db70dec36d47239ae6471c43646db8e462c9a2b6c6db0ad913ae40984ea96230b1c17f46e99a5e349c3da8d2a8d8f0dec1bf8c7a88271b1c20986632d011b9e1d2949a892b0e647cb8254854738bc3b442278de6)) (q (ReplayFast.packedGroup 6 0xe0c1c58c9a85a730045f88c3d163a30c20f9c1f305a62e3a43bca8d0d2920de43e954688b3006c01084591c1920d62f6837490670d3439c929890170e3450d47a1a25a2ab23c6c38b0f191e3e117822916f519fe6078be31736302c5bf861d0d7a19fa07cc5352c6a03e4423478d87062dea235cc27182e317c6028bf5175a1c2c2354773908e1d5444d471d9866174461f42579c320dfc66c409584ae2c5487e406580ca025487c417b855205ea37dc085283517ae1c482bf0bd513be5e18c2309de4dda372c5f30d4b331462b87b518b51a566178bd918ae3084a4d8bee8cf31ce44a445398a7231545b687af16d514e629c8b708c6f2ac4ba18ab28c672e4c5cf89db173917ce62e973518bd0bfe2c882fe8be31ec455745ef8f622aca2f6c6f3152917ae07f84168bcb17943d88ba717b2313460889fb185d179660a8c3317562f744fd8c508b6b2abc3d88ab48b4f2ffc3d88c0288a31144a42459d8b5a27d2236c38f13e10f9e23683e683e31a240f8458386f619e207ec5c901f915ee3858a488ae711044a043ff87fe0622207c429081d0d9e1b387ca8ad3036422090ea8a7333143da8b6e83ab151c0ea45038f622942259c21f05f5121e23e80d3295a2592242c37f106511d60768968883b004c20e447386fe0e2c5f94451829e0d3ca79810c889b0d140f3441d80b2043220cc74526b6146c8c143ad97b25cb45f7433780be0e6c58042d3870a2f1202fc05f250a2c020bdc17b1eb50ad606a82ba84db2f6c5ea87bd17b9098e59a8330848318a413641f387120e2c5bb41cb95263042085c435090d028e0b08bf081371b54aef409580ca1d5486d40658ea61d4486b405f80be019404d80951602449420c409b80ca017c24283a10226268c2da8c64812b529c032c065075a028c04a805f0136062408585e903e5042e04a8adc8147019402f80950136567413185750f2e2c0204dc4230aea279a04ac06500be12141d080952626026c53f80830215025602f8485074202540be85b50b3a017c0328485074202540be85b514fa0ad428184bd14f2179442385390f72072a04ac05f090a1132032c065012a3224a428065012a017c120833728ae107405182d3224a11d441a8a370f66288a169c45105a5107604a833700be320c2f4863680df01bc0388356866f0cdc032841d00bd0cde19b848507b5107619b83db074211cc95f4337812a0f0c1db8adc848301944b480ed01e623cc02f8095066e17a431b83b704810cde02f857500ca0cdc52992790d56575a19bc5ed00bd019604a948500c909061a4873f066d019602f80650bd21074120817d097a16d4580441d812a017c2ba841d00ca17a42f388f30c6e4fec39f8a850f4e459434086f30f222c02032c09500ca0ea61e88adc86972af41d48a4280cb12cc04a948500be05f42118a53078616d434a8065069612f42f2942b142112ce04a8937012a45b402f8575083a0f6c2f584b2883b0f2c50542d38742042e2da96852511025602f80950bd2090408542ad828e296212bc7510eaa4382085c3dd012a0f7c3d1805f05a6042c2b9878104ae16d42d34257812a0f7c3d1805f05a6042c3c0841d074202843c794d483e711f425e41cb98aa39f40f9410b80be0b4c2b9810b012a17a42f383df07ba0edc3d183b90f024fec57c84bd250214b42da847b08ee1dcc08983a1142e226c0e5824304ae260c156887685a7042c02f809507be0f743d187a105a61e045628c710ae10b4e0be8ac505a5121e23e949485a71e042c186f12cc9042e02f80950bd2042c120c557106d042e1ef88f300be15ec04a8781021601fc1ee87a3077231c41d080a104822332085c8f300be15d42bd80950bd2179c9fd8af9097a042c9c184b310f2567c4ea86ad090e10ec9658bf70c665864adc866b05a502562b480950aae017cac4974d14a517b622685750bd515a602f85750bd612cc2b445eb98ee15a6aaf8a5285870e241c18bb0830f0b0c78d81871f710ea61d48a5107122ec2254c0592b31128ea759594889b15d4259409580be15a404a84a300be11342f2852d1421128e02f844d0946034c254880b2b59169e63883a0889b017c22685698aea4afc52944b3a57e0e82254cc7707bd113604a805f089a05f452985b5097911ce3c78472889b0f7c02f85f309a21134069839d0146391450644738b6a1e345fd444d81a650cc5814095812a10664d18112812b017c63285b514a5017e04a805f079e0f541e48221083211348a68c86889b44fc956814f003a03a438e83568833025402f83cf15b9017e02f8095075b0f4c0ee426193a62fc202fc05f075a02541ec8261083211341ce847323f205c40be95a9095211dc94e44a9897a29f44d185eb123604aa239c3ad07b2106402f817104c21a5444d86330b4e11cc42384998116000a239c1710eaa311c302901b06162f6a226c05f02e20984573441980be0eb4130841907b109861d683d9012a09841d092bf012a0eb41ec8261074229fc354809b00321e3424095da80bf025402f80d505f9017e1d683d909520e8495f805f075a47e41ec84a9074202543c6878f09324a1c36682b30bda16e43be844d0d4a578a02fc5ef0be20eb41ec809508e605c4259805f227e0444b73801f135e3242259c4a909320252254c3ad07b212161ce8b0088e7098448243ad812a) (ReplayFast.packedGroup 6 0x27ec2ce9283123e0e9446b8bdb26e62f5a08fd28d26820fcc4e0806f09825604a2b811e80df2904037811e80d706440168609013616c43998415266a4d0cb93868b02260ecc113806b0b0a1bc4ab7823d0ed101ae2d8860926860c541d983b7082a1a0499a87330efe565c2bb88f300d6447c260406b80d6100c34087132d0e25249f581f113d90c560af889a84830f0c1d0897904821dc204dc09b032200b418a8609251a4b6c20f8c3f18ae2eac5f98c5118b6305411f8b1f2c4630cc5138bdc883f18241d9934107e61ea472886ef0b7a11dc501441b89f213dc63f8afc8137064401683150c124b6c2c385bd08ee12e423d847d01361ea4377947a81374b6c1d9817108361cf48e984d30d1a52c442383950846285c04d89dd0cd651ec10f871b16b9106e96d8878862b00b42de84bb097225ac169c71312f108f624384208323182401684b5096e0644b0b94f90b2e4b6c94683b32576089c20f8396832312c42de418d989e0b4c5d48bf10c3a231c1178acf11c900b60c68ab30dca18240c88737005a1e042d884d108d611a2016c18d005a30fa0c8c833005a063411e8c3f0b6218240c883152e4e04ac0898777180630945ee8c1518ae30cc5e284cb0e56175438780ff057e3ebc8098ed311de13ec20d43158c12063411e802d187e16c40c884b5096e25ac3b8956f2be204b4a53815906290646999933b06a21be437b8771088628cc11394dd032256041ee83a3184a30546198c51099617542d78d0883231154af8812d032108f60c68c5e844f58a422c418d805a08f4113818d0a7111a6634846f2e4e11a2237cc6909a21144af84227844e33140c6c18d0b7a13443c08c690e6e28ecb93846908d70d342f6894888d31e04389934888a303b492492b52535089e62c818d0b7a1b94268878111224cdc39b951b180a309c5e383892ca6247c48e8895109a28ec60b85ab1722089c4a4418d805a063411ec5b111a9063611e818d0be108f655a818d847a063466297270c12161c2d3869d10661ec46178c2109964b5c5ec887708a2044c5e080ff1da61c1a228d33b264217920c6c23d031a33121b2cc21185e31544ed8bc0831b12dc25a823d0c1225acab785bd0f0257c4ab785ed0f6219e443b812d031908f611e86e48663033494a423d847a0cc41a6877102be0f741d183af076a11aa198c23d0b0e0d9461a8c2717ea30145ef949b0d3a0e8c1988b5088430f0c21143658b0e309c6028c3517be1a74265873106621dc4519866114210cc619c83510bd62f1a12dc3c9079e0db211ec6090b7a17cc22a8781096e12d44b585ed2ade57c433c84b5096e25ac3b8812d047a529c0ac866914c508f625a84b712d60634b1487710bda4ccca6e8191896e06440ac899d14c50646b1493df01ce1becb15913707822c6a0c6c7711466529c0ac808d023f0d941ef402d805a157c3048587023e2dcc2de8b41096212ec25c8a0d16662dac22585d32d82231c44e84910f6a10145b7896b2ada1dc45a784090cc22d9a08fc02d0b69022630e822f23d900b63048587031a287423b84b1097612e423e802d0bea022427a823f0abe05c462f811f0cfa416484590831e82114421680c1047a0b92044c23f0abe05c4198830514b6317c72d867d20b2422c8418f41047a41d4a588141005610b40608191011241f48ca91eb20de082c102905f04b6419a198c4c318bd047e2e98c14805b287425c84bb09620634304847b08de00b4198811f0d4a317a016c47b08ee157c0169655075e394462f86a52ac65a1a016cc5f0d4a161c62f877912d628cc4ea8c2518662f7460a88c50fa61334016892e847f05845f9423da1161d5483a418d8c12161c50e84b1097612e423e818d047a157c0b8842108a233142af8171084252c4640823e884319f43d889ae847f08fc3d887790abe4b5c43b8739130508fe9af87b110ed08f60c68a1d08f611bc3048587097212ec2588cc512d628cc11e8331023d08f63d892d70ef2157c49b873912d1063650e847d097212ec25884770c12063425c84bb09621b942af8b2d02e225ac11e823f05420bde39b9298847f2af451a423d8e8e0b6c99b933b05421084234867d20b23d04845908320ea421c0608191085a00ec83e855305ee082c82f418d88fa11ec237818d066217cc08fc78312d61cdc3b8921f2ada28dc32182830d26047c11c823d047d28de94d9256831b157c1508a37071a06342288a330be528de2af82a1146e28d651a8c58946f0ddc4e1818d046a4eaa51ac697184e28b460b4a338ee20e3499083df2c3e562a50ec55f0b790cc616783af14b61d141ee832f066204844554a1b986a1ec46174a11980a2f1c5ef8c530d3a2ce2506c6b316d5282eb848c3c93f71eec5f84695875a1a524facbcd057e2ed24f8d6df1845274e48d873327024e2c1dd82cf0d8a57248b2960113a5275661296c1182900b66128bc50e1e0afc1d593231756314499c802c93a73aec3b849af8ba630424c1c905126d25a63c18937069a0b3c4b2d56f129124de49b87b1187524de3d88c1117b230845e092430e56133415f87d30cd9130e26186b318ad130e5f98c3317ba05841d384c2920b0d3494c48d598761ec462048cd87120c9244dc3c90ee121e643c87bb156e2fc461e8c31163e313a43ccc3b18aa30bc60882e9189915b60b0856c8717))) (q (q (ReplayFast.packedGroup 6 0x143cadc81d304661d04138450f85721b1496d877f093a45acac085e1083645dc96589f704a643fa286cbf10f762fba243c215090d14161e291230a8a047c55c839489ef501422184352d4d093e3629441049e448c3558a412b0113ce1e283b3229a2fca261c3b312e60f241e283b9076e0f34279896d045a017426184f706fa0e0428289fd138e485c993450589ee1eec4ca44f7a29a2682261c03313420e0c54c838306fa1ccc11784f70e5e079435e84c3108246ec31f86550ed61c6c4b344f7845a2542279c3b9054a13dc279896089ef0edc4b644f3845a4b144c644efa4aa5412081c0dd09ce040a269c60b0c0e01aa230c71b0a0a1182261c3d907be0e8c91f44bb807e4932230c38d26e10af6001933483231cb40c841c3986e0d341a8859703861cdc2848765057a00cc2e08c1d08c2360469e8d610e5e15ea230c0330f32165c0e1873706a20d342848765057a170460689cd17a9070e1a8834d2a52310c3b2850d0e6e1944a24864d13621a240e18460857b0af438087830a1e2c3c6a744b78e261cdc33092d50a1a1da2249c0bd0925118e510873f076e4f0cb7582c7068a53f44a144498706454c115974506c21f4cb7a435f80665bfc02f9724849f457401640b7a5ce499c05b411f823e1b149e184b6823f2ab408f8aae8323102430e877b099e112c48094e728862264370866e823f0644127811f153a289c231411f8006064498280330f8257a408f92be86bb18743968a4d2221093e25d8033049e0d7454c91510dde4dd4566816315810d7612784bb00660d748da8acc86bb0e941628163167a195c8f7833b15360e7c54b424f897600cc1278a99074a0d7c0b18b3d03ca0d721afcc5505525c6c962435dace246f4b3b424f8976134c12791510dde0d749648aa086bb00cc59e84c3167d093e943928d097608ac3bd8033049e1124277835f0976134c59e877b251a4a1c22484ef0b8200cc4a684f30bd20d72279c7c1166113be2e08b5f168e2d4c4a685e91655112694685c1250e24d40dc8b4516ae2534594424f8d424a342e09287077208ac22484ef049e133c55344ef8d761ac459782e716bd093e30e824f118e228c93b444988924a1c30e877b00665d2462a8b4d0d62162a269c1630321130e3e095e889774c1454f44b7a60a00cc26d438b8e665a3a12bc38b04ad121ea17896e890b576450f447b88423162237c6e9198a34a43dd8d2c88d7282c60d44698c0e00b2233c2172bfd10862108c2e88b324247574447912e314a210c5d11875107e3cf892b11624b3a150c6f3065d0906150824114ad106e309802c86cb0b1c4db85910665090615084f30ba230220c6c4cb031902268e586d50111072e91e84352ad6494c269418d857e283c473406f97a20f7a016c02d00de072c08fc5b70b66047c0c68b1316ae2c8459b877b00662d640b18aff2c5e246cb929691144e2ca454c85c116aa2a2c5a2418d823e16cc2db8587031a3784713877b0066390c0b18da72dfe5a445138d5b1c7e23e4719418d823e16cc61d8c1b006630f4505962f2e4a5a445138c0b0b8230e461484471041047e2db811f1542112408f8aaf0066136c558962f2e4a5a445138aa30b822ab44108aa6823f16dc2c396ff023e06345f08bb317f205841158033228a300443981630fa62f2c36e9356831b047c2c385b32dfe0244019818d02c215b41bf822b04821b8ca548bc0848330842cc86b718324a1c5ce418d84862ec45f78be517e206345e4962f12365a4433f8723172d06361c282bf0e4a0cec4f5925f109e187444a8bed10da51045f1411fadfe047c2d981710b6e00cc5f08bb317f22df4600816106f60e744f4874920f1047eb7f8241123658bc22487790b6616dc2c3972500665a4451385c10836211446288cb0fa6221c8f983650d320634319841f045e451408f8bbe883f2ec44ed8be688372edc6118c0717ca1b6c60c4241a36a090218acbe11796058c600424196f62e045bc8163047b00cc5c641cba50a00b208fc61d0d7a1f8a037c02d0b6e16cc942811f0066072c0378c048397072c62c8c3b0066315438f914d073630845f789e91781072e019858703961acc3da8c3d0066028c8a6837707360e7411e961111962044277423d9bf215b465941cb8b0e310434c8033165a11240e5914d07360e746c6823d099a584446388c5112a221c42684670122327c63e89e901fe1d3211ecdfb196a15b43688484839700cc62e406f80de300208fcab5023e2aba0c8c0331561047e01985d680df1ed45ff402d80de01ac01686092e4a4a3496d8637266a2acc5568a9d155e2a7c54c894b153501be0378609047a00b2037c06f02e216c4acb806b0c1200b4b9284db251a5c9496d943f266a4d0c94883150d021a3408f89ed06f229dc557411fa66a0902037c02d0c1206448ef89c125b60ecc9a083f326861ea43d5806f023e1bbc340847728f506461d994f881f3211c20d867c81372d946318c7480d7026c2d881910c1200b42c3928d00d65c940e58d1d08b208f434a8af703e203e406986852b5a25d44df858508861bc4a4440f9951227c44fd83830b3a247448b8887226a03e491a8bda847b0ecc00a41cb8c1200b40358191013616c42c3811f02b65c9494692db2e4e49244b8869515ee072c0f8cbf318b65c2c61241cb9512072c4f886970e16) (ReplayFast.packedGroup 6 0xe448eb437386e60f2c2f64579808600fc844908509f64082020c041007a00fc5fe4577927216b44be4573927225b44c6898112ee25845c38984895f1edc25e43bd80ae017425786a90981068630d80570aee06843c884af0ae502ce1de80b28343016402e860d034115de02b805d268a55cc25784c08acb016402b805b00ba269c3d889a087771cfc1dd8564816702cc4d591d88a03173c2678500834306842ac4565859e3e1228dc9992e81145e39789b48a1b13443c085058e6e252227bc0f315b605b2279d57118ad136e38d91030e01130e1cc932725e64a9c1a7910e88d31c3cb494191845e0642230c60b08d10ffe89f89a8853b1b3c2c440b7816e0a740584237ae3e145c98741c3988a08dc1ff81c306be2aaa1ffc3ff0f02070c261898908c22fac16784db18961cfc1dd89bb1ff22522230cc451892168c5558c49188a30742ce891d109a26ec1ff84c30bce000c2308c4309e62ef44ff8339122913ce62283ff0986179c00193351375118626183ff0bd2303462285e7000630ac555859d123e235c48e89bb03865a5488882c10caa1c545de43ff93760ffc3bf84610b862fac61b81c3098617045558033069a45641db8c490b1e52445d184190706454c117914517790ffe62283ff189511860e182cf0f06130c5558989075e54343a2846100be2b8428d8948838731140e1823798961ec43da82371891070e0e184bd1891070e5ea8c451556200c0e18beb070613ca0e1cc450d2e2aac0d28bbd0386234c3e78ae92581070e1d991f918861874a3c86cb181a45645d18733098621ac896865518561c4c2f3876b03861da2279cc45100645645d18bd5155648d48f989230b3a3072261cc45155612f462484f317d60e0c27b8ba3045e14145ea83a5246a21c442188d70f62312cba784c28a0b12f46248c450f625c9462544f7897a312462285a322b2214a279c4bd189231142798c4b07664d0c3dd8c4689e712f426dcc490f623112261d2db188512f601989ba87ff00cc3d88c4887d703b497a42f5828e4ca4a9781248253039409495b105e90e06a7581d522750026004864c86c7502c50a435d861a04cc9dd43358e360874389835685eb142c17a43178886114a140c49d2595097e1128cee849f06cc0d8807283a71cbc12f415f89c214fa08ac6cf0d92463a017c3c9098600bc15c82b7022a1ccc0af8663253105962f0823282bf0e8c1d983b707720f141e484c309e60cd4017811502be00cc39982b705720b143bd81651822308462b8c2f0e160b4c7178c450b3e20b41be8bc10e36121c3b5865506ba313436283eb0aed05961e481150e6605920afc7330b2e057c0b2c0032531057e01985970d2a2aba08ac33509e6130c1e483c507720edc1d983cd074604540af8597000630840b18c5482bf2bdc152815f03a6166439d828103be14342968003049e315c0b28c5485031cec96d8af70d8608bc16282a5050220fc461911511da056c18b872502c6216c610833b00062edc243850c862f308c62a80031a3a1784235969f1375074e361822f058a187439781e52166097c1408211108220fc42c91bb222a0c5c89688ed026a0384544811902b63474402846b10ce074c0b18a4b0685074e61096711845045627983b907660edc017833509860f141e683a3022905960b196de82bf304c0b18c06822b0a940af81150b3258dc35381d2822b2bdc11782c50e5e1af40f290b30502210441f88592376230c88a83170c8223b408a813502b60e041ff84890b2e585c544899f08d613fc84a836302ca432c37695bf1f290ffe20284bd0d5a0ffc2048a890e7a25c4293852b135211ac2e084c90f261e6493643ff982259c46094381a37608cc01685e30bc21aac54481f1225a5a54603415f8efe456ca1788010d8a1cec13884f7288256040af856484bf1af40f29638805f00bc12f83c503b9097e01784db0702097c261802f079a0edc1d983c508360ffa1c0c33509b60ecc1db802f15121cc427984c3078a0ee41e682330b82178c2ee846b2b16036457b82c5054a018452084c11156448cb1b81f10b321874962838116fe15ec5c0402f89b60cd427984c307920f141dc83cd074614140378033000630bc5c58c2118ae00bc1c096791059141626d83c905a6551489d8abe89b7165c19a84f309860ee41db83b3079a0a941d1858b09b614142f092db046615e42a38af70b324b141c08b8102c62e322cccc4f02c6307a2c5c3b91482165ca4645798ef6315c5c78bab182a30fc628822b0d36112c8e545778e661dfc38d876b088a15540a882f904a60182017c733083610542ee868b046615f42a886f1005d15262a385e10c35141639e84c307660f343bf85e1046615240b8958d0a09136e2ee92db09860edc1d9873d0b2e136c68e45458d96585c2bc9498866b15dc1db8bd9066a1eec5ed42718d5a09c219ac3c9076e1ccc2a28bd917aa15b494c4271866a09c22a2c577076e1efc5ec44db89a20f3411985452992089c81843ff87fe136a2bbc3b7078a45345ee450f8b2e178c287455380be047a287c003046513ce1e483c507720ecc1e684f30066154c287806f17de15b62a380028aa713cc39984c307920ecc15c82b70aa638bc94c45538066143e5f78bf30f7e2faa286d2db0d8a2442279c4f307661432119c02d0c35074e362877f0886)) (q (ReplayFast.packedGroup 6 0x44fc0e4c2db05e60722058c305008e01140278ebd0c42187c30e80b11dae04c409a8ecd1dda106477381eb1052207c12f8edb01c2162e3e3852180f601e421bcec126b23afa12fc621251e23ac12f441981623b5c09a8eed02623b3475e831f863e563212fc2db0393074477140b1860a011c022804f0c42187c30e80b11d82072406d80ed01ca3b6c766807b02761f1c7768829063a07ac77341c9860a0144027812f1d7a188430f861d28d24f848c284f50a163be49ad840d111a20bc0f581c881630144027812f1d7a187c30e80c9016251a49f0918509ea142c77c935b081a2234417841903933b9c18e8eed227e04ec76640b180a2013c09786210c3e187400f80170246072407280b104ea3b34244813b1dda0c741908ee703d220c4447840b1df210dc12f8ad28833188430e81e903d609d418280af002e46a21a3c3470831131644b866106a21312268c4d128b6148429544e189c206649f4458985720adc02c883287170e2c23080428af31dac3b6821f0aa2093c02d83de8aef185c016457387120bc22b4c77914e9159646091352c9a159216cc4cd0b2a0b622b2c4cd0b2a5a5a287d2c3065d05ae0198c0082d305ac0b440a3814641f41bd8bf089ef0b0429a84db8996187439688ae89a71b3c4cb44c58e261cd491592c7112e48b4b0492d506a6546c4684381944e118a093c1331cba0472004c34d075e049c00481b301aa0f5c1c084c489831efc62f400995c2049c1a68739059e1e0c00484c123c900261a6873910aa2b840938147120e0d3439c83af059e1e0c26983752e7e1a340fb828300122a1a269c739098353ec4938948824f56d4260834d075e0f645708783098a0754a118126898b0d3439c82cf0f062592260cae10e721c4c92a44bb82960e5a178c013156a2abc17885ee89170ec4157817526b20a1a178c0331562004cb1f8ab48027047c5598aaf05e2170400942f1955e047c559848b0027004c1788aa725b62ab43968aaf0d622a94265811f15661c2c3ba928d2e4a2a6454e81e509764624a73865708122ac4a1f8aa289775c9454e82bf058a2a6c9a08a9e89172abc1788003154e047c5598697154a122c0e185e30bba2a8c554876f145a1eec4638ab111ae1ccc99a915915362a641be8a9f13a6519454e86c50f41122e557811f14510bc625d811f15662abc9438a9905e21704a2e972525b62a7c54e8aad12962a6c9a5801285e34a1c54c84bb0b2e2a8c39e811f15662abc34b8aa50eea1304a2e972525b61e9454f8a9d05e22ab434582c5045e187439781e50af6122c55488ed02b65b3a260c11f15662abc2f080128977047c31b4011802213da254c01109b51186008846084670044119424f8022093a24ac0110a1d116e00884d282cb00440b2445980221162113c011044d00b6008802c8837004420d406b802201aa227c0110ad10a3e008828e8507004414144498022198a151c011054510760088494878700449ca43bd8022113a1ddc01114c50e6e00891c4872f004453d4395802227421c8c0112c410e2e0089156845b004422d41a18022452a0bdc011220d05a6008910081f3004459240b380224152046c0110119022e0088ff880e70044484405d80223e6202dc0111f2d01660088e2e80af00447ab404380223b62020c0111c9900fe008917c80470044011403d802201ca00ac01112d5004e3df81c28023004c008804100ae0174262951300b2016c01e40138022022c00980150342184c25d40158022022c02b8043007e017430685df13522502009c0110c22186425d401180224afc0454011802a260404589390086004c008803f0c2e52bc30985b30c1205bc20e80f8802b016402d805700ba005401ec9ad134d005601e8015130900f60458057008600f402e8935072e131200ac041002600442af816f01664d0c4cd93f512da00544be816312e502ce00889390026157c0b789810082016402b80b3036a0e2c19b839a81671704116898d132a022c02b805d0bc613044bb9573089620844cd408b927205a44ca89a1072202cc0bd8981011608b42f185dd131a25dc2b98985163e0eec4b9417b8bc21592059c391134226540b4805900ae016c02e80b30bc205ea059c9a1002224e4009839502de15dc4c28169072218343048981011615e4059816112e50e561c881690bba022a1c8c08b0082518c11689a102d2010402b805d29f24a2c3d493f509821bdcb9c857282d32b544ca4041932a05a40e1805900b6015c02e8043007a1314020924f072e1ee44d341698082015c009801100ba05b49278391101a05a42ed84c08723004c020801102da0ecc045c5651329010604580410722184430b83bd078e1e5a1c8c4a901150106045805900ae06d404589390c32185c4ca89a1079615dc1e683c7008215945618389266a259a0bdc7b1134d022e0bd893900b2015c0098011072a043c4b38391132a25cc1e1844900660e744cd91610ee605f4309808b285511264ca83a3134215dc34b895f12c20ee42b2439580b2004c1ca8399073704341c843959272015c0089161083a0e441ca839b142e26544ad856505520ee44b0442382c211221c8c9390846062423e94ac82f70ecc02b805b132a0ec41d7896102f60aec9d6856482f7265449c805700220e44b0e838d22c205ec4ad4391932a159402c805b0066) (q (ReplayFast.packedGroup 6 0x1b7c1228ebe812f207c3f3953f2a363afc22e809681cb0c14310861d000a3b9c0f58129019620c4471882f1d9a009c0238ef7029200e40118efb008a1f6c05c839b1e021d4432d40cb8252001477383050c421874072913f281e0b6c771820127a5011e02394b11d99011e0118efb085a04a418d8ef1029200147738305008a188430f861d09c6011c442887f10f620bc44487fb03d607b4103820304ea09fc7808ee91d8219d4065843925763be476d840b27b21224a558ebe8253001477380231df60c14310861d1dda08140f58829110252c476681291dee04c6216804682530c1477680051dce0814310861d03d620a40118efb1062238c04c8f0129623b3440f8123816202f63158ee28163188413940998c3a1d5c10884310cb5001618e8eed00463bec18280450c3a00147808757042210c432d88e310d20d02023c61f2a49001618e8eed06560c9c1828ebd0c42011c094832b064e3af43788005026202c4774804704320c7477680231df610a401d80450886441476f80c502463bdc1f4862b08ba11dc23c8ee31dfa3afc0c98098800b02c4774804704320c7477680231df60c14022861f0c3a13d428e8ef9007610a4206888d1112219c8b782db227e3b340028edf08864412058c0b1008e0c74776832b064e0c1475e8621017a04a6380935b0c5244fc7718ecd05c6074440f886112ad02f619583271d7a1bc405e812902633be421c89ca817b086422191051dbe030405e8ebf1d820a34a5a412980463bec214803b008e0c7477680450c42048c77b862b03ce3b8c89f80291d9a1f6417188ac8247008c77d842900760c14022861f0c3a00aca60805510ca223c43d840d07f214d4271833f1d9a0b6c89f4047863a3bb41938ebd0252082c10680f11dc63ba40dd83030162011c8b18145011902c6090808c808f094c11683ee8047052c023802301623b9c18e8eed15d604a4108820b041a1bc42858f011dc63ba42228453290206ec31585590562189431791cc8163008c75e82050402081c0588eed1dc63c043a2850b0632253a058c205040e013e77695211e01008e0238ecd004e052c18280450c4218740118ee7007207ac4138813009e3b7c05881311d8202f43e584250aaa17d40a5804502463bf40c789f8826302c418286210c3a008c77381eb105200e40238ecd004e187ca688edb01be1f1c03c8ebf1d7a4d62091c44127cd02c618286210c3a008c77381eb1062223c75e861f09ea1d1428881230a1614549ad8eff1df21044244848f1d824f3424d8331250251f42c283bf299d013e18286210c3a008c77381eb1062223c30f804f09ea144428a80511dfe3be47808411088a1224247861913b23b02027c3050c4218740118ee703d620a401c80471d9a009c75e861f29f63b6c06f858a8047011c7668305063a0c9c1958eed00463b7c02780b1087a041e30c811681633bdca7d8ebd01621bc40ae40b19db602c430a860f1dfa15fc77f84e70ac6306a058c0451d7a187429681170e8e4ed421283411e025504432404f80463b7c18e8eed06560c9c0238ecd004e0c140228ebd0c3e187427a850b0a2a1c0477c803b020e3bdc213840d1116222444087cb009e02e427380b0820f10f408386271e01041e013814b00a203b444680b910ce00f44ab82131dc503b628a8ef900760114028842b2a69008e023831d1dda3b340a58305004604dc0768ef7087a041c0d48813102e222443189571dc601440974107829604c42ac40ed829604dc0118107063a3bb40238ecd004e0c142738efd01da24ec09987470076521c77c4133826e011409991e3085e3c0209bc0c51dd208541cb40ed808e3b3401380450a2a3be401d842723c6030475f861301031104a014023808e0ca41938ecd02ee063c0c58edb1dfa3afc07694d108ea01fc9f0850b06da51fca23808100461a4424083f0820f0c74776804706560c9c766814b060a3af408382e31dc604dc38089490c5218b4a438f011dee3be44aa887f11120144ad5413782961bc42859504826711142298559017204c63a3893a825f18ac78041299d7a0814108820b1dce3c0477183270656253a058d5950c2a3bf2028c61f0c3a13d428a8ef908561032027c61f07f20fec212845d0c325622023c04f008e3bb475e820500a1013e89f83051d7a188430e804f104e07ac028cee706565632027c04705b63bb41828045048d011e75e83212b190116310861d009e011476f8139027e04cc7668eed1dae011c182825e808f011476f81331dae04e4766813f1dda050477d812f1d7a04a2022c0b1008a0fac76b81312b7a3b32022c0b1008a3bb409d81351d9a4ca476b40459db6011c0228ebd0c42187c09b8ecd027a037c77d814300a223740e4c5210f89050e0988ed7027a3bec0588ebd0e3608da028c0b12a523c04028804f0c3a196c32c8747083227ca09bc0b100a23af430f861d0392222c09b8ed7149e44fc27a871b05da10342918ef8826f011c0228051009e04bc310861f026e038477d858f0286207441287c510f601ec03c8ec11d7e0324a80845d07ee3bdc21e8a8303b200f22c7c1c911be02c4028804f1d7a187495695290ebe3c044f986590833088478141c9809e207ca4281438c420722058c04f0c42187418280b11df604f409b81431d9a3b5c776825f863a3b9c0f58829103e) (ReplayFast.packedGroup 6 0x3b5c01b804515020144774821114ce3c02028c0cb000a3b5c01b899080731b5432c400f801e3c0430f8001085e0fdc22e81511d7a531c4a393b32b1a110401086130c1a3bf42bf96ed094d00862aa87370ab9003e0a88ebd001e3be4ac6808d1dd2011430e86870eb613d4ad983e30bea18644448edf102603140d6400f82a23af49f2958c801b11140068ec103460334776804b13c6209c2758efe801b05440468ee9088a001476b800d0722114c7768a731dcd0036310861d01a63afc0068ee704f612140f4400d81a63afc03b80051dae0114323800d0912127405487191dfe1fb42758eec801b191cad08265004213d4a938959060a09d4297811c8003221443f8881105e1fb440a800f1dbe00042128053009a10b421784271df63c0477c800d1dd200e4766804b019a034c7608ebf143e541c13a827b09123b9cad0802112b1012e0028ed70c4218740a8839108a63bb4bb38ee6801b00042138ef9085e3c042168efb084a003c76f887b0ff621fc3f680051dae011404681511d9a032c0818efd0c26523ca018afb09123afca838ec08003003c76f887f0ffa221441180051dae000477d800d1d9a054402580b9018a04dc0768ee91dce3b6c227835d1dd9012e0068ecd005621ec0008efb000a3b5c01b80451d7a01540258ee9041a080c10782091dda3b9c7808ee30ece3674179831f28ad012e0028ed7006e011443d802b00aa07fc0008efb001a3b340a88396801b00ac43d80011df621fc3fe80051dae00dc022890b09ea012c02a803b1dd20034027c44f1dd900360028ed729760c141058205001a3b8c77385cd1de1012e0078edf10f61fec4428823000a3b5c022804b018a03047748ebf0196113c08081031dda0b6c77e80b108fa027c771403b841a083c0274001801e3b7c43d87fb000a3b5c0008ecd01ba138c0658194800318740028ed710fe222407b8ef9005621ec0078edf00763b6c3fe87ed110a233c4118037008a0144033814f1dda026478080ed00aa082c102820d1dc63b9c77481bb0c8e25641458275051a3bc476083870002029a07bc4fb07c503b6310804b018a03047748ebf2a9e271412181cf1dc50146015887f001e3b7c01d93df1db500ee3fe80051dae00dc310861f142a038449f84fb0f8a3bfc77c807b00f23b042558ebe801f2214417802b01be00ec0288efb09c63b340a693df001e3b6a028c155110a20bc06f887f1112233c0028ed70c3a035c2208619007a157408b81ff0e8e13d432d83e31e023be4147845300a1037e0028ed70c3a10b421784271df63c0477c815501ae0c5c147805181f6011e7738eed052a3b8a01dc87b0ff621fc444802b000a3b5c01b86210c3e187401d8ecd01ba4fa43e28075008e3b6c0288ebf00ee3b04aac84890816115c77c4051807621ec3fd80051dae3b349f4861f005621fc01b862101ba1f144ef80471db6220445c80451d7a4d64aa88ec100a2054c77682e31dc60974774820d017e0152028d45900a2186477d4051a8b217d40028ed7008a14fc27c86111dfd011e7668ebd02fe01ec21b403b90fe00ac0028ed7006e3af4310861f282a036c07387c50a423b6a007c87f000a3b5c01b8ebd0c42187c07081c8800b014400294091d9900160028051028e003c77b80450c3a4e8427a803b111622e41f18ef90a2a3bec21684e30a7e17d4acc403b800a01441f58edb01be003c77b802b0c42187c44081311df6145477c803b084e1f1c1fb807b00f2117476089871d7d003e0078efb008e3b7c30c843b260e4412007c00f00a102be30f861d08520d9a028cedf008f001499480508073032c0d4402387ca561c31195270c8e070424b8692801f10ec0078ee9000a0114310861f028e44141f580d703fe3b6c9d092f5265213d400b80db01de3b3401380231dda0e6c6f68f011dce10c401c80471d8202fc03d91e8808f188422b863b1df1008e766801703fe18740118f01043e0c5c7718ee705c6330c13a827b015e3b02011cecd002e13d475e861f0c3a10c404c88dd11be222440f840d01623be4771862d01ed003e002843b001e3bb40238edf028e441404681ff04363c0477180231df6026446f881f01624ca476640238046041a023c005008e293c028cecd01960bc2023c00f1dda10ec0118efb0c0a011a011c0d9029612ec04688ab03fe086c7808ee700463b8a007c221001d011e21d80ed1d9a13d40d38047024610c40288f00824714c4022854302be00b477e40519d9a01440228ebd00a610a477c83e52b0e188c3158ee30162207c40a89f907ce0a2476040478a6210ec076805109ea011445f88bb1046233c40b80991e02011c02681ae808f3b3402881a7008e012c09140ed89ea036402281450786023401e88ab1dda3c040ff821b1dce3b8c0118efb01cb1d5c21888370131032e0c58177031e3afc76d95971df90146a588ecd031605dc0c78ebf1db63bf406881c4808f3bec76f80451d9a486c77e802d0a8622ec40b8a38804700a430e805101da06dc4464005800a3b9c09481490046081c1018f01011a3ba2007c43b01b2003a011c1290046087418286210c3a001477381eb104e204c0658ecd008e3bdc21d9105001e3b7c0698dc11d7d008e18286210c3a001477381eb1052207c0238ef7025205240118efb1dc626e412180e508623c0404682251dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bdc01b86210c3e018c3ff87c7004201d4a7f8ebe8043003c77d80051dae003476687f509c215dc77e401b800a3b5c0068ecd01ba003c77d802700c61ffc0008ef70c3a006c244840f1df20084a9f8ebe8037187c31080051dae003476680dd004a00dc3e387f5001e3bec0008ef7087606fc75f84e100ee3bf476084772af9003e00d800d1d9a00ac76f80cb001e3afc06080231df2001476b80450bea18340d58eff102613fc47f401b801a3b340158edf019600a400d8ec100023bdc48684771dfa180c555402b8052006c76080011dee10ec30c89d88053006c76080231df2001476b800d1d9a187c30e8489094a3bfc27f8411111e201c485401b8c3e18840028ed7001a3b3406e8025006e003c75f80770f8e1ffc3f787c500463be4022801b121652ec50f84f5080e0c1413a803503c23b9ca178ee30076082c0278ee88037001476b800d1d9a03740128037001e006c75f4023801e3afc0028ed7001a3b3406e802500023bdc01b86210c3e0f94010950309ea008c7608077240d008e01480011dee0f940078ebf29ca3bfc010950309ea55fc77e951b08ba008a014c00f1d7e0084060808f1dbd008e0068ecd0332001476b804512161f743ff85f70fce3b7ca8a95591db500860028ed7001a3b3406e8025006e12242508ec1003702ec03b802a801f000477b89bf00360004a7f8ef6801b000477b843b0c42003c0a88023001a3afc23c80d300aa26fc01e8ee3003e534cb018243264e073c9e8804a801b000477b800f02a210ec0028ed7008a00a40068ee9089e036404683971156086c0168eed1e023b9c7718829105e10ac186881f100a3be49e289d705b613d408780db0235003601480011dee003c75e800d1e0210ac77c85132b190036011800f02a2000477b843b0c4200843f9800d007a012c10f88291dc6207c5a540218046000477b800f02a2009421d80051dae00dc310861f105e012c0668ec100ee00343f887c901b60432006c00f0052013401180d71dbe003477c80cd1d82000477b815108763af4a838a1f091e09d413e827b1dfe3bc4773860d128a23ec0108509276a1d841918a6c8053008c007802500023bdc21d80051dae00dc022861f0c3a00a444487ed104e00b477480c30fb6233c01c8f010096035c0668edf1d820034a838ef9091e103477f84f50c1a251201cc0230c3a00e2016c00f02a2000477b843b000a3b5c30e844f01b20e5c455821b008d00a6011800f004a000477b80051dae00dc022861d11ba1f2c06080c31dbe3ba430c839511f63c043a3865a8047000477b800f02a207fc1cb8ee9041e082405e8f00801f000477b80051dae011477d802700523afc0118efd08ee55fc9ed8ef9003e10a400794151112223c76f88b7100e285476d802d0b72150c2ba80528053009c0008ef7000a3b5c23c953f015a2a4477c8edf1db610a41b1800e8047008c771802900463b8c0008ef71dda00fc0978027008a039430094151dbd00fe01280011dee001476b80370c42187c06d80e70c563b6c78080790f9a0262014c2f32909008e0008ef70876008c104820b1dd23bb406c83c28047008c3008edf2b7a00a476d4023804e01140118f0108620394776803f117a54ca01fc02500023bdc21d80051dae00dc02287df12a602e41e18ee8804700940008ef7000a3b5c01b86210c3e187401f8eed00463b7c06b814d2b7a2bb476d8ee701c201e4b3182948047009c01280011dee001476b8037008a3af40608193015e049c77c8305061a008c773403f804e00940008ef70876001476b8037008a053c1478391011a3b7c05c8ee9032602bc0d58ef9012e2052014c027004a001476b80370c42187c07080790f8e1ffc031402789ea000477b80051dae13e427d8eff05023be2012c0011dee009c76680291dc6009475f80551df6034c23c861d131610ec0028ed72a7e299457a862b1df200fc2328f0109f63bb448a875714d50156069843b02a2299401e402b8c42187c534400f8c3e187427d840c800300040078efb02623b34015814d0c3e10b41fc84df1dfa0fdc22e802d1345014e2fd8efe8057003c77d861f000210b41fc84df1dfa04c476680051dae18749ef8edb01c201440298ef9005a00aa029c251281603da015c0530002003c77d81311d9a187c21683f708ba0fe426f8efd00a23b7c0028ed727be3b6c070802b006e01143108677086a042c76084bf1d7e11c403d80d902f21f1c3e28ee90fde1f643f28093054e287a029c001001e3bec0988ecd0c3e10b41fb845d07f2137c77e80511dbe001476b93df1db6038430e8489081e3be433b849d1d823bfc27c93c680a3185cacc400f8002187c22080511dbe186400783f708ba5622007c44100a23b7c0aa80d7007a07fc0078ecd085e109c06f8f011df220a414780fb103e3bb40588ee280a3001476b800f1d9a0374000861f00a217d43098efd09ce462c02683f880a3110401580051dae00dc02280511dda055c227855d1dd21d1c3b380c51e021b54217865e80a3003c76680cb0002001476b861f00a23bf427383f912aa52e4339842f1df20c1418684f51e02147c77340518c3e00040408ebf00a211741fb84271df2003c76680051dae03746e0881507ea2bec76040518182001476b800f1d9a03740158051084e3be433b8ec107ea28aa028c0cb000a) (ReplayFast.packedGroup 6 0x2c405e902d03ca2fb405cd1f914a5012616f8d4f1aa61efc6a8400580160354afc80ad000a0c14024915b079a47e400580af94022aec27487b9157901260568005058a012c16f813b014e002c06a83d5079a0a9405c830d015e2f0c05d87f70ff21fac43383430ace07fc85680c1237220fc88a88ed03020aec121825d00923d62060c6af0d821adcae68d8a81770b7c15289a512c6488c1c18871114e362205cc2df01aa40b405c90450ea62f0caca87708173081416f813b072a41043aa834310c21fd440f89a5203a51d47bf80b9205252dc0e682432aa23cb205cc223056a090c12e8f2d032e02ec9f14005814e012c182800b07a60f541e6848705ea0be405880bd205a08140f2800501724112002c2df02761d4c1a1886110ca1fd443e89a5203a51d47bf80c1208205540029459084a529479640c18862214c32e40bd85be04ec06e830d015e311c05c90c904220d0c43087f5020a52f44d285a1032e418c251802d138a54b47b440b983b6562a057c7530eaa43241ca90c4815b012c05e804d015a02e416f800b015d02b6053830500160f4c1ea83cd1dea019c057807b285e244c9d092f501e203bc28280ac817b029c02583d307aa0f3486a80bd01822a640b8819724f25a647b040c1814e0f541e683d321aa02e45218a988173002c05c40bd814e0f541e683d314122a6205cc0ad01630f4c1ea8b0b072a297a057cce519d21efc67340ad91423492053c3d5079a0f4c053800b03864a1403880af16021efc0568c5e815f002c0e183d307aa0f34038928518b22c04056d30300f31ccc03c8978814f002c0538305075a070c3e087bf01520e945d48033175502a65f8803317e5029e00583d3038601c48a68b0122b2027e2608c5880cf0f4c18283d5079a0bd40338912810317b437986f900f30e543b540718f6e1ecc3dc85a518a9012e025814700c7002c917404b80960bc202bd42f055e5202025c3cd07aa0f4c0258035042a0c14005806300ae0f3476883d51fee200400583d301aa56548038755229a01c43b885ed06da1b1c157942f22b6191413884f080e3017c62385f92015018e1e683d507a6012c01a830500ce453400580d52b2a20041e983d5079a018ca3f836d0a6e17b474a8a5280c70f3436382af22b647e40314067842a002c1ea83cd00af27248fc96ff112e294a025cff51ffa0c2c7d24035862200d47f3830d1f4d00d618583091f4100b63eb802c801718440054025806601e4503400b81aa0f54005804b00160f5411186190ee1002e0d880350226002c01283d307aa0f3430b808d013e01c415b821b042a020402b912300f224643cb87951572281c0b886810dde01ec3278bc300ce319c03b8acb0cae2c1204fc025056a093c0d8808d079a10ec04f87a90dde522204fc025056a185c35586e481030f341e9808081274c043724081a602019694286e480af0de402b8a252742244c5ec800300ca2f6a02bc05700f6435487487531785002e00582f080f70b744e7406795e22f0c3da8af28017009403d8081001606c41ea83cd0126019c04cc04d0dc9019e39f8066812f1bbc1504093804a52d4040807b006a06c41e983cd00e20adc10a89e515725544a8e9123002e1b1ca348a25289611bc01190611f1209fc83b4081804a0f541e685890e720ad4b6d8223248a4f2203dc02503620f4c1ea83cd288e0b3c1b782b52db6143c4f2403fa29a0de2005c3d3006a00fc8a6800a80f32d6c23095c6801706c408986e527865c9400584610bba1b1c0b88077830e281201fc1b1006a00941e983d5079a086c01f819b0b12453403386e480eb2aec55e8cc50f6a2f0c1bd8e1880cf28948fc8a5918dd00fe01a802507a60f541e686ef0e721d143a1873f0b220cb4a34801d11064df437240358e3600941e983cd007e1df41cf82b510a200d42ff403f80ce0f541e981b101aa1b9401f810d001e086c025c24f00b2012a033c3cd0c220f4c01280d50f5247e49a186f90bfe130c15d40638dd629442b783831791015e24f86eb0f5e288a029c3ad0a061baa023c7c311264022022d0770f3a41f2012c04d079a0f4c02382af036201cc1ea804509724e8c029805505e21b94ae982db144a0bbc946838123f217749d0942d22be05c425390c3030a41ec873903d040a009202ac54f0095014e157804707a601341e682f12ba61e34027c473171d012e3338770808b0f34230928b0c2a0f540268045079a118494581b1009a012c039404d87a64532023c3d3229a06c404680468097199c3724047855e0acc1e980d5008e0de49558e950de61be4151853919aa270c3da87b117860e1466c4047856603541e6804b07a60acc0d8807301aa0f541e6877100ca011c9478611251605ec30b84b512ba20645228e84808f06c408982af00e60f4c1ea83cd23b60de4178804709724e8a025c0590c1e4a2c3724047830e28142308615251601163b886e4807f297c58583fd00b100ee39892028073049409584d501de2a3a01bc77d0f061dfc3c08edd00472cb401187b118c100d637c9420805b431c3eb9043061a437a015c73703aa1db2014c1d5266d009e2228452804b03841858135067a0e1a011c23f187d00869cc85ba8037156c178400f859a0bea006c34f2e660bea002c21b00ad000600d800f1df6009c0028ed7001a3b3406e80250002)) (q (ReplayFast.packedGroup 6 0x14c2d48f6a807f0f2c032807100460d341f583d1004a00cc3a3803f251e0014a3f802103e648ccacc805101ae05ec1dd895d09ae031402084a680e31844acc4065804a008c1e8835700ca01c494291af27021b92038c05f02e217748a686e480cb009403883572e4a008c1e8806502e224643724065804a0d5cb92806480e300941ab9725075100fe06b8025086a00f2011c28f007e00941e883cb00463222034c299018e0a6a011c0f9019e0a4c002923300a205ec1dd843b0c2210d49d1950127960274355801901061604253806904d6564ca4587ab004641ec1a5907e80d3548c33d86ef0de21ea42928241019500fe06b8025007e0d5c1e88045010e0f2c00281b500b201c406a948500ea01a44f693b12b9a290c1a58279077602d203ad48507a201da038c3d1000a09a403e8069810e07ca012c3d1004a021c034897f03e501a61a9809300d2087404380b9004a0f441e5800505260de4ac987ab00e900961e8809306920d4c98380690796014405c809f052601c4a428183004a0d4c1e586e50f561ea434086ef2989027e1e8807d01270d4c1129307043a0f441e580510172024c942891902e1024e04981710dca1eb43ac863080ef014403b403f807e021e1e8914c807f00fc1a683d10796021c48d873f23f25c9402f845b00ee4ab489f80e9003a098a043c34d0dc901f6028807c807f0f441a6938f000a00fc4f6914d278601d201fc3d1271e00fa03ed48500ed01c61e883cb000a01a4983821706a60a6423f80710efe4a2c36685e3016d01c637280510f2d011607583cb000a01f411c808706ae01140388298810f01a4233407d91e6232400283cb00fa36e498380c928ae03b414c81f923361cd456b809e80fb0f2c0d988f3000a0144147807d0532085c0fc919b1bda0d5c21a968080fb05c4aac8085223603d40b6404581da00141e580df06ae032402280eb119257fc0428239037a05b407980f50a365692022c357019206d407680050796037c8ac803329020a5c038808706f203bc03e860b008a008c3c08d8724b61a4a022d0691e7241740228a3e81df05c46c3955881db0f2c002835708fe522c03880c9007a03ac4799559082607e2075c05100f9037e118826f0d060a1a03ec35701be08c415780eb079605d406481b5007a153c03e826913da035414d407d80fa4f34063914308264e4206fc0df01d752140c440df86ae00cc8ed8379000a0f2c06f948500ee547493d801903f20a62073d4e10311037e39a80050796037c591927b019201dc0da803d23024b1a06fc68f04765384a8e807680e300141e5947f03ea07e411c91db164655640648413007900867488235246603ac07680cf2d3200840408401002900867488235246603ac07680cf29ea0f2cab7956300421a14acb857c80430f2c3b8821f06d256f489083b1285e0fac067852928ba00cc3148667049e0084256955721f6037c073807081db0dcc1b840eb87e60192073d049219a0c3487140e58c2a106a06fd01505be438a06ec00708f5036e8b692ad01d20dba06ac33522be192c96a40d38b322fb2068c3370bf9033638e8c5e819701d4011907c818b43d481e90ed21e220642a0408b81162862061c4090e0a44b2060c733116502f62ca881a8177194cae5864e8173184402f40b18de62c22057c78109a102b63798a6c814f05842b2409f91925bda020c04102d102662cd8422812b251c075408d8c2615da040c3d7000a0f6203dc449109101e63ba866c80cf1ddc47840578dee141a026c7791685012e1bd819e801703442e3400580160354afc83cd07a6002c002804d00ae019c03c83d5009501e6136855316b501c669e8d410f7e350a033c3d500ae1c4c03c4057800a002c06a83d5079a0264019808100ad018e4a48683223d015e0da814728d620f45ec404d80160f4c06a83d5009a0bf4575404d8e36001400583d5009a00cc03c80571ba6372c3d98dd4809b0014005804d04d9015e002800b07aa00cc03c883c80972794637404980e2027a023c08d072e1dc2002c005029a018a002c3d3001607741ea8081079a0f4c002800b25d64aac98382b4800b002c1e68557012a013400287470172485a002c0d5001606d40a39595000a0abc053804b060a0f4c1ea83cd008e4564058837900024354779891321ca40dc02b830f060e01ec85891970092159c115886106b61fd443780c313bd011e04a80d5001606d40a38557000a0abc0538305079a485c05691f900ce095c023409581aa002c0da81472b2a001415780a7060a0f4c1ea83cd0ee202548a680ad22f2019c37c825705de011e0238b18815b0c141e983d5079a2f0c1bc807b00ae244a002c3d3229a02b4053830507aa0f3400280af23f2456c85e81e517da0f348fc83d507a6435405d8c5106fa51b43df80b11b0902ee0058eab1d520df440180b11af902be053800507aa0f341e990d50016294c05880ae800b02b4053830500160f4c1ea83cd054a001403380bb058a5afc4388843018202f40ef942f237201ec3608bc6817b035405e40c389ca1372060c30501aa47e48ad80bdabf2244a05dc305017647e48ad92fd17d902ee18280d5009201ec10d942f122643040a393a103ca294c5f6844905061dc2024cd4f1aa61ecc6aa4005815a029c025830500160f4c1ea83cd000a012424382f505f2) (ReplayFast.packedGroup 6 0x1149a581b10366008c91e852900f61dc421c81250cca4aca05cc033090500de4648036815302a42f085df0b8202fc05c85470e6e4ccc41980bc817f02a42f085d911a902f605e87b117b22f04610872b119902f660b8c59178e309c34b8389145902a605480b98066178437240b7806630fa05ac0330dc9006e019801a815300cc2ef8c150bc2317c2ec8c3f184a29c44628887118e227400d87370a8e1d1c22586bf08b6170427a85f5266e18445e2870f01fe02f416c842d09221014054849305c902a67708fd507fe5992053cb8b17de2f0416094368107052c041405f80be1efc5ec87bf28da029c05487332472195416d8c4d074a0b143de822f0d7a509c8f795ef03a607944358135041a0d0c07088d311b6217c88a87d50fda1ff44049235050a04641c180bf277203f40b340a98e66198491c40a7a8da017c13a843300be1efc05386bd045e09d41ac877517b20eb44c7899317820b140f2872f0e1a0df49b69203098e4b14438886f026a083442188d726460a14435851701c602fc27e842b253d029e3df8c4c80bf51b43df87b300be028e62c8bc10efe0edcb92834708c5017e3df87b30e1a0b0402f80a3015202d40538c592b46304205ac7bf0f663164b5a8c2e81531efc3d9969118b1029e3df8775189a029661085c913c1028e3df8c3a80bf1efc3d9805f013e568c62c409f8f7e304202fc58d0b8a0df4225805f02c20bc204ec61d0d7615a202fc8750ad500ce019805e81230b04b57408980323152043c0190c91020e98787392a0901d6a2785d90122020a01dc07517dd006600c809d013e1a5c401808901462ea401d8c3d0bba5c9496d8bdb189e021c0f28013182646cc46987cf014a4b045e1934117e21b9c61140a5813a027c00c80130b5a308a01dc0a30032027c401809d1752022427a86970eea157c01d8bdb2e4a0edc04996912c5e17045f88c4f182608bc568403b8032027c04e80890d2e00ec609844b0b9e0294627873b0d8a47e4a3283a317e2298417840a58b9e112c34b877513de231ca0982f08077157c0518019013e200c04e8ba9011213d4001944105ce125462783a307660f1c0f28bf102e2004c162822f02c20e0c988803b09f241e2051c09d077247e404f8803251a17740dc86cd01121a5c00c8c13187a313c009859b0149022604e801901124a1c618408980322ea404e80190112304c2cb8c308113027400c80a7076e2f6c04f8803013a028c05383b701520214a2283a30d6e1a5c3ba801917e230f40448c4e8153006461840a7813e200c04e8019144a30c2051c09f1006027400c89bd186102864de83b301465c92020d72508c6010204fc01900cb019462d409d8032019437240198f6a1eec00c8c5f0f6a00643dd809d06b207c404e877b0db21ed400c87bb2e4a5a4451383812c5e17746288c331366305461f861d0e424dcc38482c1099e4fc204ec6d90f6a00643dd809f014202745f98bdd2e4a246c051c5dd012502863dd87b500321b6404f872517e630cc1d982e723f23054628861d08124dcc46988d9118622d405085c10bba30fc3bc844b0a02133ca37874f1202056c15f95af136502863da80190f761b6404f8bf307660b9c60a8c3323f231449b991bb11ee1ad4518928d07e62e3c279869b0dad027e4de8bf280a302142ee805081271cfc8fc8092813b0edc1d98d9e81270b3c9c58e5122ca01b413140918dfe0b4407981a08113112c1178088810f02342a24085810a31a404696cd257e1b92042c08d28964474a2797272491020e3a28eb480db4e0c036917a80fb016430d40778b76017e03284af003300cc25e80650f82316401980190abe01dc22e853c8067023495f4019adfe4afc08f808300fa00cc00c8bd28067020c019805f251a4b6c8a6837700324a140328be917762e844158c38803300cc02f9285044e4b6c4dd807708ba1a8c38b914d26ea582c00c801d11e602840888d1d0a5a03442ab95ec810724d49428065257e306c08f807d2e1101de94280772dfe020c0438085023e5d2c1af8bc8810f5d2c042811f0066017c96d974717da2ec430e80650e4a0c14019833b057e11ac5f2971b24bd021608f8065006602141828163257e16dc02f92db251a2edc0698a2f06f620aa042c11f00ca00cc38b92bf25924a2403e805f25b62ebc2358bcf18d62f5a041c11f00662fe495f831500fb0d7c230972480ef3014ba58077236a5b54b7f80331376157c03282f118da348c6b58c27178e133429d82c101fe029c9024077a50a2fd203ac163184101960198075286a4a1403b8065224649f462386ef05e2017c130817100fa30f45e18bf118ba0dec907907d0b8a304a03ec17104c22f0c3cd976520fa0dec0518e0680cb0bc403b8075250a00cca1a878504c24afc2c385b7188e0194054822b187a0ddc5e182c106c221cc40787d310de221c611870f01fe13341754077adf601d603a8785250a02a203ac07505e205ac350803301224afcb7f8c2317860b042c3837f04560d6407f94a90e1e45a413081c70b661f44b51805f087e089c2014075a29a01961ce823c80a71a247774051800608ca022c547046501062ee805e807f00f41c884b2804b567c04284570a4d008e0a98023007e5164b4c802502f500fe011928f07a20f2c012806500660d340228071268600fcacc805102f6))) (q (q (ReplayFast.packedGroup 6 0x1b4c03280e90d6e17042f380b70ef2112c13b910a8177034c00c8065011e040c04ec6c527864d4a047c0d3003202ec04786c525b64f0c25b408f81a6006405d8597013e017407081c300ca03a404780c704521a6c06a809d016e179c28696b71a3a5c944bd83a3005e4aa407180b91dca472c85c848d1f2502ee069800301a6023c063869b0032019407486b70e26030433093f90caa0354071886b2376525a047c0d300321c4c04740ad81a6006403280e90d6e01742cb81c3013e15a405b80eb12e1023e06980190e660194074808f0ed21dac91580030ada12642a5833901c6005405680d52166035c1d99476815b1ccc3bf96372d4e4b6c0568518811f034c00c86550176030c00184990a9a152c3b3859700b6023c1ef40c38caa034c00c873300ca03a435b93f912f2038c1aa803901de0ecc88683f3022247e436585c10dfe035404f886b0e5e46ec47b86d70ce2030c3f4935101d903be069801927f225e419c80e300ca03a406b90b30cc2035205dc0d300321ccc03280e90d6e1dfc00880f924e615b402e83a3076e035c99a897901da038c077822f06720f2c0e9873110b608cc06a81df0f46194c1f680ba81d7179cb9284511a39019606983b90022070c8ac87c100c901ae035861a813f03ac04f8c170f62304204fc09f038600441db8112813f027c075411398222f3408988e118121cc4075801928f24a4420a82bd17c617046058bb513ea0df452e8c068227044c07587a318221efc34b8019038615b411981b10135044e0758011013e070a016c3b9005903e61d9801081e717b422280b0813708cc02e934307464a4c96d8733242a4cd4a2f83c7076e0f2c178812b0ee20b0c9fe809b177230645cf8b1717cd039e39c834d0e360e64509935f0a9e15e205fc0d100022e62050c7810e720d3438d884b058e2c4457784ef133a18ac26c8333017e07dc1de84c481270d341da808101a24d7c425854f0aa219a4127845880db0e9c97791ac80bb00442a380bc80af0d34040404d8e361ce491586610099013e1c68080809b0d1416395532dd652c417f4011802200b608982ee803701cc1ee40118036034c008804d005a4fd42ee873f23f23944167806d04c50136008802d24ca4fd2008c2e7144a47e400d802d2a164fd439f85dd08c2013c9c580110d5e1dfc0268c3b174e078c0ef8c4d185e304490e91e6809b17043c38c3b17de1dd45d38c4d182230bc117861d089601343f08bc100ae4d6a027c2e7250100b6173928105ce28948fc801b17b20104a308c3b2686118499780d3002200b40d28e5105e207f42cd81e31a22346c6739413099e0afc3e98078805b034c1d68c3b05e205c42cd8c6120fd0046002801b00220b9c8fc8a25005a2f64a8593f50d5e17042ee8bef174e034c61d8c4d182230bc0268381178101361be870d05820642016c01b002247e4173841b009e0a940698775060a0eb45f78ba718763134608822f258a112c3c491ca8023044c3d484610bba47e4512809317b2034c8ad82f100220f3c1c78061025600b42cd8c3a8023044c3d3868d25c24e241b68081238245b463d80108037289400180190e665734340801b01b24a6488f801480370064a30804d00ba2b8c00d405d944a000c00c95cd0d021ccc389911f00ba25e204cc7330e26447c0eb897902a603e200dc019144a000c39991f925320d340fd8a2500064cd49a18461014251840b8873305ce4a048fc877f0026026400d81e325320f3c1aa80e681430064a3082e7144a000c940934308c21ccc8fc8005012e07ec00980990036078a04bc34d150e4fe42f6946b012e08641564099972e2e7c5d28ba1163e2e6a036ca252ec21cfc8fc806d2451013e2ee87a90f561bdc8fd404d814247e451282e701e601345c182a9009d01361738a2523f202840798a6f009a02dc07585cf023101361738a2523f2004c04c861d0f1e1a5c02782a9170a2dfc2cd804c809f004c0278a2500060064399934308c24ccc00d80d121a102665f68b8901aa30e46078c2d0b9e0262079c0f3172e2e7c5ba8ba517422e6c2e7822b0d362b42050ca2523f20b9c08987a70f520284346846105e239440fe92e12502006c0f18b9f16ea2e940748b9517422e4c396869b1675046605b80ed01aa031c0748779089623a208bd2b705ae4ad205ec0bd02c9044e08987330081044e39980fc82230ecc975407580ea0212072c0e527f1043e02481c2821b0d44040410b817a2892066c02305e1013e3c6804e80f701ec178403380660332083c03324b1041601981f2809300cc024404f8066013a081c03309e5040601982ca80d700cc03540fd80662c0207dc03306f103de019966e81eb00cc3cc40f380663822077c033242503b60198c3281d700cc60a40e980662eaa071c03317b903860198c2481bf00cc62f40d780662fca06ac03318a1034e0198c5681a300cc1d040cf80662f12065c0331805031e0198b8e818b00cc89440bf85a259d205ec0bd0bc24b6c2cb873d03620edc0e540bd8a8e0106019801918ae31546108775263e00ec1ac89bd076630bc8fc82e705e214d46268c110b5a0ba461d85dd000e01049a084db17b20afc5e0403b8066315c3ba8c2117de00ec5ec962f144e5a44b928463182230bc62685c109ee2f0203dc0330dca151c51d871327f2011605485470e6e) (ReplayFast.packedGroup 6 0x6c919801d083a033a00ec0150a9e006c001801707820e3c2a8805b24660f7c1a980e301be03a4360854701da0384265870f00ce035400e80b3020d007600a854701da0384265800301be1ca400b83a3083d006e00a854701da0384265800301be1ca400b83a30036035c1788101003a03a41e0801f109602fc067401f802a005c1d1800301be03842a380ed05e2006c06b810102e602dc3c0801d07821ce4ac6834d09961ca4a1286610e7203a406a861d17320d94067401d802e0e8c00180df002a03842a380ed05e2006c06b810102e602dc063822b076a038cb86806d10e2027c41c85db0962089c06587132c62444c0e380b30cd218d200dc0c7002e0ec407482290012000c06f80150a8e03b4394854f0aa20e8c00d801d019e0d4491c880b160e1cd408193df0172008c8cf401d81c603b407084cb0006037c16d870f00ce035438992d52c121cd444b821d0725006e00b83b101d2002407180150a8e03b407084cb0006037c3ad87610ece0254ab480cf0e1e019c44b80d4802f005400b800901c600749878025019e007c3ad87610ece1114178809500d6154407080ff006a086444b824f00361d2a012c351009d007e001810f004e03a400b800901c6000c06f801501c21c3c00e80ed0996019c06a854f0aa2007c069802500b60bc407082db002a03fc08293b31ffa0f3c44b402585b60092013c01f002e005499080cf00d615442a780e100e6034c012c2f1276603fc7f686d52019007e00b83590012038c00180df075603dc06780e9002a034c3ce810f0aa2153c070807305e24ecc07f860d20321b547f9401d800600542a3810e802f01ac00f80e9003a0d4406780150ece0d4c19c80d7002e038c00180df0a8e033402c80ed01c2132c387806701aa00941bb8adf01f5009616283a70e565abc4878857020e2c9c189401f803a0d44067835506a60ce406b801701c60b1400180df074e1cac00a806b0a8e03342a7805901da038403984cb0e1e0f6c1bb96af10ae24a41898d0903be5b1404f401d8006037c00e80970385007606b801701c602041bb8015003a03a42a8854f0c32006a00ec00301be0e9c117923510e2210c46b889701aa5d3c0694017802a000c06f834d01020ddc0ea80ed0e52005c37986fd058e03cc0588083019e0cb410c801d01d2243c08380b3021d007600a834d01a6000c06f87b903861544127801a802f00541a6808103aa1ce49e4946b029657f4078801f003a005c01280cf0e36212c2548445004e1a0c344868f112e4734039919d053d009600180df002a0d3404081d528d65344afe80f10046052c9e480ed0e520ddc39c890f01d207bc0318949003601cc01e80c900a5008e2e080332be2041a00ac0230e6e4a641a680150006037c07183a701ae01941d580e900460e8c047802529063944042810e804b08e4018825b06ea009414c403184720d5499b87370de61bfc16a87690a5610e4039847f00d200c423681152d0d008e011806b8386000c04b80de804703b400a83a30006037c01187710bda020404c80cf00d60f741119299008e1ce407183a70756035c074823906ea04b4a5381588133005400180df26be0e3407183a701ad01ae3b886550bda00541d1800301be023c06a87270c3a1ddc03580e300124fe49e480d701c21c0c0ef82c1161901ae0d881b3000a1dc42f680150746000c06f83a70756035c074823906ea57fc02a84528047005404780d5069a0d441a98355019e033407180ed0006037c3bb82330776170404f8b6301c1005604780d50006037c3bb80150ee22a1c1a880e3019e0afc1788023013a03b404c82f10b82172c03581c2813b005439b88b2802b199c00a405d83be24ca00ac0151066038a00ac00301be023c06a86b9060a00543b8956f0caa0bdc076805d107624b449488d7222a3ae443580b9013a033c07b82f12e1a35e4063409d802a0bdc076800301be1ddc15f808f01aa55bc02e8099813220ea04bc7b901a50176076800301be172c01981070386023488d40158006037c04780d50d721c9c30e833906a20d4c1aa8015019e0afc04e86550eba1d8c8f780e9012e0174496892b11ae18f420280e1015e292c05b405d86a6000c06f808f01aa1c9c02e409780e6195400180df011e035439380ed012e017602e80d2812f000c06f86b9125a24a446b911522223ae404f81df0156134c04b409d86a2033c15f83530006037c04780d50e4e1ddc38987690e6e03b4069805d013324ac23480e0812f0a7406395c501ad023e39a866111650196071800301be0e8c1d58117047203a202ec6b30f721e7c0e185c1049e08ca001c0d300ca006404781030006027406a400381a60064032808f00ba0af4067800301da1b5415280e90c72025c071886b057e234c88a809907460ecc8f780d70ef648d4170818d01c10266069808f0daa01940748019054a01740018639012e038c43588db10ba1f544699115017203b439681030e661adc3d395c30d02035c1c789ed01320f6a04bc733076e0d3404b83dc80bb019404780d30da6006407480bb01aa187402e83b700120d3406b808101c208bc0ea80ac80bb02ec06a8597013e034c00c805d0386019404786d501d2038c43588d311860304a2e80d701c257bcb4f815b1a3a02da060c8d9113e234c05d80d50c3a165c04f80d3011e)) (q (ReplayFast.packedGroup 6 0x5200dc07b002d001600b800700320bc400187b1269630d41a8800917be309c00d8bf505920e34ab480050c3206c40d9877100aa00fa00dc70b0e620b145b0859c8013005c003801900061ec434b8009184e2fd4385801b1882164c00e8bc701ce024c17892a1175a01341d19282803b000c00387b10032309c00d8c4100122fd439c87130b060bc200dc2f10006001c3d88019184e00245fa859d123e235c48e87810006005c00387b10032309c1a687390e26225c072876d0ed6314c38880750106195461a8eb92d525a5200bc00703861efc001401580061dd46298c3508d2309a001c003002a02d2006c007001a0062009c8d5016d003e05e80108017042c2a44005800a0202003cc21001601240034005800a0f7a005c0d3000e00b45d3800f18aa004c1d9800a801f001c3de80d2800355a41c68351071656f41ef80010101001e003801701a5001e17881c301a61c2c003800f18aa00ec05a400f81a62fbc1c1870b003a2f0416080ff00362f640108c2f0996003c62c8729228e01e41d185bf115213b42988a870caa024c1a680810e72034c3ba8cd1055e313400f861d00ba0cba010c34d01a6151c0548c8104662a1cab68121034e06cc21c804b0506056c8848c60803700745e080ff01a62fbc1c18305003630bc2a38085015208cc63081a70095006e069975b003500760698bef07064d2c617801d0732039c0868bd9074620b200ed34b185e1c6c16d80d317de0e0c5c5938d122e249400e8bd90e72028c9af809301ca1ca42a88ba7006e53b449e80a108410076069870b148e006e4168c5907460042003c1c301a61c2c1ac80f918b200740048bd90e56001c9a5838d264255a401280dd174e0e8c00286c104aa1e7cade89292c3a1f3cbae8b8a800f00245ec80f918b20d640698bc1071203fc15f801b174e0eac3608007171608d41c793ab20063ff420d8461000a0082003cbd901a64e3448b89252c5a001c2108a3b0089006e07f80d307121e0c1d8801b17161a7c9c68417123a0ce40408713112e00ac6269695185d007600e81c28037558c1c7848a801f0edc009400d8766004a005c05f17dd00160118001803600041e283c9000a009c06c808d001a0acc148804700b201f4007933314be1dc437a810905e21894005836b0339003606c8027003600041e283c9000a562c15d80b10019009e00d8001078a001406c802707620b2400682ba804f0364013801b00020f141da8ea30899009e00c802f0c91006e01780b500460abc000802f0035008e017810e8037039cb0f83c0800300bc05a80150002006c2b98bc680371ec42b98bc0800300bc08780b5000a005420d801b07620ebc1e483a3054a000415b82b900fa01642e087710caa008c3d88bd9174e1cac360879f125a235c43588971899008e5e38c59175a1c3434b86b70dae23d43e7878b184e005e2d682f080030f14000802f021e02d4002801508361dd400d83b1075e0f2403780610a8e005c50d88d5099e008c5c88bc717be309c34f870d28ce164cb2540238f6210843948bc117b20c94610401b878a006c000802f07920e8c152810f016a00543ba8023004e1ec45c58bef1782029c34f822b0e1a0b04438886f23e65c1441c8931049a225c62686b90e4e20ec22f88e5120617042b08bff099249d461d40278eea00045c88bc717ea316434f870d058208acae2970510e220e4452824d0496071c44b871108be301451e967e804700bc08780b5056e0abc15c805910660f0200dc02f018a02d400a87b126362fba007c3c507920bec37e802f14aa113404397370602003c1e495ae8027004c39987a70d964d0c2e082ef23f2006c3bd8003004e1efc02f8d1b1a42344468c853309961c2c26d83e10582195491c8ce680371e6c00d80130e660044b4780270f7e1dd400987330f4e1b2c9a191f90046022c0148bd9013e30bc6268bc10e1a0afc05240298012008e01387bf17dd004e013800323f2004c0198bed0c3a008cb5b93430e661e9c36585c10f7e38146f7802900622f6498c872f0af637da019c73305de00443cd80330036070c02f8ba68067009c3cd87bf003500c6aa48057069a1bcc015402980520432013c0110385008e39987a70d9600440118af90e2600e2011d3430a221ccc482401380124d0c00985110e661e9c3468451022e20d2009c01123f2004c0ea96b71ca21ccc3d386cb0d1a1a0417780250012008c1c781fd00620dd437f8026806300440e192a901ea01dc0f180e90f7e2e9a009d6b70e661e9c365868d23f200443bf918726064e241b693eb23821bfc0b7807f006201dc04080db2466279c00940318ed25ac429540278a56463cb43401f8de60f742f6802b003d008e087802700621d1c011403181120f141e795cd0d9655ec1694027878a043c9a180fc80470cdc178401f8c324eba00ec0f90169006e00180de802f010c178800515910056001810f002a15442a7801b00b6007400b80cf073223f200bc017003a0ed407183b101ae0b1400a801b0a8e03b41d182f101c21c3c06b82310996000c06f872906f60aac04880b712521e04684809f0d9e1154124401d802a153c2a8801b00b600741a695430036007407380cf0012035c07480150a8e03b407084cb0006037c394801707460ddc5cc890f0c3a041c06a84b10989007600a854f0aa2) (q (ReplayFast.packedGroup 3 0x440048003076e08cc3d1800700a2003c15e8005011a00343bf82f10ae203440b8819c8013001c00b80010ada0102002c001002e004400380190ada0edc00182330f460144046800b057a1ccc006877f05e205c400294e106aa4a62002c18902fa09641338c8a8007005c00080070ada000c34b81b100e2026a000c2f10006005c00387b1001200140098085186a309c2658bdf0e62006400a8bc700020d445fa82c516d2187422340158006005c00387b1000a004c0048085184e16b45ef80190d2e0afc00a40058036000c00387b100122f7c0028bc7057e006434b8c270b260bc400ad2c1071203fc48e84171242) (ReplayFast.packedGroup 0 0x1c00c8001002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32426 : (runProg 6 (evenMask 217) (s32426,get4 s32426 0) p32426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h96 h104 h106 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s32426 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3425,Z7132,(R u1 Z12 1)⟩,⟨(R u4 Z973 4),Z4314,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u114 Z1750 114),(R (R Z4999 u15 15) u79 79),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2467,(R Z5555 u120 120),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z207 65),Z3633,Z7373,(R u65 Z207 65)⟩,⟨Z1151,Z4670,Z1151,Z1151⟩,⟨Z1968,(R Z5092 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2737 117),(R (R Z5785 u106 106) u120 120),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z461,Z3835,Z461,Z461⟩,⟨Z1339,(R Z4806 u78 78),Z1339,Z1339⟩,⟨Z2210,(R Z5248 u106 106),Z2210,Z2210⟩,⟨(R u121 (R Z2945 u113 113) 121),Z6561,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z658,(R (R Z4088 u15 15) u79 79),Z658,Z658⟩,⟨Z1509,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1509,Z1509⟩,⟨Z2345,Z5401,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6910,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,Z7184,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z4366,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1816,(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5659 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z279 u78 78),Z3707,Z7450,(R Z279 u78 78)⟩,⟨Z1180,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1180,Z1180⟩,⟨(R u104 Z2010 104),Z5129,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2763 53),Z5831,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z529,Z3878,Z529,Z529⟩,⟨Z1377,(R Z4841 u78 78),Z1377,Z1377⟩,⟨Z2234,(R Z5303 u120 120),Z2234,Z2234⟩,⟨(R u57 Z3001 57),Z6741,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z676,(R (R Z4116 u15 15) u79 79),Z676,Z676⟩,⟨(R Z1551 u78 78),(R (R Z4929 u15 15) u79 79),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2361,Z5430,Z2361,Z2361⟩,⟨Z3256,Z7040,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3539,Z7260,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,Z4481,Z1070,Z1070⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5035 u15 15) u79 79),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2639,(R Z5683 u120 120),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z345 4),Z3733,Z7588,(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R (R Z4758 u78 78) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u104 Z2079 104) u120 120),Z5167,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u53 Z2821 53),Z6061,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3994 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1419 u32 32),(R (R Z4866 u78 78) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2266,(R Z5323 u120 120),Z2266,Z2266⟩,⟨(R u121 Z3039 121),Z6776,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4173 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1605 u79 79),(R (R (R Z4948 u15 15) u79 79) u120 120),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2401,Z5481,Z2401,Z2401⟩,⟨(R u64 Z3281 64),Z7065,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3582,Z7322,(R u68 Z165 68)⟩,⟨Z1116,(R Z4582 u106 106),Z1116,Z1116⟩,⟨Z1944,Z5057,Z1944,Z1944⟩,⟨(R u114 Z2694 114),(R Z5753 u106 106),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u1 Z398 1),Z3797,Z7703,(R u1 Z398 1)⟩,⟨Z1301,(R Z4784 u78 78),Z1301,Z1301⟩,⟨Z2149,(R Z5198 u106 106),Z2149,Z2149⟩,⟨(R u57 Z2920 57),Z6336,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z609,(R (R Z4056 u15 15) u79 79),Z609,Z609⟩,⟨Z1472,(R Z4887 u78 78),Z1472,Z1472⟩,⟨Z2297,Z5366,Z2297,Z2297⟩,⟨Z3092,Z6830,Z3092,Z3092⟩⟩,⟨⟨Z922,(R Z4237 u120 120),Z922,Z922⟩,⟨Z1659,(R (R Z4967 u15 15) u79 79),Z1659,Z1659⟩,⟨Z2433,Z5524,Z2433,Z2433⟩,⟨Z3357,Z7091,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,Z7141,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4329 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,(R (R Z5003 u15 15) u79 79),Z1782,Z1782⟩,⟨(R u104 Z2482 104),Z5564,(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨(R u65 Z214 65),Z3642,Z7388,(R u65 Z214 65)⟩,⟨Z1158,(R Z4713 u120 120),Z1158,Z1158⟩,⟨Z1977,Z5097,Z1977,Z1977⟩,⟨(R u117 Z2743 117),Z5794,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z469,Z3841,Z469,Z469⟩,⟨Z1346,(R Z4812 u78 78),Z1346,Z1346⟩,⟨Z2216,(R Z5254 u120 120),Z2216,Z2216⟩,⟨(R u57 Z2950 57),Z6719,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z662,(R (R Z4096 u15 15) u79 79),Z662,Z662⟩,⟨Z1519,(R (R Z4916 u15 15) u79 79),Z1519,Z1519⟩,⟨Z2349,(R Z5413 u120 120),Z2349,Z2349⟩,⟨(R u64 Z3173 64),Z6922,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3500,Z7206,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4381 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R (R Z5021 u15 15) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2601 114),(R Z5665 u106 106),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R Z303 u15 15),Z3713,Z7484,(R Z303 u15 15)⟩,⟨Z1186,(R (R (R Z4743 u15 15) u78 78) u79 79),Z1186,Z1186⟩,⟨Z2020,(R Z5148 u106 106),Z2020,Z2020⟩,⟨(R u117 Z2787 117),(R Z5843 u120 120),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z543,Z3882,Z543,Z543⟩,⟨Z1384,(R Z4851 u78 78),Z1384,Z1384⟩,⟨Z2238,(R Z5309 u120 120),Z2238,Z2238⟩,⟨(R u57 Z3011 57),Z6746,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4122,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1568,(R (R Z4934 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2365,Z5447,Z2365,Z2365⟩,⟨(R Z3260 u128 128),Z7046,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3550,Z7287,(R u4 Z150 4)⟩,⟨Z1097,Z4501,Z1097,Z1097⟩,⟨(R u53 Z1879 53),(R (R Z5040 u15 15) u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2658,Z5688,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z365 68),Z3739,Z7603,(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z4763 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5173,Z2083,Z2083⟩,⟨(R u117 Z2845 117),Z6121,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4017 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1425 96),(R Z4871 u78 78),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2275,Z5329,Z2275,Z2275⟩,⟨(R u64 Z3058 64),Z6782,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z869,Z4181,Z869,Z869⟩,⟨(R u96 Z1637 96),(R (R Z4952 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2406,Z5489,Z2406,Z2406⟩,⟨Z3321,Z7071,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3587,Z7333,(R u68 Z169 68)⟩,⟨Z1123,(R Z4608 u120 120),Z1123,Z1123⟩,⟨Z1949,Z5071,Z1949,Z1949⟩,⟨(R u114 Z2707 114),(R Z5760 u106 106),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u65 Z421 65),Z3803,Z7739,(R u65 Z421 65)⟩,⟨Z1311,(R Z4790 u78 78),Z1311,Z1311⟩,⟨Z2157,Z5206,Z2157,Z2157⟩,⟨(R u57 Z2927 57),Z6453,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z644,(R (R Z4061 u15 15) u79 79),Z644,Z644⟩,⟨Z1485,(R Z4897 u78 78),Z1485,Z1485⟩,⟨Z2318,(R (R Z5378 u106 106) u120 120),Z2318,Z2318⟩,⟨(R Z3099 u128 128),Z6851,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z940,Z4246,Z940,Z940⟩,⟨(R u65 Z1694 65),(R (R Z4971 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,(R Z5532 u106 106),Z2441,Z2441⟩,⟨Z3375,Z7100,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7154,(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z4342,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1791,(R (R (R Z5008 u15 15) u79 79) u120 120),Z1791,Z1791⟩,⟨(R u104 Z2489 104),Z5570,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨Z248,Z3671,Z7403,Z248⟩,⟨Z1164,Z4726,Z1164,Z1164⟩,⟨(R Z1998 u40 40),Z5104,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2751 117),Z5801,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3863,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1358,(R Z4817 u78 78),Z1358,Z1358⟩,⟨Z2222,(R Z5264 u120 120),Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z6733,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z666,(R (R (R Z4106 u15 15) u79 79) u120 120),Z666,Z666⟩,⟨(R u96 Z1530 96),(R (R Z4920 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2353,Z5419,Z2353,Z2353⟩,⟨(R Z3205 u128 128),Z6944,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3506,Z7224,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),Z4393,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),(R (R Z5026 u15 15) u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z5671 u106 106),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R Z329 u79 79),Z3719,Z7522,(R Z329 u79 79)⟩,⟨Z1211,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1211,Z1211⟩,⟨(R u104 Z2058 104),(R (R Z5153 u106 106) u120 120),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2807 53),(R Z5848 u120 120),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3886,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1390,(R Z4856 u78 78),Z1390,Z1390⟩,⟨Z2242,Z5313,Z2242,Z2242⟩,⟨(R u57 Z3015 57),Z6764,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4133,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1581 96),(R (R Z4938 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2376,(R Z5464 u106 106),Z2376,Z2376⟩,⟨(R u64 Z3266 64),Z7053,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3569,Z7297,(R u4 Z156 4)⟩,⟨Z1102,(R Z4538 u120 120),Z1102,Z1102⟩,⟨(R u117 Z1905 117),(R (R Z5049 u15 15) u79 79),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2663 u113 113),(R Z5698 u120 120),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u68 Z372 68),Z3763,Z7648,(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R Z4768 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z5185,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2868 64),Z6136,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4032 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1433 96),(R Z4875 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2287,(R Z5336 u120 120),Z2287,Z2287⟩,⟨(R u64 Z3069 64),Z6789,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z888 u50 50),Z4194,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1644 96),(R (R Z4957 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2413,(R Z5499 u120 120),Z2413,Z2413⟩,⟨Z3335,Z7075,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3594,Z7344,(R u68 Z173 68)⟩,⟨Z1127,(R Z4634 u120 120),Z1127,Z1127⟩,⟨(R u104 Z1954 104),Z5079,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2724 53),(R Z5766 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3809,Z7750,(R u65 Z428 65)⟩,⟨Z1326,(R (R Z4795 u78 78) u120 120),Z1326,Z1326⟩,⟨Z2161,Z5223,Z2161,Z2161⟩,⟨(R u121 Z2933 121),Z6533,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4066 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1497,(R Z4902 u78 78),Z1497,Z1497⟩,⟨Z2322,(R Z5386 u120 120),Z2322,Z2322⟩,⟨(R Z3103 u128 128),Z6865,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z954,Z4269,Z954,Z954⟩,⟨(R Z1706 u113 113),(R (R Z4976 u15 15) u79 79),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2451 u79 79),(R Z5542 u106 106),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3385,Z7114,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3472,Z7170,(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z4354 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1808,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1808,Z1808⟩,⟨(R u104 Z2498 104),Z5584,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z254,Z3682,Z7430,Z254⟩,⟨Z1176,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1176,Z1176⟩,⟨(R u104 Z2005 104),(R Z5111 u120 120),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2756 53),Z5815,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3874,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1370,(R Z4823 u78 78),Z1370,Z1370⟩,⟨Z2226,(R (R Z5273 u106 106) u120 120),Z2226,Z2226⟩,⟨(R u121 Z2979 121),Z6737,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z670,(R (R Z4110 u15 15) u79 79),Z670,Z670⟩,⟨(R u96 Z1537 96),(R (R Z4925 u15 15) u79 79),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2357,Z5424,Z2357,Z2357⟩,⟨Z3209,Z6978,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3531,Z7250,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),Z4414,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),(R (R Z5031 u15 15) u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2613,(R Z5676 u120 120),Z2613,Z2613⟩⟩,⟨⟨Z334,Z3726,Z7575,Z334⟩,⟨(R u96 Z1222 96),(R Z4752 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u104 Z2067 104),Z5158,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u53 Z2817 53),(R Z5871 u120 120),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R (R Z4861 u78 78) u106 106),Z1394,Z1394⟩,⟨Z2248,Z5318,Z2248,Z2248⟩,⟨(R u121 Z3029 121),Z6769,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u1 Z828 1),Z4157,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u96 Z1588 96),(R (R Z4943 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5474,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 Z3272 64),Z7058,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3575,Z7304,(R u68 Z161 68)⟩,⟨Z1110,(R Z4561 u106 106),Z1110,Z1110⟩,⟨(R u117 Z1914 117),(R (R (R Z5053 u15 15) u79 79) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2689 u50 50),Z5718,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3791,Z7693,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1282,(R Z4776 u78 78),Z1282,Z1282⟩,⟨(R u121 Z2128 121),Z5190,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),Z6224,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z595,(R (R Z4049 u15 15) u79 79),Z595,Z595⟩,⟨Z1447,(R Z4880 u78 78),Z1447,Z1447⟩,⟨(R Z2292 u106 106),Z5354,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3076,Z6809,Z3076,Z3076⟩⟩,⟨⟨(R u114 Z905 114),(R Z4213 u106 106),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R (R Z4962 u15 15) u79 79) u120 120),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2428,Z5508,Z2428,Z2428⟩,⟨Z3351,Z7080,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3611,Z7357,(R u1 Z180 1)⟩,⟨Z1134,(R Z4657 u120 120),Z1134,Z1134⟩,⟨(R u104 Z1963 104),(R Z5084 u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2731 53),(R Z5773 u106 106),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z440,Z3829,Z7761,Z440⟩,⟨Z1335,(R Z4802 u78 78),Z1335,Z1335⟩,⟨Z2196,(R Z5231 u120 120),Z2196,Z2196⟩,⟨(R u121 Z2938 121),Z6541,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z654,(R (R (R Z4081 u15 15) u79 79) u106 106),Z654,Z654⟩,⟨Z1505,(R (R Z4906 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2334,Z5395,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6888,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z967,(R Z4298 u120 120),Z967,Z967⟩,⟨(R Z1736 u50 50),(R (R (R Z4992 u15 15) u79 79) u106 106),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u64 Z2460 64),(R Z5548 u106 106),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3418,Z7123,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3427,Z7133,(R u1 Z13 1)⟩,⟨(R u4 Z976 4),Z4322,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1760 u106 106),(R (R Z5000 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2470 64),Z5558,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3637,Z7374,(R u65 Z208 65)⟩,⟨Z1153,Z4672,Z1153,Z1153⟩,⟨Z1969,Z5093,Z1969,Z1969⟩,⟨(R u117 Z2739 117),(R Z5786 u106 106),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z462,Z3837,Z462,Z462⟩,⟨Z1340,(R Z4808 u78 78),Z1340,Z1340⟩,⟨Z2212,Z5249,Z2212,Z2212⟩,⟨Z2946,Z6673,Z2946,Z2946⟩⟩,⟨⟨Z659,(R (R Z4089 u15 15) u79 79),Z659,Z659⟩,⟨Z1510,(R (R Z4912 u15 15) u79 79),Z1510,Z1510⟩,⟨Z2346,Z5402,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6914,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7191,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z4373,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1817,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1817,Z1817⟩,⟨(R u114 Z2598 114),Z5662,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R Z280 u78 78),Z3708,Z7470,(R Z280 u78 78)⟩,⟨Z1181,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1181,Z1181⟩,⟨(R u104 Z2011 104),Z5136,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z5833 u120 120),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z535,Z3879,Z535,Z535⟩,⟨Z1378,(R (R Z4845 u78 78) u120 120),Z1378,Z1378⟩,⟨Z2235,Z5305,Z2235,Z2235⟩,⟨(R u57 Z3002 57),Z6743,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z677,(R (R Z4117 u15 15) u79 79),Z677,Z677⟩,⟨Z1553,(R (R Z4930 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2362,Z5443,Z2362,Z2362⟩,⟨Z3257,Z7042,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3540,Z7261,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,Z4485,Z1076,Z1076⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5037 u15 15) u79 79),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2645,Z5684,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z346 4),Z3735,Z7593,(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),(R Z4759 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z5168 u120 120),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u53 Z2822 53),Z6101,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3996 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u32 32),(R (R Z4867 u78 78) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2267,Z5325,Z2267,Z2267⟩,⟨(R u121 Z3040 121),Z6777,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4174 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1633 96),(R (R Z4949 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2402,Z5483,Z2402,Z2402⟩,⟨(R u64 (R Z3287 u32 32) 64),Z7066,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3583,Z7323,(R u68 Z166 68)⟩,⟨Z1118,(R Z4585 u106 106),Z1118,Z1118⟩,⟨(R Z1945 u40 40),(R Z5063 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2700,(R Z5754 u106 106),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z402 1),Z3799,Z7727,(R u1 Z402 1)⟩,⟨Z1302,(R Z4785 u78 78),Z1302,Z1302⟩,⟨Z2151,Z5200,Z2151,Z2151⟩,⟨(R u57 Z2921 57),Z6361,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z618,(R (R Z4057 u15 15) u79 79),Z618,Z618⟩,⟨Z1473,(R Z4888 u78 78),Z1473,Z1473⟩,⟨Z2299,(R Z5373 u106 106),Z2299,Z2299⟩,⟨Z3093,Z6835,Z3093,Z3093⟩⟩,⟨⟨Z928,(R Z4238 u120 120),Z928,Z928⟩,⟨(R u1 Z1663 1),(R (R Z4968 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z5525,Z2435,Z2435⟩,⟨Z3359,Z7095,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7142,(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z4330 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,(R (R Z5004 u15 15) u79 79),Z1788,Z1788⟩,⟨Z2484,Z5565,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z218 65),Z3644,Z7389,(R u65 Z218 65)⟩,⟨Z1160,(R Z4717 u120 120),Z1160,Z1160⟩,⟨Z1990,(R Z5098 u120 120),Z1990,Z1990⟩,⟨(R u117 Z2744 117),Z5795,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3854,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1347,(R Z4814 u78 78),Z1347,Z1347⟩,⟨Z2219,Z5257,Z2219,Z2219⟩,⟨(R u57 Z2952 57),Z6721,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z663,(R (R Z4101 u15 15) u79 79),Z663,Z663⟩,⟨Z1520,(R (R (R Z4917 u15 15) u79 79) u120 120),Z1520,Z1520⟩,⟨Z2350,(R Z5414 u120 120),Z2350,Z2350⟩,⟨Z3183,Z6923,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3501,Z7217,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4382 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R (R Z5022 u15 15) u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2602 114),(R Z5667 u106 106),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z317,Z3715,Z7486,Z317⟩,⟨Z1195,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1195,Z1195⟩,⟨Z2021,(R Z5149 u106 106),Z2021,Z2021⟩,⟨(R u117 Z2788 117),Z5845,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3883,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1387,(R Z4852 u78 78),Z1387,Z1387⟩,⟨Z2239,Z5310,Z2239,Z2239⟩,⟨(R u57 Z3012 57),Z6749,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4125,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1571,(R (R Z4935 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2366,Z5453,Z2366,Z2366⟩,⟨(R Z3261 u128 128),Z7048,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3563,Z7294,(R u4 Z153 4)⟩,⟨Z1098,Z4510,Z1098,Z1098⟩,⟨(R u53 Z1885 53),(R (R Z5041 u15 15) u79 79),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2659,(R Z5689 u120 120),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z366 68),Z3741,Z7624,(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z4764 u78 78) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R Z5174 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2846 117),Z6125,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4018 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1426 96),(R (R Z4872 u78 78) u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2276,Z5331,Z2276,Z2276⟩,⟨(R u64 Z3059 64),Z6783,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z875,Z4186,Z875,Z875⟩,⟨(R u96 Z1638 96),(R (R Z4954 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2407,(R Z5490 u120 120),Z2407,Z2407⟩,⟨Z3323,Z7072,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3589,Z7334,(R u68 Z170 68)⟩,⟨Z1124,Z4609,Z1124,Z1124⟩,⟨(R Z1950 u40 40),Z5073,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2717 u120 120),(R Z5761 u106 106),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3805,Z7743,(R u65 Z422 65)⟩,⟨Z1313,(R Z4791 u78 78),Z1313,Z1313⟩,⟨Z2158,Z5207,Z2158,Z2158⟩,⟨(R u57 Z2928 57),Z6457,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z645,(R (R Z4062 u15 15) u79 79),Z645,Z645⟩,⟨Z1487,(R (R Z4899 u78 78) u120 120),Z1487,Z1487⟩,⟨Z2319,(R Z5381 u106 106),Z2319,Z2319⟩,⟨(R Z3100 u128 128),Z6852,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z941,Z4250,Z941,Z941⟩,⟨(R u65 Z1698 65),(R (R Z4972 u15 15) u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z5534,Z2444,Z2444⟩,⟨Z3376,Z7103,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,Z7164,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z4350,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1797,(R (R Z5009 u15 15) u79 79),Z1797,Z1797⟩,⟨(R u104 Z2491 104),Z5571,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z249,Z3674,Z7411,Z249⟩,⟨Z1165,Z4729,Z1165,Z1165⟩,⟨(R Z2001 u40 40),(R Z5105 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z5807 u120 120),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3866,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1363,(R Z4818 u78 78),Z1363,Z1363⟩,⟨Z2223,(R Z5268 u106 106),Z2223,Z2223⟩,⟨(R u121 (R u114 Z2974 114) 121),Z6734,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨Z667,(R (R (R Z4107 u15 15) u79 79) u120 120),Z667,Z667⟩,⟨Z1531,(R (R Z4921 u15 15) u79 79),Z1531,Z1531⟩,⟨Z2354,Z5420,Z2354,Z2354⟩,⟨(R Z3206 u128 128),Z6959,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3527,Z7238,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4405 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),(R (R Z5027 u15 15) u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z5672,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨Z330,Z3721,Z7527,Z330⟩,⟨(R u96 Z1213 96),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u104 Z2060 104),(R Z5154 u106 106),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2808 53),(R Z5849 u120 120),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3891,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1391,(R Z4857 u78 78),Z1391,Z1391⟩,⟨Z2243,Z5315,Z2243,Z2243⟩,⟨(R u121 Z3026 121),Z6766,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4134,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1583 96),(R (R Z4940 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2377,(R Z5465 u106 106),Z2377,Z2377⟩,⟨(R u64 Z3267 64),Z7055,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3570,Z7298,(R u4 Z157 4)⟩,⟨Z1103,(R Z4540 u120 120),Z1103,Z1103⟩,⟨(R u117 Z1907 117),(R (R Z5050 u15 15) u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2665 u113 113),Z5701,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3786,Z7656,(R u104 (R u68 Z373 68) 104)⟩,⟨(R u121 Z1277 121),(R Z4769 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),Z5186,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2874 64),Z6157,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4033 u78 78) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1438 96),(R Z4876 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2289 u106 106),Z5338,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 Z3070 64),Z6790,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u114 Z897 114),Z4197,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u96 Z1646 96),(R (R Z4958 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2415,(R Z5504 u120 120),Z2415,Z2415⟩,⟨Z3337,Z7077,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3595,Z7349,(R u68 Z174 68)⟩,⟨Z1128,Z4637,Z1128,Z1128⟩,⟨Z1957,Z5080,Z1957,Z1957⟩,⟨(R u53 Z2725 53),(R Z5767 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3823,Z7751,(R u65 Z430 65)⟩,⟨Z1328,(R Z4798 u78 78),Z1328,Z1328⟩,⟨Z2162,Z5224,Z2162,Z2162⟩,⟨(R u121 Z2934 121),Z6535,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4068 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1498,(R Z4903 u78 78),Z1498,Z1498⟩,⟨Z2323,Z5390,Z2323,Z2323⟩,⟨(R Z3104 u128 128),Z6878,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z961,(R Z4273 u106 106),Z961,Z961⟩,⟨Z1712,(R (R Z4977 u15 15) u79 79),Z1712,Z1712⟩,⟨(R Z2452 u79 79),(R Z5543 u106 106),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3388,Z7115,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3473,Z7173,(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z4358,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1813,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1813,Z1813⟩,⟨(R Z2503 u128 128),Z5585,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R Z275 u78 78),Z3683,Z7439,(R Z275 u78 78)⟩,⟨Z1177,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1177,Z1177⟩,⟨(R u104 Z2007 104),Z5112,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2757 53),Z5818,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z517,Z3875,Z517,Z517⟩,⟨Z1373,(R Z4824 u78 78),Z1373,Z1373⟩,⟨Z2228,(R Z5281 u120 120),Z2228,Z2228⟩,⟨(R u121 (R u114 Z2981 114) 121),Z6738,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z671,(R (R Z4112 u15 15) u79 79),Z671,Z671⟩,⟨(R u96 Z1539 96),(R (R Z4926 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2358,(R Z5427 u120 120),Z2358,Z2358⟩,⟨Z3211,Z6997,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3533,Z7252,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),Z4417,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2623,Z5679,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z335 4),Z3727,Z7578,(R u4 Z335 4)⟩,⟨(R Z1231 u120 120),(R Z4753 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u104 Z2071 104),Z5160,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u53 Z2818 53),Z5872,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3977 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,(R (R Z4863 u78 78) u106 106),Z1398,Z1398⟩,⟨Z2254,Z5319,Z2254,Z2254⟩,⟨(R u121 Z3036 121),Z6770,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4158,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,(R (R Z4944 u15 15) u79 79),Z1592,Z1592⟩,⟨(R (R Z2397 u78 78) u106 106),Z5476,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 Z3275 64),Z7059,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3577,Z7305,(R u68 Z162 68)⟩,⟨Z1113,(R (R Z4573 u106 106) u120 120),Z1113,Z1113⟩,⟨(R u117 Z1917 117),(R (R Z5054 u15 15) u79 79),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2690 u50 50),Z5723,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z387,Z3792,Z7695,Z387⟩,⟨Z1288,(R Z4777 u78 78),Z1288,Z1288⟩,⟨(R Z2131 u106 106),Z5192,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2916 57),Z6253,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z599,(R (R Z4052 u15 15) u79 79),Z599,Z599⟩,⟨Z1469,(R Z4881 u78 78),Z1469,Z1469⟩,⟨Z2293,Z5355,Z2293,Z2293⟩,⟨Z3086,Z6819,Z3086,Z3086⟩⟩,⟨⟨(R u114 Z908 114),(R Z4214 u106 106),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z4963 u15 15) u79 79),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2429,Z5521,Z2429,Z2429⟩,⟨Z3352,Z7086,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3613,Z7358,(R u1 Z186 1)⟩,⟨Z1135,(R Z4658 u120 120),Z1135,Z1135⟩,⟨(R u104 Z1964 104),Z5086,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2732 53),(R (R Z5779 u106 106) u120 120),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z447,Z3830,Z7763,Z447⟩,⟨Z1336,(R (R Z4803 u78 78) u106 106),Z1336,Z1336⟩,⟨Z2198,Z5232,Z2198,Z2198⟩,⟨(R u121 Z2940 121),Z6549,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z655,(R (R (R Z4082 u15 15) u79 79) u106 106),Z655,Z655⟩,⟨Z1506,(R (R Z4907 u15 15) u79 79),Z1506,Z1506⟩,⟨Z2336,Z5396,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6889,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z968,Z4301,Z968,Z968⟩,⟨(R Z1737 u50 50),(R (R Z4995 u15 15) u79 79),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2461,(R Z5550 u106 106),Z2461,Z2461⟩,⟨Z3420,Z7124,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3428,Z7134,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z4325,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,(R (R Z5001 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u64 Z2473 64),(R Z5562 u120 120),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3639,Z7379,(R u65 Z212 65)⟩,⟨Z1155,(R Z4694 u120 120),Z1155,Z1155⟩,⟨Z1970,Z5094,Z1970,Z1970⟩,⟨(R u117 Z2740 117),(R Z5787 u106 106),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z464,Z3839,Z464,Z464⟩,⟨Z1341,(R (R Z4809 u78 78) u120 120),Z1341,Z1341⟩,⟨Z2213,Z5251,Z2213,Z2213⟩,⟨(R u57 Z2947 57),Z6716,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,(R (R Z4092 u15 15) u79 79),Z660,Z660⟩,⟨Z1517,(R (R Z4913 u15 15) u79 79),Z1517,Z1517⟩,⟨Z2347,(R Z5408 u120 120),Z2347,Z2347⟩,⟨Z3158,Z6917,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3496,Z7195,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),Z4374,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1818,Z1818⟩,⟨(R u114 Z2599 114),(R Z5663 u106 106),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z281,Z3710,Z7472,Z281⟩,⟨Z1182,(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),Z1182,Z1182⟩,⟨(R u104 Z2012 104),Z5137,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z5834 u120 120),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3880,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1379,(R Z4847 u78 78),Z1379,Z1379⟩,⟨Z2236,(R Z5307 u120 120),Z2236,Z2236⟩,⟨(R u57 Z3003 57),Z6744,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z678,(R (R Z4118 u15 15) u79 79),Z678,Z678⟩,⟨Z1564,(R (R Z4932 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2363,(R Z5444 u106 106),Z2363,Z2363⟩,⟨(R Z3258 u128 128),Z7043,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3543,Z7263,(R u4 Z145 4)⟩,⟨Z1088,Z4494,Z1088,Z1088⟩,⟨(R u68 Z1864 68),(R (R (R Z5038 u15 15) u79 79) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2646,Z5685,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z351 4),Z3737,Z7600,(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R Z4760 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u104 Z2081 104) u120 120),Z5170,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u117 Z2843 117),Z6109,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4001 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1421 96),(R Z4868 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2273,Z5326,Z2273,Z2273⟩,⟨(R u121 Z3041 121),Z6780,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4178,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1634 96),(R (R Z4950 u15 15) u79 79),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2403,(R Z5484 u120 120),Z2403,Z2403⟩,⟨Z3317,Z7069,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3585,Z7328,(R u68 Z167 68)⟩,⟨Z1120,(R Z4586 u106 106),Z1120,Z1120⟩,⟨(R Z1946 u40 40),Z5064,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2701,(R Z5756 u106 106),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z415 65),Z3800,Z7736,(R u65 Z415 65)⟩,⟨Z1305,(R Z4787 u78 78),Z1305,Z1305⟩,⟨Z2152,Z5201,Z2152,Z2152⟩,⟨(R u57 Z2922 57),Z6403,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z619,(R (R Z4058 u15 15) u79 79),Z619,Z619⟩,⟨Z1476,(R (R Z4894 u78 78) u120 120),Z1476,Z1476⟩,⟨Z2310,(R Z5375 u106 106),Z2310,Z2310⟩,⟨Z3094,Z6844,Z3094,Z3094⟩⟩,⟨⟨Z935,Z4242,Z935,Z935⟩,⟨(R u65 Z1689 65),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,(R Z5528 u120 120),Z2438,Z2438⟩,⟨Z3372,Z7096,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,Z7143,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z4334,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,(R (R Z5005 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u104 Z2485 104),Z5567,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u65 Z219 65),Z3649,Z7392,(R u65 Z219 65)⟩,⟨Z1161,(R Z4718 u120 120),Z1161,Z1161⟩,⟨Z1992,Z5101,Z1992,Z1992⟩,⟨(R u117 Z2745 117),Z5797,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3859,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1349,(R Z4815 u78 78),Z1349,Z1349⟩,⟨Z2220,(R Z5258 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2953 57),Z6722,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z664,(R (R Z4104 u15 15) u79 79),Z664,Z664⟩,⟨(R u96 Z1527 96),(R (R Z4918 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2351,Z5416,Z2351,Z2351⟩,⟨Z3203,Z6934,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3503,Z7218,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1033 53),Z4386,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1833 4),(R (R Z5024 u15 15) u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2606 114),(R (R Z5668 u106 106) u120 120),(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨Z323,Z3716,Z7492,Z323⟩,⟨(R Z1203 u32 32),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2022,(R Z5150 u106 106),Z2022,Z2022⟩,⟨(R u117 Z2789 117),Z5846,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3884,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1388,(R Z4854 u78 78),Z1388,Z1388⟩,⟨Z2240,Z5311,Z2240,Z2240⟩,⟨(R u57 Z3013 57),Z6755,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4126,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z4936 u15 15) u79 79),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2367,(R Z5454 u106 106),Z2367,Z2367⟩,⟨Z3263,Z7049,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3566,Z7295,(R u4 Z154 4)⟩,⟨Z1100,Z4512,Z1100,Z1100⟩,⟨(R u117 Z1900 117),(R (R (R Z5047 u15 15) u79 79) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2660 u113 113),Z5691,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3750,Z7627,(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 Z1271 121),(R Z4765 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5177,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2847 117),Z6129,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4021 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1427 96),(R Z4873 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2278,Z5332,Z2278,Z2278⟩,⟨Z3062,Z6784,Z3062,Z3062⟩⟩,⟨⟨Z885,Z4189,Z885,Z885⟩,⟨(R u96 Z1640 96),(R (R Z4955 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2409,Z5492,Z2409,Z2409⟩,⟨Z3325,Z7073,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3591,Z7339,(R u68 Z171 68)⟩,⟨Z1125,Z4613,Z1125,Z1125⟩,⟨(R u104 Z1951 104),Z5074,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2722 53),(R Z5763 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3806,Z7744,(R u65 Z424 65)⟩,⟨Z1317,(R Z4792 u78 78),Z1317,Z1317⟩,⟨Z2159,Z5208,Z2159,Z2159⟩,⟨(R u57 Z2929 57),Z6493,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4064 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1495,(R (R Z4900 u78 78) u120 120),Z1495,Z1495⟩,⟨Z2320,Z5382,Z2320,Z2320⟩,⟨(R Z3101 u128 128),Z6853,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z943,Z4257,Z943,Z943⟩,⟨(R u65 Z1700 65),(R (R Z4974 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2449 u79 79),Z5535,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3382,Z7109,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3470,Z7167,(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z4351,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1802,(R (R Z5010 u15 15) u79 79),Z1802,Z1802⟩,⟨Z2493,(R Z5582 u120 120),Z2493,Z2493⟩⟩,⟨⟨Z250,Z3675,Z7418,Z250⟩,⟨Z1167,Z4730,Z1167,Z1167⟩,⟨Z2003,Z5106,Z2003,Z2003⟩,⟨Z2753,(R Z5811 u120 120),Z2753,Z2753⟩⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,⟨Z1364,(R Z4819 u78 78),Z1364,Z1364⟩,⟨Z2224,(R Z5269 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2976 121),Z6735,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z668,(R (R (R Z4108 u15 15) u79 79) u120 120),Z668,Z668⟩,⟨Z1533,(R (R Z4922 u15 15) u79 79),Z1533,Z1533⟩,⟨Z2355,(R Z5421 u106 106),Z2355,Z2355⟩,⟨(R Z3207 u128 128),Z6966,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3528,Z7244,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4406 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5028 u15 15) u79 79),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z5673,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R Z332 u79 79),Z3722,Z7571,(R Z332 u79 79)⟩,⟨(R u96 Z1216 96),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u104 Z2061 104),(R Z5156 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2809 53),Z5851,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1392,(R (R Z4859 u78 78) u106 106),Z1392,Z1392⟩,⟨Z2245,Z5316,Z2245,Z2245⟩,⟨(R u121 Z3027 121),Z6767,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4141,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1584 96),(R (R Z4941 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2382,(R Z5466 u106 106),Z2382,Z2382⟩,⟨(R u64 Z3269 64),Z7056,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3572,Z7302,(R u4 Z158 4)⟩,⟨Z1105,Z4545,Z1105,Z1105⟩,⟨(R u117 Z1911 117),(R (R (R Z5051 u15 15) u79 79) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2666,(R Z5712 u106 106),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z377 68),Z3787,Z7688,(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z4773 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R Z5188 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2877 64),Z6161,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4034 u78 78) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1439 96),(R Z4878 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2290 u106 106),Z5339,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3071 64),Z6791,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u114 Z899 114),Z4198,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 Z1649 96),(R (R Z4959 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2418,(R Z5505 u120 120),Z2418,Z2418⟩,⟨Z3339,Z7078,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3596,Z7350,Z175⟩,⟨Z1129,Z4638,Z1129,Z1129⟩,⟨Z1959,Z5081,Z1959,Z1959⟩,⟨(R u53 Z2728 53),(R (R Z5770 u106 106) u120 120),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3827,Z7759,(R u65 Z431 65)⟩,⟨Z1330,(R Z4799 u78 78),Z1330,Z1330⟩,⟨Z2189,(R Z5225 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2935 121),Z6536,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4077 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1499,(R (R Z4904 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2325,Z5392,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6879,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z964,Z4281,Z964,Z964⟩,⟨Z1723,(R (R Z4978 u15 15) u79 79),Z1723,Z1723⟩,⟨Z2454,(R Z5544 u106 106),Z2454,Z2454⟩,⟨Z3413,Z7118,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,Z7179,(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z4361,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1814,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1814,Z1814⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5586,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),Z3684,Z7440,(R Z276 u78 78)⟩,⟨Z1178,(R (R (R Z4736 u15 15) u78 78) u79 79),Z1178,Z1178⟩,⟨(R u104 Z2008 104),Z5113,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2761 53),Z5821,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3876,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1375,(R Z4825 u78 78),Z1375,Z1375⟩,⟨Z2230,(R Z5294 u120 120),Z2230,Z2230⟩,⟨Z2999,Z6739,Z2999,Z2999⟩⟩,⟨⟨Z672,(R (R Z4113 u15 15) u79 79),Z672,Z672⟩,⟨(R u96 Z1541 96),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2359,Z5428,Z2359,Z2359⟩,⟨(R u64 Z3221 64),Z7005,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3534,Z7253,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),Z4418,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),(R (R Z5033 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2634,Z5680,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z339 4),Z3729,Z7579,(R u4 Z339 4)⟩,⟨Z1235,(R Z4754 u78 78),Z1235,Z1235⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5161 u120 120),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u53 Z2819 53),Z5914,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3985 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1415 u32 32),(R (R (R Z4864 u78 78) u106 106) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2258,Z5320,Z2258,Z2258⟩,⟨(R u121 Z3037 121),Z6774,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4161,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,(R (R Z4945 u15 15) u79 79),Z1594,Z1594⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5477 u120 120),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 Z3276 64),Z7063,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3579,Z7310,(R u68 Z163 68)⟩,⟨Z1114,(R (R Z4574 u106 106) u120 120),Z1114,Z1114⟩,⟨Z1924,(R (R Z5055 u15 15) u79 79),Z1924,Z1924⟩,⟨Z2691,Z5730,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z389 1),Z3793,Z7700,(R u1 Z389 1)⟩,⟨Z1299,(R (R Z4780 u78 78) u120 120),Z1299,Z1299⟩,⟨Z2140,Z5194,Z2140,Z2140⟩,⟨(R u57 Z2917 57),Z6280,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z605,(R (R Z4053 u15 15) u79 79),Z605,Z605⟩,⟨Z1470,(R Z4882 u78 78),Z1470,Z1470⟩,⟨(R Z2294 u106 106),(R Z5359 u120 120),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3087,Z6820,Z3087,Z3087⟩⟩,⟨⟨Z911,Z4225,Z911,Z911⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z4964 u15 15) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2430,(R Z5522 u106 106),Z2430,Z2430⟩,⟨Z3353,Z7087,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3620,Z7359,(R u65 Z202 65)⟩,⟨Z1137,Z4665,Z1137,Z1137⟩,⟨(R u104 Z1965 104),Z5087,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2735 53),(R (R Z5783 u106 106) u120 120),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z453,Z3832,Z7789,Z453⟩,⟨Z1337,(R Z4804 u78 78),Z1337,Z1337⟩,⟨Z2204,Z5233,Z2204,Z2204⟩,⟨(R u121 Z2941 121),Z6553,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z656,(R (R (R Z4084 u15 15) u79 79) u106 106),Z656,Z656⟩,⟨Z1507,(R (R Z4909 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2342,Z5398,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6892,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z969,Z4304,Z969,Z969⟩,⟨(R u114 Z1741 114),(R (R Z4997 u15 15) u79 79),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u64 Z2464 64),Z5551,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3422,Z7128,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3430,Z7140,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4326,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1770,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1770,Z1770⟩,⟨Z2481,Z5563,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z213 65),Z3641,Z7380,(R u65 Z213 65)⟩,⟨Z1156,Z4698,Z1156,Z1156⟩,⟨Z1975,Z5095,Z1975,Z1975⟩,⟨(R u117 Z2741 117),(R Z5792 u120 120),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z466,Z3840,Z466,Z466⟩,⟨Z1344,(R Z4811 u78 78),Z1344,Z1344⟩,⟨Z2215,Z5253,Z2215,Z2215⟩,⟨(R u57 Z2949 57),Z6718,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z661,(R (R Z4094 u15 15) u79 79),Z661,Z661⟩,⟨Z1518,(R (R Z4914 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2348,Z5410,Z2348,Z2348⟩,⟨(R u64 Z3172 64),Z6919,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,Z7197,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z4378,Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2600 114),(R Z5664 u106 106),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R Z302 u15 15),Z3712,Z7483,(R Z302 u15 15)⟩,⟨Z1183,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1183,Z1183⟩,⟨Z2016,Z5141,Z2016,Z2016⟩,⟨(R u117 (R u114 Z2786 114) 117),Z5837,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3881,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1381,(R Z4848 u78 78),Z1381,Z1381⟩,⟨Z2237,(R Z5308 u120 120),Z2237,Z2237⟩,⟨(R u57 Z3010 57),Z6745,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z758,(R (R Z4120 u15 15) u79 79),Z758,Z758⟩,⟨Z1566,(R (R (R Z4933 u15 15) u79 79) u120 120),Z1566,Z1566⟩,⟨Z2364,Z5446,Z2364,Z2364⟩,⟨(R Z3259 u128 128),Z7044,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3547,Z7275,(R u4 Z149 4)⟩,⟨Z1093,(R Z4498 u120 120),Z1093,Z1093⟩,⟨(R u53 Z1874 53),(R (R Z5039 u15 15) u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2649,Z5686,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z361 68),Z3738,Z7601,(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),(R Z4761 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5171,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u117 Z2844 117),Z6119,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4009 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1424,(R Z4869 u78 78),Z1424,Z1424⟩,⟨Z2274,Z5328,Z2274,Z2274⟩,⟨Z3052,Z6781,Z3052,Z3052⟩⟩,⟨⟨Z864,Z4180,Z864,Z864⟩,⟨(R u96 Z1635 96),(R (R Z4951 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2404,Z5487,Z2404,Z2404⟩,⟨Z3319,Z7070,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3586,Z7329,(R u68 Z168 68)⟩,⟨Z1122,(R Z4606 u120 120),Z1122,Z1122⟩,⟨(R Z1948 u40 40),Z5068,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u114 Z2706 114),(R (R Z5757 u106 106) u120 120),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u65 Z418 65),Z3801,Z7737,(R u65 Z418 65)⟩,⟨Z1310,(R (R Z4789 u78 78) u106 106),Z1310,Z1310⟩,⟨Z2154,(R Z5204 u120 120),Z2154,Z2154⟩,⟨(R u57 Z2926 57),Z6409,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4060 u15 15) u79 79),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1479,(R Z4896 u78 78),Z1479,Z1479⟩,⟨Z2316,(R Z5377 u106 106),Z2316,Z2316⟩,⟨Z3098,Z6845,Z3098,Z3098⟩⟩,⟨⟨Z938,Z4245,Z938,Z938⟩,⟨(R u65 Z1692 65),(R (R Z4970 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z5531,Z2439,Z2439⟩,⟨Z3373,Z7098,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7145,(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z4341,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1790,(R (R Z5007 u15 15) u79 79),Z1790,Z1790⟩,⟨Z2487,(R Z5568 u120 120),Z2487,Z2487⟩⟩,⟨⟨Z225,Z3651,Z7393,Z225⟩,⟨Z1162,Z4722,Z1162,Z1162⟩,⟨Z1995,Z5103,Z1995,Z1995⟩,⟨(R u117 Z2750 117),(R Z5798 u120 120),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3861,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1351,(R (R Z4816 u78 78) u106 106),Z1351,Z1351⟩,⟨Z2221,Z5263,Z2221,Z2221⟩,⟨(R u57 Z2956 57),Z6732,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z665,(R (R (R Z4105 u15 15) u79 79) u120 120),Z665,Z665⟩,⟨(R u96 Z1528 96),(R (R Z4919 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2352,Z5417,Z2352,Z2352⟩,⟨Z3204,Z6942,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3505,Z7223,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),Z4389,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z5670 u106 106),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R Z328 u79 79),Z3718,Z7513,(R Z328 u79 79)⟩,⟨(R u96 Z1210 96),(R (R (R (R Z4747 u15 15) u78 78) u79 79) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2029,(R Z5152 u106 106),Z2029,Z2029⟩,⟨Z2806,(R Z5847 u120 120),Z2806,Z2806⟩⟩,⟨⟨Z546,Z3885,Z546,Z546⟩,⟨Z1389,(R (R Z4855 u78 78) u120 120),Z1389,Z1389⟩,⟨Z2241,Z5312,Z2241,Z2241⟩,⟨(R u57 Z3014 57),Z6760,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4130,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1580 96),(R (R Z4937 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2368,Z5456,Z2368,Z2368⟩,⟨(R u64 Z3265 64),Z7050,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3568,Z7296,(R u4 Z155 4)⟩,⟨Z1101,(R Z4513 u106 106),Z1101,Z1101⟩,⟨(R u117 Z1903 117),(R (R Z5048 u15 15) u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2661 u113 113),Z5692,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z371 68),Z3756,Z7638,(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R Z4767 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),(R Z5183 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2848 117),Z6133,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4030 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1431 96),(R Z4874 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2285,Z5333,Z2285,Z2285⟩,⟨(R u64 Z3064 64),Z6788,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R Z887 u50 50),Z4193,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 Z1643 96),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2412,Z5493,Z2412,Z2412⟩,⟨Z3331,Z7074,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3593,Z7340,(R u68 Z172 68)⟩,⟨Z1126,(R Z4633 u120 120),Z1126,Z1126⟩,⟨(R u104 Z1952 104),(R Z5078 u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2723 53),(R (R Z5764 u106 106) u120 120),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3808,Z7749,(R u65 Z427 65)⟩,⟨Z1319,(R Z4794 u78 78),Z1319,Z1319⟩,⟨Z2160,Z5219,Z2160,Z2160⟩,⟨(R u121 Z2930 121),Z6513,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4065 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1496,(R Z4901 u78 78),Z1496,Z1496⟩,⟨Z2321,Z5383,Z2321,Z2321⟩,⟨Z3102,Z6854,Z3102,Z3102⟩⟩,⟨⟨Z948,Z4265,Z948,Z948⟩,⟨(R u65 Z1703 65),(R (R (R Z4975 u15 15) u79 79) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2450 u79 79),(R Z5538 u120 120),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3384,Z7111,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3471,Z7168,(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4353 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1805,(R (R Z5011 u15 15) u79 79),Z1805,Z1805⟩,⟨(R u104 Z2495 104),(R Z5583 u120 120),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z251,Z3677,Z7424,Z251⟩,⟨Z1174,(R (R (R Z4733 u15 15) u78 78) u79 79),Z1174,Z1174⟩,⟨(R u104 Z2004 104),Z5108,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2755 53),(R Z5813 u120 120),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3873,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1367,(R (R Z4822 u78 78) u120 120),Z1367,Z1367⟩,⟨Z2225,(R Z5270 u106 106),Z2225,Z2225⟩,⟨(R u121 (R u114 Z2977 114) 121),Z6736,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z669,(R (R Z4109 u15 15) u79 79),Z669,Z669⟩,⟨Z1535,(R (R Z4923 u15 15) u79 79),Z1535,Z1535⟩,⟨Z2356,Z5422,Z2356,Z2356⟩,⟨(R Z3208 u128 128),Z6967,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3530,Z7248,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),Z4410,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),(R (R Z5029 u15 15) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z5675,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R Z333 u79 79),Z3725,Z7574,(R Z333 u79 79)⟩,⟨(R u96 Z1219 96),(R Z4751 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u104 Z2065 104),Z5157,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u53 Z2810 53),(R Z5870 u120 120),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1393,(R (R Z4860 u78 78) u106 106),Z1393,Z1393⟩,⟨Z2246,(R Z5317 u106 106),Z2246,Z2246⟩,⟨(R u121 Z3028 121),Z6768,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4149 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1586 96),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2388,(R (R Z5469 u106 106) u120 120),Z2388,Z2388⟩,⟨(R u64 Z3270 64),Z7057,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3574,Z7303,(R u68 Z160 68)⟩,⟨Z1107,(R Z4557 u106 106),Z1107,Z1107⟩,⟨(R u117 Z1913 117),(R (R (R Z5052 u15 15) u79 79) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2671,(R Z5716 u106 106),Z2671,Z2671⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3789,Z7692,(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 Z1280 121),(R (R Z4774 u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z5189 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2882 u40 40),Z6193,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4046 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1444,(R (R Z4879 u78 78) u120 120),Z1444,Z1444⟩,⟨(R Z2291 u106 106),(R Z5353 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3072,Z6806,Z3072,Z3072⟩⟩,⟨⟨(R u114 Z903 114),Z4206,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z4961 u15 15) u79 79),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2424 u15 15),Z5507,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3341,Z7079,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3606,Z7353,(R u1 Z176 1)⟩,⟨Z1132,Z4641,Z1132,Z1132⟩,⟨(R u104 Z1961 104),Z5083,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2729 53),(R Z5772 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z436,Z3828,Z7760,Z436⟩,⟨Z1331,(R Z4801 u78 78),Z1331,Z1331⟩,⟨Z2194,Z5226,Z2194,Z2194⟩,⟨(R u121 Z2937 121),Z6537,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z653,(R (R Z4080 u15 15) u79 79),Z653,Z653⟩,⟨Z1500,(R (R Z4905 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2328,(R Z5393 u120 120),Z2328,Z2328⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6886,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z966,Z4285,Z966,Z966⟩,⟨(R Z1735 u50 50),(R (R Z4991 u15 15) u79 79),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2458,(R (R Z5547 u106 106) u120 120),Z2458,Z2458⟩,⟨Z3417,Z7119,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3489,Z7181,(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z4362,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5658,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z277,Z3686,Z7449,Z277⟩,⟨Z1179,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1179,Z1179⟩,⟨(R u104 Z2009 104),Z5114,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2762 53),Z5822,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z523,Z3877,Z523,Z523⟩,⟨Z1376,(R (R Z4839 u78 78) u106 106),Z1376,Z1376⟩,⟨Z2232,Z5296,Z2232,Z2232⟩,⟨(R u57 Z3000 57),Z6740,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z675,(R (R Z4114 u15 15) u79 79),Z675,Z675⟩,⟨Z1544,(R (R Z4928 u15 15) u79 79),Z1544,Z1544⟩,⟨Z2360,Z5429,Z2360,Z2360⟩,⟨Z3237,Z7038,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3538,Z7254,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4473 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),(R (R Z5034 u15 15) u79 79),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2635,Z5682,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z340 4),Z3730,Z7584,(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R Z4756 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2078 104),Z5164,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u53 Z2820 53),Z5989,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3993 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1418,(R (R Z4865 u78 78) u106 106),Z1418,Z1418⟩,⟨Z2264,Z5322,Z2264,Z2264⟩,⟨(R u121 Z3038 121),Z6775,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4170,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1597,(R (R Z4947 u15 15) u79 79),Z1597,Z1597⟩,⟨(R (R Z2400 u78 78) u106 106),Z5480,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3278 64),Z7064,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3581,Z7317,(R u68 Z164 68)⟩,⟨Z1115,(R Z4577 u106 106),Z1115,Z1115⟩,⟨Z1933,(R (R Z5056 u15 15) u79 79),Z1933,Z1933⟩,⟨(R Z2692 u50 50),Z5737,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u1 Z392 1),Z3794,Z7701,(R u1 Z392 1)⟩,⟨Z1300,(R Z4782 u78 78),Z1300,Z1300⟩,⟨Z2147,Z5196,Z2147,Z2147⟩,⟨(R u57 Z2918 57),Z6309,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z607,(R (R Z4054 u15 15) u79 79),Z607,Z607⟩,⟨Z1471,(R (R Z4885 u78 78) u120 120),Z1471,Z1471⟩,⟨Z2295,Z5362,Z2295,Z2295⟩,⟨Z3088,Z6825,Z3088,Z3088⟩⟩,⟨⟨Z917,Z4235,Z917,Z917⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4965 u15 15) u79 79),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2432,Z5523,Z2432,Z2432⟩,⟨Z3355,Z7088,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3632,Z7366,(R u65 Z206 65)⟩,⟨Z1146,Z4669,Z1146,Z1146⟩,⟨(R u104 Z1966 104),Z5088,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2736 53),(R (R Z5784 u106 106) u120 120),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,⟨Z1338,(R Z4805 u78 78),Z1338,Z1338⟩,⟨Z2207,Z5247,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z6557,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z657,(R (R Z4085 u15 15) u79 79),Z657,Z657⟩,⟨Z1508,(R (R Z4910 u15 15) u79 79),Z1508,Z1508⟩,⟨Z2344,(R Z5399 u120 120),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6908,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z970,Z4310,Z970,Z970⟩,⟨(R u114 Z1744 114),(R (R (R Z4998 u15 15) u79 79) u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u64 Z2466 64),Z5552,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3424,Z7129,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32426 ok32426)
